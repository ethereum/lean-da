#!/usr/bin/env python3
"""Python reference implementation of leanDA, matching formal/Scheme/Spec.lean.

Implements:
- Binary extension fields K = GF(2)[t]/(t^64 + t^4 + t^3 + t + 1) and E = K[y]/(y^3 + y + 1) = GF(2^192);
- Systematic rate-1/2 Reed-Solomon encoding over the standard additive domain via the additive NTT;
- Domain-separated 7-level per-blob Merkle commitments (`compute_blob_merkle_root`) and cell openings;
- Flat batch commitment (`compute_blob_batch_commitment`), derivation of any number of challenges
  (`compute_leanda_challenges`), public input hash (`compute_blob_batch_public_input_hash`),
  and versioned hash (`blob_commitment_to_versioned_hash`);
- Dual codeword construction (`dual_codeword`) and Reed-Solomon membership test
  (`verify_reed_solomon_relation`, `run_guest`).

Every hash is the first 40 bytes of SHAKE256 (`hashlib.shake_256`); no dependency outside the
standard library.
"""

from __future__ import annotations

import hashlib
import struct
from typing import Sequence

import scheme as S

MASK64 = (1 << 64) - 1


# ---------------------------------------------------------------------------- K = GF(2^64) & E = GF(2^192)

def k_mul(a: int, b: int) -> int:
    """Product in K = GF(2)[t]/(t^64 + t^4 + t^3 + t + 1)."""
    hi = 0
    lo = 0
    bhi = 0
    blo = b & MASK64
    a &= MASK64
    while a:
        if a & 1:
            hi ^= bhi
            lo ^= blo
        bhi = ((bhi << 1) | (blo >> 63)) & MASK64
        blo = (blo << 1) & MASK64
        a >>= 1

    def tail_low(h: int) -> int:
        return (h ^ (h << 1) ^ (h << 3) ^ (h << 4)) & MASK64

    def tail_high(h: int) -> int:
        return ((h >> 63) ^ (h >> 61) ^ (h >> 60)) & MASK64

    return lo ^ tail_low(hi) ^ tail_low(tail_high(hi))


def k_pow(a: int, exp: int) -> int:
    _require(isinstance(exp, int) and not isinstance(exp, bool) and exp >= 0, f"expected non-negative int exponent, got {exp!r}")
    acc = 1
    base = a & MASK64
    while exp:
        if exp & 1:
            acc = k_mul(acc, base)
        base = k_mul(base, base)
        exp >>= 1
    return acc


def k_inv(a: int) -> int:
    if (a & MASK64) == 0:
        return 0
    return k_pow(a, (1 << 64) - 2)


Symbol = tuple[int, int, int]
E_ZERO: Symbol = (0, 0, 0)
E_ONE: Symbol = (1, 0, 0)


def e_add(a: Symbol, b: Symbol) -> Symbol:
    return (a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2])


def e_mul(a: Symbol, b: Symbol) -> Symbol:
    """Product in E = K[y]/(y^3 + y + 1): y^3 = y + 1, y^4 = y^2 + y."""
    a0, a1, a2 = a
    b0, b1, b2 = b
    d0 = k_mul(a0, b0)
    d1 = k_mul(a0, b1) ^ k_mul(a1, b0)
    d2 = k_mul(a0, b2) ^ k_mul(a1, b1) ^ k_mul(a2, b0)
    d3 = k_mul(a1, b2) ^ k_mul(a2, b1)
    d4 = k_mul(a2, b2)
    return (d0 ^ d3, d1 ^ d3 ^ d4, d2 ^ d4)


def e_sq(a: Symbol) -> Symbol:
    return e_mul(a, a)


def e_pow(a: Symbol, exp: int) -> Symbol:
    _require(isinstance(exp, int) and not isinstance(exp, bool) and exp >= 0, f"expected non-negative int exponent, got {exp!r}")
    acc = E_ONE
    base = a
    while exp:
        if exp & 1:
            acc = e_mul(acc, base)
        base = e_sq(base)
        exp >>= 1
    return acc


def e_inv(a: Symbol) -> Symbol:
    """Multiplicative inverse in E by Fermat, a^(2^192 - 2) (with e_inv(0) = 0)."""
    if a == E_ZERO:
        return E_ZERO
    return e_pow(a, (1 << 192) - 2)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _check_symbol(sym: Symbol) -> Symbol:
    if not (isinstance(sym, tuple) and len(sym) == 3):
        raise ValueError(f"expected 3-tuple symbol, got {sym!r}")
    for limb in sym:
        if isinstance(limb, bool) or not isinstance(limb, int) or not (0 <= limb <= MASK64):
            raise ValueError(f"non-canonical GF(2^64) limb in symbol {sym!r}")
    return sym


def e_to_bytes(a: Symbol) -> bytes:
    return struct.pack("<QQQ", *_check_symbol(a))


def e_from_bytes(b: bytes) -> Symbol:
    _require(len(b) == S.SYMBOL_BYTES, f"expected {S.SYMBOL_BYTES} bytes for an E symbol, got {len(b)}")
    return struct.unpack("<QQQ", b)


# ---------------------------------------------------------------------------- The hash (SHAKE256)

def shake256(data: bytes, n: int) -> bytes:
    return hashlib.shake_256(data).digest(n)


def hash_bytes(data: bytes) -> bytes:
    """The hash: the first 40 bytes (320 bits) of SHAKE256."""
    return shake256(data, S.DIGEST_BYTES)


# ---------------------------------------------------------------------------- Additive NTT (LCH14)

def _subspace_eval_rows(dim: int) -> list[list[int]]:
    """Normalized subspace polynomial evaluations: row[i][k] = Vhat_i(e_{i+k})."""
    rows: list[list[int]] = [[1 << j for j in range(dim)]]
    for i in range(1, dim):
        prev = rows[i - 1]
        first = prev[0]
        rows.append([k_mul(v, v ^ first) for v in prev[1:]])
    for i in range(dim):
        inv = k_inv(rows[i][0])
        rows[i] = [k_mul(v, inv) for v in rows[i]]
    return rows


def _span_eval(basis: Sequence[int], idx: int) -> int:
    acc = 0
    bit = 0
    while idx:
        if idx & 1:
            acc ^= basis[bit]
        idx >>= 1
        bit += 1
    return acc


def additive_ntt_forward(values: list[int], dim: int, rows: list[list[int]] | None = None) -> list[int]:
    """In-place forward additive NTT on `2^dim` elements of K over `{1, t, ..., t^(dim-1)}`."""
    _require(len(values) == (1 << dim), f"expected {1 << dim} values, got {len(values)}")
    if rows is None:
        rows = _subspace_eval_rows(dim)
    a = list(values)
    for layer in range(dim - 1, -1, -1):
        half = 1 << layer
        step = half << 1
        twiddle_basis = rows[layer][1:]
        for block, start in enumerate(range(0, len(a), step)):
            w = _span_eval(twiddle_basis, block)
            if w:
                for j in range(start, start + half):
                    u = a[j] ^ k_mul(w, a[j + half])
                    a[j] = u
                    a[j + half] ^= u
            else:
                for j in range(start, start + half):
                    a[j + half] ^= a[j]
    return a


def additive_ntt_inverse(values: list[int], dim: int, rows: list[list[int]] | None = None) -> list[int]:
    """In-place inverse additive NTT on `2^dim` elements of K."""
    _require(len(values) == (1 << dim), f"expected {1 << dim} values, got {len(values)}")
    if rows is None:
        rows = _subspace_eval_rows(dim)
    a = list(values)
    for layer in range(dim):
        half = 1 << layer
        step = half << 1
        twiddle_basis = rows[layer][1:]
        for block, start in enumerate(range(0, len(a), step)):
            w = _span_eval(twiddle_basis, block)
            if w:
                for j in range(start, start + half):
                    v = a[j + half] ^ a[j]
                    a[j + half] = v
                    a[j] ^= k_mul(w, v)
            else:
                for j in range(start, start + half):
                    a[j + half] ^= a[j]
    return a


_NTT_ROWS_K = _subspace_eval_rows(S.LOG_K)
_NTT_ROWS_M = _subspace_eval_rows(S.LOG_M)


def encode_row(blob: Sequence[Symbol]) -> list[Symbol]:
    """Systematic rate-1/2 Reed-Solomon encoding of `2^13` E symbols into `2^14` E symbols, limb by
    limb (the code is K-linear: domain points and Lagrange coefficients lie in K)."""
    _require(len(blob) == S.BLOB_SYMBOLS, f"expected {S.BLOB_SYMBOLS} payload symbols, got {len(blob)}")
    checked = [_check_symbol(sym) for sym in blob]
    limbs = []
    for c in range(3):
        coeff = additive_ntt_inverse([sym[c] for sym in checked], S.LOG_K, _NTT_ROWS_K) + [0] * S.BLOB_SYMBOLS
        limbs.append(additive_ntt_forward(coeff, S.LOG_M, _NTT_ROWS_M))
    return list(zip(*limbs))


# ---------------------------------------------------------------------------- Per-blob Merkle & Batch

def cell_to_bytes(cell: Sequence[Symbol]) -> bytes:
    _require(len(cell) == S.CELL_SYMBOLS, f"expected {S.CELL_SYMBOLS} cell symbols, got {len(cell)}")
    return b"".join(e_to_bytes(sym) for sym in cell)


def row_cells(row: Sequence[Symbol]) -> list[bytes]:
    _require(len(row) == S.CODEWORD_SYMBOLS, f"expected {S.CODEWORD_SYMBOLS} row symbols, got {len(row)}")
    return [
        cell_to_bytes(row[j * S.CELL_SYMBOLS : (j + 1) * S.CELL_SYMBOLS])
        for j in range(S.CELLS_PER_ROW)
    ]


def hash_cell_leaf(cell_bytes: bytes) -> bytes:
    _require(len(cell_bytes) == S.CELL_BYTES, f"expected {S.CELL_BYTES} cell bytes, got {len(cell_bytes)}")
    return hash_bytes(S.MERKLE_LEAF_DOMAIN_V1 + cell_bytes)


def hash_merkle_node(left: bytes, right: bytes) -> bytes:
    _require(
        len(left) == S.DIGEST_BYTES and len(right) == S.DIGEST_BYTES,
        f"expected {S.DIGEST_BYTES}-byte Merkle nodes",
    )
    return hash_bytes(S.MERKLE_NODE_DOMAIN_V1 + left + right)


def _merkle_levels(leaves: Sequence[bytes]) -> list[list[bytes]]:
    _require(len(leaves) == S.CELLS_PER_ROW, f"expected {S.CELLS_PER_ROW} leaves, got {len(leaves)}")
    levels = [list(leaves)]
    while len(levels[-1]) > 1:
        cur = levels[-1]
        levels.append([hash_merkle_node(cur[2 * i], cur[2 * i + 1]) for i in range(len(cur) // 2)])
    return levels


def compute_blob_merkle_root(cells: Sequence[bytes]) -> bytes:
    """Per-blob 7-level domain-separated Merkle root (`compute_blob_merkle_root`)."""
    _require(len(cells) == S.CELLS_PER_ROW, f"expected {S.CELLS_PER_ROW} cells, got {len(cells)}")
    return _merkle_levels([hash_cell_leaf(c) for c in cells])[-1][0]


def compute_cell_path(cells: Sequence[bytes], col: int) -> list[bytes]:
    """7-sibling Merkle authentication path for column `col` (`compute_cell_path`)."""
    _require(
        len(cells) == S.CELLS_PER_ROW and 0 <= col < S.CELLS_PER_ROW,
        f"invalid cells/column: len={len(cells)}, col={col}",
    )
    levels = _merkle_levels([hash_cell_leaf(c) for c in cells])
    path: list[bytes] = []
    idx = col
    for lvl in range(S.MERKLE_DEPTH):
        path.append(levels[lvl][idx ^ 1])
        idx >>= 1
    return path


def compute_root_from_path(cell_bytes: bytes, col: int, path: Sequence[bytes]) -> bytes:
    """Climb a 7-sibling domain-separated Merkle path (`compute_root_from_path`)."""
    _require(
        len(path) == S.MERKLE_DEPTH and 0 <= col < S.CELLS_PER_ROW,
        f"invalid path/column: len={len(path)}, col={col}",
    )
    for sib in path:
        _require(len(sib) == S.DIGEST_BYTES, f"expected {S.DIGEST_BYTES}-byte sibling")
    node = hash_cell_leaf(cell_bytes)
    idx = col
    for sib in path:
        node = hash_merkle_node(node, sib) if (idx & 1) == 0 else hash_merkle_node(sib, node)
        idx >>= 1
    return node


def verify_cell(commitment: bytes, col: int, cell_bytes: bytes, path: Sequence[bytes]) -> bool:
    if (
        not isinstance(commitment, (bytes, bytearray))
        or not isinstance(cell_bytes, (bytes, bytearray))
        or isinstance(col, bool)
        or not isinstance(col, int)
        or len(commitment) != S.DIGEST_BYTES
        or len(cell_bytes) != S.CELL_BYTES
        or len(path) != S.MERKLE_DEPTH
        or not (0 <= col < S.CELLS_PER_ROW)
        or any(not isinstance(sib, (bytes, bytearray)) or len(sib) != S.DIGEST_BYTES for sib in path)
    ):
        return False
    return compute_root_from_path(bytes(cell_bytes), col, [bytes(s) for s in path]) == bytes(commitment)


def encode_blob_commitments(roots: Sequence[bytes]) -> bytes:
    checked: list[bytes] = []
    for r in roots:
        _require(isinstance(r, (bytes, bytearray)) and len(r) == S.DIGEST_BYTES, f"expected {S.DIGEST_BYTES}-byte blob root")
        checked.append(bytes(r))
    return struct.pack("<Q", len(checked)) + b"".join(checked)


def compute_blob_batch_commitment(roots: Sequence[bytes]) -> bytes:
    return hash_bytes(S.BLOB_BATCH_DOMAIN_V1 + encode_blob_commitments(roots))


def compute_leanda_challenge_seed(roots: Sequence[bytes]) -> bytes:
    return hash_bytes(S.LEANDA_CHALLENGE_V1 + encode_blob_commitments(roots))


def compute_leanda_challenges(roots: Sequence[bytes], num_challenges: int) -> list[Symbol]:
    """The first 24 * num_challenges bytes of SHAKE256 on the challenge input, 24 bytes per challenge."""
    out = shake256(S.LEANDA_CHALLENGE_V1 + encode_blob_commitments(roots), S.SYMBOL_BYTES * num_challenges)
    return [e_from_bytes(out[S.SYMBOL_BYTES * c : S.SYMBOL_BYTES * (c + 1)]) for c in range(num_challenges)]


def compute_blob_batch_public_input_hash(roots: Sequence[bytes]) -> bytes:
    batch_com = compute_blob_batch_commitment(roots)
    seed = compute_leanda_challenge_seed(roots)
    return hash_bytes(S.LEANDA_PUBLIC_INPUT_V1 + batch_com + seed)


def blob_commitment_to_versioned_hash(commitment: bytes) -> bytes:
    _require(len(commitment) == S.DIGEST_BYTES, f"expected {S.DIGEST_BYTES}-byte commitment")
    return bytes([S.PQ_VERSION]) + commitment[1:]


# ---------------------------------------------------------------------------- Dual Membership Test

def dual_codeword(z: Symbol) -> list[Symbol]:
    """L_z(x) = prod_{j=0}^{12} (1 + z^(2^j) * W_hat_j(x)) on the 2^14-point domain."""
    z = _check_symbol(z)
    z_pows: list[Symbol] = [z]
    for _ in range(S.LOG_K - 1):
        z_pows.append(e_sq(z_pows[-1]))

    coeffs: list[Symbol] = [E_ONE]
    for zp in z_pows:
        coeffs = coeffs + [e_mul(c, zp) for c in coeffs]
    _require(len(coeffs) == S.BLOB_SYMBOLS, "internal dual codeword coefficient count mismatch")

    limbs = [
        additive_ntt_forward([c[i] for c in coeffs] + [0] * S.BLOB_SYMBOLS, S.LOG_M, _NTT_ROWS_M)
        for i in range(3)
    ]
    return list(zip(*limbs))


def verify_reed_solomon_relation(z: Symbol, row: Sequence[Symbol]) -> bool:
    _require(len(row) == S.CODEWORD_SYMBOLS, f"expected {S.CODEWORD_SYMBOLS} row symbols, got {len(row)}")
    dual = dual_codeword(z)
    acc = E_ZERO
    for d, x in zip(dual, row):
        acc = e_add(acc, e_mul(d, _check_symbol(x)))
    return acc == E_ZERO


def run_guest(roots: Sequence[bytes], blobs: Sequence[Sequence[Symbol]], num_challenges: int) -> bool:
    if len(roots) != len(blobs):
        return False
    if any(not isinstance(r, (bytes, bytearray)) or len(r) != S.DIGEST_BYTES for r in roots):
        return False
    if any(len(b) != S.CODEWORD_SYMBOLS for b in blobs):
        return False
    checked_roots = [bytes(r) for r in roots]
    try:
        checked_blobs = [[_check_symbol(sym) for sym in b] for b in blobs]
    except ValueError:
        return False
    expected_batch = compute_blob_batch_commitment(checked_roots)
    challenges = compute_leanda_challenges(checked_roots, num_challenges)
    actual_roots = [compute_blob_merkle_root(row_cells(b)) for b in checked_blobs]
    if compute_blob_batch_commitment(actual_roots) != expected_batch:
        return False
    return all(verify_reed_solomon_relation(z, b) for z in challenges for b in checked_blobs)


# ---------------------------------------------------------------------------- Deterministic KATs (shared with formal/Tests/Vectors.lean)

def _digest_of_lanes(lanes: Sequence[int]) -> bytes:
    return struct.pack("<5Q", *lanes)


def kat_blob0() -> list[Symbol]:
    return [
        ((i + 1) & MASK64, ((i * 7 + 3) ^ 0xA5A5) & MASK64, ((i * 11 + 5) ^ 0x5A5A) & MASK64)
        for i in range(S.BLOB_SYMBOLS)
    ]


def kat_blob1() -> list[Symbol]:
    return [((i * 13 + 5) & MASK64, (i * 3 + 11) & MASK64, (i * 17 + 19) & MASK64) for i in range(S.BLOB_SYMBOLS)]


KAT_ROOT0 = _digest_of_lanes([0x846464FC8B4EFCB5, 0x994410EE1EC96312, 0xCA18638495DBF320, 0xC3EC366714B0CA24, 0xE0CB35B9DD01998E])
KAT_ROOT1 = _digest_of_lanes([0x658C1567D0388C23, 0x0818502FD8E3A0E9, 0x79A3421FD667EAAB, 0x1C1D98F868F48930, 0xDB19846C50A53154])
KAT_BATCH_COMMITMENT = _digest_of_lanes([0x4F4966AB79B412B3, 0x02F5B0312B0AE0D5, 0x56EDA2EA33F064F3, 0x05B98BC02732BD9F, 0xEB9C1754A8FE80E7])
KAT_CHALLENGE_SEED = _digest_of_lanes([0x7745E8C0DA6F752B, 0xD246A529C1CE8113, 0x49B1080BCBEE8013, 0xDEB0CD67B5DA869B, 0x06A6D4D42785779D])
KAT_CHALLENGE0 = (0x7745E8C0DA6F752B, 0xD246A529C1CE8113, 0x49B1080BCBEE8013)
KAT_CHALLENGE1 = (0xDEB0CD67B5DA869B, 0x06A6D4D42785779D, 0xDC35288466B69956)
KAT_PUBLIC_INPUT_HASH = _digest_of_lanes([0x2740DA2E0462EE87, 0x66DD94830795993D, 0xFEA201CC235E1415, 0xB296A1CF0AEC0B9D, 0x425666DAE37D0F21])
KAT_VERSIONED_HASH0 = bytes.fromhex(
    "02fc4e8bfc6464841263c91eee10449920f3db95846318ca24cab0146736ecc38e9901ddb935cbe0"
)
KAT_DUAL_SAMPLES = {
    0: (0x0000000000000001, 0x0000000000000000, 0x0000000000000000),
    1: (0x7745E8C0DA6F752A, 0xD246A529C1CE8113, 0x49B1080BCBEE8013),
    7: (0x1EFBC06951B82565, 0x1DA6BBC8BD7FB0F1, 0x455FCAA3BBFD4024),
    100: (0xF2E40653F884D582, 0x4C11F2574A91558C, 0x6B1464CFEA64B7E8),
    8192: (0x6560C679B230B7E5, 0x61D718CC7E48C2AC, 0xB2893AFC0A3CB1B4),
    16383: (0xA1B93202E7A14F70, 0xF9D277D204E63E30, 0x9913F387FB4AB0C6),
}


# ---------------------------------------------------------------------------- Self-test & KAT checks

def self_test() -> None:
    # 1. Field E = K[y]/(y^3 + y + 1) arithmetic & invertibility checks
    y = (0, 1, 0)
    _require(e_mul(y, e_mul(y, y)) == (1, 1, 0), "y^3 must equal y + 1")
    for a in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x0F1E2D3C4B5A6978), (0x5555, 0xAAAA, 0x3333)]:
        _require(e_mul(a, e_inv(a)) == E_ONE, f"e_inv failed on {a}")
    _require(e_inv(E_ZERO) == E_ZERO, "e_inv(0) must be 0")

    # 2. Systematicity + 7-level Merkle opening + versioned hash + deterministic KATs
    blob0 = kat_blob0()
    blob1 = kat_blob1()
    cw0 = encode_row(blob0)
    cw1 = encode_row(blob1)
    _require(cw0[: S.BLOB_SYMBOLS] == blob0, "encode_row must be systematic")
    _require(cw1[: S.BLOB_SYMBOLS] == blob1, "encode_row must be systematic")

    cells0 = row_cells(cw0)
    cells1 = row_cells(cw1)
    root0 = compute_blob_merkle_root(cells0)
    root1 = compute_blob_merkle_root(cells1)
    _require(root0 == KAT_ROOT0, "root0 diverged from KAT_ROOT0")
    _require(root1 == KAT_ROOT1, "root1 diverged from KAT_ROOT1")
    _require(compute_blob_batch_commitment([root0, root1]) == KAT_BATCH_COMMITMENT, "batch commitment KAT mismatch")
    _require(compute_leanda_challenge_seed([root0, root1]) == KAT_CHALLENGE_SEED, "challenge seed KAT mismatch")
    _require(compute_leanda_challenges([root0, root1], 2) == [KAT_CHALLENGE0, KAT_CHALLENGE1], "challenges KAT mismatch")
    _require(compute_leanda_challenges([root0, root1], 7)[:2] == [KAT_CHALLENGE0, KAT_CHALLENGE1], "challenges must extend")
    _require(compute_blob_batch_public_input_hash([root0, root1]) == KAT_PUBLIC_INPUT_HASH, "public input hash KAT mismatch")

    dual0 = dual_codeword(KAT_CHALLENGE0)
    for idx, expected in KAT_DUAL_SAMPLES.items():
        _require(dual0[idx] == expected, f"dual_codeword mismatch at index {idx}")

    for col in (0, 1, 63, 64, 77, 127):
        path = compute_cell_path(cells0, col)
        _require(len(path) == S.MERKLE_DEPTH, "unexpected Merkle path depth")
        _require(verify_cell(root0, col, cells0[col], path), "honest cell opening failed")
        tampered = bytes([cells0[col][0] ^ 1]) + cells0[col][1:]
        _require(not verify_cell(root0, col, tampered, path), "tampered cell verified")
        _require(not verify_cell(root0, col ^ 1, cells0[col], path), "wrong column verified")
        _require(not verify_cell(root0, col, cells0[col], path[:-1]), "short path verified")
        _require(not verify_cell(root0, col, cells0[col], path + [b"\x00" * S.DIGEST_BYTES]), "long path verified")

    vh0 = blob_commitment_to_versioned_hash(root0)
    _require(vh0 == KAT_VERSIONED_HASH0, "versioned hash KAT mismatch")
    _require(vh0[0] == S.PQ_VERSION and vh0[1:] == root0[1:], "versioned hash format mismatch")

    # 3. Empty batch, 1-blob batch, and 2-blob batch relation checks, with 2 and 3 challenges
    _require(run_guest([], [], 2), "empty batch failed")
    _require(run_guest([root0], [cw0], 2), "1-blob batch failed")
    _require(run_guest([root0, root1], [cw0, cw1], 3), "2-blob batch failed")

    # 4. Non-codeword, declared-root mismatch, and malformed-input rejection (must hold even under python3 -O)
    bad_cw0 = list(cw0)
    bad_cw0[100] = (bad_cw0[100][0] ^ 1, bad_cw0[100][1], bad_cw0[100][2])
    bad_root0 = compute_blob_merkle_root(row_cells(bad_cw0))
    _require(not run_guest([bad_root0], [bad_cw0], 1), "non-codeword accepted")
    _require(not run_guest([root1], [cw0], 1), "declared-root mismatch on valid codeword accepted")
    _require(not run_guest([root0, bad_root0], [cw0, bad_cw0], 1), "partially invalid batch accepted")
    _require(not run_guest([root0], [[]], 1), "empty row accepted")
    _require(not run_guest([root0], [cw0 + [E_ZERO]], 1), "overlong row accepted")
    _require(not run_guest([root0[:31]], [cw0], 1), "short root accepted")
    _require(not run_guest(["a" * S.DIGEST_BYTES], [cw0], 1), "non-bytes root accepted")  # type: ignore[list-item]
    bad_limb_cw0 = list(cw0)
    bad_limb_cw0[0] = (1 << 64, 0, 0)
    _require(not run_guest([root0], [bad_limb_cw0], 1), "non-canonical limb accepted")
    bool_limb_cw0 = list(cw0)
    _require(bool_limb_cw0[0][0] == 1, "expected cw0[0][0] == 1 for isolated bool-limb test")
    bool_limb_cw0[0] = (True, bool_limb_cw0[0][1], bool_limb_cw0[0][2])  # type: ignore[assignment]
    _require(not run_guest([root0], [bool_limb_cw0], 1), "bool limb accepted")
    path0 = compute_cell_path(cells0, 0)
    _require(not verify_cell("a" * S.DIGEST_BYTES, 0, cells0[0], path0), "non-bytes commitment accepted")  # type: ignore[arg-type]
    _require(not verify_cell(root0, 0, "a" * S.CELL_BYTES, path0), "non-bytes cell accepted")  # type: ignore[arg-type]

    # 5. Domain separation check
    _require(compute_blob_batch_commitment([root0]) != compute_leanda_challenge_seed([root0]), "domain collision")
    _require(compute_blob_batch_public_input_hash([root0]) != compute_blob_batch_commitment([root0]), "domain collision")


if __name__ == "__main__":
    self_test()
    print("ok: leanda.py self-tests passed")
