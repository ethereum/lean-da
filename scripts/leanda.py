#!/usr/bin/env python3
"""Python reference implementation of leanDA, matching formal/Scheme/Spec.lean.

Implements:
- Binary extension fields K = GF(2)[t]/(t^64 + t^4 + t^3 + t + 1) and F = K[Y]/(Y^2 + t*Y + 1) = GF(2^128);
- Systematic rate-1/2 Reed-Solomon encoding over the standard additive domain via the additive NTT;
- Domain-separated 7-level per-blob Merkle commitments (`compute_blob_merkle_root`) and cell openings;
- Flat batch commitment (`compute_blob_batch_commitment`), two-challenge derivation
  (`compute_leanda_challenges`), public input hash (`compute_blob_batch_public_input_hash`),
  and versioned hash (`blob_commitment_to_versioned_hash`);
- Dual codeword construction (`dual_codeword`) and Reed-Solomon membership test
  (`verify_reed_solomon_relation`, `run_guest`).

Requires `pycryptodome` for Keccak-256.
"""

from __future__ import annotations

import struct
from typing import Sequence
from Crypto.Hash import keccak as _crypto_keccak

import scheme as S

MASK64 = (1 << 64) - 1
T_ELEM = 2  # t in K = GF(2)[t]/(t^64 + t^4 + t^3 + t + 1)


# ---------------------------------------------------------------------------- K = GF(2^64) & F = GF(2^128)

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


def f_of_int(x: int) -> tuple[int, int]:
    return (x & MASK64, (x >> 64) & MASK64)


def f_to_int(x: tuple[int, int]) -> int:
    return (x[0] & MASK64) | ((x[1] & MASK64) << 64)


def f_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] ^ b[0], a[1] ^ b[1])


def f_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Product in F = K[Y]/(Y^2 + t*Y + 1): Y^2 = t*Y + 1."""
    a0, a1 = a
    b0, b1 = b
    p11 = k_mul(a1, b1)
    lo = k_mul(a0, b0) ^ p11
    hi = k_mul(a0, b1) ^ k_mul(a1, b0) ^ k_mul(T_ELEM, p11)
    return (lo, hi)


def f_sq(a: tuple[int, int]) -> tuple[int, int]:
    return f_mul(a, a)


def f_scale_k(a: tuple[int, int], k: int) -> tuple[int, int]:
    return (k_mul(a[0], k), k_mul(a[1], k))


def f_norm(a: tuple[int, int]) -> int:
    """Field norm N_{F/K}(a0 + a1*Y) = a0^2 + t*a0*a1 + a1^2."""
    a0, a1 = a
    return k_mul(a0, a0) ^ k_mul(T_ELEM, k_mul(a0, a1)) ^ k_mul(a1, a1)


def f_inv(a: tuple[int, int]) -> tuple[int, int]:
    """Multiplicative inverse in F = K[Y]/(Y^2 + t*Y + 1) (with f_inv((0, 0)) = (0, 0))."""
    if a == (0, 0):
        return (0, 0)
    n_inv = k_inv(f_norm(a))
    a0, a1 = a
    return (k_mul(a0 ^ k_mul(T_ELEM, a1), n_inv), k_mul(a1, n_inv))


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _check_symbol(sym: tuple[int, int]) -> tuple[int, int]:
    if not (isinstance(sym, tuple) and len(sym) == 2):
        raise ValueError(f"expected 2-tuple symbol, got {sym!r}")
    a0, a1 = sym
    if (
        isinstance(a0, bool)
        or isinstance(a1, bool)
        or not isinstance(a0, int)
        or not isinstance(a1, int)
        or not (0 <= a0 <= MASK64 and 0 <= a1 <= MASK64)
    ):
        raise ValueError(f"non-canonical GF(2^64) limb in symbol {sym!r}")
    return (a0, a1)


def f_to_bytes(a: tuple[int, int]) -> bytes:
    a0, a1 = _check_symbol(a)
    return struct.pack("<QQ", a0, a1)


def f_from_bytes(b: bytes) -> tuple[int, int]:
    _require(len(b) == 16, f"expected 16 bytes for F symbol, got {len(b)}")
    return struct.unpack("<QQ", b)


# ---------------------------------------------------------------------------- Keccak-256

def keccak256(data: bytes) -> bytes:
    return _crypto_keccak.new(digest_bits=256, data=data).digest()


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


def encode_row(blob: Sequence[tuple[int, int]]) -> list[tuple[int, int]]:
    """Systematic rate-1/2 Reed-Solomon encoding of `2^13` F symbols into `2^14` F symbols."""
    _require(len(blob) == S.BLOB_SYMBOLS, f"expected {S.BLOB_SYMBOLS} payload symbols, got {len(blob)}")
    checked = [_check_symbol(sym) for sym in blob]
    lo_in = [sym[0] for sym in checked]
    hi_in = [sym[1] for sym in checked]
    lo_coeff = additive_ntt_inverse(lo_in, S.LOG_K, _NTT_ROWS_K) + [0] * S.BLOB_SYMBOLS
    hi_coeff = additive_ntt_inverse(hi_in, S.LOG_K, _NTT_ROWS_K) + [0] * S.BLOB_SYMBOLS
    lo_cw = additive_ntt_forward(lo_coeff, S.LOG_M, _NTT_ROWS_M)
    hi_cw = additive_ntt_forward(hi_coeff, S.LOG_M, _NTT_ROWS_M)
    return list(zip(lo_cw, hi_cw))


# ---------------------------------------------------------------------------- Per-blob Merkle & Batch

def cell_to_bytes(cell: Sequence[tuple[int, int]]) -> bytes:
    _require(len(cell) == S.CELL_SYMBOLS, f"expected {S.CELL_SYMBOLS} cell symbols, got {len(cell)}")
    out = bytearray(S.CELL_BYTES)
    for i, sym in enumerate(cell):
        a0, a1 = _check_symbol(sym)
        struct.pack_into("<QQ", out, 16 * i, a0, a1)
    return bytes(out)


def row_cells(row: Sequence[tuple[int, int]]) -> list[bytes]:
    _require(len(row) == S.CODEWORD_SYMBOLS, f"expected {S.CODEWORD_SYMBOLS} row symbols, got {len(row)}")
    return [
        cell_to_bytes(row[j * S.CELL_SYMBOLS : (j + 1) * S.CELL_SYMBOLS])
        for j in range(S.CELLS_PER_ROW)
    ]


def hash_cell_leaf(cell_bytes: bytes) -> bytes:
    _require(len(cell_bytes) == S.CELL_BYTES, f"expected {S.CELL_BYTES} cell bytes, got {len(cell_bytes)}")
    return keccak256(S.MERKLE_LEAF_DOMAIN_V1 + cell_bytes)


def hash_merkle_node(left: bytes, right: bytes) -> bytes:
    _require(
        len(left) == S.DIGEST_BYTES and len(right) == S.DIGEST_BYTES,
        f"expected {S.DIGEST_BYTES}-byte Merkle nodes",
    )
    return keccak256(S.MERKLE_NODE_DOMAIN_V1 + left + right)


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
    return keccak256(S.BLOB_BATCH_DOMAIN_V1 + encode_blob_commitments(roots))


def compute_leanda_challenge_seed(roots: Sequence[bytes]) -> bytes:
    return keccak256(S.LEANDA_CHALLENGE_V1 + encode_blob_commitments(roots))


def challenges_of_seed(seed: bytes) -> tuple[tuple[int, int], tuple[int, int]]:
    _require(len(seed) == S.DIGEST_BYTES, f"expected {S.DIGEST_BYTES}-byte seed, got {len(seed)}")
    return (f_from_bytes(seed[:16]), f_from_bytes(seed[16:]))


def compute_leanda_challenges(roots: Sequence[bytes]) -> tuple[tuple[int, int], tuple[int, int]]:
    return challenges_of_seed(compute_leanda_challenge_seed(roots))


def compute_blob_batch_public_input_hash(roots: Sequence[bytes]) -> bytes:
    batch_com = compute_blob_batch_commitment(roots)
    seed = compute_leanda_challenge_seed(roots)
    return keccak256(S.LEANDA_PUBLIC_INPUT_V1 + batch_com + seed)


def blob_commitment_to_versioned_hash(commitment: bytes) -> bytes:
    _require(len(commitment) == S.DIGEST_BYTES, f"expected {S.DIGEST_BYTES}-byte commitment")
    return bytes([S.PQ_VERSION]) + commitment[1:]


# ---------------------------------------------------------------------------- Dual Membership Test

def dual_codeword(z: tuple[int, int]) -> list[tuple[int, int]]:
    """L_z(x) = prod_{j=0}^{12} (1 + z^(2^j) * W_hat_j(x)) on the 2^14-point domain."""
    z = _check_symbol(z)
    z_pows: list[tuple[int, int]] = [z]
    for _ in range(S.LOG_K - 1):
        z_pows.append(f_sq(z_pows[-1]))

    coeffs: list[tuple[int, int]] = [(1, 0)]
    for zp in z_pows:
        coeffs = coeffs + [f_mul(c, zp) for c in coeffs]
    _require(len(coeffs) == S.BLOB_SYMBOLS, "internal dual codeword coefficient count mismatch")

    lo_c = [c[0] for c in coeffs] + [0] * S.BLOB_SYMBOLS
    hi_c = [c[1] for c in coeffs] + [0] * S.BLOB_SYMBOLS
    lo_ev = additive_ntt_forward(lo_c, S.LOG_M, _NTT_ROWS_M)
    hi_ev = additive_ntt_forward(hi_c, S.LOG_M, _NTT_ROWS_M)
    return list(zip(lo_ev, hi_ev))


def verify_reed_solomon_relation(z: tuple[int, int], row: Sequence[tuple[int, int]]) -> bool:
    _require(len(row) == S.CODEWORD_SYMBOLS, f"expected {S.CODEWORD_SYMBOLS} row symbols, got {len(row)}")
    dual = dual_codeword(z)
    acc = (0, 0)
    for d, x in zip(dual, row):
        acc = f_add(acc, f_mul(d, _check_symbol(x)))
    return acc == (0, 0)


def run_guest(roots: Sequence[bytes], blobs: Sequence[Sequence[tuple[int, int]]]) -> bool:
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
    z0, z1 = compute_leanda_challenges(checked_roots)
    actual_roots = [compute_blob_merkle_root(row_cells(b)) for b in checked_blobs]
    if compute_blob_batch_commitment(actual_roots) != expected_batch:
        return False
    return all(
        verify_reed_solomon_relation(z0, b) and verify_reed_solomon_relation(z1, b)
        for b in checked_blobs
    )


# ---------------------------------------------------------------------------- Deterministic KATs (shared with formal/Tests/Vectors.lean)

def _digest_of_lanes(lanes: Sequence[int]) -> bytes:
    return struct.pack("<4Q", *lanes)


KAT_ROOT0 = _digest_of_lanes([0xD1AA61AAEAA4800B, 0xEA67FE1C76286CD0, 0x3A2A939BC1B85D83, 0x62407A1BCA05F224])
KAT_ROOT1 = _digest_of_lanes([0xA08FF1737DE289D0, 0x63CA22E5039F60D3, 0xF34A9B12889CFEDA, 0x5438A64A6C28469E])
KAT_BATCH_COMMITMENT = _digest_of_lanes([0x5656781A41BA3C41, 0x94C4F4DBA6A069AB, 0xC6B4F7A4196AD695, 0xD80D1E7870D02B82])
KAT_CHALLENGE_SEED = _digest_of_lanes([0x8CA1E4B5E0C69F45, 0x97D3E68075794F2A, 0x3270BB452476C28C, 0x4C548DA004681985])
KAT_CHALLENGE0 = (0x8CA1E4B5E0C69F45, 0x97D3E68075794F2A)
KAT_CHALLENGE1 = (0x3270BB452476C28C, 0x4C548DA004681985)
KAT_PUBLIC_INPUT_HASH = _digest_of_lanes([0x8C775C98FC545ECD, 0x99A608AE5AD3EC2B, 0x05FE5CCCC42A8799, 0x8350265C9F90D1DC])
KAT_VERSIONED_HASH0 = bytes([
    0x02, 0x80, 0xA4, 0xEA, 0xAA, 0x61, 0xAA, 0xD1,
    0xD0, 0x6C, 0x28, 0x76, 0x1C, 0xFE, 0x67, 0xEA,
    0x83, 0x5D, 0xB8, 0xC1, 0x9B, 0x93, 0x2A, 0x3A,
    0x24, 0xF2, 0x05, 0xCA, 0x1B, 0x7A, 0x40, 0x62,
])
KAT_DUAL_SAMPLES = {
    0: (0x0000000000000001, 0x0000000000000000),
    1: (0x8CA1E4B5E0C69F44, 0x97D3E68075794F2A),
    7: (0x99653656CBEDE39F, 0x123421B9E06D4756),
    100: (0x06733987340A582D, 0x1698F749A3F9EB57),
    8192: (0xDA7D1A32019C745C, 0x180420D7CABB58BC),
    16383: (0x380C2DB71BCE0CA2, 0xC3F39B17B4FB9A15),
}


# ---------------------------------------------------------------------------- Self-test & KAT checks

def self_test() -> None:
    # 1. Field F = K[Y]/(Y^2 + t*Y + 1) arithmetic & invertibility checks
    y = (0, 1)
    _require(f_mul(y, y) == (1, T_ELEM), "Y^2 must equal t*Y + 1")
    for a in [(1, 0), (0, 1), (0x123456789ABCDEF0, 0xFEDCBA9876543210), (0x5555, 0xAAAA)]:
        inv_a = f_inv(a)
        _require(f_mul(a, inv_a) == (1, 0), f"f_inv failed on {a}")
    _require(f_inv((0, 0)) == (0, 0), "f_inv(0) must be 0")

    # 2. Systematicity + 7-level Merkle opening + versioned hash + deterministic KATs
    blob0 = [((i + 1) & MASK64, ((i * 7 + 3) ^ 0xA5A5) & MASK64) for i in range(S.BLOB_SYMBOLS)]
    blob1 = [(((i * 13 + 5) & MASK64), ((i * 3 + 11) & MASK64)) for i in range(S.BLOB_SYMBOLS)]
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
    _require(compute_leanda_challenges([root0, root1]) == (KAT_CHALLENGE0, KAT_CHALLENGE1), "challenges KAT mismatch")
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
        _require(not verify_cell(root0, col, cells0[col], path + [b"\x00" * 32]), "long path verified")

    vh0 = blob_commitment_to_versioned_hash(root0)
    _require(vh0 == KAT_VERSIONED_HASH0, "versioned hash KAT mismatch")
    _require(vh0[0] == S.PQ_VERSION and vh0[1:] == root0[1:], "versioned hash format mismatch")

    # 3. Empty batch, 1-blob batch, and 2-blob batch relation checks
    _require(run_guest([], []), "empty batch failed")
    _require(run_guest([root0], [cw0]), "1-blob batch failed")
    _require(run_guest([root0, root1], [cw0, cw1]), "2-blob batch failed")

    # 4. Non-codeword, declared-root mismatch, and malformed-input rejection (must hold even under python3 -O)
    bad_cw0 = list(cw0)
    bad_cw0[100] = (bad_cw0[100][0] ^ 1, bad_cw0[100][1])
    bad_root0 = compute_blob_merkle_root(row_cells(bad_cw0))
    _require(not run_guest([bad_root0], [bad_cw0]), "non-codeword accepted")
    _require(not run_guest([root1], [cw0]), "declared-root mismatch on valid codeword accepted")
    _require(not run_guest([root0, bad_root0], [cw0, bad_cw0]), "partially invalid batch accepted")
    _require(not run_guest([root0], [[]]), "empty row accepted")
    _require(not run_guest([root0], [cw0 + [(0, 0)]]), "overlong row accepted")
    _require(not run_guest([root0[:31]], [cw0]), "short root accepted")
    _require(not run_guest(["a" * S.DIGEST_BYTES], [cw0]), "non-bytes root accepted")  # type: ignore[list-item]
    bad_limb_cw0 = list(cw0)
    bad_limb_cw0[0] = (1 << 64, 0)
    _require(not run_guest([root0], [bad_limb_cw0]), "non-canonical limb accepted")
    bool_limb_cw0 = list(cw0)
    _require(bool_limb_cw0[0][0] == 1, "expected cw0[0][0] == 1 for isolated bool-limb test")
    bool_limb_cw0[0] = (True, bool_limb_cw0[0][1])  # type: ignore[assignment]
    _require(not run_guest([root0], [bool_limb_cw0]), "bool limb accepted")
    path0 = compute_cell_path(cells0, 0)
    _require(not verify_cell("a" * S.DIGEST_BYTES, 0, cells0[0], path0), "non-bytes commitment accepted")  # type: ignore[arg-type]
    _require(not verify_cell(root0, 0, "a" * S.CELL_BYTES, path0), "non-bytes cell accepted")  # type: ignore[arg-type]

    # 5. Domain separation check
    _require(compute_blob_batch_commitment([root0]) != compute_leanda_challenge_seed([root0]), "domain collision")
    _require(compute_blob_batch_public_input_hash([root0]) != compute_blob_batch_commitment([root0]), "domain collision")


if __name__ == "__main__":
    self_test()
    print("ok: leanda.py self-tests passed")
