#!/usr/bin/env python3
"""The cost model and parameters of leanDA, matching formal/Scheme/Spec.lean.

    python3 scripts/scheme.py            prints parameters, costs, and security bounds

The unit of every cost is the Keccak-f[1600] permutation: a hash (the first 40 bytes of SHAKE256)
of l bytes costs floor(l / 136) + 1 permutations.
"""

LOG_K = 13                      # log2(symbols per blob payload): 8,192 symbols (192 KiB)
LOG_M = 14                      # log2(symbols per encoded codeword): 16,384 symbols (384 KiB, rate 1/2)
LOG_CELL_SYMBOLS = 7            # log2(symbols per cell): 128 symbols (3 KiB)
MERKLE_DEPTH = 7                # depth of each 128-leaf per-blob Merkle tree

BLOB_SYMBOLS = 1 << LOG_K
CODEWORD_SYMBOLS = 1 << LOG_M
CELL_SYMBOLS = 1 << LOG_CELL_SYMBOLS
CELLS_PER_ROW = CODEWORD_SYMBOLS // CELL_SYMBOLS

SYMBOL_BYTES = 24               # 192-bit symbol in E = K[y]/(y^3 + y + 1) = GF(2^192)
BLOB_BYTES = BLOB_SYMBOLS * SYMBOL_BYTES          # 196,608 B (192 KiB)
CODEWORD_BYTES = CODEWORD_SYMBOLS * SYMBOL_BYTES  # 393,216 B (384 KiB)
CELL_BYTES = CELL_SYMBOLS * SYMBOL_BYTES          # 3,072 B (3 KiB)
DIGEST_BYTES = 40               # the first 320 bits of SHAKE256
RATE_BYTES = 136                # SHAKE256 rate (1,088 bits)
PAD_FIRST = 0x1F                # SHAKE256's domain bits and the first padding bit

# Domain separation tags & version byte
PQ_VERSION = 0x02
MERKLE_LEAF_DOMAIN_V1 = bytes([0x17, 0x00, 0x00, 0x00])
MERKLE_NODE_DOMAIN_V1 = bytes([0x18, 0x00, 0x00, 0x00])
BLOB_BATCH_DOMAIN_V1 = bytes([0x14, 0x00, 0x00, 0x00])
LEANDA_CHALLENGE_V1 = bytes([0x15, 0x00, 0x00, 0x00])
LEANDA_PUBLIC_INPUT_V1 = bytes([0x16, 0x00, 0x00, 0x00])

# Security exponents (classical random permutation model)
POSITION_BINDING_EXP = 255      # (Q + 46)^2 / 2^255  (~128-bit position binding)
MEMBERSHIP_LINEAR_EXP = 230     # (Q + 1) / 2^230
MEMBERSHIP_QUAD_EXP = 256       # + (r + 4) * (Q + relationCalls r)^2 / 2^256


def hash_perms(byte_len: int) -> int:
    """Keccak-f[1600] permutations for one hash (40 bytes of SHAKE256) of `byte_len` bytes."""
    return byte_len // RATE_BYTES + 1


# Exact Keccak-f[1600] permutation costs matching formal/Statements/Costs.lean
LEAF_HASH_PERMS = hash_perms(4 + CELL_BYTES)               # floor(3076/136) + 1 = 23
NODE_HASH_PERMS = hash_perms(4 + 2 * DIGEST_BYTES)         # floor(84/136) + 1 = 1
VERIFY_CELL_PERMS = LEAF_HASH_PERMS + MERKLE_DEPTH * NODE_HASH_PERMS  # 23 + 7 = 30
POSITION_BINDING_OVERHEAD = 2 * VERIFY_CELL_PERMS                     # 60 (two cell verifications)
BLOB_ROOT_PERMS = CELLS_PER_ROW * LEAF_HASH_PERMS + (CELLS_PER_ROW - 1) * NODE_HASH_PERMS  # 3,071


def batch_hash_perms(r: int) -> int:
    """Keccak-f[1600] permutations for batch commitment or challenge derivation on `r` blobs."""
    return hash_perms(4 + 8 + DIGEST_BYTES * r)


def relation_perms(r: int) -> int:
    """Exact Keccak-f[1600] permutations for `relationWith` on `r` blobs."""
    return BLOB_ROOT_PERMS * r + 3 * batch_hash_perms(r)


if __name__ == "__main__":
    assert BLOB_SYMBOLS == 8192
    assert CODEWORD_SYMBOLS == 16384
    assert CELL_SYMBOLS == 128
    assert CELLS_PER_ROW == 128
    assert MERKLE_DEPTH == 7
    assert LEAF_HASH_PERMS == 23
    assert NODE_HASH_PERMS == 1
    assert VERIFY_CELL_PERMS == 30
    assert BLOB_ROOT_PERMS == 3071
    assert batch_hash_perms(1) == 1
    assert relation_perms(1) == 3074
    assert relation_perms(6) == 18432

    print("leanDA parameters:")
    print(f"  blob payload:       {BLOB_SYMBOLS:,} symbols ({BLOB_BYTES // 1024} KiB)")
    print(f"  extended blob:      {CODEWORD_SYMBOLS:,} symbols ({CODEWORD_BYTES // 1024} KiB, rate 1/2)")
    print(f"  cell:               {CELL_SYMBOLS:,} symbols ({CELL_BYTES // 1024} KiB), {CELLS_PER_ROW} cells/blob")
    print(f"  Merkle depth:       {MERKLE_DEPTH} ({MERKLE_DEPTH * DIGEST_BYTES} B per cell opening)")
    print("Keccak-f[1600] permutation costs:")
    print(f"  verifyCell:         {VERIFY_CELL_PERMS}")
    print(f"  blobRoot:           {BLOB_ROOT_PERMS:,}")
    print(f"  batch/challenge(r): floor((40*r + 12) / 136) + 1  (r=1: {batch_hash_perms(1)}, r=6: {batch_hash_perms(6)})")
    print(f"  relation(r):        3071*r + 3*batch(r)           (r=1: {relation_perms(1):,}, r=6: {relation_perms(6):,})")
    print("Security bounds (RPM):")
    print(f"  position binding:   (Q + {POSITION_BINDING_OVERHEAD})^2 / 2^{POSITION_BINDING_EXP}")
    print(f"  membership sound:   (Q + 1) / 2^{MEMBERSHIP_LINEAR_EXP} + (r + 4) * (Q + relationCalls r)^2 / 2^{MEMBERSHIP_QUAD_EXP}")
