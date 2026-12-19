# leanDA

A post-quantum PeerDAS data availability scheme (EIP-8479, fixed 128 KiB blob size: additive Reed-Solomon erasure code commitment over Keccak-256) for Ethereum, with Lean 4 proofs of completeness, erasure-code systematicity and MDS recovery, honest permutation costs, and classical and quantum random-permutation-model (RPM & QRPM) security.

> [!WARNING]
> **Under audit.** The scheme may change for security reasons. Do not use in production.

## Parameters

| Property            | Value                                                                      |
| ------------------- | -------------------------------------------------------------------------- |
| Construction        | EIP-8479 (128 KiB blob profile): systematic rate-1/2 additive RS over `F = GF(2^128)` (base `K = GF(2^64)`) · domain-separated Keccak-256 Merkle trees · 2-challenge dual codeword check |
| Blob payload        | 2^13 = 8,192 symbols (128 KiB, 16 B per GF(2^128) symbol)                  |
| Extended blob       | 2^14 = 16,384 symbols (256 KiB, rate 1/2 systematic)                       |
| Sampling cell       | 2^7 = 128 symbols (2 KiB); 128 cells/blob (any 64 recover)                 |
| Batch size          | Unbounded r >= 0 blobs (length-prefixed flat batch commitment)             |
| Cell opening        | 7 Merkle siblings (224 B; per-blob depth-7 domain-separated tree)          |
| Position binding    | Q^2 / 2^255 (~128-bit) in the random permutation model                     |
| Membership sound    | (Q + 1) / 2^230 + (r + 4) * (Q + relationCalls r)^2 / 2^256 in the RPM     |
| Quantum security    | General QRPM bounds for all `P, q, r`; `≤ 2^-64` for `P * q ≤ 2^55` (and `r ≤ 128`) |
| Honest costs        | verifyCell: 23 perms · blobRoot: 2,175 perms · relation(r): 2,175r + 3*batch(r) |

Note: the formal theorems hold for arbitrary mathematical batch size `r : ℕ`, while EIP-8479's wire encoding `encodeBlobCommitments` serializes the list length as an 8-byte little-endian `uint64` (`r < 2^64`).

## Start here

| Task                                  | Read                                                           |
| ------------------------------------- | -------------------------------------------------------------- |
| Implement the scheme                  | [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean) (normative) |
| Check the security claims             | [formal/README.md](formal/README.md)                           |
| Encode, commit, open, and check blobs | [scripts/leanda.py](scripts/leanda.py) (Python reference)      |
| Inspect parameters and cost model     | [scripts/scheme.py](scripts/scheme.py)                         |

The Lean specification is authoritative; [scripts/leanda.py](scripts/leanda.py) is a reference
implementation cross-checked against Lean's executable known-answer tests ([formal/Tests/Vectors.lean](formal/Tests/Vectors.lean)),
and [scripts/check.py](scripts/check.py) checks that generated files, parameters, cross-language KATs, and `formal/BUILT` stay consistent.

## Verify

```sh
cd formal && lake exe cache get && lake build  # Lean 4 proofs, axioms, statements, and #guard KATs
cd formal && lake comparator                   # sandboxed statement, axiom, and kernel check (needs bwrap)
python3 scripts/leanda.py                      # Python reference self-test (needs pycryptodome)
python3 scripts/check.py                       # generated files, parameters, comparator, cross-language KATs, and formal/BUILT
```

## License

MIT or Apache-2.0. See [NOTICE](NOTICE) for third-party attribution.
