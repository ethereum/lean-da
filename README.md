# leanDA

A post-quantum data availability scheme for Ethereum, with a Lean 4 proof of its security.

> [!WARNING]
> **Under audit.** The scheme may change for security reasons. Do not use in production.

## Parameters

| Property         | Value                                                                      |
| ---------------- | -------------------------------------------------------------------------- |
| Construction     | Systematic rate-1/2 additive RS over `GF(2^128)` · Keccak-256 Merkle trees · 2-challenge dual check |
| Blob payload     | 128 KiB (`2^13` symbols, 16 B per `GF(2^128)` symbol)                      |
| Extended blob    | 256 KiB (`2^14` symbols, rate 1/2 systematic)                              |
| Sampling cell    | 2 KiB (`128` symbols); `128` cells/blob (any `64` recover the payload)     |
| Cell opening     | 7 Merkle siblings (`224` B; depth-7 domain-separated tree per blob)        |
| Classical RPM    | ~128-bit position binding · ~128-bit batch membership soundness            |
| Quantum QRPM     | ≥64-bit position binding and batch membership soundness (`P * q ≤ 2^55`, `r ≤ 128`) |
| Honest costs     | `verifyCell`: 23 perms · `blobRoot`: 2,175 perms · `relation(r)`: `2,175r + 3·batch(r)` |

## Start here

| Task                                  | Read                                                           |
| ------------------------------------- | -------------------------------------------------------------- |
| Implement the scheme                  | [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean) (normative) |
| Check the security claims             | [formal/README.md](formal/README.md)                           |
| Encode, commit, open, and check blobs | [scripts/leanda.py](scripts/leanda.py) (Python reference)      |
| Inspect parameters and cost model     | [scripts/scheme.py](scripts/scheme.py)                         |

The Lean specification is authoritative; [scripts/leanda.py](scripts/leanda.py) is a reference
implementation cross-checked against Lean's executable known-answer tests ([formal/Tests/Vectors.lean](formal/Tests/Vectors.lean)),
and [scripts/check.py](scripts/check.py) checks that parameters, generated checks, comparator config, and cross-language KATs stay consistent.

## Verify

```sh
(cd formal && lake exe cache get && lake build)  # Lean 4 proofs, axioms, statements, and #guard KATs
(cd formal && lake comparator)                   # sandboxed statement, axiom, and kernel check (needs bwrap)
python3 scripts/check.py                         # parameters, comparator, and cross-language KATs (needs pycryptodome)
```

## License

MIT or Apache-2.0. See [NOTICE](NOTICE) for third-party attribution.
