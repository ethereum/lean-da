# leanDA

A post-quantum data availability scheme for Ethereum, with a Lean 4 proof of its security.

> [!WARNING]
> **Under audit.** The scheme may change for security reasons. Do not use in production.

## Parameters

| Property         | Value                                                                      |
| ---------------- | -------------------------------------------------------------------------- |
| Construction     | Systematic rate-1/2 additive RS over `GF(2^192)` · SHAKE256 (320-bit) Merkle trees · dual check, `numChallenges` challenges |
| Blob payload     | 192 KiB (`2^13` symbols, 24 B per `GF(2^192)` symbol)                      |
| Extended blob    | 384 KiB (`2^14` symbols, rate 1/2 systematic)                              |
| Sampling cell    | 3 KiB (`128` symbols); `128` cells/blob (any `64` recover the payload)     |
| Cell opening     | 7 Merkle siblings (`280` B; depth-7 domain-separated tree per blob)        |
| Classical RPM    | ~128-bit position binding · ~128-bit batch membership soundness            |
| Hashing cost     | 30 Keccak-f[1600] calls to verify a cell · 3,071 to commit a blob          |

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
