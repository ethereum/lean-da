# Lean 4 proofs

To review the formally verified proofs, read the following four folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The 6 headline theorems of leanDA (see below). |
| [`Model/`](Model) | The random permutation model (`RandomPermutationModel.lean`), erasure codes and erasure code commitments (`ErasureCode.lean`, `ErasureCodeCommitment.lean`), their correctness, position binding and code binding games, collision resistance, and argument systems with completeness and straight-line knowledge soundness. |
| [`Scheme/`](Scheme) | The normative specification (`Spec.lean`), Keccak-f[1600] and the hash, the first 40 bytes of SHAKE256 (`Keccak.lean`), and the binary fields `K = GF(2^64)` and `E = GF(2^192)` (`FieldK.lean`, `Field.lean`). |
| [`Reductions/`](Reductions) | The explicit reductions the headline theorems name, and the definitions they are built from. Definitions only. |

Reviewing `Statements/`, `Model/` and `Reductions/` shows that there is a scheme with the properties of the theorems.
Reviewing `Scheme/` tells you which scheme that is. No module in `Statements/` or `Reductions/` publicly imports
`Proof/`.

## Theorems

The scheme `LeanDa.scheme r numChallenges argumentSystem` commits to a batch of `r` blobs with one Merkle root per blob
and a proof of the argument system that the rows are codewords, checked at `numChallenges` random points.

### Correctness and erasure code

- `correctness` (`Statements/Correctness.lean`): if the argument system is complete for the relation of leanDA with
  failure probability `failure q`, the scheme is correct with failure probability
  `failure (q + challengeCalls numChallenges r)`, for `3 * numChallenges ≤ 17`.
- `erasureCode` (`Statements/ErasureCode.lean`): `LeanDa.encodeRow` is systematic (first 64 cells equal the payload)
  and 50% MDS (any `2^13` symbols, or any 64 of 128 cells, uniquely determine the payload).

### Security (random permutation model)

- `positionBinding` (`Statements/PositionBinding.lean`): the advantage of a position binding adversary is at most the
  probability that its explicit reduction finds a collision of the hash.
- `codeBinding` (`Statements/CodeBinding.lean`): for `3 * numChallenges ≤ 17` and every straight-line extractor, the
  code binding advantage `ε` of an adversary with at most `q` calls of `π` and `π⁻¹` satisfies
  `(ε - (κ + β + γ + (q + 2c)² / 2^509))² ≤ (q + c + 1) · (μ + ((2^13 - 1) / 2^192)^numChallenges +
  2^(-192 · numChallenges))`, with `c = challengeCalls numChallenges r`, `κ` the knowledge soundness advantage of an
  explicit reduction and `β`, `γ`, `μ` the collision probabilities of three explicit reductions. The proof rewinds the
  adversary (the forking lemma).
- `collisionResistance` (`Statements/CollisionResistance.lean`): the hash over the random permutation is collision
  resistant, with advantage at most `(q² + 1) / 2^320 + q² / 2^509` for `q` calls of `π` and `π⁻¹` in all.

### Modeling

- `randomPermutationModelEquiv` (`Statements/RandomPermutationModel.lean`): the lazily sampled random permutation
  model is distributionally equivalent (`=ᵈ`) to drawing a uniform bijection of `KeccakState` up front.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # proofs, Checks (AxiomsCheck & StatementsCheck), and #guard KATs
lake comparator       # sandboxed kernel replay against Challenge.lean (needs bwrap)
```

`AxiomsCheck.lean` checks that every declaration in `leanDA`'s import closure uses only `[propext, Classical.choice, Quot.sound]`
(with `scripts/check.py` verifying that every library `.lean` file is in that closure), and that the core executable
`Scheme/Spec.lean` entry points use no `Classical.choice`. `StatementsCheck.lean` pins all 6 headline theorems, the
definitions of `Model/`, the scheme's definitions and parameters, and the reductions the theorems name.
`Challenge.lean` (`comparator.json`) restates all 6 theorems against the shared `Model/`, `Scheme/` and `Reductions/`
definitions without `Proof/` imports so `lake comparator` replays them and their dependencies through the Lean kernel
in a sandbox.
