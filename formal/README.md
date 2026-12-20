# Lean 4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The 8 headline theorems of leanDA (see below). |
| [`Model/`](Model) | The classical and quantum random permutation models (`RandomPermutationModel.lean`, `Quantum/`), the erasure code commitment games (`ErasureCodeCommitment.lean`, `Quantum/ErasureCodeCommitment.lean`), and the honest-party cost model (`Costs.lean`). |
| [`Scheme/`](Scheme) | The normative specification (`Spec.lean`), Keccak-f[1600] / Keccak-256 (`Keccak.lean`), and the binary fields `K = GF(2^64)` and `F = GF(2^128)` (`Field.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is. No module in `Statements/` publicly imports `Proof/`.

## Theorems

### Correctness and erasure code

- `completeness` (`Statements/Completeness.lean`): for every function `π` on `KeccakState`, honest cell openings
  verify and Reed–Solomon-encoded batches satisfy the batch relation at their per-blob Merkle roots.
- `erasureCode` (`Statements/ErasureCode.lean`): `LeanDa.encodeRow` is systematic (first 64 cells equal the payload)
  and 50% MDS (any `2^13` symbols, or any 64 of 128 cells, uniquely determine the payload).

### Classical security (RPM)

- `positionBinding` (`Statements/PositionBinding.lean`): per-blob position binding in the classical random permutation
  model — probability at most `(Q + 46)^2 / 2^255` (~128-bit) for any adversary making at most `Q` calls to `π`/`π⁻¹`.
- `membershipSoundness` (`Statements/MembershipSoundness.lean`): batch committed membership soundness (covering both
  non-codeword blobs and declared-root mismatch) for any batch size `r` and adversary budget `Q`.

### Post-quantum security (QRPM)

In `Statements/QuantumSecurity.lean`, against an adversary making `q` rounds of `P` parallel coherent XOR queries to
`π` and `π⁻¹` (direction, input, and output registers possibly entangled):

- `qrpmPositionBinding`: general `(P, q)` bound together with `≤ 2^-64` whenever `P * q ≤ 2^55`.
- `qrpmMembershipSoundness`: general `(r, P, q)` bound (non-codeword blobs or declared-root mismatch) together with
  `≤ 2^-64` whenever `r ≤ 128` and `P * q ≤ 2^55`.

### Performance and modeling

- `fixedCosts` (`Statements/Costs.lean`): worst-case Keccak-f[1600] permutation counts for the five core honest
  operations (`verifyCellWith ≤ 23` on arbitrary openings, `blobRootWith ≤ 2,175`, `batchCommitmentWith`,
  `challengesWith`, and `relationWith ≤ relationCalls r`).
- `randomPermutationModelEquiv` (`Statements/RandomPermutationModel.lean`): the lazily sampled classical random
  permutation model is distributionally equivalent (`=ᵈ`) to drawing a uniform bijection of `KeccakState` up front.

## Scope

- **Query budgets**: `Q` (classical) and `q` (quantum) always bound adversary queries on every path; verifier calls are
  accounted for separately in the bounds.
- **Blob size and wire count**: `Scheme/Spec.lean` fixes the 128 KiB blob size (`logK = 13`, `logM = 14`); theorems
  hold for any mathematical batch size `r : ℕ`, while `encodeBlobCommitments` serializes `r` as a little-endian `uint64`.
- **Composition**: the theorems cover the erasure code, Merkle commitment, and batch relation (including same-length
  declared-root binding) with no proof system. Full erasure code-binding additionally requires a knowledge-sound
  argument of knowledge for the batch relation (as in [`fv-pq-da`](https://github.com/b-wagn/fv-pq-da)), plus collision
  resistance of `publicInputHashWith` and of `batchCommitmentWith` across differing list lengths if not statically tied.
  `blobCommitmentToVersionedHash` (which overwrites byte 0 with `0x02`) is specified and KAT-tested outside the games.

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # proofs, Checks (AxiomsCheck & StatementsCheck), and #guard KATs
lake comparator       # sandboxed kernel replay against Challenge.lean (needs bwrap)
```

`AxiomsCheck.lean` checks that every declaration in `leanDA`'s import closure uses only `[propext, Classical.choice, Quot.sound]`
(with `scripts/check.py` verifying that every library `.lean` file is in that closure), and that the core executable
`Scheme/Spec.lean` entry points use no `Classical.choice`. `StatementsCheck.lean` pins all 8 headline theorems, key
model/scheme definitions, and parameters. `Challenge.lean` (`comparator.json`) restates all 8 theorems against the
shared `Model/` and `Scheme/` definitions without `Proof/` imports so `lake comparator` replays them and their
dependencies through the Lean kernel in a sandbox.
