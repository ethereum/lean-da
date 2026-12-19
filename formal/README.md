# Lean 4 proofs

To review the formally verified proofs, read the following three folders:

| Folder | Content |
|---|---|
| [`Statements/`](Statements) | The headline theorems (see below) of EIP-8479 leanDA. |
| [`Model/`](Model) | The classical and quantum random permutation models (`RandomPermutationModel.lean`, `Quantum/`), the erasure code commitment games (`ErasureCodeCommitment.lean`, `Quantum/ErasureCodeCommitment.lean`), and the honest-party cost model (`Costs.lean`). |
| [`Scheme/`](Scheme) | The normative EIP-8479 specification (`Spec.lean`, fixed 128 KiB blob profile), Keccak-f[1600] / Keccak-256 (`Keccak.lean`), and the binary fields `K = GF(2^64)` and `F = GF(2^128)` (`Field.lean`). |

Reviewing `Statements/` and `Model/` shows that there is a scheme with the properties of the theorems. Reviewing
`Scheme/` tells you which scheme that is. No module in `Statements/` publicly imports `Proof/`.

## Headline theorems

### Correctness & erasure code

- `completeness` (`Statements/Completeness.lean`): for every function `π` on `KeccakState`, every honest cell opening
  verifies against its per-blob Merkle root, and every Reed-Solomon-encoded batch of `r` blobs satisfies EIP-8479's
  relation at its blob roots (matching batch commitment and passing the 2-challenge dual codeword check).
- `encodeRow_systematic`, `encodeRow_unique_of_symbols`, and `encodeRow_unique_of_cells` (`Statements/ErasureCode.lean`):
  systematicity and 50% MDS unique recovery of `LeanDa.encodeRow`:
  - `encodeRow_systematic`: the first `2^13` symbols (first `64` cells) of `LeanDa.encodeRow p` equal the original
    payload `p`;
  - `encodeRow_unique_of_symbols`: any `2^13` symbols of `LeanDa.encodeRow p` (out of `2^14`) uniquely determine `p`;
  - `encodeRow_unique_of_cells`: any `64` PeerDAS cells of `LeanDa.encodeRow p` (out of `128`, each carrying `128`
    symbols) uniquely determine `p`.

### Classical security (RPM)

- `positionBinding` (`Statements/PositionBinding.lean`): per-blob position binding in the classical random permutation
  model, with probability at most `Q^2 / 2^255` (~128-bit) for any adversary whose game (including both cell
  verifications) makes at most `Q` calls to `π` and `π⁻¹` on every path.
- `membershipSoundness` (`Statements/MembershipSoundness.lean`): non-interactive batch committed membership soundness in
  the classical random permutation model, for any batch size `r` and any adversary making at most `Q` calls to `π` and
  `π⁻¹` on every path (the relation check itself is not charged to `Q`), bounding the probability that `relationWith`
  accepts while either some blob is not a codeword or the blobs' recomputed per-blob roots differ from the declared
  `roots`, by at most `(Q + 1) / 2^230 + (r + 4) * (Q + relationCalls r)^2 / 2^256`.

### Post-quantum security (QRPM)

In `Statements/QuantumSecurity.lean`, against an adversary making at most `q` rounds of `P` parallel coherent XOR
queries to `π` and `π⁻¹` on every path (with direction, input, and output registers possibly entangled; classical
verification is additional to `q`):

- `qrpmPositionBinding`: general QRPM position-binding bound `qrpmBound T T 46` for all `P, q`, where
  `T = 24 * P * q + 138`.
- `qrpmMembershipSoundness`: general QRPM batch committed membership soundness bound (covering both non-codeword blobs
  and declared-root mismatch) `qrpmBound T ((r + 3) * T + (2^13 - 1)^2) l` for all `r, P, q`, where
  `l = relationCalls r` and `T = 24 * P * q + 3 * l`.
- `qrpmPositionBinding64`: concrete corollary giving success probability `≤ 2^-64` whenever `P * q ≤ 2^55`.
- `qrpmMembershipSoundness64`: concrete corollary giving success probability `≤ 2^-64` whenever `P * q ≤ 2^55` and
  `r ≤ 128`.

### Performance & modeling

- `fixedCosts` (`Statements/Costs.lean`): worst-case Keccak-f[1600] permutation counts for EIP-8479's honest operations:
  - `verifyCellWith` (for any opening, rejecting malformed depths before hashing): at most `23` permutations (`16` for
    the 2,052-byte leaf + `7` siblings);
  - `blobRootWith`: at most `2,175` permutations (`128 × 16 + 127`);
  - `batchCommitmentWith` and `challengesWith` (on `r` blob roots): at most `(32 * r + 12) / 136 + 1` permutations each;
  - `relationWith` (on `r` blobs): at most `relationCalls r = 2,175 * r + 3 * ((32 * r + 12) / 136 + 1)` permutations.
- `randomPermutationModelEquiv` and `randomPermutationModelEquiv_prEvent` (`Statements/RandomPermutationModel.lean`):
  the lazily sampled classical random permutation model of `Model/RandomPermutationModel.lean` is equivalent to sampling
  a uniform bijection of `KeccakState` up front.

## Scope and EIP-8479 composition obligations

- **Blob size profile**: this formalization models EIP-8479's 128 KiB blob size (`logK = 13`, `logM = 14`, `128` cells
  of `128` symbols); EIP-8479's smaller/larger power-of-two profiles are not parameterized here.
- **Query budgets**: both classical (`QueryCostAtMost`) and quantum (`QueryBound`) query budgets are syntactic
  worst-case-path bounds. Classical `PositionBinding` includes both `verifyCellWith` calls in `Q`, whereas classical
  `MembershipSound` and both quantum predicates bound adversary queries only and account for verification calls
  separately in the theorem bounds.
- **Outside the commitment games**: `blobCommitmentToVersionedHash` (which overwrites byte 0 with `0x02`, leaving 248
  bits) and `publicInputHashWith` are specified and KAT-tested in `Scheme/Spec.lean` / `Tests/Vectors.lean`, while the
  security games bind directly to full 32-byte blob roots (`Digest256`) and `batchCommitmentWith` / `challengesWith`.
- **Full SNARK / EIP-8479 composition**: the theorems here cover the erasure code, per-blob Merkle commitment, and batch
  dual membership relation (including same-length declared-root binding `actualRoots = List.ofFn roots`) directly with
  no proof system. Composing them into full EIP-8479 erasure code-binding additionally requires:
  1. Collision resistance of `batchCommitmentWith` across *different* list lengths (if the guest accepts a private blob
     list whose length is not statically tied to the public root list);
  2. Collision resistance of `publicInputHashWith` (binding the public-input digest to `(batchCommitment, seed)`);
  3. A knowledge-sound argument of knowledge for the batch relation (as in Benedikt Wagner's
     [`fv-pq-da`](https://github.com/b-wagn/fv-pq-da)).

## Check

```sh
lake exe cache get    # Mathlib's prebuilt files
lake build            # every proof, Checks (warningAsError), and executable #guard KATs
lake comparator       # sandboxed statement, axiom, and kernel check against Challenge.lean (needs bwrap)
```

The `Checks` target (built with `warningAsError = true`) runs:
- `AxiomsCheck.lean`: verifies every headline theorem and every declaration in `Model.*`, `Scheme.*`, `Statements.*`,
  `Proof.*`, and `leanDA` uses only `[propext, Classical.choice, Quot.sound]`, and that executable `Scheme/Spec.lean`
  functions use only `[propext, Quot.sound]` (no `Classical.choice`);
- `StatementsCheck.lean`: pins every headline theorem type, classical and quantum model definition, and EIP-8479 scheme
  parameter, and fails if `debug.skipKernelTC` is set.

`Challenge.lean` (configured by `comparator.json`) states all 13 headline theorems using only `Model/`,
`Scheme/Spec.lean`, and `Mathlib.Data.Finset.Card`, with no `Proof/` imports. Running `lake comparator`
independently verifies in a `bwrap` sandbox that `leanDA` proves those exact statements using only
`[propext, Quot.sound, Classical.choice]`, closing `lake build`-only gaps such as `debug.skipKernelTC` or
instance/delaborator overrides in `Proof/`.

The `Tests` target runs the executable known-answer tests (`#guard`) in `Tests/` (cross-checked against
`scripts/leanda.py` by `scripts/check.py`).

## Attribution

The classical framework and LeanDA structure build on `leanEthereum/leanVM`, Benedikt Wagner's
[`fv-pq-da`](https://github.com/b-wagn/fv-pq-da) (Apache-2.0), and the QRPM sponge machinery of
`ethereum/lean-sphincs` (see [`../NOTICE`](../NOTICE)).
