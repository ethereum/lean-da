module

public import Model.RandomPermutationModel
public import Scheme.Spec
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Erasure code commitment games in the random permutation model (EIP-8479)

Completeness, per-blob position binding, and batch committed membership soundness for EIP-8479
LeanDA in the classical random permutation model (`Model/RandomPermutationModel.lean`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Model

open LeanDa LeanVM.Semantics LeanVM.Protocol

/-- Number of Keccak-f[1600] permutations required to evaluate `relationWith` on a batch of `r`
blobs: `2,175` per blob Merkle tree, plus `3` calls on `4 + 8 + 32r` bytes (`2` batch commitments
and `1` challenge seed). -/
def relationCalls (r : ℕ) : ℕ :=
  2175 * r + 3 * ((32 * r + 12) / 136 + 1)

/-- A position-binding adversary outputs a per-blob commitment, a PeerDAS column index, and two
cells with 7-sibling Merkle openings. -/
abbrev PositionBindingAdversary :=
  OracleComp RandomPermutationOracles
    (Digest256 × Fin cellsPerRow × Cell × CellOpening × Cell × CellOpening)

/-- The per-blob position-binding game: run the adversary and verify both openings at the same
column against the same blob commitment. -/
def positionBindingGame (adversary : PositionBindingAdversary) :
    OracleComp RandomPermutationOracles Bool := do
  let (commitment, col, cell, opening, cell', opening') ← adversary
  let b ← verifyCellWith queryPermutation commitment col cell opening
  let b' ← verifyCellWith queryPermutation commitment col cell' opening'
  pure (decide (cell ≠ cell') && b && b')

/-- A batch membership-soundness adversary for `r` blobs outputs `r` declared blob commitments and
`r` extended blobs. -/
abbrev MembershipAdversary (r : ℕ) :=
  OracleComp RandomPermutationOracles ((Fin r → Digest256) × (Fin r → Row))

/-- Outcome of `membershipGame`: whether EIP-8479's batch relation accepted, whether the blobs'
actual per-blob Merkle roots equal the declared `roots`, and the submitted blobs. -/
structure MembershipResult (r : ℕ) where
  accepted : Bool
  rootsMatch : Bool
  blobs : Fin r → Row

/-- The non-interactive committed membership game: run the adversary, check EIP-8479's batch
relation (`relationWithRoots`), and record whether the recomputed blob roots match `roots`. -/
def membershipGame (r : ℕ) (adversary : MembershipAdversary r) :
    OracleComp RandomPermutationOracles (MembershipResult r) := do
  let (roots, blobs) ← adversary
  let res ← relationWithRoots queryPermutation roots blobs
  pure ⟨res.1, decide (res.2 = List.ofFn roots), blobs⟩

/-- **Completeness, for every function `π`**:
1. Every column opening of a blob's Merkle commitment verifies;
2. For any batch size `r`, any `r` encoded payload blobs satisfy EIP-8479's batch relation at their
   per-blob Merkle roots. -/
def Complete : Prop :=
  ∀ (π : KeccakState → KeccakState),
    (∀ (row : Row) (col : Fin cellsPerRow),
      Id.run (verifyCellWith (fun x ↦ pure (π x)) (blobRoot π row) col (rowCell row col)
        (openCell π row col)) = true) ∧
    ∀ (r : ℕ) (messages : Fin r → Payload),
      Id.run (relationWith (fun x ↦ pure (π x))
        (fun i ↦ blobRoot π (encodeRow (messages i)))
        (fun i ↦ encodeRow (messages i))) = true

/-- **Per-blob position binding in the random permutation model**: for every adversary whose game
(including both 7-sibling cell verifications) makes at most `Q` calls of `π` and `π⁻¹` on every
path, opening one column of a blob commitment to two different cells succeeds with probability at
most `bound Q`. -/
def PositionBinding (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (adversary : PositionBindingAdversary) (Q : ℕ),
    QueryCostAtMost (positionBindingGame adversary) permutationCallCost Q →
      Pr{let b ← runWithRandomPermutation (positionBindingGame adversary)}[b = true] ≤ bound Q

/-- **Batch committed membership soundness in the random permutation model**: for any batch size
`r` and every adversary making at most `Q` calls of `π` and `π⁻¹` on every path (the relation check
itself is not charged), producing declared roots and a batch that satisfies `relationWith` while
either containing a non-codeword blob or failing to match the declared per-blob roots succeeds with
probability at most `bound r Q`. -/
def MembershipSound (bound : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (r : ℕ) (adversary : MembershipAdversary r) (Q : ℕ),
    QueryCostAtMost adversary permutationCallCost Q →
      Pr{let out ← runWithRandomPermutation (membershipGame r adversary)}[
          out.accepted = true ∧ (¬ IsCodewordBatch out.blobs ∨ out.rootsMatch = false)] ≤ bound r Q

end leanDA.Model

end
