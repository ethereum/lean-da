module

public import Model.ErasureCodeCommitment

/-!
# Honest-party permutation costs

Worst-case Keccak-f[1600] permutation calls of leanDA's honest operations (`CostsAtMost`),
with probability one over the random permutation.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Model

open LeanDa LeanVM.Protocol

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

/-- Worst-case permutation-call bounds for leanDA's honest operations. -/
structure CostsAtMost (verifyCellCalls blobRootCalls : ℕ)
    (batchCalls challengeCalls relCalls : ℕ → ℕ) : Prop where
  verifyCell : ∀ (commitment : Digest256) (col : Fin cellsPerRow)
      (cell : Cell) (opening : CellOpening),
      Pr{let out ← runWithRandomPermutation (withQueryCost permutationCallCost
          (verifyCellWith queryPermutation commitment col cell opening))}[
        verifyCellCalls < out.2] = 0
  blobRoot : ∀ (row : Row),
      Pr{let out ← runWithRandomPermutation (withQueryCost permutationCallCost
          (blobRootWith queryPermutation row))}[blobRootCalls < out.2] = 0
  batchCommitment : ∀ (roots : List Digest256),
      Pr{let out ← runWithRandomPermutation (withQueryCost permutationCallCost
          (batchCommitmentWith queryPermutation roots))}[batchCalls roots.length < out.2] = 0
  challenges : ∀ (roots : List Digest256),
      Pr{let out ← runWithRandomPermutation (withQueryCost permutationCallCost
          (challengesWith queryPermutation roots))}[challengeCalls roots.length < out.2] = 0
  relation : ∀ (r : ℕ) (roots : Fin r → Digest256) (blobs : Fin r → Row),
      Pr{let out ← runWithRandomPermutation (withQueryCost permutationCallCost
          (relationWith queryPermutation roots blobs))}[relCalls r < out.2] = 0

end leanDA.Model

end
