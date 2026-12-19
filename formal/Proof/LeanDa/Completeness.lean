module

public import Model.ErasureCodeCommitment
public import Proof.LeanDa.Subspace

/-!
# Completeness of EIP-8479 LeanDA

For every permutation `π` of `KeccakState`:
1. Every column opening of a blob's Merkle commitment verifies (`verifyCell_openCell`);
2. For any batch size `r` and any `r` payloads, the encoded blobs satisfy `relationWith` at their
   per-blob Merkle roots (`completeness`).
-/

namespace LeanDa

open LeanVM.Semantics LeanVM.Protocol

@[expose] public section

private theorem climbWith_merklePath (π : KeccakState → KeccakState) :
    ∀ (d : ℕ) (nodeAt : ℕ → Id Digest256) (index : ℕ), index < 2 ^ d →
      Id.run (climbWith (fun x ↦ pure (π x)) (Id.run (nodeAt index)) index
        (Id.run (merklePathWith (fun x ↦ pure (π x)) d nodeAt index))) =
        Id.run (merkleRootWith (fun x ↦ pure (π x)) d nodeAt)
  | 0, nodeAt, index, h => by
    have : index = 0 := by omega
    subst this; rfl
  | d + 1, nodeAt, index, h => by
    have hdiv : index / 2 < 2 ^ d := by rw [pow_succ] at h; omega
    have hstep : Id.run (if index % 2 = 0 then
          nodeHashWith (fun x ↦ pure (π x)) (Id.run (nodeAt index)) (Id.run (nodeAt (sibling index)))
        else
          nodeHashWith (fun x ↦ pure (π x)) (Id.run (nodeAt (sibling index))) (Id.run (nodeAt index))) =
        Id.run (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt (index / 2)) := by
      unfold sibling merkleLevelUpWith
      split_ifs with heven
      · have h0 : 2 * (index / 2) = index := by omega
        rw [h0]; rfl
      · have h0 : 2 * (index / 2) = index - 1 := by omega
        have h1 : index - 1 + 1 = index := by omega
        rw [h0, h1]; rfl
    have hclimb : Id.run (climbWith (fun x ↦ pure (π x)) (Id.run (nodeAt index)) index
        (Id.run (merklePathWith (fun x ↦ pure (π x)) (d + 1) nodeAt index))) =
        Id.run (climbWith (fun x ↦ pure (π x))
          (Id.run (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt (index / 2))) (index / 2)
          (Id.run (merklePathWith (fun x ↦ pure (π x)) d (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt) (index / 2)))) := by
      simp only [merklePathWith, climbWith, Id.run_bind, Id.run_pure]
      rw [← hstep]
      split_ifs <;> rfl
    exact hclimb.trans (climbWith_merklePath π d (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt) (index / 2) hdiv)

private theorem merklePath_length (π : KeccakState → KeccakState) :
    ∀ (d : ℕ) (nodeAt : ℕ → Id Digest256) (index : ℕ),
      (Id.run (merklePathWith (fun x ↦ pure (π x)) d nodeAt index)).length = d
  | 0, _, _ => rfl
  | d + 1, nodeAt, index => by
    change (Id.run (merklePathWith (fun x ↦ pure (π x)) d
      (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt) (index / 2))).length + 1 = d + 1
    rw [merklePath_length π d]

private theorem mapFinM_id {α : Type} :
    ∀ {r : ℕ} (f : Fin r → Id α), Id.run (mapFinM f) = List.ofFn fun i ↦ Id.run (f i)
  | 0, _ => rfl
  | r + 1, f => by
    simp only [mapFinM, Id.run_bind, Id.run_pure, List.ofFn_succ, mapFinM_id]

/-- **EIP-8479 LeanDA is perfectly complete for every permutation `π`.** -/
theorem leanDa_complete : leanDA.Model.Complete := by
  intro π
  refine ⟨fun row col ↦ ?_, fun r messages ↦ ?_⟩
  · unfold verifyCellWith blobRoot openCell openCellWith
    have hlen : (Id.run (merklePathWith (fun x ↦ pure (π x)) merkleDepth
        (blobLeafWith (fun x ↦ pure (π x)) row) col.val)).length = merkleDepth :=
      merklePath_length π merkleDepth (blobLeafWith (fun x ↦ pure (π x)) row) col.val
    simp only [Id.run_bind, Id.run_pure, hlen, ne_eq, not_true_eq_false, ↓reduceIte, decide_eq_true_eq]
    have hleaf : Id.run (cellLeafWith (fun x ↦ pure (π x)) (rowCell row col)) =
        Id.run (blobLeafWith (fun x ↦ pure (π x)) row col.val) := by
      simp [blobLeafWith, col.isLt]
    rw [hleaf]
    exact climbWith_merklePath π merkleDepth (blobLeafWith (fun x ↦ pure (π x)) row) col.val col.isLt
  · unfold relationWith relationWithRoots
    simp only [Id.run_bind, Id.run_pure, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · rw [mapFinM_id]
      rfl
    · rw [batchMembershipCheck_eq_true]
      intro i
      exact ⟨rowMembershipCheck_of_isCodeword ⟨messages i, rfl⟩ _,
             rowMembershipCheck_of_isCodeword ⟨messages i, rfl⟩ _⟩

end

end LeanDa
