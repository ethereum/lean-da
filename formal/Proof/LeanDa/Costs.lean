module

public import Model.Costs
public import Proof.Common.CostCombinators
public import Proof.LeanDa.RomSecurity

/-!
# Worst-case Keccak-f[1600] permutation costs of EIP-8479 LeanDA's honest operations

- `verifyCellWith` (on a 7-sibling opening): at most `23` permutations (`16` for the 2,052-byte
  domain-prefixed cell + `7` Merkle siblings).
- `blobRootWith`: at most `2,175` permutations (`128 × 16 + 127` per blob).
- `batchCommitmentWith` (on `r` blob roots): at most `(32 * r + 12) / 136 + 1` permutations.
- `challengesWith` (on `r` blob roots): at most `(32 * r + 12) / 136 + 1` permutations.
- `relationWith` (on `r` blobs): at most `relationCalls r = 2,175 * r + 3 * ((32 * r + 12) / 136 + 1)`
  permutations.
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

namespace leanDA.Proof

open leanDA.Model LeanDa LeanDa.Rom LeanVM.Protocol LeanVM.Protocol.KeccakHash

private theorem withQueryCost_le_of_queryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {α : Type} {cost : ι → ℕ} {oa : OracleComp spec α} {B : ℕ}
    (h : QueryCostAtMost oa cost B) :
    ∀ out ∈ support (withQueryCost cost oa), out.2 ≤ B := by
  induction oa using OracleComp.inductionOn generalizing B with
  | pure a =>
    intro out hout
    simp [withQueryCost] at hout
    subst hout
    exact Nat.zero_le B
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    intro out hout
    simp only [withQueryCost, OracleComp.construct_query_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨u, _, r, hr, rfl⟩ := hout
    have hrle := ih u (h.2 u) r hr
    omega

private theorem prEvent_withQueryCost_gt_eq_zero {α : Type}
    {oa : OracleComp RandomPermutationOracles α} {B : ℕ}
    (h : QueryCostAtMost oa permutationCallCost B) :
    Pr{let out ← runWithRandomPermutation (withQueryCost permutationCallCost oa)}[B < out.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun out hout ↦
    Nat.not_lt.mpr (withQueryCost_le_of_queryCostAtMost h out
      (support_simulateQ_run'_subset lazyRandomPermutationOracles _ [] hout))

private theorem cellLeafWith_cost (cell : Cell) :
    QueryCostAtMost (cellLeafWith queryPermutation cell) permutationCallCost 16 := by
  unfold cellLeafWith
  have h := keccak256With_cost (merkleLeafDomain ++ cellBytes cell)
  have hl : (merkleLeafDomain ++ cellBytes cell).length = 2052 := by
    rw [List.length_append, cellBytes_length]; rfl
  rwa [hl] at h

private theorem nodeHashWith_cost (a b : Digest256) :
    QueryCostAtMost (nodeHashWith queryPermutation a b) permutationCallCost 1 := by
  unfold nodeHashWith
  have h := keccak256With_cost (merkleNodeDomain ++ digestBytes a ++ digestBytes b)
  have hl : (merkleNodeDomain ++ digestBytes a ++ digestBytes b).length = 68 := by
    simp [merkleNodeDomain, digestBytes_length]
  rwa [hl] at h

private theorem climbWith_cost (node : Digest256) (q : ℕ) (ss : List Digest256) :
    QueryCostAtMost (climbWith queryPermutation node q ss) permutationCallCost ss.length := by
  induction ss generalizing node q with
  | nil => exact isWeightBound_pure _ _ _
  | cons s ss ih =>
    simp only [climbWith, List.length_cons]
    split_ifs
    · have hres := (nodeHashWith_cost node s).bind fun p ↦ ih p (q / 2)
      rwa [Nat.add_comm] at hres
    · have hres := (nodeHashWith_cost s node).bind fun p ↦ ih p (q / 2)
      rwa [Nat.add_comm] at hres

private theorem verifyCellWith_cost (commitment : Digest256) (col : Fin cellsPerRow)
    (cell : Cell) (opening : CellOpening) :
    QueryCostAtMost (verifyCellWith queryPermutation commitment col cell opening)
      permutationCallCost 23 := by
  unfold verifyCellWith
  split_ifs with hne
  · exact isWeightBound_pure _ _ 23
  · have hlen : opening.path.length = merkleDepth := Decidable.of_not_not hne
    have h2 : ∀ d, QueryCostAtMost (climbWith queryPermutation d col.val opening.path)
        permutationCallCost 7 := fun d ↦ by
      have h := climbWith_cost d col.val opening.path
      rwa [hlen] at h
    exact (cellLeafWith_cost cell).bind fun d ↦ (h2 d).bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem merkleRootWith_cost (d : ℕ)
    (nodeAt : ℕ → OracleComp RandomPermutationOracles Digest256)
    (leafCost : ℕ) (hleaf : ∀ i, QueryCostAtMost (nodeAt i) permutationCallCost leafCost) :
    QueryCostAtMost (merkleRootWith queryPermutation d nodeAt) permutationCallCost
      (2 ^ d * leafCost + (2 ^ d - 1)) := by
  induction d generalizing nodeAt leafCost with
  | zero => simpa [merkleRootWith] using hleaf 0
  | succ d ih =>
    simp only [merkleRootWith]
    have hup : ∀ i, QueryCostAtMost (merkleLevelUpWith queryPermutation nodeAt i)
        permutationCallCost (2 * leafCost + 1) := fun i ↦ by
      unfold merkleLevelUpWith
      have hres := (hleaf (2 * i)).bind fun a ↦
        (hleaf (2 * i + 1)).bind fun b ↦ nodeHashWith_cost a b
      exact hres.mono (by omega)
    have h := ih (merkleLevelUpWith queryPermutation nodeAt) (2 * leafCost + 1) hup
    have hEq : 2 ^ d * (2 * leafCost + 1) + (2 ^ d - 1) =
        2 ^ (d + 1) * leafCost + (2 ^ (d + 1) - 1) := by
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2]
      omega
    rwa [hEq] at h

private theorem dite_cellLeafWith_cost {p : Prop} [Decidable p]
    (c1 : p → Cell) (c2 : ¬ p → Cell) :
    QueryCostAtMost (if h : p then cellLeafWith queryPermutation (c1 h)
      else cellLeafWith queryPermutation (c2 h)) permutationCallCost 16 := by
  split_ifs
  · exact cellLeafWith_cost (c1 _)
  · exact cellLeafWith_cost (c2 _)

private theorem blobRootWith_cost (row : Row) :
    QueryCostAtMost (blobRootWith queryPermutation row) permutationCallCost 2175 := by
  unfold blobRootWith
  have hleaf : ∀ j, QueryCostAtMost (blobLeafWith queryPermutation row j) permutationCallCost 16 := fun j ↦
    dite_cellLeafWith_cost (fun h ↦ rowCell row ⟨j, h⟩) (fun _ ↦ fun _ ↦ 0)
  exact (merkleRootWith_cost merkleDepth (blobLeafWith queryPermutation row) 16 hleaf).mono (by decide)

private theorem batchCommitmentWith_cost (roots : List Digest256) :
    QueryCostAtMost (batchCommitmentWith queryPermutation roots) permutationCallCost
      ((32 * roots.length + 12) / 136 + 1) := by
  unfold batchCommitmentWith
  have h := keccak256With_cost (blobBatchDomain ++ encodeBlobCommitments roots)
  have hl : (blobBatchDomain ++ encodeBlobCommitments roots).length = 32 * roots.length + 12 := by
    rw [List.length_append, encodeBlobCommitments_length]; dsimp [blobBatchDomain]; omega
  rwa [hl] at h

private theorem challengesWith_cost (roots : List Digest256) :
    QueryCostAtMost (challengesWith queryPermutation roots) permutationCallCost
      ((32 * roots.length + 12) / 136 + 1) := by
  unfold challengesWith challengeSeedWith
  have h := keccak256With_cost (challengeDomain ++ encodeBlobCommitments roots)
  have hl : (challengeDomain ++ encodeBlobCommitments roots).length = 32 * roots.length + 12 := by
    rw [List.length_append, encodeBlobCommitments_length]; dsimp [challengeDomain]; omega
  rw [hl] at h
  exact h.bind fun _ ↦ isWeightBound_pure _ _ 0

private theorem mapFinM_blobRootWith_cost {r : ℕ} (blobs : Fin r → Row) :
    QueryCostAtMost (mapFinM fun i ↦ blobRootWith queryPermutation (blobs i))
      permutationCallCost (2175 * r) := by
  induction r with
  | zero => exact isWeightBound_pure _ _ _
  | succ r ih =>
    unfold mapFinM
    exact ((blobRootWith_cost (blobs 0)).bind fun _ ↦
      (ih (fun i ↦ blobs i.succ)).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)

private theorem mapFinM_blobRootWith_length {r : ℕ} (blobs : Fin r → Row) (xs : List Digest256)
    (hxs : xs ∈ support (mapFinM fun i ↦ blobRootWith queryPermutation (blobs i))) :
    xs.length = r := by
  induction r generalizing xs with
  | zero =>
    simp only [mapFinM, support_pure, Set.mem_singleton_iff] at hxs
    subst hxs; rfl
  | succ r ih =>
    simp only [mapFinM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hxs
    obtain ⟨_, _, tl, htl, rfl⟩ := hxs
    simp [ih (fun i ↦ blobs i.succ) tl htl]

private theorem relationWith_cost (r : ℕ) (roots : Fin r → Digest256) (blobs : Fin r → Row) :
    QueryCostAtMost (relationWith queryPermutation roots blobs) permutationCallCost
      (relationCalls r) := by
  unfold relationWith relationWithRoots
  simp only [bind_assoc, pure_bind]
  have h1 := batchCommitmentWith_cost (List.ofFn roots)
  have h2 := challengesWith_cost (List.ofFn roots)
  rw [List.length_ofFn] at h1 h2
  refine (h1.bind fun _ ↦ h2.bind fun _ ↦
    (mapFinM_blobRootWith_cost blobs).bind_of_support fun xs hxs ↦
      (mapFinM_blobRootWith_length blobs xs hxs ▸ batchCommitmentWith_cost xs).bind fun _ ↦
        isWeightBound_pure _ _ 0).mono ?_
  unfold relationCalls; omega

/-- Worst-case permutation-call costs of EIP-8479 LeanDA's honest operations. -/
theorem costsAtMost :
    CostsAtMost 23 2175
      (fun r ↦ (32 * r + 12) / 136 + 1)
      (fun r ↦ (32 * r + 12) / 136 + 1)
      relationCalls where
  verifyCell commitment col cell opening :=
    prEvent_withQueryCost_gt_eq_zero (verifyCellWith_cost commitment col cell opening)
  blobRoot row :=
    prEvent_withQueryCost_gt_eq_zero (blobRootWith_cost row)
  batchCommitment roots :=
    prEvent_withQueryCost_gt_eq_zero (batchCommitmentWith_cost roots)
  challenges roots :=
    prEvent_withQueryCost_gt_eq_zero (challengesWith_cost roots)
  relation r roots blobs :=
    prEvent_withQueryCost_gt_eq_zero (relationWith_cost r roots blobs)

end leanDA.Proof

end
