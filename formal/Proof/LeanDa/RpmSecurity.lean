module

public import Model.ErasureCodeCommitment
public import Proof.LeanDa.Costs
public import Proof.LeanDa.RomSecurity
public import Proof.Common.PiOnly
public import Proof.Common.Keccak

/-!
# Random-permutation-model security of leanDA

Transfers the random-oracle bounds of `Proof.LeanDa.RomSecurity` (`positionBinding_rom` and
`membershipSoundness_rom`) to the classical random permutation model (`RandomPermutationOracles`,
`runWithRandomPermutation`) via Keccak-256 indifferentiability (`Common.keccak256_transfer`):

* `leanDa_positionBinding`: `PositionBinding (fun Q ↦ ((Q : ℝ≥0∞) + 46) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255)`
* `leanDa_membershipSoundness`:
  `MembershipSound (fun r Q ↦ ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 230 + ((r : ℝ≥0∞) + 4) * ((Q : ℝ≥0∞) + relationCalls r) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256)`
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

namespace LeanDa.Rpm

open LeanDa LeanDa.Rom LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash leanDA.Model

/-! ## Embedding ROM algorithms into `KSpecH` and `RandomPermutationOracles` -/

/-- Embed `RomSpec` (coins + `H`) into `KSpecH` (coins + `H` + `π/π⁻¹` on lanes). -/
def hToK : QueryImpl RomSpec (OracleComp KSpecH)
  | .inl n => liftM (KSpecH.query (.inl n))
  | .inr m => liftM (KSpecH.query (.inr (.inl m)))

theorem relabel_compose_hToK : relabel ∘ₛ hToK = hEmbed (E := KRest) (C := KCap) := by
  funext t
  rcases t with n | m <;> simp [QueryImpl.apply_compose, relabel, hToK, hEmbed]

theorem simulateQ_relabel_hToK {α : Type} (X : OracleComp RomSpec α) :
    simulateQ relabel (simulateQ hToK X) = liftH (E := KRest) (C := KCap) X := by
  rw [← QueryImpl.simulateQ_compose, relabel_compose_hToK, liftH]

/-- Expanding `hToK` turns every `hRom m` into `keccak256OverPermutation m`. -/
def expandH : QueryImpl RomSpec (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr m => keccak256OverPermutation m

theorem expand_compose_hToK : expand ∘ₛ hToK = expandH := by
  funext t
  rcases t with n | m <;> simp [QueryImpl.apply_compose, expand, hToK, expandH]

theorem simulateQ_expand_hToK {α : Type} (X : OracleComp RomSpec α) :
    simulateQ expand (simulateQ hToK X) = simulateQ expandH X := by
  rw [← QueryImpl.simulateQ_compose, expand_compose_hToK]

/-! ## Bridging `With` (over `queryPermutation`) and `H` (over `hRom`) -/

private theorem expandH_hRom (m : List UInt8) :
    simulateQ expandH (hRom m) = keccak256OverPermutation m := by
  simp [hRom, expandH]

private theorem expandH_cellLeafH (cell : Cell) :
    simulateQ expandH (cellLeafH hRom cell) = Digest256.toBytes <$> cellLeafWith queryPermutation cell := by
  simp [cellLeafH, cellLeafWith, expandH_hRom, keccak256OverPermutation]

private theorem expandH_nodeHashH (a b : Digest256) :
    simulateQ expandH (nodeHashH hRom a.toBytes b.toBytes) =
      Digest256.toBytes <$> nodeHashWith queryPermutation a b := by
  simp [nodeHashH, nodeHashWith, expandH_hRom, keccak256OverPermutation, toBytes_toList]

private theorem expandH_climbH : ∀ (path : List Digest256) (leaf : Digest256) (q : ℕ),
    simulateQ expandH (climbH hRom leaf.toBytes q (path.map Digest256.toBytes)) =
      Digest256.toBytes <$> climbWith queryPermutation leaf q path
  | [], leaf, _ => by simp [climbH, climbWith]
  | s :: ss, leaf, q => by
    simp only [List.map_cons, climbH, climbWith]
    split_ifs <;>
      · simp only [simulateQ_bind, map_bind, expandH_nodeHashH, bind_map_left]
        exact bind_congr fun p ↦ expandH_climbH ss p (q / 2)

private theorem expandH_verifyCellH (com : Digest256) (col : Fin cellsPerRow)
    (cell : Cell) (op : CellOpening) :
    simulateQ expandH (verifyCellH hRom com.toBytes col cell (op.path.map Digest256.toBytes)) =
      verifyCellWith queryPermutation com col cell op := by
  simp only [verifyCellH, verifyCellWith, List.length_map]
  split_ifs
  · simp
  · simp only [simulateQ_bind, simulateQ_pure, expandH_cellLeafH, bind_map_left]
    refine bind_congr fun leaf ↦ ?_
    rw [expandH_climbH, bind_map_left]
    refine bind_congr fun root ↦ ?_
    have hinj : (root.toBytes = com.toBytes) ↔ (root = com) := toBytes_injective.eq_iff
    simp [hinj]

private theorem expandH_merkleRootH :
    ∀ (d : ℕ) (f : ℕ → OracleComp RomSpec DigestBytes) (g : ℕ → OracleComp RandomPermutationOracles Digest256),
      (∀ i, simulateQ expandH (f i) = Digest256.toBytes <$> g i) →
      simulateQ expandH (merkleRootH hRom d f) =
        Digest256.toBytes <$> merkleRootWith queryPermutation d g
  | 0, f, g, hfg => hfg 0
  | d + 1, f, g, hfg => by
    refine expandH_merkleRootH d (merkleLevelUpH hRom f) (merkleLevelUpWith queryPermutation g)
      fun i ↦ ?_
    simp only [merkleLevelUpH, merkleLevelUpWith, simulateQ_bind, map_bind, hfg, bind_map_left]
    refine bind_congr fun a ↦ bind_congr fun b ↦ ?_
    exact expandH_nodeHashH a b

private theorem expandH_blobRootH (row : Row) :
    simulateQ expandH (blobRootH hRom row) =
      Digest256.toBytes <$> blobRootWith queryPermutation row := by
  refine expandH_merkleRootH merkleDepth (blobLeafH hRom row) (blobLeafWith queryPermutation row)
    fun j ↦ ?_
  unfold blobLeafH blobLeafWith
  split_ifs <;> exact expandH_cellLeafH _

private theorem expandH_mapFinM_blobRootH :
    ∀ {r : ℕ} (blobs : Fin r → Row),
      simulateQ expandH (mapFinM fun i ↦ blobRootH hRom (blobs i)) =
        List.map Digest256.toBytes <$> (mapFinM fun i ↦ blobRootWith queryPermutation (blobs i))
  | 0, _ => by simp [mapFinM]
  | r + 1, blobs => by
    simp only [mapFinM, simulateQ_bind, simulateQ_pure, expandH_blobRootH, map_bind, map_pure,
      bind_map_left]
    refine bind_congr fun hd ↦ ?_
    rw [expandH_mapFinM_blobRootH (fun i ↦ blobs i.succ), bind_map_left]
    simp

private theorem expandH_batchCommitmentH (roots : List Digest256) :
    simulateQ expandH (batchCommitmentH hRom (roots.map Digest256.toBytes)) =
      Digest256.toBytes <$> batchCommitmentWith queryPermutation roots := by
  simp [batchCommitmentH, batchCommitmentWith, expandH_hRom, keccak256OverPermutation,
    encodeRootsBytes_map_toBytes]

private theorem expandH_challengeSeedH (roots : List Digest256) :
    simulateQ expandH (challengeSeedH hRom (roots.map Digest256.toBytes)) =
      Digest256.toBytes <$> challengeSeedWith queryPermutation roots := by
  simp [challengeSeedH, challengeSeedWith, expandH_hRom, keccak256OverPermutation,
    encodeRootsBytes_map_toBytes]

private theorem expandH_relationH {r : ℕ} (roots : Fin r → Digest256) (blobs : Fin r → Row) :
    simulateQ expandH (relationH hRom (fun i ↦ (roots i).toBytes) blobs) =
      (fun res : Bool × List Digest256 ↦ (res.1, res.2.map Digest256.toBytes)) <$>
        relationWithRoots queryPermutation roots blobs := by
  have hofFn : (List.ofFn fun i : Fin r ↦ (roots i).toBytes) = (List.ofFn roots).map Digest256.toBytes := by
    simp [List.map_ofFn, Function.comp_def]
  simp only [relationH, relationWithRoots, challengesWith, hofFn, simulateQ_bind, simulateQ_pure,
    expandH_batchCommitmentH, expandH_challengeSeedH, expandH_mapFinM_blobRootH, bind_map_left,
    map_bind, map_pure, bind_assoc, pure_bind]
  refine bind_congr fun expBatch ↦ bind_congr fun seed ↦ bind_congr fun actRoots ↦ ?_
  refine bind_congr fun actBatch ↦ ?_
  have hinj : (actBatch.toBytes = expBatch.toBytes) ↔ (actBatch = expBatch) := toBytes_injective.eq_iff
  simp [hinj, digestOfBytes_toBytes]

/-! ## Weight preservation through `advS` -/

private theorem queryCost_keccakPadding_eq_permCallsB :
    queryCost (Dg := DigestBytes) keccakPadding = permCallsB := by
  funext t
  rcases t with n | m | q
  · rfl
  · exact keccakPad_length m
  · rfl

private theorem isWeightBound_liftM_unif {α : Type} (c : ProbComp α) :
    QueryCostAtMost (liftM c : OracleComp RomSpec α) romHashWeight 0 := by
  induction c using OracleComp.inductionOn with
  | pure a => exact isWeightBound_pure _ _ _
  | query_bind n k ih =>
    change QueryCostAtMost (liftM (RomSpec.query (.inl n)) >>= fun u ↦ (liftM (k u) : OracleComp RomSpec α))
      romHashWeight 0
    exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨le_rfl, fun u ↦ ih u⟩

private theorem isWeightBound_rootedAnswer (β : List KBlock) :
    QueryCostAtMost (rootedAnswer (C := KCap) keccakPadding β) romHashWeight 1 := by
  unfold rootedAnswer
  cases keccakPadding.unpad β with
  | none =>
    exact (isWeightBound_liftM_unif _).mono (Nat.zero_le 1)
  | some m =>
    have hq : QueryCostAtMost
        (((roSpec (List UInt8) DigestBytes).query m : OracleComp RomSpec DigestBytes))
        romHashWeight 1 := isWeightBound_query romHashWeight (.inr m)
    exact (hq.bind fun _ ↦ (isWeightBound_liftM_unif _).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono (by omega)

private theorem isWeightBound_idealImpl_step (t : KSpecB.Domain)
    (σ : SimState DigestBytes KRest KCap) :
    QueryCostAtMost ((idealImpl keccakPadding t).run σ) romHashWeight
      (queryCost (Dg := DigestBytes) keccakPadding t) := by
  rcases t with n | m | q
  · simp only [idealImpl, StateT.run_monadLift, monadLift_self, queryCost]
    exact (isWeightBound_liftM_unif _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [idealImpl, StateT.run_monadLift, monadLift_self, queryCost, keccakPad_length]
    have hq : QueryCostAtMost
        (((roSpec (List UInt8) DigestBytes).query m : OracleComp RomSpec DigestBytes))
        romHashWeight 1 := isWeightBound_query romHashWeight (.inr m)
    exact (hq.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)
  · simp only [idealImpl, queryCost]
    cases q with
    | forward x =>
      simp only [simulator, StateT.run_mk]
      cases forwardLookup σ.edges x with
      | some y => exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le 1)
      | none =>
        cases chainOf σ.chains x with
        | some p =>
          exact ((isWeightBound_rootedAnswer _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)
        | none =>
          exact ((isWeightBound_liftM_unif _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.zero_le 1)
    | inverse y =>
      simp only [simulator, StateT.run_mk]
      cases inverseLookup σ.edges y with
      | some x => exact (isWeightBound_pure _ _ 0).mono (Nat.zero_le 1)
      | none =>
        exact ((isWeightBound_liftM_unif _).bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.zero_le 1)

private theorem isWeightBound_of_liftH {α : Type} (X : OracleComp RomSpec α) (Q : ℕ)
    (h : QueryCostAtMost (liftH (E := KRest) (C := KCap) X)
      (queryCost (Dg := DigestBytes) keccakPadding) Q) :
    QueryCostAtMost X romHashWeight Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => exact isWeightBound_pure _ _ _
  | query_bind t k ih =>
    simp only [liftH, simulateQ_query_bind] at h
    rw [isWeightBound_query_bind_iff]
    rcases t with n | m
    · change QueryCostAtMost (liftM (KSpecB.query (.inl n)) >>= fun u ↦ liftH (E := KRest) (C := KCap) (k u))
        (queryCost (Dg := DigestBytes) keccakPadding) Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨Nat.zero_le Q, fun u ↦ ih u Q (by simpa [queryCost] using h.2 u)⟩
    · change QueryCostAtMost (liftM (KSpecB.query (.inr (.inl m))) >>= fun u ↦ liftH (E := KRest) (C := KCap) (k u))
        (queryCost (Dg := DigestBytes) keccakPadding) Q at h
      rw [isWeightBound_query_bind_iff] at h
      have hcost : 1 ≤ queryCost (Dg := DigestBytes) (St := SpState DigestBytes KRest KCap)
          keccakPadding (.inr (.inl m)) := by
        simp [queryCost, keccakPad_length]
      refine ⟨by simp only [romHashWeight]; omega, fun u ↦ ?_⟩
      exact (ih u _ (h.2 u)).mono (by simp only [romHashWeight]; omega)

private theorem isWeightBound_simulateQ_idealImpl_bind {α β : Type}
    (A : OracleComp KSpecB α) (post : α → OracleComp RomSpec β)
    (σ : SimState DigestBytes KRest KCap) (Q : ℕ)
    (h : QueryCostAtMost (A >>= fun a ↦ liftH (E := KRest) (C := KCap) (post a))
      (queryCost (Dg := DigestBytes) keccakPadding) Q) :
    QueryCostAtMost ((simulateQ (idealImpl keccakPadding) A).run σ >>= fun z ↦ post z.1)
      romHashWeight Q := by
  induction A using OracleComp.inductionOn generalizing σ Q with
  | pure a =>
    simp only [pure_bind, simulateQ_pure, StateT.run_pure] at h ⊢
    exact isWeightBound_of_liftH (post a) Q h
  | query_bind t k ih =>
    rw [bind_assoc, isWeightBound_query_bind_iff] at h
    simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
    have hstep := isWeightBound_idealImpl_step t σ
    have hrest := hstep.bind fun w ↦ ih w.1 w.2 (Q - queryCost (Dg := DigestBytes) keccakPadding t) (h.2 w.1)
    exact hrest.mono (by have := h.1; omega)

theorem isWeightBound_advS_bind {α β : Type}
    (A : OracleComp KSpecB α) (post : α → OracleComp RomSpec β) (Q : ℕ)
    (h : QueryCostAtMost (A >>= fun a ↦ liftH (E := KRest) (C := KCap) (post a))
      (queryCost (Dg := DigestBytes) keccakPadding) Q) :
    QueryCostAtMost (advS keccakPadding KState.zero A >>= post) romHashWeight Q := by
  unfold advS
  rw [StateT.run'_eq, bind_map_left]
  exact isWeightBound_simulateQ_idealImpl_bind A post (SimState.init KState.zero) Q h

theorem isWeightBound_advS {α : Type} (A : OracleComp KSpecB α) (Q : ℕ)
    (h : QueryCostAtMost A (queryCost (Dg := DigestBytes) keccakPadding) Q) :
    QueryCostAtMost (advS keccakPadding KState.zero A) romHashWeight Q := by
  have h' : QueryCostAtMost (A >>= fun a ↦ liftH (E := KRest) (C := KCap) (pure a))
      (queryCost (Dg := DigestBytes) keccakPadding) Q := by
    simpa [liftH] using h
  simpa using isWeightBound_advS_bind A pure Q h'

/-! ## Headline RPM theorems -/

/-- **Per-blob position binding in the random permutation model**:
`Pr[positionBindingGame adversary = true] ≤ (Q + 46)^2 / 2^255`. -/
theorem leanDa_positionBinding :
    PositionBinding (fun Q ↦ ((Q : ℝ≥0∞) + 46) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255) := by
  intro adversary Q hQ
  have hQ_game : QueryCostAtMost (positionBindingGame adversary) permutationCallCost (Q + 46) := by
    unfold positionBindingGame
    exact (hQ.bind fun ⟨com, col, cell, op, cell', op'⟩ ↦
      (leanDA.Proof.verifyCellWith_cost com col cell op).bind fun _ ↦
        (leanDA.Proof.verifyCellWith_cost com col cell' op').bind fun _ ↦
          isWeightBound_pure _ _ 0).mono (by omega)
  let Q' : ℕ := Q + 46
  let mapOut :
      Digest256 × Fin cellsPerRow × Cell × CellOpening × Cell × CellOpening →
      DigestBytes × Fin cellsPerRow × Cell × List DigestBytes × Cell × List DigestBytes :=
    fun (com, col, cell, op, cell', op') ↦
      (com.toBytes, col, cell, op.path.map Digest256.toBytes, cell', op'.path.map Digest256.toBytes)
  let A_H : OracleComp KSpecH _ := mapOut <$> simulateQ embed adversary
  let G_H : OracleComp KSpecH Bool := A_H >>= fun out ↦ simulateQ hToK (posBindingPostH out)
  -- `simulateQ expand G_H = positionBindingGame adversary`
  have hexp : simulateQ expand G_H = positionBindingGame adversary := by
    simp only [G_H, A_H, simulateQ_bind, simulateQ_expand_embed, bind_map_left,
      simulateQ_expand_hToK, posBindingPostH, positionBindingGame, mapOut]
    refine bind_congr fun ⟨com, col, cell, op, cell', op'⟩ ↦ ?_
    simp only [simulateQ_pure, expandH_verifyCellH]
  have hQ_H : QueryCostAtMost G_H permCallsH Q' :=
    (isWeightBound_expand_iff G_H Q').mp (hexp.symm ▸ hQ_game)
  -- Relabel `G_H` to bytes (`rpmGame`)
  let A_B : OracleComp KSpecB _ := simulateQ relabel A_H
  have hrel : simulateQ relabel G_H =
      rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ posBindingPostH) := by
    simp only [G_H, A_B, rpmGame, liftH, simulateQ_bind, simulateQ_pure, pure_bind,
      simulateQ_relabel_hToK]
  have hQ_B : QueryCostAtMost
      (rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ posBindingPostH))
      (queryCost (Dg := DigestBytes) keccakPadding) Q' := by
    rw [queryCost_keccakPadding_eq_permCallsB, ← hrel]
    exact isWeightBound_relabel hQ_H
  -- Transfer RPM → ROM via `keccak256_transfer`
  have hdist : runWithRandomPermutation (positionBindingGame adversary) =ᵈ
      realGame keccakPadding KState.zero
        (rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ posBindingPostH)) := by
    rw [← hexp, runK_expand, ← runKB, ← hrel]
    exact runK_relabel G_H
  rw [hdist.prEvent_eq]
  have htr := (keccak256_transfer (pure ()) (fun _ ↦ A_B) (fun _ ↦ posBindingPostH) Q' hQ_B
    (fun b ↦ b = true)).1
  have hQ_rom : QueryCostAtMost (advS keccakPadding KState.zero A_B >>= posBindingPostH)
      romHashWeight Q' := by
    refine isWeightBound_advS_bind A_B posBindingPostH Q' ?_
    simpa [rpmGame, liftH] using hQ_B
  have hrom := positionBinding_rom (advS keccakPadding KState.zero A_B) Q' hQ_rom
  simp only [pure_bind] at htr
  let G_real := realGame keccakPadding KState.zero
    (rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ posBindingPostH))
  have h509 : (Q' : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (Q' : ℝ≥0∞) ^ 2 / 2 ^ 256 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)) _
  calc Pr{let a ← G_real}[a = true]
      ≤ Pr{let a ← romRun (advS keccakPadding KState.zero A_B >>= posBindingPostH)}[a = true] +
          (Q' : ℝ≥0∞) ^ 2 / 2 ^ 509 := htr
    _ ≤ (Q' : ℝ≥0∞) ^ 2 / 2 ^ 256 + (Q' : ℝ≥0∞) ^ 2 / 2 ^ 509 :=
        add_le_add_left hrom _
    _ ≤ (Q' : ℝ≥0∞) ^ 2 / 2 ^ 256 + (Q' : ℝ≥0∞) ^ 2 / 2 ^ 256 :=
        add_le_add_right h509 _
    _ = ((Q : ℝ≥0∞) + 46) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255 := by
        rw [← ENNReal.add_div, ← two_mul, show (2 : ℝ≥0∞) ^ 256 = 2 * 2 ^ 255 by rw [← pow_succ'],
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num), div_eq_mul_inv, ENNReal.inv_pow]
        simp [Q']

/-- **Batch committed membership soundness in the random permutation model**:
for any batch size `r` and adversary making at most `Q` permutation calls,
`Pr[out.accepted = true ∧ (¬ IsCodewordBatch out.blobs ∨ out.rootsMatch = false)] ≤ (Q + 1) / 2^230 + (r + 4) * (Q + relationCalls r)^2 / 2^256`. -/
theorem leanDa_membershipSoundness :
    MembershipSound (fun r Q ↦
      ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 230 +
        ((r : ℝ≥0∞) + 4) * ((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256) := by
  intro r adversary Q hQ
  let mapOut : ((Fin r → Digest256) × (Fin r → Row)) → ((Fin r → DigestBytes) × (Fin r → Row)) :=
    fun (roots, blobs) ↦ (fun i ↦ (roots i).toBytes, blobs)
  let A_H : OracleComp KSpecH _ := mapOut <$> simulateQ embed adversary
  let G_H : OracleComp KSpecH (MembershipResult r) :=
    A_H >>= fun out ↦ simulateQ hToK (memPostH out)
  have hexp : simulateQ expand G_H = membershipGame r adversary := by
    simp only [G_H, A_H, simulateQ_bind, simulateQ_expand_embed, bind_map_left,
      simulateQ_expand_hToK, memPostH, membershipGame, mapOut]
    refine bind_congr fun ⟨roots, blobs⟩ ↦ ?_
    simp only [simulateQ_pure, expandH_relationH, bind_map_left]
    refine bind_congr fun res ↦ ?_
    have hofFn : (List.ofFn fun i : Fin r ↦ (roots i).toBytes) = (List.ofFn roots).map Digest256.toBytes := by
      simp [List.map_ofFn, Function.comp_def]
    have hinj : (res.2.map Digest256.toBytes = (List.ofFn roots).map Digest256.toBytes) ↔
        (res.2 = List.ofFn roots) := (List.map_injective_iff.mpr toBytes_injective).eq_iff
    simp only [hofFn, hinj]
  -- Bound `A_H` in `permCallsH` by `Q`
  have hA_H : QueryCostAtMost A_H permCallsH Q := by
    refine (isWeightBound_expand_iff A_H Q).mp ?_
    simp only [A_H, simulateQ_map, simulateQ_expand_embed]
    rw [map_eq_bind_pure_comp]
    exact hQ.bind fun _ ↦ isWeightBound_pure _ _ 0
  -- Bound `G_H` in `permCallsH` by `Q + relationCalls r`
  have hPost_H : ∀ out : (Fin r → DigestBytes) × (Fin r → Row),
      QueryCostAtMost (simulateQ hToK (memPostH out)) permCallsH (relationCalls r) := fun out ↦ by
    have hcost : QueryCostAtMost (memPostH out) romPermWeight (relationCalls r) := by
      unfold memPostH
      exact (rom_relationH_cost out.1 out.2).2.1.bind fun _ ↦ isWeightBound_pure _ _ 0
    have hgen : ∀ {α : Type} (X : OracleComp RomSpec α) (c : ℕ),
        QueryCostAtMost X romPermWeight c → QueryCostAtMost (simulateQ hToK X) permCallsH c := by
      intro α X
      induction X using OracleComp.inductionOn with
      | pure a => intro _ _; exact isWeightBound_pure _ _ _
      | query_bind t k ih =>
        intro c hc
        rw [isWeightBound_query_bind_iff] at hc
        rw [simulateQ_query_bind]
        rcases t with n | m
        · exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨Nat.zero_le c, fun u ↦ ih u c (hc.2 u)⟩
        · exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨hc.1, fun u ↦ ih u _ (hc.2 u)⟩
    exact hgen (memPostH out) (relationCalls r) hcost
  have hG_H : QueryCostAtMost G_H permCallsH (Q + relationCalls r) :=
    hA_H.bind hPost_H
  -- Relabel to bytes
  let A_B : OracleComp KSpecB _ := simulateQ relabel A_H
  have hrel : simulateQ relabel G_H =
      rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ memPostH) := by
    simp only [G_H, A_B, rpmGame, liftH, simulateQ_bind, simulateQ_pure, pure_bind,
      simulateQ_relabel_hToK]
  have hA_B : QueryCostAtMost A_B (queryCost (Dg := DigestBytes) keccakPadding) Q := by
    rw [queryCost_keccakPadding_eq_permCallsB]
    exact isWeightBound_relabel hA_H
  have hG_B : QueryCostAtMost
      (rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ memPostH))
      (queryCost (Dg := DigestBytes) keccakPadding) (Q + relationCalls r) := by
    rw [queryCost_keccakPadding_eq_permCallsB, ← hrel]
    exact isWeightBound_relabel hG_H
  -- Transfer RPM → ROM
  have hdist : runWithRandomPermutation (membershipGame r adversary) =ᵈ
      realGame keccakPadding KState.zero
        (rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ memPostH)) := by
    rw [← hexp, runK_expand, ← runKB, ← hrel]
    exact runK_relabel G_H
  rw [hdist.prEvent_eq]
  have htr := (keccak256_transfer (pure ()) (fun _ ↦ A_B) (fun _ ↦ memPostH)
    (Q + relationCalls r) hG_B (fun out ↦ out.accepted = true ∧ (¬ IsCodewordBatch out.blobs ∨ out.rootsMatch = false))).1
  have hrom := membershipSoundness_rom r (advS keccakPadding KState.zero A_B) Q
    (isWeightBound_advS A_B Q hA_B)
  simp only [pure_bind] at htr
  -- Combine arithmetic cleanly:
  -- 1. `(2^13 - 1)^2 / 2^256 ≤ 1 / 2^230`
  have h230 : (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256) ≤ (2 : ℝ≥0∞)⁻¹ ^ 230 := by
    have hnum : (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2) ≤ 2 ^ 26 := by
      have h1 : (2 ^ 13 - 1 : ℕ) ^ 2 ≤ 2 ^ 26 := by norm_num
      exact_mod_cast h1
    calc (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256)
        ≤ (2 : ℝ≥0∞) ^ 26 / 2 ^ 256 := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ 230 := by
          calc (2 : ℝ≥0∞) ^ 26 / 2 ^ 256
              = (2 ^ 26 * 1) / (2 ^ 26 * 2 ^ 230) := by rw [mul_one, ← pow_add]
            _ = (2 : ℝ≥0∞)⁻¹ ^ 230 := by
                rw [ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num), one_div, ENNReal.inv_pow]
  -- 2. `relationHashCalls r ≤ relationCalls r`
  have hrelLe : relationHashCalls r ≤ relationCalls r := by
    unfold relationHashCalls relationCalls; omega
  have hK : ((Q + relationHashCalls r : ℕ) : ℝ≥0∞) ≤ ((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) := by
    have : Q + relationHashCalls r ≤ Q + relationCalls r := by omega
    exact_mod_cast this
  have h509 : (((Q + relationCalls r : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 509 ≤
      (((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2) / 2 ^ 256 := by
    rw [Nat.cast_add]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) _
  let G_real := realGame keccakPadding KState.zero
    (rpmGame (E := KRest) (C := KCap) (pure ()) (fun _ ↦ A_B) (fun _ ↦ memPostH))
  calc Pr{let a ← G_real}[
        a.accepted = true ∧ (¬ IsCodewordBatch a.blobs ∨ a.rootsMatch = false)]
      ≤ Pr{let a ← romRun (advS keccakPadding KState.zero A_B >>= memPostH)}[
          a.accepted = true ∧ (¬ IsCodewordBatch a.blobs ∨ a.rootsMatch = false)] +
          (((Q + relationCalls r : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 509 := htr
    _ ≤ (((r + 3 : ℕ) : ℝ≥0∞) * ((Q + relationHashCalls r : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256 +
          ((Q + 1 : ℕ) : ℝ≥0∞) * (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256)) +
          (((Q + relationCalls r : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 509 := add_le_add hrom le_rfl
    _ ≤ (((r + 3 : ℕ) : ℝ≥0∞) * ((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2 / 2 ^ 256 +
          ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 230) +
          (((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2) / 2 ^ 256 := by
        refine add_le_add (add_le_add ?_ ?_) h509
        · gcongr
        · rw [Nat.cast_add, Nat.cast_one]
          gcongr
    _ = ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 230 +
          ((r : ℝ≥0∞) + 4) * ((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        rw [Nat.cast_add, show ((3 : ℕ) : ℝ≥0∞) = 3 by rfl]
        simp only [div_eq_mul_inv, ENNReal.inv_pow]
        generalize (2 : ℝ≥0∞)⁻¹ ^ 256 = c256
        generalize (2 : ℝ≥0∞)⁻¹ ^ 230 = c230
        ring

end LeanDa.Rpm

end
