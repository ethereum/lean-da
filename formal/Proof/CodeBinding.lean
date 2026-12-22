module

public import Proof.PositionBinding
public import Proof.ChallengeCost
public import Proof.Logging

@[expose] public section

/-!
# Code binding from knowledge soundness and collision resistance

A code-binding adversary returns the Merkle roots of the blobs, a proof, and cells with their
openings. Its knowledge-soundness reduction returns the statement of the roots and the proof; the
extractor, run on them and the log of the reduction's calls of `π` and `π⁻¹`, returns blobs. When
the adversary wins, one of four events holds:
- the extracted blobs are not a witness: the knowledge-soundness reduction wins;
- they are, but their roots are not the adversary's: their batch commitments collide;
- the roots are the adversary's, but an opened cell is not the blob's cell there: the two Merkle
  paths to the blob's root pass a collision;
- every opened cell is the blob's, so, as the cells are not consistent with the code, some blob is
  not a codeword, yet it passes the membership check for every challenge (`membershipBreak`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CodeBinding

open leanDA.Model leanDA.Games Bytes PositionBinding
open LeanVM.Protocol (Digest)
open LeanVM.Semantics (keccakF1600)
open LeanVM.Protocol.KeccakHash (hashKeccak hashWith)

/-! ## Merkle openings of a blob verify -/

theorem climbWith_merklePath (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState) :
    ∀ (d : ℕ) (nodeAt : ℕ → Id Digest) (index : ℕ), index < 2 ^ d →
      Id.run (climbWith (fun x ↦ pure (π x)) (Id.run (nodeAt index)) index
        (Id.run (merklePathWith (fun x ↦ pure (π x)) d nodeAt index))) =
        Id.run (merkleRootWith (fun x ↦ pure (π x)) d nodeAt)
  | 0, nodeAt, index, h => by
    have : index = 0 := by omega
    subst this; rfl
  | d + 1, nodeAt, index, h => by
    have hdiv : index / 2 < 2 ^ d := by rw [pow_succ] at h; omega
    have hstep : Id.run (if index % 2 = 0 then
          nodeHashWith (fun x ↦ pure (π x)) (Id.run (nodeAt index))
            (Id.run (nodeAt (sibling index)))
        else
          nodeHashWith (fun x ↦ pure (π x)) (Id.run (nodeAt (sibling index)))
            (Id.run (nodeAt index))) =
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
          (Id.run (merklePathWith (fun x ↦ pure (π x)) d
            (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt) (index / 2)))) := by
      simp only [merklePathWith, climbWith, Id.run_bind, Id.run_pure]
      rw [← hstep]
      split_ifs <;> rfl
    exact hclimb.trans (climbWith_merklePath π d (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt)
      (index / 2) hdiv)

theorem merklePath_length (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState) :
    ∀ (d : ℕ) (nodeAt : ℕ → Id Digest) (index : ℕ),
      (Id.run (merklePathWith (fun x ↦ pure (π x)) d nodeAt index)).length = d
  | 0, _, _ => rfl
  | d + 1, nodeAt, index => by
    change (Id.run (merklePathWith (fun x ↦ pure (π x)) d
      (merkleLevelUpWith (fun x ↦ pure (π x)) nodeAt) (index / 2))).length + 1 = d + 1
    rw [merklePath_length π d]

/-- **A blob's own opening of a cell verifies against the blob's root.** -/
theorem verifyCellKeccak_openCell (row : Row) (col : Fin cellsPerRow) :
    verifyCellKeccak (blobRoot keccakF1600 row) col (rowCell row col)
      (openCell keccakF1600 row col) = true := by
  unfold verifyCellKeccak verifyCellWith blobRoot openCell openCellWith
  have hlen : (Id.run (merklePathWith (fun x ↦ pure (keccakF1600 x)) merkleDepth
      (blobLeafWith (fun x ↦ pure (keccakF1600 x)) row) col.val)).length = merkleDepth :=
    merklePath_length keccakF1600 merkleDepth _ col.val
  simp only [Id.run_bind, Id.run_pure, hlen, ne_eq, not_true_eq_false, ite_false,
    decide_eq_true_eq]
  have hleaf : Id.run (cellLeafWith (fun x ↦ pure (keccakF1600 x)) (rowCell row col)) =
      Id.run (blobLeafWith (fun x ↦ pure (keccakF1600 x)) row col.val) := by
    simp [blobLeafWith, col.isLt]
  rw [hleaf]
  exact climbWith_merklePath keccakF1600 merkleDepth _ col.val col.isLt

/-! ## Batch commitments -/

theorem batchCommitmentKeccak_eq (roots : List Digest) :
    batchCommitmentKeccak roots = hashKeccak (batchInput roots) := rfl

/-- Two lists of `r` roots with the same batch input are equal. -/
theorem batchInput_inj {r : ℕ} {a b : Fin r → Digest}
    (h : batchInput (List.ofFn a) = batchInput (List.ofFn b)) : List.ofFn a = List.ofFn b := by
  have h' := List.append_cancel_left h
  simp only [encodeBlobCommitments, List.length_ofFn] at h'
  exact flatMap_injective (by decide) digestBytes_length digestBytes_injective
    (List.append_cancel_left h')

/-! ## Consistency with the code -/

/-- Cells of codewords at their positions are consistent with the code. -/
theorem consistent_of_isCodeword {r : ℕ} {blobs : Fin r → Row} (hcw : ∀ i, IsCodeword (blobs i))
    (openings : List ((Fin r × Fin cellsPerRow) × Cell × CellOpening))
    (hcells : ∀ o ∈ openings, o.2.1 = rowCell (blobs o.1.1) o.1.2) :
    (code r).Consistent (openings.map fun o ↦ (o.1, o.2.1)) := by
  choose p hp using hcw
  refine ⟨p, fun entry hentry ↦ ?_⟩
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hentry
  simp only [code, ← hp, hcells o ho]

/-! ## Runs of the model -/

section Runs

variable {σ : Type} (impl : QueryImpl RandomPermutationOracles (StateT σ ProbComp))
variable {α β γ : Type}

/-- Continuations compared after every start state compare after a common start. -/
theorem prEvent_run'_bind_mono (X : OracleComp RandomPermutationOracles α)
    (F : α → OracleComp RandomPermutationOracles β) (G : α → OracleComp RandomPermutationOracles γ)
    (P : β → Prop) (Q : γ → Prop)
    (h : ∀ a s, Pr{let y ← (simulateQ impl (F a)).run' s}[P y] ≤
      Pr{let y ← (simulateQ impl (G a)).run' s}[Q y]) (s : σ) :
    Pr{let y ← (simulateQ impl (X >>= F)).run' s}[P y] ≤
      Pr{let y ← (simulateQ impl (X >>= G)).run' s}[Q y] := by
  rw [OracleComp.run'_simulateQ_bind, OracleComp.run'_simulateQ_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ h z.1 z.2

/-- An event that no output of the computation has has probability zero, after any start. -/
theorem prEvent_run'_eq_zero (X : OracleComp RandomPermutationOracles β) (P : β → Prop)
    (h : ∀ y ∈ support X, ¬P y) (s : σ) :
    Pr{let y ← (simulateQ impl X).run' s}[P y] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun y hy ↦
    h y (support_simulateQ_run'_subset impl X s hy)

end Runs

/-! ## The game, up to its first verification -/

section Game

variable {r numChallenges : ℕ} {Proof : Type}

/-- The adversary's output: the roots and the proof, and the opened cells. -/
abbrev Output (r : ℕ) (Proof : Type) :=
  ((Fin r → Digest) × Proof) × List ((Fin r × Fin cellsPerRow) × Cell × CellOpening)

/-- Every opened cell verifies against its blob's root. -/
def CellsVerify (output : Output r Proof) : Prop :=
  ∀ o ∈ output.2, verifyCellKeccak (output.1.1 o.1.1) o.1.2 o.2.1 o.2.2 = true

/-- The opened positions with their cells. -/
def symbolsOf (output : Output r Proof) : List ((Fin r × Fin cellsPerRow) × Cell) :=
  output.2.map fun o ↦ (o.1, o.2.1)

variable (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)

/-- The verifier of a cell, of `scheme r numChallenges argumentSystem`. -/
theorem scheme_verify (commitment : (Fin r → Digest) × Proof) (position : Fin r × Fin cellsPerRow)
    (cell : Cell) (opening : CellOpening) :
    (scheme r numChallenges argumentSystem).verify commitment position cell opening = (do
      let statement ← statementOf numChallenges commitment.1
      let accepted ← argumentSystem.verify statement commitment.2
      pure (accepted && verifyCellKeccak (commitment.1 position.1) position.2 cell opening)) :=
  rfl

/-- Accepted verdicts accept every cell. -/
theorem cells_of_mem_support_mapM (commitment : (Fin r → Digest) × Proof) :
    ∀ (os : List ((Fin r × Fin cellsPerRow) × Cell × CellOpening)) (vs : List Bool),
      vs ∈ support (os.mapM fun o ↦
        (scheme r numChallenges argumentSystem).verify commitment o.1 o.2.1 o.2.2) →
      vs.all id = true →
      ∀ o ∈ os, verifyCellKeccak (commitment.1 o.1.1) o.1.2 o.2.1 o.2.2 = true
  | [], _, _, _ => by simp
  | o :: os, vs, hvs, hall => by
    simp only [List.mapM_cons, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop, scheme_verify] at hvs
    obtain ⟨v, ⟨st, -, acc, -, hv⟩, vs', hvs', rfl⟩ := hvs
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
    intro o' ho'
    rcases List.mem_cons.mp ho' with rfl | ho'
    · rw [hv] at hall
      exact (Bool.and_eq_true _ _).mp hall.1 |>.2
    · exact cells_of_mem_support_mapM commitment os vs' hvs' hall.2 o' ho'

variable (adversary : SchemeCodeBindingAdversary r Proof)

/-- The game up to the first verification of the proof: the adversary, its calls counted, then
the statement of its roots and the verdict on its proof. -/
noncomputable def firstVerification :
    OracleComp RandomPermutationOracles ((Output r Proof × ℕ) × Bool) := do
  let (output, calls) ← withQueryCost permutationCallCost adversary
  let statement ← statementOf numChallenges output.1.1
  let accepted ← argumentSystem.verify statement output.1.2
  pure ((output, calls), accepted)

/-- The event after the first verification: the proof is accepted, every cell verifies, the cells
are not consistent with the code, and the adversary made at most `q` calls. -/
def FirstWins (q : ℕ) (z : (Output r Proof × ℕ) × Bool) : Prop :=
  z.2 = true ∧ CellsVerify z.1.1 ∧ ¬(code r).Consistent (symbolsOf z.1.1) ∧ z.1.2 ≤ q

theorem consistent_nil : (code r).Consistent [] := ⟨fun _ _ ↦ 0, by simp⟩

/-- **The adversary wins only if the first verification accepts and every cell verifies.** -/
theorem codeBindingAdvantage_le_firstVerification (q : ℕ) :
    codeBindingAdvantage (scheme r numChallenges argumentSystem) adversary q ≤
      Pr{let z ← runWithRandomPermutation (firstVerification argumentSystem adversary)}[
        FirstWins q z] := by
  unfold codeBindingAdvantage codeBindingGame firstVerification runWithRandomPermutation
  refine prEvent_run'_bind_mono _ _ _ _ _ _ (fun z s ↦ ?_) _
  obtain ⟨⟨⟨roots, proof⟩, os⟩, calls⟩ := z
  rcases os with _ | ⟨o, os⟩
  · refine le_of_eq_of_le (prEvent_run'_eq_zero _ _ _ (fun y hy ↦ ?_) _) bot_le
    simp only [List.mapM_nil, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hy
    obtain ⟨vs, rfl, rfl⟩ := hy
    intro hy'
    simp only [List.all_nil, Bool.true_and, decide_eq_true_eq] at hy'
    exact hy'.1 consistent_nil
  · obtain ⟨pos, cell, op⟩ := o
    dsimp only
    rw [List.mapM_cons, scheme_verify]
    simp only [bind_assoc, pure_bind]
    refine prEvent_run'_bind_mono _ _ _ _ _ _ (fun st s ↦ ?_) _
    refine prEvent_run'_bind_mono _ _ _ _ _ _ (fun acc s ↦ ?_) _
    by_cases hE : FirstWins q (((((roots, proof), (pos, cell, op) :: os)), calls), acc)
    · simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      simp only [hE, prEvent_pure_prop, ite_true]
      exact prEvent_le_one _
    · refine le_of_eq_of_le (prEvent_run'_eq_zero _ _ _ (fun y hy ↦ ?_) _) bot_le
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
        exists_prop] at hy
      obtain ⟨vs, hvs, rfl⟩ := hy
      rintro ⟨hwon, hcalls⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwon
      obtain ⟨hall, hcons⟩ := hwon
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
      refine hE ⟨hall.1.1, fun o' ho' ↦ ?_, hcons, hcalls⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact hall.1.2
      · exact cells_of_mem_support_mapM argumentSystem (roots, proof) os vs hvs hall.2 o' ho'

end Game

/-! ## The extraction run, then the verification -/

section Extraction

variable {r numChallenges : ℕ} {Proof : Type}
variable (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The output of the extraction run: the adversary's output, the statement, the extracted blobs
and the number of logged calls. -/
abbrev ExtractionOutput (r numChallenges : ℕ) (Proof : Type) :=
  (Output r Proof × Statement numChallenges) × (Fin r → Row) × ℕ

/-- The extraction run, then the verification of the proof of the statement. -/
noncomputable def extractionVerification :
    OracleComp RandomPermutationOracles (ExtractionOutput r numChallenges Proof × Bool) := do
  let z ← extractionRun numChallenges adversary extractor
  let accepted ← argumentSystem.verify z.1.2 z.1.1.1.2
  pure (z, accepted)

/-- The counted run of the adversary then of the statement. -/
theorem withQueryCost_withStatement :
    withQueryCost permutationCallCost (withStatement numChallenges adversary) =
      withQueryCost permutationCallCost adversary >>= fun a ↦
        (fun st ↦ ((a.1, st), a.2 + challengeCalls numChallenges r)) <$>
          statementOf numChallenges a.1.1.1 := by
  simp only [withStatement, withQueryCost_bind, ChallengeCost.withQueryCost_statementOf,
    withQueryCost_pure, pure_bind, Nat.add_zero, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc]

/-- **The extraction run, then the verification, is the first verification**, its count raised by
the calls of the statement. -/
theorem map_extractionVerification :
    (fun y ↦ ((y.1.1.1, y.1.2.2), y.2)) <$>
        extractionVerification argumentSystem adversary extractor =
      (fun z ↦ ((z.1.1, z.1.2 + challengeCalls numChallenges r), z.2)) <$>
        firstVerification argumentSystem adversary := by
  have h1 := map_run_loggedPermutationOracles (withStatement numChallenges adversary) []
  simp only [List.length_nil, Nat.zero_add] at h1
  have h2 : (fun y ↦ ((y.1.1.1, y.1.2.2), y.2)) <$>
      extractionVerification argumentSystem adversary extractor =
      ((fun z ↦ (z.1, z.2.length)) <$>
        (simulateQ loggedPermutationOracles (withStatement numChallenges adversary)).run []) >>=
        fun a ↦ argumentSystem.verify a.1.2 a.1.1.1.2 >>= fun acc ↦ pure ((a.1.1, a.2), acc) := by
    simp only [extractionVerification, extractionRun, bind_assoc, pure_bind, map_bind, map_pure,
      bind_map_left]
  rw [h2, h1, withQueryCost_withStatement]
  simp only [firstVerification, bind_assoc, bind_map_left, map_bind, map_pure, Prod.mk.eta]

/-- **The adversary wins only if, in the extraction run, the verification accepts, every cell
verifies, the cells are not consistent with the code, and at most `q + challengeCalls` calls are
logged.** -/
theorem firstVerification_le_extractionVerification (q : ℕ) :
    Pr{let z ← runWithRandomPermutation (firstVerification argumentSystem adversary)}[
        FirstWins q z] ≤
      Pr{let y ← runWithRandomPermutation
          (extractionVerification argumentSystem adversary extractor)}[
        FirstWins (q + challengeCalls numChallenges r) ((y.1.1.1, y.1.2.2), y.2)] := by
  have h := congrArg (fun X ↦ Pr{let z ← runWithRandomPermutation X}[
    FirstWins (q + challengeCalls numChallenges r) z])
    (map_extractionVerification argumentSystem adversary extractor)
  simp only [runWithRandomPermutation_map] at h
  rw [prEvent_map, prEvent_map] at h
  rw [h]
  refine le_of_eq ?_
  congr 1
  congr 1
  funext z
  simp only [FirstWins, Nat.add_le_add_iff_right]

end Extraction

/-! ## Four ways to win -/

section Split

variable {r numChallenges : ℕ} {Proof : Type}
variable (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The inputs of the batch commitments of the extracted blobs' roots and of the adversary's
roots. -/
def batchPair (z : ExtractionOutput r numChallenges Proof) : List UInt8 × List UInt8 :=
  (batchInput (List.ofFn (blobRoots z.2.1)), batchInput (List.ofFn z.1.1.1.1))

/-- The Merkle inputs of the first opened cell that is not the extracted blob's cell, and of the
blob's own cell. -/
def cellPair (z : ExtractionOutput r numChallenges Proof) : List UInt8 × List UInt8 :=
  match firstForeignCell z.2.1 z.1.1.2 with
  | some (position, cell, opening) =>
    merkleCollision position.2 cell opening (rowCell (z.2.1 position.1) position.2)
      (openCell keccakF1600 (z.2.1 position.1) position.2)
  | none => ([], [])

/-- The extracted blobs have the adversary's roots, one of them is not a codeword, and every blob
passes the membership check for every challenge of the statement, with at most `Q` logged calls. -/
def MembershipBreaks (Q : ℕ) (z : ExtractionOutput r numChallenges Proof) : Prop :=
  blobRoots z.2.1 = z.1.1.1.1 ∧ (∃ i, ¬IsCodeword (z.2.1 i)) ∧
    batchMembershipCheck z.1.2.2 z.2.1 = true ∧ z.2.2 ≤ Q

/-- The probability of a membership break in the extraction run. -/
noncomputable def membershipBreak (Q : ℕ) : ℝ≥0∞ :=
  Pr{let z ← runWithRandomPermutation (extractionRun numChallenges adversary extractor)}[
    MembershipBreaks Q z]

/-- The knowledge-soundness reduction wins: the proof is accepted, the extracted blobs are not a
witness, and at most `Q` calls are logged. -/
def ExtractionFails (Q : ℕ) (y : ExtractionOutput r numChallenges Proof × Bool) : Prop :=
  (y.2 && !relation y.1.1.2 y.1.2.1) = true ∧ y.1.2.2 ≤ Q

/-- The statement's batch commitment is the adversary's roots'. -/
theorem statement_fst {y : ExtractionOutput r numChallenges Proof × Bool}
    (hy : y ∈ support (extractionVerification argumentSystem adversary extractor)) :
    y.1.1.2.1 = batchCommitmentKeccak (List.ofFn y.1.1.1.1.1) := by
  simp only [extractionVerification, extractionRun, bind_assoc, pure_bind, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hy
  obtain ⟨w, hw, acc, -, rfl⟩ := hy
  have hw' := mem_support_of_mem_support_simulateQ_run _ _ _ hw
  simp only [withStatement, statementOf, bind_assoc, pure_bind, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hw'
  obtain ⟨out, -, ch, -, hst⟩ := hw'
  rw [hst]

/-- **When the adversary wins, one of the four events holds.** -/
theorem split_of_firstWins (Q : ℕ) {y : ExtractionOutput r numChallenges Proof × Bool}
    (hst : y.1.1.2.1 = batchCommitmentKeccak (List.ofFn y.1.1.1.1.1))
    (hwin : FirstWins Q ((y.1.1.1, y.1.2.2), y.2)) :
    ExtractionFails Q y ∨ Collides (batchPair y.1) ∨ Collides (cellPair y.1) ∨
      MembershipBreaks Q y.1 := by
  obtain ⟨⟨⟨⟨⟨roots, proof⟩, os⟩, st⟩, w, n⟩, acc⟩ := y
  obtain ⟨hacc, hcells, hcons, hn⟩ := hwin
  simp only at hacc hcells hcons hn hst ⊢
  subst hacc
  by_cases hrel : relation st w = true
  · simp only [relation, Bool.and_eq_true, decide_eq_true_eq] at hrel
    obtain ⟨hbatch, hcheck⟩ := hrel
    by_cases hroots : List.ofFn (blobRoots w) = List.ofFn roots
    · have hroots' : blobRoots w = roots := List.ofFn_injective hroots
      rcases hf : firstForeignCell w os with _ | ⟨pos, cell, op⟩
      · refine Or.inr (Or.inr (Or.inr ⟨hroots', ?_, hcheck, hn⟩))
        by_contra hall
        push Not at hall
        refine hcons (consistent_of_isCodeword hall os fun o ho ↦ ?_)
        have := List.find?_eq_none.mp hf o ho
        simpa using this
      · refine Or.inr (Or.inr (Or.inl ?_))
        have hmem := List.mem_of_find?_eq_some hf
        have hne := List.find?_some hf
        simp only [decide_eq_true_eq] at hne
        have hv := hcells _ hmem
        simp only at hv
        rw [← hroots'] at hv
        simp only [cellPair, hf]
        exact merkleCollision_collides hne hv (verifyCellKeccak_openCell _ _)
    · refine Or.inr (Or.inl ⟨fun heq ↦ hroots (batchInput_inj heq), ?_⟩)
      simp only [batchPair, ← batchCommitmentKeccak_eq, hbatch, hst]
  · refine Or.inl ⟨?_, hn⟩
    simp only [Bool.not_eq_true] at hrel
    simp [hrel]

end Split

/-! ## The four bounds -/

section Bounds

variable {r numChallenges : ℕ} {Proof : Type}
variable (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The knowledge-soundness game of the reduction is the extraction run, then the verification. -/
theorem knowledgeSoundnessGame_eq :
    knowledgeSoundnessGame argumentSystem relation extractor
        (knowledgeReduction numChallenges adversary) =
      (fun y ↦ (y.2 && !relation y.1.1.2 y.1.2.1, y.1.2.2)) <$>
        extractionVerification argumentSystem adversary extractor := by
  simp only [knowledgeSoundnessGame, knowledgeReduction, simulateQ_map, StateT.run_map,
    extractionVerification, extractionRun, bind_map_left, bind_assoc, pure_bind, map_bind,
    map_pure]

/-- **The extraction fails at most as often as the knowledge-soundness reduction wins.** -/
theorem prEvent_extractionFails (Q : ℕ) :
    Pr{let y ← runWithRandomPermutation
        (extractionVerification argumentSystem adversary extractor)}[ExtractionFails Q y] =
      knowledgeSoundnessAdvantage argumentSystem relation extractor
        (knowledgeReduction numChallenges adversary) Q := by
  rw [knowledgeSoundnessAdvantage, knowledgeSoundnessGame_eq, runWithRandomPermutation_map,
    prEvent_map]
  rfl

/-- An event of the extraction run, after the verification. -/
theorem prEvent_extractionVerification_le (P : ExtractionOutput r numChallenges Proof → Prop) :
    Pr{let y ← runWithRandomPermutation
        (extractionVerification argumentSystem adversary extractor)}[P y.1] ≤
      Pr{let z ← runWithRandomPermutation (extractionRun numChallenges adversary extractor)}[
        P z] :=
  prEvent_runWithRandomPermutation_bind_le _ _ _ _ fun z hz y hy ↦ by
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hy
    obtain ⟨acc, -, rfl⟩ := hy
    exact hz

theorem batchCollisionReduction_eq :
    batchCollisionReduction numChallenges adversary extractor =
      batchPair <$> runWithRandomPermutation (extractionRun numChallenges adversary extractor) := by
  rw [batchCollisionReduction, map_eq_bind_pure_comp]
  rfl

theorem cellCollisionReduction_eq :
    cellCollisionReduction numChallenges adversary extractor =
      cellPair <$> runWithRandomPermutation (extractionRun numChallenges adversary extractor) := by
  rw [cellCollisionReduction, map_eq_bind_pure_comp]
  refine bind_congr fun z ↦ ?_
  simp only [Function.comp_apply, cellPair]
  split <;> rename_i h <;> simp only [h]

theorem prEvent_batch :
    Pr{let y ← runWithRandomPermutation
        (extractionVerification argumentSystem adversary extractor)}[Collides (batchPair y.1)] ≤
      collisionAdvantage hashKeccak (batchCollisionReduction numChallenges adversary extractor) := by
  refine (prEvent_extractionVerification_le argumentSystem adversary extractor
    (fun z ↦ Collides (batchPair z))).trans (le_of_eq ?_)
  rw [collisionAdvantage, batchCollisionReduction_eq, prEvent_map]
  rfl

theorem prEvent_cell :
    Pr{let y ← runWithRandomPermutation
        (extractionVerification argumentSystem adversary extractor)}[Collides (cellPair y.1)] ≤
      collisionAdvantage hashKeccak (cellCollisionReduction numChallenges adversary extractor) := by
  refine (prEvent_extractionVerification_le argumentSystem adversary extractor
    (fun z ↦ Collides (cellPair z))).trans (le_of_eq ?_)
  rw [collisionAdvantage, cellCollisionReduction_eq, prEvent_map]
  rfl

/-- **Code binding from knowledge soundness, collision resistance and membership.** The
code-binding advantage of an adversary with at most `q` calls is at most the knowledge-soundness
advantage of its reduction with at most `q + challengeCalls` calls, plus the collision advantages
of its two collision reductions, plus the probability of a membership break in the extraction
run. -/
theorem codeBindingAdvantage_le (q : ℕ) :
    codeBindingAdvantage (scheme r numChallenges argumentSystem) adversary q ≤
      knowledgeSoundnessAdvantage argumentSystem relation extractor
          (knowledgeReduction numChallenges adversary) (q + challengeCalls numChallenges r) +
        collisionAdvantage hashKeccak (batchCollisionReduction numChallenges adversary extractor) +
        collisionAdvantage hashKeccak (cellCollisionReduction numChallenges adversary extractor) +
        membershipBreak adversary extractor (q + challengeCalls numChallenges r) := by
  set Q := q + challengeCalls numChallenges r
  set X := runWithRandomPermutation (extractionVerification argumentSystem adversary extractor)
  refine (codeBindingAdvantage_le_firstVerification argumentSystem adversary q).trans
    ((firstVerification_le_extractionVerification argumentSystem adversary extractor q).trans ?_)
  have hsplit := prEvent_mono_of_support X _
    (fun y ↦ ExtractionFails Q y ∨ Collides (batchPair y.1) ∨ Collides (cellPair y.1) ∨
      MembershipBreaks Q y.1) fun y hy hwin ↦
    split_of_firstWins Q (statement_fst argumentSystem adversary extractor
      (support_simulateQ_run'_subset _ _ _ hy)) hwin
  refine hsplit.trans ?_
  refine (prEvent_or_le _ _ _).trans ?_
  rw [add_assoc, add_assoc]
  gcongr
  · exact le_of_eq (prEvent_extractionFails argumentSystem adversary extractor Q)
  refine (prEvent_or_le _ _ _).trans ?_
  gcongr
  · exact prEvent_batch argumentSystem adversary extractor
  refine (prEvent_or_le _ _ _).trans ?_
  gcongr
  · exact prEvent_cell argumentSystem adversary extractor
  · exact prEvent_extractionVerification_le argumentSystem adversary extractor
      (MembershipBreaks Q)

end Bounds

end LeanDa.CodeBinding

end
