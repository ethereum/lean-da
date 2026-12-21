module

public import Proof.CommittedSoundness.Bridge
public import Proof.CommittedSoundness.Coupling
public import Proof.CommittedSoundness.Lockstep

@[expose] public section

/-!
# The forking bound of the committed soundness game

After fv-pq-da, `CommittedSoundness/ForkingBound.lean`. The replay fork rewinds `runTrace` at the
fork point, the first miss on the adversary's commitment, and returns two winning traces that
answer the same commitment with independent challenges. Two cases:

* the two vectors differ: both commit to the shared commitment, so the reduction
  `forkCollisionReduction` returns a collision of `commit`;
* the two vectors are equal: the vector is fixed by the first run before the fork point, and the
  second run checks it against a fresh uniform challenge, so the checker's soundness bounds this
  case by `δ`.

With the replay forking lemma, this gives the bound `forking_bound`:

  `acc * (acc / (Q + 1) - |L|⁻¹) ≤ Pr[collision] + δ`,

where `acc` is the probability of winning the game and `Q` bounds the adversary's random-oracle
queries.
-/

open OracleComp OracleSpec
open scoped ENNReal PFunctor

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type} [DecidableEq Com] [DecidableEq L] [SampleableType L]

/-- **The collision reduction.** Fork the recorded run `runTrace` at the fork point (VCVio's replay
fork `contextFork`, which resamples the challenge of the fork point's query) and return the
vectors of the two runs; if the fork fails, return a pair of equal vectors, which is not a
collision. Coins and the challenge oracle are answered by uniform sampling. -/
noncomputable def forkCollisionReduction [Inhabited Vec] (code : Set Vec)
    [DecidablePred (· ∈ code)] (commit : Vec → Com) (checker : CodeChecker Vec L)
    (adversary : Adversary Com L Vec) (Q : ℕ) : ProbComp (Vec × Vec) :=
  simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ L)))
    ((fun r ↦ match r with
      | some (x₁, x₂) => (x₁.vec, x₂.vec)
      | none => (default, default)) <$>
      contextFork (runTrace code commit checker adversary)
        (fun j : ℕ ⊕ Unit ↦ match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
        (forkPoint Q))

section forking

variable [Fintype L] [Inhabited L]

/-- The challenge oracle answers uniformly. -/
private noncomputable local instance uniformChallenge : UniformAnswerMeasure (Unit →ₒ L) :=
  UniformAnswerMeasure.ofFiniteNonempty _

variable (code : Set Vec) [DecidablePred (· ∈ code)] (commit : Vec → Com)
  (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec) (Q : ℕ)

omit [DecidableEq L] [SampleableType L] [Fintype L] [Inhabited L] in
/-- The output of any execution path of `main` is in the support of `main`. -/
private lemma output_path_mem_support {α : Type} (main : OracleComp (wrappedSpec L) α)
    (path : PFunctor.FreeM.Path main) :
    PFunctor.FreeM.output main path ∈ support main := by
  have h : PFunctor.FreeM.output main path ∈
      support (PFunctor.FreeM.output main <$> replayFirstPath main) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ (mem_support_replayFirstPath main path)
  simpa only [map_output_replayFirstPath] using h

omit [DecidableEq L] [SampleableType L] [Fintype L] [Inhabited L] in
/-- A winning trace of `runTrace` satisfies the three winning conditions. -/
private lemma winOn_facts_of_win {trace : Trace Com L Vec}
    (htrace : trace ∈ support (runTrace code commit checker adversary))
    (hwin : trace.win = true) :
    trace.vec ∉ code ∧ checker.check trace.chal trace.vec = true ∧
      commit trace.vec = trace.com := by
  unfold runTrace at htrace
  rw [support_bind] at htrace
  simp only [Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at htrace
  obtain ⟨⟨out, st⟩, _, rfl⟩ := htrace
  simp only [winOn, Bool.and_eq_true, decide_eq_true_eq] at hwin
  exact ⟨hwin.1.1, hwin.1.2, hwin.2⟩

omit [SampleableType L] [Fintype L] [Inhabited L] in
/-- If a completion of the `s`-th challenge query has fork point `s`, the challenge of the
completed trace is the answer of that completion. -/
private lemma chal_eq_answer_of_completion {s : Fin (Q + 1)}
    (occ : PFunctor.FreeM.Cursor.Occurrence (P := (wrappedSpec L).toPFunctor) (Sum.inr ())
      (runTrace code commit checker adversary) (↑s : ℕ))
    (cmp : occ.Completion)
    (hcf : forkPoint Q
      (PFunctor.FreeM.output (runTrace code commit checker adversary) cmp.path) = some s) :
    (PFunctor.FreeM.output (runTrace code commit checker adversary) cmp.path).chal =
      cmp.answer := by
  classical
  let main := runTrace code commit checker adversary
  let x₂ : Trace Com L Vec := PFunctor.FreeM.output main cmp.path
  let log₂ : QueryLog (wrappedSpec L) := (PFunctor.FreeM.Path.trace main cmp.path).toList
  have hmem : (x₂, log₂) ∈ support (replayFirstRun main) := by
    simpa [replayPathResult, pathLogResult, x₂, log₂] using
      replayPathResult_mem_support_replayFirstRun main cmp.path
        (mem_support_replayFirstPath main cmp.path)
  have hsupp : x₂ ∈ support main := output_path_mem_support main cmp.path
  have hcache : x₂.roCache x₂.com = some x₂.chal := (trace_com_mem_queryLog adversary hsupp).2
  have htgt : x₂.queryLog[(↑s : ℕ)]? = some x₂.com := forkPoint_getElem?_eq_some_com hcf
  obtain ⟨hslt, htgt_eq⟩ := List.getElem?_eq_some_iff.1 htgt
  obtain ⟨ω, hcacheω, hlogω⟩ :=
    runTrace_cache_outer_lockstep code commit checker adversary hmem (↑s : ℕ) hslt
  rw [htgt_eq] at hcacheω
  have hans : QueryLog.getQueryValue? log₂ (Sum.inr ()) (↑s : ℕ) = some cmp.answer :=
    getQueryValue?_completion_path_eq_answer occ cmp
  have hω : ω = cmp.answer := Option.some.inj (hlogω.symm.trans hans)
  have hchal : x₂.chal = ω := Option.some.inj (hcache.symm.trans hcacheω)
  exact hchal.trans hω

omit [DecidableEq Com] [DecidableEq L] in
/-- A fixed vector outside the code passes the check on a fresh challenge with probability at
most `δ`. -/
private lemma prEvent_check_query_le {δ : ℝ≥0∞} (hSound : checker.Sound code δ) (c : Vec) :
    Pr{let a ← (liftM ((wrappedSpec L).query (Sum.inr ())) : OracleComp (wrappedSpec L) L)}[
      c ∉ code ∧ checker.check a c = true] ≤ δ := by
  by_cases hin : c ∈ code
  · rw [prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ h.1 hin]
    exact zero_le
  · rw [(query_inr_evalDistEq (L := L)).prEvent_eq]
    exact (prEvent_congr _ _ _ fun a ↦ and_iff_right hin).trans_le (hSound c hin)

/-- The fork that returns two equal vectors has probability at most `δ`. -/
private lemma prEvent_sameVec_contextFork_le {δ : ℝ≥0∞} (hSound : checker.Sound code δ) :
    Pr{let r ← contextFork (runTrace code commit checker adversary)
        (fun j : ℕ ⊕ Unit ↦ match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
        (forkPoint Q)}[∃ x₁ x₂, r = some (x₁, x₂) ∧ x₁.vec = x₂.vec] ≤ δ := by
  classical
  let main := runTrace code commit checker adversary
  rw [contextFork_eq_bind_withPath]
  refine prEvent_bind_le_of_forall_le (m := OracleComp (wrappedSpec L))
    (PFunctor.FreeM.withPath main) _ _ fun path ↦ ?_
  split
  next =>
    rw [prEvent_pure]
    simp
  rename_i s _
  split
  next =>
    rw [prEvent_pure]
    simp
  next located _ =>
    change Pr{let r ← OracleComp.ofFreeM (PFunctor.FreeM.map _ located.fork)}[_] ≤ δ
    rw [ofFreeM_map, prEvent_map, PFunctor.FreeM.Cursor.Located.fork_eq_map_complete, ofFreeM_map,
      prEvent_map]
    let x₁ := PFunctor.FreeM.output (runTrace code commit checker adversary) located.completion.path
    refine (prEvent_mono _ _
      (fun second ↦ x₁.vec ∉ code ∧ checker.check second.answer x₁.vec = true)
      fun second h ↦ ?_).trans ?_
    · obtain ⟨y₁, y₂, hcl, hveq⟩ := h
      simp only [classifyForkView, PFunctor.FreeM.Cursor.ForkView.firstAnswer_mk,
        PFunctor.FreeM.Cursor.ForkView.secondAnswer_mk, PFunctor.FreeM.Cursor.ForkView.firstPath_mk,
        PFunctor.FreeM.Cursor.ForkView.secondPath_mk] at hcl
      by_cases hans : located.completion.answer = second.answer
      · simp [hans] at hcl
      by_cases hcf₁ : forkPoint Q (PFunctor.FreeM.output (runTrace code commit checker adversary)
          located.completion.path) = some s
      swap
      · simp [hans, hcf₁] at hcl
      by_cases hcf₂ : forkPoint Q (PFunctor.FreeM.output (runTrace code commit checker adversary)
          second.path) = some s
      swap
      · simp [hans, hcf₂] at hcl
      simp only [hans, hcf₁, hcf₂, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcl
      obtain ⟨rfl, rfl⟩ := hcl
      have hfacts₁ := winOn_facts_of_win code commit checker adversary
        (output_path_mem_support _ _) (win_of_forkPoint_eq_some hcf₁)
      have hfacts₂ := winOn_facts_of_win code commit checker adversary
        (output_path_mem_support _ _) (win_of_forkPoint_eq_some hcf₂)
      have hchal := chal_eq_answer_of_completion code commit checker adversary Q
        located.occurrence second hcf₂
      refine ⟨hfacts₁.1, ?_⟩
      rw [hveq, ← hchal]
      exact hfacts₂.2.1
    · refine le_of_eq_of_le ?_ (prEvent_check_query_le code checker hSound x₁.vec)
      exact prEvent_answer_completeOccurrence located.occurrence
        (fun a ↦ x₁.vec ∉ code ∧ checker.check a x₁.vec = true)

/-- The fork that returns two different vectors is a collision found by
`forkCollisionReduction`. -/
private lemma prEvent_diffVec_le [Inhabited Vec] :
    Pr{let r ← contextFork (runTrace code commit checker adversary)
        (fun j : ℕ ⊕ Unit ↦ match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
        (forkPoint Q)}[∃ x₁ x₂, r = some (x₁, x₂) ∧ x₁.vec ≠ x₂.vec] ≤
      Pr{let vv ← forkCollisionReduction code commit checker adversary Q}[
        CommitCollision commit vv] := by
  rw [forkCollisionReduction, (simulateQ_uniformImpl_evalDistEq _).prEvent_eq, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun r hr hE ↦ ?_
  obtain ⟨x₁, x₂, rfl, hne⟩ := hE
  obtain ⟨path, s, located, second, -, hcf₁, -, -, hcf₂, hx₁, hx₂⟩ :=
    contextFork_success _ _ _ _ hr
  have hcf₁' : forkPoint Q x₁ = some s := by rw [hx₁]; exact hcf₁
  have hcf₂' : forkPoint Q x₂ = some s := by rw [hx₂]; exact hcf₂
  have hsupp₁ : x₁ ∈ support (runTrace code commit checker adversary) := by
    rw [hx₁]; exact output_path_mem_support _ _
  have hsupp₂ : x₂ ∈ support (runTrace code commit checker adversary) := by
    rw [hx₂]; exact output_path_mem_support _ _
  have hfacts₁ := winOn_facts_of_win code commit checker adversary hsupp₁
    (win_of_forkPoint_eq_some hcf₁')
  have hfacts₂ := winOn_facts_of_win code commit checker adversary hsupp₂
    (win_of_forkPoint_eq_some hcf₂')
  have hcom : x₁.com = x₂.com :=
    (runTrace_com_eq_of_mem_contextFork code commit checker adversary Q x₁ x₂ s hr hcf₁'
      hcf₂').1
  show CommitCollision commit (x₁.vec, x₂.vec)
  exact ⟨hne, by rw [hfacts₁.2.2, hfacts₂.2.2, hcom]⟩

/-- **The forking bound of the committed soundness game.** If the code checker is `δ`-sound and
the adversary makes at most `Q` random-oracle queries, the probability `acc` of winning the game
satisfies

  `acc * (acc / (Q + 1) - |L|⁻¹) ≤ Pr[collision] + δ`,

where the collision of `commit` is found by the reduction `forkCollisionReduction`. -/
theorem forking_bound [Inhabited Vec] {δ : ℝ≥0∞} (hSound : checker.Sound code δ)
    (hA : HashQueryBound adversary Q) :
    Pr{let b ← game code commit checker adversary}[b = true] *
        (Pr{let b ← game code commit checker adversary}[b = true] / (Q + 1) -
          (Fintype.card L : ℝ≥0∞)⁻¹) ≤
      Pr{let vv ← forkCollisionReduction code commit checker adversary Q}[
        CommitCollision commit vv] + δ := by
  classical
  let main := runTrace code commit checker adversary
  let qb : ℕ ⊕ Unit → ℕ := fun j ↦ match j with | .inl _ => 0 | .inr () => Q
  have hacc : Pr{let b ← game code commit checker adversary}[b = true] =
      ∑ s, Pr{let t ← main}[forkPoint Q t = some s] := by
    rw [prEvent_game_eq_runTrace, ← prEvent_isSome_eq_sum]
    exact prEvent_congr_of_support _ _ _ fun t ht ↦ win_iff_forkPoint_isSome hA ht
  have hfork := le_prEvent_isSome_contextFork (main := main) (qb := qb) (i := Sum.inr ())
    (cf := forkPoint Q)
    (CfReachable.toPathCfReachable
      (runTrace_forkPoint_CfReachable code commit checker adversary Q))
  have hH : Fintype.card ((wrappedSpec L).Range (Sum.inr ())) = Fintype.card L :=
    Fintype.card_congr (Equiv.refl L)
  have hfork' : (∑ s, Pr{let t ← main}[forkPoint Q t = some s]) *
      ((∑ s, Pr{let t ← main}[forkPoint Q t = some s]) / (Q + 1) - (Fintype.card L : ℝ≥0∞)⁻¹) ≤
      Pr{let r ← contextFork main qb (Sum.inr ()) (forkPoint Q)}[r.isSome] := by
    rw [← hH]
    simpa only [Nat.cast_add, Nat.cast_one] using hfork
  rw [hacc]
  refine hfork'.trans ?_
  have hsame := prEvent_sameVec_contextFork_le code commit checker adversary Q hSound
  have hdiff := prEvent_diffVec_le code commit checker adversary Q
  have hor := prEvent_or_le (contextFork main qb (Sum.inr ()) (forkPoint Q))
    (fun r ↦ ∃ x₁ x₂, r = some (x₁, x₂) ∧ x₁.vec ≠ x₂.vec)
    (fun r ↦ ∃ x₁ x₂, r = some (x₁, x₂) ∧ x₁.vec = x₂.vec)
  have hmono := prEvent_mono (contextFork main qb (Sum.inr ()) (forkPoint Q))
    (fun r ↦ r.isSome = true)
    (fun r ↦ (∃ x₁ x₂, r = some (x₁, x₂) ∧ x₁.vec ≠ x₂.vec) ∨
      (∃ x₁ x₂, r = some (x₁, x₂) ∧ x₁.vec = x₂.vec)) (by
    rintro (_ | ⟨x₁, x₂⟩) hsome
    · simp at hsome
    · by_cases hv : x₁.vec = x₂.vec
      · exact Or.inr ⟨x₁, x₂, rfl, hv⟩
      · exact Or.inl ⟨x₁, x₂, rfl, hv⟩)
  exact hmono.trans (hor.trans (add_le_add hdiff hsame))

end forking

end LeanDa.CommittedSoundness

end
