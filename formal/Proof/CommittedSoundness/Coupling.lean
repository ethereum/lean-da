module

public import Proof.CommittedSoundness.Fork

@[expose] public section

/-!
# Support invariants of the recorded run

After fv-pq-da, `CommittedSoundness/Coupling.lean`. Every cached commitment is in the miss log;
the output commitment is logged and its challenge is cached; the miss log stays within the query
budget; so on the support of `runTrace`, winning is the fork point being defined.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type} [DecidableEq Com]

/-- `withChallenge`, with its final query spelled as a lifted sum-spec query. -/
theorem withChallenge_eq (adversary : OracleComp (unifSpec + (Com →ₒ L)) (Com × Vec)) :
    withChallenge adversary =
      adversary >>= fun out ↦
        (liftM ((unifSpec + (Com →ₒ L)).query (Sum.inr out.1))) >>= fun l ↦
          pure (out.1, out.2, l) := by
  unfold withChallenge
  simp only [monad_norm]
  rfl

theorem simulateQ_hasQuery (q : Com) :
    simulateQ (unifForward Com L + roImpl Com L)
      (HasQuery.query (spec := (Com →ₒ L)) (m := OracleComp (unifSpec + (Com →ₒ L))) q) =
      roImpl Com L q := by
  change simulateQ (unifForward Com L + roImpl Com L)
    (liftM (liftM ((Com →ₒ L).query q) : OracleQuery (unifSpec + (Com →ₒ L)) _)) = _
  simp [simulateQ_query]

theorem run_simulateQ_liftM_query_bind {β : Type} (st : SimState Com L) (q : Com)
    (f : L → OracleComp (unifSpec + (Com →ₒ L)) β) :
    (simulateQ (unifForward Com L + roImpl Com L)
        ((liftM ((Com →ₒ L).query q) : OracleComp (unifSpec + (Com →ₒ L)) L) >>= f)).run st =
      (roImpl Com L q).run st >>= fun x ↦
        (simulateQ (unifForward Com L + roImpl Com L) (f x.1)).run x.2 := by
  rw [simulateQ_bind, QueryImpl.simulateQ_add_liftM_query_right, StateT.run_bind]

/-- Every cached commitment stays in the miss log. -/
theorem cached_mem_queryLog_of_support {α : Type} {oa : OracleComp (unifSpec + (Com →ₒ L)) α}
    (st : SimState Com L) {z : α × SimState Com L}
    (hz : z ∈ support ((simulateQ (unifForward Com L + roImpl Com L) oa).run st))
    (hinv : ∀ com : Com, (st.1 com).isSome → com ∈ st.2) :
    ∀ com : Com, (z.2.1 com).isSome → com ∈ z.2.2 := by
  induction oa using OracleComp.inductionOn generalizing st z with
  | pure x =>
      obtain rfl : z = (x, st) := by
        simpa [simulateQ_pure, StateT.run_pure, support_pure] using hz
      exact hinv
  | query_bind t mx ih =>
      rw [simulateQ_query_bind, StateT.run_bind, support_bind] at hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨us, hus, hz'⟩ := hz
      cases t with
      | inl i =>
          rcases st with ⟨cache, log⟩
          obtain ⟨u, rfl⟩ : us ∈ Set.range (fun u ↦ (u, cache, log)) := by
            simpa [QueryImpl.add_apply_inl, unifForward, support_map] using hus
          exact ih u (cache, log) hz' hinv
      | inr com =>
          rcases st with ⟨cache, log⟩
          cases hcache : cache com with
          | some v =>
              simp [QueryImpl.add_apply_inr, roImpl, StateT.run_bind, StateT.run_get,
                hcache] at hus
              subst hus
              exact ih v (cache, log) hz' hinv
          | none =>
              simp [QueryImpl.add_apply_inr, roImpl, StateT.run_bind, StateT.run_get,
                hcache, StateT.run_set] at hus
              obtain ⟨u, rfl⟩ := hus
              refine ih u ((cache.cacheQuery com u : (Com →ₒ L).QueryCache), log ++ [com]) hz' ?_
              intro com' hcom'
              by_cases heq : com' = com
              · exact List.mem_append_right _ (heq ▸ List.mem_singleton_self com)
              · rw [QueryCache.cacheQuery_of_ne cache u heq] at hcom'
                exact List.mem_append_left _ (hinv com' hcom')

/-- On the support of the simulated `withChallenge`, the output's challenge is cached and its
commitment is logged. -/
theorem chal_cached_of_support (adversary : Adversary Com L Vec) {com : Com} {c : Vec} {l : L}
    {st : SimState Com L}
    (hz : ((com, c, l), st) ∈ support ((simulateQ (unifForward Com L + roImpl Com L)
      (withChallenge adversary)).run (∅, []))) :
    st.1 com = some l ∧ com ∈ st.2 := by
  unfold withChallenge at hz
  rw [simulateQ_bind, StateT.run_bind, support_bind] at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨⟨⟨o1, o2⟩, st₁⟩, hout, hz⟩ := hz
  have hinv : ∀ com : Com, (st₁.1 com).isSome → com ∈ st₁.2 :=
    cached_mem_queryLog_of_support (∅, []) hout (by simp)
  dsimp only at hz
  rw [run_simulateQ_liftM_query_bind, support_bind] at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨⟨l', st₂⟩, hl, hz⟩ := hz
  have heq : ((com, c, l), st) = ((o1, o2, l'), st₂) := by
    simpa [simulateQ_pure, StateT.run_pure, support_pure] using hz
  obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ : (com = o1 ∧ c = o2 ∧ l = l') ∧ st = st₂ := by
    simpa [Prod.ext_iff] using heq
  rcases st₁ with ⟨cache, log⟩
  cases hcache : cache com with
  | some v =>
      rw [roImpl_run_hit hcache] at hl
      simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨hcache, hinv com (by simp [hcache])⟩
  | none =>
      simp [roImpl, StateT.run_bind, StateT.run_get, hcache, StateT.run_set] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨QueryCache.cacheQuery_self cache com l,
        List.mem_append_right _ (List.mem_singleton_self _)⟩

variable {code : Set Vec} [DecidablePred (· ∈ code)] {commit : Vec → Com}
  {checker : CodeChecker Vec L}

/-- On the support of `runTrace`, the commitment is logged and its challenge is cached. -/
theorem trace_com_mem_queryLog (adversary : Adversary Com L Vec) {trace : Trace Com L Vec}
    (htrace : trace ∈ support (runTrace code commit checker adversary)) :
    trace.com ∈ trace.queryLog ∧ trace.roCache trace.com = some trace.chal := by
  unfold runTrace at htrace
  rw [support_bind] at htrace
  simp only [Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at htrace
  obtain ⟨⟨⟨com, c, l⟩, st⟩, hz, rfl⟩ := htrace
  have h := chal_cached_of_support adversary hz
  exact ⟨h.2, h.1⟩

/-- With at most `Q` random-oracle queries, the miss log has at most `Q + 1` entries (one more
for the final query). -/
theorem trace_queryLog_length_le {adversary : Adversary Com L Vec} {Q : ℕ}
    (hA : HashQueryBound adversary Q) {trace : Trace Com L Vec}
    (htrace : trace ∈ support (runTrace code commit checker adversary)) :
    trace.queryLog.length ≤ Q + 1 := by
  unfold runTrace at htrace
  rw [support_bind] at htrace
  simp only [Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at htrace
  obtain ⟨⟨out, st⟩, hz, rfl⟩ := htrace
  have hbound : HashQueryBound (withChallenge adversary) (Q + 1) := by
    rw [withChallenge_eq]
    refine OracleComp.isQueryBoundP_bind hA fun out _ ↦ ?_
    change HashQueryBound _ (0 + 1)
    rw [hashQueryBound_query_bind_iff]
    exact ⟨Nat.one_pos, fun u ↦ by simp [HashQueryBound]⟩
  simpa using queryLog_length_le_of_hashQueryBound hbound (∅, []) hz

/-- On the support of `runTrace`, winning is the fork point being defined. -/
theorem win_iff_forkPoint_isSome {adversary : Adversary Com L Vec} {Q : ℕ}
    (hA : HashQueryBound adversary Q) {trace : Trace Com L Vec}
    (htrace : trace ∈ support (runTrace code commit checker adversary)) :
    trace.win = true ↔ (forkPoint Q trace).isSome := by
  constructor
  · intro hwin
    have hmem := (trace_com_mem_queryLog adversary htrace).1
    have hlen := trace_queryLog_length_le hA htrace
    have hidx : trace.queryLog.findIdx (· == trace.com) < Q + 1 :=
      lt_of_lt_of_le (List.findIdx_lt_length_of_exists ⟨trace.com, hmem, by simp⟩) hlen
    simp [forkPoint, hwin, hmem, hidx]
  · intro hsome
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    exact win_of_forkPoint_eq_some hs

end LeanDa.CommittedSoundness

end
