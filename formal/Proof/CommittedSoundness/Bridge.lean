module

public import Proof.CommittedSoundness.Fork
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.SimSemantics.Measure
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# The game and the recorded run agree

After fv-pq-da, `CommittedSoundness/Bridge.lean`. The game runs the adversary against the lazily
sampled random oracle `romImpl`; `runTrace` runs the same caching logic (`roImpl`), but draws the
answers of cache misses from the counted challenge oracle. Under uniform semantics of the
challenge oracle the two runs are equal in distribution (`evalDistEq_fst_run_wrapped`), so the
game's winning probability is the probability that the recorded run wins
(`prEvent_game_eq_runTrace`). Answering the wrapped oracles by uniform sampling turns a wrapped
computation into a `ProbComp` equal in distribution (`simulateQ_uniformImpl_evalDistEq`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type} [SampleableType L] [UniformAnswerMeasure (Unit →ₒ L)]

/-- Answering coins and the challenge oracle by uniform sampling preserves the distribution of
every computation over `wrappedSpec L`. -/
theorem simulateQ_uniformImpl_evalDistEq {α : Type} (oa : OracleComp (wrappedSpec L) α) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp +
      uniformSampleImpl (spec := (Unit →ₒ L))) oa =ᵈ oa := by
  let : MeasurableSpace α := ⊤
  refine EvalDistEq.of_evalDist_eq (evalDist_simulateQ_eq_of_forall _ (fun t ↦ ?_) oa)
  rw [OracleSpec.AnswerMeasure.toMeasure_eq_uniformOn]
  rcases t with n | u
  · simp only [QueryImpl.add_apply_inl, QueryImpl.ofLift_eq_id', QueryImpl.id'_apply]
    exact evalDist_liftM_query_uniform (spec := unifSpec) n
  · let : MeasurableSpace L := ⊤
    let : MeasurableSpace ((wrappedSpec L).Range (.inr u)) := ‹MeasurableSpace L›
    simp only [QueryImpl.add_apply_inr, uniformSampleImpl_apply]
    exact SampleableType.evalDist_uniformSample

/-- A coin query of the wrapped spec is a coin query of `ProbComp`, in distribution. -/
theorem query_inl_evalDistEq (n : ℕ) :
    (liftM ((wrappedSpec L).query (Sum.inl n)) : OracleComp (wrappedSpec L) (Fin (n + 1))) =ᵈ
      (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  refine (simulateQ_uniformImpl_evalDistEq (L := L) _).symm.trans ?_
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.ofLift_eq_id',
    QueryImpl.id'_apply]
  exact .rfl

/-- The challenge query is a uniform sample, in distribution. -/
theorem query_inr_evalDistEq :
    (liftM ((wrappedSpec L).query (Sum.inr ())) : OracleComp (wrappedSpec L) L) =ᵈ
      ($ᵗ L : ProbComp L) := by
  refine (simulateQ_uniformImpl_evalDistEq (L := L) _).symm.trans ?_
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inr, uniformSampleImpl_apply]
  exact .rfl

/-- A `pure` of the wrapped spec is the same `pure` of `ProbComp`, in distribution. -/
theorem pure_evalDistEq {α : Type} (x : α) :
    (pure x : OracleComp (wrappedSpec L) α) =ᵈ (pure x : ProbComp α) :=
  EvalDistEq.of_forall_prEvent_eq fun p ↦ by
    classical
    rw [prEvent_pure, prEvent_pure]

variable [DecidableEq Com]

/-- The run through the caching simulator against the counted challenge oracle and the run
against the lazily sampled random oracle are equal in distribution, from any cache and any miss
log. -/
theorem evalDistEq_fst_run_wrapped {α : Type} (prog : OracleComp (unifSpec + (Com →ₒ L)) α)
    (cache : (Com →ₒ L).QueryCache) (log : List Com) :
    Prod.fst <$> (simulateQ (unifForward Com L + roImpl Com L) prog).run (cache, log) =ᵈ
      (simulateQ (Com →ₒ L).romImpl prog).run' cache := by
  induction prog using OracleComp.inductionOn generalizing cache log with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure, StateT.run'_eq]
      exact pure_evalDistEq x
  | query_bind t mx ih =>
      rw [run_simulateQ_query_bind, StateT.run'_eq, run_simulateQ_query_bind, map_bind,
        map_bind]
      cases t with
      | inl n =>
          have hW : ((unifForward Com L + roImpl Com L) (Sum.inl n)).run (cache, log) =
              (liftM ((wrappedSpec L).query (Sum.inl n)) : OracleComp _ _) >>=
                fun u ↦ pure (u, (cache, log)) := by
            simp [QueryImpl.add_apply_inl, unifForward]
          have hR : ((Com →ₒ L).romImpl (Sum.inl n)).run cache =
              (liftM (unifSpec.query n) : ProbComp _) >>= fun u ↦ pure (u, cache) := by
            simp [QueryImpl.add_apply_inl, unifFwdImpl]
          rw [hW, hR, bind_assoc, bind_assoc]
          simp only [pure_bind]
          exact (query_inl_evalDistEq n).bind fun u ↦ ih u cache log
      | inr com =>
          cases hcache : cache com with
          | some v =>
              have hR : ((Com →ₒ L).romImpl (Sum.inr com)).run cache = pure (v, cache) :=
                QueryImpl.withCaching_run_some _ hcache
              rw [QueryImpl.add_apply_inr, roImpl_run_hit hcache, hR, pure_bind, pure_bind]
              exact ih v cache log
          | none =>
              have hR : ((Com →ₒ L).romImpl (Sum.inr com)).run cache =
                  ($ᵗ L : ProbComp L) >>= fun u ↦ pure (u, cache.cacheQuery com u) := by
                rw [OracleSpec.romImpl_apply_inr, QueryImpl.withCaching_run_none _ hcache,
                  uniformSampleImpl_apply, map_eq_bind_pure_comp]
                rfl
              rw [QueryImpl.add_apply_inr, roImpl_run_miss hcache, hR, bind_assoc, bind_assoc]
              simp only [pure_bind]
              exact (query_inr_evalDistEq (L := L)).bind fun u ↦
                ih u (cache.cacheQuery com u) (log ++ [com])

/-- **The game is the recorded run**: the game's winning probability is the probability that
`runTrace` wins, under uniform semantics of the challenge oracle. -/
theorem prEvent_game_eq_runTrace (code : Set Vec) [DecidablePred (· ∈ code)]
    (commit : Vec → Com) (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec) :
    Pr{let b ← game code commit checker adversary}[b = true] =
      Pr{let t ← runTrace code commit checker adversary}[t.win = true] := by
  have h := (evalDistEq_fst_run_wrapped (withChallenge adversary) ∅ []).prEvent_eq
    (fun out ↦ winOn code commit checker out = true)
  rw [prEvent_map, StateT.run'_eq, prEvent_map] at h
  simp only [game, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [← h, runTrace, bind_pure_comp, prEvent_map]

end LeanDa.CommittedSoundness

end
