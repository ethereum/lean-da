module

public import Model.KnowledgeSoundness
public import Proof.Games
public import Proof.Truncate

@[expose] public section

/-!
# The log of the calls of `π` and `π⁻¹`

Running a computation with its calls of `π` and `π⁻¹` logged (`loggedPermutationOracles`) is
running it with its calls counted: the log grows by one entry per call
(`map_run_loggedPermutationOracles`), and forgetting the log gives the computation back
(`run'_loggedPermutationOracles`).
-/

open OracleComp OracleSpec

namespace leanDA.Games

open Model

variable {α β : Type}

/-- **The log counts the calls**: from a log `l`, the run's output and log length are the output and
`l.length` plus the count of calls. -/
theorem map_run_loggedPermutationOracles (X : OracleComp RandomPermutationOracles α)
    (l : PermutationLog) :
    (fun z ↦ (z.1, z.2.length)) <$> (simulateQ loggedPermutationOracles X).run l =
      (fun r ↦ (r.1, l.length + r.2)) <$> withQueryCost permutationCallCost X := by
  induction X using OracleComp.inductionOn generalizing l with
  | pure a => simp [withQueryCost_pure]
  | query_bind t k ih =>
    rw [simulateQ_query_bind, withQueryCost_query_bind]
    rcases t with n | q
    · change (fun z ↦ (z.1, z.2.length)) <$> ((liftM (RandomPermutationOracles.query (.inl n)) >>=
          fun u ↦ simulateQ loggedPermutationOracles (k u)) : StateT PermutationLog
            (OracleComp RandomPermutationOracles) _).run l = _
      simp only [StateT.run_bind, map_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
        bind_assoc, pure_bind]
      refine bind_congr fun u ↦ ?_
      rw [ih u l]
      simp [permutationCallCost, bind_pure_comp]
    · change (fun z ↦ (z.1, z.2.length)) <$> ((do
          let answer ← liftM (RandomPermutationOracles.query (.inr q))
          modify (· ++ [(q, answer)])
          let u ← pure answer
          simulateQ loggedPermutationOracles (k u)) : StateT PermutationLog
            (OracleComp RandomPermutationOracles) _).run l = _
      simp only [StateT.run_bind, map_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
        bind_assoc, pure_bind, StateT.run_modify]
      refine bind_congr fun u ↦ ?_
      rw [ih u]
      simp only [List.length_append, List.length_cons, List.length_nil, permutationCallCost,
        map_pure]
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun r ↦ ?_
      simp only [Function.comp_apply]
      congr 2
      omega

/-- The run with the log forgotten is the computation. -/
theorem run'_loggedPermutationOracles (X : OracleComp RandomPermutationOracles α)
    (l : PermutationLog) : (simulateQ loggedPermutationOracles X).run' l = X := by
  have h := congrArg (Prod.fst <$> ·) (map_run_loggedPermutationOracles X l)
  simp only [Functor.map_map] at h
  rw [StateT.run'_eq, h, fst_map_withQueryCost]

end leanDA.Games

end
