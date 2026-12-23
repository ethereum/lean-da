module

public import Model.Costs
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.EvalDist.ProbabilityBounds

@[expose] public section

/-!
# Runs of games

The count of `withQueryCost` forgotten gives the computation back (`fst_map_withQueryCost`). A
game run against the lazily sampled random permutation, `runWithRandomPermutation`: an output
map is a map of the run (`runWithRandomPermutation_map`), and an event after a step that is
impossible, whatever the oracles answer, unless the step's input has a property is at most as likely
as that property (`prEvent_runWithRandomPermutation_bind_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Games

open Model

/-! ## `withQueryCost` -/

section WithQueryCost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

theorem withQueryCost_pure (cost : ι → ℕ) (a : α) :
    withQueryCost cost (pure a : OracleComp spec α) = pure (a, 0) := rfl

theorem withQueryCost_query_bind (cost : ι → ℕ) (t : ι) (f : spec.Range t → OracleComp spec α) :
    withQueryCost cost (liftM (spec.query t) >>= f) = (do
      let u ← liftM (spec.query t)
      let r ← withQueryCost cost (f u)
      pure (r.1, cost t + r.2)) := rfl

/-- Forgetting the count gives the computation back. -/
theorem fst_map_withQueryCost (cost : ι → ℕ) (oa : OracleComp spec α) :
    Prod.fst <$> withQueryCost cost oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [withQueryCost_pure, map_pure]
  | query_bind t k ih =>
      simp only [withQueryCost_query_bind, map_bind, map_pure]
      refine bind_congr fun u ↦ ?_
      rw [bind_pure_comp]
      exact ih u

end WithQueryCost

/-! ## Runs against the lazily sampled random permutation -/

variable {α β : Type}

/-- An output map of a game is a map of its run. -/
theorem runWithRandomPermutation_map (f : α → β) (X : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (f <$> X) = f <$> runWithRandomPermutation X := by
  simp [runWithRandomPermutation, simulateQ_map]

/-- The run of a counted computation, its count forgotten. -/
theorem prEvent_runWithRandomPermutation_withQueryCost (X : OracleComp RandomPermutationOracles α)
    (Q : α → Prop) :
    Pr{let a ← runWithRandomPermutation (withQueryCost permutationCallCost X)}[Q a.1] =
      Pr{let a ← runWithRandomPermutation X}[Q a] := by
  conv_rhs => rw [← fst_map_withQueryCost permutationCallCost X, runWithRandomPermutation_map]
  rw [prEvent_map]

/-- An event after a step that, whatever the oracles answer, is impossible unless the step's input
has the property `Q`, is at most as likely as `Q`. -/
theorem prEvent_runWithRandomPermutation_bind_le (X : OracleComp RandomPermutationOracles α)
    (F : α → OracleComp RandomPermutationOracles β) (P : β → Prop) (Q : α → Prop)
    (h : ∀ a, ¬Q a → ∀ b ∈ support (F a), ¬P b) :
    Pr{let b ← runWithRandomPermutation (X >>= F)}[P b] ≤
      Pr{let a ← runWithRandomPermutation X}[Q a] := by
  classical
  simp only [runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind]
  rw [map_bind]
  set Z := (simulateQ lazyRandomPermutationOracles X).run []
  refine (prEvent_bind_mono_of_forall_le Z
    (fun p ↦ (fun x ↦ x.1) <$> (simulateQ lazyRandomPermutationOracles (F p.1)).run p.2) pure P
    (fun p ↦ Q p.1) fun p ↦ ?_).trans (le_of_eq ?_)
  swap
  · rw [bind_pure]
    exact (prEvent_map Z _ Q).symm
  by_cases hq : Q p.1
  · simp only [map_pure, prEvent_pure_prop, hq, ite_true]
    exact prEvent_le_one _
  · rw [prEvent_eq_zero_of_forall_mem_support]
    · exact bot_le
    intro b hb
    refine h p.1 hq b ?_
    rw [← StateT.run'_eq] at hb
    exact support_simulateQ_run'_subset _ _ _ hb

end leanDA.Games

end
