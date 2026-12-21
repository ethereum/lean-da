module

public import Proof.Games
public import Proof.Common.QueryCost

@[expose] public section

/-!
# From budgets in the event to budgets on every path

The games of `Model/` bound the probability of winning with the adversary's calls of `π` and
`π⁻¹` within a budget `b`, counted in the event; the idealized-model arguments need adversaries
within the budget on every path. An adversary cut to the budget (`truncateCalls`: a call beyond it
is not asked) is within it on every path (`truncateCalls_cost`), and, against any stateful
answering of the oracles, wins at least as often within the budget as the adversary
(`prEvent_withQueryCost_le_truncateCalls`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Games

open Model Common

/-! ## `withQueryCost` along binds -/

section WithQueryCost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

theorem withQueryCost_bind (cost : ι → ℕ) (oa : OracleComp spec α) (f : α → OracleComp spec β) :
    withQueryCost cost (oa >>= f) = (do
      let r ← withQueryCost cost oa
      let s ← withQueryCost cost (f r.1)
      pure (s.1, r.2 + s.2)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [pure_bind, withQueryCost_pure, zero_add, Prod.mk.eta, bind_pure]
  | query_bind t k ih =>
      simp only [bind_assoc, withQueryCost_query_bind, ih, pure_bind, Nat.add_assoc]

theorem withQueryCost_map (cost : ι → ℕ) (oa : OracleComp spec α) (f : α → β) :
    withQueryCost cost (f <$> oa) = (fun r ↦ (f r.1, r.2)) <$> withQueryCost cost oa := by
  rw [show f <$> oa = oa >>= fun a ↦ pure (f a) from (bind_pure_comp f oa).symm,
    withQueryCost_bind]
  simp only [withQueryCost_pure, map_pure, Nat.add_zero, bind_pure_comp]

/-- A counted computation followed by a continuation that, after a count `c` within the budget,
weighs at most what the budget leaves, weighs at most the budget on every path. -/
theorem queryCostAtMost_withQueryCost_bind (w : ι → ℕ) (oa : OracleComp spec α) (Q : ℕ)
    (h : QueryCostAtMost oa w Q) (K : α × ℕ → OracleComp spec β)
    (hK : ∀ a c, c ≤ Q → QueryCostAtMost (K (a, c)) w (Q - c)) :
    QueryCostAtMost (withQueryCost w oa >>= K) w Q := by
  induction oa using OracleComp.inductionOn generalizing Q K with
  | pure a =>
    rw [withQueryCost_pure, pure_bind]
    simpa using hK a 0 (Nat.zero_le _)
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [withQueryCost_query_bind]
    simp only [bind_assoc, pure_bind]
    rw [isWeightBound_query_bind_iff]
    refine ⟨h.1, fun u ↦ ih u (Q - w t) (h.2 u) (fun r ↦ K (r.1, w t + r.2)) fun a c hc ↦ ?_⟩
    have := hK a (w t + c) (by omega)
    rwa [show Q - (w t + c) = Q - w t - c by omega] at this

end WithQueryCost

/-! ## Cutting an adversary to a budget -/

/-- The answer of a call that is not asked. -/
def idleCall : (t : RandomPermutationOracles.Domain) → RandomPermutationOracles.Range t
  | .inl _ => (0 : Fin _)
  | .inr _ => (Vector.replicate 25 0 : KeccakState)

/-- A computation cut to `b` calls of `π` and `π⁻¹`: a call beyond the budget is not asked, and the
computation goes on with `idleCall`. -/
def truncateCalls {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ℕ → OracleComp RandomPermutationOracles α :=
  OracleComp.construct (fun a _ ↦ pure a)
    (fun t _ next b ↦
      if permutationCallCost t ≤ b then
        liftM (RandomPermutationOracles.query t) >>= fun u ↦ next u (b - permutationCallCost t)
      else next (idleCall t) b) oa

theorem truncateCalls_pure {α : Type} (a : α) (b : ℕ) :
    truncateCalls (pure a : OracleComp RandomPermutationOracles α) b = pure a := rfl

theorem truncateCalls_query_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α) (b : ℕ) :
    truncateCalls (liftM (RandomPermutationOracles.query t) >>= k) b =
      if permutationCallCost t ≤ b then
        liftM (RandomPermutationOracles.query t) >>= fun u ↦
          truncateCalls (k u) (b - permutationCallCost t)
      else truncateCalls (k (idleCall t)) b := by
  rw [truncateCalls, OracleComp.construct_query_bind]
  rfl

/-- **The cut computation makes at most `b` calls of `π` and `π⁻¹` on every path.** -/
theorem truncateCalls_cost {α : Type} (oa : OracleComp RandomPermutationOracles α) (b : ℕ) :
    QueryCostAtMost (truncateCalls oa b) permutationCallCost b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncateCalls_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h, fun u ↦ ih u _⟩
    · exact ih _ _

/-! ## Runs against a stateful answering of the oracles -/

variable {σ : Type} (impl : QueryImpl RandomPermutationOracles (StateT σ ProbComp))

theorem run'_simulateQ_bind {α β : Type} (X : OracleComp RandomPermutationOracles α)
    (F : α → OracleComp RandomPermutationOracles β) (s : σ) :
    (simulateQ impl (X >>= F)).run' s =
      (simulateQ impl X).run s >>= fun z ↦ (simulateQ impl (F z.1)).run' z.2 := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

/-- An event null after every step is null after a draw. -/
theorem prEvent_bind_eq_zero' {α β : Type} (X : ProbComp α) (F : α → ProbComp β) (P : β → Prop)
    (h : ∀ a, Pr{let y ← F a}[P y] = 0) : Pr{let y ← X >>= F}[P y] = 0 :=
  le_antisymm (prEvent_bind_le_of_forall_le _ _ _ fun a ↦ (h a).le) bot_le

/-- A counted computation whose count is already beyond `b`, followed by a continuation whose
event is null beyond `b`, has a null event. -/
theorem prEvent_withQueryCost_beyond {α β : Type} (oa : OracleComp RandomPermutationOracles α)
    (b c : ℕ) (hc : b < c) (F : α × ℕ → OracleComp RandomPermutationOracles β) (P : β → Prop)
    (hF : ∀ a n s, b < n → Pr{let y ← (simulateQ impl (F (a, n))).run' s}[P y] = 0) (s : σ) :
    Pr{let y ← (simulateQ impl (withQueryCost permutationCallCost oa >>= fun r ↦
      F (r.1, c + r.2))).run' s}[P y] = 0 := by
  rw [run'_simulateQ_bind]
  exact prEvent_bind_eq_zero' _ _ _ fun z ↦ hF _ _ _ (by omega)

/-- **The counted run of a computation within the budget `b`, against the counted run of the
computation cut to `b`**: for a continuation whose event is null beyond the budget, the cut
computation's event is at least as likely. -/
theorem prEvent_withQueryCost_le_truncateCalls {α β : Type}
    (oa : OracleComp RandomPermutationOracles α) (b : ℕ)
    (F : α × ℕ → OracleComp RandomPermutationOracles β) (P : β → Prop)
    (hF : ∀ a n s, b < n → Pr{let y ← (simulateQ impl (F (a, n))).run' s}[P y] = 0) (s : σ) :
    Pr{let y ← (simulateQ impl (withQueryCost permutationCallCost oa >>= F)).run' s}[P y] ≤
      Pr{let y ← (simulateQ impl (withQueryCost permutationCallCost (truncateCalls oa b) >>=
        F)).run' s}[P y] := by
  induction oa using OracleComp.inductionOn generalizing b F s with
  | pure a =>
    rw [truncateCalls_pure]
  | query_bind t k ih =>
    rw [truncateCalls_query_bind]
    split
    · rename_i hc
      rw [withQueryCost_query_bind, withQueryCost_query_bind]
      simp only [bind_assoc, pure_bind]
      rw [run'_simulateQ_bind, run'_simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
      exact ih z.1 (b - permutationCallCost t) (fun r ↦ F (r.1, permutationCallCost t + r.2))
        (fun a n s' hn ↦ hF _ _ _ (by omega)) z.2
    · rename_i hc
      rw [withQueryCost_query_bind]
      simp only [bind_assoc, pure_bind]
      rw [run'_simulateQ_bind]
      refine le_of_eq_of_le ?_ bot_le
      apply prEvent_bind_eq_zero'
      intro z
      exact prEvent_withQueryCost_beyond impl (k z.1) b _ (by omega) F P hF z.2

end leanDA.Games

end
