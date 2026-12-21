module

public import Proof.Logging

@[expose] public section

/-!
# Cutting a logged computation to a budget

A computation run with its calls logged, then a continuation that reads the log: if the
continuation's event is null once the log holds more than the budget's calls, cutting the
computation to the budget (`truncateCalls`) makes the event no less likely
(`prEvent_logged_le_truncateCalls`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Games

open Model

variable {α β : Type}

/-- The log after one call: a coin is not logged, a call of `π` or `π⁻¹` is appended. -/
def logStep : (t : RandomPermutationOracles.Domain) → RandomPermutationOracles.Range t →
    PermutationLog → PermutationLog
  | .inl _, _, l => l
  | .inr q, u, l => l ++ [((q, u) : PermutationQuery KeccakState × KeccakState)]

theorem length_logStep (t : RandomPermutationOracles.Domain) (u : RandomPermutationOracles.Range t)
    (l : PermutationLog) : (logStep t u l).length = l.length + permutationCallCost t := by
  rcases t with n | q <;> simp [logStep, permutationCallCost]

/-- One logged call. -/
theorem run_logged_query_bind (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α)
    (l : PermutationLog) :
    (simulateQ loggedPermutationOracles (liftM (RandomPermutationOracles.query t) >>= k)).run l =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ loggedPermutationOracles (k u)).run (logStep t u l) := by
  rw [simulateQ_query_bind]
  rcases t with n | q
  · change ((liftM (RandomPermutationOracles.query (.inl n)) >>=
        fun u ↦ simulateQ loggedPermutationOracles (k u)) : StateT PermutationLog
          (OracleComp RandomPermutationOracles) _).run l = _
    simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
      bind_assoc, pure_bind]
    rfl
  · change ((do
        let answer ← liftM (RandomPermutationOracles.query (.inr q))
        modify (· ++ [(q, answer)])
        let u ← pure answer
        simulateQ loggedPermutationOracles (k u)) : StateT PermutationLog
          (OracleComp RandomPermutationOracles) _).run l = _
    simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift,
      bind_assoc, pure_bind, StateT.run_modify]
    rfl

/-- The log only grows. -/
theorem length_le_of_mem_support_run_logged (X : OracleComp RandomPermutationOracles α)
    (l : PermutationLog) {z : α × PermutationLog}
    (hz : z ∈ support ((simulateQ loggedPermutationOracles X).run l)) : l.length ≤ z.2.length := by
  have h : (z.1, z.2.length) ∈ support ((fun z ↦ (z.1, z.2.length)) <$>
      (simulateQ loggedPermutationOracles X).run l) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  rw [map_run_loggedPermutationOracles, support_map] at h
  obtain ⟨r, -, hr⟩ := h
  simp only [Prod.mk.injEq] at hr
  omega

variable {σ : Type} (impl : QueryImpl RandomPermutationOracles (StateT σ ProbComp))

/-- **Cutting a logged computation to the budget `b`**: for a continuation whose event is null once
the log holds more than `b` calls beyond the initial log, the cut computation's event is at least
as likely. -/
theorem prEvent_logged_le_truncateCalls (oa : OracleComp RandomPermutationOracles α) (b : ℕ)
    (l : PermutationLog) (K : α × PermutationLog → OracleComp RandomPermutationOracles β)
    (P : β → Prop)
    (hK : ∀ a log s, l.length + b < log.length →
      Pr{let y ← (simulateQ impl (K (a, log))).run' s}[P y] = 0) (s : σ) :
    Pr{let y ← (simulateQ impl
        ((simulateQ loggedPermutationOracles oa).run l >>= K)).run' s}[P y] ≤
      Pr{let y ← (simulateQ impl
        ((simulateQ loggedPermutationOracles (truncateCalls oa b)).run l >>= K)).run' s}[P y] := by
  induction oa using OracleComp.inductionOn generalizing b l K s with
  | pure a => rw [truncateCalls_pure]
  | query_bind t k ih =>
    rw [truncateCalls_query_bind]
    split
    · rename_i hc
      rw [run_logged_query_bind, run_logged_query_bind, bind_assoc, bind_assoc,
        run'_simulateQ_bind, run'_simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
      refine ih z.1 (b - permutationCallCost t) (logStep t z.1 l) K
        (fun a log s' hlog ↦ hK a log s' ?_) z.2
      rw [length_logStep] at hlog
      omega
    · rename_i hc
      rw [run_logged_query_bind, bind_assoc, run'_simulateQ_bind]
      refine le_of_eq_of_le ?_ bot_le
      refine le_antisymm (prEvent_bind_le_of_forall_le _ _ _ fun z ↦ ?_) bot_le
      rw [run'_simulateQ_bind]
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ le_of_eq (hK _ _ _ ?_)
      have h1 := length_le_of_mem_support_run_logged _ _
        (mem_support_of_mem_support_simulateQ_run _ _ _ hw)
      rw [length_logStep] at h1
      exact Nat.lt_of_lt_of_le (by omega) h1

end leanDA.Games

end
