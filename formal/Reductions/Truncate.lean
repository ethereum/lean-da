module

public import Model.Costs

@[expose] public section

/-!
# Cutting an adversary to a budget

The games of `Model/` bound the probability of winning with the adversary's calls of `π` and
`π⁻¹` within a budget, counted in the event; the idealized-model arguments need adversaries within
the budget on every path. An adversary cut to the budget (`truncateCalls`) does not ask a call
beyond it, and goes on with a fixed answer (`idleCall`). That it is within the budget on every path
and wins at least as often within it is proved in `Proof/Truncate.lean`.
-/

open OracleComp OracleSpec

namespace leanDA.Games

open Model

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

end leanDA.Games

end
