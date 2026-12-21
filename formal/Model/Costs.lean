module

public import Model.RandomPermutationModel

/-!
# Counting calls

The cost of a computation in queries: a computation together with the total cost of the queries it
makes, a query `t` costing `cost t`. The games of `Model/` count the adversary's calls of `π` and
`π⁻¹` with it (`permutationCallCost`), and bound the probability of winning within a budget.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`, `OracleComp.construct`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanDA.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

end leanDA.Model

end
