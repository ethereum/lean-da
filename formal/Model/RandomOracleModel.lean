module

public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# The random oracle model

The hash that derives the Fiat–Shamir challenges of an erasure code commitment is modelled as a
random oracle `H` from `Input` to `Output`, which every party queries. Every other hash of the
scheme is a fixed function, computed by the algorithms themselves. This file has the lazily
sampled random oracle, the oracles of the model, the run of a computation in it, and the count of
its calls of `H`.

## External dependencies

This module depends on:
- **VCVio**: `OracleSpec`, `OracleComp`, `ProbComp`, `unifSpec`, `QueryImpl`, `simulateQ`,
  `OracleComp.construct`, `SampleableType` and the uniform draw `$ᵗ`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanDA.Model

variable {Input Output : Type}

/-! ## The random oracle, lazily sampled -/

/-- The state of a lazily sampled random oracle: for each input, the answer fixed so far, if any. -/
abbrev RandomOracleTable (Input Output : Type) := Input → Option Output

/-- The lazily sampled random oracle `H`. An input asked before gets the answer recorded for it; a
new input gets a uniform answer, which is recorded. -/
noncomputable def lazyRandomOracle [DecidableEq Input] [SampleableType Output] :
    QueryImpl (Input →ₒ Output) (StateT (RandomOracleTable Input Output) ProbComp) :=
  fun x ↦ StateT.mk fun table ↦
    match table x with
    | some y => pure (y, table)
    | none => (fun y ↦ (y, Function.update table x (some y))) <$> ($ᵗ Output)

/-! ## The oracles of the model and a game's run -/

/-- The oracles of the model: coins, and the random oracle `H` from `Input` to `Output`. -/
abbrev RandomOracles (Input Output : Type) := unifSpec + (Input →ₒ Output)

/-- A call `H x` of the random oracle. -/
def queryRandomOracle (x : Input) : OracleComp (RandomOracles Input Output) Output :=
  liftM ((RandomOracles Input Output).query (.inr x))

/-- The cost of a query of the model in calls of `H`: one for `H`, none for a coin. A query of the
model is `.inl n` (a coin) or `.inr x` (`H x`). -/
def randomOracleCallCost : ℕ ⊕ Input → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The oracles of the model answered: the coins as they are, `H` lazily sampled. -/
noncomputable def lazyRandomOracles [DecidableEq Input] [SampleableType Output] :
    QueryImpl (RandomOracles Input Output) (StateT (RandomOracleTable Input Output) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr x => lazyRandomOracle x

/-- A computation run in the model: its queries answered by the lazily sampled random oracle,
starting with no answer fixed. -/
noncomputable def runWithRandomOracle [DecidableEq Input] [SampleableType Output] {α : Type}
    (game : OracleComp (RandomOracles Input Output) α) : ProbComp α :=
  (simulateQ lazyRandomOracles game).run' fun _ ↦ none

/-! ## Counting calls -/

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (cost : ι → ℕ) (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

end leanDA.Model

end
