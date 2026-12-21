module

public import Model.ErasureCodeCommitment
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Position-binding of an erasure code commitment

No adversary can open one position of a commitment to two different symbols (Foundations of Data
Availability Sampling, eprint 2023/1079, Definition 9). The adversary calls the random oracle `H`
and returns a commitment, a position, and two symbols, each with an opening; it wins if the symbols
differ and the verifier accepts both. The game counts the adversary's calls of `H`, and the
advantage is the probability that it wins with at most `q` of them.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp` and its output distribution.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`).
- **Mathlib**: `ENNReal`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Model

variable {Input Output Message Position Symbol Commitment State Opening : Type}

/-- A position-binding adversary: it queries coins and `H`, and returns a commitment, a position,
and two symbols, each with an opening. -/
abbrev PositionBindingAdversary (Input Output Position Symbol Commitment Opening : Type) :=
  OracleComp (RandomOracles Input Output) (Commitment × Position × Symbol × Opening × Symbol × Opening)

/-- The position-binding game: it runs the adversary, and verifies each of its two symbols at its
position, with its opening, against its commitment. It returns whether the adversary wins (the two
symbols differ and the verifier accepts both) and the number of calls of `H` made by the
adversary. -/
noncomputable def positionBindingGame [DecidableEq Symbol]
    (scheme : ErasureCodeCommitment Input Output Message Position Symbol Commitment State Opening)
    (adversary : PositionBindingAdversary Input Output Position Symbol Commitment Opening) :
    OracleComp (RandomOracles Input Output) (Bool × ℕ) := do
  -- the adversary, its calls of `H` counted (a coin costs nothing)
  let ((commitment, position, symbol, opening, symbol', opening'), calls) ←
    withQueryCost randomOracleCallCost adversary
  let accepted ← scheme.verify commitment position symbol opening
  let accepted' ← scheme.verify commitment position symbol' opening'
  return (decide (symbol ≠ symbol') && accepted && accepted', calls)

/-- The position-binding advantage of an adversary with at most `q` calls of `H`: the probability
that it wins the position-binding game, run against the lazily sampled random oracle, with at most
`q` calls of `H`. The verifier's calls of `H` are not charged to `q`. The adversary may exceed `q`
in some runs, but those runs are not part of the event. -/
noncomputable def positionBindingAdvantage [DecidableEq Input] [SampleableType Output]
    [DecidableEq Symbol]
    (scheme : ErasureCodeCommitment Input Output Message Position Symbol Commitment State Opening)
    (adversary : PositionBindingAdversary Input Output Position Symbol Commitment Opening)
    (q : ℕ) : ℝ≥0∞ :=
  Pr{let ⟨won, adversaryCalls⟩ ← runWithRandomOracle (positionBindingGame scheme adversary)}[
    won = true ∧ adversaryCalls ≤ q]

/-- Position-binding up to `bound`: for every adversary and every `q`, the position-binding
advantage with at most `q` calls of `H` is at most `bound q`. -/
def PositionBinding [DecidableEq Input] [SampleableType Output] [DecidableEq Symbol]
    (scheme : ErasureCodeCommitment Input Output Message Position Symbol Commitment State Opening)
    (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : PositionBindingAdversary Input Output Position Symbol Commitment Opening),
    positionBindingAdvantage scheme adversary q ≤ bound q

end leanDA.Model

end
