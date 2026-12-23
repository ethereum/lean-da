module

public import Model.Costs
public import Model.ErasureCodeCommitment
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Code-binding of an erasure code commitment

No adversary can open a commitment at positions to symbols that no codeword has (Foundations of
Data Availability Sampling, eprint 2023/1079, Definition 10). The adversary calls `π` and `π⁻¹`
and returns a commitment and a list of positions, each with a symbol and an opening; it wins if the
verifier accepts every symbol and the symbols are not consistent with the code
(`ErasureCode.Consistent`). The game counts the adversary's calls, and the advantage is the
probability that it wins with at most `q` of them.

Unlike Definition 10, the adversary returns a list, which may name a position twice: two different
symbols at one position are not consistent with the code. This only strengthens the adversary.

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

variable {Message Position Symbol Commitment State Opening : Type}

/-- A code-binding adversary: it queries coins, `π` and `π⁻¹`, and returns a commitment and a list
of positions, each with a symbol and an opening. -/
abbrev CodeBindingAdversary (Position Symbol Commitment Opening : Type) :=
  OracleComp RandomPermutationOracles (Commitment × List (Position × Symbol × Opening))

open Classical in
/-- The code-binding game: it runs the adversary, and verifies each of its symbols at its position,
with its opening, against its commitment. It returns whether the adversary wins (the verifier
accepts every symbol and the symbols are not consistent with the code) and the number of calls of
`π` and `π⁻¹` made by the adversary. Consistency is decided classically: the game defines the event,
and nothing runs it. -/
noncomputable def codeBindingGame
    (scheme : ErasureCodeCommitment Message Position Symbol Commitment State Opening)
    (adversary : CodeBindingAdversary Position Symbol Commitment Opening) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  -- the adversary, its calls of `π` and `π⁻¹` counted (a coin costs nothing)
  let ((commitment, openings), calls) ← withQueryCost permutationCallCost adversary
  let verdicts ← openings.mapM fun (position, symbol, opening) ↦
    scheme.verify commitment position symbol opening
  let symbols := openings.map fun (position, symbol, _) ↦ (position, symbol)
  return (verdicts.all id && decide (¬ scheme.code.Consistent symbols), calls)

/-- The code-binding advantage of an adversary with at most `q` calls of `π` and `π⁻¹`: the
probability that it wins the code-binding game, run against the lazily sampled random permutation,
with at most `q` calls. The verifier's calls of `π` are not charged to `q`. The adversary may exceed
`q` in some runs, but those runs are not part of the event. -/
noncomputable def codeBindingAdvantage
    (scheme : ErasureCodeCommitment Message Position Symbol Commitment State Opening)
    (adversary : CodeBindingAdversary Position Symbol Commitment Opening) (q : ℕ) : ℝ≥0∞ :=
  Pr{let ⟨won, adversaryCalls⟩ ← runWithRandomPermutation (codeBindingGame scheme adversary)}[
    won = true ∧ adversaryCalls ≤ q]

/-- Code-binding up to `bound`: for every adversary and every `q`, the code-binding advantage with
at most `q` calls of `π` and `π⁻¹` is at most `bound q`. -/
def CodeBinding (scheme : ErasureCodeCommitment Message Position Symbol Commitment State Opening)
    (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : CodeBindingAdversary Position Symbol Commitment Opening),
    codeBindingAdvantage scheme adversary q ≤ bound q

end leanDA.Model

end
