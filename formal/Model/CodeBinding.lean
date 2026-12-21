module

public import Model.ErasureCodeCommitment
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Code-binding of an erasure code commitment

No adversary can open a commitment at positions to symbols that no codeword has (Foundations of
Data Availability Sampling, eprint 2023/1079, Definition 10). The adversary calls the random oracle
`H` and returns a commitment and a list of positions, each with a symbol and an opening; it wins if
the verifier accepts every symbol and the symbols are not consistent with the code
(`ErasureCode.Consistent`). The game counts the adversary's calls of `H`, and the advantage is the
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

variable {Input Output Message Position Symbol Commitment State Opening : Type}

/-- A code-binding adversary: it queries coins and `H`, and returns a commitment and a list of
positions, each with a symbol and an opening. -/
abbrev CodeBindingAdversary (Input Output Position Symbol Commitment Opening : Type) :=
  OracleComp (RandomOracles Input Output) (Commitment × List (Position × Symbol × Opening))

/-- The code-binding game: it runs the adversary, and verifies each of its symbols at its position,
with its opening, against its commitment. It returns whether the verifier accepts every symbol, the
positions with their symbols, and the number of calls of `H` made by the adversary. -/
noncomputable def codeBindingGame
    (scheme : ErasureCodeCommitment Input Output Message Position Symbol Commitment State Opening)
    (adversary : CodeBindingAdversary Input Output Position Symbol Commitment Opening) :
    OracleComp (RandomOracles Input Output) (Bool × List (Position × Symbol) × ℕ) := do
  -- the adversary, its calls of `H` counted (a coin costs nothing)
  let ((commitment, openings), calls) ← withQueryCost randomOracleCallCost adversary
  let verdicts ← openings.mapM fun (position, symbol, opening) ↦
    scheme.verify commitment position symbol opening
  return (verdicts.all id, openings.map fun (position, symbol, _) ↦ (position, symbol), calls)

/-- The code-binding advantage of an adversary with at most `q` calls of `H`: the probability that,
in the code-binding game run against the lazily sampled random oracle, the verifier accepts every
symbol, the symbols are not consistent with the code, and the adversary makes at most `q` calls of
`H`. The verifier's calls of `H` are not charged to `q`. The adversary may exceed `q` in some runs,
but those runs are not part of the event. -/
noncomputable def codeBindingAdvantage [DecidableEq Input] [SampleableType Output]
    (scheme : ErasureCodeCommitment Input Output Message Position Symbol Commitment State Opening)
    (adversary : CodeBindingAdversary Input Output Position Symbol Commitment Opening)
    (q : ℕ) : ℝ≥0∞ :=
  Pr{let ⟨accepted, symbols, adversaryCalls⟩ ←
      runWithRandomOracle (codeBindingGame scheme adversary)}[
    accepted = true ∧ ¬ scheme.code.Consistent symbols ∧ adversaryCalls ≤ q]

/-- Code-binding up to `bound`: for every adversary and every `q`, the code-binding advantage with
at most `q` calls of `H` is at most `bound q`. -/
def CodeBinding [DecidableEq Input] [SampleableType Output]
    (scheme : ErasureCodeCommitment Input Output Message Position Symbol Commitment State Opening)
    (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : CodeBindingAdversary Input Output Position Symbol Commitment Opening),
    codeBindingAdvantage scheme adversary q ≤ bound q

end leanDA.Model

end
