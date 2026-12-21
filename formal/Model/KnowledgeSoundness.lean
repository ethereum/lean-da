module

public import Model.ArgumentSystem
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Straight-line knowledge soundness of an argument system

An argument system is knowledge sound for a relation, with a straight-line extractor, in the random
permutation model when no adversary finds a statement and a proof that the verifier accepts while
the extractor, run on the statement, the proof and the adversary's calls of `π` and `π⁻¹` with
their answers, fails to output a witness for the statement. The extractor neither calls `π` nor
runs the adversary again. The game counts the adversary's calls, and the advantage is the
probability that the adversary wins with at most `q` of them.

The extractor is a parameter of the notion, not quantified: a reduction that runs the extractor is
only as efficient as the extractor, so the theorems name it.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`, `simulateQ`, `QueryImpl`, and the output distribution of a computation.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`).
- **Mathlib**: `ENNReal`, `StateT`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Model

/-- The calls of `π` and `π⁻¹` of a computation with their answers, oldest first. -/
abbrev PermutationLog := List (PermutationQuery KeccakState × KeccakState)

/-- The model's oracles, each call of `π` and `π⁻¹` appended with its answer to the log; a coin is
not logged. -/
noncomputable def loggedPermutationOracles :
    QueryImpl RandomPermutationOracles (StateT PermutationLog (OracleComp RandomPermutationOracles))
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr query => do
    let answer ← liftM (RandomPermutationOracles.query (.inr query))
    modify (· ++ [(query, answer)])
    pure answer

variable {Statement Witness Proof : Type}

/-- A straight-line extractor: a witness from a statement, a proof, and the calls of `π` and `π⁻¹`
of the adversary that output them, with their answers. -/
abbrev StraightLineExtractor (Statement Witness Proof : Type) :=
  Statement → Proof → PermutationLog → Witness

/-- A knowledge-soundness adversary: it queries coins, `π` and `π⁻¹`, and returns a statement and a
proof. -/
abbrev KnowledgeSoundnessAdversary (Statement Proof : Type) :=
  OracleComp RandomPermutationOracles (Statement × Proof)

/-- The knowledge-soundness game: it runs the adversary, logging its calls of `π` and `π⁻¹`,
verifies its proof of its statement, and runs the extractor on the statement, the proof and the
log. It returns whether the adversary wins (the verifier accepts and the extracted witness is not a
witness for the statement) and the number of calls of `π` and `π⁻¹` made by the adversary. -/
noncomputable def knowledgeSoundnessGame
    (argumentSystem : ArgumentSystem Statement Witness Proof)
    (relation : Statement → Witness → Bool)
    (extractor : StraightLineExtractor Statement Witness Proof)
    (adversary : KnowledgeSoundnessAdversary Statement Proof) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  let ((statement, proof), log) ← (simulateQ loggedPermutationOracles adversary).run []
  let accepted ← argumentSystem.verify statement proof
  let witness := extractor statement proof log
  return (accepted && !relation statement witness, log.length)

/-- The knowledge-soundness advantage of an adversary with at most `q` calls of `π` and `π⁻¹`, for
a relation and an extractor: the probability that it wins the knowledge-soundness game, run against
the lazily sampled random permutation, with at most `q` calls. The verifier's calls of `π` are not
charged to `q`. The adversary may exceed `q` in some runs, but those runs are not part of the
event. -/
noncomputable def knowledgeSoundnessAdvantage
    (argumentSystem : ArgumentSystem Statement Witness Proof)
    (relation : Statement → Witness → Bool)
    (extractor : StraightLineExtractor Statement Witness Proof)
    (adversary : KnowledgeSoundnessAdversary Statement Proof) (q : ℕ) : ℝ≥0∞ :=
  Pr{let ⟨won, adversaryCalls⟩ ←
      runWithRandomPermutation
        (knowledgeSoundnessGame argumentSystem relation extractor adversary)}[
    won = true ∧ adversaryCalls ≤ q]

/-- Straight-line knowledge soundness for `relation` with the extractor `extractor`, up to
`bound`: for every adversary and every `q`, the knowledge-soundness advantage with at most `q`
calls of `π` and `π⁻¹` is at most `bound q`. -/
def KnowledgeSound (argumentSystem : ArgumentSystem Statement Witness Proof)
    (relation : Statement → Witness → Bool)
    (extractor : StraightLineExtractor Statement Witness Proof)
    (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : KnowledgeSoundnessAdversary Statement Proof),
    knowledgeSoundnessAdvantage argumentSystem relation extractor adversary q ≤ bound q

end leanDA.Model

end
