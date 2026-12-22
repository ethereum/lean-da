module

public import Model.Costs
public import VCVio.EvalDist.ProbabilityNotation

/-!
# An argument system

The syntax of a non-interactive argument system in the random permutation model: a prover that
proves a statement with a witness, and a verifier of a statement and a proof. Both are
computations over the model's oracles (coins, `π` and `π⁻¹`). There is no setup. The relation that
the argument proves is not part of the syntax: it is a parameter of the security notions.

The two notions this development assumes of an argument system:

- **Completeness**: no adversary finds a statement and a witness in the relation on which the
  honest prover's proof is rejected. The adversary chooses the statement and the witness after its
  calls of `π` and `π⁻¹`. The game counts these calls, and completeness bounds the probability that
  the verifier rejects with at most `q` of them. A pair outside the relation does not count as a
  win.
- **Straight-line knowledge soundness**: no adversary finds a statement and a proof that the
  verifier accepts while the extractor, run on the statement, the proof and the adversary's calls
  of `π` and `π⁻¹` with their answers, fails to output a witness for the statement. The extractor
  neither calls `π` nor runs the adversary again. The game counts the adversary's calls, and the
  advantage is the probability that the adversary wins with at most `q` of them. The extractor is a
  parameter of the notion, not quantified: a reduction that runs the extractor is only as efficient
  as the extractor, so the theorems name it.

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

/-- A non-interactive argument system: the prover of a statement with a witness, which returns a
proof, and the verifier of a statement and a proof. -/
structure ArgumentSystem (Statement Witness Proof : Type) where
  prove : Statement → Witness → OracleComp RandomPermutationOracles Proof
  verify : Statement → Proof → OracleComp RandomPermutationOracles Bool

variable {Statement Witness Proof : Type}

/-! ## Completeness -/

/-- A completeness adversary: it queries coins, `π` and `π⁻¹`, and returns a statement and a
witness. -/
abbrev CompletenessAdversary (Statement Witness : Type) :=
  OracleComp RandomPermutationOracles (Statement × Witness)

/-- The completeness game: the adversary queries coins, `π` and `π⁻¹`, and then chooses a statement
and a witness. If they are in the relation, the game proves the statement with the witness and
verifies the proof; it returns whether the verifier rejects, and the number of calls of `π` and
`π⁻¹` made by the adversary. Outside the relation, the adversary does not win. -/
noncomputable def completenessGame (argumentSystem : ArgumentSystem Statement Witness Proof)
    (relation : Statement → Witness → Bool)
    (adversary : CompletenessAdversary Statement Witness) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  -- the adversary, its calls of `π` and `π⁻¹` counted (a coin costs nothing)
  let ((statement, witness), calls) ← withQueryCost permutationCallCost adversary
  if relation statement witness then
    let proof ← argumentSystem.prove statement witness
    let accepted ← argumentSystem.verify statement proof
    return (!accepted, calls)
  else
    return (false, calls)

/-- Completeness for `relation` up to `failure`: for every adversary and every `q`, the probability
that the completeness game, run against the lazily sampled random permutation, rejects an honest
proof with at most `q` calls of `π` and `π⁻¹` by the adversary is at most `failure q`. The calls of
`π` by the prover and the verifier are not charged to `q`. The adversary may exceed `q` in some
runs, but those runs are not part of the event whose probability is bounded. -/
def ArgumentSystem.Complete (argumentSystem : ArgumentSystem Statement Witness Proof)
    (relation : Statement → Witness → Bool) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : CompletenessAdversary Statement Witness),
    Pr{let ⟨rejected, adversaryCalls⟩ ←
        runWithRandomPermutation (completenessGame argumentSystem relation adversary)}[
      rejected = true ∧ adversaryCalls ≤ q] ≤ failure q

/-! ## Straight-line knowledge soundness -/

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
