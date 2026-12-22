module

public import Model.Costs
public import Model.ArgumentSystem
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Completeness of an argument system

An argument system is complete for a relation in the random permutation model when no adversary
finds a statement and a witness in the relation on which the honest prover's proof is rejected. The
adversary chooses the statement and the witness after its calls of `π` and `π⁻¹`. The game counts
these calls, and completeness bounds the probability that the verifier rejects with at most `q` of
them. A pair outside the relation does not count as a win.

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

variable {Statement Witness Proof : Type}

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

end leanDA.Model

end
