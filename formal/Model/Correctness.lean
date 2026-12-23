module

public import Model.Costs
public import Model.ErasureCodeCommitment
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Correctness of an erasure code commitment

An erasure code commitment is correct in the random permutation model when no adversary finds a
message and a position at which an honest opening fails: the scheme commits to the message, opens
the position, and the verifier rejects the codeword's symbol there (Foundations of Data
Availability Sampling, eprint 2023/1079, the completeness of Definition 8). The adversary chooses
the message and the position after its calls of `π` and `π⁻¹`. The game counts these calls, and
correctness bounds the probability that the opening fails with at most `q` of them.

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

/-- A correctness adversary: it queries coins, `π` and `π⁻¹`, and returns a message and a
position. -/
abbrev CorrectnessAdversary (Message Position : Type) :=
  OracleComp RandomPermutationOracles (Message × Position)

/-- The correctness game: the adversary queries coins, `π` and `π⁻¹`, and then chooses a message
and a position. The game commits to the message, opens the position, and verifies the codeword's
symbol at that position with that opening against the commitment. It returns whether the verifier
accepts and the number of calls of `π` and `π⁻¹` made by the adversary. -/
noncomputable def correctnessGame
    (scheme : ErasureCodeCommitment Message Position Symbol Commitment State Opening)
    (adversary : CorrectnessAdversary Message Position) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  -- the adversary, its calls of `π` and `π⁻¹` counted (a coin costs nothing)
  let ((message, position), calls) ← withQueryCost permutationCallCost adversary
  let (commitment, state) ← scheme.commit message
  let opening ← scheme.openAt state position
  let accepted ← scheme.verify commitment position (scheme.code.encode message position) opening
  return (accepted, calls)

/-- Correctness up to `failure`: for every adversary and every `q`, the probability that the
correctness game, run against the lazily sampled random permutation, rejects with at most `q` calls
of `π` and `π⁻¹` by the adversary is at most `failure q`. The calls of `π` by the commitment, the
opening and the verifier are not charged to `q`. The adversary may exceed `q` in some runs, but
those runs are not part of the event whose probability is bounded. -/
def Correct (scheme : ErasureCodeCommitment Message Position Symbol Commitment State Opening)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : CorrectnessAdversary Message Position),
    Pr{let ⟨accepted, adversaryCalls⟩ ←
        runWithRandomPermutation (correctnessGame scheme adversary)}[
      accepted = false ∧ adversaryCalls ≤ q] ≤ failure q

end leanDA.Model

end
