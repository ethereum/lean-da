module

public import Model.RandomPermutationModel
public import Model.Costs
public import VCVio.EvalDist.ProbabilityNotation

/-!
# Collision resistance

Collisions of a hash function, in two settings.

- **A fixed function** `hash`: the collision advantage of an adversary is the probability that it
  returns two different inputs with the same hash. A fixed function with more inputs than outputs
  has collisions, so some adversary (one that returns a collision) always wins: a bound on this
  advantage is a statement about a given adversary, such as the explicit reduction of a theorem,
  whose running time one can read off.
- **A hash computed from the random permutation** `π` of the Keccak state
  (`Model/RandomPermutationModel.lean`): the adversary calls `π` and `π⁻¹` and returns two inputs;
  it wins if they differ and their hashes, computed with calls of `π`, are equal. The game counts
  every call of `π` and `π⁻¹`: the adversary's and those that hash its two inputs, since a long
  input costs many calls of `π` to hash. Collision resistance bounds the probability that the
  adversary wins with at most `q` calls in all.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `ProbComp`, `OracleComp` and their output distributions.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`).
- **Mathlib**: `ENNReal`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Model

variable {α β : Type}

/-! ## A fixed function -/

/-- The collision advantage of an adversary against a fixed function `hash`: the probability that
it returns two different inputs that `hash` maps to the same value. -/
noncomputable def collisionAdvantage (hash : α → β) (adversary : ProbComp (α × α)) : ℝ≥0∞ :=
  Pr{let ⟨x, x'⟩ ← adversary}[x ≠ x' ∧ hash x = hash x']

/-! ## A hash computed from the random permutation -/

/-- The collision game in the random permutation model, for a hash computed with calls of `π`: the
adversary queries coins, `π` and `π⁻¹`, and returns two inputs, and the game hashes both. It returns
whether the adversary wins (the inputs differ and their hashes are equal) and the number of calls of
`π` and `π⁻¹` in the game: the adversary's and those that hash the two inputs. -/
noncomputable def collisionGame [DecidableEq α] [DecidableEq β]
    (hash : α → OracleComp RandomPermutationOracles β)
    (adversary : OracleComp RandomPermutationOracles (α × α)) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  -- the adversary and the hashing of its two inputs, their calls of `π` and `π⁻¹` counted (a coin
  -- costs nothing)
  let ((x, x', y, y'), calls) ← withQueryCost permutationCallCost (do
    let (x, x') ← adversary
    let y ← hash x
    let y' ← hash x'
    return (x, x', y, y'))
  return (decide (x ≠ x') && decide (y = y'), calls)

/-- Collision resistance up to `bound` in the random permutation model: for every adversary and
every `q`, the probability that it wins the collision game, run against the lazily sampled random
permutation, with at most `q` calls of `π` and `π⁻¹` in all (its own and those that hash its two
inputs) is at most `bound q`. The adversary may exceed `q` in some runs, but those runs are not part
of the event whose probability is bounded. -/
def CollisionResistant [DecidableEq α] [DecidableEq β]
    (hash : α → OracleComp RandomPermutationOracles β) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (adversary : OracleComp RandomPermutationOracles (α × α)),
    Pr{let ⟨won, calls⟩ ← runWithRandomPermutation (collisionGame hash adversary)}[
      won = true ∧ calls ≤ q] ≤ bound q

end leanDA.Model

end
