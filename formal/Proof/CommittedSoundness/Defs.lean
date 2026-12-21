module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.EvalDist.ProbabilityNotation

@[expose] public section

/-!
# The committed soundness game

The game that isolates the core of code binding (after fv-pq-da, `CommittedSoundness/Defs.lean`).
A vector commits deterministically (`commit`); a code checker tests a vector against check
randomness (`check`), and is `δ`-sound when a fixed vector outside the code passes it for at most
a `δ` fraction of the randomness. The adversary queries coins and a random oracle `H` from
commitments to check randomness, and returns a commitment `com` and a vector `c`; it wins if `c` is
outside the code, passes the check on `H(com)`, and commits to `com`. The check's soundness does
not apply directly: the adversary may choose `c` after seeing `H(com)`. Rewinding at the query of
`com` bounds the game (`ForkingBound.lean`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type}

/-- A code checker for vectors of type `Vec` with check randomness `L`. -/
structure CodeChecker (Vec L : Type) where
  /-- The check of a vector on randomness `l`. -/
  check : L → Vec → Bool

/-- `δ`-soundness: a fixed vector outside the code passes the check with probability at most `δ`
over uniform randomness. -/
def CodeChecker.Sound [SampleableType L] (checker : CodeChecker Vec L) (code : Set Vec)
    (δ : ℝ≥0∞) : Prop :=
  ∀ c ∉ code, Pr{let l ← ($ᵗ L : ProbComp L)}[checker.check l c = true] ≤ δ

/-- A committed soundness adversary: it queries coins and the random oracle, and returns a
commitment and a vector. -/
abbrev Adversary (Com L Vec : Type) := OracleComp (unifSpec + (Com →ₒ L)) (Com × Vec)

/-- The winning condition on a commitment, a vector and the check randomness of the commitment. -/
def winOn (code : Set Vec) [DecidablePred (· ∈ code)] [DecidableEq Com] (commit : Vec → Com)
    (checker : CodeChecker Vec L) (out : Com × Vec × L) : Bool :=
  decide (out.2.1 ∉ code) && checker.check out.2.2 out.2.1 && decide (commit out.2.1 = out.1)

/-- The adversary, then the random oracle's answer on its commitment. -/
def withChallenge [DecidableEq Com] (adversary : Adversary Com L Vec) :
    OracleComp (unifSpec + (Com →ₒ L)) (Com × Vec × L) := do
  let (com, c) ← adversary
  let l ← (Com →ₒ L).query com
  return (com, c, l)

/-- **The committed soundness game**, run in the random oracle model from the empty cache. -/
noncomputable def game (code : Set Vec) [DecidablePred (· ∈ code)] [DecidableEq Com]
    [SampleableType L] (commit : Vec → Com) (checker : CodeChecker Vec L)
    (adversary : Adversary Com L Vec) : ProbComp Bool :=
  (simulateQ (Com →ₒ L).romImpl
    (winOn code commit checker <$> withChallenge adversary)).run' ∅

/-- A collision of the commitment: two different vectors with the same commitment. -/
def CommitCollision (commit : Vec → Com) (vv : Vec × Vec) : Prop :=
  vv.1 ≠ vv.2 ∧ commit vv.1 = commit vv.2

end LeanDa.CommittedSoundness

end
