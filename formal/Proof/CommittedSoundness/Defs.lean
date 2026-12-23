module

public import Reductions.CommittedSoundness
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
`com` bounds the game (`ForkingBound.lean`). The checker, the adversary and the winning condition
(`CodeChecker`, `Adversary`, `winOn`, `withChallenge`) are defined in
`Reductions/CommittedSoundness.lean`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type}

/-- `δ`-soundness: a fixed vector outside the code passes the check with probability at most `δ`
over uniform randomness. -/
def CodeChecker.Sound [SampleableType L] (checker : CodeChecker Vec L) (code : Set Vec)
    (δ : ℝ≥0∞) : Prop :=
  ∀ c ∉ code, Pr{let l ← ($ᵗ L : ProbComp L)}[checker.check l c = true] ≤ δ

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
