module

public import Proof.Membership.RealWorld
public import Proof.Algebra.Subspace

@[expose] public section

/-!
# The batch membership check is sound

Blobs that are not all codewords pass the batch membership check on uniform lanes with probability
at most `((2^13 - 1) / 2^192)^n` (`batchChecker_sound`): the Reed–Solomon check of a row outside
the code fails for all but `2^13 - 1` challenges, and the lanes give independent uniform
challenges (`Algebra.bad_lanes_fraction_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Membership

/-- The soundness error of the batch membership check with `n` challenges. -/
noncomputable def checkError (numChallenges : ℕ) : ℝ≥0∞ := ((2 ^ 13 - 1) / 2 ^ 192) ^ numChallenges

/-- **The batch membership check is `checkError`-sound.** -/
theorem batchChecker_sound (r numChallenges : ℕ) :
    (batchChecker r numChallenges).Sound (codewords r) (checkError numChallenges) := by
  intro w hw
  have hbad : ∃ i, ¬IsCodeword (w i) := by
    by_contra h
    push Not at h
    exact hw h
  classical
  rw [SampleableType.prEvent_uniformSample]
  change _ / ((Fintype.card (Vector UInt64 (3 * numChallenges)) : ℕ) : ℝ≥0∞) ≤ _
  rw [Algebra.card_laneVectors]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  convert Algebra.bad_lanes_fraction_le (n := numChallenges) hbad <;> rfl

end LeanDa.Membership

end
