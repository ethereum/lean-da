module

public import Model.ErasureCodeCommitment
import Proof.LeanDa.RpmSecurity

@[expose] public section

/-!
# leanDA: committed membership soundness (EIP-8479)

In the random permutation model, for any batch size `r` and any adversary making at most `Q` calls
of `π` and `π⁻¹` on every path (the relation check itself is not charged), producing declared blob
roots and a batch containing a non-codeword blob satisfying EIP-8479's batch relation succeeds with
probability at most
`(Q + 1) · 2^-230 + (r + 4) · (Q + relationCalls r)² · 2^-256`.
-/

namespace leanDA

open Model
open scoped ENNReal

theorem membershipSoundness :
    MembershipSound fun r Q ↦
      ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 230 +
        ((r : ℝ≥0∞) + 4) * ((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 :=
  LeanDa.Rpm.leanDa_membershipSoundness

end leanDA

end
