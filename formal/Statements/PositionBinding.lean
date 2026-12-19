module

public import Model.ErasureCodeCommitment
import Proof.LeanDa.RpmSecurity

@[expose] public section

/-!
# leanDA: position binding

In the random permutation model, any adversary making at most `Q` calls of `π` and `π⁻¹` on every
path opens a column of a blob commitment to two distinct cells with probability at most
`(Q + 46)² · 2^-255`.
-/

namespace leanDA

open Model
open scoped ENNReal

theorem positionBinding :
    PositionBinding fun Q ↦ ((Q : ℝ≥0∞) + 46) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255 :=
  LeanDa.Rpm.leanDa_positionBinding

end leanDA

end
