module

public import Model.Costs
import Proof.LeanDa.Costs

@[expose] public section

/-!
# leanDA: honest-party permutation costs

Worst-case calls of `π` for every honest operation: `23` for `verifyCellWith` (on any opening),
`2,175` for `blobRootWith`, `(32r + 12) / 136 + 1` for `batchCommitmentWith` and `challengesWith`,
and `relationCalls r = 2,175r + 3 * ((32r + 12) / 136 + 1)` for `relationWith`.
-/

namespace leanDA

open Model

theorem fixedCosts :
    CostsAtMost 23 2175
      (fun r ↦ (32 * r + 12) / 136 + 1)
      (fun r ↦ (32 * r + 12) / 136 + 1)
      relationCalls :=
  Proof.costsAtMost

end leanDA

end
