module

public import Model.Costs
import Proof.LeanDa.Costs

@[expose] public section

/-!
# leanDA: the costs of the honest operations (EIP-8479)

Worst-case calls of `π` for EIP-8479 LeanDA's honest operations (`fixedCosts`):
- `verifyCell`: at most `23` permutations (`16` for the 2,052-byte domain-prefixed cell + `7` Merkle siblings);
- `blobRoot`: at most `2,175` permutations (`128 × 16 + 127` per blob);
- `batchCommitment`: at most `(32 * r + 12) / 136 + 1` permutations for `r` blob roots;
- `challenges`: at most `(32 * r + 12) / 136 + 1` permutations for `r` blob roots;
- `relation`: at most `relationCalls r = 2,175 * r + 3 * ((32 * r + 12) / 136 + 1)` permutations for `r` blobs.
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
