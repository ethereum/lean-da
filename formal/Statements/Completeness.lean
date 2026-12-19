module

public import Model.ErasureCodeCommitment
import Proof.LeanDa.Completeness

@[expose] public section

/-!
# leanDA: completeness (EIP-8479)

For every function `π` on the Keccak state:
1. every column opening of a blob's 7-level domain-separated Merkle commitment verifies; and
2. for any batch size `r`, any `r` Reed–Solomon-encoded payloads satisfy EIP-8479's batch relation
   at their per-blob Merkle roots.
-/

namespace leanDA

open Model

theorem completeness : Complete :=
  LeanDa.leanDa_complete

end leanDA

end
