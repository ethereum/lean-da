module

public import Model.ErasureCodeCommitment
import Proof.LeanDa.Completeness

@[expose] public section

/-!
# leanDA: completeness

For every function `π` on the Keccak state, honest cell openings verify and Reed–Solomon-encoded
batches satisfy the batch relation at their per-blob Merkle roots.
-/

namespace leanDA

open Model

theorem completeness : Complete :=
  LeanDa.leanDa_complete

end leanDA

end
