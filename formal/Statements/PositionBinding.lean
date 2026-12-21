module

public import Model.PositionBinding
public import Model.CollisionResistance
public import Reductions.PositionBinding
import Proof.PositionBinding

@[expose] public section

/-!
# leanDA: position binding

For every batch size `r`, every number of challenges `numChallenges` and every argument system, an
adversary that opens a position of a LeanDA commitment to two different cells wins at most as often
as its explicit reduction `LeanDa.positionBindingReduction` (`Reductions/PositionBinding.lean`)
finds a collision of the deployed hash `hashKeccak` (the first 40 bytes of SHAKE256 over
Keccak-f[1600]). The reduction runs the adversary once, answering its calls of `π` and `π⁻¹` with
the lazily sampled random permutation, then hashes the inputs of the two Merkle paths of the
adversary's output.
-/

namespace leanDA

open Model LeanDa
open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (hashKeccak)
open scoped ENNReal

theorem positionBinding (r numChallenges : ℕ) {Proof : Type}
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    (adversary : PositionBindingAdversary (Fin r × Fin cellsPerRow) Cell
      ((Fin r → Digest) × Proof) CellOpening) (q : ℕ) :
    positionBindingAdvantage (scheme r numChallenges argumentSystem) adversary q ≤
      collisionAdvantage hashKeccak (positionBindingReduction adversary) :=
  LeanDa.PositionBinding.positionBindingAdvantage_le argumentSystem adversary q

end leanDA

end
