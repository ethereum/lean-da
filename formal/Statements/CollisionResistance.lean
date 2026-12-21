module

public import Model.CollisionResistance
public import Scheme.Keccak
import Proof.CollisionResistance

@[expose] public section

/-!
# leanDA: collision resistance of the hash in the random permutation model

The hash of leanDA is the first `5` lanes (`40` bytes, `320` bits) of SHAKE256 over Keccak-f[1600];
`hashKeccak` is `hashWith` over Keccak-f[1600]. In the random permutation model, `hashWith π`
over the random permutation `π` is collision resistant: an adversary with at most `q` calls of `π`
and `π⁻¹` in all, its own and those that hash its two inputs, returns two different inputs with the
same hash with probability at most `(q² + 1) / 2^320 + q² / 2^509`.
-/

namespace leanDA

open Model
open LeanVM.Protocol.KeccakHash (hashWith)
open scoped ENNReal

theorem collisionResistance :
    CollisionResistant (hashWith queryPermutation) fun q ↦
      ((q ^ 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  CollisionResistance.collisionResistant_hashWith

end leanDA

end
