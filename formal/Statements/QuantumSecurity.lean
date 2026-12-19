module

public import Model.Quantum.ErasureCodeCommitment
public import Model.ErasureCodeCommitment
import Proof.Quantum.Main

/-!
# EIP-8479: security in the quantum random permutation model

Each of `q` rounds acts on `P` parallel slots. Direction, input and response registers may be
entangled. The proof serializes the slots, so these bounds depend on total work `P * q`, not
separately on depth. Classical verification is additional to the adversary's budget.

`qrpmBound T n l` charges `6 T² (54 (T+1)³ / 2^512 + n / 2^256)` plus the probability of
an exceptional permutation and the error from recording `l` classical permutation calls.
-/

namespace leanDA

/-- Two different cells cannot both open at one column except within the collision bound.
Each opening costs 16 leaf permutations and seven internal-node permutations. -/
public theorem qrpmPositionBinding (P q : ℕ) :
    Model.Quantum.PositionBinding P q
      (let T := 24 * P * q + 138
       Model.Quantum.qrpmBound T T 46) :=
  Proof.Quantum.positionBinding P q

/-- Committed membership soundness for `r` blobs. The two field challenges contribute at
most `8191²` bad seeds, once for the whole batch, not once per blob. -/
public theorem qrpmMembershipSoundness (r P q : ℕ) :
    Model.Quantum.MembershipSound r P q
      (let l := Model.relationCalls r
       let T := 24 * P * q + 3 * l
       Model.Quantum.qrpmBound T ((r + 3) * T + (2^13 - 1)^2) l) :=
  Proof.Quantum.membershipSoundness r P q

open scoped ENNReal

/-- At most `2^55` adversarial slots give at least 64 bits of position binding. -/
public theorem qrpmPositionBinding64 (P q : ℕ) (hw : P * q ≤ 2^55) :
    Model.Quantum.PositionBinding P q (1 / 2^64) := by
  intro a ha
  refine (qrpmPositionBinding P q a ha).trans (Proof.Quantum.bound_le ?_ ?_ (by decide))
  all_goals rw [Nat.mul_assoc]; omega

/-- The same `2^-64` guarantee for batches of up to 128 blobs. -/
public theorem qrpmMembershipSoundness64 (r P q : ℕ) (hr : r ≤ 128) (hw : P * q ≤ 2^55) :
    Model.Quantum.MembershipSound r P q (1 / 2^64) := by
  have hl : Model.relationCalls r ≤ 2^19 := by unfold Model.relationCalls; omega
  have ht : 24 * P * q + 3 * Model.relationCalls r ≤ 2^60 := by rw [Nat.mul_assoc]; omega
  intro a ha
  refine (qrpmMembershipSoundness r P q a ha).trans (Proof.Quantum.bound_le ht ?_ hl)
  have h := Nat.mul_le_mul (Nat.add_le_add_right hr 3) ht
  omega

end leanDA
