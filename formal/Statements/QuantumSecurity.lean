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

open scoped ENNReal

/-- Per-blob position binding in the QRPM: two different cells cannot both open at one column
except within the general collision bound (each opening costs 16 leaf permutations and 7 internal
node permutations), giving at least 64 bits of security whenever `P * q ≤ 2^55`. -/
public theorem qrpmPositionBinding (P q : ℕ) :
    Model.Quantum.PositionBinding P q
      (let T := 24 * P * q + 138
       Model.Quantum.qrpmBound T T 46)
    ∧
    (P * q ≤ 2 ^ 55 → Model.Quantum.PositionBinding P q (1 / 2 ^ 64)) := by
  refine ⟨Proof.Quantum.positionBinding P q, fun hw a ha ↦ ?_⟩
  refine (Proof.Quantum.positionBinding P q a ha).trans (Proof.Quantum.bound_le ?_ ?_ (by decide))
  all_goals rw [Nat.mul_assoc]; omega

/-- Batch committed membership soundness (including declared-root binding) for `r` blobs in the
QRPM: the two field challenges contribute at most `8191²` bad seeds once for the whole batch,
giving at least 64 bits of security whenever `r ≤ 128` and `P * q ≤ 2^55`. -/
public theorem qrpmMembershipSoundness (r P q : ℕ) :
    Model.Quantum.MembershipSound r P q
      (let l := Model.relationCalls r
       let T := 24 * P * q + 3 * l
       Model.Quantum.qrpmBound T ((r + 3) * T + (2 ^ 13 - 1) ^ 2) l)
    ∧
    (r ≤ 128 → P * q ≤ 2 ^ 55 → Model.Quantum.MembershipSound r P q (1 / 2 ^ 64)) := by
  refine ⟨Proof.Quantum.membershipSoundness r P q, fun hr hw a ha ↦ ?_⟩
  have hl : Model.relationCalls r ≤ 2 ^ 19 := by unfold Model.relationCalls; omega
  have ht : 24 * P * q + 3 * Model.relationCalls r ≤ 2 ^ 60 := by rw [Nat.mul_assoc]; omega
  refine (Proof.Quantum.membershipSoundness r P q a ha).trans (Proof.Quantum.bound_le ht ?_ hl)
  have h := Nat.mul_le_mul (Nat.add_le_add_right hr 3) ht
  omega

end leanDA
