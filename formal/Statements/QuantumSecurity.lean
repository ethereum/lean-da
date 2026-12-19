module

public import Model.Quantum.ErasureCodeCommitment
public import Model.ErasureCodeCommitment
import Proof.Quantum.Main

/-!
# leanDA: security in the quantum random permutation model

Each of `q` rounds acts coherently on `P` parallel slots (direction, input, and response registers
may be entangled). Classical verification is additional to the adversary's budget.
-/

namespace leanDA

open scoped ENNReal

/-- Per-blob position binding in the QRPM: general `(P, q)` bound together with `≤ 2^-64` whenever
`P * q ≤ 2^55`. -/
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
QRPM: general `(r, P, q)` bound together with `≤ 2^-64` whenever `r ≤ 128` and `P * q ≤ 2^55`. -/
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
