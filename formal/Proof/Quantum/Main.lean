module

public import Proof.Quantum.Reduction
public import Proof.Quantum.Verifier
public import Proof.Quantum.Parallel

/-! # Transfer the two EIP-8479 games to the compressed database bound -/

@[expose] public section

open Quantum Quantum.Sponge OracleSpec OracleComp LeanVM.Protocol.KeccakHash

namespace leanDA.Proof.Quantum

open Model Model.Quantum QuantumBridge

private theorem game_bound {P q l n : ℕ} {α : Type} {B : Table → Prop}
    (a : Adversary P α) (ha : QueryBound a q)
    (win : (KeccakState → KeccakState) → α → Bool) (v : α → OracleComp HashSpec Bool)
    (hv : ∀ (σ : KeccakState → KeccakState) out,
      (logRun (fun m ↦ (Id.run (keccak256With (fun x ↦ pure (σ x)) m)).toBytes) (v out)).1 =
        win σ out)
    (hc : ∀ out {z}, IsTranscript (v out) z → (z.2.map fun e ↦ e.1.length / 136 + 1).sum ≤ l)
    (hs : ∀ out {R log}, IsTranscript (v out) (true, log) → Covers R log → B R)
    (hb : Hazard B (24 * P * q + 3 * l) n) :
    runAdversary a (fun σ ↦ win σ) ≤ qrpmBound (24 * P * q + 3 * l) n l := by
  rw [Parallel.runAdversary_eq]
  have he : ∀ (φ : Equiv.Perm Parallel.State) out,
      win (keccakStateEquiv.trans (φ.trans keccakStateEquiv.symm)) out =
        (logRun (answer keccak φ) (v out)).1 := by
    intro φ out
    rw [← hv]
    have eq : (fun m ↦ (Id.run (keccak256With (fun x ↦ pure
        (keccakStateEquiv.permCongr.symm φ x)) m)).toBytes) = answer keccak φ := by
      funext m
      rw [keccak256With_eq_spongeHash (keccakStateEquiv.permCongr.symm φ),
        Equiv.apply_symm_apply]
      rfl
    exact congrArg (fun f ↦ (logRun f (v out)).1) eq
  simp_rw [he]
  rw [show 24 * P * q + 3 * l = 3 * (2 * (4 * P * q) + l) by ring] at hb ⊢
  refine verifier_bound keccak card_keccakRate keccak256_permBadFrac_le
    (Parallel.compile a) (Parallel.compile_bound ha) (SubState.basis ())
    (fun p ↦ v p.2.2) ?_ (fun p ↦ hs p.2.2) hb
  intro p z hz
  simp only [keccak, length_blocks]
  exact hc _ hz

theorem positionBinding (P q : ℕ) :
    Model.Quantum.PositionBinding P q
      (qrpmBound (24 * P * q + 3 * 46) (24 * P * q + 3 * 46) 46) :=
  fun a ha ↦ game_bound a ha positionWin positionVerifier logRun_positionVerifier
    positionVerifier_cost positionVerifier_sound (position_hazard _)

theorem membershipSoundness (r P q : ℕ) :
    Model.Quantum.MembershipSound r P q
      (qrpmBound (24 * P * q + 3 * relationCalls r)
        ((r + 3) * (24 * P * q + 3 * relationCalls r) + (2^13 - 1)^2) (relationCalls r)) :=
  fun a ha ↦ game_bound a ha (fun σ ↦ membershipWin σ) membershipVerifier
    (fun σ ↦ logRun_membershipVerifier σ) membershipVerifier_cost membershipVerifier_sound
    (membership_hazard r _)

open scoped ENNReal

set_option exponentiation.threshold 1100 in
/-- A common numerical envelope for both games. -/
theorem bound_le {T n l : ℕ} (ht : T ≤ 2^60) (hn : n ≤ 2^68) (hl : l ≤ 2^19) :
    qrpmBound T n l ≤ 1 / 2^64 := by
  have h : qrpmBound T n l ≤ qrpmBound (2^60) (2^68) (2^19) := by
    unfold qrpmBound
    gcongr
  refine h.trans ?_
  unfold qrpmBound
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  norm_num

end leanDA.Proof.Quantum
