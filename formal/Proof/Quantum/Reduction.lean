module

public import Proof.Quantum.Replay
public import Proof.Quantum.Fresh
public import Model.Quantum.ErasureCodeCommitment

/-! # Security of classical hash verifiers after quantum permutation queries -/

@[expose] public section

open Quantum Quantum.Sponge OracleSpec OracleComp MeasureTheory
open scoped ENNReal Classical

namespace leanDA.Proof.Quantum

open Model.Quantum

private theorem collision_mono {R S : Table} (h : ∀ m d, R m d → S m d) :
    Collision R → Collision S := by
  rintro ⟨a,b,d,hn,ha,hb⟩
  exact ⟨a,b,d,hn,h _ _ ha,h _ _ hb⟩

theorem position_hazard (T : ℕ) : Hazard Collision T T where
  mono := collision_mono
  empty := by rintro ⟨_,_,_,_,h,_⟩; exact h
  fresh := card_collision_le

private theorem change_filter {α : Type} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ d, p d → q d) (hc : (Finset.univ.filter q).card ≤ n) :
    (Finset.univ.filter p).card ≤ n :=
  (Finset.card_le_card (Finset.monotone_filter_right _ fun a _ ↦ h a)).trans hc

theorem membership_hazard (r T : ℕ) :
    Hazard (fun R ↦ Collision R ∨ Forgery r R) T ((r + 3) * T + (2^13 - 1)^2) where
  mono h := Or.imp (collision_mono h) (Forgery.mono h)
  empty := by
    rintro (h | ⟨_,_,_,_,_,h,_⟩)
    · exact (position_hazard T).empty h
    · exact h
  fresh hs hf hn m := by
    have hc := card_collision_or_forgery_le hs hf (fun h ↦ hn (.inl h)) (fun h ↦ hn (.inr h)) m
    exact @change_filter _ _ _ _ (fun d ↦ Classical.propDecidable _) _ _ (fun _ h ↦ h) hc

variable {W : QReg → Type} {A : QReg} {l n q : ℕ} {B : Table → Prop}

/-- The adversary has finished when the verifier starts. Its output selects a classical
algorithm; the verifier may choose later hash inputs adaptively. -/
theorem verifier_bound {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] (L : Layout X Z)
    (hX : Fintype.card X = 2^1088)
    (hp : permBadFrac X Z 18 ≤ ENNReal.ofReal (1 / 2^777))
    (x : QuantumComp LocalSig.instruments.{0} (qrpmSpec (X × Z)) W A)
    (hx : x.IsTotalQueryBound q) (ρ : SubState A)
    (v : (Σ u, W u) → OracleComp HashSpec Bool)
    (hc : ∀ p {z}, IsTranscript (v p) z → (z.2.map fun e ↦ (L.blocks e.1).length).sum ≤ l)
    (hs : ∀ p {R log}, IsTranscript (v p) (true, log) → Covers R log → B R)
    (hb : Hazard B (3 * (2 * q + l)) n) :
    qrpmEvalDistMap .instruments x ρ
      (fun φ p ↦ (logRun (answer L φ) (v p)).1) {true} ≤ qrpmBound (3 * (2 * q + l)) n l := by
  have hp' : permBadFrac X Z 18 ≤ (2 : ℝ≥0∞)⁻¹ ^ 777 := by
    refine hp.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
  have htail : ENNReal.ofReal (2 * ((l : ℝ) / 2 ^ 1088 + ((l : ℝ) + l) / 2 ^ 512)) =
      2 * ((l : ℝ≥0∞) / 2 ^ 1088 + 2 * (l : ℝ≥0∞) / 2 ^ 512) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast, ← two_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
  rw [qrpmEvalDistMap_eq_simulate L.mask, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  unfold qrpmBound
  rw [add_assoc]
  refine le_trans (average_le _ (fun π ↦ spongeEvalDistMap_apply_le_one _ _ _ _ _) ?_)
    (add_le_add hp' le_rfl)
  intro π hπ
  let oa := fun p ↦ simulateQ (reads L π) (v p)
  have cost : ∀ p i, IsQueryBoundP (oa p) (fun q ↦ q.port = i) l :=
    fun p ↦ replay_bound L π (v p) (hc p)
  have h := spongeEvalDistMap_le_of_reads (simulate L.mask .instruments π x)
    (isQueryBound_simulate L.mask .instruments π hx) oa cost ρ
    (fun t p ↦ (logRun (answer L (spongePerm (L.mask, t.2) π)) (v p)).1)
    (fun r ↦ IsTranscript (oa ⟨r.1,r.2.1⟩) r.2.2 ∧ r.2.2.1 = true)
    (fun t p ↦ by
      have he := (replay_run L π t (v p)).1
      exact ⟨fun hw ↦ ⟨isTranscript_logRun _ _, he.trans hw⟩, fun hw ↦ he.symm.trans hw.2⟩)
    (bad L π B) (bad_upClosed L hb) (bad_empty L hb)
    (fun ⟨u,w,r⟩ D hE hD ↦ by
      let p : Σ u, W u := ⟨u,w⟩
      have eq : r = logRun (spongeAns D.fill) (oa p) :=
        eq_logRun_of_isTranscript _ hE.1 (fill_consistent hD)
      have hw : r.1 = true := hE.2
      rw [eq] at hw hD
      obtain ⟨hr, hcov⟩ := replay_run L π D.fill (v p)
      refine Or.inr (hs p ?_ (hcov D hD))
      have ht := isTranscript_logRun (answer L (spongePerm (L.mask, D.fill.2) π)) (v p)
      rw [← (hr.symm.trans hw)]
      exact ht)
    le_rfl (bad_fresh L hπ hb)
  rw [hX, L.size, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, htail] at h
  exact h

end leanDA.Proof.Quantum
