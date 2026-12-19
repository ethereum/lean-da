module

public import Model.Costs
public import Model.ErasureCodeCommitment
public import Model.Quantum.ErasureCodeCommitment
public import Model.RandomPermutationModel
public import Scheme.Spec
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Comparator challenge: headline theorems of EIP-8479 leanDA

This file imports only `Model/`, `Scheme/Spec.lean`, and `Mathlib.Data.Finset.Card` (no `Proof/`
modules) and states all 8 headline theorems with `sorry` proofs. Run `lake comparator` from
`formal/` to check in a `bwrap` sandbox that the proof library (`leanDA`) proves these exact
statements using only `[propext, Quot.sound, Classical.choice]`.
-/

namespace leanDA

open OracleComp Model
open scoped ENNReal

/-! ## Completeness -/

theorem completeness : Complete :=
  sorry

/-! ## Erasure code (systematicity and 50% MDS recovery) -/

theorem erasureCode :
    (∀ (p : LeanDa.Payload) (a : Fin (2 ^ LeanDa.logK)) (h : a.val < 2 ^ LeanDa.logM),
      LeanDa.encodeRow p ⟨a.val, h⟩ = p a) ∧
    (∀ (p₁ p₂ : LeanDa.Payload) (S : Finset (Fin (2 ^ LeanDa.logM))),
      2 ^ LeanDa.logK ≤ S.card →
      (∀ b ∈ S, LeanDa.encodeRow p₁ b = LeanDa.encodeRow p₂ b) → p₁ = p₂) ∧
    (∀ (p₁ p₂ : LeanDa.Payload) (C : Finset (Fin LeanDa.cellsPerRow)),
      64 ≤ C.card →
      (∀ j ∈ C, LeanDa.rowCell (LeanDa.encodeRow p₁) j = LeanDa.rowCell (LeanDa.encodeRow p₂) j) → p₁ = p₂) :=
  sorry

/-! ## Classical security (RPM) -/

theorem positionBinding :
    PositionBinding fun Q ↦ (Q : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255 :=
  sorry

theorem membershipSoundness :
    MembershipSound fun r Q ↦
      ((Q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 230 +
        ((r : ℝ≥0∞) + 4) * ((Q : ℝ≥0∞) + (relationCalls r : ℝ≥0∞)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 :=
  sorry

/-! ## Post-quantum security (QRPM) -/

theorem qrpmPositionBinding (P q : ℕ) :
    Model.Quantum.PositionBinding P q
      (let T := 24 * P * q + 138
       Model.Quantum.qrpmBound T T 46)
    ∧
    (P * q ≤ 2 ^ 55 → Model.Quantum.PositionBinding P q (1 / 2 ^ 64)) :=
  sorry

theorem qrpmMembershipSoundness (r P q : ℕ) :
    Model.Quantum.MembershipSound r P q
      (let l := Model.relationCalls r
       let T := 24 * P * q + 3 * l
       Model.Quantum.qrpmBound T ((r + 3) * T + (2 ^ 13 - 1) ^ 2) l)
    ∧
    (r ≤ 128 → P * q ≤ 2 ^ 55 → Model.Quantum.MembershipSound r P q (1 / 2 ^ 64)) :=
  sorry

/-! ## Honest costs -/

theorem fixedCosts :
    CostsAtMost 23 2175
      (fun r ↦ (32 * r + 12) / 136 + 1)
      (fun r ↦ (32 * r + 12) / 136 + 1)
      relationCalls :=
  sorry

/-! ## Random permutation model equivalence -/

theorem randomPermutationModelEquiv {α : Type}
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation game =ᵈ
      uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game :=
  sorry

end leanDA

end
