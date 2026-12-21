module

public import Model.Correctness
public import Model.Completeness
public import Model.PositionBinding
public import Model.CodeBinding
public import Model.KnowledgeSoundness
public import Model.CollisionResistance
public import Model.RandomPermutationModel
public import Scheme.Spec
public import Scheme.Keccak
public import Reductions.PositionBinding
public import Reductions.CodeBinding
public import Reductions.Membership
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Comparator challenge: headline theorems of leanDA

This file imports only `Model/`, `Scheme/`, `Reductions/` and `Mathlib.Data.Finset.Card` (no
`Proof/` modules) and states all 6 headline theorems with `sorry` proofs. Run `lake comparator`
from `formal/` to check in a `bwrap` sandbox that the proof library (`leanDA`) proves these exact
statements using only `[propext, Quot.sound, Classical.choice]`.
-/

namespace leanDA

open OracleComp Model LeanDa
open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (hashKeccak hashWith)
open LeanDa.Membership (membershipCollisionReduction)
open scoped ENNReal

/-! ## Correctness -/

theorem correctness (r numChallenges : ℕ) (hd : 3 * numChallenges ≤ 17) {Proof : Type}
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    {failure : ℕ → ℝ≥0∞} (h : argumentSystem.Complete relation failure) :
    Correct (scheme r numChallenges argumentSystem)
      fun q ↦ failure (q + challengeCalls numChallenges r) :=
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
      (∀ j ∈ C, LeanDa.rowCell (LeanDa.encodeRow p₁) j = LeanDa.rowCell (LeanDa.encodeRow p₂) j) →
        p₁ = p₂) :=
  sorry

/-! ## Position binding -/

theorem positionBinding (r numChallenges : ℕ) {Proof : Type}
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    (adversary : PositionBindingAdversary (Fin r × Fin cellsPerRow) Cell
      ((Fin r → Digest) × Proof) CellOpening) (q : ℕ) :
    positionBindingAdvantage (scheme r numChallenges argumentSystem) adversary q ≤
      collisionAdvantage hashKeccak (positionBindingReduction adversary) :=
  sorry

/-! ## Code binding -/

theorem codeBinding (r numChallenges : ℕ) (hd : 3 * numChallenges ≤ 17) {Proof : Type}
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)
    (adversary : SchemeCodeBindingAdversary r Proof) (q : ℕ) :
    (codeBindingAdvantage (scheme r numChallenges argumentSystem) adversary q -
        (knowledgeSoundnessAdvantage argumentSystem relation extractor
            (knowledgeReduction numChallenges adversary) (q + challengeCalls numChallenges r) +
          collisionAdvantage hashKeccak
            (batchCollisionReduction numChallenges adversary extractor) +
          collisionAdvantage hashKeccak (cellCollisionReduction numChallenges adversary extractor) +
          ((q + 2 * challengeCalls numChallenges r) ^ 2 : ℝ≥0∞) / 2 ^ 509)) ^ 2 ≤
      ((q + challengeCalls numChallenges r : ℕ) + 1 : ℝ≥0∞) *
        (collisionAdvantage hashKeccak (membershipCollisionReduction adversary extractor q) +
          ((2 ^ 13 - 1) / 2 ^ 192) ^ numChallenges + (2 ^ (192 * numChallenges) : ℝ≥0∞)⁻¹) :=
  sorry

/-! ## Collision resistance of the hash in the random permutation model -/

theorem collisionResistance :
    CollisionResistant (hashWith queryPermutation) fun q ↦
      ((q ^ 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  sorry

/-! ## Random permutation model equivalence -/

theorem randomPermutationModelEquiv {α : Type}
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation game =ᵈ
      uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game :=
  sorry

end leanDA

end
