module

public import Proof.Algebra.ReedSolomon
public import Mathlib.Data.Finset.Card

/-!
# Systematicity and 50% MDS / 64-cell unique recovery

Proves:
- `encodeRow_systematic`: the first `2^13` symbols (first 64 cells) of `encodeRow p` equal `p`;
- `encodeRow_unique_of_symbols`: any `2^13` of the `2^14` codeword symbols uniquely determine `p`;
- `encodeRow_unique_of_cells`: any `64` of the `128` cells uniquely determine `p`.
-/

open Polynomial

@[expose] public section

namespace LeanDa.Algebra

open LeanVM.Parameters

theorem encodeRow_systematic (p : Payload) (a : Fin (2 ^ logK)) :
    encodeRow p ⟨a.val, by dsimp only [logK, logM] at *; omega⟩ = p a := by
  rw [encodeRow_eq_interpolate, interpolate]
  exact Lagrange.eval_interpolate_at_node p point_injOn (Finset.mem_univ a)

theorem encodeRow_unique_of_symbols (p₁ p₂ : Payload)
    (S : Finset (Fin (2 ^ logM))) (hS : 2 ^ logK ≤ S.card)
    (h : ∀ b ∈ S, encodeRow p₁ b = encodeRow p₂ b) :
    p₁ = p₂ := by
  have hP : interpolate p₁ - interpolate p₂ ∈ degreeLT E (2 ^ 13) :=
    Submodule.sub_mem _ (interpolate_mem p₁) (interpolate_mem p₂)
  let domS : Finset E := S.image fun b : Fin (2 ^ logM) ↦ ι (point b)
  have hcard : domS.card = S.card :=
    Finset.card_image_of_injective S point_injective
  have hzero : interpolate p₁ - interpolate p₂ = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero domS ?_ ?_
    · rw [hcard]
      exact lt_of_lt_of_le (mem_degreeLT.mp hP) (by exact_mod_cast hS)
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      rw [eval_sub, ← encodeRow_eq_interpolate, ← encodeRow_eq_interpolate, h b hb, sub_self]
  have heq : interpolate p₁ = interpolate p₂ := sub_eq_zero.mp hzero
  funext a
  have h1 := encodeRow_systematic p₁ a
  have h2 := encodeRow_systematic p₂ a
  rw [← h1, ← h2, encodeRow_eq_interpolate, encodeRow_eq_interpolate, heq]

theorem encodeRow_unique_of_cells (p₁ p₂ : Payload)
    (C : Finset (Fin cellsPerRow)) (hC : 64 ≤ C.card)
    (h : ∀ j ∈ C, rowCell (encodeRow p₁) j = rowCell (encodeRow p₂) j) :
    p₁ = p₂ := by
  let idx : Fin cellsPerRow × Fin cellSymbols → Fin (2 ^ logM) :=
    fun p ↦ ⟨cellSymbols * p.1.val + p.2.val, by
      dsimp only [cellSymbols, cellsPerRow, logM] at *; omega⟩
  have hinj : Function.Injective idx := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [idx, cellSymbols] at hval
    have h1 : a.1.val = b.1.val := by omega
    have h2 : a.2.val = b.2.val := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  let S : Finset (Fin (2 ^ logM)) := (C ×ˢ (Finset.univ : Finset (Fin cellSymbols))).image idx
  refine encodeRow_unique_of_symbols p₁ p₂ S ?_ ?_
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
    dsimp only [logK, cellSymbols] at *
    omega
  · intro b hb
    obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hb
    have hj : j ∈ C := (Finset.mem_product.mp hjs).1
    exact congrFun (h j hj) s

end LeanDa.Algebra

end
