module

public import Scheme.Spec
public import Mathlib.Data.Finset.Card
import Proof.Algebra.ErasureCode

@[expose] public section

/-!
# leanDA: erasure code properties

Systematicity and 50% MDS unique recovery of LeanDA's row encoder (`LeanDa.encodeRow`), at both
the symbol level (`2^13` of `2^14` symbols) and the cell level (`64` of `128` cells).
-/

namespace leanDA

/-- **Erasure code properties of `LeanDa.encodeRow`**:
1. **Systematicity**: the first `2^13` symbols (first `64` cells) of `LeanDa.encodeRow p` equal the
   original payload `p`.
2. **Symbol-level 50% MDS unique recovery**: any `2^13` symbols of `LeanDa.encodeRow p` (out of
   `2^14`) uniquely determine `p`.
3. **Cell-level 64-cell unique recovery**: any `64` cells of `LeanDa.encodeRow p` (out of
   `128`, each carrying `128` symbols) uniquely determine `p`. -/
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
  ⟨fun p a _ ↦ LeanDa.Algebra.encodeRow_systematic p a,
   LeanDa.Algebra.encodeRow_unique_of_symbols,
   LeanDa.Algebra.encodeRow_unique_of_cells⟩

end leanDA

end
