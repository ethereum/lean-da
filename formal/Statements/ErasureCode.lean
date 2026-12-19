module

public import Model.ErasureCodeCommitment
public import Mathlib.Data.Finset.Card
import Proof.LeanDa.ErasureCode

@[expose] public section

/-!
# leanDA: erasure code properties

Systematicity and 50% MDS unique recovery of LeanDA's row encoder (`LeanDa.encodeRow`), at both
the symbol level (`2^13` of `2^14` symbols) and the PeerDAS cell level (`64` of `128` cells).
-/

namespace leanDA

/-- **Systematicity**: the first `2^13` symbols (first `64` cells) of `LeanDa.encodeRow p` equal
the original payload `p`. -/
theorem encodeRow_systematic (p : LeanDa.Payload) (a : Fin (2 ^ LeanDa.logK))
    (h : a.val < 2 ^ LeanDa.logM) :
    LeanDa.encodeRow p ⟨a.val, h⟩ = p a :=
  LeanDa.encodeRow_systematic p a

/-- **Symbol-level 50% MDS unique recovery**: any `2^13` symbols of `LeanDa.encodeRow p` (out of
`2^14`) uniquely determine the payload `p`. -/
theorem encodeRow_unique_of_symbols (p₁ p₂ : LeanDa.Payload)
    (S : Finset (Fin (2 ^ LeanDa.logM))) (hS : 2 ^ LeanDa.logK ≤ S.card)
    (h : ∀ b ∈ S, LeanDa.encodeRow p₁ b = LeanDa.encodeRow p₂ b) :
    p₁ = p₂ :=
  LeanDa.encodeRow_unique_of_symbols p₁ p₂ S hS h

/-- **Cell-level 64-cell unique recovery**: any `64` PeerDAS cells of `LeanDa.encodeRow p` (out of
`128`, each carrying `128` symbols) uniquely determine the payload `p`. -/
theorem encodeRow_unique_of_cells (p₁ p₂ : LeanDa.Payload)
    (C : Finset (Fin LeanDa.cellsPerRow)) (hC : 64 ≤ C.card)
    (h : ∀ j ∈ C, LeanDa.rowCell (LeanDa.encodeRow p₁) j = LeanDa.rowCell (LeanDa.encodeRow p₂) j) :
    p₁ = p₂ :=
  LeanDa.encodeRow_unique_of_cells p₁ p₂ C hC h

end leanDA

end
