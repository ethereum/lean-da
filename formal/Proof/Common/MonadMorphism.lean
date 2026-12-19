module

public import Scheme.Keccak

/-!
# Monad morphisms and Keccak-256 over a permutation

A monad morphism `φ` (`φ (pure a) = pure a`, `φ (x >>= f) = φ x >>= φ ∘ f`) commutes with
Keccak-256 over a permutation: over `π` it becomes the same over `φ ∘ π`.
-/

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Semantics (KeccakState)

section Map

variable {m n : Type → Type} [Monad m] [Monad n] (φ : ∀ {α}, m α → n α)
  (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (P : KeccakState → m KeccakState)

include hbind in
/-- Absorbing through a monad morphism. -/
theorem absorbWith_natural : ∀ (blocks : Nat) (s : KeccakState) (d : List UInt8),
    φ (absorbWith P blocks s d) = absorbWith (fun x ↦ φ (P x)) blocks s d
  | 0, _, _ => rfl
  | blocks + 1, s, d => by
    simp only [absorbWith, hbind]
    exact bind_congr fun s' ↦ absorbWith_natural blocks s' _

include hpure hbind in
/-- **Keccak-256 over `π` through a monad morphism `φ`** is Keccak-256 over `φ ∘ π`. -/
theorem keccak256With_natural (d : List UInt8) :
    φ (LeanVM.Protocol.KeccakHash.keccak256With P d) =
      LeanVM.Protocol.KeccakHash.keccak256With (fun x ↦ φ (P x)) d := by
  simp only [LeanVM.Protocol.KeccakHash.keccak256With, hbind, hpure, absorbWith_natural φ hbind]

end Map

end LeanVM.Protocol.KeccakHash

end
