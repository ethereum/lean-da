module

public import Proof.Quantum.Sponge.Assembly.Prep

/-! # Decoding a recorded path

The input of a permutation round is the message block plus the previous rate. With a
fixed public final mask, the two capacity databases suffice to recover every such block.
In particular the last block is fixed *before* the last `k'` answer is sampled.
-/

@[expose] public section

namespace Quantum.Sponge

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z]
  {π : Equiv.Perm (X × Z)} {D E : Dbs X Z}

/-- Undo the rate addition, retaining the final state. -/
def unwind (φ : Equiv.Perm (X × Z)) (t : List X) : (X × Z) × List X :=
  t.foldl (fun p x ↦ (φ (x, p.1.2), p.2 ++ [x - p.1.1])) ((0, 0), [])

theorem unwind_snoc (φ : Equiv.Perm (X × Z)) (t : List X) (x : X) :
    unwind φ (t ++ [x]) = (φ (x, (unwind φ t).1.2), (unwind φ t).2 ++ [x - (unwind φ t).1.1]) := by
  simp [unwind, List.foldl_append]

theorem unwind_absorbTail (φ : Equiv.Perm (X × Z)) (m : List X) :
    unwind φ (absorbTail φ m) = (absorb φ m, m) := by
  induction m using List.reverseRecOn with
  | nil => rfl
  | append_singleton m b ih =>
    simp [absorbTail_append_singleton, unwind_snoc, ih, absorb_append_singleton, absorbStep]

theorem absorb_unwind (φ : Equiv.Perm (X × Z)) (t : List X) :
    absorb φ (unwind φ t).2 = (unwind φ t).1 ∧ absorbTail φ (unwind φ t).2 = t := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton t x ih =>
    simp [unwind_snoc, absorb_append_singleton, absorbTail_append_singleton, ih.1, ih.2,
      absorbStep]

variable (π) (f : Z → X)

def decode (D : Dbs X Z) := unwind (spongePerm (f, D.fill.2.1, D.fill.2.2) π)

variable {π}

theorem IsTail.decode_capacity {t : List X} {z : Z} (ht : IsTail π D t z) :
    (decode π f D t).1.2 = z := by
  induction ht with
  | nil => rfl
  | snoc _ hk hp hk' ih =>
    unfold decode at *
    rw [unwind_snoc]
    simp only [spongePerm_apply, ih, Dbs.fill_k hk, hp, Dbs.fill_k' hk']

theorem IsTail.decode_extends (he : Extends E D) {t : List X} {z : Z} (ht : IsTail π D t z) :
    decode π f E t = decode π f D t := by
  induction ht with
  | nil => rfl
  | snoc ht hk hp hk' ih =>
    have hz := ht.decode_capacity f
    unfold decode at *
    rw [unwind_snoc, unwind_snoc, ih]
    simp only [spongePerm_apply, hz, Dbs.fill_k hk, Dbs.fill_k (he.1 _ _ hk), hp,
      Dbs.fill_k' hk', Dbs.fill_k' (he.2 _ _ hk')]

theorem decode_last (he : Extends E D) {t : List X} {z a zi b : Z} {x xi : X}
    (ht : IsTail π D t z) (hk : D.k x = some a) (hp : π (x, z + a) = (xi, zi))
    (hk' : E.k' xi = some b) :
    decode π f E (t ++ [x]) =
      ((xi + f (zi + b), zi + b), (decode π f D t).2 ++ [x - (decode π f D t).1.1]) := by
  have hz := ht.decode_capacity f
  have hi := ht.decode_extends f he
  unfold decode at *
  rw [unwind_snoc, hi]
  simp only [spongePerm_apply, hz, Dbs.fill_k (he.1 _ _ hk), hp, Dbs.fill_k' hk']

end Quantum.Sponge
