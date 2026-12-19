module

public import Proof.Quantum.Decomposition
public import Proof.Quantum.Sponge.Database

@[expose] public section

/-! # Sponge absorption and the sequence of inputs to the permutation -/

namespace Quantum.Sponge

section absorb

variable {X Z : Type} [AddCommGroup X] [Zero Z]

/-- One absorption: add the block into the rate, then apply `φ`. -/
def absorbStep (φ : Equiv.Perm (X × Z)) (s : X × Z) (b : X) : X × Z :=
  φ (s.1 + b, s.2)

/-- The state after absorbing `m` from `(0, 0)`. -/
def absorb (φ : Equiv.Perm (X × Z)) (m : List X) : X × Z :=
  m.foldl (absorbStep φ) (0, 0)

/-- The sponge's hash: the rate after absorbing `m`. -/
def spongeHash (φ : Equiv.Perm (X × Z)) (m : List X) : X :=
  (absorb φ m).1

/-- The blocks entering `φ` while absorbing `m`: each message block plus the rate before it, the
Msponge tail of `m`. -/
def absorbTail (φ : Equiv.Perm (X × Z)) (m : List X) : List X :=
  ((m.foldl (fun p b ↦ (absorbStep φ p.1 b, p.2 ++ [p.1.1 + b])) (((0, 0) : X × Z), [])).2)

theorem absorb_append_singleton (φ : Equiv.Perm (X × Z)) (m : List X) (b : X) :
    absorb φ (m ++ [b]) = absorbStep φ (absorb φ m) b := by
  simp [absorb, List.foldl_append]

omit [Zero Z] in
private theorem foldl_tail_fst (φ : Equiv.Perm (X × Z)) (m : List X) (p : (X × Z) × List X) :
    (m.foldl (fun p b ↦ (absorbStep φ p.1 b, p.2 ++ [p.1.1 + b])) p).1 =
      m.foldl (absorbStep φ) p.1 := by
  induction m generalizing p with
  | nil => rfl
  | cons b m ih => exact ih _

theorem absorbTail_append_singleton (φ : Equiv.Perm (X × Z)) (m : List X) (b : X) :
    absorbTail φ (m ++ [b]) = absorbTail φ m ++ [(absorb φ m).1 + b] := by
  simp only [absorbTail, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [foldl_tail_fst]
  rfl

@[simp]
theorem absorbTail_nil (φ : Equiv.Perm (X × Z)) : absorbTail φ [] = [] :=
  rfl

end absorb

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] (π : Equiv.Perm (X × Z)) (h : Z → X)
  (k k' : X → Z)

/-- The round of `spongePerm (h, k, k') π` on a state: `σ_k`, `π`, `σ_k'`, `ω_h`. -/
theorem spongePerm_apply (s : X × Z) :
    spongePerm (h, k, k') π s =
      ((π (s.1, s.2 + k s.1)).1 + h ((π (s.1, s.2 + k s.1)).2 + k' (π (s.1, s.2 + k s.1)).1),
        (π (s.1, s.2 + k s.1)).2 + k' (π (s.1, s.2 + k s.1)).1) := by
  rfl

end Quantum.Sponge

end
