module

public import Proof.Quantum.Bits
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Two XOR calls can be turned on or off coherently by changing only the basis of the
response register. On each pair of bits let `M(a,b) = (b,a+b)`. Then `M + M⁻¹ = 1`.
A call in basis `M` followed by one in basis `M⁻¹` adds the answer once, whereas
two calls in the original basis cancel. No initialized workspace is required.
-/

public section

namespace leanDA.Proof.Quantum.Parallel

open _root_.Quantum.Sponge

abbrev State := KeccakRate × KeccakCapacity

private abbrev Bits (n : ℕ) := Fin n → ZMod 2

private def halves (n : ℕ) : Bits (n + n) ≃ Bits n × Bits n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem halves_add (n : ℕ) (x y : Bits (n + n)) :
    halves n (x + y) = halves n x + halves n y := rfl

private def mix (n : ℕ) : Equiv.Perm (Bits n × Bits n) where
  toFun x := (x.2, x.1 + x.2)
  invFun x := (x.1 + x.2, x.1)
  left_inv x := by
    have h : ∀ a b : ZMod 2, b + (a + b) = a := by decide
    exact Prod.ext (funext fun i ↦ h (x.1 i) (x.2 i)) rfl
  right_inv x := by
    have h : ∀ a b : ZMod 2, a + b + a = b := by decide
    exact Prod.ext rfl (funext fun i ↦ h (x.1 i) (x.2 i))

private def twistBits (n : ℕ) : Equiv.Perm (Bits (n + n)) :=
  (halves n).trans ((mix n).trans (halves n).symm)

private theorem twistBits_pair (n : ℕ) (y x : Bits (n + n)) :
    let e := twistBits n
    e (e.symm (e.symm (e y + x)) + x) = y + x := by
  apply (halves n).injective
  simp only [twistBits, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, halves_add]
  have h : ∀ a b c d : ZMod 2,
      (b + c + (a + b + d) + d, (b + c + (a + b + d) + (b + c) + c) +
        (b + c + (a + b + d) + d)) = (a + c, b + d) := by decide
  have point (i : Fin n) := h ((halves n y).1 i) ((halves n y).2 i)
    ((halves n x).1 i) ((halves n x).2 i)
  exact Prod.ext (funext fun i ↦ congrArg Prod.fst (point i))
    (funext fun i ↦ congrArg Prod.snd (point i))

/-- A response basis chosen by the coherent control bit. -/
def twist (active : Bool) : Equiv.Perm State :=
  if active then (twistBits 544).prodCongr (twistBits 256) else Equiv.refl _

theorem twist_pair (active : Bool) (y x : State) :
    let e := twist active
    e (e.symm (e.symm (e y + x)) + x) = if active then y + x else y := by
  cases active with
  | false =>
    have h : ∀ a b : ZMod 2, a + b + b = a := by decide
    exact Prod.ext (funext fun i ↦ h (y.1 i) (x.1 i)) (funext fun i ↦ h (y.2 i) (x.2 i))
  | true => exact Prod.ext (twistBits_pair 544 y.1 x.1) (twistBits_pair 256 y.2 x.2)

end leanDA.Proof.Quantum.Parallel
