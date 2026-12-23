module

public import Scheme.Field
public import Proof.Common.KBits
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
import Proof.Common.FieldBridgeK

/-!
# `K = GF(2^64)` is a field

`K` with the specification's own `+`, `*`, `0`, `1`, `-`, `⁻¹` and `^` is a Mathlib field
(`instFieldK`) of characteristic two with `2^64` elements. Each law is CompPoly's `BF64`'s, through
the bijection `K.toBF` (`Proof.Common.FieldBridgeK`).
-/

@[expose] public section

namespace LeanDa.Algebra

open LeanVM.Parameters

/-- Casts by parity, as in characteristic two. -/
instance : NatCast K := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast K := ⟨Int.castDef⟩
instance : Div K := ⟨fun a b ↦ a * b⁻¹⟩

/-- `K` is a field: each law is `BF64`'s, through `K.toBF`. -/
instance instFieldK : Field K where
  add_assoc a b c := by apply K.toBF_injective; simp only [K.toBF_add, add_assoc]
  zero_add a := by apply K.toBF_injective; simp only [K.toBF_add, K.toBF_zero, zero_add]
  add_zero a := by apply K.toBF_injective; simp only [K.toBF_add, K.toBF_zero, add_zero]
  add_comm a b := by apply K.toBF_injective; simp only [K.toBF_add, add_comm]
  neg_add_cancel a := by
    apply K.toBF_injective; simp only [K.toBF_add, K.toBF_neg, K.toBF_zero, neg_add_cancel]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_add, mul_add]
  right_distrib a b c := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_add, add_mul]
  zero_mul a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_zero, zero_mul]
  mul_zero a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_zero, mul_zero]
  mul_assoc a b c := by apply K.toBF_injective; simp only [K.toBF_mul, mul_assoc]
  one_mul a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_one, one_mul]
  mul_one a := by apply K.toBF_injective; simp only [K.toBF_mul, K.toBF_one, mul_one]
  mul_comm a b := by apply K.toBF_injective; simp only [K.toBF_mul, mul_comm]
  npow n a := a ^ n
  npow_zero a := by apply K.toBF_injective; simp only [K.toBF_pow, K.toBF_one, pow_zero]
  npow_succ n a := by apply K.toBF_injective; simp only [K.toBF_pow, K.toBF_mul, pow_succ]
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : K) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs <;> first | rfl | omega
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by apply K.toBF_injective; simp only [K.toBF_inv, K.toBF_zero, inv_zero]
  mul_inv_cancel a h := by
    apply K.toBF_injective
    rw [K.toBF_mul, K.toBF_inv, K.toBF_one]
    exact mul_inv_cancel₀ fun h' ↦ h (K.toBF_injective (h'.trans K.toBF_zero.symm))
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

/-- `K` has characteristic two. -/
instance instCharPK : CharP K 2 := ⟨fun n ↦ by
  show (if n % 2 = 0 then (0 : K) else 1) = 0 ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [show (1 : K) ≠ 0 by decide]⟩

/-- `K` enumerated through its bits. -/
def K.equivFin : K ≃ Fin (2 ^ 64) where
  toFun a := a.toBitVec.toFin
  invFun i := K.ofBitVec (BitVec.ofFin i)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite K := Finite.of_equiv (Fin (2 ^ 64)) K.equivFin.symm

noncomputable instance instFintypeK : Fintype K := Fintype.ofFinite K

/-- `K` has `2^64` elements. -/
theorem card_K : Fintype.card K = 2 ^ 64 := by
  rw [Fintype.card_congr K.equivFin, Fintype.card_fin]

end LeanDa.Algebra

end
