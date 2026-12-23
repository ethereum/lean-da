module

public import Proof.Algebra.FieldK
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Fintype.Prod
import Proof.Common.FieldBridgeK
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `E = GF(2^192)` is a field

`E = K[y] / (y^3 + y + 1)` with the specification's own `+`, `*`, `0`, `1`, `-`, `⁻¹` and `^` is a
Mathlib field (`instFieldE`) of characteristic two with `2^192` elements, and a `K`-algebra through
`ofK`, whose scalar product is `E.smulK`.

The ring laws are those of `K[y] / (y^3 - y - 1)`, limb by limb. `y^3 + y + 1` has no root in `K`:
a root `r` has `r^7 = 1`, and `7` does not divide `2^64 - 1`, so `r = 1`, which is not a root. So
`E` is `AdjoinRoot (X^3 + X + 1)`, a field, and has no zero divisors. The specification's inverse
multiplies by the product `m` of the two conjugates of `a`: `a·m` lies in `K` and is not zero.
-/

@[expose] public section

namespace LeanDa.Algebra

open LeanVM.Parameters Polynomial

/-! ## Limbs -/

@[ext] theorem E.ext {x y : E} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; congr

@[simp] theorem E.c0_zero : (0 : E).c0 = 0 := rfl
@[simp] theorem E.c1_zero : (0 : E).c1 = 0 := rfl
@[simp] theorem E.c2_zero : (0 : E).c2 = 0 := rfl
@[simp] theorem E.c0_one : (1 : E).c0 = 1 := rfl
@[simp] theorem E.c1_one : (1 : E).c1 = 0 := rfl
@[simp] theorem E.c2_one : (1 : E).c2 = 0 := rfl
@[simp] theorem E.c0_add (x y : E) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem E.c1_add (x y : E) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem E.c2_add (x y : E) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem E.c0_neg (x : E) : (-x).c0 = x.c0 := rfl
@[simp] theorem E.c1_neg (x : E) : (-x).c1 = x.c1 := rfl
@[simp] theorem E.c2_neg (x : E) : (-x).c2 = x.c2 := rfl
@[simp] theorem E.c0_mul (x y : E) :
    (x * y).c0 = x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) := rfl
@[simp] theorem E.c1_mul (x y : E) : (x * y).c1 =
    x.c0 * y.c1 + x.c1 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) + x.c2 * y.c2 := rfl
@[simp] theorem E.c2_mul (x y : E) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c2 := rfl
@[simp] theorem E.c0_ofK (a : K) : (ofK a).c0 = a := rfl
@[simp] theorem E.c1_ofK (a : K) : (ofK a).c1 = 0 := rfl
@[simp] theorem E.c2_ofK (a : K) : (ofK a).c2 = 0 := rfl
@[simp] theorem E.c0_ofLimbs (a b c : K) : (E.ofLimbs a b c).c0 = a := rfl
@[simp] theorem E.c1_ofLimbs (a b c : K) : (E.ofLimbs a b c).c1 = b := rfl
@[simp] theorem E.c2_ofLimbs (a b c : K) : (E.ofLimbs a b c).c2 = c := rfl

theorem E.pow_eq_powBySquaring (x : E) (n : ℕ) : x ^ n = powBySquaring n x n 1 := rfl

/-! ## `E` is a commutative ring -/

/-- Casts by parity, as in characteristic two. -/
instance : NatCast E := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast E := ⟨Int.castDef⟩
instance : Div E := ⟨fun a b ↦ a * b⁻¹⟩

/-- `E`'s product as a commutative monoid with the default powers, to read `powBySquaring`. -/
abbrev E.commMonoid : CommMonoid E where
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

/-- `E` is a commutative ring: the laws of `K[y] / (y^3 - y - 1)`, limb by limb, and `-a = a` in
characteristic two. -/
instance instCommRingE : CommRing E where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp [CharTwo.add_self_eq_zero]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc := E.commMonoid.mul_assoc
  one_mul := E.commMonoid.one_mul
  mul_one := E.commMonoid.mul_one
  mul_comm := E.commMonoid.mul_comm
  npow n a := a ^ n
  npow_zero _ := rfl
  npow_succ n a := by
    let _ := E.commMonoid
    have h1 := powBySquaring_map (β := E) id (fun _ _ ↦ rfl) (n + 1) a (n + 1) 1 le_rfl
    have h2 := powBySquaring_map (β := E) id (fun _ _ ↦ rfl) n a n 1 le_rfl
    simp only [id] at h1 h2
    rw [E.pow_eq_powBySquaring, E.pow_eq_powBySquaring, h1, h2, one_mul, one_mul, pow_succ]
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : E) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs with h1 h2
    · omega
    · ext <;> simp [CharTwo.add_self_eq_zero]
    · ext <;> simp
    · omega

/-- `ofK` as a ring homomorphism `K →+* E`. -/
def ofKHom : K →+* E where
  toFun := ofK
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] theorem ofKHom_apply (a : K) : ofKHom a = ofK a := rfl

instance : Nontrivial E := ⟨⟨0, 1, by decide⟩⟩

/-! ## `y^3 + y + 1` is irreducible over `K` -/

/-- The modulus `X^3 + X + 1` of `E` over `K`. -/
noncomputable def modulus : K[X] := X ^ 3 + X + 1

theorem natDegree_modulus : modulus.natDegree = 3 := by
  unfold modulus; compute_degree!

/-- A root `r` of `X^3 + X + 1` in `K` has `r^7 = 1`, so `r = r^(2^64) = r^2`, so `r = 1`, which is
not a root. -/
theorem modulus_not_isRoot (r : K) : ¬ IsRoot modulus r := by
  intro h
  have hr : r ^ 3 + r + 1 = 0 := by simpa [modulus] using h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h7 : r ^ 7 = 1 := by
    linear_combination (r ^ 4 - r ^ 2 - r + 1) * hr + (r ^ 2 - 1) * h2
  have hcard : r ^ (2 ^ 64) = r := by
    have := FiniteField.pow_card r
    rwa [card_K] at this
  have hsq : r ^ 2 = r := by
    rw [show 2 ^ 64 = 7 * 2635249153387078802 + 2 by norm_num, pow_add, pow_mul, h7, one_pow,
      one_mul] at hcard
    exact hcard
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have h1 : r = 1 := by
    have : r * (r - 1) = 0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr0)
  subst h1
  have : (1 : K) = 0 := by linear_combination hr - h2
  exact one_ne_zero this

theorem irreducible_modulus : Irreducible modulus :=
  irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_modulus]; decide)
    modulus_not_isRoot

instance : Fact (Irreducible modulus) := ⟨irreducible_modulus⟩

/-! ## `E` is `AdjoinRoot (X^3 + X + 1)` -/

/-- The generator `y` of `E`. -/
def E.y : E := E.ofLimbs 0 1 0

theorem eval₂_modulus_y : modulus.eval₂ ofKHom E.y = 0 := by
  have h : E.y ^ 3 = E.y * E.y * E.y := by ring
  simp only [modulus, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one, h]
  ext <;> simp [E.y, CharTwo.add_self_eq_zero]

/-- `AdjoinRoot (X^3 + X + 1) → E`, sending the root to `y`. -/
noncomputable def ofAdjoinRoot : AdjoinRoot modulus →+* E :=
  AdjoinRoot.lift ofKHom E.y eval₂_modulus_y

theorem ofAdjoinRoot_injective : Function.Injective ofAdjoinRoot := ofAdjoinRoot.injective

theorem ofAdjoinRoot_surjective : Function.Surjective ofAdjoinRoot := by
  intro a
  refine ⟨AdjoinRoot.of modulus a.c0 + AdjoinRoot.of modulus a.c1 * AdjoinRoot.root modulus +
    AdjoinRoot.of modulus a.c2 * AdjoinRoot.root modulus ^ 2, ?_⟩
  simp only [ofAdjoinRoot, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root,
    sq]
  ext <;> simp [E.y]

instance : NoZeroDivisors E where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    obtain ⟨a, rfl⟩ := ofAdjoinRoot_surjective a
    obtain ⟨b, rfl⟩ := ofAdjoinRoot_surjective b
    rw [← map_mul, ← map_zero ofAdjoinRoot] at h
    rcases mul_eq_zero.mp (ofAdjoinRoot_injective h) with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (map_zero _)


instance : IsDomain E := NoZeroDivisors.to_isDomain E

/-! ## `E` is a field -/

theorem E.frobenius_eq_zero {a : E} (h : E.frobenius a = 0) : a = 0 := by
  have h0 : a.c0 = 0 := congrArg E.c0 h
  have h2 : a.c2 = 0 := congrArg E.c1 h
  have h12 : a.c1 + a.c2 = 0 := congrArg E.c2 h
  rw [h2, add_zero] at h12
  ext <;> simp [h0, h12, h2]

/-- The product of `a` and its two conjugates lies in `K`. -/
theorem E.norm_mem (a : E) :
    (a * (E.frobenius a * E.frobenius (E.frobenius a))).c1 = 0 ∧
      (a * (E.frobenius a * E.frobenius (E.frobenius a))).c2 = 0 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  simp only [E.frobenius, E.c0_mul, E.c1_mul, E.c2_mul, E.c0_ofLimbs, E.c1_ofLimbs, E.c2_ofLimbs]
  constructor
  · linear_combination (4 * a.c2 ^ 3 + 8 * a.c1 * a.c2 ^ 2 + 5 * a.c1 ^ 2 * a.c2 + a.c1 ^ 3 + 5 * a.c0 * a.c2 ^ 2 +
      6 * a.c0 * a.c1 * a.c2 + 2 * a.c0 * a.c1 ^ 2 + a.c0 ^ 2 * a.c2 + a.c0 ^ 2 * a.c1) * h2
  · linear_combination (3 * a.c2 ^ 3 + 6 * a.c1 * a.c2 ^ 2 + 4 * a.c1 ^ 2 * a.c2 + a.c1 ^ 3 + 3 * a.c0 * a.c2 ^ 2 +
      4 * a.c0 * a.c1 * a.c2 + a.c0 * a.c1 ^ 2 + 2 * a.c0 ^ 2 * a.c2 + a.c0 ^ 2 * a.c1) * h2

/-- `E` is a field, with the specification's inverse. -/
instance instFieldE : Field E where
  __ := instCommRingE
  inv_zero := by
    show E.inv 0 = 0
    ext <;> simp [E.inv]
  mul_inv_cancel a ha := by
    obtain ⟨h1, h2⟩ := E.norm_mem a
    set m := E.frobenius a * E.frobenius (E.frobenius a)
    have hn : (a * m).c0 ≠ 0 := by
      intro h0
      have ham : a * m = 0 := by ext <;> simp only [h0, h1, h2, E.c0_zero, E.c1_zero, E.c2_zero]
      rcases mul_eq_zero.mp ham with h | h
      · exact ha h
      · rcases mul_eq_zero.mp h with h | h
        · exact ha (E.frobenius_eq_zero h)
        · exact ha (E.frobenius_eq_zero (E.frobenius_eq_zero h))
    have hinv : a⁻¹ = ofK (a * m).c0⁻¹ * m := by
      ext <;> simp [Inv.inv, E.inv, m, mul_comm]
    rw [hinv, mul_left_comm]
    ext
    · simp only [E.c0_mul, E.c0_ofK, E.c1_ofK, E.c2_ofK, zero_mul, add_zero, E.c0_one]
      exact inv_mul_cancel₀ hn
    · simp [h1]
    · simp [h2]
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

/-- `E` has characteristic two. -/
instance instCharPE : CharP E 2 := ⟨fun n ↦ by
  change (if n % 2 = 0 then (0 : E) else 1) = 0 ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [show (1 : E) ≠ 0 by decide]⟩

/-! ## `E` is a `K`-algebra with `2^192` elements -/

instance instAlgebraKE : Algebra K E := ofKHom.toAlgebra

theorem algebraMap_eq_ofK (a : K) : algebraMap K E a = ofK a := rfl

/-- The specification's scalar product is the algebra's. -/
theorem smulK_eq_mul (w : K) (a : E) : E.smulK w a = ofK w * a := by
  ext <;> simp [E.smulK]

theorem smul_eq_smulK (w : K) (a : E) : w • a = E.smulK w a := by
  rw [smulK_eq_mul, Algebra.smul_def, algebraMap_eq_ofK]

/-- `E` as three `K` limbs. -/
def E.equivProd : E ≃ K × K × K where
  toFun a := (a.c0, a.c1, a.c2)
  invFun p := E.ofLimbs p.1 p.2.1 p.2.2
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite E := Finite.of_equiv (K × K × K) E.equivProd.symm

noncomputable instance instFintypeE : Fintype E := Fintype.ofFinite E

/-- `E` has `2^192` elements. -/
theorem card_E : Fintype.card E = 2 ^ 192 := by
  rw [Fintype.card_congr E.equivProd, Fintype.card_prod, Fintype.card_prod, card_K]
  norm_num

end LeanDa.Algebra

end
