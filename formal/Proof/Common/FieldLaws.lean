module

public import Scheme.Field
public import Proof.Common.KBits
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.Finite.Basic
import Proof.Common.FieldBridgeK
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# The statement's fields are fields (EIP-8479)

`K = GF(2^64)` and `F = GF(2^128) = K[Y] / (Y^2 + t*Y + 1)` with the specification's own
operations are Mathlib fields (`instFieldK`, `instFieldF`) of characteristic two, with `F` a
`K`-algebra via `ofK`.

`K`'s laws come from `BF64` through `K.toBF` (`Proof.Common.FieldBridgeK`). `F`'s ring laws hold
directly from `K`'s ring laws in characteristic two, and `Y^2 + t*Y + 1` is irreducible over `K`
because `trace64(t⁻²) = 1 ≠ 0` while `trace64(x^2 + x) = 0` for every `x ∈ K`, so `F.norm a = 0`
implies `a = 0`.
-/

namespace LeanVM.Parameters

@[expose] public section

/-! ## `K` is a field -/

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

theorem K.card : Fintype.card K = 2 ^ 64 := by
  rw [Fintype.card_congr K.equivFin, Fintype.card_fin]

/-! ## Irreducibility of `Y^2 + t*Y + 1` over `K` via the absolute trace -/

/-- Absolute trace `Tr_{K/GF(2)}(x) = Σ_(i<64) x^(2^i)`, computed by `64` squarings. -/
private def traceStep : Nat → K → K → K
  | 0, _, acc => acc
  | n + 1, cur, acc => traceStep n (cur * cur) (acc + cur)

private theorem traceStep_eq : ∀ (n : Nat) (cur acc : K),
    traceStep n cur acc = acc + ∑ i ∈ Finset.range n, cur ^ (2 ^ i)
  | 0, _, acc => by simp [traceStep]
  | n + 1, cur, acc => by
    rw [traceStep, traceStep_eq n (cur * cur) (acc + cur), Finset.sum_range_succ']
    simp only [pow_zero, pow_one, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq, ← pow_mul, mul_comm 2, ← pow_succ]

private theorem trace_sq_add_self (x : K) :
    ∑ i ∈ Finset.range 64, (x * x + x) ^ (2 ^ i) = 0 := by
  have hpow : ∀ i : ℕ, (x * x + x) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) + x ^ (2 ^ i) := fun i ↦ by
    have h2 : (x * x + x) ^ (2 ^ i) = (x ^ 2 + x) ^ (2 ^ i) := by rw [sq]
    rw [h2, add_pow_char_pow (R := K) (p := 2), ← pow_mul, mul_comm 2, ← pow_succ]
  simp_rw [hpow]
  rw [Finset.sum_add_distrib]
  have hshift : ∑ i ∈ Finset.range 64, x ^ (2 ^ (i + 1)) =
      x ^ (2 ^ 64) + ∑ i ∈ Finset.range 63, x ^ (2 ^ (i + 1)) := by
    rw [Finset.sum_range_succ, add_comm]
  have hbase : ∑ i ∈ Finset.range 64, x ^ (2 ^ i) =
      x + ∑ i ∈ Finset.range 63, x ^ (2 ^ (i + 1)) := by
    rw [Finset.sum_range_succ', pow_zero, pow_one, add_comm]
  have hfermat : x ^ (2 ^ 64) = x := by
    have := FiniteField.pow_card x
    rwa [K.card] at this
  rw [hshift, hbase, hfermat]
  exact CharTwo.add_self_eq_zero _

private theorem trace_t_inv_sq_eq_one :
    ∑ i ∈ Finset.range 64, (K.t⁻¹ * K.t⁻¹) ^ (2 ^ i) = 1 := by
  have h := traceStep_eq 64 (K.t⁻¹ * K.t⁻¹) 0
  rw [zero_add] at h
  rw [← h]
  decide +kernel

/-- `F` extensionality and projection simp lemmas. -/
@[ext] theorem F.ext {x y : F} (h0 : x.lo = y.lo) (h1 : x.hi = y.hi) : x = y := by
  cases x; cases y; congr

@[simp] theorem F.lo_zero : (0 : F).lo = 0 := rfl
@[simp] theorem F.hi_zero : (0 : F).hi = 0 := rfl
@[simp] theorem F.lo_one : (1 : F).lo = 1 := rfl
@[simp] theorem F.hi_one : (1 : F).hi = 0 := rfl
@[simp] theorem F.lo_add (x y : F) : (x + y).lo = x.lo + y.lo := rfl
@[simp] theorem F.hi_add (x y : F) : (x + y).hi = x.hi + y.hi := rfl
@[simp] theorem F.lo_neg (x : F) : (-x).lo = x.lo := rfl
@[simp] theorem F.hi_neg (x : F) : (-x).hi = x.hi := rfl
@[simp] theorem F.lo_mul (x y : F) : (x * y).lo = x.lo * y.lo + x.hi * y.hi := rfl
@[simp] theorem F.hi_mul (x y : F) : (x * y).hi = x.lo * y.hi + x.hi * y.lo + K.t * (x.hi * y.hi) := rfl
@[simp] theorem F.lo_ofK (a : K) : (ofK a).lo = a := rfl
@[simp] theorem F.hi_ofK (a : K) : (ofK a).hi = 0 := rfl

/-- The norm `N(a0 + a1·Y) = a0^2 + t·a0·a1 + a1^2` vanishes only at `(0, 0)`. -/
theorem norm_eq_zero_iff (a : F) : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold F.norm at h
    by_cases hhi : a.hi = 0
    · rw [hhi] at h
      simp only [mul_zero, add_zero] at h
      have hlo : a.lo = 0 := mul_self_eq_zero.mp h
      exact F.ext hlo hhi
    · exfalso
      have ht : K.t ≠ 0 := by decide
      set x : K := a.lo * a.hi⁻¹ * K.t⁻¹
      have hx : x * x + x = K.t⁻¹ * K.t⁻¹ := by
        have hdiv : (a.lo * a.lo + K.t * (a.lo * a.hi) + a.hi * a.hi) *
            ((a.hi⁻¹ * a.hi⁻¹) * (K.t⁻¹ * K.t⁻¹)) = 0 := by rw [h, zero_mul]
        have h1 : a.lo * a.lo * (a.hi⁻¹ * a.hi⁻¹ * (K.t⁻¹ * K.t⁻¹)) = x * x := by
          simp only [x]; ring
        have h2 : K.t * (a.lo * a.hi) * (a.hi⁻¹ * a.hi⁻¹ * (K.t⁻¹ * K.t⁻¹)) = x := by
          have : K.t * (a.lo * a.hi) * (a.hi⁻¹ * a.hi⁻¹ * (K.t⁻¹ * K.t⁻¹)) =
              (a.lo * a.hi⁻¹ * K.t⁻¹) * (K.t * K.t⁻¹) * (a.hi * a.hi⁻¹) := by ring
          rw [this, mul_inv_cancel₀ ht, mul_inv_cancel₀ hhi, mul_one, mul_one]
        have h3 : a.hi * a.hi * (a.hi⁻¹ * a.hi⁻¹ * (K.t⁻¹ * K.t⁻¹)) = K.t⁻¹ * K.t⁻¹ := by
          have : a.hi * a.hi * (a.hi⁻¹ * a.hi⁻¹ * (K.t⁻¹ * K.t⁻¹)) =
              (a.hi * a.hi⁻¹) * (a.hi * a.hi⁻¹) * (K.t⁻¹ * K.t⁻¹) := by ring
          rw [this, mul_inv_cancel₀ hhi, one_mul, one_mul]
        rw [add_mul, add_mul, h1, h2, h3] at hdiv
        have hadd := congrArg (· + K.t⁻¹ * K.t⁻¹) hdiv
        simp only [zero_add] at hadd
        have hc : x * x + x + K.t⁻¹ * K.t⁻¹ + K.t⁻¹ * K.t⁻¹ = x * x + x := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hc] at hadd
        exact hadd
      have h0 := trace_sq_add_self x
      rw [hx, trace_t_inv_sq_eq_one] at h0
      exact (show (1 : K) ≠ 0 by decide) h0
  · rintro rfl
    simp [F.norm]

/-! ## `F = GF(2^128)` is a field and a `K`-algebra -/

theorem ofK_def (a : K) : ofK a = F.ofLimbs a 0 := rfl
theorem F.zero_def : (0 : F) = F.ofLimbs 0 0 := rfl
theorem F.one_def : (1 : F) = F.ofLimbs 1 0 := rfl
theorem F.add_def (x y : F) : x + y = F.ofLimbs (x.lo + y.lo) (x.hi + y.hi) := rfl
theorem F.mul_def (x y : F) : x * y =
    F.ofLimbs (x.lo * y.lo + x.hi * y.hi)
      (x.lo * y.hi + x.hi * y.lo + K.t * (x.hi * y.hi)) := rfl
theorem F.pow_eq_powBySquaring (x : F) (n : ℕ) : x ^ n = powBySquaring n x n 1 := by
  show F.pow x n = _; unfold F.pow; rfl

theorem F.smulK_eq_mul (w : K) (a : F) : F.smulK w a = ofK w * a := by
  ext <;> simp [F.smulK]

instance : NatCast F := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast F := ⟨Int.castDef⟩
instance : Div F := ⟨fun a b ↦ a * b⁻¹⟩

private theorem powBySquaring_eq {α : Type} [CommMonoid α] :
    ∀ (fuel : ℕ) (b : α) (n : ℕ) (acc : α), n < 2 ^ fuel →
      powBySquaring fuel b n acc = acc * b ^ n
  | 0, _, n, acc, hn => by
    have : n = 0 := by omega
    subst this; simp [powBySquaring]
  | fuel + 1, b, n, acc, hn => by
    rw [powBySquaring]
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      rw [powBySquaring_eq fuel (b * b) (n / 2) (acc * b) hlt]
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hdiv]
      rw [pow_succ, pow_mul, ← sq]
      ac_rfl
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      rw [powBySquaring_eq fuel (b * b) (n / 2) acc hlt]
      have hdiv : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hdiv]
      rw [pow_mul, ← sq]

/-- `F = GF(2^128)` is a field. -/
instance instFieldF : Field F where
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
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  npow n a := a ^ n
  npow_zero a := by rw [F.pow_eq_powBySquaring]; rfl
  npow_succ n a := by
    have hlt : ∀ m : ℕ, m < 2 ^ m := fun m ↦ Nat.lt_two_pow_self
    let cm : CommMonoid F := {
      mul_assoc := fun x y z ↦ by ext <;> simp <;> ring
      one_mul := fun x ↦ by ext <;> simp
      mul_one := fun x ↦ by ext <;> simp
      mul_comm := fun x y ↦ by ext <;> simp <;> ring
      npow := npowRec
    }
    rw [F.pow_eq_powBySquaring, F.pow_eq_powBySquaring,
      @powBySquaring_eq F cm (n + 1) a (n + 1) 1 (hlt (n + 1)),
      @powBySquaring_eq F cm n a n 1 (hlt n), one_mul, one_mul, @pow_succ F cm.toMonoid]
  natCast_zero := rfl
  natCast_succ n := by
    show (if (n + 1) % 2 = 0 then (0 : F) else 1) = (if n % 2 = 0 then 0 else 1) + 1
    split_ifs with h1 h2
    · omega
    · ext <;> simp [CharTwo.add_self_eq_zero]
    · ext <;> simp
    · omega
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := by ext <;> simp [Inv.inv, F.inv, F.norm]
  mul_inv_cancel a ha := by
    have hn : a.norm ≠ 0 := fun h ↦ ha ((norm_eq_zero_iff a).mp h)
    ext
    · change a.lo * ((a.lo + K.t * a.hi) * a.norm⁻¹) + a.hi * (a.hi * a.norm⁻¹) = 1
      have h1 : a.lo * ((a.lo + K.t * a.hi) * a.norm⁻¹) + a.hi * (a.hi * a.norm⁻¹) =
          a.norm * a.norm⁻¹ := by unfold F.norm; ring
      rw [h1, mul_inv_cancel₀ hn]
    · change a.lo * (a.hi * a.norm⁻¹) + a.hi * ((a.lo + K.t * a.hi) * a.norm⁻¹) +
          K.t * (a.hi * (a.hi * a.norm⁻¹)) = 0
      have h2 : a.lo * (a.hi * a.norm⁻¹) + a.hi * ((a.lo + K.t * a.hi) * a.norm⁻¹) +
          K.t * (a.hi * (a.hi * a.norm⁻¹)) =
          ((a.lo * a.hi + K.t * a.hi * a.hi) + (a.lo * a.hi + K.t * a.hi * a.hi)) * a.norm⁻¹ := by ring
      rw [h2, CharTwo.add_self_eq_zero, zero_mul]
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

instance instCharPF : CharP F 2 := ⟨fun n ↦ by
  change (if n % 2 = 0 then (0 : F) else 1) = 0 ↔ 2 ∣ n
  rw [Nat.dvd_iff_mod_eq_zero]
  split <;> simp_all [show (1 : F) ≠ 0 by decide]⟩

/-- `ofK` as a ring homomorphism `K →+* F`. -/
def ofKHom : K →+* F where
  toFun := ofK
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance instAlgebraKF : Algebra K F := ofKHom.toAlgebra

theorem algebraMap_eq_ofK (a : K) : algebraMap K F a = ofK a := rfl

/-- `F` as a pair of `K` limbs. -/
def F.equivProd : F ≃ K × K where
  toFun a := (a.lo, a.hi)
  invFun p := F.ofLimbs p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite F := Finite.of_equiv (K × K) F.equivProd.symm

noncomputable instance instFintypeF : Fintype F := Fintype.ofFinite F

theorem F.card : Fintype.card F = 2 ^ 128 := by
  rw [Fintype.card_congr F.equivProd, Fintype.card_prod, K.card]
  norm_num

end

end LeanVM.Parameters
