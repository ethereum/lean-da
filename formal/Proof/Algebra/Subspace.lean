module

public import Proof.Algebra.ReedSolomon
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# The membership check over `E = GF(2^192)`

- `dualCodewordAt_expand`: `L_z(point b) = Σ_(u < 2^13) z^u · X_u(point b)`;
- `rowMembershipCheck_of_isCodeword`, `rowMembershipCheck_encodeRow`: every codeword passes
  `rowMembershipCheck z` for every `z`;
- `card_bad_challenges_le`: a non-codeword passes `rowMembershipCheck z` for at most `2^13 - 1`
  values of `z ∈ E`;
- `card_bad_lanes_le`, `bad_lanes_fraction_le`: a batch with a non-codeword passes
  `batchMembershipCheck` for at most `(2^13 - 1)^n` of the `2^(192 n)` vectors of `3 n` lanes that
  give its `n` challenges (`challengesOfLanes`), a fraction at most `((2^13 - 1) / 2^192)^n`.
-/

open Polynomial
open scoped ENNReal

@[expose] public section

namespace LeanDa.Algebra

open LeanVM.Parameters

/-! ## The normalized subspace polynomials -/

noncomputable def wHat (s : ℕ) (x : K) : K :=
  (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.ofNat 16 s)).eval x

noncomputable def wSub (s : ℕ) (x : K) : K :=
  (AdditiveNTT.W (ZMod 2) basis (Fin.ofNat 16 s)).eval x

theorem basis_ofNat {c : ℕ} (hc : c < 16) : basis (Fin.ofNat 16 c) = point (2 ^ c) := by
  simp [basis, point, Nat.mod_eq_of_lt hc]

theorem point_zero : point 0 = 0 := ofBits_zero

theorem wHat_eq (s : ℕ) (hs : s < 16) (x : K) :
    wHat s x = wSub s x * (wSub s (point (2 ^ s)))⁻¹ := by
  rw [wHat, AdditiveNTT.normalizedW, eval_mul, eval_C, wSub, wSub, basis_ofNat hs, one_div,
    mul_comm]

theorem point_mul_add {q n r : ℕ} (hr : r < 2 ^ n) :
    point (q * 2 ^ n + r) = point (q * 2 ^ n) + point r := by
  rw [point_add]
  congr 1
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hj : j < n
  · simp [hj, Nat.not_le.mpr hj]
  · have hle : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [hj, Nat.le_of_not_lt hj, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hr hle)]

theorem map_point_mul {M : Type*} [AddCommMonoid M] (f : K →+ M) (o : ℕ) :
    ∀ n a, a < 2 ^ n → f (point (a * 2 ^ o)) =
      (((List.range n).filter a.testBit).map fun k ↦ f (point (2 ^ (o + k)))).sum
  | 0, a, ha => by simp [show a = 0 by omega, point_zero]
  | n + 1, a, ha => by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ^ n ∧ a = q * 2 ^ n + r :=
      ⟨a / 2 ^ n, a % 2 ^ n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod' a (2 ^ n)).symm⟩
    have hq : q < 2 := by
      by_contra h
      have : 2 * 2 ^ n ≤ q * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ] at ha
      omega
    have hro : r * 2 ^ o < 2 ^ (o + n) := by
      rw [pow_add, mul_comm (2 ^ o)]
      exact Nat.mul_lt_mul_of_pos_right hr (by positivity)
    have hbit : ∀ k, (q * 2 ^ n + r).testBit k = if k < n then r.testBit k else q.testBit (k - n) :=
      fun k ↦ by rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr]
    have hfilt : (List.range n).filter (q * 2 ^ n + r).testBit = (List.range n).filter r.testBit :=
      List.filter_congr fun k hk ↦ by simp [hbit, List.mem_range.mp hk]
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, hfilt,
      ← map_point_mul f o n r hr,
      show (q * 2 ^ n + r) * 2 ^ o = q * 2 ^ (o + n) + r * 2 ^ o by ring, point_mul_add hro,
      map_add, add_comm]
    congr 1
    interval_cases q
    · simp [point_zero, Nat.testBit_eq_false_of_lt hr]
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]

theorem point_mem_U {s : ℕ} (hs : s < 16) {v : ℕ} (hv : v < 2 ^ s) :
    point v ∈ AdditiveNTT.U (ZMod 2) basis (Fin.ofNat 16 s) := by
  have h := map_point_mul (AddMonoidHom.id K) 0 s v hv
  simp only [pow_zero, mul_one, zero_add, AddMonoidHom.id_apply] at h
  rw [h]
  refine list_sum_mem fun y hy ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  have hks : k < s := List.mem_range.mp (List.mem_filter.mp hk).1
  exact AdditiveNTT.β_lt_mem_U (ZMod 2) basis (Fin.ofNat 16 s)
    ⟨k, by simp [Nat.mod_eq_of_lt hs, hks]⟩

theorem subspacePolynomial_eq_wSub (j : Fin 13) (x : K) : subspacePolynomial j x = wSub j x := by
  obtain ⟨s, hj⟩ := j
  have hs : s < 16 := by omega
  let f : Fin (2 ^ s) → AdditiveNTT.U (ZMod 2) basis (Fin.ofNat 16 s) :=
    fun v ↦ ⟨point v, point_mem_U hs v.isLt⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun a b h ↦ ?_, ?_⟩
    · have hlt : ∀ v : Fin (2 ^ s), (v : ℕ) < 2 ^ 64 :=
        fun v ↦ v.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact Fin.ext (ofBits_inj (hlt a) (hlt b) (congrArg Subtype.val h))
    · rw [Fintype.card_fin, AdditiveNTT.U_card, ZMod.card, Fin.val_ofNat, Nat.mod_eq_of_lt hs]
  rw [subspacePolynomial, List.prod_ofFn, wSub, AdditiveNTT.W, eval_prod]
  refine Fintype.prod_bijective f hf _ _ fun v ↦ ?_
  rw [eval_sub, eval_X, eval_C, CharTwo.sub_eq_add]

theorem normW_eval (j : Fin 13) (x : K) : normalizedSubspacePolynomial j x = wHat j x := by
  rw [normalizedSubspacePolynomial, wHat_eq j (by omega), subspacePolynomial_eq_wSub,
    subspacePolynomial_eq_wSub]

theorem normalizedSubspacePolynomial_eq_normalizedW (j : Fin 13) (x : K) :
    normalizedSubspacePolynomial j x =
      (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.castLE (by omega) j)).eval x := by
  rw [normW_eval, show Fin.castLE (by omega) j = Fin.ofNat 16 j from
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : (j : ℕ) < 16)])]
  rfl

theorem dualCodewordAt_eq_prod (z : E) (b : Fin (2 ^ logM)) :
    dualCodewordAt z b =
      ∏ j : Fin 13, (1 + z ^ 2 ^ (j : ℕ) * ι (normalizedSubspacePolynomial j (point b))) := by
  rw [dualCodewordAt, List.prod_ofFn]
  rfl

theorem innerProduct_eq_sum (L : Fin (2 ^ logM) → E) (row : Row) :
    innerProduct L row = ∑ b, L b * row b := by
  rw [innerProduct, List.sum_ofFn]

/-! ## Product expansion into the novel polynomial basis -/

/-- Expand `∏_{j < n} (1 + f j)` as a sum over `u < 2^n`, each term picking factors where bit `j`
of `u` is `1`. -/
private theorem prod_one_add_eq_sum_fin {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (f : ℕ → R),
      ∏ j ∈ Finset.range n, (1 + f j) =
        ∑ u : Fin (2 ^ n), ∏ j ∈ Finset.range n, if u.val.testBit j then f j else 1
  | 0, f => by simp
  | n + 1, f => by
    rw [Finset.prod_range_succ, prod_one_add_eq_sum_fin n f, mul_add, mul_one, Finset.sum_mul]
    let split : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      { toFun := Sum.elim (fun u ↦ ⟨u.val, by rw [pow_succ]; omega⟩)
            (fun u ↦ ⟨u.val + 2 ^ n, by rw [pow_succ]; omega⟩)
        invFun := fun u ↦ if h : u.val < 2 ^ n then Sum.inl ⟨u.val, h⟩
            else Sum.inr ⟨u.val - 2 ^ n, by rw [pow_succ] at u; omega⟩
        left_inv := fun s ↦ by
          rcases s with u | u
          · simp [u.isLt]
          · have h : ¬ (u.val + 2 ^ n < 2 ^ n) := by omega
            simp [h]
        right_inv := fun u ↦ by
          by_cases h : u.val < 2 ^ n
          · simp [h]
          · simp [h, Nat.sub_add_cancel (Nat.le_of_not_lt h)] }
    rw [← Equiv.sum_comp split, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.prod_range_succ]
      have hhi : (u.val).testBit n = false := Nat.testBit_eq_false_of_lt u.isLt
      simp only [split, Equiv.coe_fn_mk, Sum.elim_inl, hhi, Bool.false_eq_true, ↓reduceIte, mul_one]
      rfl
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.prod_range_succ]
      have hhi : (u.val + 2 ^ n).testBit n = true := by
        rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt u.isLt]; simp
      simp only [split, Equiv.coe_fn_mk, Sum.elim_inr, hhi, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hlt : j < n := Finset.mem_range.mp hj
      have hbit : (u.val + 2 ^ n).testBit j = u.val.testBit j := by
        have h1 : u.val + 2 ^ n = 2 ^ n * 1 + u.val := by ring
        rw [h1, Nat.testBit_two_pow_mul_add _ u.isLt]
        simp [hlt]
      simp [hbit]

private theorem prod_pow_two_pow_testBit (z : E) :
    ∀ (n u : ℕ), u < 2 ^ n →
      (∏ j ∈ Finset.range n, if u.testBit j then z ^ (2 ^ j) else 1) = z ^ u
  | 0, u, hu => by
    have : u = 0 := by omega
    subst this; simp
  | n + 1, u, hu => by
    rw [Finset.prod_range_succ]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ^ n ∧ u = q * 2 ^ n + r :=
      ⟨u / 2 ^ n, u % 2 ^ n, Nat.mod_lt _ (by positivity), (Nat.div_add_mod' u (2 ^ n)).symm⟩
    have hq : q < 2 := by
      have h1 : q * 2 ^ n < 2 * 2 ^ n := by rw [pow_succ'] at hu; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hlow : ∀ j ∈ Finset.range n, (q * 2 ^ n + r).testBit j = r.testBit j := fun j hj ↦ by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hr]
      simp [Finset.mem_range.mp hj]
    have hprod : (∏ j ∈ Finset.range n, if (q * 2 ^ n + r).testBit j then z ^ (2 ^ j) else 1) =
        ∏ j ∈ Finset.range n, if r.testBit j then z ^ (2 ^ j) else 1 :=
      Finset.prod_congr rfl fun j hj ↦ by simp [hlow j hj]
    rw [hprod, prod_pow_two_pow_testBit z n r hr]
    interval_cases q
    · simp [Nat.testBit_eq_false_of_lt hr]
    · have hb : (1 * 2 ^ n + r).testBit n = true := by
        simp [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]
      simp only [hb, ↓reduceIte]
      rw [← pow_add, one_mul, add_comm]

theorem novelX_eval (u : Fin (2 ^ 13)) (x : K) :
    (novelX u).eval x =
      ∏ j ∈ Finset.range 13,
        if u.val.testBit j then
          (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.ofNat 16 j)).eval x
        else 1 := by
  unfold novelX AdditiveNTT.Xⱼ
  rw [eval_prod, ← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
      if u.val.testBit j then (AdditiveNTT.normalizedW (ZMod 2) basis (Fin.ofNat 16 j)).eval x
      else 1) 13]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcast : Fin.castLE (by omega : 13 ≤ 16) j = Fin.ofNat 16 j.val :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.val < 16)])
  rw [hcast, eval_pow]
  have hbit : (u.val / 2 ^ (j : ℕ)) % 2 = if u.val.testBit j then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : (u.val / 2 ^ (j : ℕ)) % 2 = 1
    · simp [h]
    · have : (u.val / 2 ^ (j : ℕ)) % 2 = 0 := by omega
      simp [this]
  rw [show Nat.getBit (j : ℕ) u.val = (u.val / 2 ^ (j : ℕ)) % 2 by
    simp [Nat.getBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]]
  rw [hbit]
  split_ifs <;> simp

/-- **Dual codeword expansion**: `L_z(point b) = Σ_(u < 2^13) z^u · X_u(point b)`. -/
theorem dualCodewordAt_expand (z : E) (b : Fin (2 ^ logM)) :
    dualCodewordAt z b = ∑ u : Fin (2 ^ 13), z ^ (u : ℕ) * ι ((novelX u).eval (point b)) := by
  rw [dualCodewordAt_eq_prod]
  simp_rw [normW_eval]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ 1 + z ^ (2 ^ j) * ι (wHat j (point b))) 13,
    prod_one_add_eq_sum_fin]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [novelX_eval, map_prod, ← prod_pow_two_pow_testBit z 13 u.val u.isLt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [wHat]

/-! ## The membership polynomial and single-challenge soundness -/

/-- Univariate polynomial `Σ_(u : Fin N) C (c u) * X^u` (kept parametric in `N` so the kernel
never unfolds `Finset.univ : Finset (Fin 8192)`). -/
noncomputable def polyOfCoeffs (N : ℕ) (c : Fin N → E) : E[X] :=
  ∑ u : Fin N, C (c u) * X ^ (u : ℕ)

private theorem polyOfCoeffs_degree_lt (N : ℕ) (c : Fin N → E) :
    (polyOfCoeffs N c).degree < N := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro u _
  calc (C (c u) * X ^ (u : ℕ)).degree ≤ (C (c u)).degree + (X ^ (u : ℕ)).degree := degree_mul_le _ _
    _ ≤ 0 + (u : ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (u : ℕ) := zero_add _
    _ < N := by exact_mod_cast u.isLt

private theorem polyOfCoeffs_coeff (N : ℕ) (c : Fin N → E) (u : Fin N) :
    (polyOfCoeffs N c).coeff (u : ℕ) = c u := by
  rw [← Polynomial.lcoeff_apply, polyOfCoeffs, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hne
    have : (u : ℕ) ≠ (u' : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
    simp [this]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private theorem polyOfCoeffs_eval (N : ℕ) (c : Fin N → E) (z : E) :
    (polyOfCoeffs N c).eval z = ∑ u : Fin N, c u * z ^ (u : ℕ) := by
  rw [polyOfCoeffs, eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- The univariate polynomial in `z` whose evaluation at `z` equals `innerProduct (dualCodewordAt z) row`. -/
noncomputable def dualPoly (row : Row) : E[X] :=
  polyOfCoeffs (2 ^ 13) fun u ↦ ∑ b : Fin (2 ^ 14), ι ((novelX u).eval (point b)) * row b

theorem dualPoly_degree_lt (row : Row) : (dualPoly row).degree < 2 ^ 13 :=
  polyOfCoeffs_degree_lt (2 ^ 13) _

theorem innerProduct_dual_eq_eval (row : Row) (z : E) :
    innerProduct (dualCodewordAt z) row = (dualPoly row).eval z := by
  rw [innerProduct_eq_sum, dualPoly, polyOfCoeffs_eval]
  simp_rw [dualCodewordAt_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem rowMembershipCheck_eq_true (z : E) (row : Row) :
    rowMembershipCheck z row = true ↔ innerProduct (dualCodewordAt z) row = 0 := by
  unfold rowMembershipCheck
  generalize innerProduct (dualCodewordAt z) row = x
  simp

private theorem sum_degreeLT_mem (N D : ℕ) (p : Fin N → E[X])
    (hp : ∀ u, (p u).degree < D) :
    (∑ u : Fin N, p u) ∈ degreeLT E D :=
  Submodule.sum_mem _ fun u _ ↦ mem_degreeLT.mpr (hp u)

private theorem evalDomain_sum (N : ℕ) (p : Fin N → E[X]) (b : Fin (2 ^ logM)) :
    evalDomain (∑ u : Fin N, p u) b = ∑ u : Fin N, (p u).eval (ι (point b)) := by
  simp only [evalDomain, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum]

/-- Every codeword passes `rowMembershipCheck z` for every challenge `z`. -/
theorem rowMembershipCheck_of_isCodeword {row : Row} (h : IsCodeword row) (z : E) :
    rowMembershipCheck z row = true := by
  rw [rowMembershipCheck_eq_true, innerProduct_eq_sum]
  have hmem : row ∈ rsCode := isCodeword_iff_mem_rsCode.mp h
  have hdual : dualCodewordAt z ∈ rsCode := by
    rw [mem_rsCode]
    refine ⟨∑ u : Fin (2 ^ 13), C (z ^ (u : ℕ)) * (novelX u).map ι, ?_, funext fun b ↦ ?_⟩
    · refine sum_degreeLT_mem (2 ^ 13) (2 ^ 13) _ fun u ↦ ?_
      have hdeg : (novelX u).degree < ↑(2 ^ 13 : ℕ) := by
        have hmemK := (AdditiveNTT.novelPolynomialBasis (ZMod 2) basis 13 (by norm_num) u).2
        rw [mem_degreeLT] at hmemK
        simpa only [AdditiveNTT.novelPolynomialBasis, AdditiveNTT.basisVectors, Module.Basis.coe_mk] using hmemK
      calc (C (z ^ (u : ℕ)) * (novelX u).map ι).degree
          ≤ (C (z ^ (u : ℕ))).degree + ((novelX u).map ι).degree := degree_mul_le _ _
        _ ≤ 0 + (novelX u).degree := add_le_add degree_C_le degree_map_le
        _ < ↑(2 ^ 13 : ℕ) := by simpa only [zero_add] using hdeg
    · rw [evalDomain_sum, dualCodewordAt_expand]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [eval_mul, eval_C, eval_map, eval₂_at_apply]
  have horth := LinearMap.BilinForm.mem_orthogonal_iff.mp (rsCode_le_orthogonal hmem)
    (dualCodewordAt z) hdual
  rw [dotForm_apply] at horth
  exact horth

/-- A non-codeword has a nonzero `dualPoly`. -/
theorem dualPoly_ne_zero_of_not_isCodeword {row : Row} (h : ¬ IsCodeword row) :
    dualPoly row ≠ 0 := by
  intro h0
  apply h
  rw [isCodeword_iff_mem_rsCode]
  refine mem_rsCode_of_orthogonal fun u ↦ ?_
  have hc := congrArg (fun P : E[X] ↦ P.coeff (u : ℕ)) h0
  rw [dualPoly, polyOfCoeffs_coeff, coeff_zero] at hc
  exact hc

/-- **Single-challenge soundness**: a fixed non-codeword passes `rowMembershipCheck z` for at most
`2^13 - 1` challenges `z ∈ E = GF(2^192)`. -/
theorem card_bad_challenges_le {row : Row} (h : ¬ IsCodeword row) :
    (Finset.univ.filter fun z : E ↦ rowMembershipCheck z row = true).card ≤ 2 ^ 13 - 1 := by
  have hne := dualPoly_ne_zero_of_not_isCodeword h
  have hdeg : (dualPoly row).natDegree ≤ 2 ^ 13 - 1 := by
    have hlt : (dualPoly row).natDegree < 2 ^ 13 := by
      have h1 := (natDegree_lt_iff_degree_lt hne).mpr (dualPoly_degree_lt row)
      exact_mod_cast h1
    omega
  have hsub : (Finset.univ.filter fun z : E ↦ rowMembershipCheck z row = true) ⊆
      (dualPoly row).roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowMembershipCheck_eq_true,
      innerProduct_dual_eq_eval] at hz
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact hz
  calc (Finset.univ.filter fun z : E ↦ rowMembershipCheck z row = true).card
      ≤ (dualPoly row).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (dualPoly row).roots.card := Multiset.toFinset_card_le _
    _ ≤ (dualPoly row).natDegree := Polynomial.card_roots' _
    _ ≤ 2 ^ 13 - 1 := hdeg


/-- **Completeness**: every encoded payload passes `rowMembershipCheck z` for every `z`. -/
theorem rowMembershipCheck_encodeRow (p : Payload) (z : E) :
    rowMembershipCheck z (encodeRow p) = true :=
  rowMembershipCheck_of_isCodeword ⟨p, rfl⟩ z

/-! ## Batch soundness -/

theorem batchMembershipCheck_eq_true {r n : ℕ} (challenges : Fin n → E) (blobs : Fin r → Row) :
    batchMembershipCheck challenges blobs = true ↔
      ∀ i c, rowMembershipCheck (challenges c) (blobs i) = true := by
  unfold batchMembershipCheck
  exact decide_eq_true_iff

/-- A batch with a non-codeword passes `batchMembershipCheck` for at most `(2^13 - 1)^n` tuples of
`n` challenges. -/
theorem card_bad_challengeTuples_le {r n : ℕ} {blobs : Fin r → Row}
    (h : ∃ i, ¬ IsCodeword (blobs i)) :
    (Finset.univ.filter fun c : Fin n → E ↦ batchMembershipCheck c blobs = true).card ≤
      (2 ^ 13 - 1) ^ n := by
  obtain ⟨i, hi⟩ := h
  set bad := Finset.univ.filter fun z : E ↦ rowMembershipCheck z (blobs i) = true
  have hsub : (Finset.univ.filter fun c : Fin n → E ↦ batchMembershipCheck c blobs = true) ⊆
      Fintype.piFinset fun _ ↦ bad := by
    intro c hc
    rw [Finset.mem_filter, batchMembershipCheck_eq_true] at hc
    rw [Fintype.mem_piFinset]
    exact fun k ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2 i k⟩
  calc _ ≤ (Fintype.piFinset fun _ : Fin n ↦ bad).card := Finset.card_le_card hsub
    _ = bad.card ^ n := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (2 ^ 13 - 1) ^ n := Nat.pow_le_pow_left (card_bad_challenges_le hi) n

/-! ## Challenges from lanes -/

/-- The `n` challenges of a vector of `3 n` lanes. -/
def challengesOfLaneVector (n : ℕ) (lanes : Vector UInt64 (3 * n)) : Fin n → E :=
  challengesOfLanes n lanes.toList

theorem getD_toList {m : ℕ} (v : Vector UInt64 m) {k : ℕ} (hk : k < m) :
    v.toList.getD k 0 = v[k] := by
  simp [hk]

theorem challengesOfLaneVector_injective (n : ℕ) :
    Function.Injective (challengesOfLaneVector n) := by
  intro v w h
  refine Vector.ext fun k hk ↦ ?_
  obtain ⟨c, j, hj, rfl⟩ : ∃ c j, j < 3 ∧ k = 3 * c + j := ⟨k / 3, k % 3, by omega, by omega⟩
  have hc := congrFun h ⟨c, by omega⟩
  simp only [challengesOfLaneVector, challengesOfLanes] at hc
  rw [← getD_toList v hk, ← getD_toList w hk]
  interval_cases j
  · exact congrArg K.lane (congrArg E.c0 hc)
  · exact congrArg K.lane (congrArg E.c1 hc)
  · exact congrArg K.lane (congrArg E.c2 hc)

theorem card_uInt64 : Fintype.card UInt64 = 2 ^ 64 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

/-- There are `2^(192 n)` vectors of `3 n` lanes. -/
theorem card_laneVectors (n : ℕ) : Fintype.card (Vector UInt64 (3 * n)) = 2 ^ (192 * n) := by
  rw [instFintypeVector, Fintype.ofEquiv_card, Fintype.card_fun, card_uInt64, Fintype.card_fin,
    ← pow_mul, ← mul_assoc]
  rfl

/-- **The lanes give every tuple of challenges once**: `challengesOfLanes n` is a bijection from the
vectors of `3 n` lanes onto `Fin n → E`. -/
theorem challengesOfLaneVector_bijective (n : ℕ) :
    Function.Bijective (challengesOfLaneVector n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨challengesOfLaneVector_injective n, ?_⟩
  rw [card_laneVectors, Fintype.card_fun, card_E, Fintype.card_fin, ← pow_mul]

/-- **Batch soundness, counting lanes**: a batch with a non-codeword passes `batchMembershipCheck`
for at most `(2^13 - 1)^n` of the vectors of `3 n` lanes that give its `n` challenges. -/
theorem card_bad_lanes_le {r n : ℕ} {blobs : Fin r → Row} (h : ∃ i, ¬ IsCodeword (blobs i)) :
    (Finset.univ.filter fun lanes : Vector UInt64 (3 * n) ↦
      batchMembershipCheck (challengesOfLanes n lanes.toList) blobs = true).card ≤
      (2 ^ 13 - 1) ^ n := by
  refine le_trans ?_ (card_bad_challengeTuples_le (n := n) h)
  refine Finset.card_le_card_of_injOn (challengesOfLaneVector n) (fun v hv ↦ ?_)
    (challengesOfLaneVector_injective n).injOn
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
  exact hv

/-- **Batch soundness, as a fraction of the lanes**: a batch with a non-codeword passes
`batchMembershipCheck` for a fraction at most `((2^13 - 1) / 2^192)^n` of the `2^(192 n)` vectors
of `3 n` lanes. -/
theorem bad_lanes_fraction_le {r n : ℕ} {blobs : Fin r → Row} (h : ∃ i, ¬ IsCodeword (blobs i)) :
    ((Finset.univ.filter fun lanes : Vector UInt64 (3 * n) ↦
      batchMembershipCheck (challengesOfLanes n lanes.toList) blobs = true).card : ℝ≥0∞) /
        2 ^ (192 * n) ≤ ((2 ^ 13 - 1) / 2 ^ 192) ^ n := by
  have hpow : ((2 ^ 13 - 1) / 2 ^ 192 : ℝ≥0∞) ^ n = (2 ^ 13 - 1) ^ n / 2 ^ (192 * n) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_mul,
      mul_comm 192 n]
  rw [hpow]
  refine ENNReal.div_le_div_right ?_ _
  have hcast : (((2 ^ 13 - 1) ^ n : ℕ) : ℝ≥0∞) = (2 ^ 13 - 1) ^ n := by
    rw [Nat.cast_pow, ENNReal.natCast_sub, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← hcast]
  exact_mod_cast card_bad_lanes_le h

end LeanDa.Algebra

end
