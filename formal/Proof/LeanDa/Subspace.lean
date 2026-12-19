module

public import Proof.LeanDa.ReedSolomon
public import Proof.Common.Lanes
public import Mathlib.Data.Fintype.BigOperators

/-!
# Normalized subspace polynomials and 2-challenge RS membership soundness (EIP-8479)

Proves:
- `dualCodewordAt_expand`: `L_z(point b) = Σ_(u < 2^13) z^u · X_u(point b)`;
- `rowMembershipCheck_of_isCodeword`: every codeword passes `rowMembershipCheck z` for every `z`;
- `card_bad_challenges_le`: any non-codeword passes `rowMembershipCheck z` for at most `2^13 - 1`
  values of `z ∈ F = GF(2^128)`;
- `card_bad_seed_le`: any batch containing a non-codeword passes `batchMembershipCheck` on
  `challengesOfSeed (digestOfBytes d)` for at most `(2^13 - 1)^2` digests `d : DigestBytes`,
  giving soundness error `≤ (2^13 - 1)^2 / 2^256 ≤ 2^-230`.
-/

open Polynomial

namespace LeanDa

open LeanVM.Parameters LeanVM.Protocol

@[expose] public section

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

theorem dualCodewordAt_eq_prod (z : F) (b : Fin (2 ^ logM)) :
    dualCodewordAt z b =
      ∏ j : Fin 13, (1 + z ^ 2 ^ (j : ℕ) * ι (normalizedSubspacePolynomial j (point b))) := by
  rw [dualCodewordAt, List.prod_ofFn]
  rfl

theorem innerProduct_eq_sum (L : Fin (2 ^ logM) → F) (row : Row) :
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

private theorem prod_pow_two_pow_testBit (z : F) :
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
theorem dualCodewordAt_expand (z : F) (b : Fin (2 ^ logM)) :
    dualCodewordAt z b = ∑ u : Fin (2 ^ 13), z ^ (u : ℕ) * ι ((novelX u).eval (point b)) := by
  rw [dualCodewordAt_eq_prod]
  simp_rw [normW_eval]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ 1 + z ^ (2 ^ j) * ι (wHat j (point b))) 13,
    prod_one_add_eq_sum_fin]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [novelX_eval, map_prod, ← prod_pow_two_pow_testBit z 13 u.val u.isLt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [wHat]

/-! ## Membership polynomial & 2-challenge soundness -/

/-- Univariate polynomial `Σ_(u : Fin N) C (c u) * X^u` (kept parametric in `N` so the kernel
never unfolds `Finset.univ : Finset (Fin 8192)`). -/
noncomputable def polyOfCoeffs (N : ℕ) (c : Fin N → F) : F[X] :=
  ∑ u : Fin N, C (c u) * X ^ (u : ℕ)

private theorem polyOfCoeffs_degree_lt (N : ℕ) (c : Fin N → F) :
    (polyOfCoeffs N c).degree < N := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro u _
  calc (C (c u) * X ^ (u : ℕ)).degree ≤ (C (c u)).degree + (X ^ (u : ℕ)).degree := degree_mul_le _ _
    _ ≤ 0 + (u : ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
    _ = (u : ℕ) := zero_add _
    _ < N := by exact_mod_cast u.isLt

private theorem polyOfCoeffs_coeff (N : ℕ) (c : Fin N → F) (u : Fin N) :
    (polyOfCoeffs N c).coeff (u : ℕ) = c u := by
  rw [← Polynomial.lcoeff_apply, polyOfCoeffs, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ hne
    have : (u : ℕ) ≠ (u' : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
    simp [this]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private theorem polyOfCoeffs_eval (N : ℕ) (c : Fin N → F) (z : F) :
    (polyOfCoeffs N c).eval z = ∑ u : Fin N, c u * z ^ (u : ℕ) := by
  rw [polyOfCoeffs, eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]

/-- The univariate polynomial in `z` whose evaluation at `z` equals `innerProduct (dualCodewordAt z) row`. -/
noncomputable def dualPoly (row : Row) : F[X] :=
  polyOfCoeffs (2 ^ 13) fun u ↦ ∑ b : Fin (2 ^ 14), ι ((novelX u).eval (point b)) * row b

theorem dualPoly_degree_lt (row : Row) : (dualPoly row).degree < 2 ^ 13 :=
  polyOfCoeffs_degree_lt (2 ^ 13) _

theorem innerProduct_dual_eq_eval (row : Row) (z : F) :
    innerProduct (dualCodewordAt z) row = (dualPoly row).eval z := by
  rw [innerProduct_eq_sum, dualPoly, polyOfCoeffs_eval]
  simp_rw [dualCodewordAt_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem rowMembershipCheck_eq_true (z : F) (row : Row) :
    rowMembershipCheck z row = true ↔ innerProduct (dualCodewordAt z) row = 0 := by
  unfold rowMembershipCheck
  generalize innerProduct (dualCodewordAt z) row = x
  simp

theorem batchMembershipCheck_eq_true {r : ℕ} (z₀ z₁ : F) (blobs : Fin r → Row) :
    batchMembershipCheck z₀ z₁ blobs = true ↔
      ∀ i : Fin r, rowMembershipCheck z₀ (blobs i) = true ∧ rowMembershipCheck z₁ (blobs i) = true := by
  unfold batchMembershipCheck
  generalize (fun i : Fin r ↦ rowMembershipCheck z₀ (blobs i)) = f₀
  generalize (fun i : Fin r ↦ rowMembershipCheck z₁ (blobs i)) = f₁
  simp

private theorem sum_degreeLT_mem (N D : ℕ) (p : Fin N → F[X])
    (hp : ∀ u, (p u).degree < D) :
    (∑ u : Fin N, p u) ∈ degreeLT F D :=
  Submodule.sum_mem _ fun u _ ↦ mem_degreeLT.mpr (hp u)

private theorem evalDomain_sum (N : ℕ) (p : Fin N → F[X]) (b : Fin (2 ^ logM)) :
    evalDomain (∑ u : Fin N, p u) b = ∑ u : Fin N, (p u).eval (ι (point b)) := by
  simp only [evalDomain, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum]

/-- Every codeword passes `rowMembershipCheck z` for every challenge `z`. -/
theorem rowMembershipCheck_of_isCodeword {row : Row} (h : IsCodeword row) (z : F) :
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
  have hc := congrArg (fun P : F[X] ↦ P.coeff (u : ℕ)) h0
  rw [dualPoly, polyOfCoeffs_coeff, coeff_zero] at hc
  exact hc

/-- **Single-challenge soundness**: a fixed non-codeword passes `rowMembershipCheck z` for at most
`2^13 - 1` challenges `z ∈ F = GF(2^128)`. -/
theorem card_bad_challenges_le {row : Row} (h : ¬ IsCodeword row) :
    (Finset.univ.filter fun z : F ↦ rowMembershipCheck z row = true).card ≤ 2 ^ 13 - 1 := by
  have hne := dualPoly_ne_zero_of_not_isCodeword h
  have hdeg : (dualPoly row).natDegree ≤ 2 ^ 13 - 1 := by
    have hlt : (dualPoly row).natDegree < 2 ^ 13 := by
      have h1 := (natDegree_lt_iff_degree_lt hne).mpr (dualPoly_degree_lt row)
      exact_mod_cast h1
    omega
  have hsub : (Finset.univ.filter fun z : F ↦ rowMembershipCheck z row = true) ⊆
      (dualPoly row).roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowMembershipCheck_eq_true,
      innerProduct_dual_eq_eval] at hz
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact hz
  calc (Finset.univ.filter fun z : F ↦ rowMembershipCheck z row = true).card
      ≤ (dualPoly row).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (dualPoly row).roots.card := Multiset.toFinset_card_le _
    _ ≤ (dualPoly row).natDegree := Polynomial.card_roots' _
    _ ≤ 2 ^ 13 - 1 := hdeg

/-- Convert 32 bytes (`Common.DigestBytes`) into `Digest256` (four little-endian `UInt64` lanes). -/
def digestOfBytes (bytes : Common.DigestBytes) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ LeanVM.Protocol.KeccakHash.littleEndianLane bytes.toList i

theorem digestOfBytes_toBytes (d : Digest256) : digestOfBytes d.toBytes = d := by
  apply Vector.ext
  intro i hi
  have hd : d.toBytes.toList = LeanVM.RpmVcv.lanesBytes d.toList := by
    simp [LeanVM.Protocol.Digest256.toBytes, LeanVM.Protocol.KeccakHash.digestBytes,
      LeanVM.RpmVcv.lanesBytes, Vector.toList]
  simp only [digestOfBytes, Vector.getElem_ofFn]
  rw [hd, LeanVM.RpmVcv.leLane_lanesBytes _ _ (by simpa using hi), Vector.getElem_toList]

theorem toBytes_digestOfBytes (bytes : Common.DigestBytes) : (digestOfBytes bytes).toBytes = bytes := by
  have h := LeanVM.RpmVcv.toBytes_ofRpm bytes
  have heq : digestOfBytes bytes = LeanVM.Digest256.ofRpm bytes := by
    apply Vector.ext
    intro i hi
    interval_cases i <;> simp [digestOfBytes, LeanVM.Digest256.ofRpm]
  rwa [heq]

/-- Bijection between 32-byte digests and ordered pairs of `F = GF(2^128)` challenges. -/
def digestBytesEquivChallenges : Common.DigestBytes ≃ F × F where
  toFun bytes := challengesOfSeed (digestOfBytes bytes)
  invFun p := Digest256.toBytes #v[p.1.lo.lane, p.1.hi.lane, p.2.lo.lane, p.2.hi.lane]
  left_inv bytes := by
    dsimp only
    have hvec : #v[(challengesOfSeed (digestOfBytes bytes)).1.lo.lane,
        (challengesOfSeed (digestOfBytes bytes)).1.hi.lane,
        (challengesOfSeed (digestOfBytes bytes)).2.lo.lane,
        (challengesOfSeed (digestOfBytes bytes)).2.hi.lane] = digestOfBytes bytes := by
      apply Vector.ext
      intro i hi
      interval_cases i <;> rfl
    rw [hvec, toBytes_digestOfBytes]
  right_inv p := by
    dsimp only
    rw [digestOfBytes_toBytes]
    rcases p with ⟨⟨⟨a0⟩, ⟨a1⟩⟩, ⟨⟨b0⟩, ⟨b1⟩⟩⟩
    rfl

private theorem card_filter_le_of_equiv_prod {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β × β) (p : α → Bool) (q : β → Bool)
    (hpq : ∀ a, p a = true → q (e a).1 = true ∧ q (e a).2 = true) :
    (Finset.univ.filter fun a ↦ p a = true).card ≤
      (Finset.univ.filter fun b ↦ q b = true).card ^ 2 := by
  let bad := Finset.univ.filter fun b ↦ q b = true
  have hsub : (Finset.univ.filter fun a ↦ p a = true) ⊆ (bad ×ˢ bad).map e.symm.toEmbedding := by
    intro a ha
    rw [Finset.mem_map]
    have hpa : p a = true := (Finset.mem_filter.mp ha).2
    refine ⟨e a, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq a hpa).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq a hpa).2⟩⟩, e.symm_apply_apply a⟩
  calc _ ≤ ((bad ×ˢ bad).map e.symm.toEmbedding).card := Finset.card_le_card hsub
    _ = bad.card * bad.card := by rw [Finset.card_map, Finset.card_product]
    _ = bad.card ^ 2 := (sq _).symm

/-- **Two-challenge batch soundness**: for any batch containing at least one non-codeword blob,
at most `(2^13 - 1)^2` of the `2^256` 32-byte challenge seeds make `batchMembershipCheck` accept. -/
theorem card_bad_seed_le {r : ℕ} {blobs : Fin r → Row} (h : ¬ IsCodewordBatch blobs) :
    (Finset.univ.filter fun d : Common.DigestBytes ↦
      batchMembershipCheck (challengesOfSeed (digestOfBytes d)).1
        (challengesOfSeed (digestOfBytes d)).2 blobs = true).card ≤ (2 ^ 13 - 1) ^ 2 := by
  unfold IsCodewordBatch at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine (card_filter_le_of_equiv_prod digestBytesEquivChallenges _
    (fun z ↦ rowMembershipCheck z (blobs i)) fun d hd ↦ ?_).trans ?_
  · rw [batchMembershipCheck_eq_true] at hd
    exact hd i
  · exact Nat.pow_le_pow_left (card_bad_challenges_le hi) 2

end

end LeanDa
