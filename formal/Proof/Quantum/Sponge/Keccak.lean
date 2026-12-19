module

public import Proof.Quantum.Sponge.PermTail
public import Proof.Quantum.Sponge.Bound
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Proof.Quantum.Bits

@[expose] public section
/-! # Capacity transition counts and exceptional permutations at Keccak-256 sizes -/

namespace Quantum.Sponge

open Finset Quantum
open scoped ENNReal Kronecker
/-! ## The permutation is good -/

section PermGood

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

set_option exponentiation.threshold 4096 in
/-- At Keccak-256 sizes, a uniform permutation of `X × Z` fails `PermGood π 18` (`s = 6`) with
probability at most `2^-777`. -/
theorem prob_not_permGood_keccak (hX : Fintype.card X = 2 ^ 1088)
    (hZ : Fintype.card Z = 2 ^ 512) :
    (#(univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π 18) : ℝ) /
        Fintype.card (Equiv.Perm (X × Z)) ≤ 1 / 2 ^ 777 := by
  have h := prob_not_permGood_le (X := X) (Z := Z) (s := 6) (by rw [hX, hZ]; norm_num)
  rw [hX, hZ] at h
  refine h.trans ?_
  have hc : (((2 ^ 512 : ℕ).choose 6 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 3072 / 720 :=
    (Nat.choose_le_pow_div (α := ℝ) 6 (2 ^ 512)).trans_eq
      (by rw [show Nat.factorial 6 = 720 from rfl]; push_cast; ring)
  set c : ℝ := (((2 ^ 512 : ℕ).choose 6 : ℕ) : ℝ)
  push_cast
  calc _ = c * ((2 : ℝ) ^ 1088) ^ 2 * ((2 ^ 512 / (2 ^ 1088 * 2 ^ 512)) ^ 6 +
          2 ^ 512 * (2 ^ 512 / (2 ^ 1088 * 2 ^ 512 - 2 * 6)) ^ 6) := by ring
    _ ≤ (2 : ℝ) ^ 3072 / 720 * ((2 : ℝ) ^ 1088) ^ 2 * ((2 ^ 512 / (2 ^ 1088 * 2 ^ 512)) ^ 6 +
          2 ^ 512 * (2 ^ 512 / (2 ^ 1088 * 2 ^ 512 - 2 * 6)) ^ 6) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
        norm_num
    _ ≤ 1 / 2 ^ 777 := by norm_num

end PermGood

/-! ## The per-port fractions -/

theorem rateK_le (T G : ℕ) : (T + 1) * ((T + 1) * T + 2 * T) * G ≤ 3 * G * (T + 1) ^ 3 := by
  have : (T + 1) * ((T + 1) * T + 2 * T) ≤ 3 * (T + 1) ^ 3 := by
    nlinarith [Nat.zero_le (T * T * T), Nat.zero_le (T * T)]
  calc _ = G * ((T + 1) * ((T + 1) * T + 2 * T)) := by ring
    _ ≤ G * (3 * (T + 1) ^ 3) := by gcongr
    _ = _ := by ring

theorem rateK'_le {G : ℕ} (hG : 2 ≤ G) (T : ℕ) :
    (T + 1) + T * ((T + 1) * T + T + 1) * G + T * T * G + T ≤ 3 * G * (T + 1) ^ 3 := by
  nlinarith [Nat.zero_le (G * T * T * T), Nat.zero_le (G * T * T), Nat.mul_le_mul hG (le_refl T)]

/-! ## Concrete Keccak-256 types -/

/-- The Keccak-256 output: the first 256 bits of the rate part. -/
def keccakOut (x : KeccakRate) : Fin 256 → ZMod 2 := fun i ↦ x (Fin.castAdd 832 i)

theorem card_keccakRate : Fintype.card KeccakRate = 2 ^ 1088 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_keccakCapacity : Fintype.card KeccakCapacity = 2 ^ 512 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Each output has `2^832` preimages: split the rate into its first 256 and last 832 bits. -/
theorem card_keccakOut_fiber (y : Fin 256 → ZMod 2) :
    #(univ.filter fun x : KeccakRate ↦ keccakOut x = y) = 2 ^ 832 := by
  calc #(univ.filter fun x : KeccakRate ↦ keccakOut x = y)
      = #(univ.filter fun p : (Fin 256 → ZMod 2) × (Fin 832 → ZMod 2) ↦ p.1 = y) :=
        card_equiv (Fin.appendEquiv (α := ZMod 2) 256 832).symm fun x ↦ by
          simp only [mem_filter, mem_univ, true_and]
          rfl
    _ = Fintype.card (Fin 832 → ZMod 2) := card_filter_fst_eq y
    _ = 2 ^ 832 := by simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- At the concrete types, a uniform permutation fails `PermGood π 18` with probability at most
`2^-777`. -/
theorem keccak256_prob_not_permGood :
    (#(univ.filter fun π : Equiv.Perm (KeccakRate × KeccakCapacity) ↦ ¬PermGood π 18) : ℝ) /
        Fintype.card (Equiv.Perm (KeccakRate × KeccakCapacity)) ≤ 1 / 2 ^ 777 :=
  prob_not_permGood_keccak card_keccakRate card_keccakCapacity

end Quantum.Sponge

end
