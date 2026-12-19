module

public import Model.RandomPermutationModel
public import Mathlib.Data.ZMod.Defs

/-! # Keccak lanes as little-endian bit registers -/

@[expose] public section

namespace Quantum.Sponge

abbrev KeccakRate := Fin 1088 → ZMod 2
abbrev KeccakCapacity := Fin 512 → ZMod 2

end Quantum.Sponge

namespace leanDA.QuantumBridge

open Quantum.Sponge LeanVM.Semantics

def bitOf (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitOf_xor (a b : Bool) : bitOf (a ^^ b) = bitOf a + bitOf b := by
  cases a <;> cases b <;> decide

@[simp] theorem bitOf_eq_one_iff (b : Bool) : bitOf b = 1 ↔ b = true := by
  cases b <;> decide

@[simp] theorem bitOf_false : bitOf false = 0 := rfl

theorem bitOf_decide_eq_one (z : ZMod 2) : bitOf (decide (z = 1)) = z := by
  revert z
  decide

/-- The bit vector with these `ZMod 2` digits, least significant first. -/
def ofBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fun i ↦ decide (f i = 1))).cast List.length_ofFn

theorem getLsbD_ofBits {n : ℕ} (f : Fin n → ZMod 2) (i : ℕ) (hi : i < n) :
    (ofBits f).getLsbD i = decide (f ⟨i, hi⟩ = 1) := by
  rw [ofBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [hi]

def bitsEquiv (n : ℕ) : BitVec n ≃ (Fin n → ZMod 2) where
  toFun v i := bitOf (v.getLsbD i)
  invFun := ofBits
  left_inv v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_ofBits _ i hi]
    simp
  right_inv f := by
    funext i
    show bitOf ((ofBits f).getLsbD i) = f i
    rw [getLsbD_ofBits _ i i.isLt, bitOf_decide_eq_one]

def laneEquiv : UInt64 ≃ (Fin 64 → ZMod 2) :=
  (⟨UInt64.toBitVec, UInt64.ofBitVec, fun _ ↦ rfl, fun _ ↦ rfl⟩ : UInt64 ≃ BitVec 64).trans
    (bitsEquiv 64)

theorem laneEquiv_apply (w : UInt64) (b : Fin 64) : laneEquiv w b = bitOf (w.toBitVec.getLsbD b) :=
  rfl

theorem laneEquiv_xor (a b : UInt64) : laneEquiv (a ^^^ b) = laneEquiv a + laneEquiv b := by
  funext i
  simp only [laneEquiv_apply, UInt64.toBitVec_xor, BitVec.getLsbD_xor, bitOf_xor, Pi.add_apply]

theorem laneEquiv_zero : laneEquiv 0 = 0 := by
  funext i
  simp [laneEquiv_apply]

theorem lane_eq_getElem (s : KeccakState) (i : ℕ) (h : i < 25) : Keccak.lane s i = s[i] := by
  simp [Keccak.lane, h]

theorem lane_ofFn (g : Fin 25 → UInt64) (i : ℕ) (h : i < 25) :
    Keccak.lane (Vector.ofFn g) i = g ⟨i, h⟩ := by
  simp [Keccak.lane, h]

/-- Rate bit `j` is bit `j % 64` of lane `j / 64`, capacity bit `j` is the corresponding
bit of lane `17 + j / 64`. -/
def keccakStateEquiv : KeccakState ≃ KeccakRate × KeccakCapacity where
  toFun s := (fun j ↦ laneEquiv (Keccak.lane s (j / 64)) ⟨j % 64, Nat.mod_lt _ (by decide)⟩,
    fun j ↦ laneEquiv (Keccak.lane s (17 + j / 64)) ⟨j % 64, Nat.mod_lt _ (by decide)⟩)
  invFun p := Vector.ofFn fun i ↦ laneEquiv.symm fun b ↦
    if h : i.val < 17 then p.1 ⟨64 * i + b, by omega⟩ else p.2 ⟨64 * (i - 17) + b, by omega⟩
  left_inv s := by
    ext i hi
    simp only [Vector.getElem_ofFn]
    rw [Equiv.symm_apply_eq, ← lane_eq_getElem s i hi]
    funext b
    split_ifs with h
    · simp only [show (64 * i + b) / 64 = i by omega, show (64 * i + b) % 64 = b by omega]
    · simp only [show 17 + (64 * (i - 17) + b) / 64 = i by omega,
        show (64 * (i - 17) + b) % 64 = b by omega]
  right_inv p := by
    obtain ⟨x, z⟩ := p
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp only
      rw [lane_ofFn _ _ (by omega), Equiv.apply_symm_apply]
      split_ifs with h
      · congr 1
        ext
        simp only
        omega
      · exfalso
        simp only [not_lt] at h
        omega
    · simp only
      rw [lane_ofFn _ _ (by omega), Equiv.apply_symm_apply]
      split_ifs with h
      · exfalso
        simp only at h
        omega
      · congr 1
        ext
        simp only
        omega

end leanDA.QuantumBridge

end
