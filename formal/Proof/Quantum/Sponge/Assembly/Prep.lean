module

public import Proof.Quantum.Sponge.Hash
public import Proof.Quantum.Sponge.Bound
public import Proof.Quantum.Sponge.PermTail

@[expose] public section

/-! # Classical reads, database completion and averaging over permutations -/

namespace Quantum.Sponge

open Quantum Finset
open scoped ENNReal

/-! ## Evaluating the sponge through reads -/

section Eval

/-- A classical read of one of the three functions together with its answer: `h` at `z : Z`,
`k` or `k'` at `x : X`. -/
inductive SpongeRead (X Z : Type) where
  /-- `h z = a`. -/
  | h (z : Z) (a : X)
  /-- `k x = a`. -/
  | k (x : X) (a : Z)
  /-- `k' x = a`. -/
  | k' (x : X) (a : Z)
  deriving DecidableEq

variable {X Z : Type}

/-- The databases `D` hold the read's answer at its point. -/
def SpongeRead.HeldBy (D : Dbs X Z) : SpongeRead X Z → Prop
  | .h z a => D.h z = some a
  | .k x a => D.k x = some a
  | .k' x a => D.k' x = some a

variable [AddCommGroup X] [AddCommGroup Z] (π : Equiv.Perm (X × Z))

/-- One round of the evaluation from state `s` on block `b`: read `k` at the block entering `π`,
`k'` at the intermediate rate, and `h` at the new capacity. -/
def evalRoundM {M : Type → Type} [Monad M] (rh : Z → M X) (rk rk' : X → M Z) (s : X × Z) (b : X) :
    M (X × Z) := do
  let xp := s.1 + b
  let a ← rk xp
  let p := π (xp, s.2 + a)
  let c ← rk' p.1
  let w ← rh (p.2 + c)
  pure (p.1 + w, p.2 + c)

end Eval

section Fill

variable {X Z : Type} [Zero X] [Zero Z]

/-- Total functions extending the databases `D`, `0` outside their points. Reads held by `D` are
answered by `D.fill`. -/
def Dbs.fill (D : Dbs X Z) : (Z → X) × (X → Z) × (X → Z) :=
  (fun z ↦ (D.h z).getD 0, fun x ↦ (D.k x).getD 0, fun x ↦ (D.k' x).getD 0)

theorem Dbs.fill_h {D : Dbs X Z} {z : Z} {a : X} (h : D.h z = some a) : D.fill.1 z = a := by
  simp [Dbs.fill, h]

theorem Dbs.fill_k {D : Dbs X Z} {x : X} {a : Z} (h : D.k x = some a) : D.fill.2.1 x = a := by
  simp [Dbs.fill, h]

theorem Dbs.fill_k' {D : Dbs X Z} {x : X} {a : Z} (h : D.k' x = some a) : D.fill.2.2 x = a := by
  simp [Dbs.fill, h]

end Fill

/-! ## Averaging over the permutation -/

section Average

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

/-- **Averaging over `π`.** A quantity at most `1`, and at most `B` for good permutations,
averages over a uniform `π` to at most the fraction of bad permutations plus `B`. -/
theorem average_le {G : ℕ} {B : ℝ≥0∞} (p : Equiv.Perm (X × Z) → ℝ≥0∞) (hp : ∀ π, p π ≤ 1)
    (hB : ∀ π, PermGood π G → p π ≤ B) :
    (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞)⁻¹ * ∑ π, p π ≤
      (#(univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π G) : ℝ≥0∞) /
          Fintype.card (Equiv.Perm (X × Z)) + B := by
  set N := (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞)
  have hN0 : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ∑ π, p π ≤
      (#(univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π G) : ℝ≥0∞) + N * B := by
    rw [← sum_filter_add_sum_filter_not univ fun π ↦ ¬PermGood π G]
    gcongr
    · calc ∑ π ∈ univ.filter fun π ↦ ¬PermGood π G, p π
          ≤ ∑ _π ∈ univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π G, (1 : ℝ≥0∞) :=
            sum_le_sum fun π _ ↦ hp π
        _ = _ := by simp
    · calc ∑ π ∈ univ.filter fun π ↦ ¬¬PermGood π G, p π
          ≤ ∑ _π ∈ univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬¬PermGood π G, B :=
            sum_le_sum fun π hπ ↦ hB π (not_not.mp (mem_filter.mp hπ).2)
        _ ≤ ∑ _π : Equiv.Perm (X × Z), B := sum_le_sum_of_subset (filter_subset _ _)
        _ = N * B := by simp [N]
  calc N⁻¹ * ∑ π, p π
      ≤ N⁻¹ * ((#(univ.filter fun π : Equiv.Perm (X × Z) ↦ ¬PermGood π G) : ℝ≥0∞) + N * B) := by
        gcongr
    _ = _ := by
        rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul, ENNReal.div_eq_inv_mul]

end Average

end Quantum.Sponge

end
