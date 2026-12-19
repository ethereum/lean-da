module

public import Model.RandomPermutationModel
public import VCVio.Quantum.Oracle.Model
public import VCVio.Quantum.Comp.TotalQueryBound

/-!
# The random permutation model with quantum queries

The scheme and the adversary share one uniform permutation `π` of the 1,600-bit Keccak state.
A forward query maps `(x, y)` to `(x, y XOR π x)`; an inverse query uses `π⁻¹` instead.
A round acts coherently on all `width` slots at once, even when their inputs coincide or are
entangled with one another or with the adversary's private workspace.
-/

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanDA.Model.Quantum

/-- A slot holds the direction bit, the input, and the register to XOR the answer into. -/
abbrev Slot := Bool × KeccakState × KeccakState

/-- Reversible map on `width` slots: on each slot independently, `(useInverse, x, y)` maps to
`(useInverse, x, y XOR σ x)` when `useInverse = false` and `(useInverse, x, y XOR σ⁻¹ x)` when
`useInverse = true`, XORed lane by lane. `adversaryRuntime` applies this coherently to a quantum
register so direction and input can be queried in superposition. -/
def permutationOracle (width : ℕ) (σ : Equiv.Perm KeccakState) : Equiv.Perm (Fin width → Slot) :=
  let query : Slot → Slot := fun (useInverse, x, y) ↦
    let answer := if useInverse then σ.symm x else σ x
    (useInverse, x, y.zipWith (· ^^^ ·) answer)
  have twice : Function.Involutive query := by
    rintro ⟨useInverse, x, y⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Vector.ext
    intro i hi
    simp [query, UInt64.xor_assoc]
  Equiv.piCongrRight fun _ ↦ twice.toPerm query

/-- A register carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

/-- A quantum computation with a classical result and no external quantum input or output. -/
abbrev QuantumOracleComp (spec : QuantumOracleSpec.{0, 0}) (α : Type) :=
  QComp spec UnitRegister UnitRegister α

/-- Single-port quantum oracle for `π` and `π⁻¹` acting on `width` parallel slots (direction bit
inside each slot). -/
abbrev QuantumPermutationOracles (width : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Unit
  In _ := QReg.of (Fin width → Slot)
  Out _ := QReg.of (Fin width → Slot)
  Result _ := Unit

/-- An adversary with coherent `P`-slot access to `π` and `π⁻¹`. -/
abbrev Adversary (P : ℕ) (α : Type) := QuantumOracleComp (QuantumPermutationOracles P) α

/-- Every path makes at most `q` parallel rounds, even paths of zero probability. -/
def QueryBound {P : ℕ} {α : Type} (a : Adversary P α) (q : ℕ) : Prop :=
  QuantumComp.IsTotalQueryBound a q

/-- Answer the `P`-slot superposition permutation oracle using `σ`, leaving the adversary's private
workspace untouched. -/
noncomputable def adversaryRuntime (P : ℕ) (σ : Equiv.Perm KeccakState) :
    QuantumRuntime (QuantumPermutationOracles P) where
  D := UnitRegister
  init := SubState.basis ()
  step _ := (SubInstrument.relabel (permutationOracle P σ)).frame Unit

/-- Sample a uniform permutation `σ`, run `a` against `adversaryRuntime P σ`, and return the
probability that `f σ out = true`. -/
noncomputable def runAdversary {P : ℕ} {α : Type} (a : Adversary P α)
    (f : Equiv.Perm KeccakState → α → Bool) : ℝ≥0∞ :=
  sampledEvalDistMap (adversaryRuntime P) .instruments a (SubState.basis ())
    (fun σ p ↦ f σ p.2.2) {true}

end leanDA.Model.Quantum
