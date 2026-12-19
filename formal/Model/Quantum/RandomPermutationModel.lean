module

public import Model.RandomPermutationModel
public import VCVio.Quantum.Oracle.Model

/-!
# The random permutation model with quantum queries

The scheme and the adversary share one uniform permutation `π` of the 1,600-bit Keccak state.
A forward query maps `(x, y)` to `(x, y XOR π x)`; an inverse query uses `π⁻¹` instead.
A round acts on all `width` slots at once, even when their inputs coincide or are entangled
with one another or with the adversary's private workspace.

## External dependencies

Beyond `Model/RandomPermutationModel.lean`, this module depends on:
- **VCVio**: `QReg`, `QComp`, `QuantumOracleSpec`, `QuantumRuntime`, `SubInstrument`,
  `SubState.basis`, `sampledEvalDistMap`, and `QuantumComp.IsTotalQueryBound` (in `Adversary.lean`).
- **Mathlib**: `Equiv.Perm` and finite-type/equiv combinators.
-/

@[expose] public section

open _root_.Quantum

namespace leanDA.Model.Quantum

/-! ## One coherent oracle for both directions of the permutation (`π` and `π⁻¹`) -/

/-- A slot holds the direction bit, the input, and the register to XOR the answer into. -/
abbrev Slot := Bool × KeccakState × KeccakState

/-- The classical reversible map that the quantum oracle is built from. On each of the `width` slots
independently, it maps `(useInverse, x, y)` to `(useInverse, x, y XOR σ x)` if `useInverse` is
`false`, and to `(useInverse, x, y XOR σ⁻¹ x)` if it is `true`, the XOR taken lane by lane. The same
`σ` serves every slot. `adversaryRuntime` applies it to a quantum register, which is what lets the
adversary query direction and input in superposition. -/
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

/-! ## Quantum permutation oracle interface -/

/-- A register carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

/-- A quantum computation with a classical result and no external quantum input or output. -/
abbrev QuantumOracleComp (spec : QuantumOracleSpec.{0, 0}) (α : Type) :=
  QComp spec UnitRegister UnitRegister α

/-- The interface of the adversary's oracle for `π` and `π⁻¹`: a single port whose call acts on a
quantum register of `width` slots and returns no classical information. The direction bit is part
of each slot, not a choice of port, so the adversary can choose the direction in superposition.
What a call does to the register is fixed by `adversaryRuntime`. -/
abbrev QuantumPermutationOracles (width : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Unit
  In _ := QReg.of (Fin width → Slot)
  Out _ := QReg.of (Fin width → Slot)
  Result _ := Unit

end leanDA.Model.Quantum
