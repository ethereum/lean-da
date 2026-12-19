module

public import Model.Quantum.RandomPermutationModel
public import VCVio.Quantum.Comp.TotalQueryBound

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanDA.Model.Quantum

/-- The adversary has the coherent permutation port, but no separate classical port. -/
abbrev Adversary (P : ℕ) (α : Type) := QuantumOracleComp (QuantumPermutationOracles P) α

/-- Every path makes at most `q` parallel rounds, even paths of zero probability. -/
def QueryBound {P : ℕ} {α : Type} (a : Adversary P α) (q : ℕ) : Prop :=
  QuantumComp.IsTotalQueryBound a q

/-- Answer the `P`-slot superposition permutation oracle using `σ`, without disturbing the
adversary's private workspace. -/
noncomputable def adversaryRuntime (P : ℕ) (σ : Equiv.Perm KeccakState) :
    QuantumRuntime (QuantumPermutationOracles P) where
  D := UnitRegister
  init := SubState.basis ()
  step _ := (SubInstrument.relabel (permutationOracle P σ)).frame Unit

/-- Sample a single uniform permutation. Only the final test sees both the permutation and
 the classical output; the adversary learns about the permutation only through its queries. -/
noncomputable def runAdversary {P : ℕ} {α : Type} (a : Adversary P α)
    (f : Equiv.Perm KeccakState → α → Bool) : ℝ≥0∞ :=
  sampledEvalDistMap (adversaryRuntime P) .instruments a (SubState.basis ())
    (fun σ p ↦ f σ p.2.2) {true}

end leanDA.Model.Quantum
