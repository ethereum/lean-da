module

public import Proof.Quantum.Parallel.Layer

/-!
# From parallel coherent permutation rounds to scalar QRPM queries

Each round is a serial block of four scalar calls per wire. The compiler preserves the
instrument of a run for every fixed permutation, so the observer can use that same
permutation to test the adversary's classical output after the run.
-/

public section

namespace leanDA.Proof.Quantum.Parallel

open _root_.Quantum QuantumRuntime IPFunctor QuantumBridge Model Model.Quantum

variable {P q : ℕ} {α : Type} {A B : QReg}

private noncomputable def translate {B : QReg} : {A : QReg} →
    QComp (QuantumPermutationOracles P) A B α → QComp Scalar A B α
  | _, .pure l => .pure l
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ translate (k b)
  | _, .liftBind (.query _ E ℓ) k => (layer E ℓ).bind fun _ ↦ translate (k ⟨()⟩)

private theorem translate_prim (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.{0}.Outcome o) →
      QComp (QuantumPermutationOracles P) (LocalSig.instruments.{0}.next o b) B α) :
    translate (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o (fun b ↦ translate (k b)) := rfl

private theorem translate_query (i : (QuantumPermutationOracles P).Port) (E : QReg)
    (ℓ : A ≃ (Fin P → Slot) × E)
    (k : Unit → QComp (QuantumPermutationOracles P) (Register P E) B α) :
    translate (QuantumComp₂.queryBind (spec := QuantumPermutationOracles P) i E ℓ k) =
      (layer E ℓ).bind fun _ ↦ translate (k ()) := rfl

private theorem translate_bound {x : QComp (QuantumPermutationOracles P) A B α}
    (h : QuantumComp.IsTotalQueryBound x q) :
    QuantumComp.IsTotalQueryBound (translate x) (4 * P * q) := by
  induction x using QuantumComp₂.inductionOn generalizing q with
  | pure => exact IFreeM.isChargeBound_pure _ _
  | primBind A B o k ih =>
    rw [translate_prim]
    exact ⟨Nat.zero_le _, fun b ↦ ih b.down (h.2 b)⟩
  | queryBind A B i E ℓ k ih =>
    rw [translate_query]
    cases q with
    | zero => exact absurd h.1 (Nat.not_succ_le_zero _)
    | succ q =>
      rw [Nat.mul_succ, Nat.add_comm]
      exact FreeM₂.isChargeBound_bind (layer_bound E ℓ) fun _ ↦ ih () (h.2 ⟨()⟩)

private theorem run_translate (φ : Equiv.Perm State) (x : QComp (QuantumPermutationOracles P) A B α) :
    (_root_.Quantum.permutationRuntime φ).run₂ .instruments (translate x) =
      (adversaryRuntime P (keccakStateEquiv.permCongr.symm φ)).run₂ .instruments x := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change (_root_.Quantum.permutationRuntime φ).run₂ .instruments (QuantumComp₂.pure a) = _
    rw [run₂_pure, run₂_pure]
    rfl
  | primBind A B o k ih =>
    rw [translate_prim, run₂_primBind, run₂_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind A B i E ℓ k ih =>
    cases i
    rw [translate_query, run₂_bind, run_layer, run₂_queryBind]
    exact congrArg (SubInstrument.bind _) (funext fun r ↦ by cases r; exact ih ())

/-- Replace each parallel oracle call, preserving every adaptive local operation. -/
noncomputable def compile (a : Adversary P α) : QuantumOracleComp Scalar α := translate a

/-- Four scalar permutation queries per wire and round, including on zero-weight paths. -/
theorem compile_bound {a : Adversary P α} (h : QueryBound a q) :
    QuantumComp.IsTotalQueryBound (compile a) (4 * P * q) := translate_bound h

/-- For a fixed permutation the entire observed measure agrees, not just the success event. -/
theorem evalDistMap_compile (φ : Equiv.Perm State) (a : Adversary P α) (f : α → Bool) :
    (_root_.Quantum.permutationRuntime φ).evalDistMap .instruments (compile a) (SubState.basis ())
        (fun p ↦ f p.2.2) =
      (adversaryRuntime P (keccakStateEquiv.permCongr.symm φ)).evalDistMap .instruments a
        (SubState.basis ()) (fun p ↦ f p.2.2) := by
  unfold evalDistMap
  refine congrArg MeasureTheory.Measure.sum (funext ?_)
  rintro ⟨_,rfl,v⟩
  rw [← jointPost₂_eq_jointPost, ← jointPost₂_eq_jointPost, matrix_jointPost₂, matrix_jointPost₂,
    compile, run_translate]
  rfl

private theorem reindex {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    {s t : QuantumOracleSpec.{0,0}} {W : QReg → Type} (e : Ω ≃ Ω')
    (R : Ω → QuantumRuntime s) (S : Ω' → QuantumRuntime t)
    (x : QuantumComp LocalSig.instruments.{0} s W A)
    (y : QuantumComp LocalSig.instruments.{0} t W A) (ρ : SubState A)
    (f : Ω → (Σ u, W u) → Bool) (g : Ω' → (Σ u, W u) → Bool)
    (h : ∀ ω, (R ω).evalDistMap .instruments x ρ (f ω) =
        (S (e ω)).evalDistMap .instruments y ρ (g (e ω))) :
    sampledEvalDistMap R .instruments x ρ f = sampledEvalDistMap S .instruments y ρ g := by
  rw [sampledEvalDistMap_eq_sum, sampledEvalDistMap_eq_sum, Fintype.card_congr e]
  exact congrArg (_ • ·) (Fintype.sum_equiv e _ _ h)

/-- Reindex the uniform sample by the change of basis. Observations may depend on the hidden
permutation and on the output, with no measurability requirement on the observer. -/
theorem sampled_compile (a : Adversary P α) (f : Equiv.Perm KeccakState → α → Bool) :
    sampledEvalDistMap (adversaryRuntime P) .instruments a (SubState.basis ())
        (fun σ p ↦ f σ p.2.2) =
      qrpmEvalDistMap .instruments (compile a) (SubState.basis ())
        (fun φ p ↦ f (keccakStateEquiv.trans (φ.trans keccakStateEquiv.symm)) p.2.2) := by
  symm
  exact reindex keccakStateEquiv.permCongr.symm _root_.Quantum.permutationRuntime
    (adversaryRuntime P) (compile a) a (SubState.basis ())
    (fun φ p ↦ f (keccakStateEquiv.permCongr.symm φ) p.2.2) (fun σ p ↦ f σ p.2.2)
    fun φ ↦ evalDistMap_compile φ a (f (keccakStateEquiv.permCongr.symm φ))

/-- Exact reduction of the adversary-only experiment to the scalar QRPM. -/
theorem runAdversary_eq (a : Adversary P α) (f : Equiv.Perm KeccakState → α → Bool) :
    runAdversary a f = qrpmEvalDistMap .instruments (compile a) (SubState.basis ())
      (fun φ p ↦ f (keccakStateEquiv.trans (φ.trans keccakStateEquiv.symm)) p.2.2) {true} := by
  rw [runAdversary, sampled_compile]

end leanDA.Proof.Quantum.Parallel
