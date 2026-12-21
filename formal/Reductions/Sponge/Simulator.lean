module

public import Reductions.Sponge.Basic

@[expose] public section

/-!
# The simulator of the sponge's ideal world

In the ideal world of the sponge's indifferentiability game, the hash `H` is a lazily sampled
random oracle, and `π`, `π⁻¹` are answered by the simulator of Bertoni, Daemen, Peeters and
Van Assche (`simulator`, EUROCRYPT 2008, Section 4), which queries `H` (`idealImpl`). The
simulator answers a forward query at a fresh state rooted at a path that pads a message `m` with
`H m` completed by uniform bits (`rootedAnswer`), and every other fresh query uniformly. The
indifferentiability bound is proved in `Proof/Common/Indiff.lean`, for a lawful padding.
-/

open OracleComp OracleSpec

namespace Common

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- The answer of the simulator at a fresh rooted node with path `β`: when `β` pads a message `m`,
the random oracle's digest `H m` completed by uniform bits; otherwise a uniform state. -/
noncomputable def rootedAnswer (P : Padding Msg (Dg × E)) (β : List (Dg × E)) :
    OracleComp (unifSpec + roSpec Msg Dg) (SpState Dg E C) :=
  match P.unpad β with
  | some m => do
    let d ← ((roSpec Msg Dg).query m : OracleComp (unifSpec + roSpec Msg Dg) Dg)
    let ec ← (liftM ($ᵗ (E × C)) : OracleComp (unifSpec + roSpec Msg Dg) (E × C))
    pure ((d, ec.1), ec.2)
  | none => liftM ($ᵗ (SpState Dg E C))

/-- **The simulator** (Bertoni et al., EUROCRYPT 2008): answers `π` and `π⁻¹` with oracle access
to the random oracle `H`. -/
noncomputable def simulator (P : Padding Msg (Dg × E)) :
    QueryImpl (permutationOracleSpec (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg)))
  | .forward x => StateT.mk fun σ ↦
      match forwardLookup σ.edges x with
      | some y => pure (y, σ)
      | none =>
        match chainOf σ.chains x with
        | some (s, β) => do
          let y ← rootedAnswer P (β ++ [blockTo s x])
          pure (y, ⟨(x, y) :: σ.edges, (y, β ++ [blockTo s x]) :: σ.chains⟩)
        | none => do
          let y ← (liftM ($ᵗ (SpState Dg E C)) : OracleComp (unifSpec + roSpec Msg Dg) _)
          pure (y, ⟨(x, y) :: σ.edges, σ.chains⟩)
  | .inverse y => StateT.mk fun σ ↦
      match inverseLookup σ.edges y with
      | some x => pure (x, σ)
      | none => do
        let x ← (liftM ($ᵗ (SpState Dg E C)) : OracleComp (unifSpec + roSpec Msg Dg) _)
        pure (x, ⟨(x, y) :: σ.edges, σ.chains⟩)

/-- The ideal world: coins forwarded, `H` the random oracle, `π` and `π⁻¹` the simulator. -/
noncomputable def idealImpl (P : Padding Msg (Dg × E)) :
    QueryImpl (dSpec Msg Dg (SpState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + roSpec Msg Dg)))
  | .inl n => liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + roSpec Msg Dg) _)
  | .inr (.inl m) => liftM ((roSpec Msg Dg).query m : OracleComp (unifSpec + roSpec Msg Dg) Dg)
  | .inr (.inr q) => simulator P q

end Common

end
