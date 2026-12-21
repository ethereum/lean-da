module

public import Proof.Common.Indiff
public import Reductions.Sponge.Basic

@[expose] public section

/-!
# Transfer: from the random-oracle model to the random-permutation model

Security games are stated in the random oracle model (ROM): every party hashes through a random
oracle `H : Msg → Dg`. In the random-permutation model (RPM) `H` is the sponge over a random
permutation `π` that every party may also query directly, forward and inverse. Indifferentiability
(`indifferentiability`) moves any such game across:

* `transfer`: for a game made of an honest part using `H` only (`pre`, `post`) and an adversary `A`
  using `H`, `π` and `π⁻¹`, the RPM game and the ROM game against the ROM adversary `advS A`
  (`A` with its permutation queries answered by the simulator, which queries `H`) give every event
  probabilities within `indiffBound`; so every ROM bound for ROM adversaries transfers to the RPM
  with the additive cost `indiffBound`.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## Games with an honest part and an adversary -/

/-- Embed a ROM computation (coins and `H`) into the distinguisher's oracles. -/
def hEmbed : QueryImpl (unifSpec + roSpec Msg Dg)
    (OracleComp (dSpec Msg Dg (SpState Dg E C)))
  | .inl n => liftM ((dSpec Msg Dg (SpState Dg E C)).query (.inl n))
  | .inr m => liftM ((dSpec Msg Dg (SpState Dg E C)).query (.inr (.inl m)))

/-- A ROM computation as a distinguisher computation that never queries `π`. -/
def liftH {α : Type} (X : OracleComp (unifSpec + roSpec Msg Dg) α) :
    OracleComp (dSpec Msg Dg (SpState Dg E C)) α :=
  simulateQ (hEmbed (E := E) (C := C)) X

/-- Running a lifted ROM computation in the ideal world runs it and keeps the simulator. -/
theorem run_idealImpl_liftH {α : Type} (X : OracleComp (unifSpec + roSpec Msg Dg) α)
    (σ : SimState Dg E C) :
    (simulateQ (idealImpl P) (liftH (E := E) (C := C) X)).run σ = (·, σ) <$> X := by
  unfold liftH
  induction X using OracleComp.inductionOn generalizing σ with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
    rcases t with n | m
    · simp only [hEmbed, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, idealImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, ih]
      simp [map_eq_bind_pure_comp]
      rfl
    · simp only [hEmbed, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, idealImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, ih]
      simp [map_eq_bind_pure_comp]
      rfl

/-- **The ROM adversary of an RPM adversary**: `A` with its permutation queries answered by the
simulator, from its initial state, which queries the random oracle. -/
noncomputable def advS {α : Type} (A : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) :
    OracleComp (unifSpec + roSpec Msg Dg) α :=
  (simulateQ (idealImpl P) A).run' (SimState.init iv)

/-- The random-oracle-model run of a ROM computation. -/
noncomputable def romRun {α : Type} (X : OracleComp (unifSpec + roSpec Msg Dg) α) : ProbComp α :=
  (simulateQ (roSpec Msg Dg).romImpl X).run' ∅

/-- The RPM game: an honest part using `H`, the adversary using `H`, `π`, `π⁻¹`, an honest part
using `H`. -/
def rpmGame {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec Msg Dg) δ) :
    OracleComp (dSpec Msg Dg (SpState Dg E C)) δ :=
  liftH (E := E) (C := C) pre >>= fun x ↦ A x >>= fun a ↦ liftH (E := E) (C := C) (post x a)

/-- The ideal world of an RPM game is the ROM game against the simulated adversary. -/
theorem idealGame_rpmGame {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec Msg Dg) δ) :
    idealGame P iv (rpmGame pre A post) =
      romRun (pre >>= fun x ↦ advS P iv (A x) >>= fun a ↦ post x a) := by
  simp only [idealGame, romRun, rpmGame, advS]
  congr 2
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_idealImpl_liftH,
    bind_map_left, map_bind, Functor.map_map]
  refine bind_congr fun x ↦ ?_
  simp

/-- **Transfer.** For an RPM game made of honest parts using `H` only and an adversary `A` with
`H`, `π` and `π⁻¹`, whose hash and permutation calls cost at most `q` in all (`queryCost`: a hash
call costs its padded length in blocks), every event has probabilities in the RPM and in the ROM
against the ROM adversary `advS P iv A` within `indiffBound |S| |C| q`. -/
theorem transfer {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec Msg Dg) δ) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame pre A post) (queryCost (Dg := Dg) P) q) (p : δ → Prop) :
    Pr{let a ← realGame P iv (rpmGame pre A post)}[p a] ≤
        Pr{let a ← romRun (pre >>= fun x ↦ advS P iv (A x) >>= fun a ↦ post x a)}[p a] +
          indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q ∧
      Pr{let a ← romRun (pre >>= fun x ↦ advS P iv (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame P iv (rpmGame pre A post)}[p a] +
          indiffBound (Fintype.card (SpState Dg E C)) (Fintype.card C) q := by
  rw [← idealGame_rpmGame]
  exact indifferentiability P iv _ q hq p

end Setting

end Common
