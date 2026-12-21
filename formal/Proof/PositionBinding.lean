module

public import Proof.Bytes
public import Model.CollisionResistance
public import Proof.Games
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.EvalDist.ProbabilityBounds

@[expose] public section

/-!
# Position binding from collision resistance

Two different cells accepted at the same column of the same Merkle root give two paths of hash
inputs to the root; walking up from the leaves, the first pair of inputs that differ but have the
same hash is a collision of the deployed hash (`merkleCollision_collides`). A position-binding
adversary wins only with two such cells, so it wins at most as often as its reduction
(`positionBindingReduction`) finds a collision (`positionBindingAdvantage_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.PositionBinding

open LeanVM.Protocol (Digest)
open LeanVM.Semantics (keccakF1600)
open LeanVM.Protocol.KeccakHash (hashKeccak)
open leanDA.Model Bytes

/-! ## The Merkle paths, over the deployed hash -/

/-- The climb of `climbWith` over the deployed hash. -/
def climb : Digest → Nat → List Digest → Digest
  | node, _, [] => node
  | node, q, s :: ss =>
    climb (hashKeccak (if q % 2 = 0 then nodeInput node s else nodeInput s node)) (q / 2) ss

theorem climbWith_keccak : ∀ (path : List Digest) (node : Digest) (q : Nat),
    Id.run (climbWith (fun x ↦ pure (keccakF1600 x)) node q path) = climb node q path
  | [], _, _ => rfl
  | s :: ss, node, q => by
    by_cases hq : q % 2 = 0
    · simp only [climbWith, climb, hq, ite_true]
      exact climbWith_keccak ss _ _
    · simp only [climbWith, climb, hq, ite_false]
      exact climbWith_keccak ss _ _

/-- An accepted cell: an opening of `7` siblings, from the cell's leaf up to the root. -/
theorem verifyCellKeccak_eq_true {root : Digest} {col : Fin cellsPerRow} {cell : Cell}
    {opening : CellOpening} (h : verifyCellKeccak root col cell opening = true) :
    opening.path.length = merkleDepth ∧
      climb (hashKeccak (leafInput cell)) col.val opening.path = root := by
  by_cases hlen : opening.path.length = merkleDepth
  · refine ⟨hlen, ?_⟩
    simp only [verifyCellKeccak, verifyCellWith, hlen, ne_eq, not_true_eq_false, ite_false] at h
    rw [← climbWith_keccak]
    simpa [cellLeafWith, leafInput, hashKeccak] using h
  · simp [verifyCellKeccak, verifyCellWith, hlen] at h

/-- A pair of hash inputs that differ and have the same hash. -/
def Collides (x : List UInt8 × List UInt8) : Prop := x.1 ≠ x.2 ∧ hashKeccak x.1 = hashKeccak x.2

/-- Two climbs of equal length from different nodes to the same root pass a collision. -/
theorem exists_collides_climbInputs : ∀ (path path' : List Digest) (a b : Digest) (q : Nat),
    a ≠ b → path.length = path'.length → climb a q path = climb b q path' →
      ∃ x ∈ (climbInputs a q path).zip (climbInputs b q path'), Collides x
  | [], [], a, b, q, hab, _, h => absurd h hab
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | s :: ss, s' :: ss', a, b, q, hab, hlen, h => by
    set x := if q % 2 = 0 then nodeInput a s else nodeInput s a with hx
    set x' := if q % 2 = 0 then nodeInput b s' else nodeInput s' b with hx'
    have hne : x ≠ x' := by
      intro heq
      by_cases hq : q % 2 = 0
      · simp only [hx, hx', hq, ite_true] at heq
        exact hab (nodeInput_inj heq).1
      · simp only [hx, hx', hq, ite_false] at heq
        exact hab (nodeInput_inj heq).2
    by_cases hh : hashKeccak x = hashKeccak x'
    · exact ⟨(x, x'), by simp [climbInputs, ← hx, ← hx'], hne, hh⟩
    · obtain ⟨y, hy, hc⟩ := exists_collides_climbInputs ss ss' _ _ (q / 2) hh
        (by simpa using hlen) (by simpa [climb, ← hx, ← hx'] using h)
      exact ⟨y, by simp only [climbInputs, ← hx, ← hx', List.zip_cons_cons]; exact
        List.mem_cons_of_mem _ hy, hc⟩

/-- Two different cells accepted at the same column of the same root: `merkleCollision` is a
collision of the deployed hash. -/
theorem merkleCollision_collides {root : Digest} {col : Fin cellsPerRow} {cell cell' : Cell}
    {opening opening' : CellOpening} (hne : cell ≠ cell')
    (h : verifyCellKeccak root col cell opening = true)
    (h' : verifyCellKeccak root col cell' opening' = true) :
    Collides (merkleCollision col.val cell opening cell' opening') := by
  obtain ⟨hlen, hroot⟩ := verifyCellKeccak_eq_true h
  obtain ⟨hlen', hroot'⟩ := verifyCellKeccak_eq_true h'
  have hex : ∃ x ∈ (pathInputs col.val cell opening).zip (pathInputs col.val cell' opening'),
      Collides x := by
    by_cases hh : hashKeccak (leafInput cell) = hashKeccak (leafInput cell')
    · exact ⟨(leafInput cell, leafInput cell'), by simp [pathInputs],
        fun heq ↦ hne (leafInput_injective heq), hh⟩
    · obtain ⟨y, hy, hc⟩ := exists_collides_climbInputs _ _ _ _ _ hh (hlen.trans hlen'.symm)
        (hroot.trans hroot'.symm)
      exact ⟨y, by simp only [pathInputs, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hy,
        hc⟩
  obtain ⟨x, hx, hc⟩ := hex
  have hsome : (((pathInputs col.val cell opening).zip (pathInputs col.val cell' opening')).find?
      fun x ↦ decide (x.1 ≠ x.2) && decide (hashKeccak x.1 = hashKeccak x.2)).isSome :=
    List.find?_isSome.mpr ⟨x, hx, by simpa [Collides] using hc⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hy' := List.find?_some hy
  unfold merkleCollision
  rw [hy, Option.getD_some]
  simpa [Collides] using hy'

/-! ## The advantage -/

section Advantage

variable {r numChallenges : Nat} {Proof : Type}
  (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)

/-- A cell that the scheme accepts has a Merkle path to the root of its blob. -/
theorem verifyCellKeccak_of_mem_support_verify {commitment : (Fin r → Digest) × Proof}
    {position : Fin r × Fin cellsPerRow} {cell : Cell} {opening : CellOpening}
    (h : true ∈ support
      ((scheme r numChallenges argumentSystem).verify commitment position cell opening)) :
    verifyCellKeccak (commitment.1 position.1) position.2 cell opening = true := by
  simp only [scheme, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, _, a, _, ha⟩ := h
  exact (Bool.and_eq_true_iff.mp ha.symm).2

/-- The output of a position-binding adversary opens two different cells at one position, each
accepted by its Merkle path against the root of the position's blob. -/
def Good (out : ((Fin r → Digest) × Proof) × (Fin r × Fin cellsPerRow) × Cell × CellOpening ×
    Cell × CellOpening) : Prop :=
  out.2.2.1 ≠ out.2.2.2.2.1 ∧
    verifyCellKeccak (out.1.1 out.2.1.1) out.2.1.2 out.2.2.1 out.2.2.2.1 = true ∧
    verifyCellKeccak (out.1.1 out.2.1.1) out.2.1.2 out.2.2.2.2.1 out.2.2.2.2.2 = true

/-- **Position binding from collision resistance**: an adversary wins the position-binding game
against `scheme r numChallenges argumentSystem` at most as often as its reduction
`positionBindingReduction` finds a collision of the deployed hash. -/
theorem positionBindingAdvantage_le
    (adversary : PositionBindingAdversary (Fin r × Fin cellsPerRow) Cell
      ((Fin r → Digest) × Proof) CellOpening) (q : ℕ) :
    positionBindingAdvantage (scheme r numChallenges argumentSystem) adversary q ≤
      collisionAdvantage hashKeccak (positionBindingReduction adversary) := by
  calc positionBindingAdvantage (scheme r numChallenges argumentSystem) adversary q
      ≤ Pr{let a ← runWithRandomPermutation (withQueryCost permutationCallCost adversary)}[
          Good a.1] := by
        unfold positionBindingAdvantage positionBindingGame
        refine leanDA.Games.prEvent_runWithRandomPermutation_bind_le
          (withQueryCost permutationCallCost adversary) _ _ (fun a ↦ Good a.1) ?_
        rintro ⟨⟨commitment, position, cell, opening, cell', opening'⟩, calls⟩ hgood b hb
          ⟨hwon, -⟩
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
        obtain ⟨acc, hacc, acc', hacc', rfl⟩ := hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwon
        obtain ⟨⟨hne, rfl⟩, rfl⟩ := hwon
        exact hgood ⟨hne, verifyCellKeccak_of_mem_support_verify _ hacc,
          verifyCellKeccak_of_mem_support_verify _ hacc'⟩
    _ = Pr{let a ← runWithRandomPermutation adversary}[Good a] :=
        leanDA.Games.prEvent_runWithRandomPermutation_withQueryCost _ _
    _ ≤ _ := by
        unfold collisionAdvantage positionBindingReduction
        conv_lhs => rw [← bind_pure (runWithRandomPermutation adversary)]
        refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun out ↦ ?_
        obtain ⟨commitment, position, cell, opening, cell', opening'⟩ := out
        simp only [map_pure]
        exact prEvent_pure_mono fun hgood ↦ merkleCollision_collides hgood.1 hgood.2.1 hgood.2.2

end Advantage

end LeanDa.PositionBinding

end
