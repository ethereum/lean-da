module

public import Scheme.Spec
public import Model.PositionBinding

/-!
# The reductions of the headline theorems

The explicit adversaries that the headline theorems of `Statements/` build from a given adversary.
A theorem bounds the given adversary's advantage by the advantage of its reduction, whose running
time one can read off here.

## Position binding

Two cells accepted at the same column of the same Merkle root, with different contents, climb two
paths of hash inputs to that root: the leaf input of each cell, then the node input of each level.
Somewhere along the two paths, two different inputs have the same hash
(`Proof/PositionBinding.lean`). The reduction runs the adversary, answering its calls of `π` and
`π⁻¹` with the lazily sampled random permutation, and returns the first such pair of inputs.
-/

@[expose] public section

namespace LeanDa

open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (hashKeccak digestBytes)
open OracleComp leanDA.Model

/-! ## Position binding -/

/-- The hash input of a Merkle leaf: `MERKLE_LEAF_DOMAIN_V1 || cell`. -/
def leafInput (cell : Cell) : List UInt8 := merkleLeafDomain ++ cellBytes cell

/-- The hash input of a Merkle node: `MERKLE_NODE_DOMAIN_V1 || left || right`. -/
def nodeInput (left right : Digest) : List UInt8 :=
  merkleNodeDomain ++ digestBytes left ++ digestBytes right

/-- The node inputs on the way up from `node` at index `q` through the siblings `path`, hashed with
the deployed hash (as `climbWith` climbs). -/
def climbInputs : Digest → Nat → List Digest → List (List UInt8)
  | _, _, [] => []
  | node, q, s :: ss =>
    let input := if q % 2 = 0 then nodeInput node s else nodeInput s node
    input :: climbInputs (hashKeccak input) (q / 2) ss

/-- The hash inputs on the way up from a cell at column `col` with its opening: the leaf input,
then the node input of each level. -/
def pathInputs (col : Nat) (cell : Cell) (opening : CellOpening) : List (List UInt8) :=
  leafInput cell :: climbInputs (hashKeccak (leafInput cell)) col opening.path

/-- Two cells at column `col` with their openings: the first pair of hash inputs, level by level
from the leaves, that differ and have the same hash (the empty pair if there is none). -/
def merkleCollision (col : Nat) (cell : Cell) (opening : CellOpening) (cell' : Cell)
    (opening' : CellOpening) : List UInt8 × List UInt8 :=
  (((pathInputs col cell opening).zip (pathInputs col cell' opening')).find? fun x ↦
    decide (x.1 ≠ x.2) && decide (hashKeccak x.1 = hashKeccak x.2)).getD ([], [])

/-- **The position-binding reduction** of an adversary against `scheme r numChallenges`: it runs
the adversary against the lazily sampled random permutation, and returns `merkleCollision` of the
two cells it opens and their openings. -/
noncomputable def positionBindingReduction {r : Nat} {Proof : Type}
    (adversary : PositionBindingAdversary (Fin r × Fin cellsPerRow) Cell
      ((Fin r → Digest) × Proof) CellOpening) :
    ProbComp (List UInt8 × List UInt8) := do
  let (_, position, cell, opening, cell', opening') ← runWithRandomPermutation adversary
  return merkleCollision position.2 cell opening cell' opening'

end LeanDa

end
