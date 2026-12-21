module

public import Scheme.Spec
public import Model.PositionBinding
public import Model.CodeBinding
public import Model.KnowledgeSoundness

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

## Code binding

A code-binding adversary returns the Merkle roots of the blobs and a proof, and cells with their
openings. Its knowledge-soundness reduction (`knowledgeReduction`) runs it and returns the statement
of its roots (computed with `π`) and its proof. The extraction run (`extractionRun`) runs the
knowledge-soundness reduction, logging its calls of `π` and `π⁻¹`, and runs the extractor on the
statement, the proof and the log. Two collision reductions run the extraction run against the lazily
sampled random permutation: one returns the inputs of the batch commitments of the extracted blobs'
roots and of the adversary's roots (`batchCollisionReduction`); the other takes the first opened
cell that is not the extracted blob's cell there, and returns `merkleCollision` of it and of the
blob's own cell with its own opening (`cellCollisionReduction`).
-/

@[expose] public section

namespace LeanDa

open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (hashKeccak digestBytes)
open LeanVM.Semantics (keccakF1600)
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

/-! ## Code binding -/

section CodeBinding

variable {r : Nat} (numChallenges : Nat) {Proof : Type}

/-- A code-binding adversary against `scheme r numChallenges`, with proofs of type `Proof`. -/
abbrev SchemeCodeBindingAdversary (r : Nat) (Proof : Type) :=
  CodeBindingAdversary (Fin r × Fin cellsPerRow) Cell ((Fin r → Digest) × Proof) CellOpening

/-- Run the adversary, then compute the statement of its roots. -/
def withStatement (adversary : SchemeCodeBindingAdversary r Proof) :
    OracleComp RandomPermutationOracles
      ((((Fin r → Digest) × Proof) × List ((Fin r × Fin cellsPerRow) × Cell × CellOpening)) ×
        Statement numChallenges) := do
  let output ← adversary
  let statement ← statementOf numChallenges output.1.1
  pure (output, statement)

/-- The calls of `π` that compute the `numChallenges` challenges of `r` roots: SHAKE256 absorbs the
`12 + 40 r` bytes of its input in `⌊(12 + 40 r) / 136⌋ + 1` blocks, and squeezes its
`3 numChallenges` lanes, `17` per block. -/
def challengeCalls (r : Nat) : Nat := (12 + 40 * r) / 136 + 1 + (3 * numChallenges - 1) / 17

/-- **The knowledge-soundness reduction** of a code-binding adversary: it runs the adversary, and
returns the statement of its roots and its proof. -/
def knowledgeReduction (adversary : SchemeCodeBindingAdversary r Proof) :
    OracleComp RandomPermutationOracles (Statement numChallenges × Proof) :=
  (fun z : ((((Fin r → Digest) × Proof) × List ((Fin r × Fin cellsPerRow) × Cell × CellOpening)) ×
      Statement numChallenges) ↦ (z.2, z.1.1.2)) <$> withStatement numChallenges adversary

/-- **The extraction run**: the knowledge-soundness reduction, its calls of `π` and `π⁻¹` logged,
then the extractor on the statement, the proof and the log. It returns the adversary's output, the
statement, the extracted blobs and the number of logged calls. -/
noncomputable def extractionRun (adversary : SchemeCodeBindingAdversary r Proof)
    (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof) :
    OracleComp RandomPermutationOracles
      (((((Fin r → Digest) × Proof) × List ((Fin r × Fin cellsPerRow) × Cell × CellOpening)) ×
        Statement numChallenges) × (Fin r → Row) × ℕ) := do
  let ((output, statement), log) ←
    (simulateQ loggedPermutationOracles (withStatement numChallenges adversary)).run []
  pure ((output, statement), extractor statement output.1.2 log, log.length)

/-- The hash input of the batch commitment of a list of roots. -/
def batchInput (roots : List Digest) : List UInt8 := blobBatchDomain ++ encodeBlobCommitments roots

/-- **The batch collision reduction**: the extraction run against the lazily sampled random
permutation, then the inputs of the batch commitments of the extracted blobs' roots and of the
adversary's roots. -/
noncomputable def batchCollisionReduction (adversary : SchemeCodeBindingAdversary r Proof)
    (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof) :
    ProbComp (List UInt8 × List UInt8) := do
  let ((output, _), blobs, _) ←
    runWithRandomPermutation (extractionRun numChallenges adversary extractor)
  return (batchInput (List.ofFn (blobRoots blobs)), batchInput (List.ofFn output.1.1))

/-- The first opened cell that is not the cell of the blobs at its position, if any. -/
def firstForeignCell (blobs : Fin r → Row)
    (openings : List ((Fin r × Fin cellsPerRow) × Cell × CellOpening)) :
    Option ((Fin r × Fin cellsPerRow) × Cell × CellOpening) :=
  openings.find? fun o ↦ decide (o.2.1 ≠ rowCell (blobs o.1.1) o.1.2)

/-- **The cell collision reduction**: the extraction run against the lazily sampled random
permutation, then, for the first opened cell that is not the extracted blob's cell there,
`merkleCollision` of it with its opening and of the blob's cell with the blob's own opening. -/
noncomputable def cellCollisionReduction (adversary : SchemeCodeBindingAdversary r Proof)
    (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof) :
    ProbComp (List UInt8 × List UInt8) := do
  let ((output, _), blobs, _) ←
    runWithRandomPermutation (extractionRun numChallenges adversary extractor)
  match firstForeignCell blobs output.2 with
  | some (position, cell, opening) =>
    return merkleCollision position.2 cell opening (rowCell (blobs position.1) position.2)
      (openCell keccakF1600 (blobs position.1) position.2)
  | none => return ([], [])

end CodeBinding

end LeanDa

end
