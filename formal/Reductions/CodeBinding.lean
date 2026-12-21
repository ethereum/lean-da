module

public import Reductions.PositionBinding
public import Model.CodeBinding
public import Model.KnowledgeSoundness

@[expose] public section

/-!
# The knowledge-soundness and collision reductions of code binding

A code-binding adversary returns the Merkle roots of the blobs and a proof, and cells with their
openings. Its knowledge-soundness reduction (`knowledgeReduction`) runs it and returns the statement
of its roots (computed with `π`) and its proof. The extraction run (`extractionRun`) runs the
knowledge-soundness reduction, logging its calls of `π` and `π⁻¹`, and runs the extractor on the
statement, the proof and the log. Two collision reductions run the extraction run against the lazily
sampled random permutation: one returns the inputs of the batch commitments of the extracted blobs'
roots and of the adversary's roots (`batchCollisionReduction`); the other takes the first opened
cell that is not the extracted blob's cell there, and returns `merkleCollision` of it and of the
blob's own cell with its own opening (`cellCollisionReduction`). The reduction to a collision of
the batch membership check's commitment is in `Reductions/Membership.lean`.
-/

namespace LeanDa

open LeanVM.Protocol (Digest)
open LeanVM.Semantics (keccakF1600)
open OracleComp leanDA.Model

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
