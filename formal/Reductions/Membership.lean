module

public import Reductions.CodeBinding
public import Reductions.CommittedSoundness
public import Reductions.Sponge.HashOracle
public import Reductions.Sponge.Simulator
public import Reductions.Truncate

@[expose] public section

/-!
# The membership collision reduction

The extraction run, cut to `q` calls of `π` and `π⁻¹` (`truncateCalls`) and given the hash of the
first `3 n` lanes of SHAKE256 as one more oracle (`Sponge.HSpec`), returns the extracted blobs and
their commitment, the hash input of the challenges of their roots (`pickBlobs`, `blobsInput`). Run
with the simulator of the sponge's ideal world answering its permutation calls on the split state
(`Sponge.relabel`, `Common.idealImpl`), it is a committed soundness adversary (`csAdversary`) for
the code of blobs whose rows are codewords (`codewords`) and the batch membership check
(`batchChecker`). The membership collision reduction (`membershipCollisionReduction`) rewinds that
adversary at its query of the commitment (`CommittedSoundness.forkCollisionReduction`), and returns
`blobsCollision` of the two blob vectors: at the first cell where they differ, `merkleCollision` of
the two cells with their honest openings.
-/

open OracleComp OracleSpec

namespace LeanDa.Membership

open leanDA.Model leanDA.Games Common
open leanDA.Sponge (Out Cap HSpec embed relabel iv shakePadding)
open LeanVM.Semantics (keccakF1600)

/-- The hash input of the challenges of a list of roots. -/
def rootsInput (roots : List LeanVM.Protocol.Digest) : List UInt8 :=
  challengeDomain ++ encodeBlobCommitments roots

section Membership

variable (r numChallenges : ℕ) {Proof : Type}

/-- The code: blobs whose rows are all codewords. -/
def codewords : Set (Fin r → Row) := {w | ∀ i, IsCodeword (w i)}

/-- Membership in the code, decided classically.

The fork uses this decision in `winOn`: a run that does not win is not rewound. An implementation
decides it without a search over payloads. For each row, re-encode its first `8192` symbols with
`encodeRow` and compare the result with the whole row; the blobs are in the code exactly when every
row matches. A match exhibits the payload that `IsCodeword` asks for. Conversely, a codeword is the
encoding of its first `8192` symbols, because the encoding is systematic (`encodeRow_firstHalf` in
`Proof/Algebra/ReedSolomon.lean`), so every codeword matches. This takes at most one Reed–Solomon
encoding and one comparison per row. -/
noncomputable instance : DecidablePred (· ∈ codewords r) := Classical.decPred _

variable {r}

/-- The commitment of blobs: the hash input of the challenges of their roots. -/
def blobsInput (w : Fin r → Row) : List UInt8 := rootsInput (List.ofFn (blobRoots w))

variable (r)

/-- The batch membership check, on the lanes of the challenges. -/
def batchChecker : CommittedSoundness.CodeChecker (Fin r → Row) (Out (3 * numChallenges)) :=
  ⟨fun l w ↦ batchMembershipCheck (challengesOfLanes numChallenges l.toList) w⟩

variable {r numChallenges}
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The cut extraction run with the hash oracle, then the extracted blobs and their commitment. -/
noncomputable def pickBlobs (q : ℕ) :
    OracleComp (HSpec (3 * numChallenges)) (List UInt8 × (Fin r → Row)) :=
  (fun z ↦ (blobsInput z.2.1, z.2.1)) <$>
    simulateQ (embed _) (extractionRun numChallenges (truncateCalls adversary q) extractor)

/-- **The committed soundness adversary**: the simulator of the ideal world run on the cut
extraction run, read on the split state; it returns the extracted blobs and their commitment. -/
noncomputable def csAdversary (q : ℕ) :
    CommittedSoundness.Adversary (List UInt8) (Out (3 * numChallenges)) (Fin r → Row) :=
  (simulateQ (idealImpl (C := Cap) (shakePadding (3 * numChallenges)))
    (simulateQ relabel (pickBlobs adversary extractor q))).run' (SimState.init iv)

/-- The cells of two blob vectors, blob by blob and cell by cell, and the first where they differ:
`merkleCollision` of the two cells with their honest openings (the empty pair if there is
none). -/
def blobsCollision (w w' : Fin r → Row) : List UInt8 × List UInt8 :=
  match ((List.finRange r).flatMap fun i ↦ (List.finRange cellsPerRow).map fun j ↦ (i, j)).find?
      (fun ij ↦ decide (rowCell (w ij.1) ij.2 ≠ rowCell (w' ij.1) ij.2)) with
  | some (i, j) => merkleCollision j.val (rowCell (w i) j) (openCell keccakF1600 (w i) j)
      (rowCell (w' i) j) (openCell keccakF1600 (w' i) j)
  | none => ([], [])

/-- **The membership collision reduction**: rewind the committed soundness adversary at its query
of the commitment, and return `blobsCollision` of the two blob vectors. -/
noncomputable def membershipCollisionReduction (q : ℕ) :
    ProbComp (List UInt8 × List UInt8) :=
  (fun vv ↦ blobsCollision vv.1 vv.2) <$>
    CommittedSoundness.forkCollisionReduction (codewords r) blobsInput
      (batchChecker r numChallenges) (csAdversary adversary extractor q)
      (q + challengeCalls numChallenges r)

end Membership

end LeanDa.Membership

end
