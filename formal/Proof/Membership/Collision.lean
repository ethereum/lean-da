module

public import Proof.Membership.RealWorld
public import Proof.PositionBinding

@[expose] public section

/-!
# A collision of the commitment is a collision of the hash

Two different blob vectors with the same commitment (the hash input of the challenges of their
roots) have the same roots, so two different rows with the same Merkle root: at a cell where they
differ, the two honest openings climb to that root, and `merkleCollision` is a collision of the
deployed hash (`collides_blobsCollision`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Membership

open leanDA.Model CodeBinding PositionBinding
open LeanVM.Semantics (keccakF1600)

variable {r : ℕ}

/-- The cells of two blob vectors, blob by blob and cell by cell, and the first where they differ:
`merkleCollision` of the two cells with their honest openings (the empty pair if there is
none). -/
def blobsCollision (w w' : Fin r → Row) : List UInt8 × List UInt8 :=
  match ((List.finRange r).flatMap fun i ↦ (List.finRange cellsPerRow).map fun j ↦ (i, j)).find?
      (fun ij ↦ decide (rowCell (w ij.1) ij.2 ≠ rowCell (w' ij.1) ij.2)) with
  | some (i, j) => merkleCollision j.val (rowCell (w i) j) (openCell keccakF1600 (w i) j)
      (rowCell (w' i) j) (openCell keccakF1600 (w' i) j)
  | none => ([], [])

/-- A row is its cells. -/
theorem eq_of_rowCell_eq {row row' : Row} (h : ∀ j, rowCell row j = rowCell row' j) :
    row = row' := by
  funext k
  have hk := congrFun (h ⟨k.val / cellSymbols, by
    have := k.isLt; dsimp only [cellSymbols, cellsPerRow, logM] at *; omega⟩)
    ⟨k.val % cellSymbols, Nat.mod_lt _ (by decide)⟩
  simp only [rowCell] at hk
  have e : (⟨cellSymbols * (k.val / cellSymbols) + k.val % cellSymbols, by
      have := k.isLt; dsimp only [cellSymbols, logM] at *; omega⟩ : Fin (2 ^ logM)) = k :=
    Fin.ext (Nat.div_add_mod _ _)
  rw [e] at hk
  exact hk

/-- The challenge inputs of two lists of roots of one length are equal only for equal roots. -/
theorem rootsInput_inj {a b : Fin r → LeanVM.Protocol.Digest}
    (h : rootsInput (List.ofFn a) = rootsInput (List.ofFn b)) : a = b := by
  have h' := List.append_cancel_left h
  simp only [encodeBlobCommitments, List.length_ofFn] at h'
  exact List.ofFn_injective (Bytes.flatMap_injective (by decide) Bytes.digestBytes_length
    Bytes.digestBytes_injective (List.append_cancel_left h'))

/-- **A collision of the commitment gives a collision of the hash.** -/
theorem collides_blobsCollision {w w' : Fin r → Row}
    (h : CommittedSoundness.CommitCollision blobsInput (w, w')) :
    Collides (blobsCollision w w') := by
  obtain ⟨hne, hcom⟩ := h
  have hroots : blobRoots w = blobRoots w' := rootsInput_inj hcom
  unfold blobsCollision
  split
  · rename_i i j hfind
    have hdiff := List.find?_some hfind
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      at hdiff
    have h1 := verifyCellKeccak_openCell (w i) j
    have h2 := verifyCellKeccak_openCell (w' i) j
    have hr : blobRoot keccakF1600 (w i) = blobRoot keccakF1600 (w' i) := congrFun hroots i
    rw [hr] at h1
    exact merkleCollision_collides hdiff h1 h2
  · rename_i hnone
    exfalso
    refine hne (funext fun i ↦ eq_of_rowCell_eq fun j ↦ ?_)
    have := List.find?_eq_none.mp hnone (i, j) (by simp)
    simpa using this
  
end LeanDa.Membership

end
