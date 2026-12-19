module

public import Proof.Quantum.Codec
public import Model.ErasureCodeCommitment

/-! # Hash observations sufficient to witness a break of LeanDA -/

@[expose] public section

open OracleComp OracleSpec LeanDa LeanVM.Protocol Common

namespace leanDA.Proof.Quantum

abbrev HashSpec := List UInt8 →ₒ DigestBytes
abbrev Table := List UInt8 → DigestBytes → Prop

def Covers (R : Table) (log : QueryLog HashSpec) : Prop := ∀ e ∈ log, R e.1 e.2

def Collision (R : Table) : Prop := ∃ a b d, a ≠ b ∧ R a d ∧ R b d

def Tree (R : Table) : ℕ → (ℕ → Cell) → DigestBytes → Prop
  | 0, cells, root => R (merkleLeafDomain ++ cellBytes (cells 0)) root
  | d + 1, cells, root =>
    ∃ l r, R (merkleNodeDomain ++ l.toList ++ r.toList) root ∧
      Tree R d cells l ∧ Tree R d (fun i ↦ cells (2 ^ d + i)) r

/-- A challenge and all the trees it addresses are present, and a non-codeword passes. -/
def Forgery (r : ℕ) (R : Table) : Prop :=
  ∃ (roots : Fin r → DigestBytes) (blobs : Fin r → Row) (seed : DigestBytes),
    ¬ IsCodewordBatch blobs ∧
    batchMembershipCheck (challengesOfSeed (digestOfBytes seed)).1
      (challengesOfSeed (digestOfBytes seed)).2 blobs = true ∧
    R (challengeDomain ++ Rom.encodeRootsBytes (List.ofFn roots)) seed ∧
    ∀ i, Tree R merkleDepth (fun j ↦ if h : j < cellsPerRow then rowCell (blobs i) ⟨j,h⟩
      else fun _ ↦ 0) (roots i)

end leanDA.Proof.Quantum
