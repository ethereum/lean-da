module

public import Scheme.Spec

@[expose] public section

/-!
# The reduction of correctness

The correctness theorem bounds the failure of an honest opening by the completeness failure of the
argument system against `completenessReduction`: it runs the correctness adversary, encodes its
payloads, and returns the statement of the blobs' roots (computed with `π`) and the blobs.
-/

open OracleComp

namespace LeanDa.Correctness

open leanDA.Model

variable {r numChallenges : ℕ}

/-- **The completeness reduction**: run the correctness adversary, encode its payloads, and return
the statement of the blobs' roots (computed with `π`) and the blobs. -/
noncomputable def completenessReduction
    (adversary :
      OracleComp RandomPermutationOracles ((Fin r → Payload) × (Fin r × Fin cellsPerRow))) :
    OracleComp RandomPermutationOracles (Statement numChallenges × (Fin r → Row)) := do
  let (payloads, _) ← adversary
  let blobs := fun i ↦ encodeRow (payloads i)
  let statement ← statementOf numChallenges (blobRoots blobs)
  return (statement, blobs)

end LeanDa.Correctness

end
