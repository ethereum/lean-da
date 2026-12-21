module

public import Model.Completeness
public import Model.Correctness
public import Proof.Membership.RealWorld
public import Proof.Algebra.Subspace

@[expose] public section

/-!
# Correctness of the scheme

An honest commitment and opening of the scheme verify whenever the argument system's proof of the
statement is accepted. The verifier recomputes the statement of the roots with calls of `π`, and
under a fixed permutation it is the prover's statement (`simulateQ_statementOf`); the honest blobs
satisfy the relation with it (their rows are codewords). So the correctness game rejects at most
as often as the completeness game of the argument system against `completenessReduction`, whose
calls are the adversary's and those of the statement (`correct_scheme`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Correctness

open leanDA.Model leanDA.Games CodeBinding _root_.LeanDa.Membership

variable {r numChallenges : ℕ} {Proof : Type}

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

/-- Honest blobs satisfy the relation with the statement of their roots under a fixed
permutation. -/
theorem relation_fixedStatement (σ : Equiv.Perm KeccakState) (payloads : Fin r → Payload) :
    relation (fixedStatement numChallenges σ (blobRoots fun i ↦ encodeRow (payloads i)))
      (fun i ↦ encodeRow (payloads i)) = true := by
  simp only [relation, fixedStatement, decide_true, Bool.true_and,
    Algebra.batchMembershipCheck_eq_true]
  exact fun i c ↦ Algebra.rowMembershipCheck_of_isCodeword ⟨payloads i, rfl⟩ _

/-- **Correctness of the scheme**: if the argument system is complete for the batch relation up to
`failure`, the scheme is correct up to `failure (q + challengeCalls)`. -/
theorem correct_scheme (hd : 3 * numChallenges ≤ 17)
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    {failure : ℕ → ℝ≥0∞} (h : argumentSystem.Complete relation failure) :
    Correct (scheme r numChallenges argumentSystem)
      fun q ↦ failure (q + challengeCalls numChallenges r) := by
  intro q adversary
  refine le_trans ?_ (h (q + challengeCalls numChallenges r) (completenessReduction adversary))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  simp only [correctnessGame, completenessGame, completenessReduction, withQueryCost_bind,
    ChallengeCost.withQueryCost_statementOf, withQueryCost_pure, scheme, simulateQ_bind,
    simulateQ_pure, simulateQ_statementOf hd, bind_assoc, pure_bind, bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
  have hcell : verifyCellKeccak (blobRoots (fun i ↦ encodeRow (z.1.1 i)) z.1.2.1) z.1.2.2
      ((code r).encode z.1.1 z.1.2)
      (openCell LeanVM.Semantics.keccakF1600 (encodeRow (z.1.1 z.1.2.1)) z.1.2.2) = true := by
    have e1 : (code r).encode z.1.1 z.1.2 = rowCell (encodeRow (z.1.1 z.1.2.1)) z.1.2.2 := by
      simp only [code]
    have e2 : blobRoots (fun i ↦ encodeRow (z.1.1 i)) z.1.2.1 =
        blobRoot LeanVM.Semantics.keccakF1600 (encodeRow (z.1.1 z.1.2.1)) := by
      simp only [blobRoots]
    rw [e1, e2]
    exact verifyCellKeccak_openCell _ _
  rw [relation_fixedStatement, hcell]
  simp only [↓reduceIte, simulateQ_bind, simulateQ_pure, Bool.and_true]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun proof ↦ ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun accepted ↦ ?_
  cases accepted <;> simp

end LeanDa.Correctness

end
