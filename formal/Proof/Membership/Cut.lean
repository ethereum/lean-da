module

public import Proof.CodeBinding
public import Proof.Membership.Truncate

@[expose] public section

/-!
# The membership break, with the adversary cut to its budget

A membership break counts at most `q + challengeCalls` logged calls, of which the statement makes
exactly `challengeCalls`; so the adversary makes at most `q`, and cutting it to `q` calls
(`truncateCalls`) makes the break no less likely (`membershipBreak_le_cut`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Membership

open leanDA.Model leanDA.Games CodeBinding

variable {r numChallenges : ℕ} {Proof : Type}
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The extraction run after the adversary's logged run: the statement of its roots, logged, then
the extractor on the statement, the proof and the log. -/
noncomputable def afterAdversary (a : Output r Proof × PermutationLog) :
    OracleComp RandomPermutationOracles (ExtractionOutput r numChallenges Proof) :=
  (simulateQ loggedPermutationOracles (statementOf numChallenges a.1.1.1 >>= fun st ↦
      pure (a.1, st))).run a.2 >>= fun y ↦
    pure (y.1, extractor y.1.2 y.1.1.1.2 y.2, y.2.length)

/-- The extraction run is the adversary's logged run, then the rest. -/
theorem extractionRun_eq :
    extractionRun numChallenges adversary extractor =
      (simulateQ loggedPermutationOracles adversary).run [] >>= afterAdversary extractor := by
  simp only [extractionRun, withStatement, simulateQ_bind, StateT.run_bind, bind_assoc]
  refine bind_congr fun x ↦ ?_
  simp only [afterAdversary, simulateQ_bind, StateT.run_bind, bind_assoc]

/-- After a log `l`, the statement adds exactly `challengeCalls` calls to it. -/
theorem length_of_mem_support_afterAdversary (a : Output r Proof × PermutationLog)
    {z : ExtractionOutput r numChallenges Proof}
    (hz : z ∈ support (afterAdversary extractor a)) :
    z.2.2 = a.2.length + challengeCalls numChallenges r := by
  simp only [afterAdversary, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have h : (y.1, y.2.length) ∈ support ((fun z ↦ (z.1, z.2.length)) <$>
      (simulateQ loggedPermutationOracles (statementOf numChallenges a.1.1.1 >>= fun st ↦
        pure (a.1, st))).run a.2) := by
    rw [support_map]
    exact ⟨y, hy, rfl⟩
  rw [map_run_loggedPermutationOracles, withQueryCost_bind,
    ChallengeCost.withQueryCost_statementOf] at h
  simp only [bind_map_left, withQueryCost_pure, pure_bind, Nat.add_zero, support_map,
    support_bind, support_pure, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at h
  obtain ⟨_, ⟨_, _, rfl⟩, hr⟩ := h
  simp only [Prod.mk.injEq] at hr
  exact hr.2.symm

/-- **The membership break of the adversary cut to `q` calls** is at least as likely as its
membership break within `q + challengeCalls` logged calls. -/
theorem membershipBreak_le_cut (q : ℕ) :
    membershipBreak adversary extractor (q + challengeCalls numChallenges r) ≤
      Pr{let z ← runWithRandomPermutation
          (extractionRun numChallenges (truncateCalls adversary q) extractor)}[
        MembershipBreaks (q + challengeCalls numChallenges r) z] := by
  unfold membershipBreak runWithRandomPermutation
  rw [extractionRun_eq, extractionRun_eq]
  refine prEvent_logged_le_truncateCalls _ adversary q [] _ _ (fun a log s hlog ↦ ?_) []
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hbreak ↦ ?_
  have h := length_of_mem_support_afterAdversary extractor (a, log)
    (support_simulateQ_run'_subset _ _ _ hz)
  have := hbreak.2.2.2
  dsimp only at h
  simp only [List.length_nil, Nat.zero_add] at hlog
  omega

end LeanDa.Membership

end
