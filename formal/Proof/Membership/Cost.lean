module

public import Proof.Membership.RealWorld

@[expose] public section

/-!
# The cost of the membership distinguisher

The cut adversary makes at most `q` calls, the statement at most `challengeCalls`, and the hash
oracle's query of the commitment costs at most `challengeCalls` more: the distinguisher makes at
most `q + 2 challengeCalls` permutation calls (`queryCostAtMost_membershipDistinguisher`).
-/

open OracleComp OracleSpec

namespace LeanDa.Membership

open leanDA.Model leanDA.Games CodeBinding Common
open leanDA.Sponge (Out HSpec hashOut embed expand hashCost splitPerm State Block)

/-- A logged step costs its call. -/
theorem queryCostAtMost_loggedStep (t : RandomPermutationOracles.Domain) (l : PermutationLog) :
    QueryCostAtMost ((loggedPermutationOracles t).run l) permutationCallCost
      (permutationCallCost t) := by
  have h := isWeightBound_query permutationCallCost (spec := RandomPermutationOracles) t
  have e := run_logged_query_bind t (fun u ↦ pure u) l
  rw [bind_pure, simulateQ_query] at e
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at e
  rw [show (loggedPermutationOracles t).run l = _ from e]
  simpa using h.bind fun u ↦ isWeightBound_pure (u, logStep t u l) permutationCallCost 0

/-- **Logging adds no call.** -/
theorem queryCostAtMost_logged {α : Type} {X : OracleComp RandomPermutationOracles α} {Q : ℕ}
    (h : QueryCostAtMost X permutationCallCost Q) (l : PermutationLog) :
    QueryCostAtMost ((simulateQ loggedPermutationOracles X).run l) permutationCallCost Q :=
  isWeightBound_run_simulateQ _ _ _ (fun t s ↦ queryCostAtMost_loggedStep t s) h l

/-- Absorbing `n` blocks makes `n` calls. -/
theorem queryCostAtMost_absorbAll {d : ℕ} :
    ∀ (s : State d) (bs : List (Block d)),
      QueryCostAtMost (absorbAll (splitPerm queryPermutation) s bs) permutationCallCost
        bs.length
  | s, [] => isWeightBound_pure _ _ _
  | s, B :: bs => by
    rw [absorbAll_cons, splitPerm, bind_map_left, List.length_cons, Nat.add_comm]
    exact (isWeightBound_query permutationCallCost _).bind fun y ↦
      queryCostAtMost_absorbAll _ bs

/-- Hashing `n` bytes makes `⌊n / 136⌋ + 1` calls. -/
theorem queryCostAtMost_hashOut (d : ℕ) (data : List UInt8) :
    QueryCostAtMost (hashOut d queryPermutation data) permutationCallCost
      (data.length / 136 + 1) := by
  have h := queryCostAtMost_absorbAll (d := d) leanDA.Sponge.iv
    ((leanDA.Sponge.shakePadding d).pad data)
  rw [leanDA.Sponge.shakePadding_pad, leanDA.Sponge.shakePad,
    leanDA.Sponge.length_padBlocks] at h
  exact isWeightBound_map _ h

theorem length_rootsInput (roots : List LeanVM.Protocol.Digest) :
    (rootsInput roots).length = 12 + 40 * roots.length := by
  rw [rootsInput, List.length_append, ChallengeCost.length_encodeBlobCommitments,
    show challengeDomain.length = 4 from rfl]
  omega

variable {r numChallenges : ℕ} {Proof : Type}

/-- **The statement makes at most `challengeCalls` calls.** -/
theorem queryCostAtMost_statementOf (hd : 3 * numChallenges ≤ 17)
    (roots : Fin r → LeanVM.Protocol.Digest) :
    QueryCostAtMost (statementOf numChallenges roots) permutationCallCost
      (challengeCalls numChallenges r) := by
  have e : ∀ data, LeanVM.Protocol.KeccakHash.shake256With queryPermutation
      (3 * numChallenges) data =
      Vector.toList <$> hashOut (3 * numChallenges) queryPermutation data :=
    fun data ↦ leanDA.Sponge.shake256With_eq hd queryPermutation data
  have h := queryCostAtMost_hashOut (3 * numChallenges) (rootsInput (List.ofFn roots))
  rw [length_rootsInput, List.length_ofFn] at h
  simp only [statementOf, challengesWith, e, bind_map_left]
  refine ((h.bind fun _ ↦ isWeightBound_pure _ _ 0).bind fun _ ↦
    isWeightBound_pure _ _ 0).mono ?_
  simp only [challengeCalls]
  omega

variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The cut extraction run makes at most `q + challengeCalls` calls. -/
theorem queryCostAtMost_cutRun (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    QueryCostAtMost (extractionRun numChallenges (truncateCalls adversary q) extractor)
      permutationCallCost (q + challengeCalls numChallenges r) := by
  have hW : QueryCostAtMost (withStatement numChallenges (truncateCalls adversary q))
      permutationCallCost (q + challengeCalls numChallenges r) := by
    have := (truncateCalls_cost adversary q).bind fun o ↦
      ((queryCostAtMost_statementOf hd o.1.1).bind fun st ↦
        isWeightBound_pure (o, st) permutationCallCost 0)
    simpa [withStatement] using this
  have := (queryCostAtMost_logged hW []).bind fun y ↦ isWeightBound_pure
    ((y.1, extractor y.1.2 y.1.1.1.2 y.2, y.2.length) : ExtractionOutput r numChallenges Proof)
    permutationCallCost 0
  simpa [extractionRun] using this

/-- The model's calls, embedded, cost as many with the hash oracle. -/
theorem queryCostAtMost_embed {d : ℕ} {α : Type} {A : OracleComp RandomPermutationOracles α}
    {Q : ℕ} (h : QueryCostAtMost A permutationCallCost Q) :
    QueryCostAtMost (simulateQ (embed d) A) (hashCost d) Q := by
  induction A using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | q
    · exact (isWeightBound_query_bind_iff (spec := HSpec d) _ (.inl n) _ _).mpr
        ⟨h.1, fun u ↦ ih u (h.2 u)⟩
    · exact (isWeightBound_query_bind_iff (spec := HSpec d) _ (.inr (.inr q)) _ _).mpr
        ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- The extracted blobs and their commitment cost at most `q + challengeCalls`. -/
theorem queryCostAtMost_pickBlobs (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    QueryCostAtMost (pickBlobs adversary extractor q) (hashCost (3 * numChallenges))
      (q + challengeCalls numChallenges r) :=
  isWeightBound_map _ (queryCostAtMost_embed (queryCostAtMost_cutRun adversary extractor hd q))

/-- **The distinguisher makes at most `q + 2 challengeCalls` permutation calls.** -/
theorem queryCostAtMost_membershipDistinguisher (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    QueryCostAtMost (membershipDistinguisher adversary extractor q)
      (hashCost (3 * numChallenges))
      (q + 2 * challengeCalls numChallenges r) := by
  rw [membershipDistinguisher, pickBlobs, bind_map_left]
  refine (QueryCostAtMost.bind (b := challengeCalls numChallenges r)
    (queryCostAtMost_embed (queryCostAtMost_cutRun adversary extractor hd q))
    fun z ↦ ?_).mono (by omega)
  refine (isWeightBound_map _ (isWeightBound_query _ _)).mono ?_
  change (blobsInput z.2.1).length / 136 + 1 ≤ challengeCalls numChallenges r
  rw [blobsInput, length_rootsInput, List.length_ofFn, challengeCalls]
  omega

end LeanDa.Membership

end
