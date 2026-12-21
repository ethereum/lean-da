module

public import Proof.Membership.Cost
public import Proof.Sponge.Relabel
public import Proof.Sponge.Ideal
public import Proof.CollisionResistance
public import Proof.CommittedSoundness.Fork

@[expose] public section

/-!
# The membership break in the ideal world

By the sponge's indifferentiability (`Common.indifferentiability`), the distinguisher wins in the
model at most as often as in the ideal world, plus the indifferentiability bound. In the ideal
world the hash is a random oracle, and `π`, `π⁻¹` are answered by the simulator; the run of the
simulator on the extracted blobs and their commitment is a committed soundness adversary
(`csAdversary`), and the distinguisher's ideal world is the committed soundness game
(`idealGame_membershipDistinguisher`). So a membership break is at most a win of the committed
soundness game plus `(q + 2 challengeCalls)² / 2^509` (`membershipBreak_le_game`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Membership

open leanDA.Model leanDA.Games CodeBinding Common
open leanDA.Sponge (Out Rest Cap State HSpec hashOut embed expand hashCost runH relabel iv
  shakePadding shakePadding_lawful)

variable {r numChallenges : ℕ} {Proof : Type}
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- **The committed soundness adversary**: the simulator of the ideal world run on the cut
extraction run, read on the split state; it returns the extracted blobs and their commitment. -/
noncomputable def csAdversary (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    CommittedSoundness.Adversary (List UInt8) (Out (3 * numChallenges)) (Fin r → Row) :=
  letI := shakePadding_lawful hd
  (simulateQ (idealImpl (C := Cap) (shakePadding (3 * numChallenges)))
    (simulateQ (relabel hd) (pickBlobs adversary extractor q))).run' (SimState.init iv)

/-- **The distinguisher's ideal world is the committed soundness game** of `csAdversary`. -/
theorem idealGame_membershipDistinguisher (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    letI := shakePadding_lawful hd
    idealGame (shakePadding (3 * numChallenges)) iv
        (simulateQ (relabel hd) (membershipDistinguisher adversary extractor q)) =
      CommittedSoundness.game (codewords r) blobsInput (batchChecker r numChallenges)
        (csAdversary adversary extractor hd q) := by
  have := shakePadding_lawful hd
  have e1 : ∀ (o : List UInt8 × (Fin r → Row)) s,
      (simulateQ (idealImpl (C := Cap) (shakePadding (3 * numChallenges)))
        (simulateQ (relabel hd) (hashTail o))).run' s =
      (fun l ↦ CommittedSoundness.winOn (codewords r) blobsInput (batchChecker r numChallenges)
        (o.1, o.2, l)) <$> (liftM ((List UInt8 →ₒ Out (3 * numChallenges)).query o.1) :
          OracleComp (unifSpec + (List UInt8 →ₒ Out (3 * numChallenges))) _) := by
    intro o s
    simp [hashTail, relabel, idealImpl, StateT.run'_eq]
  have key : (simulateQ (idealImpl (C := Cap) (shakePadding (3 * numChallenges)))
      (simulateQ (relabel hd) (membershipDistinguisher adversary extractor q))).run'
        (SimState.init iv) =
      CommittedSoundness.winOn (codewords r) blobsInput (batchChecker r numChallenges) <$>
        CommittedSoundness.withChallenge (csAdversary adversary extractor hd q) := by
    rw [membershipDistinguisher, simulateQ_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
      map_bind]
    have e2 : ∀ z : (List UInt8 × (Fin r → Row)) × SimState (Out (3 * numChallenges))
        (Rest (3 * numChallenges)) Cap,
        Prod.fst <$> (simulateQ (idealImpl (C := Cap) (shakePadding (3 * numChallenges)))
          (simulateQ (relabel hd) (hashTail z.1))).run z.2 =
        (fun l ↦ CommittedSoundness.winOn (codewords r) blobsInput
          (batchChecker r numChallenges) (z.1.1, z.1.2, l)) <$>
          (liftM ((List UInt8 →ₒ Out (3 * numChallenges)).query z.1.1) :
            OracleComp (unifSpec + (List UInt8 →ₒ Out (3 * numChallenges))) _) := by
      intro z
      rw [← StateT.run'_eq, e1]
    simp only [e2, csAdversary, CommittedSoundness.withChallenge, StateT.run'_eq, bind_map_left,
      map_bind, map_pure]
    rfl
  unfold idealGame CommittedSoundness.game
  rw [key]

/-! ## Its hash queries -/

/-- A bound on hash queries as a weight is a hash-query bound. -/
theorem hashQueryBound_of_queryCostAtMost {Com L α : Type} [DecidableEq Com]
    {oa : OracleComp (unifSpec + (Com →ₒ L)) α} {Q : ℕ}
    (h : QueryCostAtMost oa (leanDA.Sponge.hashQueries (Msg := Com) (Dg := L)) Q) :
    CommittedSoundness.HashQueryBound oa Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => exact OracleComp.isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [CommittedSoundness.hashQueryBound_query_bind_iff]
    rcases t with n | m
    · exact ⟨trivial, fun u ↦ by simpa [leanDA.Sponge.hashQueries] using ih u (h.2 u)⟩
    · exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **The committed soundness adversary makes at most `q + challengeCalls` hash queries.** -/
theorem hashQueryBound_csAdversary (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    CommittedSoundness.HashQueryBound (csAdversary adversary extractor hd q)
      (q + challengeCalls numChallenges r) := by
  have := shakePadding_lawful hd
  refine hashQueryBound_of_queryCostAtMost ?_
  rw [csAdversary, StateT.run'_eq]
  exact isWeightBound_map _ (isWeightBound_run_simulateQ _ _ _
    (leanDA.Sponge.idealImpl_hashQueries _)
    (leanDA.Sponge.queryCostAtMost_relabel hd
      (queryCostAtMost_pickBlobs adversary extractor hd q)) _)

/-! ## The bound -/

theorem card_state (hd : 3 * numChallenges ≤ 17) :
    Fintype.card (State (3 * numChallenges)) = Fintype.card (State 5) := by
  simp only [State, SpState, Fintype.card_prod, Out, Rest, Cap,
    leanDA.CollisionResistance.card_vector_uInt64, ← pow_add]
  congr 1
  omega

/-- **A membership break is at most a win of the committed soundness game**, plus
`(q + 2 challengeCalls)² / 2^509`. -/
theorem membershipBreak_le_game (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    membershipBreak adversary extractor (q + challengeCalls numChallenges r) ≤
      Pr{let b ← CommittedSoundness.game (codewords r) blobsInput (batchChecker r numChallenges)
          (csAdversary adversary extractor hd q)}[b = true] +
        ((q + 2 * challengeCalls numChallenges r) ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  have := shakePadding_lawful hd
  refine (membershipBreak_le_cut adversary extractor q).trans
    ((prEvent_cut_le_distinguisher adversary extractor hd q _).trans ?_)
  rw [(leanDA.Sponge.runH_relabel hd (membershipDistinguisher adversary extractor q)).prEvent_eq
    (fun b ↦ b = true)]
  have hD := leanDA.Sponge.queryCostAtMost_relabel hd
    (queryCostAtMost_membershipDistinguisher adversary extractor hd q)
  refine (indifferentiability (shakePadding _) iv _ _ hD (fun b ↦ b = true)).1.trans ?_
  rw [idealGame_membershipDistinguisher adversary extractor hd q]
  gcongr
  rw [card_state hd]
  have h := leanDA.CollisionResistance.indiffBound_le (q + 2 * challengeCalls numChallenges r)
  simpa using h

end LeanDa.Membership

end
