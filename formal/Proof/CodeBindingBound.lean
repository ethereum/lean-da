module

public import Proof.Membership.IdealWorld
public import Proof.Membership.Collision
public import Proof.Membership.Soundness
public import Proof.CommittedSoundness.ForkingBound

@[expose] public section

/-!
# The code-binding bound

A code-binding adversary with at most `q` calls of `π` and `π⁻¹` wins at most as often as the
knowledge-soundness reduction, the two collision reductions of the extraction, and a membership
break (`CodeBinding.codeBindingAdvantage_le`). A membership break is a win of the committed
soundness game of `csAdversary`, up to the sponge's indifferentiability
(`membershipBreak_le_game`); rewinding that adversary at its query of the commitment
(`CommittedSoundness.forking_bound`) gives two
different blob vectors with the same commitment, hence a collision of the deployed hash
(`collides_blobsCollision`), unless the batch check of the forked challenges fails
(`batchChecker_sound`). Solving the forking inequality bounds the code-binding advantage
(`codeBindingAdvantage_sq_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Membership

open leanDA.Model leanDA.Games CodeBinding PositionBinding
open LeanVM.Protocol.KeccakHash (hashKeccak)
open leanDA.Sponge (Out)

variable {r numChallenges : ℕ} {Proof : Type}
variable (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- **The membership collision reduction**: rewind the committed soundness adversary at its query
of the commitment, and return `blobsCollision` of the two blob vectors. -/
noncomputable def membershipCollisionReduction (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    ProbComp (List UInt8 × List UInt8) :=
  (fun vv ↦ blobsCollision vv.1 vv.2) <$>
    CommittedSoundness.forkCollisionReduction (codewords r) blobsInput
      (batchChecker r numChallenges) (csAdversary adversary extractor hd q)
      (q + challengeCalls numChallenges r)

/-- Solving the forking inequality: if `x (x / q - c) ≤ B` for `x ≤ 1` and a finite nonzero `q`,
then `x² ≤ q (B + c)`. -/
theorem sq_le_of_forking {x q c B : ℝ≥0∞} (hx : x ≤ 1) (hq0 : q ≠ 0) (hqt : q ≠ ∞)
    (h : x * (x / q - c) ≤ B) : x ^ 2 ≤ q * (B + c) := by
  have h1 : x * (x / q) ≤ x * (x / q - c) + x * c := by
    rw [← mul_add]
    gcongr
    exact le_tsub_add
  have h2 : x * (x / q) ≤ B + c := by
    refine h1.trans (add_le_add h ?_)
    calc x * c ≤ 1 * c := by gcongr
    _ = c := one_mul c
  have h3 : x ^ 2 / q ≤ B + c := by
    rw [sq, mul_div_assoc]
    exact h2
  rw [ENNReal.div_le_iff hq0 hqt] at h3
  exact h3.trans_eq (mul_comm _ q)

/-- **The committed soundness game is won with squared probability at most
`(q + challengeCalls + 1) (ε_coll + checkError + 2^-(192 n))`.** -/
theorem game_sq_le (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    Pr{let b ← CommittedSoundness.game (codewords r) blobsInput (batchChecker r numChallenges)
        (csAdversary adversary extractor hd q)}[b = true] ^ 2 ≤
      ((q + challengeCalls numChallenges r : ℕ) + 1 : ℝ≥0∞) *
        (collisionAdvantage hashKeccak (membershipCollisionReduction adversary extractor hd q) +
          checkError numChallenges + (2 ^ (192 * numChallenges) : ℝ≥0∞)⁻¹) := by
  have hfork := CommittedSoundness.forking_bound (codewords r) blobsInput
    (batchChecker r numChallenges) (csAdversary adversary extractor hd q)
    (q + challengeCalls numChallenges r)
    (δ := checkError numChallenges)
    (batchChecker_sound r numChallenges) (hashQueryBound_csAdversary adversary extractor hd q)
  have hcoll : Pr{let vv ← (CommittedSoundness.forkCollisionReduction (codewords r) blobsInput
      (batchChecker r numChallenges) (csAdversary adversary extractor hd q)
      (q + challengeCalls numChallenges r))}[
        CommittedSoundness.CommitCollision blobsInput vv] ≤
      collisionAdvantage hashKeccak (membershipCollisionReduction adversary extractor hd q) := by
    rw [collisionAdvantage, membershipCollisionReduction, prEvent_map]
    refine prEvent_mono _ _ _ fun vv hvv ↦ ?_
    obtain ⟨h1, h2⟩ := collides_blobsCollision hvv
    exact ⟨h1, h2⟩
  have hcard : (Fintype.card (Out (3 * numChallenges)) : ℝ≥0∞) = 2 ^ (192 * numChallenges) := by
    rw [Algebra.card_laneVectors, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard] at hfork
  have hB := hfork.trans (add_le_add hcoll (le_refl (checkError numChallenges)))
  have h := sq_le_of_forking (prEvent_le_one _) (by simp)
    (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top (q + challengeCalls numChallenges r),
      ENNReal.one_ne_top⟩) hB
  exact h

/-- **Code binding of the scheme**: for a code-binding adversary with at most `q` calls of `π` and
`π⁻¹` and `3 n ≤ 17`,
`(CB − (ε_ks + ε_batch + ε_cell + (q + 2 c)² / 2^509))²`
`≤ (q + c + 1) (ε_fork + ((2^13 − 1) / 2^192)^n + 2^-(192 n))`,
where `c = challengeCalls`, `ε_ks` is the advantage of the knowledge-soundness reduction, and the
`ε_batch`, `ε_cell`, `ε_fork` are the collision advantages of the explicit reductions against the
deployed hash. -/
theorem codeBindingAdvantage_sq_le (hd : 3 * numChallenges ≤ 17) (q : ℕ) :
    (codeBindingAdvantage (scheme r numChallenges argumentSystem) adversary q -
        (knowledgeSoundnessAdvantage argumentSystem relation extractor
            (knowledgeReduction numChallenges adversary) (q + challengeCalls numChallenges r) +
          collisionAdvantage hashKeccak
            (batchCollisionReduction numChallenges adversary extractor) +
          collisionAdvantage hashKeccak (cellCollisionReduction numChallenges adversary extractor) +
          ((q + 2 * challengeCalls numChallenges r) ^ 2 : ℝ≥0∞) / 2 ^ 509)) ^ 2 ≤
      ((q + challengeCalls numChallenges r : ℕ) + 1 : ℝ≥0∞) *
        (collisionAdvantage hashKeccak (membershipCollisionReduction adversary extractor hd q) +
          checkError numChallenges + (2 ^ (192 * numChallenges) : ℝ≥0∞)⁻¹) := by
  refine le_trans ?_ (game_sq_le adversary extractor hd q)
  refine pow_le_pow_left' ?_ 2
  rw [tsub_le_iff_right]
  refine (codeBindingAdvantage_le argumentSystem adversary extractor q).trans ?_
  have := membershipBreak_le_game adversary extractor hd q
  calc _ ≤ knowledgeSoundnessAdvantage argumentSystem relation extractor
            (knowledgeReduction numChallenges adversary) (q + challengeCalls numChallenges r) +
          collisionAdvantage hashKeccak
            (batchCollisionReduction numChallenges adversary extractor) +
          collisionAdvantage hashKeccak (cellCollisionReduction numChallenges adversary extractor) +
          (Pr{let b ← (CommittedSoundness.game (codewords r) blobsInput
              (batchChecker r numChallenges) (csAdversary adversary extractor hd q))}[b = true] +
            ((q + 2 * challengeCalls numChallenges r) ^ 2 : ℝ≥0∞) / 2 ^ 509) := by gcongr
    _ = _ := by ac_rfl

end LeanDa.Membership

end
