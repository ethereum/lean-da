module

public import Model.CodeBinding
public import Model.KnowledgeSoundness
public import Model.CollisionResistance
public import Reductions.CodeBinding
public import Reductions.Membership
import Proof.CodeBindingBound

@[expose] public section

/-!
# leanDA: code binding

For every batch size `r`, every number of challenges `numChallenges` with `3 * numChallenges ≤ 17`
(the challenges fit in one squeeze of the sponge), every argument system with every straight-line
extractor `extractor`, every code-binding adversary and every bound `q` on its calls of `π` and
`π⁻¹`, write `c = challengeCalls numChallenges r` for the calls of `π` that compute the
challenges. The code-binding advantage `ε` of the adversary satisfies

  `(ε - (κ + β + γ + (q + 2c)² / 2^509))² ≤ (q + c + 1) · (μ + ((2^13 - 1) / 2^192)^numChallenges
    + 2^(-192 · numChallenges))`

where
- `κ` is the knowledge-soundness advantage, against `extractor`, of the explicit reduction
  `knowledgeReduction numChallenges adversary` with at most `q + c` calls;
- `β`, `γ` and `μ` are the probabilities that the explicit reductions
  `batchCollisionReduction`, `cellCollisionReduction` and `membershipCollisionReduction`
  (`Reductions/CodeBinding.lean`, `Reductions/Membership.lean`) find a collision of the deployed
  hash `hashKeccak`.

The term `(q + 2c)² / 2^509` bounds the distance between the sponge over the random permutation and
a random oracle (indifferentiability). The right side comes from rewinding the adversary at its
query that fixes the challenges (the forking lemma), and `((2^13 - 1) / 2^192)^numChallenges` is the
probability that random challenges accept a batch of rows that are not all codewords.
-/

namespace leanDA

open Model LeanDa
open LeanVM.Protocol.KeccakHash (hashKeccak)
open LeanDa.Membership (membershipCollisionReduction)
open scoped ENNReal

theorem codeBinding (r numChallenges : ℕ) (hd : 3 * numChallenges ≤ 17) {Proof : Type}
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)
    (adversary : SchemeCodeBindingAdversary r Proof) (q : ℕ) :
    (codeBindingAdvantage (scheme r numChallenges argumentSystem) adversary q -
        (knowledgeSoundnessAdvantage argumentSystem relation extractor
            (knowledgeReduction numChallenges adversary) (q + challengeCalls numChallenges r) +
          collisionAdvantage hashKeccak
            (batchCollisionReduction numChallenges adversary extractor) +
          collisionAdvantage hashKeccak (cellCollisionReduction numChallenges adversary extractor) +
          ((q + 2 * challengeCalls numChallenges r) ^ 2 : ℝ≥0∞) / 2 ^ 509)) ^ 2 ≤
      ((q + challengeCalls numChallenges r : ℕ) + 1 : ℝ≥0∞) *
        (collisionAdvantage hashKeccak (membershipCollisionReduction adversary extractor q) +
          ((2 ^ 13 - 1) / 2 ^ 192) ^ numChallenges + (2 ^ (192 * numChallenges) : ℝ≥0∞)⁻¹) :=
  Membership.codeBindingAdvantage_sq_le argumentSystem adversary extractor hd q

end leanDA

end
