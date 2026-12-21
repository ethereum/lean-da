module

public import Reductions.CodeBinding
public import Proof.CollisionResistance
public import Proof.Bytes

@[expose] public section

/-!
# The calls of `π` that compute the challenges

SHAKE256 on `n` bytes, squeezing `L` lanes, makes `⌊n / 136⌋ + 1 + ⌊(L - 1) / 17⌋` calls of `π` on
every path (`withQueryCost_shake256With`); the statement of `r` roots makes `challengeCalls` of them
(`withQueryCost_statementOf`).
-/

open OracleComp OracleSpec

namespace LeanDa.ChallengeCost

open leanDA.Model leanDA.Games leanDA.CollisionResistance
open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (absorbBlockWith absorbWith squeezeWith shake256With rate
  digestBytes wordBytes)

theorem withQueryCost_absorbBlockWith (state : KeccakState) (block : List UInt8) :
    withQueryCost permutationCallCost (absorbBlockWith queryPermutation state block) =
      (fun y ↦ (y, 1)) <$> absorbBlockWith queryPermutation state block :=
  withQueryCost_queryPermutation _

theorem withQueryCost_absorbWith : ∀ (k : ℕ) (state : KeccakState) (data : List UInt8),
    withQueryCost permutationCallCost (absorbWith queryPermutation k state data) =
      (fun y ↦ (y, k + 1)) <$> absorbWith queryPermutation k state data
  | 0, state, data => withQueryCost_absorbBlockWith _ _
  | k + 1, state, data => by
    simp only [absorbWith, withQueryCost_bind, withQueryCost_absorbBlockWith, bind_map_left,
      withQueryCost_absorbWith k, map_bind]
    refine bind_congr fun y ↦ ?_
    simp only [bind_pure_comp]
    congr 1
    funext z
    simp only [Prod.mk.injEq, true_and]
    omega

theorem withQueryCost_squeezeWith : ∀ (k : ℕ) (state : KeccakState),
    withQueryCost permutationCallCost (squeezeWith queryPermutation k state) =
      (fun y ↦ (y, k)) <$> squeezeWith queryPermutation k state
  | 0, state => by simp [squeezeWith, withQueryCost_pure]
  | k + 1, state => by
    simp only [squeezeWith, withQueryCost_bind, withQueryCost_queryPermutation, bind_map_left,
      withQueryCost_squeezeWith k, withQueryCost_pure, map_bind]
    simp only [bind_assoc, pure_bind, map_pure]
    refine bind_congr fun y ↦ bind_congr fun z ↦ ?_
    congr 2
    omega

/-- **SHAKE256 on `n` bytes, squeezing `L` lanes, makes `⌊n / 136⌋ + 1 + ⌊(L - 1) / 17⌋` calls of
`π`**, on every path. -/
theorem withQueryCost_shake256With (L : ℕ) (data : List UInt8) :
    withQueryCost permutationCallCost (shake256With queryPermutation L data) =
      (fun y ↦ (y, data.length / rate + 1 + (L - 1) / 17)) <$>
        shake256With queryPermutation L data := by
  simp only [shake256With, withQueryCost_bind, withQueryCost_absorbWith, bind_map_left,
    withQueryCost_squeezeWith, withQueryCost_pure, map_bind]
  simp only [bind_assoc, pure_bind, map_pure, Nat.add_zero]

theorem length_encodeBlobCommitments (roots : List Digest) :
    (encodeBlobCommitments roots).length = 8 + 40 * roots.length := by
  simp only [encodeBlobCommitments, List.length_append, Bytes.wordBytes_length,
    List.length_flatMap, Bytes.digestBytes_length, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- **The statement of `r` roots makes `challengeCalls numChallenges r` calls of `π`**, on every
path. -/
theorem withQueryCost_statementOf {r : ℕ} (numChallenges : ℕ) (roots : Fin r → Digest) :
    withQueryCost permutationCallCost (statementOf numChallenges roots) =
      (fun y ↦ (y, challengeCalls numChallenges r)) <$> statementOf numChallenges roots := by
  simp only [statementOf, challengesWith, bind_assoc, pure_bind, withQueryCost_bind,
    withQueryCost_shake256With, bind_map_left, withQueryCost_pure, map_bind]
  refine bind_congr fun y ↦ ?_
  simp only [map_pure, List.length_append, length_encodeBlobCommitments, List.length_ofFn,
    challengeCalls, rate, challengeDomain, List.length_cons, List.length_nil]
  have h : 0 + 1 + 1 + 1 + 1 + (8 + 40 * r) = 12 + 40 * r := by omega
  rw [h, Nat.add_zero]

end LeanDa.ChallengeCost

end
