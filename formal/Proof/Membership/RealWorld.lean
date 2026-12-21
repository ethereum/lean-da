module

public import Proof.Membership.Cut
public import Proof.Sponge.HashOracle
public import Proof.Sponge.Lanes
public import Proof.LeanDa.RpmEager
public import Proof.CommittedSoundness.Defs

@[expose] public section

/-!
# The membership break as a distinguisher with a hash oracle

The cut extraction run, with the hash of the first `3 n` lanes of SHAKE256 as one more oracle
(`Sponge.HSpec`): the distinguisher runs it, takes the extracted blobs and their challenge input,
asks the hash oracle for the challenge input's lanes, and wins if the blobs are not all codewords
and pass the batch membership check on those lanes (`membershipDistinguisher`). The win is the
committed soundness game's (`CommittedSoundness.winOn`) for the blobs' challenge input as their
commitment.

With the hash computed by the sponge over the same permutation, the statement's challenges are the
hash oracle's: under a fixed permutation the sponge is a function (`simulateQ_hashOut_permutation`),
and the lazily sampled permutation is a uniform one (`prEvent_runWithRandomPermutation_le`). So a
membership break of the cut run is a win of the distinguisher (`prEvent_cut_le_distinguisher`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.Membership

open leanDA.Model leanDA.Games CodeBinding Common
open leanDA.Sponge (Out HSpec hashOut embed expand runH splitPerm)

/-! ## The sponge under a fixed permutation -/

section Fixed

variable {d : ℕ}

/-- The first `d` lanes of SHAKE256 over a fixed permutation. -/
noncomputable def hashFixed (d : ℕ) (σ : Equiv.Perm KeccakState) (data : List UInt8) : Out d :=
  Id.run (hashOut d (fun s ↦ (pure (σ s) : Id KeccakState)) data)

theorem absorbAll_pure {Dg E C : Type} [XorOp Dg] [XorOp E] {m : Type → Type} [Monad m]
    [LawfulMonad m] (f : SpState Dg E C → SpState Dg E C) :
    ∀ (s : SpState Dg E C) (bs : List (Dg × E)),
      absorbAll (fun x ↦ (pure (f x) : m _)) s bs =
        pure (Id.run (absorbAll (fun x ↦ (pure (f x) : Id _)) s bs))
  | s, [] => rfl
  | s, B :: bs => by
    rw [absorbAll_cons, absorbAll_cons, pure_bind, absorbAll_pure f _ bs]
    rfl

/-- **Under a fixed permutation the hash is a function.** -/
theorem simulateQ_hashOut_permutation (σ : Equiv.Perm KeccakState) (data : List UInt8) :
    simulateQ (permutationImpl σ) (hashOut d queryPermutation data) =
      pure (hashFixed d σ data) := by
  rw [leanDA.Sponge.simulateQ_hashOut]
  have h : (fun x ↦ simulateQ (permutationImpl σ) (queryPermutation x)) =
      fun x ↦ (pure (σ x) : ProbComp KeccakState) := by
    funext x
    simp [queryPermutation, permutationImpl]
  rw [h]
  have h2 : splitPerm (fun x ↦ (pure (σ x) : ProbComp KeccakState)) =
      fun y ↦ pure (leanDA.Sponge.toState d (σ (leanDA.Sponge.ofState d y))) := by
    funext y
    simp [splitPerm]
  simp only [hashOut, spongeWith]
  rw [h2, absorbAll_pure, map_pure]
  rfl

end Fixed

/-! ## The statement under a fixed permutation -/

section Statement

variable {r numChallenges : ℕ} {Proof : Type}

/-- The hash input of the challenges of a list of roots. -/
def rootsInput (roots : List LeanVM.Protocol.Digest) : List UInt8 :=
  challengeDomain ++ encodeBlobCommitments roots

/-- The statement of the roots under a fixed permutation. -/
noncomputable def fixedStatement (numChallenges : ℕ) (σ : Equiv.Perm KeccakState)
    (roots : Fin r → LeanVM.Protocol.Digest) : Statement numChallenges :=
  (batchCommitmentKeccak (List.ofFn roots),
    challengesOfLanes numChallenges (hashFixed (3 * numChallenges) σ
      (rootsInput (List.ofFn roots))).toList)

/-- **Under a fixed permutation the statement is a function** of the roots. -/
theorem simulateQ_statementOf (hd : 3 * numChallenges ≤ 17) (σ : Equiv.Perm KeccakState)
    (roots : Fin r → LeanVM.Protocol.Digest) :
    simulateQ (permutationImpl σ) (statementOf numChallenges roots) =
      pure (fixedStatement numChallenges σ roots) := by
  have e : ∀ data, LeanVM.Protocol.KeccakHash.shake256With queryPermutation
      (3 * numChallenges) data =
      Vector.toList <$> hashOut (3 * numChallenges) queryPermutation data :=
    fun data ↦ leanDA.Sponge.shake256With_eq hd queryPermutation data
  simp only [statementOf, challengesWith, e, simulateQ_bind, simulateQ_map,
    simulateQ_hashOut_permutation, map_pure, pure_bind, simulateQ_pure]
  rfl

/-- **Under a fixed permutation, the extraction run's statement is the statement of the adversary's
roots.** -/
theorem statement_eq_of_mem_support (hd : 3 * numChallenges ≤ 17) (σ : Equiv.Perm KeccakState)
    (A : SchemeCodeBindingAdversary r Proof)
    (X : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)
    {z : ExtractionOutput r numChallenges Proof}
    (hz : z ∈ support (simulateQ (permutationImpl σ) (extractionRun numChallenges A X))) :
    z.1.2 = fixedStatement numChallenges σ z.1.1.1.1 := by
  have hW : ∀ y ∈ support (simulateQ (permutationImpl σ) (withStatement numChallenges A)),
      y.2 = fixedStatement numChallenges σ y.1.1.1 := by
    intro y hy
    simp only [withStatement, simulateQ_bind, simulateQ_statementOf hd, simulateQ_pure, pure_bind,
      support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hy
    obtain ⟨o, -, rfl⟩ := hy
    rfl
  rw [extractionRun_eq] at hz
  simp only [afterAdversary, simulateQ_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨a, ha, y, hy, rfl⟩ := hz
  have hy1 : y.1 ∈ support (simulateQ (permutationImpl σ) (statementOf numChallenges a.1.1.1 >>=
      fun st ↦ pure (a.1, st))) := by
    rw [← run'_loggedPermutationOracles (statementOf numChallenges a.1.1.1 >>=
      fun st ↦ pure (a.1, st)) a.2, StateT.run'_eq, simulateQ_map, support_map]
    refine ⟨y, ?_, rfl⟩
    simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure] using hy
  simp only [simulateQ_bind, simulateQ_statementOf hd, simulateQ_pure, pure_bind, support_pure,
    Set.mem_singleton_iff] at hy1
  rw [hy1]

end Statement

/-! ## The distinguisher -/

section Distinguisher

variable (r numChallenges : ℕ) {Proof : Type}

/-- The code: blobs whose rows are all codewords. -/
def codewords : Set (Fin r → Row) := {w | ∀ i, IsCodeword (w i)}

noncomputable instance : DecidablePred (· ∈ codewords r) := Classical.decPred _

variable {r}

/-- The commitment of blobs: the hash input of the challenges of their roots. -/
def blobsInput (w : Fin r → Row) : List UInt8 := rootsInput (List.ofFn (blobRoots w))

variable (r)

/-- The batch membership check, on the lanes of the challenges. -/
def batchChecker : CommittedSoundness.CodeChecker (Fin r → Row) (Out (3 * numChallenges)) :=
  ⟨fun l w ↦ batchMembershipCheck (challengesOfLanes numChallenges l.toList) w⟩

variable {r numChallenges}
variable (adversary : SchemeCodeBindingAdversary r Proof)
variable (extractor : StraightLineExtractor (Statement numChallenges) (Fin r → Row) Proof)

/-- The cut extraction run with the hash oracle, then the extracted blobs and their commitment. -/
noncomputable def pickBlobs (q : ℕ) :
    OracleComp (HSpec (3 * numChallenges)) (List UInt8 × (Fin r → Row)) :=
  (fun z ↦ (blobsInput z.2.1, z.2.1)) <$>
    simulateQ (embed _) (extractionRun numChallenges (truncateCalls adversary q) extractor)

/-- The hash oracle's lanes of the commitment, then the committed soundness game's win. -/
noncomputable def hashTail (o : List UInt8 × (Fin r → Row)) :
    OracleComp (HSpec (3 * numChallenges)) Bool :=
  (fun l ↦ CommittedSoundness.winOn (codewords r) blobsInput (batchChecker r numChallenges)
      (o.1, o.2, l)) <$>
    liftM ((HSpec (3 * numChallenges)).query (.inr (.inl o.1)))

/-- **The membership distinguisher.** -/
noncomputable def membershipDistinguisher (q : ℕ) : OracleComp (HSpec (3 * numChallenges)) Bool :=
  pickBlobs adversary extractor q >>= hashTail

/-- **A membership break of the cut run is a win of the distinguisher.** -/
theorem prEvent_cut_le_distinguisher (hd : 3 * numChallenges ≤ 17) (q Q : ℕ) :
    Pr{let z ← runWithRandomPermutation
        (extractionRun numChallenges (truncateCalls adversary q) extractor)}[
      MembershipBreaks Q z] ≤
      Pr{let b ← runH (3 * numChallenges) (membershipDistinguisher adversary extractor q)}[
        b = true] := by
  set X := extractionRun numChallenges (truncateCalls adversary q) extractor
  have e : simulateQ (expand _) (membershipDistinguisher adversary extractor q) =
      X >>= fun z ↦ (fun l ↦ CommittedSoundness.winOn (codewords r) blobsInput
        (batchChecker r numChallenges) (blobsInput z.2.1, z.2.1, l)) <$>
          hashOut (3 * numChallenges) queryPermutation (blobsInput z.2.1) := by
    simp only [membershipDistinguisher, pickBlobs, hashTail, simulateQ_bind, simulateQ_map,
      leanDA.Sponge.simulateQ_expand_embed, bind_map_left, simulateQ_spec_query]
    rfl
  rw [← leanDA.Sponge.runWithRandomPermutation_expand, e]
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [simulateQ_bind]
  conv_lhs => rw [← bind_pure (simulateQ (permutationImpl σ) X)]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
  by_cases hb : MembershipBreaks Q z
  · obtain ⟨hroots, hcode, hcheck, -⟩ := hb
    have hst := statement_eq_of_mem_support hd σ _ extractor hz
    rw [simulateQ_map, simulateQ_hashOut_permutation, map_pure]
    have hwin : CommittedSoundness.winOn (codewords r) blobsInput (batchChecker r numChallenges)
        (blobsInput z.2.1, z.2.1, hashFixed (3 * numChallenges) σ (blobsInput z.2.1)) = true := by
      simp only [CommittedSoundness.winOn, Bool.and_eq_true, decide_eq_true_eq, and_true]
      refine ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hcode
        exact hi (h i)
      · rw [hst] at hcheck
        simpa [batchChecker, fixedStatement, blobsInput, hroots] using hcheck
    simp [hwin]
  · simp [hb]

end Distinguisher

end LeanDa.Membership

end
