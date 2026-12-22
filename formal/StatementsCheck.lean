import leanDA
import Reductions.CodeBinding
import Reductions.Membership

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`), a definition or parameter of the scheme
(`Scheme/`) or a reduction named by a headline theorem (`Reductions/`) is not the one written here.
-/

/-! ## The headline theorems -/

/--
info: leanDA.correctness : ∀ (r numChallenges : ℕ),
  3 * numChallenges ≤ 17 →
    ∀ {Proof : Type}
      (argumentSystem : leanDA.Model.ArgumentSystem (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof)
      {failure : ℕ → ENNReal},
      argumentSystem.Complete LeanDa.relation failure →
        leanDA.Model.Correct (LeanDa.scheme r numChallenges argumentSystem) fun q =>
          failure (q + LeanDa.challengeCalls numChallenges r)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.correctness

/--
info: leanDA.erasureCode : (∀ (p : LeanDa.Payload) (a : Fin (2 ^ LeanDa.logK)) (h : ↑a < 2 ^ LeanDa.logM),
    LeanDa.encodeRow p ⟨↑a, h⟩ = p a) ∧
  (∀ (p₁ p₂ : LeanDa.Payload) (S : Finset (Fin (2 ^ LeanDa.logM))),
      2 ^ LeanDa.logK ≤ S.card → (∀ b ∈ S, LeanDa.encodeRow p₁ b = LeanDa.encodeRow p₂ b) → p₁ = p₂) ∧
    ∀ (p₁ p₂ : LeanDa.Payload) (C : Finset (Fin LeanDa.cellsPerRow)),
      64 ≤ C.card → (∀ j ∈ C, LeanDa.rowCell (LeanDa.encodeRow p₁) j = LeanDa.rowCell (LeanDa.encodeRow p₂) j) → p₁ = p₂
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.erasureCode

/--
info: leanDA.positionBinding : ∀ (r numChallenges : ℕ) {Proof : Type}
  (argumentSystem : leanDA.Model.ArgumentSystem (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof)
  (adversary :
    leanDA.Model.PositionBindingAdversary (Fin r × Fin LeanDa.cellsPerRow) LeanDa.Cell
      ((Fin r → LeanVM.Protocol.Digest) × Proof) LeanDa.CellOpening)
  (q : ℕ),
  leanDA.Model.positionBindingAdvantage (LeanDa.scheme r numChallenges argumentSystem) adversary q ≤
    leanDA.Model.collisionAdvantage LeanVM.Protocol.KeccakHash.hashKeccak (LeanDa.positionBindingReduction adversary)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.positionBinding

/--
info: leanDA.codeBinding : ∀ (r numChallenges : ℕ),
  3 * numChallenges ≤ 17 →
    ∀ {Proof : Type}
      (argumentSystem : leanDA.Model.ArgumentSystem (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof)
      (extractor : leanDA.Model.StraightLineExtractor (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof)
      (adversary : LeanDa.SchemeCodeBindingAdversary r Proof) (q : ℕ),
      (leanDA.Model.codeBindingAdvantage (LeanDa.scheme r numChallenges argumentSystem) adversary q -
            (leanDA.Model.knowledgeSoundnessAdvantage argumentSystem LeanDa.relation extractor
                    (LeanDa.knowledgeReduction numChallenges adversary) (q + LeanDa.challengeCalls numChallenges r) +
                  leanDA.Model.collisionAdvantage LeanVM.Protocol.KeccakHash.hashKeccak
                    (LeanDa.batchCollisionReduction numChallenges adversary extractor) +
                leanDA.Model.collisionAdvantage LeanVM.Protocol.KeccakHash.hashKeccak
                  (LeanDa.cellCollisionReduction numChallenges adversary extractor) +
              (↑q + 2 * ↑(LeanDa.challengeCalls numChallenges r)) ^ 2 / 2 ^ 509)) ^
          2 ≤
        (↑(q + LeanDa.challengeCalls numChallenges r) + 1) *
          (leanDA.Model.collisionAdvantage LeanVM.Protocol.KeccakHash.hashKeccak
                (LeanDa.Membership.membershipCollisionReduction adversary extractor q) +
              ((2 ^ 13 - 1) / 2 ^ 192) ^ numChallenges +
            (2 ^ (192 * numChallenges))⁻¹)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.codeBinding

/--
info: leanDA.collisionResistance : leanDA.Model.CollisionResistant
  (LeanVM.Protocol.KeccakHash.hashWith leanDA.Model.queryPermutation) fun q => ↑(q ^ 2 + 1) / 2 ^ 320 + ↑q ^ 2 / 2 ^ 509
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.collisionResistance

/--
info: @leanDA.randomPermutationModelEquiv : ∀ {α : Type} (game : OracleComp leanDA.Model.RandomPermutationOracles α),
  leanDA.Model.runWithRandomPermutation game =ᵈ do
    let σ ← leanDA.Model.uniformPermutation
    simulateQ (leanDA.Model.permutationImpl σ) game
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.randomPermutationModelEquiv

/-! ## The parameters (`Scheme/Spec.lean`) -/

example : LeanDa.logK = 13 := rfl
example : LeanDa.logM = 14 := rfl
example : LeanDa.cellSymbols = 128 := rfl
example : LeanDa.cellsPerRow = 128 := rfl
example : LeanDa.merkleDepth = 7 := rfl
example : LeanDa.pqVersion = 0x02 := rfl
example : LeanDa.merkleLeafDomain = [0x17, 0x00, 0x00, 0x00] := rfl
example : LeanDa.merkleNodeDomain = [0x18, 0x00, 0x00, 0x00] := rfl
example : LeanDa.blobBatchDomain = [0x14, 0x00, 0x00, 0x00] := rfl
example : LeanDa.challengeDomain = [0x15, 0x00, 0x00, 0x00] := rfl
example : LeanDa.publicInputDomain = [0x16, 0x00, 0x00, 0x00] := rfl
example : LeanVM.Protocol.KeccakHash.rate = 136 := rfl
example : LeanVM.Protocol.KeccakHash.padFirst = 0x1f := rfl
example : LeanVM.Protocol.KeccakHash.padLast = 0x80 := rfl

/-! ## The model (`Model/`) -/

/--
info: structure leanDA.Model.ArgumentSystem (Statement Witness Proof : Type) : Type
number of parameters: 3
fields:
  leanDA.Model.ArgumentSystem.prove : Statement → Witness → OracleComp leanDA.Model.RandomPermutationOracles Proof
  leanDA.Model.ArgumentSystem.verify : Statement → Proof → OracleComp leanDA.Model.RandomPermutationOracles Bool
constructor:
  leanDA.Model.ArgumentSystem.mk {Statement Witness Proof : Type}
    (prove : Statement → Witness → OracleComp leanDA.Model.RandomPermutationOracles Proof)
    (verify : Statement → Proof → OracleComp leanDA.Model.RandomPermutationOracles Bool) :
    leanDA.Model.ArgumentSystem Statement Witness Proof
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ArgumentSystem

/--
info: @[reducible] def leanDA.Model.CodeBindingAdversary : Type → Type → Type → Type → Type :=
fun Position Symbol Commitment Opening =>
  OracleComp leanDA.Model.RandomPermutationOracles (Commitment × List (Position × Symbol × Opening))
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.CodeBindingAdversary

/--
info: def leanDA.Model.codeBindingGame : {Message Position Symbol Commitment State Opening : Type} →
  leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening →
    leanDA.Model.CodeBindingAdversary Position Symbol Commitment Opening →
      OracleComp leanDA.Model.RandomPermutationOracles (Bool × List (Position × Symbol) × ℕ) :=
fun {Message Position Symbol Commitment State Opening} scheme adversary => do
  let __x ← leanDA.Model.withQueryCost leanDA.Model.permutationCallCost adversary
  match __x with
    | ((commitment, openings), calls) => do
      let verdicts ←
        List.mapM
            (fun x =>
              match x with
              | (position, symbol, opening) => scheme.verify commitment position symbol opening)
            openings
      pure
          (verdicts.all id,
            List.map
              (fun x =>
                match x with
                | (position, symbol, snd) => (position, symbol))
              openings,
            calls)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.codeBindingGame

/--
info: def leanDA.Model.codeBindingAdvantage : {Message Position Symbol Commitment State Opening : Type} →
  leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening →
    leanDA.Model.CodeBindingAdversary Position Symbol Commitment Opening → ℕ → ENNReal :=
fun {Message Position Symbol Commitment State Opening} scheme adversary q =>
  Pr{let z ← leanDA.Model.runWithRandomPermutation (leanDA.Model.codeBindingGame scheme adversary)}[match z with
    | (accepted, symbols, adversaryCalls) => accepted = true ∧ ¬scheme.code.Consistent symbols ∧ adversaryCalls ≤ q]
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.codeBindingAdvantage

/--
info: def leanDA.Model.CodeBinding : {Message Position Symbol Commitment State Opening : Type} →
  leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening → (ℕ → ENNReal) → Prop :=
fun {Message Position Symbol Commitment State Opening} scheme bound =>
  ∀ (q : ℕ) (adversary : leanDA.Model.CodeBindingAdversary Position Symbol Commitment Opening),
    leanDA.Model.codeBindingAdvantage scheme adversary q ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.CodeBinding

/--
info: def leanDA.Model.collisionGame : {α β : Type} →
  [DecidableEq α] →
    [DecidableEq β] →
      (α → OracleComp leanDA.Model.RandomPermutationOracles β) →
        OracleComp leanDA.Model.RandomPermutationOracles (α × α) →
          OracleComp leanDA.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {α β} [DecidableEq α] [DecidableEq β] hash adversary => do
  let __x ←
    leanDA.Model.withQueryCost leanDA.Model.permutationCallCost do
        let __x ← adversary
        match __x with
          | (x, x') => do
            let y ← hash x
            let y' ← hash x'
            pure (x, x', y, y')
  match __x with
    | ((x, x', y, y'), calls) => pure (decide (x ≠ x') && decide (y = y'), calls)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.collisionGame

/--
info: def leanDA.Model.collisionAdvantage : {α β : Type} → (α → β) → ProbComp (α × α) → ENNReal :=
fun {α β} hash adversary =>
  Pr{let z ← adversary}[match z with
    | (x, x') => x ≠ x' ∧ hash x = hash x']
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.collisionAdvantage

/--
info: def leanDA.Model.CollisionResistant : {α β : Type} →
  [DecidableEq α] → [DecidableEq β] → (α → OracleComp leanDA.Model.RandomPermutationOracles β) → (ℕ → ENNReal) → Prop :=
fun {α β} [DecidableEq α] [DecidableEq β] hash bound =>
  ∀ (q : ℕ) (adversary : OracleComp leanDA.Model.RandomPermutationOracles (α × α)),
    Pr{let z ← leanDA.Model.runWithRandomPermutation (leanDA.Model.collisionGame hash adversary)}[match z with
        | (won, calls) => won = true ∧ calls ≤ q] ≤
      bound q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.CollisionResistant

/--
info: @[reducible] def leanDA.Model.CompletenessAdversary : Type → Type → Type :=
fun Statement Witness => OracleComp leanDA.Model.RandomPermutationOracles (Statement × Witness)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.CompletenessAdversary

/--
info: def leanDA.Model.completenessGame : {Statement Witness Proof : Type} →
  leanDA.Model.ArgumentSystem Statement Witness Proof →
    (Statement → Witness → Bool) →
      leanDA.Model.CompletenessAdversary Statement Witness →
        OracleComp leanDA.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {Statement Witness Proof} argumentSystem relation adversary => do
  let __x ← leanDA.Model.withQueryCost leanDA.Model.permutationCallCost adversary
  match __x with
    | ((statement, witness), calls) =>
      if relation statement witness = true then do
        let proof ← argumentSystem.prove statement witness
        let accepted ← argumentSystem.verify statement proof
        pure (!accepted, calls)
      else pure (false, calls)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.completenessGame

/--
info: def leanDA.Model.ArgumentSystem.Complete : {Statement Witness Proof : Type} →
  leanDA.Model.ArgumentSystem Statement Witness Proof → (Statement → Witness → Bool) → (ℕ → ENNReal) → Prop :=
fun {Statement Witness Proof} argumentSystem relation failure =>
  ∀ (q : ℕ) (adversary : leanDA.Model.CompletenessAdversary Statement Witness),
    Pr{let z ←
            leanDA.Model.runWithRandomPermutation
                (leanDA.Model.completenessGame argumentSystem relation adversary)}[match z with
        | (rejected, adversaryCalls) => rejected = true ∧ adversaryCalls ≤ q] ≤
      failure q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ArgumentSystem.Complete

/--
info: @[reducible] def leanDA.Model.CorrectnessAdversary : Type → Type → Type :=
fun Message Position => OracleComp leanDA.Model.RandomPermutationOracles (Message × Position)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.CorrectnessAdversary

/--
info: def leanDA.Model.correctnessGame : {Message Position Symbol Commitment State Opening : Type} →
  leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening →
    leanDA.Model.CorrectnessAdversary Message Position → OracleComp leanDA.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {Message Position Symbol Commitment State Opening} scheme adversary => do
  let __x ← leanDA.Model.withQueryCost leanDA.Model.permutationCallCost adversary
  match __x with
    | ((message, position), calls) => do
      let __x ← scheme.commit message
      match __x with
        | (commitment, state) => do
          let opening ← scheme.openAt state position
          let accepted ← scheme.verify commitment position (scheme.code.encode message position) opening
          pure (accepted, calls)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.correctnessGame

/--
info: def leanDA.Model.Correct : {Message Position Symbol Commitment State Opening : Type} →
  leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening → (ℕ → ENNReal) → Prop :=
fun {Message Position Symbol Commitment State Opening} scheme failure =>
  ∀ (q : ℕ) (adversary : leanDA.Model.CorrectnessAdversary Message Position),
    Pr{let z ← leanDA.Model.runWithRandomPermutation (leanDA.Model.correctnessGame scheme adversary)}[match z with
        | (accepted, adversaryCalls) => accepted = false ∧ adversaryCalls ≤ q] ≤
      failure q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Correct

/--
info: def leanDA.Model.withQueryCost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → (ι → ℕ) → OracleComp spec α → OracleComp spec (α × ℕ) :=
fun {ι} {spec} {α} cost oa =>
  OracleComp.construct (fun a => pure (a, 0))
    (fun t x next => do
      let u ← liftM (OracleSpec.query t)
      let r ← next u
      pure (r.1, cost t + r.2))
    oa
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.withQueryCost

/--
info: structure leanDA.Model.ErasureCode (Message Position Symbol : Type) : Type
number of parameters: 3
fields:
  leanDA.Model.ErasureCode.encode : Message → Position → Symbol
constructor:
  leanDA.Model.ErasureCode.mk {Message Position Symbol : Type} (encode : Message → Position → Symbol) :
    leanDA.Model.ErasureCode Message Position Symbol
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ErasureCode

/--
info: def leanDA.Model.ErasureCode.IsCodeword : {Message Position Symbol : Type} →
  leanDA.Model.ErasureCode Message Position Symbol → (Position → Symbol) → Prop :=
fun {Message Position Symbol} code word => ∃ message, code.encode message = word
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ErasureCode.IsCodeword

/--
info: def leanDA.Model.ErasureCode.Consistent : {Message Position Symbol : Type} →
  leanDA.Model.ErasureCode Message Position Symbol → List (Position × Symbol) → Prop :=
fun {Message Position Symbol} code symbols => ∃ message, ∀ entry ∈ symbols, code.encode message entry.1 = entry.2
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ErasureCode.Consistent

/--
info: def leanDA.Model.ErasureCode.RecoversFrom : {Message Position Symbol : Type} →
  leanDA.Model.ErasureCode Message Position Symbol → ℕ → Prop :=
fun {Message Position Symbol} code t =>
  ∀ (message message' : Message) (positions : Finset Position),
    t ≤ positions.card →
      (∀ position ∈ positions, code.encode message position = code.encode message' position) → message = message'
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ErasureCode.RecoversFrom

/--
info: structure leanDA.Model.ErasureCodeCommitment (Message Position Symbol Commitment State Opening : Type) : Type
number of parameters: 6
fields:
  leanDA.Model.ErasureCodeCommitment.code : leanDA.Model.ErasureCode Message Position Symbol
  leanDA.Model.ErasureCodeCommitment.commit : Message →
      OracleComp leanDA.Model.RandomPermutationOracles (Commitment × State)
  leanDA.Model.ErasureCodeCommitment.openAt : State →
      Position → OracleComp leanDA.Model.RandomPermutationOracles Opening
  leanDA.Model.ErasureCodeCommitment.verify : Commitment →
      Position → Symbol → Opening → OracleComp leanDA.Model.RandomPermutationOracles Bool
constructor:
  leanDA.Model.ErasureCodeCommitment.mk {Message Position Symbol Commitment State Opening : Type}
    (code : leanDA.Model.ErasureCode Message Position Symbol)
    (commit : Message → OracleComp leanDA.Model.RandomPermutationOracles (Commitment × State))
    (openAt : State → Position → OracleComp leanDA.Model.RandomPermutationOracles Opening)
    (verify : Commitment → Position → Symbol → Opening → OracleComp leanDA.Model.RandomPermutationOracles Bool) :
    leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.ErasureCodeCommitment

/--
info: @[reducible] def leanDA.Model.PermutationLog : Type :=
List (leanDA.Model.PermutationQuery leanDA.Model.KeccakState × leanDA.Model.KeccakState)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.PermutationLog

/--
info: def leanDA.Model.loggedPermutationOracles : QueryImpl leanDA.Model.RandomPermutationOracles
  (StateT leanDA.Model.PermutationLog (OracleComp leanDA.Model.RandomPermutationOracles)) :=
fun x =>
  match x with
  | Sum.inl n => liftM (OracleSpec.query (Sum.inl n))
  | Sum.inr query => do
    let answer ← liftM (OracleSpec.query (Sum.inr query))
    modify fun x => x ++ [(query, answer)]
    pure answer
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.loggedPermutationOracles

/--
info: @[reducible] def leanDA.Model.StraightLineExtractor : Type → Type → Type → Type :=
fun Statement Witness Proof => Statement → Proof → leanDA.Model.PermutationLog → Witness
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.StraightLineExtractor

/--
info: @[reducible] def leanDA.Model.KnowledgeSoundnessAdversary : Type → Type → Type :=
fun Statement Proof => OracleComp leanDA.Model.RandomPermutationOracles (Statement × Proof)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.KnowledgeSoundnessAdversary

/--
info: def leanDA.Model.knowledgeSoundnessGame : {Statement Witness Proof : Type} →
  leanDA.Model.ArgumentSystem Statement Witness Proof →
    (Statement → Witness → Bool) →
      leanDA.Model.StraightLineExtractor Statement Witness Proof →
        leanDA.Model.KnowledgeSoundnessAdversary Statement Proof →
          OracleComp leanDA.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {Statement Witness Proof} argumentSystem relation extractor adversary => do
  let __x ← (simulateQ leanDA.Model.loggedPermutationOracles adversary).run []
  match __x with
    | ((statement, proof), log) => do
      let accepted ← argumentSystem.verify statement proof
      have witness : Witness := extractor statement proof log
      pure (accepted && !relation statement witness, List.length log)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.knowledgeSoundnessGame

/--
info: def leanDA.Model.knowledgeSoundnessAdvantage : {Statement Witness Proof : Type} →
  leanDA.Model.ArgumentSystem Statement Witness Proof →
    (Statement → Witness → Bool) →
      leanDA.Model.StraightLineExtractor Statement Witness Proof →
        leanDA.Model.KnowledgeSoundnessAdversary Statement Proof → ℕ → ENNReal :=
fun {Statement Witness Proof} argumentSystem relation extractor adversary q =>
  Pr{let z ←
        leanDA.Model.runWithRandomPermutation
            (leanDA.Model.knowledgeSoundnessGame argumentSystem relation extractor adversary)}[match z with
    | (won, adversaryCalls) => won = true ∧ adversaryCalls ≤ q]
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.knowledgeSoundnessAdvantage

/--
info: def leanDA.Model.KnowledgeSound : {Statement Witness Proof : Type} →
  leanDA.Model.ArgumentSystem Statement Witness Proof →
    (Statement → Witness → Bool) → leanDA.Model.StraightLineExtractor Statement Witness Proof → (ℕ → ENNReal) → Prop :=
fun {Statement Witness Proof} argumentSystem relation extractor bound =>
  ∀ (q : ℕ) (adversary : leanDA.Model.KnowledgeSoundnessAdversary Statement Proof),
    leanDA.Model.knowledgeSoundnessAdvantage argumentSystem relation extractor adversary q ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.KnowledgeSound

/--
info: @[reducible] def leanDA.Model.PositionBindingAdversary : Type → Type → Type → Type → Type :=
fun Position Symbol Commitment Opening =>
  OracleComp leanDA.Model.RandomPermutationOracles (Commitment × Position × Symbol × Opening × Symbol × Opening)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.PositionBindingAdversary

/--
info: def leanDA.Model.positionBindingGame : {Message Position Symbol Commitment State Opening : Type} →
  [DecidableEq Symbol] →
    leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening →
      leanDA.Model.PositionBindingAdversary Position Symbol Commitment Opening →
        OracleComp leanDA.Model.RandomPermutationOracles (Bool × ℕ) :=
fun {Message Position Symbol Commitment State Opening} [DecidableEq Symbol] scheme adversary => do
  let __x ← leanDA.Model.withQueryCost leanDA.Model.permutationCallCost adversary
  match __x with
    | ((commitment, position, symbol, opening, symbol', opening'), calls) => do
      let accepted ← scheme.verify commitment position symbol opening
      let accepted' ← scheme.verify commitment position symbol' opening'
      pure (decide (symbol ≠ symbol') && accepted && accepted', calls)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.positionBindingGame

/--
info: def leanDA.Model.positionBindingAdvantage : {Message Position Symbol Commitment State Opening : Type} →
  [DecidableEq Symbol] →
    leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening →
      leanDA.Model.PositionBindingAdversary Position Symbol Commitment Opening → ℕ → ENNReal :=
fun {Message Position Symbol Commitment State Opening} [DecidableEq Symbol] scheme adversary q =>
  Pr{let z ← leanDA.Model.runWithRandomPermutation (leanDA.Model.positionBindingGame scheme adversary)}[match z with
    | (won, adversaryCalls) => won = true ∧ adversaryCalls ≤ q]
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.positionBindingAdvantage

/--
info: def leanDA.Model.PositionBinding : {Message Position Symbol Commitment State Opening : Type} →
  [DecidableEq Symbol] →
    leanDA.Model.ErasureCodeCommitment Message Position Symbol Commitment State Opening → (ℕ → ENNReal) → Prop :=
fun {Message Position Symbol Commitment State Opening} [DecidableEq Symbol] scheme bound =>
  ∀ (q : ℕ) (adversary : leanDA.Model.PositionBindingAdversary Position Symbol Commitment Opening),
    leanDA.Model.positionBindingAdvantage scheme adversary q ≤ bound q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.PositionBinding

/--
info: @[reducible] def leanDA.Model.KeccakState : Type :=
Vector UInt64 25
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.KeccakState

/--
info: inductive leanDA.Model.PermutationQuery : Type → Type
number of parameters: 1
constructors:
leanDA.Model.PermutationQuery.forward : {S : Type} → S → leanDA.Model.PermutationQuery S
leanDA.Model.PermutationQuery.inverse : {S : Type} → S → leanDA.Model.PermutationQuery S
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.PermutationQuery

/--
info: @[reducible] def leanDA.Model.permutationOracleSpec : (S : Type) → OracleSpec (leanDA.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.permutationOracleSpec

/--
info: @[reducible] def leanDA.Model.PermutationEdges : Type → Type :=
fun S => List (S × S)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.PermutationEdges

/--
info: def leanDA.Model.forwardLookup : {S : Type} → [DecidableEq S] → leanDA.Model.PermutationEdges S → S → Option S :=
fun {S} [DecidableEq S] x x_1 => List.brecOn (motive := fun x => S → Option S) x leanDA.Model.forwardLookup._f x_1
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.forwardLookup

/--
info: def leanDA.Model.inverseLookup : {S : Type} → [DecidableEq S] → leanDA.Model.PermutationEdges S → S → Option S :=
fun {S} [DecidableEq S] x x_1 => List.brecOn (motive := fun x => S → Option S) x leanDA.Model.inverseLookup._f x_1
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.inverseLookup

/--
info: def leanDA.Model.uniformAvoiding : {S : Type} →
  [DecidableEq S] → [Fintype S] → [SampleableType S] → List S → ProbComp S :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] excludedPoints =>
  if h : ∃ y, y ∉ excludedPoints then Subtype.val <$> ($ᵗ { y // y ∉ excludedPoints }) else $ᵗ S
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.uniformAvoiding

/--
info: def leanDA.Model.lazyRandomPermutation : {S : Type} →
  [DecidableEq S] →
    [Fintype S] →
      [SampleableType S] →
        QueryImpl (leanDA.Model.permutationOracleSpec S) (StateT (leanDA.Model.PermutationEdges S) ProbComp) :=
fun {S} [DecidableEq S] [Fintype S] [SampleableType S] x =>
  match x with
  | leanDA.Model.PermutationQuery.forward x =>
    StateT.mk fun E =>
      match leanDA.Model.forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y => (y, (x, y) :: E)) <$> leanDA.Model.uniformAvoiding (List.map Prod.snd E)
  | leanDA.Model.PermutationQuery.inverse y =>
    StateT.mk fun E =>
      match leanDA.Model.inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x => (x, (x, y) :: E)) <$> leanDA.Model.uniformAvoiding (List.map Prod.fst E)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.lazyRandomPermutation

/--
info: def leanDA.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.QueryCostAtMost

/--
info: @[reducible] def leanDA.Model.RandomPermutationOracles : OracleSpec
  (ℕ ⊕ leanDA.Model.PermutationQuery leanDA.Model.KeccakState) :=
unifSpec + leanDA.Model.permutationOracleSpec leanDA.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.RandomPermutationOracles

/--
info: def leanDA.Model.permutationCallCost : leanDA.Model.RandomPermutationOracles.Domain → ℕ :=
fun x =>
  match x with
  | Sum.inl val => 0
  | Sum.inr val => 1
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.permutationCallCost

/--
info: def leanDA.Model.queryPermutation : leanDA.Model.KeccakState →
  OracleComp leanDA.Model.RandomPermutationOracles leanDA.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanDA.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.queryPermutation

/--
info: def leanDA.Model.lazyRandomPermutationOracles : QueryImpl leanDA.Model.RandomPermutationOracles
  (StateT (leanDA.Model.PermutationEdges leanDA.Model.KeccakState) ProbComp) :=
fun x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr q => leanDA.Model.lazyRandomPermutation q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.lazyRandomPermutationOracles

/--
info: def leanDA.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanDA.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanDA.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.runWithRandomPermutation

/--
info: def leanDA.Model.permutationImpl : Equiv.Perm leanDA.Model.KeccakState →
  QueryImpl leanDA.Model.RandomPermutationOracles ProbComp :=
fun σ x =>
  match x with
  | Sum.inl n => liftM (liftM (OracleSpec.query n))
  | Sum.inr (leanDA.Model.PermutationQuery.forward x) => pure (σ x)
  | Sum.inr (leanDA.Model.PermutationQuery.inverse y) => pure ((Equiv.symm σ) y)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.permutationImpl

/--
info: def leanDA.Model.uniformPermutation : ProbComp (Equiv.Perm leanDA.Model.KeccakState) :=
$ᵗ Equiv.Perm leanDA.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.uniformPermutation

/-! ## The scheme (`Scheme/Spec.lean`, `Scheme/Keccak.lean`) -/

/--
info: def LeanDa.IsCodeword : LeanDa.Row → Prop :=
fun row => ∃ p, row = LeanDa.encodeRow p
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.IsCodeword

/--
info: def LeanDa.IsCodewordBatch : {r : ℕ} → (Fin r → LeanDa.Row) → Prop :=
fun {r} blobs => ∀ (i : Fin r), LeanDa.IsCodeword (blobs i)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.IsCodewordBatch

/--
info: def LeanDa.encodeRow : LeanDa.Payload → LeanDa.Row :=
fun p b => (List.ofFn fun a => LeanVM.Parameters.E.smulK (LeanDa.lagrangeBasis a (LeanDa.point ↑b)) (p a)).sum
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.encodeRow

/--
info: def LeanDa.rowCell : LeanDa.Row → Fin LeanDa.cellsPerRow → LeanDa.Cell :=
fun row j s => row ⟨LeanDa.cellSymbols * ↑j + ↑s, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.rowCell

/--
info: def LeanDa.encodeBlobCommitments : List LeanVM.Protocol.Digest → List UInt8 :=
fun roots =>
  LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat roots.length) ++
    List.flatMap LeanVM.Protocol.KeccakHash.digestBytes roots
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.encodeBlobCommitments

/--
info: def LeanDa.blobCommitmentToVersionedHash : LeanVM.Protocol.Digest → List UInt8 :=
fun commitment => LeanDa.pqVersion :: (LeanVM.Protocol.KeccakHash.digestBytes commitment).tail
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.blobCommitmentToVersionedHash

/--
info: def LeanDa.challengesOfLanes : (numChallenges : ℕ) → List UInt64 → Fin numChallenges → LeanVM.Parameters.E :=
fun numChallenges lanes c =>
  { c0 := { lane := lanes.getD (3 * ↑c) 0 }, c1 := { lane := lanes.getD (3 * ↑c + 1) 0 },
    c2 := { lane := lanes.getD (3 * ↑c + 2) 0 } }
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengesOfLanes

/--
info: def LeanDa.cellLeafWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) → LeanDa.Cell → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π cell => LeanVM.Protocol.KeccakHash.hashWith π (LeanDa.merkleLeafDomain ++ LeanDa.cellBytes cell)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.cellLeafWith

/--
info: def LeanDa.nodeHashWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      LeanVM.Protocol.Digest → LeanVM.Protocol.Digest → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π left right =>
  LeanVM.Protocol.KeccakHash.hashWith π
    (LeanDa.merkleNodeDomain ++ LeanVM.Protocol.KeccakHash.digestBytes left ++
      LeanVM.Protocol.KeccakHash.digestBytes right)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.nodeHashWith

/--
info: def LeanDa.blobRootWith : {m : Type → Type} →
  [Monad m] → (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) → LeanDa.Row → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π row => LeanDa.merkleRootWith π LeanDa.merkleDepth (LeanDa.blobLeafWith π row)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.blobRootWith

/--
info: def LeanDa.openCellWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      LeanDa.Row → Fin LeanDa.cellsPerRow → m LeanDa.CellOpening :=
fun {m} [Monad m] π row col => do
  let p ← LeanDa.merklePathWith π LeanDa.merkleDepth (LeanDa.blobLeafWith π row) ↑col
  pure { path := p }
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.openCellWith

/--
info: def LeanDa.verifyCellWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      LeanVM.Protocol.Digest → Fin LeanDa.cellsPerRow → LeanDa.Cell → LeanDa.CellOpening → m Bool :=
fun {m} [Monad m] π commitment col cell opening =>
  if opening.path.length ≠ LeanDa.merkleDepth then pure false
  else do
    let leaf ← LeanDa.cellLeafWith π cell
    let root ← LeanDa.climbWith π leaf (↑col) opening.path
    pure (decide (root = commitment))
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.verifyCellWith

/--
info: def LeanDa.batchCommitmentWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π roots =>
  LeanVM.Protocol.KeccakHash.hashWith π (LeanDa.blobBatchDomain ++ LeanDa.encodeBlobCommitments roots)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.batchCommitmentWith

/--
info: def LeanDa.challengeSeedWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π roots =>
  LeanVM.Protocol.KeccakHash.hashWith π (LeanDa.challengeDomain ++ LeanDa.encodeBlobCommitments roots)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengeSeedWith

/--
info: def LeanDa.challengesWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      (numChallenges : ℕ) → List LeanVM.Protocol.Digest → m (Fin numChallenges → LeanVM.Parameters.E) :=
fun {m} [Monad m] π numChallenges roots => do
  let lanes ←
    LeanVM.Protocol.KeccakHash.shake256With π (3 * numChallenges)
        (LeanDa.challengeDomain ++ LeanDa.encodeBlobCommitments roots)
  pure (LeanDa.challengesOfLanes numChallenges lanes)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengesWith

/--
info: def LeanDa.publicInputHashWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π roots => do
  let batchCom ← LeanDa.batchCommitmentWith π roots
  let seed ← LeanDa.challengeSeedWith π roots
  LeanVM.Protocol.KeccakHash.hashWith π
      (LeanDa.publicInputDomain ++ LeanVM.Protocol.KeccakHash.digestBytes batchCom ++
        LeanVM.Protocol.KeccakHash.digestBytes seed)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.publicInputHashWith

/--
info: def LeanDa.normalizedSubspacePolynomial : Fin LeanDa.logK → LeanVM.Parameters.K → LeanVM.Parameters.K :=
fun j x => LeanDa.subspacePolynomial j x * (LeanDa.subspacePolynomial j (LeanDa.point (2 ^ ↑j)))⁻¹
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.normalizedSubspacePolynomial

/--
info: def LeanDa.dualCodewordAt : LeanVM.Parameters.E → Fin (2 ^ LeanDa.logM) → LeanVM.Parameters.E :=
fun z b =>
  (List.ofFn fun j =>
      1 + z ^ 2 ^ ↑j * LeanVM.Parameters.ofK (LeanDa.normalizedSubspacePolynomial j (LeanDa.point ↑b))).prod
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.dualCodewordAt

/--
info: def LeanDa.rowMembershipCheck : LeanVM.Parameters.E → LeanDa.Row → Bool :=
fun z row => decide (LeanDa.innerProduct (LeanDa.dualCodewordAt z) row = 0)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.rowMembershipCheck

/--
info: def LeanDa.batchMembershipCheck : {r numChallenges : ℕ} →
  (Fin numChallenges → LeanVM.Parameters.E) → (Fin r → LeanDa.Row) → Bool :=
fun {r numChallenges} challenges blobs =>
  decide (∀ (i : Fin r) (c : Fin numChallenges), LeanDa.rowMembershipCheck (challenges c) (blobs i) = true)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.batchMembershipCheck

/--
info: def LeanDa.relationWithRoots : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      ℕ → {r : ℕ} → (Fin r → LeanVM.Protocol.Digest) → (Fin r → LeanDa.Row) → m (Bool × List LeanVM.Protocol.Digest) :=
fun {m} [Monad m] π numChallenges {r} roots blobs => do
  let expectedBatch ← LeanDa.batchCommitmentWith π (List.ofFn roots)
  let challenges ← LeanDa.challengesWith π numChallenges (List.ofFn roots)
  let actualRoots ← LeanDa.mapFinM fun i => LeanDa.blobRootWith π (blobs i)
  let actualBatch ← LeanDa.batchCommitmentWith π actualRoots
  pure (decide (actualBatch = expectedBatch) && LeanDa.batchMembershipCheck challenges blobs, actualRoots)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.relationWithRoots

/--
info: def LeanDa.relationWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      ℕ → {r : ℕ} → (Fin r → LeanVM.Protocol.Digest) → (Fin r → LeanDa.Row) → m Bool :=
fun {m} [Monad m] π numChallenges {r} roots blobs => do
  let res ← LeanDa.relationWithRoots π numChallenges roots blobs
  pure res.1
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.relationWith

/--
info: @[reducible] def LeanDa.Statement : ℕ → Type :=
fun numChallenges => LeanVM.Protocol.Digest × (Fin numChallenges → LeanVM.Parameters.E)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.Statement

/--
info: def LeanDa.blobRoots : {r : ℕ} → (Fin r → LeanDa.Row) → Fin r → LeanVM.Protocol.Digest :=
fun {r} blobs i => LeanDa.blobRoot LeanVM.Semantics.keccakF1600 (blobs i)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.blobRoots

/--
info: def LeanDa.relation : {r numChallenges : ℕ} → LeanDa.Statement numChallenges → (Fin r → LeanDa.Row) → Bool :=
fun {r numChallenges} statement blobs =>
  decide (LeanDa.batchCommitmentKeccak (List.ofFn (LeanDa.blobRoots blobs)) = statement.1) &&
    LeanDa.batchMembershipCheck statement.2 blobs
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.relation

/--
info: def LeanDa.statementOf : (numChallenges : ℕ) →
  {r : ℕ} →
    (Fin r → LeanVM.Protocol.Digest) →
      OracleComp leanDA.Model.RandomPermutationOracles (LeanDa.Statement numChallenges) :=
fun numChallenges {r} roots => do
  let challenges ← LeanDa.challengesWith leanDA.Model.queryPermutation numChallenges (List.ofFn roots)
  pure (LeanDa.batchCommitmentKeccak (List.ofFn roots), challenges)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.statementOf

/--
info: def LeanDa.code : (r : ℕ) →
  leanDA.Model.ErasureCode (Fin r → LeanDa.Payload) (Fin r × Fin LeanDa.cellsPerRow) LeanDa.Cell :=
fun r => { encode := fun payloads position => LeanDa.rowCell (LeanDa.encodeRow (payloads position.1)) position.2 }
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.code

/--
info: def LeanDa.scheme : (r numChallenges : ℕ) →
  {Proof : Type} →
    leanDA.Model.ArgumentSystem (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof →
      leanDA.Model.ErasureCodeCommitment (Fin r → LeanDa.Payload) (Fin r × Fin LeanDa.cellsPerRow) LeanDa.Cell
        ((Fin r → LeanVM.Protocol.Digest) × Proof) (Fin r → LeanDa.Row) LeanDa.CellOpening :=
fun r numChallenges {Proof} argumentSystem =>
  { code := LeanDa.code r,
    commit := fun payloads =>
      have blobs := fun i => LeanDa.encodeRow (payloads i);
      have roots := LeanDa.blobRoots blobs;
      do
      let statement ← LeanDa.statementOf numChallenges roots
      let proof ← argumentSystem.prove statement blobs
      pure ((roots, proof), blobs),
    openAt := fun blobs position => pure (LeanDa.openCell LeanVM.Semantics.keccakF1600 (blobs position.1) position.2),
    verify := fun commitment position cell opening => do
      let statement ← LeanDa.statementOf numChallenges commitment.1
      let accepted ← argumentSystem.verify statement commitment.2
      pure (accepted && LeanDa.verifyCellKeccak (commitment.1 position.1) position.2 cell opening) }
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.scheme

/--
info: def LeanVM.Protocol.KeccakHash.padBlock : List UInt8 → List UInt8 :=
fun remainingBytes =>
  ((remainingBytes ++ List.replicate (LeanVM.Protocol.KeccakHash.rate - remainingBytes.length) 0).modify
        remainingBytes.length fun x => x ^^^ LeanVM.Protocol.KeccakHash.padFirst).modify
    (LeanVM.Protocol.KeccakHash.rate - 1) fun x => x ^^^ LeanVM.Protocol.KeccakHash.padLast
-/
#guard_msgs (whitespace := lax) in
#print LeanVM.Protocol.KeccakHash.padBlock

/--
info: def LeanVM.Protocol.KeccakHash.absorbWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      ℕ → LeanVM.Semantics.KeccakState → List UInt8 → m LeanVM.Semantics.KeccakState :=
fun {m} [Monad m] π x x_1 x_2 =>
  Nat.brecOn (motive := fun x => LeanVM.Semantics.KeccakState → List UInt8 → m LeanVM.Semantics.KeccakState) x
    (LeanVM.Protocol.KeccakHash.absorbWith._f π) x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print LeanVM.Protocol.KeccakHash.absorbWith

/--
info: def LeanVM.Protocol.KeccakHash.squeezeWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      ℕ → LeanVM.Semantics.KeccakState → m (List UInt64) :=
fun {m} [Monad m] π x x_1 =>
  Nat.brecOn (motive := fun x => LeanVM.Semantics.KeccakState → m (List UInt64)) x
    (LeanVM.Protocol.KeccakHash.squeezeWith._f π) x_1
-/
#guard_msgs (whitespace := lax) in
#print LeanVM.Protocol.KeccakHash.squeezeWith

/--
info: def LeanVM.Protocol.KeccakHash.hashWith : {m : Type → Type} →
  [Monad m] → (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) → List UInt8 → m LeanVM.Protocol.Digest :=
fun {m} [Monad m] π data => do
  let state ←
    LeanVM.Protocol.KeccakHash.absorbWith π (data.length / LeanVM.Protocol.KeccakHash.rate) (Vector.replicate 25 0) data
  pure
      #v[LeanVM.Semantics.Keccak.lane state 0, LeanVM.Semantics.Keccak.lane state 1,
        LeanVM.Semantics.Keccak.lane state 2, LeanVM.Semantics.Keccak.lane state 3,
        LeanVM.Semantics.Keccak.lane state 4]
-/
#guard_msgs (whitespace := lax) in
#print LeanVM.Protocol.KeccakHash.hashWith

/--
info: def LeanVM.Protocol.KeccakHash.hashKeccak : List UInt8 → LeanVM.Protocol.Digest :=
fun data => (LeanVM.Protocol.KeccakHash.hashWith (fun s => pure (LeanVM.Semantics.keccakF1600 s)) data).run
-/
#guard_msgs (whitespace := lax) in
#print LeanVM.Protocol.KeccakHash.hashKeccak

/-! ## The reductions named by the headline theorems (`Reductions/`) -/

/--
info: def LeanDa.positionBindingReduction : {r : ℕ} →
  {Proof : Type} →
    leanDA.Model.PositionBindingAdversary (Fin r × Fin LeanDa.cellsPerRow) LeanDa.Cell
        ((Fin r → LeanVM.Protocol.Digest) × Proof) LeanDa.CellOpening →
      ProbComp (List UInt8 × List UInt8) :=
fun {r} {Proof} adversary => do
  let __x ← leanDA.Model.runWithRandomPermutation adversary
  match __x with
    | (fst, position, cell, opening, cell', opening') =>
      pure (LeanDa.merkleCollision (↑position.2) cell opening cell' opening')
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.positionBindingReduction

/--
info: @[reducible] def LeanDa.SchemeCodeBindingAdversary : ℕ → Type → Type :=
fun r Proof =>
  leanDA.Model.CodeBindingAdversary (Fin r × Fin LeanDa.cellsPerRow) LeanDa.Cell
    ((Fin r → LeanVM.Protocol.Digest) × Proof) LeanDa.CellOpening
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.SchemeCodeBindingAdversary

/--
info: def LeanDa.challengeCalls : ℕ → ℕ → ℕ :=
fun numChallenges r => (12 + 40 * r) / 136 + 1 + (3 * numChallenges - 1) / 17
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengeCalls

/--
info: def LeanDa.knowledgeReduction : {r : ℕ} →
  (numChallenges : ℕ) →
    {Proof : Type} →
      LeanDa.SchemeCodeBindingAdversary r Proof →
        OracleComp leanDA.Model.RandomPermutationOracles (LeanDa.Statement numChallenges × Proof) :=
fun {r} numChallenges {Proof} adversary => (fun z => (z.2, z.1.1.2)) <$> LeanDa.withStatement numChallenges adversary
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.knowledgeReduction

/--
info: def LeanDa.batchCollisionReduction : {r : ℕ} →
  (numChallenges : ℕ) →
    {Proof : Type} →
      LeanDa.SchemeCodeBindingAdversary r Proof →
        leanDA.Model.StraightLineExtractor (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof →
          ProbComp (List UInt8 × List UInt8) :=
fun {r} numChallenges {Proof} adversary extractor => do
  let __x ← leanDA.Model.runWithRandomPermutation (LeanDa.extractionRun numChallenges adversary extractor)
  match __x with
    | ((output, snd), blobs, snd_1) =>
      pure (LeanDa.batchInput (List.ofFn (LeanDa.blobRoots blobs)), LeanDa.batchInput (List.ofFn output.1.1))
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.batchCollisionReduction

/--
info: def LeanDa.cellCollisionReduction : {r : ℕ} →
  (numChallenges : ℕ) →
    {Proof : Type} →
      LeanDa.SchemeCodeBindingAdversary r Proof →
        leanDA.Model.StraightLineExtractor (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof →
          ProbComp (List UInt8 × List UInt8) :=
fun {r} numChallenges {Proof} adversary extractor => do
  let __x ← leanDA.Model.runWithRandomPermutation (LeanDa.extractionRun numChallenges adversary extractor)
  match __x with
    | ((output, snd), blobs, snd_1) =>
      match LeanDa.firstForeignCell blobs output.2 with
      | some (position, cell, opening) =>
        pure
          (LeanDa.merkleCollision (↑position.2) cell opening (LeanDa.rowCell (blobs position.1) position.2)
            (LeanDa.openCell LeanVM.Semantics.keccakF1600 (blobs position.1) position.2))
      | none => pure ([], [])
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.cellCollisionReduction

/--
info: def LeanDa.Membership.membershipCollisionReduction : {r numChallenges : ℕ} →
  {Proof : Type} →
    LeanDa.SchemeCodeBindingAdversary r Proof →
      leanDA.Model.StraightLineExtractor (LeanDa.Statement numChallenges) (Fin r → LeanDa.Row) Proof →
        ℕ → ProbComp (List UInt8 × List UInt8) :=
fun {r numChallenges} {Proof} adversary extractor q =>
  (fun vv => LeanDa.Membership.blobsCollision vv.1 vv.2) <$>
    LeanDa.CommittedSoundness.forkCollisionReduction (LeanDa.Membership.codewords r) LeanDa.Membership.blobsInput
      (LeanDa.Membership.batchChecker r numChallenges) (LeanDa.Membership.csAdversary adversary extractor q)
      (q + LeanDa.challengeCalls numChallenges r)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.Membership.membershipCollisionReduction
