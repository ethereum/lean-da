import leanDA

/-!
A check, not an assumption: this file adds no axiom and no declaration. It fails to build if a headline
theorem (`Statements/`), a definition of the model (`Model/`) or a parameter of the scheme (`Scheme/Spec.lean`)
is not the one written here.
-/

/-! ## The headline theorems -/

/--
info: leanDA.completeness : leanDA.Model.Complete
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.completeness

/--
info: leanDA.encodeRow_systematic : ∀ (p : LeanDa.Payload) (a : Fin (2 ^ LeanDa.logK)) (h : ↑a < 2 ^ LeanDa.logM),
  LeanDa.encodeRow p ⟨↑a, h⟩ = p a
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.encodeRow_systematic

/--
info: leanDA.encodeRow_unique_of_symbols : ∀ (p₁ p₂ : LeanDa.Payload) (S : Finset (Fin (2 ^ LeanDa.logM))),
  2 ^ LeanDa.logK ≤ S.card → (∀ b ∈ S, LeanDa.encodeRow p₁ b = LeanDa.encodeRow p₂ b) → p₁ = p₂
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.encodeRow_unique_of_symbols

/--
info: leanDA.encodeRow_unique_of_cells : ∀ (p₁ p₂ : LeanDa.Payload) (C : Finset (Fin LeanDa.cellsPerRow)),
  64 ≤ C.card → (∀ j ∈ C, LeanDa.rowCell (LeanDa.encodeRow p₁) j = LeanDa.rowCell (LeanDa.encodeRow p₂) j) → p₁ = p₂
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.encodeRow_unique_of_cells

/--
info: leanDA.positionBinding : leanDA.Model.PositionBinding fun Q => ↑Q ^ 2 * 2⁻¹ ^ 255
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.positionBinding

/--
info: leanDA.membershipSoundness : leanDA.Model.MembershipSound fun r Q =>
  (↑Q + 1) * 2⁻¹ ^ 230 + (↑r + 4) * (↑Q + ↑(leanDA.Model.relationCalls r)) ^ 2 * 2⁻¹ ^ 256
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.membershipSoundness

/--
info: leanDA.qrpmPositionBinding : ∀ (P q : ℕ),
  leanDA.Model.Quantum.PositionBinding P q
    (have T := 24 * P * q + 138;
    leanDA.Model.Quantum.qrpmBound T T 46)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.qrpmPositionBinding

/--
info: leanDA.qrpmMembershipSoundness : ∀ (r P q : ℕ),
  leanDA.Model.Quantum.MembershipSound r P q
    (have l := leanDA.Model.relationCalls r;
    have T := 24 * P * q + 3 * l;
    leanDA.Model.Quantum.qrpmBound T ((r + 3) * T + (2 ^ 13 - 1) ^ 2) l)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.qrpmMembershipSoundness

/--
info: leanDA.qrpmPositionBinding64 : ∀ (P q : ℕ), P * q ≤ 2 ^ 55 → leanDA.Model.Quantum.PositionBinding P q (1 / 2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.qrpmPositionBinding64

/--
info: leanDA.qrpmMembershipSoundness64 : ∀ (r P q : ℕ),
  r ≤ 128 → P * q ≤ 2 ^ 55 → leanDA.Model.Quantum.MembershipSound r P q (1 / 2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.qrpmMembershipSoundness64

/--
info: leanDA.fixedCosts : leanDA.Model.CostsAtMost 23 2175 (fun r => (32 * r + 12) / 136 + 1)
  (fun r => (32 * r + 12) / 136 + 1) leanDA.Model.relationCalls
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.fixedCosts

/--
info: @leanDA.randomPermutationModelEquiv : ∀ {α : Type}
  (game : OracleComp leanDA.Model.RandomPermutationOracles α),
  leanDA.Model.runWithRandomPermutation game =ᵈ do
    let σ ← leanDA.Model.uniformPermutation
    simulateQ (leanDA.Model.permutationImpl σ) game
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.randomPermutationModelEquiv

/--
info: @leanDA.randomPermutationModelEquiv_prEvent : ∀ {α : Type}
  (game : OracleComp leanDA.Model.RandomPermutationOracles α) (p : α → Prop),
  Pr{let x ← leanDA.Model.runWithRandomPermutation game}[p x] =
    Pr{let x ←
          do
            let σ ← leanDA.Model.uniformPermutation
            simulateQ (leanDA.Model.permutationImpl σ) game}[p x]
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.randomPermutationModelEquiv_prEvent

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


/-! ## The model

The random permutation model (`Model/RandomPermutationModel.lean`), the erasure code commitment games
(`Model/ErasureCodeCommitment.lean`), and the honest-party cost model (`Model/Costs.lean`). -/

/--
info: @[reducible] def leanDA.Model.KeccakState : Type :=
LeanVM.Semantics.KeccakState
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
info: def leanDA.Model.QueryCostAtMost : {ι : Type} →
  {spec : OracleSpec ι} → {α : Type} → OracleComp spec α → (ι → ℕ) → ℕ → Prop :=
fun {ι} {spec} {α} oa cost Q => oa.IsQueryBound Q (fun t b => cost t ≤ b) fun t b => b - cost t
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.QueryCostAtMost

/--
info: def leanDA.Model.runWithRandomPermutation : {α : Type} →
  OracleComp leanDA.Model.RandomPermutationOracles α → ProbComp α :=
fun {α} game => (simulateQ leanDA.Model.lazyRandomPermutationOracles game).run' []
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.runWithRandomPermutation

/--
info: @[reducible] def leanDA.Model.permutationOracleSpec : (S : Type) → OracleSpec (leanDA.Model.PermutationQuery S) :=
fun S => OracleSpec.ofFn fun x => S
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.permutationOracleSpec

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
info: def leanDA.Model.queryPermutation : leanDA.Model.KeccakState →
  OracleComp leanDA.Model.RandomPermutationOracles leanDA.Model.KeccakState :=
fun x => liftM (OracleSpec.query (Sum.inr (leanDA.Model.PermutationQuery.forward x)))
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.queryPermutation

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

/--
info: def LeanDa.IsCodewordBatch : {r : ℕ} → (Fin r → LeanDa.Row) → Prop :=
fun {r} blobs => ∀ (i : Fin r), LeanDa.IsCodeword (blobs i)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.IsCodewordBatch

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
info: structure leanDA.Model.CostsAtMost (verifyCellCalls blobRootCalls : ℕ) (batchCalls challengeCalls relCalls : ℕ → ℕ) :
  Prop
number of parameters: 5
fields:
  leanDA.Model.CostsAtMost.verifyCell : ∀ (commitment : LeanVM.Protocol.Digest256) (col : Fin LeanDa.cellsPerRow)
      (cell : LeanDa.Cell) (opening : LeanDa.CellOpening),
      Pr{let out ←
              leanDA.Model.runWithRandomPermutation
                  (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                    (LeanDa.verifyCellWith leanDA.Model.queryPermutation commitment col cell
                      opening))}[verifyCellCalls < out.2] =
        0
  leanDA.Model.CostsAtMost.blobRoot : ∀ (row : LeanDa.Row),
      Pr{let out ←
              leanDA.Model.runWithRandomPermutation
                  (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                    (LeanDa.blobRootWith leanDA.Model.queryPermutation row))}[blobRootCalls < out.2] =
        0
  leanDA.Model.CostsAtMost.batchCommitment : ∀ (roots : List LeanVM.Protocol.Digest256),
      Pr{let out ←
              leanDA.Model.runWithRandomPermutation
                  (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                    (LeanDa.batchCommitmentWith leanDA.Model.queryPermutation
                      roots))}[batchCalls roots.length < out.2] =
        0
  leanDA.Model.CostsAtMost.challenges : ∀ (roots : List LeanVM.Protocol.Digest256),
      Pr{let out ←
              leanDA.Model.runWithRandomPermutation
                  (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                    (LeanDa.challengesWith leanDA.Model.queryPermutation roots))}[challengeCalls roots.length < out.2] =
        0
  leanDA.Model.CostsAtMost.relation : ∀ (r : ℕ) (roots : Fin r → LeanVM.Protocol.Digest256)
      (blobs : Fin r → LeanDa.Row),
      Pr{let out ←
              leanDA.Model.runWithRandomPermutation
                  (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                    (LeanDa.relationWith leanDA.Model.queryPermutation roots blobs))}[relCalls r < out.2] =
        0
constructor:
  leanDA.Model.CostsAtMost.mk {verifyCellCalls blobRootCalls : ℕ} {batchCalls challengeCalls relCalls : ℕ → ℕ}
    (verifyCell :
      ∀ (commitment : LeanVM.Protocol.Digest256) (col : Fin LeanDa.cellsPerRow) (cell : LeanDa.Cell)
        (opening : LeanDa.CellOpening),
        Pr{let out ←
                leanDA.Model.runWithRandomPermutation
                    (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                      (LeanDa.verifyCellWith leanDA.Model.queryPermutation commitment col cell
                        opening))}[verifyCellCalls < out.2] =
          0)
    (blobRoot :
      ∀ (row : LeanDa.Row),
        Pr{let out ←
                leanDA.Model.runWithRandomPermutation
                    (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                      (LeanDa.blobRootWith leanDA.Model.queryPermutation row))}[blobRootCalls < out.2] =
          0)
    (batchCommitment :
      ∀ (roots : List LeanVM.Protocol.Digest256),
        Pr{let out ←
                leanDA.Model.runWithRandomPermutation
                    (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                      (LeanDa.batchCommitmentWith leanDA.Model.queryPermutation
                        roots))}[batchCalls roots.length < out.2] =
          0)
    (challenges :
      ∀ (roots : List LeanVM.Protocol.Digest256),
        Pr{let out ←
                leanDA.Model.runWithRandomPermutation
                    (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                      (LeanDa.challengesWith leanDA.Model.queryPermutation
                        roots))}[challengeCalls roots.length < out.2] =
          0)
    (relation :
      ∀ (r : ℕ) (roots : Fin r → LeanVM.Protocol.Digest256) (blobs : Fin r → LeanDa.Row),
        Pr{let out ←
                leanDA.Model.runWithRandomPermutation
                    (leanDA.Model.withQueryCost leanDA.Model.permutationCallCost
                      (LeanDa.relationWith leanDA.Model.queryPermutation roots blobs))}[relCalls r < out.2] =
          0) :
    leanDA.Model.CostsAtMost verifyCellCalls blobRootCalls batchCalls challengeCalls relCalls
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.CostsAtMost

/--
info: def leanDA.Model.relationCalls : ℕ → ℕ :=
fun r => 2175 * r + 3 * ((32 * r + 12) / 136 + 1)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.relationCalls

/--
info: def leanDA.Model.positionBindingGame : leanDA.Model.PositionBindingAdversary →
  OracleComp leanDA.Model.RandomPermutationOracles Bool :=
fun adversary => do
  let __x ← adversary
  match __x with
    | (commitment, col, cell, opening, cell', opening') => do
      let b ← LeanDa.verifyCellWith leanDA.Model.queryPermutation commitment col cell opening
      let b' ← LeanDa.verifyCellWith leanDA.Model.queryPermutation commitment col cell' opening'
      pure (decide (cell ≠ cell') && b && b')
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.positionBindingGame

/--
info: def leanDA.Model.membershipGame : (r : ℕ) →
  leanDA.Model.MembershipAdversary r → OracleComp leanDA.Model.RandomPermutationOracles (Bool × (Fin r → LeanDa.Row)) :=
fun r adversary => do
  let __x ← adversary
  match __x with
    | (roots, blobs) => do
      let accepted ← LeanDa.relationWith leanDA.Model.queryPermutation roots blobs
      pure (accepted, blobs)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.membershipGame

/--
info: def leanDA.Model.Complete : Prop :=
∀ (π : leanDA.Model.KeccakState → leanDA.Model.KeccakState),
  (∀ (row : LeanDa.Row) (col : Fin LeanDa.cellsPerRow),
      (LeanDa.verifyCellWith (fun x => pure (π x)) (LeanDa.blobRoot π row) col (LeanDa.rowCell row col)
            (LeanDa.openCell π row col)).run =
        true) ∧
    ∀ (r : ℕ) (messages : Fin r → LeanDa.Payload),
      (LeanDa.relationWith (fun x => pure (π x)) (fun i => LeanDa.blobRoot π (LeanDa.encodeRow (messages i))) fun i =>
            LeanDa.encodeRow (messages i)).run =
        true
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Complete

/--
info: def leanDA.Model.PositionBinding : (ℕ → ENNReal) → Prop :=
fun bound =>
  ∀ (adversary : leanDA.Model.PositionBindingAdversary) (Q : ℕ),
    leanDA.Model.QueryCostAtMost (leanDA.Model.positionBindingGame adversary) leanDA.Model.permutationCallCost Q →
      Pr{let b ← leanDA.Model.runWithRandomPermutation (leanDA.Model.positionBindingGame adversary)}[b = true] ≤ bound Q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.PositionBinding

/--
info: def leanDA.Model.MembershipSound : (ℕ → ℕ → ENNReal) → Prop :=
fun bound =>
  ∀ (r : ℕ) (adversary : leanDA.Model.MembershipAdversary r) (Q : ℕ),
    leanDA.Model.QueryCostAtMost adversary leanDA.Model.permutationCallCost Q →
      Pr{let out ←
              leanDA.Model.runWithRandomPermutation
                (leanDA.Model.membershipGame r adversary)}[out.1 = true ∧ ¬LeanDa.IsCodewordBatch out.2] ≤
        bound r Q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.MembershipSound

/-! ## The quantum model

The quantum random permutation model (`Model/Quantum/RandomPermutationModel.lean`,
`Model/Quantum/Adversary.lean`) and quantum erasure code commitment games
(`Model/Quantum/ErasureCodeCommitment.lean`). -/

/--
info: @[reducible] def leanDA.Model.Quantum.Slot : Type :=
Bool × leanDA.Model.KeccakState × leanDA.Model.KeccakState
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.Slot

/--
info: def leanDA.Model.Quantum.permutationOracle : (width : ℕ) →
  Equiv.Perm leanDA.Model.KeccakState → Equiv.Perm (Fin width → leanDA.Model.Quantum.Slot) :=
fun width σ =>
  let query := fun x =>
    match x with
    | (useInverse, x, y) =>
      have answer := if useInverse = true then (Equiv.symm σ) x else σ x;
      (useInverse, x, Vector.zipWith (fun x1 x2 => x1 ^^^ x2) y answer);
  have twice := ⋯;
  Equiv.piCongrRight fun x => Function.Involutive.toPerm query twice
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.permutationOracle

/--
info: @[reducible] def leanDA.Model.Quantum.UnitRegister : Quantum.QReg :=
Quantum.QReg.of Unit
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.UnitRegister

/--
info: @[reducible] def leanDA.Model.Quantum.QuantumOracleComp : Quantum.QuantumOracleSpec → Type → Type 1 :=
fun spec α => Quantum.QComp spec leanDA.Model.Quantum.UnitRegister leanDA.Model.Quantum.UnitRegister α
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.QuantumOracleComp

/--
info: @[reducible] def leanDA.Model.Quantum.QuantumPermutationOracles : ℕ → Quantum.QuantumOracleSpec :=
fun width =>
  { Port := Unit, In := fun x => Quantum.QReg.of (Fin width → leanDA.Model.Quantum.Slot),
    Out := fun x => Quantum.QReg.of (Fin width → leanDA.Model.Quantum.Slot), Result := fun x => Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.QuantumPermutationOracles

/--
info: def leanDA.Model.Quantum.adversaryRuntime : (P : ℕ) →
  Equiv.Perm leanDA.Model.KeccakState → Quantum.QuantumRuntime (leanDA.Model.Quantum.QuantumPermutationOracles P) :=
fun P σ =>
  { D := leanDA.Model.Quantum.UnitRegister, init := Quantum.SubState.basis (),
    step := fun x => (Quantum.SubInstrument.relabel (leanDA.Model.Quantum.permutationOracle P σ)).frame Unit }
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.adversaryRuntime

/--
info: @[reducible] def leanDA.Model.Quantum.Adversary : ℕ → Type → Type 1 :=
fun P α => leanDA.Model.Quantum.QuantumOracleComp (leanDA.Model.Quantum.QuantumPermutationOracles P) α
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.Adversary

/--
info: def leanDA.Model.Quantum.QueryBound : {P : ℕ} → {α : Type} → leanDA.Model.Quantum.Adversary P α → ℕ → Prop :=
fun {P} {α} a q => Quantum.QuantumComp.IsTotalQueryBound a q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.QueryBound

/--
info: def leanDA.Model.Quantum.runAdversary : {P : ℕ} →
  {α : Type} → leanDA.Model.Quantum.Adversary P α → (Equiv.Perm leanDA.Model.KeccakState → α → Bool) → ENNReal :=
fun {P} {α} a f =>
  (Quantum.sampledEvalDistMap (leanDA.Model.Quantum.adversaryRuntime P) Quantum.LocalSig.Interp.instruments a
      (Quantum.SubState.basis ()) fun σ p => f σ p.snd.snd)
    {true}
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.runAdversary

/--
info: def leanDA.Model.Quantum.positionWin : (leanDA.Model.KeccakState → leanDA.Model.KeccakState) →
  leanDA.Model.Quantum.PositionOutput → Bool :=
fun σ out =>
  match out with
  | (root, col, cell, opening, cell', opening') =>
    decide (cell ≠ cell') && (LeanDa.verifyCellWith (fun x => pure (σ x)) root col cell opening).run &&
      (LeanDa.verifyCellWith (fun x => pure (σ x)) root col cell' opening').run
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.positionWin

/--
info: def leanDA.Model.Quantum.membershipWin : (leanDA.Model.KeccakState → leanDA.Model.KeccakState) →
  {r : ℕ} → leanDA.Model.Quantum.MembershipOutput r → Bool :=
fun σ {r} out => (LeanDa.relationWith (fun x => pure (σ x)) out.1 out.2).run && decide ¬LeanDa.IsCodewordBatch out.2
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.membershipWin

/--
info: def leanDA.Model.Quantum.positionBindingGame : {P : ℕ} →
  leanDA.Model.Quantum.Adversary P leanDA.Model.Quantum.PositionOutput → ENNReal :=
fun {P} a => leanDA.Model.Quantum.runAdversary a fun σ => leanDA.Model.Quantum.positionWin ⇑σ
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.positionBindingGame

/--
info: def leanDA.Model.Quantum.membershipGame : {P r : ℕ} →
  leanDA.Model.Quantum.Adversary P (leanDA.Model.Quantum.MembershipOutput r) → ENNReal :=
fun {P r} a => leanDA.Model.Quantum.runAdversary a fun σ => leanDA.Model.Quantum.membershipWin ⇑σ
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.membershipGame

/--
info: def leanDA.Model.Quantum.PositionBinding : ℕ → ℕ → ENNReal → Prop :=
fun P q bound =>
  ∀ (a : leanDA.Model.Quantum.Adversary P leanDA.Model.Quantum.PositionOutput),
    leanDA.Model.Quantum.QueryBound a q → leanDA.Model.Quantum.positionBindingGame a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.PositionBinding

/--
info: def leanDA.Model.Quantum.MembershipSound : ℕ → ℕ → ℕ → ENNReal → Prop :=
fun r P q bound =>
  ∀ (a : leanDA.Model.Quantum.Adversary P (leanDA.Model.Quantum.MembershipOutput r)),
    leanDA.Model.Quantum.QueryBound a q → leanDA.Model.Quantum.membershipGame a ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.MembershipSound

/--
info: def leanDA.Model.Quantum.qrpmBound : ℕ → ℕ → ℕ → ENNReal :=
fun T n l =>
  2⁻¹ ^ 777 + 6 * ↑T ^ 2 * (↑(54 * (T + 1) ^ 3 + n * 2 ^ 256) / 2 ^ 512) + 2 * (↑l / 2 ^ 1088 + 2 * ↑l / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.Quantum.qrpmBound

/-! ## The kernel checks every proof

The command fails if the options of `Checks`, or the command line, turn the kernel's type checking
off (`leanDA.lean` carries the same guard for the `leanDA` library, and `lake comparator` replays
every proof through the kernel in a sandbox independently of `lakefile.toml` or per-file options). -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
