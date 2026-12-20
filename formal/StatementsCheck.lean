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
info: leanDA.positionBinding : leanDA.Model.PositionBinding fun Q => (↑Q + 46) ^ 2 * 2⁻¹ ^ 255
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
      leanDA.Model.Quantum.qrpmBound T T 46) ∧
    (P * q ≤ 2 ^ 55 → leanDA.Model.Quantum.PositionBinding P q (1 / 2 ^ 64))
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.qrpmPositionBinding

/--
info: leanDA.qrpmMembershipSoundness : ∀ (r P q : ℕ),
  leanDA.Model.Quantum.MembershipSound r P q
      (have l := leanDA.Model.relationCalls r;
      have T := 24 * P * q + 3 * l;
      leanDA.Model.Quantum.qrpmBound T ((r + 3) * T + (2 ^ 13 - 1) ^ 2) l) ∧
    (r ≤ 128 → P * q ≤ 2 ^ 55 → leanDA.Model.Quantum.MembershipSound r P q (1 / 2 ^ 64))
-/
#guard_msgs (whitespace := lax) in
#check @leanDA.qrpmMembershipSoundness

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
example : LeanVM.Protocol.KeccakHash.padFirst = 0x01 := rfl
example : LeanVM.Protocol.KeccakHash.padLast = 0x80 := rfl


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

/-! ## The scheme (`Scheme/Spec.lean` and `Scheme/Keccak.lean`) -/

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
fun p b => (List.ofFn fun a => LeanVM.Parameters.F.smulK (LeanDa.lagrangeBasis a (LeanDa.point ↑b)) (p a)).sum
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
info: def LeanDa.encodeBlobCommitments : List LeanVM.Protocol.Digest256 → List UInt8 :=
fun roots =>
  LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofNat roots.length) ++
    List.flatMap LeanVM.Protocol.KeccakHash.digestBytes roots
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.encodeBlobCommitments

/--
info: def LeanDa.blobCommitmentToVersionedHash : LeanVM.Protocol.Digest256 → List UInt8 :=
fun commitment => LeanDa.pqVersion :: (LeanVM.Protocol.KeccakHash.digestBytes commitment).tail
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.blobCommitmentToVersionedHash

/--
info: def LeanDa.challengesOfSeed : LeanVM.Protocol.Digest256 → LeanVM.Parameters.F × LeanVM.Parameters.F :=
fun seed =>
  ({ lo := { lane := seed[0] }, hi := { lane := seed[1] } }, { lo := { lane := seed[2] }, hi := { lane := seed[3] } })
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengesOfSeed

/--
info: def LeanDa.verifyCellWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      LeanVM.Protocol.Digest256 → Fin LeanDa.cellsPerRow → LeanDa.Cell → LeanDa.CellOpening → m Bool :=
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
info: def LeanDa.cellLeafWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) → LeanDa.Cell → m LeanVM.Protocol.Digest256 :=
fun {m} [Monad m] π cell =>
  LeanVM.Protocol.KeccakHash.keccak256With π (LeanDa.merkleLeafDomain ++ LeanDa.cellBytes cell)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.cellLeafWith

/--
info: def LeanDa.nodeHashWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      LeanVM.Protocol.Digest256 → LeanVM.Protocol.Digest256 → m LeanVM.Protocol.Digest256 :=
fun {m} [Monad m] π left right =>
  LeanVM.Protocol.KeccakHash.keccak256With π
    (LeanDa.merkleNodeDomain ++ LeanVM.Protocol.KeccakHash.digestBytes left ++
      LeanVM.Protocol.KeccakHash.digestBytes right)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.nodeHashWith

/--
info: def LeanDa.blobRootWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) → LeanDa.Row → m LeanVM.Protocol.Digest256 :=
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
info: def LeanDa.batchCommitmentWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest256 → m LeanVM.Protocol.Digest256 :=
fun {m} [Monad m] π roots =>
  LeanVM.Protocol.KeccakHash.keccak256With π (LeanDa.blobBatchDomain ++ LeanDa.encodeBlobCommitments roots)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.batchCommitmentWith

/--
info: def LeanDa.challengeSeedWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest256 → m LeanVM.Protocol.Digest256 :=
fun {m} [Monad m] π roots =>
  LeanVM.Protocol.KeccakHash.keccak256With π (LeanDa.challengeDomain ++ LeanDa.encodeBlobCommitments roots)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengeSeedWith

/--
info: def LeanDa.challengesWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest256 → m (LeanVM.Parameters.F × LeanVM.Parameters.F) :=
fun {m} [Monad m] π roots => do
  let seed ← LeanDa.challengeSeedWith π roots
  pure (LeanDa.challengesOfSeed seed)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.challengesWith

/--
info: def LeanDa.publicInputHashWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      List LeanVM.Protocol.Digest256 → m LeanVM.Protocol.Digest256 :=
fun {m} [Monad m] π roots => do
  let batchCom ← LeanDa.batchCommitmentWith π roots
  let seed ← LeanDa.challengeSeedWith π roots
  LeanVM.Protocol.KeccakHash.keccak256With π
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
info: def LeanDa.dualCodewordAt : LeanVM.Parameters.F → Fin (2 ^ LeanDa.logM) → LeanVM.Parameters.F :=
fun z b =>
  (List.ofFn fun j =>
      1 + z ^ 2 ^ ↑j * LeanVM.Parameters.ofK (LeanDa.normalizedSubspacePolynomial j (LeanDa.point ↑b))).prod
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.dualCodewordAt

/--
info: def LeanDa.rowMembershipCheck : LeanVM.Parameters.F → LeanDa.Row → Bool :=
fun z row => decide (LeanDa.innerProduct (LeanDa.dualCodewordAt z) row = 0)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.rowMembershipCheck

/--
info: def LeanDa.batchMembershipCheck : {r : ℕ} → LeanVM.Parameters.F → LeanVM.Parameters.F → (Fin r → LeanDa.Row) → Bool :=
fun {r} z₀ z₁ blobs =>
  decide (∀ (i : Fin r), LeanDa.rowMembershipCheck z₀ (blobs i) = true ∧ LeanDa.rowMembershipCheck z₁ (blobs i) = true)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.batchMembershipCheck

/--
info: def LeanDa.relationWithRoots : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      {r : ℕ} →
        (Fin r → LeanVM.Protocol.Digest256) → (Fin r → LeanDa.Row) → m (Bool × List LeanVM.Protocol.Digest256) :=
fun {m} [Monad m] π {r} roots blobs => do
  let expectedBatch ← LeanDa.batchCommitmentWith π (List.ofFn roots)
  let __x ← LeanDa.challengesWith π (List.ofFn roots)
  match __x with
    | (z₀, z₁) => do
      let actualRoots ← LeanDa.mapFinM fun i => LeanDa.blobRootWith π (blobs i)
      let actualBatch ← LeanDa.batchCommitmentWith π actualRoots
      pure (decide (actualBatch = expectedBatch) && LeanDa.batchMembershipCheck z₀ z₁ blobs, actualRoots)
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.relationWithRoots

/--
info: def LeanDa.relationWith : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) →
      {r : ℕ} → (Fin r → LeanVM.Protocol.Digest256) → (Fin r → LeanDa.Row) → m Bool :=
fun {m} [Monad m] π {r} roots blobs => do
  let res ← LeanDa.relationWithRoots π roots blobs
  pure res.1
-/
#guard_msgs (whitespace := lax) in
#print LeanDa.relationWith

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
info: def LeanVM.Protocol.KeccakHash.keccak256With : {m : Type → Type} →
  [Monad m] →
    (LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) → List UInt8 → m LeanVM.Protocol.Digest256 :=
fun {m} [Monad m] π data => do
  let state ←
    LeanVM.Protocol.KeccakHash.absorbWith π (data.length / LeanVM.Protocol.KeccakHash.rate) (Vector.replicate 25 0) data
  pure
      #v[LeanVM.Semantics.Keccak.lane state 0, LeanVM.Semantics.Keccak.lane state 1,
        LeanVM.Semantics.Keccak.lane state 2, LeanVM.Semantics.Keccak.lane state 3]
-/
#guard_msgs (whitespace := lax) in
#print LeanVM.Protocol.KeccakHash.keccak256With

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
info: structure leanDA.Model.MembershipResult (r : ℕ) : Type
number of parameters: 1
fields:
  leanDA.Model.MembershipResult.accepted : Bool
  leanDA.Model.MembershipResult.rootsMatch : Bool
  leanDA.Model.MembershipResult.blobs : Fin r → LeanDa.Row
constructor:
  leanDA.Model.MembershipResult.mk {r : ℕ} (accepted rootsMatch : Bool) (blobs : Fin r → LeanDa.Row) :
    leanDA.Model.MembershipResult r
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.MembershipResult

/--
info: def leanDA.Model.membershipGame : (r : ℕ) →
  leanDA.Model.MembershipAdversary r →
    OracleComp leanDA.Model.RandomPermutationOracles (leanDA.Model.MembershipResult r) :=
fun r adversary => do
  let __x ← adversary
  match __x with
    | (roots, blobs) => do
      let res ← LeanDa.relationWithRoots leanDA.Model.queryPermutation roots blobs
      pure { accepted := res.1, rootsMatch := decide (res.2 = List.ofFn roots), blobs := blobs }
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
    leanDA.Model.QueryCostAtMost adversary leanDA.Model.permutationCallCost Q →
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
                  (leanDA.Model.membershipGame r
                    adversary)}[out.accepted = true ∧ (¬LeanDa.IsCodewordBatch out.blobs ∨ out.rootsMatch = false)] ≤
        bound r Q
-/
#guard_msgs (whitespace := lax) in
#print leanDA.Model.MembershipSound

/-! ## The quantum model

The quantum random permutation model (`Model/Quantum/RandomPermutationModel.lean`)
and quantum erasure code commitment games (`Model/Quantum/ErasureCodeCommitment.lean`). -/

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
fun σ {r} out =>
  have res := (LeanDa.relationWithRoots (fun x => pure (σ x)) out.1 out.2).run;
  res.1 && decide (¬LeanDa.IsCodewordBatch out.2 ∨ res.2 ≠ List.ofFn out.1)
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
all 8 headline theorems and their dependencies through the kernel in a sandbox independently of
`lakefile.toml` or per-file options). -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
