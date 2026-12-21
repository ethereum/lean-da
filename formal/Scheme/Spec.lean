module

public import Scheme.Field
public import Model.ArgumentSystem
public import Model.ErasureCodeCommitment

/-!
# LeanDA Specification

Normative specification of the LeanDA post-quantum erasure-code commitment scheme:

* **Fields & symbols.** Base field `K = GF(2)[t] / (t^64 + t^4 + t^3 + t + 1)` and symbol/challenge
  field `F = K[Y] / (Y^2 + t*Y + 1) = GF(2^128)`. Each 16-byte symbol is an element of `F` (`lo` in
  bytes `0..7` LE, `hi` in bytes `8..15` LE).
* **The code.** A blob payload is `2^13 = 8,192` symbols (`128 KiB`), systematically encoded at
  rate `1/2` over the additive domain `point 0 … point (2^14 - 1)` in `K` to an extended blob of
  `2^14 = 16,384` symbols (`256 KiB`), split into `128` cells of `128` symbols (`2 KiB`).
* **Per-blob commitment & openings.** Each cell `j` is hashed with `MERKLE_LEAF_DOMAIN_V1`
  (`0x17000000`); each inner node hashes `MERKLE_NODE_DOMAIN_V1` (`0x18000000`) with its two
  32-byte children. A blob commitment is the depth-7 Merkle root (`blobRootWith`). A cell opening
  is its 7-sibling authentication path (`openCellWith`, `verifyCellWith`).
* **Batch commitment & challenges.** For a batch of `r` blob commitments `roots`, the canonical
  encoding `encodeBlobCommitments` prefixes the 8-byte little-endian count `r` before the 32-byte
  roots. The batch commitment hashes `BLOB_BATCH_DOMAIN_V1` (`0x14000000`) with that encoding. The
  `numChallenges` challenges `z₀, …` in `F` are the first `16 * numChallenges` bytes of the output
  of the Keccak-256 sponge on `LEANDA_CHALLENGE_V1` (`0x15000000`) and that encoding, `16` bytes
  each. The challenge seed is the Keccak-256 hash of the same input, so with two challenges they
  are its two halves.
* **Membership test & batch relation.** For each challenge `z`, the dual codeword is
  `L_z(x) = ∏_(j < 13) (1 + z^(2^j) Ŵ_j(x))` on the additive domain. Every blob in the batch must
  be orthogonal to `L_z` for every challenge `z`, and the recomputed batch commitment over the
  blobs' Merkle roots must equal the expected batch commitment (`relationWith`).

Every algorithm takes a permutation `π` of the Keccak state and hashes with Ethereum Keccak-256
over `π` (`keccak256With`). Deployed algorithms instantiate `π = keccakF1600`.
-/

@[expose] public section

namespace LeanDa

export LeanVM.Parameters (K F K.ofBits K.ofLane K.lane)
open LeanVM.Parameters (K.toBytes F.ofLimbs F.toBytes F.smulK ofK)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256With keccakLanesWith keccak256 digestBytes wordBytes)

/-- The point of index `b` of the additive domain: `Σ_c b_c t^c` in `K`. -/
def point (b : Nat) : K := K.ofBits b

/-! ## Constants & domain-separation prefixes -/

/-- Payload symbols per blob, as a logarithm (`2^13 = 8,192` symbols = 128 KiB). -/
abbrev logK : Nat := 13

/-- Codeword symbols per extended blob, as a logarithm (`2^14 = 16,384` symbols = 256 KiB, rate 1/2). -/
abbrev logM : Nat := 14

/-- Symbols per cell (`128` symbols = 2 KiB). -/
abbrev cellSymbols : Nat := 128

/-- Cells per extended blob (`128`). -/
abbrev cellsPerRow : Nat := 128

/-- Depth of each 128-leaf blob Merkle tree (`7`). -/
abbrev merkleDepth : Nat := 7

/-- Version byte for post-quantum blob versioned hashes (`0x02`). -/
def pqVersion : UInt8 := 0x02

/-- `MERKLE_LEAF_DOMAIN_V1 = 0x17000000`. -/
def merkleLeafDomain : List UInt8 := [0x17, 0x00, 0x00, 0x00]

/-- `MERKLE_NODE_DOMAIN_V1 = 0x18000000`. -/
def merkleNodeDomain : List UInt8 := [0x18, 0x00, 0x00, 0x00]

/-- `BLOB_BATCH_DOMAIN_V1 = 0x14000000`. -/
def blobBatchDomain : List UInt8 := [0x14, 0x00, 0x00, 0x00]

/-- `LEANDA_CHALLENGE_V1 = 0x15000000`. -/
def challengeDomain : List UInt8 := [0x15, 0x00, 0x00, 0x00]

/-- `LEANDA_PUBLIC_INPUT_V1 = 0x16000000`. -/
def publicInputDomain : List UInt8 := [0x16, 0x00, 0x00, 0x00]

local macro "cell_omega" : tactic =>
  `(tactic| (dsimp only [cellSymbols, cellsPerRow, logM, logK, merkleDepth] at *; omega))

/-! ## Shapes & Reed–Solomon code -/

/-- A symbol is a 16-byte element of `F = GF(2^128)`. -/
abbrev Symbol := F

/-- A blob's unextended payload: `2^13` symbols (128 KiB). -/
abbrev Payload := Fin (2 ^ logK) → Symbol

/-- An extended blob / codeword in domain order: `2^14` symbols (256 KiB). -/
abbrev Row := Fin (2 ^ logM) → Symbol

/-- A cell: `128` symbols (2 KiB). -/
abbrev Cell := Fin cellSymbols → Symbol

/-- The Lagrange basis polynomial `ℓ_a` of the payload points `point 0 … point (2^13 - 1)` at `x`:
`ℓ_a(x) = ∏_(a' ≠ a) (x + point a') / (point a + point a')`. -/
def lagrangeBasis (a : Fin (2 ^ logK)) (x : K) : K :=
  (List.ofFn fun a' : Fin (2 ^ logK) ↦
    if a' = a then 1 else (x + point a') * (point a + point a')⁻¹).prod

/-- **Systematic rate-1/2 Reed–Solomon encoding of a blob payload**: evaluations on all `2^14`
domain points of the unique polynomial over `F` of degree `< 2^13` agreeing with `p` on the first
`2^13` points. -/
def encodeRow (p : Payload) : Row := fun b ↦
  (List.ofFn fun a : Fin (2 ^ logK) ↦ F.smulK (lagrangeBasis a (point b)) (p a)).sum

/-- Cell `j` (column `j`) of an extended blob `row`. -/
def rowCell (row : Row) (j : Fin cellsPerRow) : Cell :=
  fun s ↦ row ⟨cellSymbols * j + s, by cell_omega⟩

/-- Reassemble a row from its `128` cells. -/
def rowOfCells (cells : Fin cellsPerRow → Cell) : Row :=
  fun b ↦ cells ⟨b / cellSymbols, by cell_omega⟩ ⟨b % cellSymbols, by cell_omega⟩

/-- A row is a valid codeword iff it is `encodeRow p` for some payload `p`. -/
def IsCodeword (row : Row) : Prop := ∃ p : Payload, row = encodeRow p

/-- A batch of `r` extended blobs is valid iff every blob is a valid codeword. -/
def IsCodewordBatch {r : Nat} (blobs : Fin r → Row) : Prop :=
  ∀ i : Fin r, IsCodeword (blobs i)

/-! ## Serialization & versioned hash -/

/-- A cell's 2,048 bytes: its `128` symbols in order (`F.toBytes`, 16 bytes each). -/
def cellBytes (cell : Cell) : List UInt8 :=
  (List.ofFn cell).flatMap F.toBytes

/-- Canonical encoding of a list of blob commitments:
8-byte little-endian count followed by the concatenated 32-byte roots. -/
def encodeBlobCommitments (roots : List Digest256) : List UInt8 :=
  wordBytes (UInt64.ofNat roots.length) ++ roots.flatMap digestBytes

/-- Versioned hash: replaces byte `0` of a blob commitment with `PQ_VERSION = 0x02`. -/
def blobCommitmentToVersionedHash (commitment : Digest256) : List UInt8 :=
  pqVersion :: (digestBytes commitment).tail

/-- The `numChallenges` challenges in `F = GF(2^128)` of a list of 64-bit lanes: challenge `c` is
lanes `2c` and `2c + 1` (bytes `16c .. 16c + 15`, little-endian). -/
def challengesOfLanes (numChallenges : Nat) (lanes : List UInt64) : Fin numChallenges → F :=
  fun c ↦ F.ofLimbs (K.ofLane (lanes.getD (2 * c) 0)) (K.ofLane (lanes.getD (2 * c + 1) 0))

/-! ## Per-blob Merkle commitment & cell openings -/

/-- A cell authentication path: `7` sibling digests from leaf level to root level. -/
structure CellOpening where
  path : List Digest256
  deriving DecidableEq, Inhabited

/-- Sibling index at the same Merkle level. -/
def sibling (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

section Monadic

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Leaf hash: `keccak256(MERKLE_LEAF_DOMAIN_V1 || cell)`. -/
def cellLeafWith (cell : Cell) : m Digest256 :=
  keccak256With π (merkleLeafDomain ++ cellBytes cell)

/-- Internal node hash: `keccak256(MERKLE_NODE_DOMAIN_V1 || left || right)`. -/
def nodeHashWith (left right : Digest256) : m Digest256 :=
  keccak256With π (merkleNodeDomain ++ digestBytes left ++ digestBytes right)

/-- One Merkle level up over `nodeAt`. -/
def merkleLevelUpWith (nodeAt : Nat → m Digest256) (i : Nat) : m Digest256 := do
  let a ← nodeAt (2 * i)
  let b ← nodeAt (2 * i + 1)
  nodeHashWith π a b

/-- Root of a binary Merkle tree of depth `d` over `nodeAt 0 … nodeAt (2^d - 1)`. -/
def merkleRootWith : Nat → (Nat → m Digest256) → m Digest256
  | 0, nodeAt => nodeAt 0
  | d + 1, nodeAt => merkleRootWith d (merkleLevelUpWith π nodeAt)

/-- Authentication path of leaf `index` in a tree of depth `d`, siblings from leaf to root. -/
def merklePathWith : Nat → (Nat → m Digest256) → Nat → m (List Digest256)
  | 0, _, _ => pure []
  | d + 1, nodeAt, index => do
    let s ← nodeAt (sibling index)
    let rest ← merklePathWith d (merkleLevelUpWith π nodeAt) (index / 2)
    pure (s :: rest)

/-- Climb a domain-separated Merkle path from `node` at column index `q` through `siblings`. -/
def climbWith : Digest256 → Nat → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then nodeHashWith π node s else nodeHashWith π s node
    climbWith parent (q / 2) ss

/-- Leaf `j` of an extended blob `row` (zero cell if out of range). -/
def blobLeafWith (row : Row) (j : Nat) : m Digest256 :=
  if h : j < cellsPerRow then cellLeafWith π (rowCell row ⟨j, h⟩)
  else cellLeafWith π (fun _ ↦ 0)

/-- **Per-blob Merkle commitment**. -/
def blobRootWith (row : Row) : m Digest256 :=
  merkleRootWith π merkleDepth (blobLeafWith π row)

/-- **Cell opening**: 7 sibling hashes from leaf to root. -/
def openCellWith (row : Row) (col : Fin cellsPerRow) : m CellOpening := do
  let p ← merklePathWith π merkleDepth (blobLeafWith π row) col.val
  pure ⟨p⟩

/-- **Cell opening verification**:
rejects malformed opening depths (`opening.path.length ≠ merkleDepth = 7`) before hashing,
then hashes the cell and climbs the 7-sibling Merkle path to compare with `commitment`. -/
def verifyCellWith (commitment : Digest256) (col : Fin cellsPerRow)
    (cell : Cell) (opening : CellOpening) : m Bool :=
  if opening.path.length ≠ merkleDepth then pure false
  else do
    let leaf ← cellLeafWith π cell
    let root ← climbWith π leaf col.val opening.path
    pure (decide (root = commitment))

/-! ## Batch commitment, challenge derivation, & public input hash -/

/-- **Blob batch commitment**. -/
def batchCommitmentWith (roots : List Digest256) : m Digest256 :=
  keccak256With π (blobBatchDomain ++ encodeBlobCommitments roots)

/-- **Challenge seed**: `keccak256(LEANDA_CHALLENGE_V1 || encodeBlobCommitments(roots))`. -/
def challengeSeedWith (roots : List Digest256) : m Digest256 :=
  keccak256With π (challengeDomain ++ encodeBlobCommitments roots)

/-- **The `numChallenges` Reed–Solomon challenges** in `F`: the first `2 * numChallenges` output
lanes of the Keccak-256 sponge on `LEANDA_CHALLENGE_V1 || encodeBlobCommitments(roots)`, two lanes
per challenge. With two challenges, they are the two halves of the challenge seed. -/
def challengesWith (numChallenges : Nat) (roots : List Digest256) : m (Fin numChallenges → F) := do
  let lanes ← keccakLanesWith π (2 * numChallenges)
    (challengeDomain ++ encodeBlobCommitments roots)
  pure (challengesOfLanes numChallenges lanes)

/-- **Public-input digest** binding the batch commitment and challenge seed. -/
def publicInputHashWith (roots : List Digest256) : m Digest256 := do
  let batchCom ← batchCommitmentWith π roots
  let seed ← challengeSeedWith π roots
  keccak256With π (publicInputDomain ++ digestBytes batchCom ++ digestBytes seed)

end Monadic

/-! ## Reed–Solomon dual membership check -/

/-- The subspace polynomial `W_i(x) = ∏_(u ∈ S_i) (x + u)` over the span `S_i` of `t^0 … t^(i-1)`. -/
def subspacePolynomial (i : Fin logK) (x : K) : K :=
  (List.ofFn fun v : Fin (2 ^ (i : Nat)) ↦ x + point v).prod

/-- The normalized subspace polynomial `Ŵ_j = W_j / W_j(t^j)` at `x`: vanishes on `S_j` and equals
`1` at `t^j`. -/
def normalizedSubspacePolynomial (j : Fin logK) (x : K) : K :=
  subspacePolynomial j x * (subspacePolynomial j (point (2 ^ (j : Nat))))⁻¹

/-- **The dual codeword of challenge `z ∈ F`**:
`L_z(point b) = ∏_(j < logK) (1 + z^(2^j) · Ŵ_j(point b))`. -/
def dualCodewordAt (z : F) (b : Fin (2 ^ logM)) : F :=
  (List.ofFn fun j : Fin logK ↦
    1 + z ^ 2 ^ (j : Nat) * ofK (normalizedSubspacePolynomial j (point b))).prod

/-- Inner product `Σ_b L(b) · row(b)` in `F`. -/
def innerProduct (L : Fin (2 ^ logM) → F) (row : Row) : F :=
  (List.ofFn fun b ↦ L b * row b).sum

/-- Single-blob membership check for one challenge `z`. -/
def rowMembershipCheck (z : F) (row : Row) : Bool :=
  decide (innerProduct (dualCodewordAt z) row = 0)

/-- Batch membership check: every blob must pass the check for every challenge, independently. -/
def batchMembershipCheck {r numChallenges : Nat} (challenges : Fin numChallenges → F)
    (blobs : Fin r → Row) : Bool :=
  decide (∀ i : Fin r, ∀ c : Fin numChallenges, rowMembershipCheck (challenges c) (blobs i) = true)

/-! ## Batch relation -/

/-- Sequence `r` monadic actions into a list of length `r`. -/
def mapFinM {m : Type → Type} [Monad m] {α : Type} : {r : Nat} → (Fin r → m α) → m (List α)
  | 0, _ => pure []
  | r + 1, f => do
    let hd ← f 0
    let tl ← mapFinM fun i : Fin r ↦ f i.succ
    pure (hd :: tl)

/-- Runs the LeanDA batch relation, returning `(accepted, actualRoots)` where
`actualRoots` are the per-blob Merkle roots computed from `blobs`. -/
def relationWithRoots {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (numChallenges : Nat) {r : Nat} (roots : Fin r → Digest256) (blobs : Fin r → Row) :
    m (Bool × List Digest256) := do
  let expectedBatch ← batchCommitmentWith π (List.ofFn roots)
  let challenges ← challengesWith π numChallenges (List.ofFn roots)
  let actualRoots ← mapFinM fun i ↦ blobRootWith π (blobs i)
  let actualBatch ← batchCommitmentWith π actualRoots
  pure (decide (actualBatch = expectedBatch) && batchMembershipCheck challenges blobs, actualRoots)

/-- **LeanDA batch relation** over a permutation `π`:
given declared per-blob commitments `roots` and private extended blobs `blobs`, the host derives
`expectedBatch = batchCommitment(roots)` and the `numChallenges` challenges of `roots`, and the
guest recomputes every blob's Merkle root, checks `batchCommitment(actualRoots) == expectedBatch`,
and checks the Reed–Solomon membership relation for every challenge and every blob. -/
def relationWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (numChallenges : Nat) {r : Nat} (roots : Fin r → Digest256) (blobs : Fin r → Row) : m Bool := do
  let res ← relationWithRoots π numChallenges roots blobs
  pure res.1

/-! ## Pure deployed helpers (over Keccak-f[1600] or any fixed `π`) -/

def blobRoot (π : KeccakState → KeccakState) (row : Row) : Digest256 :=
  Id.run (blobRootWith (fun x ↦ pure (π x)) row)

def openCell (π : KeccakState → KeccakState) (row : Row) (col : Fin cellsPerRow) : CellOpening :=
  Id.run (openCellWith (fun x ↦ pure (π x)) row col)

def verifyCellKeccak (commitment : Digest256) (col : Fin cellsPerRow)
    (cell : Cell) (opening : CellOpening) : Bool :=
  Id.run (verifyCellWith (fun x ↦ pure (keccakF1600 x)) commitment col cell opening)

def batchCommitmentKeccak (roots : List Digest256) : Digest256 :=
  Id.run (batchCommitmentWith (fun x ↦ pure (keccakF1600 x)) roots)

def challengesKeccak (numChallenges : Nat) (roots : List Digest256) : Fin numChallenges → F :=
  Id.run (challengesWith (fun x ↦ pure (keccakF1600 x)) numChallenges roots)

def publicInputHashKeccak (roots : List Digest256) : Digest256 :=
  Id.run (publicInputHashWith (fun x ↦ pure (keccakF1600 x)) roots)

/-! ## The scheme in the model

The erasure code commitment of a batch of `r` blobs, for an argument system that proves the batch
relation with `numChallenges` challenges. The Merkle trees and the batch commitment use the
deployed Keccak-256 (`keccak256With keccakF1600`), as the argument proves statements about them.
Only the challenges are computed with the model's permutation `π`
(`challengesWith Model.queryPermutation`). -/

/-- The statement that the argument system proves: the batch commitment and the challenges. -/
abbrev Statement (numChallenges : Nat) := Digest256 × (Fin numChallenges → F)

/-- The Merkle root of each blob of a batch, over Keccak-f[1600]. -/
def blobRoots {r : Nat} (blobs : Fin r → Row) : Fin r → Digest256 :=
  fun i ↦ blobRoot keccakF1600 (blobs i)

/-- **The batch relation**: the blobs' Merkle roots have the batch commitment of the statement,
and every blob passes the membership check for every challenge of the statement. -/
def relation {r numChallenges : Nat} (statement : Statement numChallenges)
    (blobs : Fin r → Row) : Bool :=
  decide (batchCommitmentKeccak (List.ofFn (blobRoots blobs)) = statement.1) &&
    batchMembershipCheck statement.2 blobs

/-- The statement of a batch of Merkle roots: their batch commitment over Keccak-f[1600], and their
`numChallenges` challenges over `π`. -/
def statementOf (numChallenges : Nat) {r : Nat} (roots : Fin r → Digest256) :
    OracleComp leanDA.Model.RandomPermutationOracles (Statement numChallenges) := do
  let challenges ←
    challengesWith leanDA.Model.queryPermutation numChallenges (List.ofFn roots)
  pure (batchCommitmentKeccak (List.ofFn roots), challenges)

/-- The code of a batch of `r` blobs: a message is `r` payloads, a position is a blob and a cell
of it, and the symbol at a position is that cell of the blob's extended row (`encodeRow`). -/
def code (r : Nat) :
    leanDA.Model.ErasureCode (Fin r → Payload) (Fin r × Fin cellsPerRow) Cell where
  encode payloads position := rowCell (encodeRow (payloads position.1)) position.2

/-- **LeanDA as an erasure code commitment**, for a batch of `r` blobs, `numChallenges` challenges,
and an argument system for `relation`. To commit, encode the payloads, compute the blobs' Merkle roots and the statement of
the roots, and prove the statement with the extended blobs. A commitment is the roots and the proof;
the opening of a cell is its Merkle path. To verify a cell, recompute the statement of the roots,
verify the proof, and verify the cell's Merkle path against the root of its blob. -/
def scheme (r numChallenges : Nat) {Proof : Type}
    (argumentSystem :
      leanDA.Model.ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof) :
    leanDA.Model.ErasureCodeCommitment (Fin r → Payload) (Fin r × Fin cellsPerRow) Cell
      ((Fin r → Digest256) × Proof) (Fin r → Row) CellOpening where
  code := code r
  commit payloads := do
    let blobs := fun i ↦ encodeRow (payloads i)
    let roots := blobRoots blobs
    let statement ← statementOf numChallenges roots
    let proof ← argumentSystem.prove statement blobs
    pure ((roots, proof), blobs)
  openAt blobs position := pure (openCell keccakF1600 (blobs position.1) position.2)
  verify commitment position cell opening := do
    let statement ← statementOf numChallenges commitment.1
    let accepted ← argumentSystem.verify statement commitment.2
    pure (accepted && verifyCellKeccak (commitment.1 position.1) position.2 cell opening)

end LeanDa

end
