module

public import Model.ErasureCodeCommitment
public import Proof.LeanDa.Subspace
public import Proof.Common.Prob
public import Proof.Common.Transfer
public import Proof.Common.Keccak

/-!
# Random-oracle security of LeanDA

Proves both security properties of LeanDA in the pure random-oracle model
(`H : List UInt8 → DigestBytes`, `romRun`):

1. **Position binding** (`positionBinding_rom`): two distinct cells at column `col` with valid
   7-sibling domain-separated Merkle openings reaching `commitment` imply a collision in `H`, which
   occurs with probability at most `Q^2 / 2^256` for an adversary + verifier making at most `Q`
   random-oracle queries.
2. **Committed membership soundness** (`membershipSoundness_rom`): for any batch size `r`, an
   adversary making at most `Q` random-oracle queries to `H` (and verifier making `255 * r + 3`
   hash queries) produces `(roots, blobs)` with a non-codeword blob passing `relationH` with
   probability at most
   `(r + 3) * (Q + 255 * r + 3)^2 / 2^256 + (Q + 1) * (2^13 - 1)^2 / 2^256`.

Both proofs use a tracked lazy-RO implementation and `Common.prEvent_run_bad_le` /
`Common.prEvent_run_bad_le₂`: no forking lemma and no duplex sponge.
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

namespace LeanDa.Rom

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## Encoding injectivity & domain separation -/

theorem toBytes_toList (d : Digest256) : d.toBytes.toList = digestBytes d := by
  simp [Digest256.toBytes, Vector.toList]

theorem toBytes_injective : Function.Injective Digest256.toBytes := fun a b h ↦ by
  rw [← digestOfBytes_toBytes a, h, digestOfBytes_toBytes]

theorem digestBytes_injective : Function.Injective digestBytes := fun a b h ↦
  toBytes_injective (Vector.ext fun i hi ↦ by
    have h' := congrArg (fun l : List UInt8 ↦ l[i]?) h
    rw [← toBytes_toList, ← toBytes_toList, Vector.getElem?_toList, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hi, Vector.getElem?_eq_getElem hi] at h'
    exact Option.some.inj h')

theorem digestBytes_length (d : Digest256) : (digestBytes d).length = 32 := by
  rw [← toBytes_toList]
  exact d.toBytes.length_toList

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

theorem wordBytes_injective : Function.Injective wordBytes := fun a b h ↦ by
  have ha := LeanVM.RpmVcv.leLane_lanesBytes [a] 0 (by simp)
  have hb := LeanVM.RpmVcv.leLane_lanesBytes [b] 0 (by simp)
  have hl : LeanVM.RpmVcv.lanesBytes [a] = wordBytes a := by
    simp [LeanVM.RpmVcv.lanesBytes, wordBytes]
  have hl' : LeanVM.RpmVcv.lanesBytes [b] = wordBytes b := by
    simp [LeanVM.RpmVcv.lanesBytes, wordBytes]
  rw [hl] at ha; rw [hl'] at hb
  simp only [List.getElem_cons_zero] at ha hb
  rw [← ha, h, hb]

theorem f_toBytes_length (x : F) : x.toBytes.length = 16 := by
  simp [F.toBytes, K.toBytes, wordBytes_length]

theorem f_toBytes_injective : Function.Injective F.toBytes := fun a b h ↦ by
  unfold F.toBytes K.toBytes at h
  have h1 : wordBytes a.lo.lane = wordBytes b.lo.lane ∧ wordBytes a.hi.lane = wordBytes b.hi.lane :=
    List.append_inj h (by simp [wordBytes_length])
  ext
  · exact K.ext (congrArg UInt64.toBitVec (wordBytes_injective h1.1))
  · exact K.ext (congrArg UInt64.toBitVec (wordBytes_injective h1.2))

theorem flatMap_injective_of_fixed_length {α β : Type} {f : α → List β} {k : ℕ} (hk : 0 < k)
    (hlen : ∀ a, (f a).length = k) (hinj : Function.Injective f) :
    Function.Injective (List.flatMap f) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := congrArg List.length h
      simp [hlen] at this
      omega
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have := congrArg List.length h
      simp [hlen] at this
      omega
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hxy, hxs⟩ := List.append_inj h (by rw [hlen, hlen])
      rw [hinj hxy, ih hxs]

theorem cellBytes_injective : Function.Injective cellBytes := fun c₁ c₂ h ↦ by
  have hlist : List.ofFn c₁ = List.ofFn c₂ :=
    flatMap_injective_of_fixed_length (k := 16) (by omega) f_toBytes_length f_toBytes_injective h
  funext i
  have hi := congrArg (fun l : List F ↦ l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
  exact hi

theorem cellBytes_length (cell : Cell) : (cellBytes cell).length = 2048 := by
  simp only [cellBytes, List.length_flatMap, List.map_ofFn]
  have h : ((fun a : F ↦ a.toBytes.length) ∘ cell) = fun _ ↦ 16 :=
    funext fun i ↦ f_toBytes_length (cell i)
  rw [h, List.ofFn_const, List.sum_replicate]
  rfl

theorem encodeBlobCommitments_length (roots : List Digest256) :
    (encodeBlobCommitments roots).length = 8 + 32 * roots.length := by
  unfold encodeBlobCommitments
  rw [List.length_append, wordBytes_length, List.length_flatMap]
  have h : (roots.map fun d ↦ (digestBytes d).length) = List.replicate roots.length 32 := by
    induction roots with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, digestBytes_length, ih, List.length_cons, List.replicate_succ]
  rw [h, List.sum_replicate, smul_eq_mul, mul_comm]

theorem digestBytes_vec_injective : Function.Injective (Vector.toList : DigestBytes → List UInt8) :=
  fun a b hab ↦ Vector.ext fun i hi ↦ by
    have h := congrArg (fun l : List UInt8 ↦ l[i]?) hab
    rw [Vector.getElem?_toList, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hi, Vector.getElem?_eq_getElem hi] at h
    exact Option.some.inj h

/-! ## Hash-parameterized LeanDA algorithms -/

section WithHash

variable {m : Type → Type} [Monad m] (H : List UInt8 → m DigestBytes)

def cellLeafH (cell : Cell) : m DigestBytes :=
  H (merkleLeafDomain ++ cellBytes cell)

def nodeHashH (left right : DigestBytes) : m DigestBytes :=
  H (merkleNodeDomain ++ left.toList ++ right.toList)

def climbH : DigestBytes → ℕ → List DigestBytes → m DigestBytes
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then nodeHashH H node s else nodeHashH H s node
    climbH parent (q / 2) ss

def verifyCellH (commitment : DigestBytes) (col : Fin cellsPerRow)
    (cell : Cell) (path : List DigestBytes) : m Bool :=
  if path.length ≠ merkleDepth then pure false
  else do
    let leaf ← cellLeafH H cell
    let root ← climbH H leaf col.val path
    pure (decide (root = commitment))

def merkleLevelUpH (nodeAt : ℕ → m DigestBytes) (i : ℕ) : m DigestBytes := do
  let a ← nodeAt (2 * i)
  let b ← nodeAt (2 * i + 1)
  nodeHashH H a b

def merkleRootH : ℕ → (ℕ → m DigestBytes) → m DigestBytes
  | 0, nodeAt => nodeAt 0
  | d + 1, nodeAt => merkleRootH d (merkleLevelUpH H nodeAt)

def blobLeafH (row : Row) (j : ℕ) : m DigestBytes :=
  if h : j < cellsPerRow then cellLeafH H (rowCell row ⟨j, h⟩)
  else cellLeafH H (fun _ ↦ 0)

def blobRootH (row : Row) : m DigestBytes :=
  merkleRootH H merkleDepth (blobLeafH H row)

def encodeRootsBytes (roots : List DigestBytes) : List UInt8 :=
  wordBytes (UInt64.ofNat roots.length) ++ roots.flatMap Vector.toList

theorem encodeRootsBytes_map_toBytes (roots : List Digest256) :
    encodeRootsBytes (roots.map Digest256.toBytes) = encodeBlobCommitments roots := by
  unfold encodeRootsBytes encodeBlobCommitments
  simp only [List.length_map, List.flatMap_map]
  congr 1

theorem encodeRootsBytes_length (roots : List DigestBytes) :
    (encodeRootsBytes roots).length = 8 + 32 * roots.length := by
  unfold encodeRootsBytes
  rw [List.length_append, wordBytes_length, List.length_flatMap]
  have h : (roots.map fun d : DigestBytes ↦ d.toList.length) = List.replicate roots.length 32 := by
    induction roots with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, d.length_toList, ih, List.length_cons, List.replicate_succ]
  rw [h, List.sum_replicate, smul_eq_mul, mul_comm]

theorem encodeRootsBytes_injective : Function.Injective encodeRootsBytes := fun r₁ r₂ h ↦ by
  unfold encodeRootsBytes at h
  obtain ⟨_, hflat⟩ := List.append_inj h (by simp [wordBytes_length])
  exact flatMap_injective_of_fixed_length (k := 32) (by omega)
    (fun d : DigestBytes ↦ d.length_toList) digestBytes_vec_injective hflat

def batchCommitmentH (roots : List DigestBytes) : m DigestBytes :=
  H (blobBatchDomain ++ encodeRootsBytes roots)

def challengeSeedH (roots : List DigestBytes) : m DigestBytes :=
  H (challengeDomain ++ encodeRootsBytes roots)

def relationH {r : ℕ} (roots : Fin r → DigestBytes) (blobs : Fin r → Row) :
    m (Bool × List DigestBytes) := do
  let expectedBatch ← batchCommitmentH H (List.ofFn roots)
  let seed ← challengeSeedH H (List.ofFn roots)
  let actualRoots ← mapFinM fun i ↦ blobRootH H (blobs i)
  let actualBatch ← batchCommitmentH H actualRoots
  let c := challengesOfSeed (digestOfBytes seed)
  pure (decide (actualBatch = expectedBatch) && batchMembershipCheck c.1 c.2 blobs, actualRoots)

end WithHash

/-! ## Pure ROM oracle and weights -/

abbrev RomSpec := unifSpec + roSpec (List UInt8) DigestBytes

def hRom (m : List UInt8) : OracleComp RomSpec DigestBytes :=
  liftM (RomSpec.query (.inr m))

/-- Permutation-call cost of a ROM query (`⌊len/136⌋ + 1` for a hash, `0` for coins). -/
def romPermWeight : RomSpec.Domain → ℕ
  | .inl _ => 0
  | .inr m => m.length / 136 + 1

/-- Unit weight on `challengeDomain`-prefixed hash queries, `0` on everything else. -/
def romChalWeight : RomSpec.Domain → ℕ
  | .inl _ => 0
  | .inr m => if m.take 4 = challengeDomain then 1 else 0

/-- Unit weight on any hash query, `0` on coins. -/
def romHashWeight : RomSpec.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

theorem romHashWeight_le_permWeight (t : RomSpec.Domain) : romHashWeight t ≤ romPermWeight t := by
  cases t with
  | inl _ => exact le_rfl
  | inr m => simp [romHashWeight, romPermWeight]

theorem romChalWeight_le_hashWeight (t : RomSpec.Domain) : romChalWeight t ≤ romHashWeight t := by
  cases t with
  | inl _ => exact le_rfl
  | inr m => simp only [romChalWeight, romHashWeight]; split_ifs <;> omega

/-- Number of `H` queries made by `relationH` on `r` blobs (`255` per blob Merkle tree + `3`). -/
def relationHashCalls (r : ℕ) : ℕ := 255 * r + 3

/-! ## Parsing mentioned digests & extracting blobs from a query log -/

/-- Split a byte list into `k` consecutive 32-byte digests (returning `[]` if length differs). -/
def splitDigests : ℕ → List UInt8 → List DigestBytes
  | 0, [] => []
  | k + 1, bytes =>
    if 32 ≤ bytes.length then
      let chunk := bytes.take 32
      let d : DigestBytes := Vector.ofFn fun i : Fin 32 ↦ chunk.getD i.val 0
      d :: splitDigests k (bytes.drop 32)
    else []
  | _, _ => []

theorem splitDigests_length_le : ∀ (k : ℕ) (bytes : List UInt8), (splitDigests k bytes).length ≤ k
  | 0, [] => le_rfl
  | 0, _ :: _ => Nat.zero_le _
  | k + 1, bytes => by
    unfold splitDigests
    split_ifs
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (splitDigests_length_le k _)
    · exact Nat.zero_le _

private theorem vecOfGetD_eq {n : ℕ} (d : Vector UInt8 n) :
    (Vector.ofFn fun i : Fin n ↦ d.toList.getD i.val 0) = d := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by rw [d.length_toList]; exact hi),
    Vector.getElem_toList]

theorem splitDigests_flatMap : ∀ (roots : List DigestBytes),
    splitDigests roots.length (roots.flatMap Vector.toList) = roots
  | [] => rfl
  | d :: ds => by
    simp only [List.length_cons, List.flatMap_cons, splitDigests]
    have hlen : 32 ≤ (d.toList ++ ds.flatMap Vector.toList).length := by
      rw [List.length_append, d.length_toList]; omega
    simp only [hlen, ↓reduceIte]
    have htake : (d.toList ++ ds.flatMap Vector.toList).take 32 = d.toList :=
      List.take_left' d.length_toList
    have hdrop : (d.toList ++ ds.flatMap Vector.toList).drop 32 = ds.flatMap Vector.toList :=
      List.drop_left' d.length_toList
    rw [htake, hdrop, splitDigests_flatMap ds, vecOfGetD_eq d]

/-- Parse a `nodeDomain` key into its two 32-byte child digests. -/
def parseNodeDigests (m : List UInt8) : List DigestBytes :=
  if m.take 4 = merkleNodeDomain ∧ m.length = 68 then
    splitDigests 2 (m.drop 4)
  else []

/-- Parse a `blobBatchDomain` or `challengeDomain` key for a batch of exactly `r` blobs into its
list of `r` 32-byte blob roots. -/
def parseRootsList (r : ℕ) (m : List UInt8) : List DigestBytes :=
  if (m.take 4 = blobBatchDomain ∨ m.take 4 = challengeDomain) ∧ m.length = 12 + 32 * r then
    splitDigests r (m.drop 12)
  else []

/-- All digests explicitly mentioned inside query key `m` (internal Merkle node children, or the `r`
blob roots in a batch/challenge query). -/
def mentionedInKey (r : ℕ) (m : List UInt8) : List DigestBytes :=
  parseNodeDigests m ++ parseRootsList r m

theorem mentionedInKey_length_le (r : ℕ) (m : List UInt8) :
    (mentionedInKey r m).length ≤ r + 2 := by
  unfold mentionedInKey parseNodeDigests parseRootsList
  split_ifs with h1 h2 h3
  · exfalso
    have htake : m.take 4 = merkleNodeDomain := h1.1
    rw [htake] at h2
    rcases h2.1 with h | h <;> simp [merkleNodeDomain, blobBatchDomain, challengeDomain] at h
  · simp only [List.append_nil]
    have := splitDigests_length_le 2 (m.drop 4)
    omega
  · simp only [List.nil_append]
    have := splitDigests_length_le r (m.drop 12)
    omega
  · simp only [List.nil_append, List.length_nil]
    omega

theorem parseNodeDigests_node (l r : DigestBytes) :
    parseNodeDigests (merkleNodeDomain ++ l.toList ++ r.toList) = [l, r] := by
  have hlen : (merkleNodeDomain ++ l.toList ++ r.toList).length = 68 := by
    simp [merkleNodeDomain, l.length_toList, r.length_toList]
  have htake : (merkleNodeDomain ++ l.toList ++ r.toList).take 4 = merkleNodeDomain := by
    rw [List.append_assoc, List.take_left' (by rfl)]
  have hdrop : (merkleNodeDomain ++ l.toList ++ r.toList).drop 4 = ([l, r].flatMap Vector.toList) := by
    rw [List.append_assoc, List.drop_left' (by rfl)]
    simp
  unfold parseNodeDigests
  simp only [htake, hlen, and_self, ↓reduceIte, hdrop]
  exact splitDigests_flatMap [l, r]

theorem mem_mentionedInKey_node (r : ℕ) (l ri : DigestBytes) :
    l ∈ mentionedInKey r (merkleNodeDomain ++ l.toList ++ ri.toList) ∧
    ri ∈ mentionedInKey r (merkleNodeDomain ++ l.toList ++ ri.toList) := by
  unfold mentionedInKey
  rw [parseNodeDigests_node]
  simp

theorem parseRootsList_roots (dom : List UInt8) (hdom : dom = blobBatchDomain ∨ dom = challengeDomain)
    (roots : List DigestBytes) :
    parseRootsList roots.length (dom ++ encodeRootsBytes roots) = roots := by
  have hdomlen : dom.length = 4 := by rcases hdom with rfl | rfl <;> rfl
  have hlen : (dom ++ encodeRootsBytes roots).length = 12 + 32 * roots.length := by
    rw [List.length_append, hdomlen, encodeRootsBytes_length]
    omega
  have htake : (dom ++ encodeRootsBytes roots).take 4 = dom := List.take_left' hdomlen
  have hdrop : (dom ++ encodeRootsBytes roots).drop 12 = roots.flatMap Vector.toList := by
    unfold encodeRootsBytes
    rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, hdomlen, wordBytes_length])]
  unfold parseRootsList
  have hcond : ((dom ++ encodeRootsBytes roots).take 4 = blobBatchDomain ∨
      (dom ++ encodeRootsBytes roots).take 4 = challengeDomain) ∧
      (dom ++ encodeRootsBytes roots).length = 12 + 32 * roots.length :=
    ⟨by rw [htake]; exact hdom, hlen⟩
  simp only [hcond, hdrop]
  exact splitDigests_flatMap roots

theorem mem_mentionedInKey_roots (dom : List UInt8) (hdom : dom = blobBatchDomain ∨ dom = challengeDomain)
    (roots : List DigestBytes) (d : DigestBytes) (hd : d ∈ roots) :
    d ∈ mentionedInKey roots.length (dom ++ encodeRootsBytes roots) := by
  simp [mentionedInKey, parseRootsList_roots dom hdom roots, hd]

/-! ## Extracting a unique Merkle blob preimage from a query log -/

/-- Look up the value for key `m` in a log (newest first). -/
def logLookup : List (List UInt8 × DigestBytes) → List UInt8 → Option DigestBytes
  | [], _ => none
  | (k, v) :: rest, m => if k = m then some v else logLookup rest m

/-- Find the first key in `log` whose output equals `d`. -/
def logFindPreimage : List (List UInt8 × DigestBytes) → DigestBytes → Option (List UInt8)
  | [], _ => none
  | (k, v) :: rest, d => if v = d then some k else logFindPreimage rest d

/-- Decode a 16-byte slice into `F = GF(2^128)`. -/
def decodeF (bytes : List UInt8) : F :=
  F.ofLimbs (K.ofLane (littleEndianLane bytes 0)) (K.ofLane (littleEndianLane bytes 1))

theorem decodeF_toBytes (x : F) : decodeF x.toBytes = x := by
  have hbytes : x.toBytes = LeanVM.RpmVcv.lanesBytes [x.lo.lane, x.hi.lane] := by
    simp [F.toBytes, K.toBytes, LeanVM.RpmVcv.lanesBytes, wordBytes]
  ext
  · change K.ofLane (littleEndianLane x.toBytes 0) = x.lo
    rw [hbytes, LeanVM.RpmVcv.leLane_lanesBytes _ 0 (by simp)]
    rfl
  · change K.ofLane (littleEndianLane x.toBytes 1) = x.hi
    rw [hbytes, LeanVM.RpmVcv.leLane_lanesBytes _ 1 (by simp)]
    rfl

/-- Decode a 2,048-byte cell slice into `Cell`. -/
def decodeCell (bytes : List UInt8) : Cell :=
  fun i ↦ decodeF ((bytes.drop (16 * i.val)).take 16)

private theorem flatMap_ofFn_slice {α β : Type} {n k : ℕ} (f : Fin n → α) (g : α → List β)
    (hg : ∀ a, (g a).length = k) (i : Fin n) :
    (((List.ofFn f).flatMap g).drop (k * i.val)).take k = g (f i) := by
  have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
  have hsplit : List.ofFn f =
      (List.ofFn f).take i.val ++ [f i] ++ (List.ofFn f).drop (i.val + 1) := by
    have h1 := List.take_append_drop i.val (List.ofFn f)
    have h2 := List.drop_eq_getElem_cons hi
    rw [List.getElem_ofFn] at h2
    rw [h2, ← List.singleton_append, ← List.append_assoc] at h1
    exact h1.symm
  have hprelen : (((List.ofFn f).take i.val).flatMap g).length = k * i.val := by
    rw [List.length_flatMap]
    have hmap : (((List.ofFn f).take i.val).map fun a ↦ (g a).length) =
        List.replicate ((List.ofFn f).take i.val).length k := by
      refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
      simp [hg]
    rw [hmap, List.sum_replicate, smul_eq_mul, List.length_take, List.length_ofFn,
      Nat.min_eq_left (Nat.le_of_lt i.isLt), mul_comm]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc, List.drop_left' hprelen, List.take_left' (hg _)]

theorem decodeCell_cellBytes (cell : Cell) : decodeCell (cellBytes cell) = cell := by
  funext i
  unfold decodeCell cellBytes
  rw [flatMap_ofFn_slice cell F.toBytes f_toBytes_length i, decodeF_toBytes]

/-- Walk `d` Merkle levels down `log` from `root` to extract a list of `2^d` leaf cells. -/
def extractLeaves (log : List (List UInt8 × DigestBytes)) : ℕ → DigestBytes → Option (List Cell)
  | 0, d =>
    match logFindPreimage log d with
    | some k =>
      if k.take 4 = merkleLeafDomain ∧ k.length = 2052 then
        some [decodeCell (k.drop 4)]
      else none
    | none => none
  | depth + 1, d =>
    match logFindPreimage log d with
    | some k =>
      match parseNodeDigests k with
      | [l, r] =>
        match extractLeaves log depth l, extractLeaves log depth r with
        | some ls, some rs => some (ls ++ rs)
        | _, _ => none
      | _ => none
    | none => none

/-- Extract a full `Row` (`128` cells) from `log` at Merkle root `root`. -/
def extractBlob (log : List (List UInt8 × DigestBytes)) (root : DigestBytes) : Option Row :=
  match extractLeaves log merkleDepth root with
  | some cells =>
    if h : cells.length = cellsPerRow then
      some (rowOfCells fun j ↦ cells[j.val]'(h.symm ▸ j.isLt))
    else none
  | none => none

/-- Deterministically pick the first root in `roots` whose extracted blob in `log` is a non-codeword. -/
noncomputable def firstNonCodeword (log : List (List UInt8 × DigestBytes)) :
    List DigestBytes → Option Row
  | [] => none
  | root :: rest =>
    match extractBlob log root with
    | some row =>
      letI := Classical.propDecidable (IsCodeword row)
      if ¬ IsCodeword row then some row else firstNonCodeword log rest
    | none => firstNonCodeword log rest

theorem firstNonCodeword_not_isCodeword (log : List (List UInt8 × DigestBytes)) :
    ∀ roots row, firstNonCodeword log roots = some row → ¬ IsCodeword row
  | [], _, h => by simp [firstNonCodeword] at h
  | root :: rest, row, h => by
    unfold firstNonCodeword at h
    cases hex : extractBlob log root with
    | none => simp only [hex] at h; exact firstNonCodeword_not_isCodeword log rest row h
    | some r0 =>
      simp only [hex] at h
      by_cases hc : IsCodeword r0
      · simp only [hc, not_true_eq_false, ↓reduceIte] at h
        exact firstNonCodeword_not_isCodeword log rest row h
      · simp only [hc, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rwa [← h]

theorem firstNonCodeword_mem (log : List (List UInt8 × DigestBytes)) :
    ∀ roots row, firstNonCodeword log roots = some row →
      ∃ root ∈ roots, extractBlob log root = some row
  | [], _, h => by simp [firstNonCodeword] at h
  | root :: rest, row, h => by
    unfold firstNonCodeword at h
    cases hex : extractBlob log root with
    | none =>
      simp only [hex] at h
      obtain ⟨r', hr', h'⟩ := firstNonCodeword_mem log rest row h
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩
    | some r0 =>
      simp only [hex] at h
      by_cases hc : IsCodeword r0
      · simp only [hc, not_true_eq_false, ↓reduceIte] at h
        obtain ⟨r', hr', h'⟩ := firstNonCodeword_mem log rest row h
        exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩
      · simp only [hc, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
        exact ⟨root, List.mem_cons_self, h ▸ hex⟩

theorem firstNonCodeword_isSome_of_mem (log : List (List UInt8 × DigestBytes)) :
    ∀ roots root row, root ∈ roots → extractBlob log root = some row → ¬ IsCodeword row →
      ∃ badRow, firstNonCodeword log roots = some badRow
  | [], _, _, hm, _, _ => by cases hm
  | r0 :: rest, root, row, hm, hex, hnc => by
    unfold firstNonCodeword
    cases h0 : extractBlob log r0 with
    | none =>
      simp only
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hex] at h0; cases h0
      · exact firstNonCodeword_isSome_of_mem log rest root row hm' hex hnc
    | some row0 =>
      simp only
      by_cases hnc0 : ¬ IsCodeword row0
      · simp only [hnc0]; exact ⟨row0, rfl⟩
      · simp only [hnc0]
        rcases List.mem_cons.mp hm with rfl | hm'
        · rw [hex] at h0; cases h0; exact absurd hnc hnc0
        · exact firstNonCodeword_isSome_of_mem log rest root row hm' hex hnc

/-! ## Tracked lazy random oracle state & implementation -/

/-- State of the tracked lazy random oracle: the query log (newest first) and a monotonic bad flag. -/
structure TrackState where
  log : List (List UInt8 × DigestBytes)
  bad : Bool

def TrackState.init : TrackState := ⟨[], false⟩

/-- All digests that have appeared as outputs or mentioned inputs in `log` (for batch size `r`). -/
def allMentioned (r : ℕ) (log : List (List UInt8 × DigestBytes)) : List DigestBytes :=
  log.flatMap fun e ↦ e.2 :: mentionedInKey r e.1

theorem allMentioned_length_le (r : ℕ) (log : List (List UInt8 × DigestBytes)) :
    (allMentioned r log).length ≤ (r + 3) * log.length := by
  induction log with
  | nil => simp [allMentioned]
  | cons e rest ih =>
    unfold allMentioned at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have h1 := mentionedInKey_length_le r e.1
    omega

/-- Does a fresh challenge-query answer `(m, d)` accept the first pre-committed non-codeword in `log`? -/
noncomputable def isBadChalAnswer (r : ℕ) (log : List (List UInt8 × DigestBytes)) (m : List UInt8)
    (d : DigestBytes) : Bool :=
  if m.take 4 = challengeDomain then
    match firstNonCodeword log (parseRootsList r m) with
    | some badRow =>
      let c := challengesOfSeed (digestOfBytes d)
      rowMembershipCheck c.1 badRow && rowMembershipCheck c.2 badRow
    | none => false
  else false

/-- Tracked lazy random oracle for **membership soundness**: flags `bad` on any collision, any
backwards/self preimage (`d ∈ mentionedInKey r m ++ allMentioned r s.log`), or any bad challenge answer. -/
noncomputable def trackMemImpl (r : ℕ) : QueryImpl RomSpec (StateT TrackState ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr m => StateT.mk fun s ↦
      match logLookup s.log m with
      | some d => pure (d, s)
      | none => do
        let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)
        let badNow := decide (d ∈ mentionedInKey r m ++ allMentioned r s.log) || isBadChalAnswer r s.log m d
        pure (d, ⟨(m, d) :: s.log, s.bad || badNow⟩)

/-- Tracked lazy random oracle for **position binding**: flags `bad` only on a hash collision
(`d ∈ s.log.map Prod.snd`). -/
noncomputable def trackCollImpl : QueryImpl RomSpec (StateT TrackState ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr m => StateT.mk fun s ↦
      match logLookup s.log m with
      | some d => pure (d, s)
      | none => do
        let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)
        let badNow := decide (d ∈ s.log.map Prod.snd)
        pure (d, ⟨(m, d) :: s.log, s.bad || badNow⟩)

/-- Project a tracked state to VCVio's `QueryCache` (`logLookup`). -/
def TrackState.toCache (s : TrackState) : (roSpec (List UInt8) DigestBytes).QueryCache :=
  ⟨fun m ↦ logLookup s.log m⟩

theorem TrackState.init_toCache : TrackState.init.toCache = ∅ := by
  exact QueryCache.ext fun _ ↦ rfl

theorem trackMemImpl_proj (r : ℕ) (t : RomSpec.Domain) (s : TrackState) :
    Prod.map id TrackState.toCache <$> (trackMemImpl r t).run s =
      ((roSpec (List UInt8) DigestBytes).romImpl t).run s.toCache := by
  rcases t with n | m
  · simp [trackMemImpl, OracleSpec.romImpl, unifFwdImpl, StateT.run_monadLift, map_eq_bind_pure_comp]
  · change Prod.map id TrackState.toCache <$> (trackMemImpl r (.inr m)).run s =
      ((roSpec (List UInt8) DigestBytes).randomOracle m).run s.toCache
    rw [randomOracle.run_eq]
    simp only [trackMemImpl, StateT.run_mk, TrackState.toCache]
    cases logLookup s.log m with
    | some d => rfl
    | none =>
      simp only [map_bind, map_pure, Prod.map_apply, id_eq]
      refine bind_congr fun d ↦ ?_
      congr 1; congr 1
      apply QueryCache.ext
      intro k
      simp only [TrackState.toCache, QueryCache.cacheQuery, logLookup]
      split_ifs with hk
      · subst hk; simp
      · simp [Ne.symm hk]

theorem trackCollImpl_proj (t : RomSpec.Domain) (s : TrackState) :
    Prod.map id TrackState.toCache <$> (trackCollImpl t).run s =
      ((roSpec (List UInt8) DigestBytes).romImpl t).run s.toCache := by
  rcases t with n | m
  · simp [trackCollImpl, OracleSpec.romImpl, unifFwdImpl, StateT.run_monadLift, map_eq_bind_pure_comp]
  · change Prod.map id TrackState.toCache <$> (trackCollImpl (.inr m)).run s =
      ((roSpec (List UInt8) DigestBytes).randomOracle m).run s.toCache
    rw [randomOracle.run_eq]
    simp only [trackCollImpl, StateT.run_mk, TrackState.toCache]
    cases logLookup s.log m with
    | some d => rfl
    | none =>
      simp only [map_bind, map_pure, Prod.map_apply, id_eq]
      refine bind_congr fun d ↦ ?_
      congr 1; congr 1
      apply QueryCache.ext
      intro k
      simp only [TrackState.toCache, QueryCache.cacheQuery, logLookup]
      split_ifs with hk
      · subst hk; simp
      · simp [Ne.symm hk]

theorem map_fst_run_trackMemImpl (r : ℕ) {α : Type} (oa : OracleComp RomSpec α) :
    Prod.fst <$> (simulateQ (trackMemImpl r) oa).run TrackState.init = romRun oa := by
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq (trackMemImpl r)
    (roSpec (List UInt8) DigestBytes).romImpl TrackState.toCache (trackMemImpl_proj r) oa TrackState.init
  have h1 := congrArg (Prod.fst <$> ·) h
  rw [TrackState.init_toCache] at h1
  simpa [romRun, StateT.run'_eq, Functor.map_map] using h1

theorem map_fst_run_trackCollImpl {α : Type} (oa : OracleComp RomSpec α) :
    Prod.fst <$> (simulateQ trackCollImpl oa).run TrackState.init = romRun oa := by
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq trackCollImpl
    (roSpec (List UInt8) DigestBytes).romImpl TrackState.toCache trackCollImpl_proj oa TrackState.init
  have h1 := congrArg (Prod.fst <$> ·) h
  rw [TrackState.init_toCache] at h1
  simpa [romRun, StateT.run'_eq, Functor.map_map] using h1

/-! ## Log invariants and deterministic properties -/

/-- A log is collision-free: distinct keys never have the same output, and keys are unique. -/
def LogGoodColl : List (List UInt8 × DigestBytes) → Prop
  | [] => True
  | (k, v) :: rest =>
    logLookup rest k = none ∧ v ∉ rest.map Prod.snd ∧ LogGoodColl rest

/-- A log is good for membership soundness: collision-free, causally ordered (no fresh output
matches any earlier output or any mentioned input), and no challenge entry passes a pre-committed
non-codeword. -/
def LogGoodMem (r : ℕ) : List (List UInt8 × DigestBytes) → Prop
  | [] => True
  | (k, v) :: rest =>
    logLookup rest k = none ∧ v ∉ mentionedInKey r k ++ allMentioned r rest ∧
    isBadChalAnswer r rest k v = false ∧ LogGoodMem r rest

theorem logGoodColl_of_mem {r : ℕ} : ∀ {log}, LogGoodMem r log → LogGoodColl log
  | [], _ => trivial
  | (k, v) :: rest, ⟨hnone, hment, _, hrest⟩ => by
    refine ⟨hnone, fun hmem ↦ hment ?_, logGoodColl_of_mem hrest⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self⟩)

theorem logGoodMem_suffix {r : ℕ} : ∀ {pre suf : List (List UInt8 × DigestBytes)},
    LogGoodMem r (pre ++ suf) → LogGoodMem r suf
  | [], _, h => h
  | _ :: _, _, ⟨_, _, _, h⟩ => logGoodMem_suffix h

theorem logLookup_eq_some_of_mem : ∀ {log : List (List UInt8 × DigestBytes)}, LogGoodColl log →
    ∀ {k v}, (k, v) ∈ log → logLookup log k = some v
  | [], _, _, _, h => by cases h
  | (k0, v0) :: rest, ⟨hnone, _, hrest⟩, k, v, hm => by
    unfold logLookup
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simp
    · split_ifs with hkk
      · subst hkk
        have h1 := logLookup_eq_some_of_mem hrest hm'
        rw [hnone] at h1; cases h1
      · exact logLookup_eq_some_of_mem hrest hm'

theorem mem_of_logLookup_eq_some : ∀ {log : List (List UInt8 × DigestBytes)} {k v},
    logLookup log k = some v → (k, v) ∈ log
  | [], _, _, h => by simp [logLookup] at h
  | (k0, v0) :: rest, k, v, h => by
    unfold logLookup at h
    split_ifs at h with hkk
    · cases h; subst hkk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_logLookup_eq_some h)

theorem log_no_collision : ∀ {log : List (List UInt8 × DigestBytes)}, LogGoodColl log →
    ∀ {k₁ k₂ v}, (k₁, v) ∈ log → (k₂, v) ∈ log → k₁ = k₂
  | [], _, _, _, _, h1, _ => by cases h1
  | (k0, v0) :: rest, ⟨_, hv, hrest⟩, k₁, k₂, v, h1, h2 => by
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h1'; cases h2'; rfl
    · cases h1'
      exact absurd (List.mem_map.mpr ⟨(k₂, v0), h2', rfl⟩) hv
    · cases h2'
      exact absurd (List.mem_map.mpr ⟨(k₁, v0), h1', rfl⟩) hv
    · exact log_no_collision hrest h1' h2'

theorem logFindPreimage_eq_of_mem : ∀ {log : List (List UInt8 × DigestBytes)}, LogGoodColl log →
    ∀ {k v}, (k, v) ∈ log → logFindPreimage log v = some k
  | [], _, _, _, h => by cases h
  | (k0, v0) :: rest, ⟨_, hv, hrest⟩, k, v, hm => by
    unfold logFindPreimage
    rcases List.mem_cons.mp hm with h' | hm'
    · cases h'; simp
    · split_ifs with hvv
      · subst hvv
        exact absurd (List.mem_map.mpr ⟨(k, v0), hm', rfl⟩) hv
      · exact logFindPreimage_eq_of_mem hrest hm'

/-- In a causally ordered log, if `(k, v) ∈ log` and `d ∈ mentionedInKey k`, then any entry
`(k', d)` in `log` must appear strictly AFTER `(k, v)` in the list (queried BEFORE `k`). -/
theorem mem_tail_of_mentioned {r : ℕ} : ∀ {log : List (List UInt8 × DigestBytes)}, LogGoodMem r log →
    ∀ {k v k' d}, (k, v) ∈ log → d ∈ mentionedInKey r k → (k', d) ∈ log →
      ∃ pre suf, log = pre ++ (k, v) :: suf ∧ (k', d) ∈ suf
  | [], _, _, _, _, _, h1, _, _ => by cases h1
  | (k0, v0) :: rest, ⟨_, hment, _, hrest⟩, k, v, k', d, hk, hd, hk' => by
    rcases List.mem_cons.mp hk with hkv | hk_rest
    · rcases Prod.mk.inj hkv with ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hk' with h' | hk'_rest
      · cases h'
        exact absurd (List.mem_append_left _ hd) hment
      · exact ⟨[], rest, rfl, hk'_rest⟩
    · rcases List.mem_cons.mp hk' with h' | hk'_rest
      · cases h'
        exact absurd (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨(k, v), hk_rest, List.mem_cons_of_mem _ hd⟩)) hment
      · obtain ⟨pre, suf, hlog, hsuf⟩ := mem_tail_of_mentioned hrest hk_rest hd hk'_rest
        exact ⟨(k0, v0) :: pre, suf, by simp [hlog], hsuf⟩

private theorem logGoodColl_keys_nodup :
    ∀ {l : List (List UInt8 × DigestBytes)}, LogGoodColl l → (l.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (k0, v0) :: rest, ⟨hnone, _, hrest⟩ => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, logGoodColl_keys_nodup hrest⟩
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
    have hl := logLookup_eq_some_of_mem hrest he'
    rw [heq, hnone] at hl; cases hl

private theorem eq_prefix_of_not_mem {α : Type*} {a : α} :
    ∀ {p₁ p₂ s₁ s₂ : List α}, a ∉ p₁ → a ∉ p₂ → p₁ ++ a :: s₁ = p₂ ++ a :: s₂ → p₁ = p₂
  | [], [], _, _, _, _, _ => rfl
  | [], y :: _, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (fun heq ↦ h2 (heq ▸ List.mem_cons_self))
  | x :: _, [], _, _, h1, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd h.1 (fun heq ↦ h1 (heq ▸ List.mem_cons_self))
  | x :: xs, y :: ys, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, eq_prefix_of_not_mem (fun hm ↦ h1 (List.mem_cons_of_mem _ hm))
      (fun hm ↦ h2 (List.mem_cons_of_mem _ hm)) h.2]

/-- In a causally ordered log `pre ++ (k, v) :: suf`, if `(k', d) ∈ pre ++ (k, v) :: suf` and
`d ∈ mentionedInKey r k`, then `(k', d) ∈ suf`. -/
theorem mem_suf_of_mentioned {r : ℕ} {pre suf : List (List UInt8 × DigestBytes)} {k v k' d}
    (hgood : LogGoodMem r (pre ++ (k, v) :: suf))
    (hd : d ∈ mentionedInKey r k) (hk' : (k', d) ∈ pre ++ (k, v) :: suf) :
    (k', d) ∈ suf := by
  have hmem : (k, v) ∈ pre ++ (k, v) :: suf := by simp
  obtain ⟨pre', suf', hsplit, hsuf'⟩ := mem_tail_of_mentioned hgood hmem hd hk'
  have hcoll := logGoodColl_of_mem hgood
  have hkeys : ((pre ++ (k, v) :: suf).map Prod.fst).Nodup := logGoodColl_keys_nodup hcoll
  have hnodup : (pre ++ (k, v) :: suf).Nodup := hkeys.of_map Prod.fst
  have h1 : (k, v) ∉ pre := fun hx ↦
    (List.nodup_append.mp hnodup).2.2 (k, v) hx (k, v) List.mem_cons_self rfl
  have h2 : (k, v) ∉ pre' := fun hx ↦ by
    rw [hsplit] at hnodup
    exact (List.nodup_append.mp hnodup).2.2 (k, v) hx (k, v) List.mem_cons_self rfl
  have hpre : pre = pre' := eq_prefix_of_not_mem h1 h2 hsplit
  subst hpre
  have hsufeq : suf = suf' := by simpa using hsplit
  rwa [hsufeq]

/-! ## Support lemmas for tracked ROM executions -/

/-- A tracked state's log only grows by prepending. -/
def LogExtends (log₁ log₂ : List (List UInt8 × DigestBytes)) : Prop :=
  ∃ pre, log₂ = pre ++ log₁

theorem logExtends_refl (log : List (List UInt8 × DigestBytes)) : LogExtends log log :=
  ⟨[], rfl⟩

theorem logExtends_trans {l₁ l₂ l₃} (h₁ : LogExtends l₁ l₂) (h₂ : LogExtends l₂ l₃) :
    LogExtends l₁ l₃ := by
  obtain ⟨p₁, rfl⟩ := h₁
  obtain ⟨p₂, rfl⟩ := h₂
  exact ⟨p₂ ++ p₁, by simp [List.append_assoc]⟩

theorem mem_of_logExtends {l₁ l₂} (h : LogExtends l₁ l₂) {e} (he : e ∈ l₁) : e ∈ l₂ := by
  obtain ⟨pre, rfl⟩ := h
  exact List.mem_append_right pre he

theorem support_track_extends (impl : QueryImpl RomSpec (StateT TrackState ProbComp))
    (hstep : ∀ t s z, z ∈ support ((impl t).run s) → LogExtends s.log z.2.log) :
    ∀ {α : Type} (oa : OracleComp RomSpec α) (s : TrackState) (z : α × TrackState),
      z ∈ support ((simulateQ impl oa).run s) → LogExtends s.log z.2.log := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact logExtends_refl _
  | query_bind t k ih =>
    intro s z hz
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    exact logExtends_trans (hstep t s w hw) (ih w.1 w.2 z hz)

theorem support_trackColl_step (t : RomSpec.Domain) (s : TrackState) (z : RomSpec.Range t × TrackState)
    (hz : z ∈ support ((trackCollImpl t).run s)) : LogExtends s.log z.2.log := by
  rcases t with n | m
  · simp [trackCollImpl, StateT.run_monadLift] at hz
    obtain ⟨_, rfl⟩ := hz; exact logExtends_refl _
  · simp only [trackCollImpl, StateT.run_mk] at hz
    cases h : logLookup s.log m with
    | some d =>
      simp only [h, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact logExtends_refl _
    | none =>
      simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz
      exact ⟨[(m, d)], rfl⟩

theorem support_trackMem_step (r : ℕ) (t : RomSpec.Domain) (s : TrackState) (z : RomSpec.Range t × TrackState)
    (hz : z ∈ support ((trackMemImpl r t).run s)) : LogExtends s.log z.2.log := by
  rcases t with n | m
  · simp [trackMemImpl, StateT.run_monadLift] at hz
    obtain ⟨_, rfl⟩ := hz; exact logExtends_refl _
  · simp only [trackMemImpl, StateT.run_mk] at hz
    cases h : logLookup s.log m with
    | some d =>
      simp only [h, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact logExtends_refl _
    | none =>
      simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨d, _, rfl⟩ := hz
      exact ⟨[(m, d)], rfl⟩

/-- When `hRom m` runs under `trackCollImpl` (or `trackMemImpl`), `(m, d)` is recorded in the
resulting log. -/
theorem support_trackColl_hRom (m : List UInt8) (s : TrackState) (z : DigestBytes × TrackState)
    (hz : z ∈ support ((simulateQ trackCollImpl (hRom m)).run s)) :
    (m, z.1) ∈ z.2.log := by
  simp only [hRom, simulateQ_spec_query, trackCollImpl, StateT.run_mk] at hz
  cases h : logLookup s.log m with
  | some d =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact mem_of_logLookup_eq_some h
  | none =>
    simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, _, rfl⟩ := hz
    exact List.mem_cons_self

theorem support_trackMem_hRom (r : ℕ) (m : List UInt8) (s : TrackState) (z : DigestBytes × TrackState)
    (hz : z ∈ support ((simulateQ (trackMemImpl r) (hRom m)).run s)) :
    (m, z.1) ∈ z.2.log := by
  simp only [hRom, simulateQ_spec_query, trackMemImpl, StateT.run_mk] at hz
  cases h : logLookup s.log m with
  | some d =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact mem_of_logLookup_eq_some h
  | none =>
    simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨d, _, rfl⟩ := hz
    exact List.mem_cons_self

/-! ## Step 1: Position binding in ROM -/

/-- Purely log-based Merkle climb predicate: every step of climbing `ss` from `node` at `q` to
`root` is present in `log`. -/
def ClimbInLog (log : List (List UInt8 × DigestBytes)) :
    DigestBytes → ℕ → List DigestBytes → DigestBytes → Prop
  | node, _, [], root => node = root
  | node, q, s :: ss, root =>
    ∃ parent,
      (if q % 2 = 0 then (merkleNodeDomain ++ node.toList ++ s.toList, parent) ∈ log
       else (merkleNodeDomain ++ s.toList ++ node.toList, parent) ∈ log) ∧
      ClimbInLog log parent (q / 2) ss root

theorem climbInLog_mono {l₁ l₂ : List (List UInt8 × DigestBytes)} (h : LogExtends l₁ l₂) :
    ∀ {node q ss root}, ClimbInLog l₁ node q ss root → ClimbInLog l₂ node q ss root
  | _, _, [], _, heq => heq
  | _, _, _ :: _, _, ⟨parent, hmem, hrest⟩ => by
    refine ⟨parent, ?_, climbInLog_mono h hrest⟩
    split_ifs at hmem ⊢ <;> exact mem_of_logExtends h hmem

theorem climbH_in_log (impl : QueryImpl RomSpec (StateT TrackState ProbComp))
    (hext : ∀ t s z, z ∈ support ((impl t).run s) → LogExtends s.log z.2.log)
    (hh : ∀ m s z, z ∈ support ((simulateQ impl (hRom m)).run s) → (m, z.1) ∈ z.2.log) :
    ∀ (ss : List DigestBytes) (node : DigestBytes) (q : ℕ) (s : TrackState)
      (z : DigestBytes × TrackState),
      z ∈ support ((simulateQ impl (climbH hRom node q ss)).run s) →
      ClimbInLog z.2.log node q ss z.1
  | [], node, _, _, z, hz => by
    simp only [climbH, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | sib :: ss, node, q, s, z, hz => by
    unfold climbH at hz
    by_cases hq : q % 2 = 0
    · simp only [hq, ↓reduceIte, nodeHashH, ClimbInLog, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz ⊢
      obtain ⟨w, hw, hz2⟩ := hz
      have hrest := climbH_in_log impl hext hh ss w.1 (q / 2) w.2 z hz2
      have hgrow := support_track_extends impl hext _ _ _ hz2
      exact ⟨w.1, mem_of_logExtends hgrow (hh _ _ _ hw), hrest⟩
    · simp only [hq, ↓reduceIte, nodeHashH, ClimbInLog, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz ⊢
      obtain ⟨w, hw, hz2⟩ := hz
      have hrest := climbH_in_log impl hext hh ss w.1 (q / 2) w.2 z hz2
      have hgrow := support_track_extends impl hext _ _ _ hz2
      exact ⟨w.1, mem_of_logExtends hgrow (hh _ _ _ hw), hrest⟩

/-- In a collision-free log, two equal-length climbs at the same column `q` reaching the same `root`
must start from the same leaf digest! -/
theorem climbInLog_unique {log : List (List UInt8 × DigestBytes)} (hcoll : LogGoodColl log) :
    ∀ {ss₁ ss₂ : List DigestBytes} {n₁ n₂ q root},
      ss₁.length = ss₂.length →
      ClimbInLog log n₁ q ss₁ root →
      ClimbInLog log n₂ q ss₂ root →
      n₁ = n₂
  | [], [], _, _, _, _, _, h1, h2 => h1.trans h2.symm
  | [], _ :: _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | s₁ :: ss₁, s₂ :: ss₂, n₁, n₂, q, root, hlen, ⟨p₁, hp₁, hr₁⟩, ⟨p₂, hp₂, hr₂⟩ => by
    have hp : p₁ = p₂ := climbInLog_unique hcoll (by simpa using hlen) hr₁ hr₂
    subst hp
    by_cases hq : q % 2 = 0
    · simp only [hq, ↓reduceIte] at hp₁ hp₂
      have hk := log_no_collision hcoll hp₁ hp₂
      rw [List.append_assoc, List.append_assoc] at hk
      have htail := List.append_cancel_left hk
      obtain ⟨hleft, _⟩ := List.append_inj htail (by simp [n₁.length_toList, n₂.length_toList])
      exact digestBytes_vec_injective hleft
    · simp only [hq, ↓reduceIte] at hp₁ hp₂
      have hk := log_no_collision hcoll hp₁ hp₂
      rw [List.append_assoc, List.append_assoc] at hk
      have htail := List.append_cancel_left hk
      obtain ⟨_, hright⟩ := List.append_inj htail (by simp [s₁.length_toList, s₂.length_toList])
      exact digestBytes_vec_injective hright

/-- A verified cell opening in `trackCollImpl` records both the leaf hash and the climb in the final log. -/
theorem verifyCellH_records (impl : QueryImpl RomSpec (StateT TrackState ProbComp))
    (hext : ∀ t s z, z ∈ support ((impl t).run s) → LogExtends s.log z.2.log)
    (hh : ∀ m s z, z ∈ support ((simulateQ impl (hRom m)).run s) → (m, z.1) ∈ z.2.log)
    (commitment : DigestBytes) (col : Fin cellsPerRow) (cell : Cell) (path : List DigestBytes)
    (s : TrackState) (z : Bool × TrackState)
    (hz : z ∈ support ((simulateQ impl (verifyCellH hRom commitment col cell path)).run s))
    (htrue : z.1 = true) :
    path.length = merkleDepth ∧
    ∃ leaf, (merkleLeafDomain ++ cellBytes cell, leaf) ∈ z.2.log ∧
      ClimbInLog z.2.log leaf col.val path commitment := by
  unfold verifyCellH at hz
  split_ifs at hz with hne
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp at htrue
  · have hlen : path.length = merkleDepth := Decidable.of_not_not hne
    simp only [cellLeafH, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w₁, hw₁, w₂, hw₂, hzeq⟩ := hz
    rcases z with ⟨z1, z2⟩
    rcases Prod.mk.inj hzeq with ⟨hz1, hz2⟩
    subst hz2
    rw [hz1] at htrue
    simp only [decide_eq_true_eq] at htrue
    have hleaf := hh _ _ _ hw₁
    have hclimb := climbH_in_log impl hext hh path w₁.1 col.val w₁.2 w₂ hw₂
    have hgrow := support_track_extends impl hext _ _ _ hw₂
    exact ⟨hlen, w₁.1, mem_of_logExtends hgrow hleaf, htrue ▸ hclimb⟩

/-- **ROM position binding**: for any ROM adversary whose position-binding game makes at most `Q`
permutation-weighted queries, opening one column to two distinct cells succeeds with probability
at most `Q^2 / 2^256`. -/
def posBindingPostH
    (out : DigestBytes × Fin cellsPerRow × Cell × List DigestBytes × Cell × List DigestBytes) :
    OracleComp RomSpec Bool := do
  let (com, col, cell, path, cell', path') := out
  let b ← verifyCellH hRom com col cell path
  let b' ← verifyCellH hRom com col cell' path'
  pure (decide (cell ≠ cell') && b && b')

private theorem card_digestBytes : Fintype.card DigestBytes = 2 ^ 256 := by
  change Fintype.card (Vector UInt8 32) = 2 ^ 256
  rw [card_vector_uInt8]
  norm_num

private theorem card_filter_mem_le {α : Type*} [Fintype α] [DecidableEq α] (l : List α) :
    (Finset.univ.filter fun a : α ↦ a ∈ l).card ≤ l.length := by
  calc _ ≤ l.toFinset.card := Finset.card_le_card fun a ha ↦
        List.mem_toFinset.mpr (Finset.mem_filter.mp ha).2
    _ ≤ l.length := List.toFinset_card_le l

private theorem prEvent_uniform_mem_le_gen {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]
    (l : List α) (B : ℕ) (hle : l.length ≤ B) :
    Pr{let d ← ($ᵗ α : ProbComp α)}[d ∈ l] ≤ (B : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample]
  have hc : (Finset.univ.filter fun d : α ↦ d ∈ l).card ≤ B :=
    (card_filter_mem_le l).trans hle
  gcongr

private theorem prEvent_uniform_mem_le (l : List DigestBytes) (B : ℕ) (hle : l.length ≤ B) :
    Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[d ∈ l] ≤ (B : ℝ≥0∞) / 2 ^ 256 := by
  have h := prEvent_uniform_mem_le_gen l B hle
  rwa [card_digestBytes, Nat.cast_pow, Nat.cast_ofNat] at h

private theorem prEvent_track_step {α : Type} (c : ProbComp α) (f : α → TrackState) (p : α → Prop)
    (hp : ∀ a, (f a).bad = true ↔ p a) :
    Pr{let z ← (c >>= fun a ↦ pure (a, f a))}[z.2.bad = true] = Pr{let a ← c}[p a] := by
  have hmap : (c >>= fun a ↦ pure (a, f a)) = (fun a ↦ (a, f a)) <$> c := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmap, prEvent_map]
  exact prEvent_congr_of_support _ _ _ fun a _ ↦ hp a

private theorem support_trackColl_good_step (t : RomSpec.Domain) (s : TrackState)
    (u : RomSpec.Range t × TrackState) (hs : s.bad = false → LogGoodColl s.log)
    (hu : u ∈ support ((trackCollImpl t).run s)) :
    u.2.bad = false → LogGoodColl u.2.log := by
  rcases t with n | m
  · simp [trackCollImpl, StateT.run_monadLift] at hu
    obtain ⟨_, rfl⟩ := hu; exact hs
  · simp only [trackCollImpl, StateT.run_mk] at hu
    cases hl : logLookup s.log m with
    | some d =>
      simp only [hl, support_pure, Set.mem_singleton_iff] at hu
      subst hu; exact hs
    | none =>
      simp only [hl, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
      obtain ⟨d, _, rfl⟩ := hu
      intro hbf
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbf
      exact ⟨hl, hbf.2, hs hbf.1⟩

private theorem support_trackMem_good_step (r : ℕ) (t : RomSpec.Domain) (s : TrackState)
    (u : RomSpec.Range t × TrackState) (hs : s.bad = false → LogGoodMem r s.log)
    (hu : u ∈ support ((trackMemImpl r t).run s)) :
    u.2.bad = false → LogGoodMem r u.2.log := by
  rcases t with n | m
  · simp [trackMemImpl, StateT.run_monadLift] at hu
    obtain ⟨_, rfl⟩ := hu; exact hs
  · simp only [trackMemImpl, StateT.run_mk] at hu
    cases hl : logLookup s.log m with
    | some d =>
      simp only [hl, support_pure, Set.mem_singleton_iff] at hu
      subst hu; exact hs
    | none =>
      simp only [hl, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hu
      obtain ⟨d, _, rfl⟩ := hu
      intro hbf
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbf
      exact ⟨hl, hbf.2.1, hbf.2.2, hs hbf.1⟩

private theorem support_track_inv {P : TrackState → Prop}
    (impl : QueryImpl RomSpec (StateT TrackState ProbComp))
    (hstep : ∀ t s u, P s → u ∈ support ((impl t).run s) → P u.2) :
    ∀ {α : Type} (oa : OracleComp RomSpec α) (s : TrackState) (w : α × TrackState),
      P s → w ∈ support ((simulateQ impl oa).run s) → P w.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s w hs hw
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact hs
  | query_bind t k ih =>
    intro s w hs hw
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hw
    obtain ⟨u, hu, hw⟩ := hw
    exact ih u.1 u.2 w (hstep t s u hs hu) hw

theorem positionBinding_rom
    (A : OracleComp RomSpec
      (DigestBytes × Fin cellsPerRow × Cell × List DigestBytes × Cell × List DigestBytes))
    (Q : ℕ) (hQ : QueryCostAtMost (A >>= posBindingPostH) romHashWeight Q) :
    Pr{let b ← romRun (A >>= posBindingPostH)}[b = true] ≤ (Q : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  rw [← map_fst_run_trackCollImpl, prEvent_map]
  have himp : ∀ z ∈ support ((simulateQ trackCollImpl (A >>= posBindingPostH)).run TrackState.init),
      z.1 = true → z.2.bad = true := by
    intro z hz hwin
    by_contra hnb
    have hnb' : z.2.bad = false := Bool.eq_false_iff.mpr hnb
    have hcoll : LogGoodColl z.2.log :=
      support_track_inv trackCollImpl support_trackColl_good_step _ TrackState.init z
        (fun _ ↦ trivial) hz hnb'
    simp only [posBindingPostH, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w₀, _, w₁, hw₁, w₂, hw₂, rfl⟩ := hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    obtain ⟨⟨hne, hb1⟩, hb2⟩ := hwin
    obtain ⟨hlen1, l₁, hl₁, hc₁⟩ := verifyCellH_records trackCollImpl support_trackColl_step
      support_trackColl_hRom _ _ _ _ _ _ hw₁ hb1
    obtain ⟨hlen2, l₂, hl₂, hc₂⟩ := verifyCellH_records trackCollImpl support_trackColl_step
      support_trackColl_hRom _ _ _ _ _ _ hw₂ hb2
    have hgrow := support_track_extends trackCollImpl support_trackColl_step _ _ _ hw₂
    have hl₁' := mem_of_logExtends hgrow hl₁
    have hc₁' := climbInLog_mono hgrow hc₁
    have hleafEq : l₁ = l₂ := climbInLog_unique hcoll (hlen1.trans hlen2.symm) hc₁' hc₂
    subst hleafEq
    have hkeyEq := log_no_collision hcoll hl₁' hl₂
    exact hne (cellBytes_injective (List.append_cancel_left hkeyEq))
  refine (prEvent_mono_of_support _ _ _ himp).trans ?_
  have hbud := prEvent_run_bad_le trackCollImpl (fun s ↦ s.bad = true) (fun _ ↦ True)
    romHashWeight (fun s ↦ s.log.length) Q ((Q : ℝ≥0∞) / 2 ^ 256)
    (fun _ _ _ _ _ ↦ trivial)
    (fun t s _ z hz ↦ by
      rcases t with n | m
      · simp [trackCollImpl, StateT.run_monadLift] at hz
        obtain ⟨_, rfl⟩ := hz; exact Nat.le_add_right _ _
      · simp only [trackCollImpl, StateT.run_mk] at hz
        cases hl : logLookup s.log m with
        | some d =>
          rw [hl] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact Nat.le_add_right _ _
        | none =>
          rw [hl] at hz
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨d, _, rfl⟩ := hz
          simp only [List.length_cons, romHashWeight]
          omega)
    (fun t s _ hnb hsize ↦ by
      have hbf : s.bad = false := Bool.eq_false_iff.mpr hnb
      rcases t with n | m
      · have h0 : Pr{let z ← (trackCollImpl (.inl n)).run s}[z.2.bad = true] = 0 := by
          refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_
          simp [trackCollImpl, StateT.run_monadLift] at hz
          obtain ⟨_, rfl⟩ := hz; exact hnb
        rw [h0]; exact bot_le
      · simp only [trackCollImpl, StateT.run_mk]
        cases hl : logLookup s.log m with
        | some d =>
          simp [hbf]
        | none =>
          simp only [hbf, Bool.false_or, romHashWeight, Nat.cast_one, one_mul]
          refine (prEvent_track_step ($ᵗ DigestBytes : ProbComp DigestBytes)
            (fun d ↦ ⟨(m, d) :: s.log, decide (d ∈ s.log.map Prod.snd)⟩)
            (fun d ↦ d ∈ s.log.map Prod.snd) (fun d ↦ by simp)).trans_le ?_
          refine prEvent_uniform_mem_le (s.log.map Prod.snd) Q ?_
          simp only [List.length_map, romHashWeight] at hsize ⊢
          omega)
    (A >>= posBindingPostH) Q hQ TrackState.init trivial (by simp [TrackState.init])
  simp only [TrackState.init, Bool.false_eq_true, ↓reduceIte, zero_add] at hbud
  refine hbud.trans (le_of_eq ?_)
  rw [mul_div_assoc', sq]

/-! ## Step 2: Batch committed membership soundness in ROM -/

/-- Recursive tree-membership predicate: a depth-`d` Merkle subtree with leaves `leafAt` (for
`0 ≤ i < 2^d`) and root `root` is completely recorded in `log`. -/
def SubtreeInLog (log : List (List UInt8 × DigestBytes)) :
    ℕ → (ℕ → Cell) → DigestBytes → Prop
  | 0, leafAt, root => (merkleLeafDomain ++ cellBytes (leafAt 0), root) ∈ log
  | d + 1, leafAt, root =>
    ∃ l r, (merkleNodeDomain ++ l.toList ++ r.toList, root) ∈ log ∧
      SubtreeInLog log d (fun i ↦ leafAt i) l ∧
      SubtreeInLog log d (fun i ↦ leafAt (2 ^ d + i)) r

theorem subtreeInLog_mono {l₁ l₂ : List (List UInt8 × DigestBytes)} (h : LogExtends l₁ l₂) :
    ∀ {d leafAt root}, SubtreeInLog l₁ d leafAt root → SubtreeInLog l₂ d leafAt root
  | 0, _, _, hm => mem_of_logExtends h hm
  | _ + 1, _, _, ⟨l, r, hnode, hl, hr⟩ =>
    ⟨l, r, mem_of_logExtends h hnode, subtreeInLog_mono h hl, subtreeInLog_mono h hr⟩

/-- `merkleRootH` over `blobLeafH` records a `SubtreeInLog` in `trackMemImpl`. -/
private theorem merkleRootH_subtreeInLog (r : ℕ) :
    ∀ (d : ℕ) (nodeAt : ℕ → OracleComp RomSpec DigestBytes) (leafAt : ℕ → Cell),
      (∀ i s z, z ∈ support ((simulateQ (trackMemImpl r) (nodeAt i)).run s) →
        SubtreeInLog z.2.log 0 (fun _ ↦ leafAt i) z.1) →
      ∀ (s : TrackState) (z : DigestBytes × TrackState),
        z ∈ support ((simulateQ (trackMemImpl r) (merkleRootH hRom d nodeAt)).run s) →
        SubtreeInLog z.2.log d leafAt z.1 := by
  have hgen : ∀ (d k : ℕ) (nodeAt : ℕ → OracleComp RomSpec DigestBytes) (leafAt : ℕ → Cell),
      (∀ i s z, z ∈ support ((simulateQ (trackMemImpl r) (nodeAt i)).run s) →
        SubtreeInLog z.2.log k (fun j ↦ leafAt (i * 2 ^ k + j)) z.1) →
      ∀ (s : TrackState) (z : DigestBytes × TrackState),
        z ∈ support ((simulateQ (trackMemImpl r) (merkleRootH hRom d nodeAt)).run s) →
        SubtreeInLog z.2.log (d + k) leafAt z.1 := by
    intro d
    induction d with
    | zero =>
      intro k nodeAt leafAt hleaf s z hz
      simpa using hleaf 0 s z hz
    | succ d ih =>
      intro k nodeAt leafAt hleaf s z hz
      have hup : ∀ i s' z',
          z' ∈ support ((simulateQ (trackMemImpl r) (merkleLevelUpH hRom nodeAt i)).run s') →
          SubtreeInLog z'.2.log (k + 1) (fun j ↦ leafAt (i * 2 ^ (k + 1) + j)) z'.1 := by
        intro i s' z' hz'
        simp only [merkleLevelUpH, nodeHashH, simulateQ_bind, StateT.run_bind,
          mem_support_bind_iff] at hz'
        obtain ⟨wa, hwa, wb, hwb, hnode⟩ := hz'
        have ha := hleaf (2 * i) s' wa hwa
        have hb := hleaf (2 * i + 1) wa.2 wb hwb
        have hnodeMem := support_trackMem_hRom r _ wb.2 z' hnode
        have hgb := support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwb
        have hgn := support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hnode
        refine ⟨wa.1, wb.1, hnodeMem, ?_, ?_⟩
        · have ha' := subtreeInLog_mono (logExtends_trans hgb hgn) ha
          convert ha' using 2
          funext j
          rw [pow_succ]; ring_nf
        · have hb' := subtreeInLog_mono hgn hb
          convert hb' using 2
          funext j
          rw [pow_succ]; ring_nf
      have hres := ih (k + 1) (merkleLevelUpH hRom nodeAt) leafAt hup s z hz
      rwa [show d + (k + 1) = d + 1 + k by omega] at hres
  intro d nodeAt leafAt hleaf s z hz
  have h0 := hgen d 0 nodeAt leafAt (fun i s z hz ↦ by
    have h1 := hleaf i s z hz
    simp only [pow_zero, mul_one]
    exact h1) s z hz
  simpa using h0

/-- In a causally ordered log `pre ++ suf`, if `SubtreeInLog (pre ++ suf) d leafAt root` and the
entry producing `root` is in `suf`, then the entire subtree lies in `suf`! -/
theorem subtreeInLog_in_suf_of_root_in_suf {rm : ℕ} :
    ∀ {d : ℕ} {pre suf : List (List UInt8 × DigestBytes)} {leafAt : ℕ → Cell} {root : DigestBytes},
      LogGoodMem rm (pre ++ suf) →
      SubtreeInLog (pre ++ suf) d leafAt root →
      (∃ key, (key, root) ∈ suf) →
      SubtreeInLog suf d leafAt root
  | 0, pre, suf, leafAt, root, hgood, hm, ⟨key, hkey⟩ => by
    have hcoll := logGoodColl_of_mem hgood
    have heq := log_no_collision hcoll hm (List.mem_append_right pre hkey)
    rwa [← heq] at hkey
  | d + 1, pre, suf, leafAt, root, hgood, ⟨l, r, hnode, hl, hr⟩, ⟨key, hkey⟩ => by
    have hcoll := logGoodColl_of_mem hgood
    have heq := log_no_collision hcoll hnode (List.mem_append_right pre hkey)
    subst heq
    obtain ⟨suf₁, suf₂, hsuf⟩ := List.append_of_mem hkey
    have hsplit : pre ++ suf = (pre ++ suf₁) ++ (merkleNodeDomain ++ l.toList ++ r.toList, root) :: suf₂ := by
      rw [hsuf, ← List.append_assoc]
    rw [hsplit] at hgood
    obtain ⟨hl_m, hr_m⟩ := mem_mentionedInKey_node rm l r
    have hl_ent : ∃ kl, (kl, l) ∈ pre ++ suf := by
      cases d with
      | zero => exact ⟨_, hl⟩
      | succ d' => obtain ⟨_, _, hn, _, _⟩ := hl; exact ⟨_, hn⟩
    have hr_ent : ∃ kr, (kr, r) ∈ pre ++ suf := by
      cases d with
      | zero => exact ⟨_, hr⟩
      | succ d' => obtain ⟨_, _, hn, _, _⟩ := hr; exact ⟨_, hn⟩
    obtain ⟨kl, hkl⟩ := hl_ent
    obtain ⟨kr, hkr⟩ := hr_ent
    rw [hsplit] at hkl hkr
    have hkl_suf2 : (kl, l) ∈ suf₂ := mem_suf_of_mentioned hgood hl_m hkl
    have hkr_suf2 : (kr, r) ∈ suf₂ := mem_suf_of_mentioned hgood hr_m hkr
    have hkl_suf : (kl, l) ∈ suf := by rw [hsuf]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hkl_suf2)
    have hkr_suf : (kr, r) ∈ suf := by rw [hsuf]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hkr_suf2)
    rw [← hsplit] at hgood
    exact ⟨l, r, hkey,
      subtreeInLog_in_suf_of_root_in_suf hgood hl ⟨kl, hkl_suf⟩,
      subtreeInLog_in_suf_of_root_in_suf hgood hr ⟨kr, hkr_suf⟩⟩

/-- In a collision-free log, `extractLeaves` recovers the exact list of `2^d` leaves of any
`SubtreeInLog`. -/
theorem extractLeaves_of_subtreeInLog {log : List (List UInt8 × DigestBytes)} (hcoll : LogGoodColl log) :
    ∀ {d : ℕ} {leafAt : ℕ → Cell} {root : DigestBytes},
      SubtreeInLog log d leafAt root →
      extractLeaves log d root = some (List.ofFn fun i : Fin (2 ^ d) ↦ leafAt i.val)
  | 0, leafAt, root, hmem => by
    unfold extractLeaves
    rw [logFindPreimage_eq_of_mem hcoll hmem]
    have htake : (merkleLeafDomain ++ cellBytes (leafAt 0)).take 4 = merkleLeafDomain :=
      List.take_left' (by rfl)
    have hlen : (merkleLeafDomain ++ cellBytes (leafAt 0)).length = 2052 := by
      rw [List.length_append, cellBytes_length]; rfl
    have hdrop : (merkleLeafDomain ++ cellBytes (leafAt 0)).drop 4 = cellBytes (leafAt 0) :=
      List.drop_left' (by rfl)
    simp only [htake, hlen, and_self, ↓reduceIte, hdrop, decodeCell_cellBytes]
    rfl
  | d + 1, leafAt, root, ⟨l, r, hnode, hl, hr⟩ => by
    unfold extractLeaves
    rw [logFindPreimage_eq_of_mem hcoll hnode]
    simp only [parseNodeDigests_node]
    rw [extractLeaves_of_subtreeInLog hcoll hl, extractLeaves_of_subtreeInLog hcoll hr]
    simp only [Option.some.injEq]
    refine List.ext_getElem (by simp [pow_succ]; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn]
    by_cases hlt : i < 2 ^ d
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      omega

theorem extractBlob_of_subtreeInLog {log : List (List UInt8 × DigestBytes)} (hcoll : LogGoodColl log)
    {row : Row} {root : DigestBytes}
    (hsub : SubtreeInLog log merkleDepth (fun i ↦ if h : i < cellsPerRow then rowCell row ⟨i, h⟩ else fun _ ↦ 0) root) :
    extractBlob log root = some row := by
  unfold extractBlob
  rw [extractLeaves_of_subtreeInLog hcoll hsub]
  dsimp only
  have hlen : (List.ofFn fun i : Fin (2 ^ merkleDepth) ↦
      if h : i.val < cellsPerRow then rowCell row ⟨i.val, h⟩ else fun _ ↦ 0).length = cellsPerRow := by
    rw [List.length_ofFn]; rfl
  simp only [hlen, ↓reduceDIte]
  congr 1
  funext b
  simp only [rowOfCells, List.getElem_ofFn, cellSymbols]
  have hb : b.val < 16384 := b.isLt
  have hlt : b.val / 128 < 128 := by omega
  simp only [hlt, ↓reduceDIte, rowCell, cellSymbols]
  congr 1
  exact Fin.ext (Nat.div_add_mod b.val 128)

/-- `mapFinM` over `blobRootH` records a `SubtreeInLog` for every blob `i : Fin r`. -/
private theorem mapFinM_blobRootH_records (rm : ℕ) :
    ∀ {r : ℕ} (blobs : Fin r → Row) (s : TrackState) (z : List DigestBytes × TrackState),
      z ∈ support ((simulateQ (trackMemImpl rm) (mapFinM fun i ↦ blobRootH hRom (blobs i))).run s) →
      ∃ hlen : z.1.length = r,
        ∀ (i : Fin r),
          SubtreeInLog z.2.log merkleDepth
            (fun j ↦ if h : j < cellsPerRow then rowCell (blobs i) ⟨j, h⟩ else fun _ ↦ 0)
            (z.1[i.val]'(hlen ▸ i.isLt))
  | 0, _, _, z, hz => by
    simp only [mapFinM, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, fun i ↦ Fin.elim0 i⟩
  | r + 1, blobs, s, z, hz => by
    simp only [mapFinM, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
    have hhd : SubtreeInLog w₁.2.log merkleDepth
        (fun j ↦ if h : j < cellsPerRow then rowCell (blobs 0) ⟨j, h⟩ else fun _ ↦ 0) w₁.1 := by
      refine merkleRootH_subtreeInLog rm merkleDepth (blobLeafH hRom (blobs 0))
        (fun j ↦ if h : j < cellsPerRow then rowCell (blobs 0) ⟨j, h⟩ else fun _ ↦ 0)
        (fun j s' z' hz' ↦ ?_) s w₁ hw₁
      unfold blobLeafH at hz'
      split_ifs at hz' with hj
      · simpa [SubtreeInLog, hj] using support_trackMem_hRom rm _ _ _ hz'
      · simpa [SubtreeInLog, hj] using support_trackMem_hRom rm _ _ _ hz'
    obtain ⟨hlen, htl⟩ := mapFinM_blobRootH_records rm (fun i : Fin r ↦ blobs i.succ) w₁.2 w₂ hw₂
    have hgrow := support_track_extends (trackMemImpl rm) (support_trackMem_step rm) _ _ _ hw₂
    refine ⟨by simp [hlen], fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa using subtreeInLog_mono hgrow hhd
    · simpa using htl i'

private theorem hRom_cost_hash (m : List UInt8) :
    QueryCostAtMost (hRom m) romHashWeight 1 :=
  isWeightBound_query (spec := RomSpec) romHashWeight (.inr m)

private theorem hRom_cost_perm (m : List UInt8) (c : ℕ) (hc : m.length / 136 + 1 = c) :
    QueryCostAtMost (hRom m) romPermWeight c := by
  have h := isWeightBound_query (spec := RomSpec) romPermWeight (.inr m)
  change QueryCostAtMost (hRom m) romPermWeight (m.length / 136 + 1) at h
  rwa [hc] at h

private theorem hRom_cost_chal_zero (m : List UInt8) (h : m.take 4 ≠ challengeDomain) :
    QueryCostAtMost (hRom m) romChalWeight 0 := by
  have hb := isWeightBound_query (spec := RomSpec) romChalWeight (.inr m)
  change QueryCostAtMost (hRom m) romChalWeight (if m.take 4 = challengeDomain then 1 else 0) at hb
  rwa [ite_eq_right h] at hb

private theorem hRom_cost_chal_one (m : List UInt8) (h : m.take 4 = challengeDomain) :
    QueryCostAtMost (hRom m) romChalWeight 1 := by
  have hb := isWeightBound_query (spec := RomSpec) romChalWeight (.inr m)
  change QueryCostAtMost (hRom m) romChalWeight (if m.take 4 = challengeDomain then 1 else 0) at hb
  simpa only [h, ↓reduceIte] using hb

/-- Cost of `blobRootH` in `romHashWeight` (`255`), `romPermWeight` (`2,175`), and `romChalWeight` (`0`). -/
private theorem rom_blobRootH_cost (row : Row) :
    QueryCostAtMost (blobRootH hRom row) romHashWeight 255 ∧
    QueryCostAtMost (blobRootH hRom row) romPermWeight 2175 ∧
    QueryCostAtMost (blobRootH hRom row) romChalWeight 0 := by
  have hmerkle : ∀ (d : ℕ) (nodeAt : ℕ → OracleComp RomSpec DigestBytes) (hc lc : ℕ),
      (∀ i, QueryCostAtMost (nodeAt i) romHashWeight hc) →
      (∀ i, QueryCostAtMost (nodeAt i) romPermWeight lc) →
      (∀ i, QueryCostAtMost (nodeAt i) romChalWeight 0) →
      QueryCostAtMost (merkleRootH hRom d nodeAt) romHashWeight (2 ^ d * hc + (2 ^ d - 1)) ∧
      QueryCostAtMost (merkleRootH hRom d nodeAt) romPermWeight (2 ^ d * lc + (2 ^ d - 1)) ∧
      QueryCostAtMost (merkleRootH hRom d nodeAt) romChalWeight 0 := by
    intro d
    induction d with
    | zero => intro nodeAt hc lc h0 h1 h2; simpa [merkleRootH] using ⟨h0 0, h1 0, h2 0⟩
    | succ d ih =>
      intro nodeAt hc lc h0 h1 h2
      have hup0 : ∀ i, QueryCostAtMost (merkleLevelUpH hRom nodeAt i) romHashWeight (2 * hc + 1) := fun i ↦ by
        unfold merkleLevelUpH nodeHashH
        exact ((h0 (2 * i)).bind fun a ↦ (h0 (2 * i + 1)).bind fun b ↦ hRom_cost_hash _).mono (by omega)
      have hup1 : ∀ i, QueryCostAtMost (merkleLevelUpH hRom nodeAt i) romPermWeight (2 * lc + 1) := fun i ↦ by
        unfold merkleLevelUpH nodeHashH
        refine ((h1 (2 * i)).bind fun a ↦ (h1 (2 * i + 1)).bind fun b ↦
          hRom_cost_perm _ 1 (by simp [merkleNodeDomain, a.length_toList, b.length_toList])).mono (by omega)
      have hup2 : ∀ i, QueryCostAtMost (merkleLevelUpH hRom nodeAt i) romChalWeight 0 := fun i ↦ by
        unfold merkleLevelUpH nodeHashH
        refine (h2 (2 * i)).bind fun a ↦ (h2 (2 * i + 1)).bind fun b ↦
          hRom_cost_chal_zero _ (by rw [List.append_assoc, List.take_left' (by rfl)]; decide)
      obtain ⟨r0, r1, r2⟩ := ih (merkleLevelUpH hRom nodeAt) (2 * hc + 1) (2 * lc + 1) hup0 hup1 hup2
      have hpow : ∀ c : ℕ, 2 ^ d * (2 * c + 1) + (2 ^ d - 1) = 2 ^ (d + 1) * c + (2 ^ (d + 1) - 1) := fun c ↦ by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [pow_succ, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 ^ d) 2]; omega
      exact ⟨by rwa [hpow hc] at r0, by rwa [hpow lc] at r1, r2⟩
  refine hmerkle merkleDepth (blobLeafH hRom row) 1 16 ?_ ?_ ?_
  · intro j
    unfold blobLeafH cellLeafH
    split_ifs <;> exact hRom_cost_hash _
  · intro j
    unfold blobLeafH cellLeafH
    split_ifs <;> exact hRom_cost_perm _ 16 (by rw [List.length_append, cellBytes_length]; rfl)
  · intro j
    unfold blobLeafH cellLeafH
    split_ifs <;> exact hRom_cost_chal_zero _ (by rw [List.take_left' (by rfl)]; decide)

private theorem rom_mapFinM_blobRootH_cost {r : ℕ} (blobs : Fin r → Row) :
    QueryCostAtMost (mapFinM fun i ↦ blobRootH hRom (blobs i)) romHashWeight (255 * r) ∧
    QueryCostAtMost (mapFinM fun i ↦ blobRootH hRom (blobs i)) romPermWeight (2175 * r) ∧
    QueryCostAtMost (mapFinM fun i ↦ blobRootH hRom (blobs i)) romChalWeight 0 := by
  induction r with
  | zero => exact ⟨isWeightBound_pure _ _ _, isWeightBound_pure _ _ _, isWeightBound_pure _ _ _⟩
  | succ r ih =>
    unfold mapFinM
    obtain ⟨h0, h1, h2⟩ := rom_blobRootH_cost (blobs 0)
    obtain ⟨t0, t1, t2⟩ := ih (fun i ↦ blobs i.succ)
    refine ⟨?_, ?_, ?_⟩
    · exact (h0.bind fun _ ↦ t0.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)
    · exact (h1.bind fun _ ↦ t1.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (by omega)
    · simpa using (h2.bind fun _ ↦ t2.bind fun _ ↦ isWeightBound_pure _ _ 0)

private theorem mapFinM_length_support {r : ℕ} (blobs : Fin r → Row) (xs : List DigestBytes)
    (hxs : xs ∈ support (mapFinM fun i ↦ blobRootH hRom (blobs i))) : xs.length = r := by
  induction r generalizing xs with
  | zero =>
    simp only [mapFinM, support_pure, Set.mem_singleton_iff] at hxs
    subst hxs; rfl
  | succ r ih =>
    simp only [mapFinM, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hxs
    obtain ⟨_, _, tl, htl, rfl⟩ := hxs
    simp [ih (fun i ↦ blobs i.succ) tl htl]

theorem rom_relationH_cost {r : ℕ} (roots : Fin r → DigestBytes) (blobs : Fin r → Row) :
    QueryCostAtMost (relationH hRom roots blobs) romHashWeight (relationHashCalls r) ∧
    QueryCostAtMost (relationH hRom roots blobs) romPermWeight (leanDA.Model.relationCalls r) ∧
    QueryCostAtMost (relationH hRom roots blobs) romChalWeight 1 := by
  unfold relationH
  have hbatch : ∀ l : List DigestBytes, l.length = r →
      QueryCostAtMost (batchCommitmentH hRom l) romHashWeight 1 ∧
      QueryCostAtMost (batchCommitmentH hRom l) romPermWeight ((32 * r + 12) / 136 + 1) ∧
      QueryCostAtMost (batchCommitmentH hRom l) romChalWeight 0 := fun l hl ↦ by
    unfold batchCommitmentH
    have hlen : (blobBatchDomain ++ encodeRootsBytes l).length = 32 * r + 12 := by
      rw [List.length_append, encodeRootsBytes_length, hl]; dsimp [blobBatchDomain]; omega
    exact ⟨hRom_cost_hash _,
           hRom_cost_perm _ _ (by rw [hlen]),
           hRom_cost_chal_zero _ (by rw [List.take_left' (by rfl)]; decide)⟩
  have hchal : QueryCostAtMost (challengeSeedH hRom (List.ofFn roots)) romHashWeight 1 ∧
      QueryCostAtMost (challengeSeedH hRom (List.ofFn roots)) romPermWeight
        ((32 * r + 12) / 136 + 1) ∧
      QueryCostAtMost (challengeSeedH hRom (List.ofFn roots)) romChalWeight 1 := by
    unfold challengeSeedH
    have hlen : (challengeDomain ++ encodeRootsBytes (List.ofFn roots)).length = 32 * r + 12 := by
      rw [List.length_append, encodeRootsBytes_length, List.length_ofFn]; dsimp [challengeDomain]; omega
    exact ⟨hRom_cost_hash _,
           hRom_cost_perm _ _ (by rw [hlen]),
           hRom_cost_chal_one _ (List.take_left' (by rfl))⟩
  obtain ⟨hb0, hb1, hb2⟩ := hbatch (List.ofFn roots) (List.length_ofFn)
  obtain ⟨hm0, hm1, hm2⟩ := rom_mapFinM_blobRootH_cost blobs
  refine ⟨?_, ?_, ?_⟩
  · refine (hb0.bind fun _ ↦ hchal.1.bind fun _ ↦
      hm0.bind_of_support fun xs hxs ↦
        (hbatch xs (mapFinM_length_support blobs xs hxs)).1.bind fun _ ↦
          isWeightBound_pure _ _ 0).mono ?_
    unfold relationHashCalls; omega
  · refine (hb1.bind fun _ ↦ hchal.2.1.bind fun _ ↦
      hm1.bind_of_support fun xs hxs ↦
        (hbatch xs (mapFinM_length_support blobs xs hxs)).2.1.bind fun _ ↦
          isWeightBound_pure _ _ 0).mono ?_
    unfold leanDA.Model.relationCalls; omega
  · refine (hb2.bind fun _ ↦ hchal.2.2.bind fun _ ↦
      hm2.bind_of_support fun xs hxs ↦
        (hbatch xs (mapFinM_length_support blobs xs hxs)).2.2.bind fun _ ↦
          isWeightBound_pure _ _ 0).mono (by omega)

/-- **ROM batch committed membership soundness**: for any batch size `r` and any ROM adversary making
at most `Q` random-oracle queries to `H`, producing `(roots, blobs)` with either a non-codeword blob
or a declared-root mismatch passing `relationH` succeeds with probability at most
`(r + 3) * (Q + 255 * r + 3)^2 / 2^256 + (Q + 1) * (2^13 - 1)^2 / 2^256`. -/
def memPostH {r : ℕ} (out : (Fin r → DigestBytes) × (Fin r → Row)) :
    OracleComp RomSpec (leanDA.Model.MembershipResult r) := do
  let res ← relationH hRom out.1 out.2
  pure ⟨res.1, decide (res.2 = List.ofFn out.1), out.2⟩

private theorem prEvent_badChal_le (badRow : Row) (hbadNc : ¬ IsCodeword badRow) :
    Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
      (rowMembershipCheck (challengesOfSeed (digestOfBytes d)).1 badRow &&
       rowMembershipCheck (challengesOfSeed (digestOfBytes d)).2 badRow) = true] ≤
      ((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  have hsub := card_bad_seed_le (r := 1) (blobs := fun _ ↦ badRow) (fun h ↦ hbadNc (h 0))
  have hle : Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
      (rowMembershipCheck (challengesOfSeed (digestOfBytes d)).1 badRow &&
       rowMembershipCheck (challengesOfSeed (digestOfBytes d)).2 badRow) = true] ≤
      Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
        batchMembershipCheck (challengesOfSeed (digestOfBytes d)).1
          (challengesOfSeed (digestOfBytes d)).2 (fun _ : Fin 1 ↦ badRow) = true] := by
    refine prEvent_mono_of_support _ _ _ fun d _ hd ↦ ?_
    rw [Bool.and_eq_true] at hd
    rw [batchMembershipCheck_eq_true]
    intro _; exact hd
  refine hle.trans ?_
  rw [SampleableType.prEvent_uniformSample, card_digestBytes]
  have hcast : (((2 ^ 13 - 1) ^ 2 : ℕ) : ℝ≥0∞) = ((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 := by
    rw [Nat.cast_pow]
  rw [← hcast, Nat.cast_pow, Nat.cast_ofNat]
  gcongr

theorem membershipSoundness_rom (r : ℕ)
    (A : OracleComp RomSpec ((Fin r → DigestBytes) × (Fin r → Row)))
    (Q : ℕ) (hQ : QueryCostAtMost A romHashWeight Q) :
    Pr{let out ← romRun (A >>= memPostH)}[
        out.accepted = true ∧ (¬ IsCodewordBatch out.blobs ∨ out.rootsMatch = false)] ≤
      ((r + 3 : ℕ) : ℝ≥0∞) * ((Q + relationHashCalls r : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256 +
        ((Q + 1 : ℕ) : ℝ≥0∞) * (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256) := by
  rw [← map_fst_run_trackMemImpl r, prEvent_map]
  set K : ℕ := Q + relationHashCalls r
  -- Step 1: deterministic implication `win → z.2.bad = true`
  have himp : ∀ z ∈ support ((simulateQ (trackMemImpl r) (A >>= memPostH)).run TrackState.init),
      (z.1.accepted = true ∧ (¬ IsCodewordBatch z.1.blobs ∨ z.1.rootsMatch = false)) → z.2.bad = true := by
    intro z hz ⟨hacc, hbad⟩
    by_contra hnb
    have hnb' : z.2.bad = false := Bool.eq_false_iff.mpr hnb
    have hgood : LogGoodMem r z.2.log :=
      support_track_inv (trackMemImpl r) (support_trackMem_good_step r) _ TrackState.init z
        (fun _ ↦ trivial) hz hnb'
    have hcoll : LogGoodColl z.2.log := logGoodColl_of_mem hgood
    simp only [memPostH, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨wA, _, wAcc, hwAcc, hzeq⟩ := hz
    simp only [relationH, batchCommitmentH, challengeSeedH, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hwAcc
    obtain ⟨wExp, hwExp, wSeed, hwSeed, wRoots, hwRoots, wAct, hwAct, haccEq⟩ := hwAcc
    rcases z with ⟨⟨zAcc, zMatch, zBlobs⟩, zs⟩
    rcases Prod.mk.inj hzeq with ⟨hzRes, hzs⟩
    rcases Prod.mk.inj haccEq with ⟨hwAcc1, hwAcc2⟩
    subst hzs
    dsimp only at hacc hbad hgood hcoll
    rw [hwAcc2] at hgood hcoll
    have hzAcc : zAcc = wAcc.1.1 := congrArg leanDA.Model.MembershipResult.accepted hzRes
    have hzMatch : zMatch = decide (wAcc.1.2 = List.ofFn wA.1.1) :=
      congrArg leanDA.Model.MembershipResult.rootsMatch hzRes
    have hzBlobs : zBlobs = wA.1.2 := congrArg leanDA.Model.MembershipResult.blobs hzRes
    subst hzBlobs
    rw [hzAcc, hwAcc1] at hacc
    rw [hzMatch, hwAcc1] at hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hbatchEq, hmemCheck⟩ := hacc
    have hgrowExp := logExtends_trans
      (support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwSeed)
      (logExtends_trans
        (support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwRoots)
        (support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwAct))
    have hgrowSeed := logExtends_trans
      (support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwRoots)
      (support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwAct)
    have hgrowRoots := support_track_extends (trackMemImpl r) (support_trackMem_step r) _ _ _ hwAct
    have hmExp : (blobBatchDomain ++ encodeRootsBytes (List.ofFn wA.1.1), wExp.1) ∈ wAct.2.log :=
      mem_of_logExtends hgrowExp (support_trackMem_hRom r _ _ _ hwExp)
    have hmSeed : (challengeDomain ++ encodeRootsBytes (List.ofFn wA.1.1), wSeed.1) ∈ wAct.2.log :=
      mem_of_logExtends hgrowSeed (support_trackMem_hRom r _ _ _ hwSeed)
    have hmAct : (blobBatchDomain ++ encodeRootsBytes wRoots.1, wAct.1) ∈ wAct.2.log :=
      support_trackMem_hRom r _ _ _ hwAct
    rw [hbatchEq] at hmAct
    have hrootsEq : wRoots.1 = List.ofFn wA.1.1 :=
      encodeRootsBytes_injective (List.append_cancel_left (log_no_collision hcoll hmAct hmExp))
    rcases hbad with hnc | hnm
    swap
    · simp [hrootsEq] at hnm
    obtain ⟨hlenRoots, hsubtrees⟩ := mapFinM_blobRootH_records r wA.1.2 wSeed.2 wRoots hwRoots
    set qChal := challengeDomain ++ encodeRootsBytes (List.ofFn wA.1.1)
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmSeed
    have hgoodSplit : LogGoodMem r (pre ++ (qChal, wSeed.1) :: suf) := hsplit ▸ hgood
    have hgoodAt : LogGoodMem r ((qChal, wSeed.1) :: suf) := logGoodMem_suffix hgoodSplit
    have hnoBadChal : isBadChalAnswer r suf qChal wSeed.1 = false := hgoodAt.2.2.1
    have hcollSuf : LogGoodColl suf := logGoodColl_of_mem hgoodAt.2.2.2
    have hextract : ∀ i : Fin r, extractBlob suf (wA.1.1 i) = some (wA.1.2 i) := fun i ↦ by
      have hsub := subtreeInLog_mono hgrowRoots (hsubtrees i)
      have hrootEq : wRoots.1[i.val]'(hlenRoots ▸ i.isLt) = wA.1.1 i := by
        have hq := congrArg (fun l : List DigestBytes ↦ l[i.val]?) hrootsEq
        rw [List.getElem?_eq_getElem (hlenRoots ▸ i.isLt), List.getElem?_ofFn] at hq
        simp only [i.isLt, ↓reduceDIte, Option.some.injEq] at hq
        exact hq
      rw [hrootEq] at hsub
      have hment_i : wA.1.1 i ∈ mentionedInKey r qChal := by
        simpa [List.length_ofFn] using
          mem_mentionedInKey_roots challengeDomain (Or.inr rfl) (List.ofFn wA.1.1) (wA.1.1 i)
            (by simp)
      have hrootEnt : ∃ kr, (kr, wA.1.1 i) ∈ pre ++ (qChal, wSeed.1) :: suf := by
        rw [← hsplit]
        obtain ⟨l, r', hn, _, _⟩ := hsub
        exact ⟨_, hn⟩
      obtain ⟨kr, hkr⟩ := hrootEnt
      have hkr_suf : (kr, wA.1.1 i) ∈ suf := mem_suf_of_mentioned hgoodSplit hment_i hkr
      have hsub_suf : SubtreeInLog suf merkleDepth
          (fun j ↦ if h : j < cellsPerRow then rowCell (wA.1.2 i) ⟨j, h⟩ else fun _ ↦ 0) (wA.1.1 i) := by
        have hgood' : LogGoodMem r ((pre ++ [(qChal, wSeed.1)]) ++ suf) := by
          simpa [List.append_assoc] using hgoodSplit
        have hsub' : SubtreeInLog ((pre ++ [(qChal, wSeed.1)]) ++ suf) merkleDepth
            (fun j ↦ if h : j < cellsPerRow then rowCell (wA.1.2 i) ⟨j, h⟩ else fun _ ↦ 0) (wA.1.1 i) := by
          simpa [List.append_assoc, ← hsplit] using hsub
        exact subtreeInLog_in_suf_of_root_in_suf hgood' hsub' ⟨kr, hkr_suf⟩
      exact extractBlob_of_subtreeInLog hcollSuf hsub_suf
    have hnc' : ∃ i₀ : Fin r, ¬ IsCodeword (wA.1.2 i₀) := by
      unfold IsCodewordBatch at hnc; push Not at hnc; exact hnc
    obtain ⟨i₀, hi₀⟩ := hnc'
    have hparseQ : parseRootsList r qChal = List.ofFn wA.1.1 := by
      simpa [List.length_ofFn] using
        parseRootsList_roots challengeDomain (Or.inr rfl) (List.ofFn wA.1.1)
    obtain ⟨badRow, hbadRow⟩ := firstNonCodeword_isSome_of_mem suf (List.ofFn wA.1.1) (wA.1.1 i₀)
      (wA.1.2 i₀) (by simp) (hextract i₀) hi₀
    obtain ⟨rootBad, hrootBadMem, hrootBadExt⟩ := firstNonCodeword_mem suf (List.ofFn wA.1.1) badRow hbadRow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrootBadMem
    have hbadRowEq : badRow = wA.1.2 j := by
      have h1 := hextract j
      rw [hrootBadExt] at h1
      exact Option.some.inj h1
    rw [batchMembershipCheck_eq_true] at hmemCheck
    have hjPass := hmemCheck j
    unfold isBadChalAnswer at hnoBadChal
    have htakeQ : qChal.take 4 = challengeDomain := List.take_left' (by rfl)
    simp only [htakeQ, ↓reduceIte, hparseQ, hbadRow, hbadRowEq] at hnoBadChal
    simp [hjPass.1, hjPass.2] at hnoBadChal
  refine (prEvent_mono_of_support _ _ _ himp).trans ?_
  -- Step 2: bound `Pr[z.2.bad = true]` via `prEvent_run_bad_le₂`!
  have hQ_hash : QueryCostAtMost (A >>= memPostH) romHashWeight K := by
    refine hQ.bind fun out ↦ ?_
    unfold memPostH
    exact (rom_relationH_cost out.1 out.2).1.bind fun _ ↦ isWeightBound_pure _ _ 0
  have hQ_chal : QueryCostAtMost (A >>= memPostH) romChalWeight (Q + 1) := by
    refine (hQ.mono_weight romChalWeight_le_hashWeight).bind fun out ↦ ?_
    unfold memPostH
    exact (rom_relationH_cost out.1 out.2).2.2.bind fun _ ↦ isWeightBound_pure _ _ 0
  have hbud := prEvent_run_bad_le₂ (trackMemImpl r) (fun s ↦ s.bad = true) (fun _ ↦ True)
    romHashWeight romChalWeight (fun s ↦ s.log.length) K
    ((((r + 3 : ℕ) : ℝ≥0∞) * (K : ℝ≥0∞)) / 2 ^ 256) (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256)
    (fun _ _ _ _ _ ↦ trivial)
    (fun t s _ z hz ↦ by
      rcases t with n | m
      · simp [trackMemImpl, StateT.run_monadLift] at hz
        obtain ⟨_, rfl⟩ := hz; exact Nat.le_add_right _ _
      · simp only [trackMemImpl, StateT.run_mk] at hz
        cases hl : logLookup s.log m with
        | some d =>
          rw [hl] at hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact Nat.le_add_right _ _
        | none =>
          rw [hl] at hz
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨d, _, rfl⟩ := hz
          simp only [List.length_cons, romHashWeight]; omega)
    (fun t s _ hnb hsize ↦ by
      have hbf : s.bad = false := Bool.eq_false_iff.mpr hnb
      rcases t with n | m
      · have h0 : Pr{let z ← (trackMemImpl r (.inl n)).run s}[z.2.bad = true] = 0 := by
          refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_
          simp [trackMemImpl, StateT.run_monadLift] at hz
          obtain ⟨_, rfl⟩ := hz; exact hnb
        rw [h0]; exact bot_le
      · simp only [trackMemImpl, StateT.run_mk]
        cases hl : logLookup s.log m with
        | some d => simp [hbf]
        | none =>
          simp only [hbf, Bool.false_or]
          have hsplitEv : Pr{let z ← (($ᵗ DigestBytes : ProbComp DigestBytes) >>= fun d ↦
                pure (d, TrackState.mk ((m, d) :: s.log)
                  (decide (d ∈ mentionedInKey r m ++ allMentioned r s.log) || isBadChalAnswer r s.log m d)))}[
                z.2.bad = true] ≤
              Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
                d ∈ mentionedInKey r m ++ allMentioned r s.log] +
              Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
                isBadChalAnswer r s.log m d = true] := by
            rw [prEvent_track_step _ _ (fun d ↦
                d ∈ mentionedInKey r m ++ allMentioned r s.log ∨ isBadChalAnswer r s.log m d = true)
              (fun d ↦ by simp)]
            exact prEvent_or_le _ _ _
          have hterm1 : Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
              d ∈ mentionedInKey r m ++ allMentioned r s.log] ≤
              (romHashWeight (.inr m) : ℝ≥0∞) * (((r + 3 : ℕ) : ℝ≥0∞) * (K : ℝ≥0∞) / 2 ^ 256) := by
            simp only [romHashWeight, Nat.cast_one, one_mul]
            have hlenLe : (mentionedInKey r m ++ allMentioned r s.log).length ≤ (r + 3) * K := by
              rw [List.length_append]
              have h1 := mentionedInKey_length_le r m
              have h2 := allMentioned_length_le r s.log
              simp only [romHashWeight] at hsize
              have h3 : (r + 2) + (r + 3) * s.log.length ≤ (r + 3) * (s.log.length + 1) := by nlinarith
              have h4 : (r + 3) * (s.log.length + 1) ≤ (r + 3) * K := Nat.mul_le_mul_left (r + 3) hsize
              omega
            have hcast : (((r + 3) * K : ℕ) : ℝ≥0∞) = ((r + 3 : ℕ) : ℝ≥0∞) * (K : ℝ≥0∞) := by
              push_cast; rfl
            rw [← hcast]
            exact prEvent_uniform_mem_le _ ((r + 3) * K) hlenLe
          have hterm2 : Pr{let d ← ($ᵗ DigestBytes : ProbComp DigestBytes)}[
              isBadChalAnswer r s.log m d = true] ≤
              (romChalWeight (.inr m) : ℝ≥0∞) * (((2 ^ 13 - 1 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 256) := by
            unfold isBadChalAnswer romChalWeight
            by_cases htake : m.take 4 = challengeDomain
            · simp only [htake, ↓reduceIte, Nat.cast_one, one_mul]
              cases hncRow : firstNonCodeword s.log (parseRootsList r m) with
              | none =>
                rw [prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ Bool.false_ne_true h]
                exact bot_le
              | some badRow =>
                exact prEvent_badChal_le badRow
                  (firstNonCodeword_not_isCodeword s.log (parseRootsList r m) badRow hncRow)
            · simp only [htake, ↓reduceIte]
              rw [prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h ↦ Bool.false_ne_true h]
              exact bot_le
          exact hsplitEv.trans (add_le_add hterm1 hterm2))
    (A >>= memPostH) K (Q + 1) hQ_hash hQ_chal TrackState.init trivial
    (by simp [TrackState.init])
  simp only [TrackState.init, Bool.false_eq_true, ↓reduceIte, zero_add] at hbud
  refine hbud.trans (le_of_eq ?_)
  rw [mul_div_assoc', ← mul_assoc, mul_comm (K : ℝ≥0∞), mul_assoc, ← sq]

end LeanDa.Rom

end
