module

public import Proof.LeanDa.Subspace

/-! # LeanDA hash inputs, byte encodings and the digests mentioned in a query -/

@[expose] public section

open LeanDa LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash Common

namespace leanDA.Proof.Quantum.Rom

/-! ## Fixed-width encodings -/

theorem toBytes_toList (d : Digest256) : d.toBytes.toList = digestBytes d := by
  simp [Digest256.toBytes, Vector.toList]

theorem toBytes_injective : Function.Injective Digest256.toBytes :=
  Function.LeftInverse.injective (g := digestOfBytes) digestOfBytes_toBytes

theorem digestBytes_vec_injective : Function.Injective (Vector.toList : DigestBytes → List UInt8) :=
  fun _ _ h ↦ Vector.toList_inj.mp h

theorem digestBytes_injective : Function.Injective digestBytes := fun a b h ↦ by
  rw [← toBytes_toList, ← toBytes_toList] at h
  exact toBytes_injective (digestBytes_vec_injective h)

theorem digestBytes_length (d : Digest256) : (digestBytes d).length = 32 := by
  rw [← toBytes_toList, Vector.length_toList]

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := LeanVM.RpmVcv.wordBytes_len w

theorem wordBytes_injective : Function.Injective wordBytes := by
  apply Function.LeftInverse.injective (g := LeanVM.RpmVcv.bytesLane)
  intro w
  simpa using LeanVM.RpmVcv.bytesLane_wordBytes_append w []

theorem f_toBytes_length (x : F) : x.toBytes.length = 16 := by
  rw [F.toBytes, List.length_append, K.toBytes, K.toBytes, wordBytes_length, wordBytes_length]

theorem f_toBytes_injective : Function.Injective F.toBytes := fun a b h ↦ by
  unfold F.toBytes K.toBytes at h
  obtain ⟨hlo, hhi⟩ := List.append_inj h (by rw [wordBytes_length, wordBytes_length])
  exact F.ext (congrArg K.ofLane (wordBytes_injective hlo))
    (congrArg K.ofLane (wordBytes_injective hhi))

theorem flatMap_injective_of_fixed_length {α β : Type} {f : α → List β} {k : ℕ} (hk : 0 < k)
    (hlen : ∀ a, (f a).length = k) (hinj : Function.Injective f) :
    Function.Injective (List.flatMap f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have he := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append, hlen] at he
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have he := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append, hlen] at he
      omega
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      obtain ⟨hxy, hxs⟩ := List.append_inj h (by rw [hlen, hlen])
      rw [hinj hxy, ih hxs]

private theorem flatMap_length {α β : Type} {f : α → List β} {k : ℕ}
    (hlen : ∀ a, (f a).length = k) (xs : List α) : (xs.flatMap f).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, hlen, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem cellBytes_injective : Function.Injective cellBytes := fun _ _ h ↦
  List.ofFn_injective (flatMap_injective_of_fixed_length (k := 16) (by omega)
    f_toBytes_length f_toBytes_injective h)

theorem cellBytes_length (cell : Cell) : (cellBytes cell).length = 2048 := by
  rw [cellBytes, flatMap_length f_toBytes_length, List.length_ofFn]
  rfl

theorem encodeBlobCommitments_length (roots : List Digest256) :
    (encodeBlobCommitments roots).length = 8 + 32 * roots.length := by
  rw [encodeBlobCommitments, List.length_append, wordBytes_length, flatMap_length digestBytes_length]

def encodeRootsBytes (roots : List DigestBytes) : List UInt8 :=
  wordBytes (UInt64.ofNat roots.length) ++ roots.flatMap Vector.toList

theorem encodeRootsBytes_map_toBytes (roots : List Digest256) :
    encodeRootsBytes (roots.map Digest256.toBytes) = encodeBlobCommitments roots := by
  simp only [encodeRootsBytes, encodeBlobCommitments, List.length_map, List.flatMap_map,
    toBytes_toList]

theorem encodeRootsBytes_length (roots : List DigestBytes) :
    (encodeRootsBytes roots).length = 8 + 32 * roots.length := by
  rw [encodeRootsBytes, List.length_append, wordBytes_length,
    flatMap_length (fun d : DigestBytes ↦ d.length_toList)]

theorem encodeRootsBytes_injective : Function.Injective encodeRootsBytes := fun _ _ h ↦ by
  unfold encodeRootsBytes at h
  obtain ⟨_, hflat⟩ := List.append_inj h (by rw [wordBytes_length, wordBytes_length])
  exact flatMap_injective_of_fixed_length (k := 32) (by omega)
    (fun d : DigestBytes ↦ d.length_toList) digestBytes_vec_injective hflat

/-! ## Hash-parameterized verification -/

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

/-! ## Digests mentioned by query keys -/

/-- Read up to `k` complete 32-byte chunks. The key parsers check the exact input length. -/
def splitDigests : ℕ → List UInt8 → List DigestBytes
  | 0, _ => []
  | k + 1, bytes =>
    if h : 32 ≤ bytes.length then
      ⟨(bytes.take 32).toArray, by simp [Nat.min_eq_left h]⟩ :: splitDigests k (bytes.drop 32)
    else []

theorem splitDigests_length_le (k : ℕ) (bytes : List UInt8) : (splitDigests k bytes).length ≤ k := by
  induction k generalizing bytes with
  | zero => exact le_rfl
  | succ k ih =>
    rw [splitDigests]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

theorem splitDigests_flatMap (roots : List DigestBytes) :
    splitDigests roots.length (roots.flatMap Vector.toList) = roots := by
  induction roots with
  | nil => rfl
  | cons d ds ih =>
    have hlen : 32 ≤ (d.toList ++ ds.flatMap Vector.toList).length := by
      rw [List.length_append, d.length_toList]
      exact Nat.le_add_right _ _
    rw [List.length_cons, List.flatMap_cons, splitDigests, dite_eq_left hlen,
      List.drop_left' d.length_toList, ih]
    congr 1
    apply Vector.toList_inj.mp
    exact List.take_left' d.length_toList

def parseNodeDigests (m : List UInt8) : List DigestBytes :=
  if m.take 4 = merkleNodeDomain ∧ m.length = 68 then splitDigests 2 (m.drop 4) else []

def parseRootsList (r : ℕ) (m : List UInt8) : List DigestBytes :=
  if (m.take 4 = blobBatchDomain ∨ m.take 4 = challengeDomain) ∧ m.length = 12 + 32 * r then
    splitDigests r (m.drop 12)
  else []

def mentionedInKey (r : ℕ) (m : List UInt8) : List DigestBytes :=
  parseNodeDigests m ++ parseRootsList r m

theorem mentionedInKey_length_le (r : ℕ) (m : List UInt8) :
    (mentionedInKey r m).length ≤ r + 2 := by
  rw [mentionedInKey, List.length_append, Nat.add_comm r]
  apply Nat.add_le_add
  · unfold parseNodeDigests
    split
    · exact splitDigests_length_le _ _
    · exact Nat.zero_le _
  · unfold parseRootsList
    split
    · exact splitDigests_length_le _ _
    · exact Nat.zero_le _

theorem parseNodeDigests_node (l r : DigestBytes) :
    parseNodeDigests (merkleNodeDomain ++ l.toList ++ r.toList) = [l, r] := by
  have hdom : merkleNodeDomain.length = 4 := rfl
  rw [List.append_assoc, parseNodeDigests, List.take_left' hdom, List.drop_left' hdom,
    ite_eq_left ⟨rfl, by rw [List.length_append, List.length_append, hdom, l.length_toList, r.length_toList]⟩]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
    List.length_nil] using splitDigests_flatMap [l, r]

theorem mem_mentionedInKey_node (r : ℕ) (l ri : DigestBytes) :
    l ∈ mentionedInKey r (merkleNodeDomain ++ l.toList ++ ri.toList) ∧
    ri ∈ mentionedInKey r (merkleNodeDomain ++ l.toList ++ ri.toList) := by
  rw [mentionedInKey, parseNodeDigests_node]
  simp

theorem parseRootsList_roots (dom : List UInt8) (hdom : dom = blobBatchDomain ∨ dom = challengeDomain)
    (roots : List DigestBytes) :
    parseRootsList roots.length (dom ++ encodeRootsBytes roots) = roots := by
  have hdomlen : dom.length = 4 := by rcases hdom with rfl | rfl <;> rfl
  have hlen : (dom ++ encodeRootsBytes roots).length = 12 + 32 * roots.length := by
    rw [List.length_append, hdomlen, encodeRootsBytes_length]
    omega
  rw [parseRootsList, List.take_left' hdomlen, ite_eq_left ⟨hdom, hlen⟩, encodeRootsBytes,
    ← List.append_assoc, List.drop_left' (by rw [List.length_append, hdomlen, wordBytes_length])]
  exact splitDigests_flatMap roots

theorem mem_mentionedInKey_roots (dom : List UInt8) (hdom : dom = blobBatchDomain ∨ dom = challengeDomain)
    (roots : List DigestBytes) (d : DigestBytes) (hd : d ∈ roots) :
    d ∈ mentionedInKey roots.length (dom ++ encodeRootsBytes roots) := by
  simp [mentionedInKey, parseRootsList_roots dom hdom roots, hd]

def allMentioned (r : ℕ) (log : List (List UInt8 × DigestBytes)) : List DigestBytes :=
  log.flatMap fun e ↦ e.2 :: mentionedInKey r e.1

theorem allMentioned_length_le (r : ℕ) (log : List (List UInt8 × DigestBytes)) :
    (allMentioned r log).length ≤ (r + 3) * log.length := by
  induction log with
  | nil => simp [allMentioned]
  | cons e rest ih =>
    unfold allMentioned at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons, List.length_cons, Nat.mul_succ,
      Nat.add_comm (_ * _)]
    exact Nat.add_le_add (Nat.succ_le_succ (mentionedInKey_length_le r e.1)) ih

end leanDA.Proof.Quantum.Rom
