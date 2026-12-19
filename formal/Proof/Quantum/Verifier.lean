module

public import Model.Quantum.ErasureCodeCommitment
public import Proof.Quantum.Interface
public import Proof.Quantum.Sponge.Assembly.Collision

/-! # Classical hash verifiers at the leaves of a quantum adversary

The transcript arguments allow arbitrary answers, including different answers for repeated
queries. Only the comparison with the normative games specializes to a fixed permutation.
-/

@[expose] public section

open OracleComp OracleSpec Common LeanDa LeanVM.Semantics LeanVM.Protocol
  LeanVM.Protocol.KeccakHash _root_.Quantum.Sponge leanDA.Model.Quantum

namespace leanDA.Proof.Quantum

open Rom

def readHash (m : List UInt8) : OracleComp HashSpec DigestBytes :=
  liftM (HashSpec.query m)

/-- Reject malformed paths before issuing any reads. -/
def positionVerifier (out : PositionOutput) : OracleComp HashSpec Bool := do
  let (com, col, cell, op, cell', op') := out
  if op.path.length = merkleDepth ∧ op'.path.length = merkleDepth then
    let b ← verifyCellH readHash com.toBytes col cell (op.path.map Digest256.toBytes)
    let b' ← verifyCellH readHash com.toBytes col cell' (op'.path.map Digest256.toBytes)
    pure (decide (cell ≠ cell') && b && b')
  else pure false

open scoped Classical in
noncomputable def membershipVerifier {r : ℕ} (out : MembershipOutput r) : OracleComp HashSpec Bool := do
  let res ← relationH readHash (fun i ↦ (out.1 i).toBytes) out.2
  pure (res.1 && decide (¬ IsCodewordBatch out.2 ∨ res.2 ≠ List.ofFn fun i ↦ (out.1 i).toBytes))

/-! ## Composing transcript properties and permutation costs -/

variable {α β : Type} {R : Table}

private theorem splitTranscript {oa : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    {b : β} {log : QueryLog HashSpec} (ht : IsTranscript (oa >>= k) (b, log)) :
    ∃ a l r, log = l ++ r ∧ IsTranscript oa (a, l) ∧ IsTranscript (k a) (b, r) := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure a =>
    rw [pure_bind] at ht
    exact ⟨a, [], log, rfl, rfl, ht⟩
  | query_bind t f ih =>
    rw [bind_assoc, isTranscript_query_bind] at ht
    obtain ⟨c, tail, he, hc⟩ := ht
    obtain ⟨a, l, r, hr, hf, hk⟩ := ih c hc
    exact ⟨a, ⟨t, c⟩ :: l, r, he.trans (congrArg (List.cons ⟨t, c⟩) hr), ⟨c, l, rfl, hf⟩, hk⟩

/-- Every covered transcript fits the block budget and satisfies the postcondition. -/
private def Post (R : Table) (oa : OracleComp HashSpec α) (n : ℕ) (P : α → Prop) : Prop :=
  ∀ z, IsTranscript oa z → Covers R z.2 →
    (z.2.map fun e ↦ e.1.length / 136 + 1).sum ≤ n ∧ P z.1

private theorem Post.bind {oa : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    {m n : ℕ} {P : α → Prop} {Q : β → Prop} (h : Post R oa m P)
    (hk : ∀ a, P a → Post R (k a) n Q) : Post R (oa >>= k) (m + n) Q := by
  rintro ⟨b, log⟩ ht hc
  obtain ⟨a, l, r, rfl, hl, hr⟩ := splitTranscript ht
  obtain ⟨hlc, hp⟩ := h (a, l) hl fun e he ↦ hc e (List.mem_append_left _ he)
  obtain ⟨hrc, hq⟩ := hk a hp (b, r) hr fun e he ↦ hc e (List.mem_append_right _ he)
  exact ⟨by rw [List.map_append, List.sum_append]; exact Nat.add_le_add hlc hrc, hq⟩

private theorem Post.mono {oa : OracleComp HashSpec α} {m n : ℕ} {P Q : α → Prop}
    (h : Post R oa m P) (hle : m ≤ n) (hp : ∀ a, P a → Q a) : Post R oa n Q := by
  intro z ht hc
  obtain ⟨hcost, ha⟩ := h z ht hc
  exact ⟨hcost.trans hle, hp _ ha⟩

private theorem postPure {a : α} {P : α → Prop} {n : ℕ} (ha : P a) :
    Post R (pure a) n P := by
  intro z ht _
  rw [isTranscript_pure] at ht
  subst z
  exact ⟨Nat.zero_le _, ha⟩

private theorem postRead (m : List UInt8) : Post R (readHash m) (m.length / 136 + 1) (R m) := by
  rintro ⟨a, log⟩ ht hc
  change ∃ c l, log = ⟨m, c⟩ :: l ∧ (a, l) = (c, []) at ht
  obtain ⟨c, l, rfl, he⟩ := ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨by simp, hc ⟨m, a⟩ (by simp)⟩

private theorem postLeaf (c : Cell) :
    Post R (cellLeafH readHash c) 16 (R (merkleLeafDomain ++ cellBytes c)) := by
  have h := postRead (R := R) (merkleLeafDomain ++ cellBytes c)
  rw [List.length_append, cellBytes_length] at h
  exact h

private theorem postNode (l r : DigestBytes) :
    Post R (nodeHashH readHash l r) 1 (R (merkleNodeDomain ++ l.toList ++ r.toList)) := by
  have h := postRead (R := R) (merkleNodeDomain ++ l.toList ++ r.toList)
  rw [List.length_append, List.length_append, l.length_toList, r.length_toList] at h
  exact h

private theorem key_eq (hn : ¬ Collision R) {a b : List UInt8} {d : DigestBytes}
    (ha : R a d) (hb : R b d) : a = b :=
  Classical.byContradiction fun h ↦ hn ⟨a, b, d, h, ha, hb⟩

/-! ## Two openings at the same column -/

private def Climbed (R : Table) : DigestBytes → ℕ → List DigestBytes → DigestBytes → Prop
  | node, _, [], root => node = root
  | node, q, s :: ss, root => ∃ p,
    (if q % 2 = 0 then R (merkleNodeDomain ++ node.toList ++ s.toList) p
      else R (merkleNodeDomain ++ s.toList ++ node.toList) p) ∧ Climbed R p (q / 2) ss root

private theorem postClimb (node : DigestBytes) (q : ℕ) (ss : List DigestBytes) :
    Post R (climbH readHash node q ss) ss.length (Climbed R node q ss) := by
  induction ss generalizing node q with
  | nil => exact postPure rfl
  | cons s ss ih =>
    rw [climbH, List.length_cons, Nat.add_comm]
    split_ifs with he
    · refine (postNode node s).bind fun p hp ↦ (ih p (q / 2)).mono le_rfl fun _ h ↦ ?_
      exact ⟨p, by simpa only [he, ↓reduceIte] using hp, h⟩
    · refine (postNode s node).bind fun p hp ↦ (ih p (q / 2)).mono le_rfl fun _ h ↦ ?_
      exact ⟨p, by simpa only [he, ↓reduceIte] using hp, h⟩

private theorem climb_unique (hn : ¬ Collision R) :
    ∀ {ss ts : List DigestBytes} {x y q root}, ss.length = ts.length →
      Climbed R x q ss root → Climbed R y q ts root → x = y
  | [], [], _, _, _, _, _, hx, hy => hx.trans hy.symm
  | [], _ :: _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp at h
  | s :: ss, t :: ts, x, y, q, root, h, ⟨p, hp, hx⟩, ⟨p', hp', hy⟩ => by
    have he : p = p' := climb_unique hn (by simpa using h) hx hy
    subst p'
    split_ifs at hp hp'
    · have hk := key_eq hn hp hp'
      rw [List.append_assoc, List.append_assoc] at hk
      exact digestBytes_vec_injective (List.append_inj (List.append_cancel_left hk)
        (by rw [x.length_toList, y.length_toList])).1
    · have hk := key_eq hn hp hp'
      rw [List.append_assoc, List.append_assoc] at hk
      exact digestBytes_vec_injective (List.append_inj (List.append_cancel_left hk)
        (by rw [s.length_toList, t.length_toList])).2

private theorem postCell (com : DigestBytes) (col : Fin cellsPerRow) (c : Cell)
    (ss : List DigestBytes) (hlen : ss.length = merkleDepth) :
    Post R (verifyCellH readHash com col c ss) 23 fun b ↦ b = true →
      ∃ leaf, R (merkleLeafDomain ++ cellBytes c) leaf ∧ Climbed R leaf col.val ss com := by
  unfold verifyCellH
  simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
  have hc (leaf : DigestBytes) := postClimb (R := R) leaf col.val ss
  simp only [hlen] at hc
  refine (postLeaf c).bind (n := 7) fun leaf hl ↦
    (hc leaf).bind (n := 0) fun root hr ↦ postPure ?_
  intro h
  exact ⟨leaf, hl, (of_decide_eq_true h : root = com) ▸ hr⟩

private theorem postPosition (out : PositionOutput) :
    Post R (positionVerifier out) 46 fun b ↦ b = true → Collision R := by
  obtain ⟨com, col, c, op, c', op'⟩ := out
  simp only [positionVerifier]
  split_ifs with hlen
  · refine (postCell com.toBytes col c (op.path.map Digest256.toBytes)
      (by rw [List.length_map, hlen.1])).bind (n := 23) fun b hb ↦
      (postCell com.toBytes col c' (op'.path.map Digest256.toBytes)
        (by rw [List.length_map, hlen.2])).bind (n := 0) fun b' hb' ↦ postPure ?_
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    rintro ⟨⟨hne, h⟩, h'⟩
    by_contra hn
    obtain ⟨leaf, hl, hc⟩ := hb h
    obtain ⟨leaf', hl', hc'⟩ := hb' h'
    have he := climb_unique hn (by rw [List.length_map, List.length_map, hlen.1, hlen.2]) hc hc'
    subst leaf'
    exact hne (cellBytes_injective (List.append_cancel_left (key_eq hn hl hl')))
  · exact postPure (by simp)

theorem positionVerifier_sound (out : PositionOutput) {R : Table} {log : QueryLog HashSpec}
    (ht : IsTranscript (positionVerifier out) (true, log)) (hc : Covers R log) : Collision R :=
  (postPosition out _ ht hc).2 rfl

theorem positionVerifier_cost (out : PositionOutput) {z : Bool × QueryLog HashSpec}
    (ht : IsTranscript (positionVerifier out) z) :
    (z.2.map fun e ↦ e.1.length / 136 + 1).sum ≤ 46 :=
  (postPosition (R := fun _ _ ↦ True) out z ht fun _ _ ↦ trivial).1

/-! ## Trees, batch commitments and membership -/

private def treeCost (d : ℕ) := 17 * 2 ^ d - 1

private theorem postTree (d k : ℕ) (nodes : ℕ → OracleComp HashSpec DigestBytes)
    (cells : ℕ → Cell) (h : ∀ i, Post R (nodes i) (treeCost k)
      (Tree R k (fun j ↦ cells (i * 2 ^ k + j)))) :
    Post R (merkleRootH readHash d nodes) (treeCost (d + k)) (Tree R (d + k) cells) := by
  induction d generalizing k nodes with
  | zero => simpa [merkleRootH] using h 0
  | succ d ih =>
    rw [merkleRootH, show d + 1 + k = d + (k + 1) by omega]
    refine ih (k + 1) _ fun i ↦ ?_
    unfold merkleLevelUpH
    have hk : treeCost (k + 1) = treeCost k + (treeCost k + 1) := by
      unfold treeCost
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [hk]
    refine (h (2 * i)).bind fun a ha ↦ (h (2 * i + 1)).bind fun b hb ↦
      (postNode a b).mono le_rfl fun root hr ↦ ⟨a, b, hr, ?_, ?_⟩
    · rw [show i * 2 ^ (k + 1) = 2 * i * 2 ^ k by rw [pow_succ]; ring]
      exact ha
    · have hidx (j : ℕ) : i * 2 ^ (k + 1) + (2 ^ k + j) = (2 * i + 1) * 2 ^ k + j := by
        rw [pow_succ]; ring
      simp only [hidx]
      exact hb

private def blobTree (R : Table) (row : Row) : DigestBytes → Prop :=
  Tree R merkleDepth (fun j ↦ if h : j < cellsPerRow then rowCell row ⟨j,h⟩ else fun _ ↦ 0)

private theorem postBlob (row : Row) :
    Post R (blobRootH readHash row) 2175 (blobTree R row) := by
  unfold blobRootH blobTree
  refine postTree merkleDepth 0 _ _ fun i ↦ ?_
  simp only [blobLeafH, Tree, pow_zero, Nat.mul_one, Nat.add_zero]
  split_ifs <;> exact postLeaf _

private theorem postRoots {r : ℕ} (blobs : Fin r → Row) :
    Post R (mapFinM fun i ↦ blobRootH readHash (blobs i)) (2175 * r) fun xs ↦
      ∃ roots : Fin r → DigestBytes, xs = List.ofFn roots ∧ ∀ i, blobTree R (blobs i) (roots i) := by
  induction r with
  | zero => exact postPure ⟨Fin.elim0, rfl, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    rw [mapFinM, Nat.mul_succ, Nat.add_comm (2175 * r)]
    refine (postBlob (blobs 0)).bind fun hd hh ↦ (ih (fun i ↦ blobs i.succ)).bind (n := 0)
      fun tl ht ↦ postPure ?_
    obtain ⟨roots, rfl, hr⟩ := ht
    refine ⟨Fin.cons hd roots, by simp [List.ofFn_succ], ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using hh
    | succ i => simpa using hr i

private def batchCost (r : ℕ) := (32 * r + 12) / 136 + 1

private theorem postBatch {r : ℕ} (dom : List UInt8) (hd : dom.length = 4)
    (roots : Fin r → DigestBytes) :
    Post R (readHash (dom ++ encodeRootsBytes (List.ofFn roots))) (batchCost r)
      (R (dom ++ encodeRootsBytes (List.ofFn roots))) := by
  have h := postRead (R := R) (dom ++ encodeRootsBytes (List.ofFn roots))
  rw [List.length_append, hd, encodeRootsBytes_length, List.length_ofFn,
    show 4 + (8 + 32 * r) = 32 * r + 12 by omega] at h
  exact h

private theorem postRelation {r : ℕ} (roots : Fin r → DigestBytes) (blobs : Fin r → Row) :
    Post R (relationH readHash roots blobs) (Model.relationCalls r) fun res ↦
      res.1 = true → (¬ IsCodewordBatch blobs ∨ res.2 ≠ List.ofFn roots) →
        Collision R ∨ Forgery r R := by
  unfold relationH batchCommitmentH challengeSeedH
  rw [show Model.relationCalls r = batchCost r + (batchCost r + (2175 * r + batchCost r)) by
    unfold Model.relationCalls batchCost; omega]
  refine (postBatch blobBatchDomain rfl roots).bind fun expected he ↦
    (postBatch challengeDomain rfl roots).bind fun seed hs ↦
    (postRoots blobs).bind fun xs hx ↦ ?_
  obtain ⟨actual, rfl, ha⟩ := hx
  refine (postBatch blobBatchDomain rfl actual).bind (n := 0) fun batch hb ↦ postPure ?_
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  rintro ⟨rfl, hpass⟩ hbad
  by_cases hn : Collision R
  · exact Or.inl hn
  have heq : actual = roots := List.ofFn_injective
    (encodeRootsBytes_injective (List.append_cancel_left (key_eq hn hb he)))
  subst actual
  rcases hbad with hnc | hne
  · exact Or.inr ⟨roots, blobs, seed, hnc, hpass, hs, ha⟩
  · exact absurd rfl hne

private theorem postMembership {r : ℕ} (out : MembershipOutput r) :
    Post R (membershipVerifier out) (Model.relationCalls r) fun b ↦
      b = true → Collision R ∨ Forgery r R := by
  unfold membershipVerifier
  refine (postRelation (fun i ↦ (out.1 i).toBytes) out.2).bind (n := 0) fun res hres ↦ postPure ?_
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  exact fun h ↦ hres h.1 h.2

theorem membershipVerifier_sound {r : ℕ} (out : MembershipOutput r) {R : Table}
    {log : QueryLog HashSpec} (ht : IsTranscript (membershipVerifier out) (true, log))
    (hc : Covers R log) : Collision R ∨ Forgery r R :=
  (postMembership out _ ht hc).2 rfl

theorem membershipVerifier_cost {r : ℕ} (out : MembershipOutput r) {z : Bool × QueryLog HashSpec}
    (ht : IsTranscript (membershipVerifier out) z) :
    (z.2.map fun e ↦ e.1.length / 136 + 1).sum ≤ Model.relationCalls r :=
  (postMembership (R := fun _ _ ↦ True) out z ht fun _ _ ↦ trivial).1

/-! ## Deterministic replay agrees with the normative verification algorithms -/

variable (σ : KeccakState → KeccakState)

private def replay (oa : OracleComp HashSpec α) : α :=
  (logRun (fun m ↦ (Id.run (keccak256With (fun x ↦ pure (σ x)) m)).toBytes) oa).1

private theorem replay_bind (oa : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) :
    replay σ (oa >>= k) = replay σ (k (replay σ oa)) := by
  unfold replay
  rw [logRun_bind]

private theorem replay_pure (a : α) : replay σ (pure a) = a := rfl

private theorem replay_leaf (c : Cell) :
    replay σ (cellLeafH readHash c) = (Id.run (cellLeafWith (fun x ↦ pure (σ x)) c)).toBytes :=
  rfl

private theorem replay_node (a b : Digest256) :
    replay σ (nodeHashH readHash a.toBytes b.toBytes) =
      (Id.run (nodeHashWith (fun x ↦ pure (σ x)) a b)).toBytes := by
  rw [nodeHashH, toBytes_toList, toBytes_toList]
  rfl

private theorem replay_climb (n : Digest256) (q : ℕ) (ss : List Digest256) :
    replay σ (climbH readHash n.toBytes q (ss.map Digest256.toBytes)) =
      (Id.run (climbWith (fun x ↦ pure (σ x)) n q ss)).toBytes := by
  induction ss generalizing n q with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, climbH, climbWith]
    split_ifs <;> rw [replay_bind, Id.run_bind, replay_node, ih]

private theorem replay_cell (com : Digest256) (col : Fin cellsPerRow) (c : Cell) (op : CellOpening) :
    replay σ (verifyCellH readHash com.toBytes col c (op.path.map Digest256.toBytes)) =
      Id.run (verifyCellWith (fun x ↦ pure (σ x)) com col c op) := by
  simp only [verifyCellH, verifyCellWith, List.length_map]
  split_ifs
  · rfl
  · simp only [replay_bind, replay_pure, Id.run_bind, Id.run_pure,
      replay_leaf, replay_climb, toBytes_injective.eq_iff]

private theorem reject_bad_length (com : Digest256) (col : Fin cellsPerRow) (c : Cell)
    (op : CellOpening) (h : op.path.length ≠ merkleDepth) :
    Id.run (verifyCellWith (fun x ↦ pure (σ x)) com col c op) = false := by
  unfold verifyCellWith; split_ifs; rfl

theorem logRun_positionVerifier (out : PositionOutput) :
    (logRun (fun m ↦ (Id.run (keccak256With (fun x ↦ pure (σ x)) m)).toBytes)
      (positionVerifier out)).1 = positionWin σ out := by
  change replay σ (positionVerifier out) = _
  obtain ⟨com, col, c, op, c', op'⟩ := out
  simp only [positionVerifier, positionWin]
  split_ifs with hlen
  · rw [replay_bind, replay_bind, replay_pure, replay_cell, replay_cell]
  · rw [replay_pure]
    by_cases h : op.path.length = merkleDepth
    · rw [reject_bad_length σ com col c' op' (fun h' ↦ hlen ⟨h, h'⟩), Bool.and_false]
    · rw [reject_bad_length σ com col c op h, Bool.and_false, Bool.false_and]

private theorem replay_tree (d : ℕ) (f : ℕ → OracleComp HashSpec DigestBytes)
    (g : ℕ → Id Digest256) (h : ∀ i, replay σ (f i) = (Id.run (g i)).toBytes) :
    replay σ (merkleRootH readHash d f) =
      (Id.run (merkleRootWith (fun x ↦ pure (σ x)) d g)).toBytes := by
  induction d generalizing f g with
  | zero => exact h 0
  | succ d ih =>
    rw [merkleRootH, merkleRootWith]
    refine ih _ _ fun i ↦ ?_
    simp only [merkleLevelUpH, merkleLevelUpWith, replay_bind, Id.run_bind, h, replay_node]

private theorem replay_blob (row : Row) :
    replay σ (blobRootH readHash row) =
      (Id.run (blobRootWith (fun x ↦ pure (σ x)) row)).toBytes := by
  refine replay_tree σ merkleDepth (blobLeafH readHash row)
    (blobLeafWith (fun x ↦ pure (σ x)) row) fun j ↦ ?_
  unfold blobLeafH blobLeafWith
  split_ifs <;> exact replay_leaf σ _

private theorem replay_roots {r : ℕ} (blobs : Fin r → Row) :
    replay σ (mapFinM fun i ↦ blobRootH readHash (blobs i)) =
      (Id.run (mapFinM fun i ↦ blobRootWith (fun x ↦ pure (σ x)) (blobs i))).map
        Digest256.toBytes := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [mapFinM, replay_bind, replay_pure, Id.run_bind, Id.run_pure, replay_blob,
      ih (fun i ↦ blobs i.succ), List.map_cons]

private theorem replay_batch (roots : List Digest256) :
    replay σ (batchCommitmentH readHash (roots.map Digest256.toBytes)) =
      (Id.run (batchCommitmentWith (fun x ↦ pure (σ x)) roots)).toBytes := by
  rw [batchCommitmentH, encodeRootsBytes_map_toBytes]
  rfl

private theorem replay_seed (roots : List Digest256) :
    replay σ (challengeSeedH readHash (roots.map Digest256.toBytes)) =
      (Id.run (challengeSeedWith (fun x ↦ pure (σ x)) roots)).toBytes := by
  rw [challengeSeedH, encodeRootsBytes_map_toBytes]
  rfl

private theorem replay_relation {r : ℕ} (roots : Fin r → Digest256) (blobs : Fin r → Row) :
    replay σ (relationH readHash (fun i ↦ (roots i).toBytes) blobs) =
      let res := Id.run (relationWithRoots (fun x ↦ pure (σ x)) roots blobs)
      (res.1, res.2.map Digest256.toBytes) := by
  have hof : (List.ofFn fun i ↦ (roots i).toBytes) = (List.ofFn roots).map Digest256.toBytes := by
    rw [List.map_ofFn]; rfl
  simp only [relationH, relationWithRoots, challengesWith, replay_bind, replay_pure, Id.run_bind,
    Id.run_pure, hof, replay_batch, replay_seed, replay_roots, toBytes_injective.eq_iff,
    digestOfBytes_toBytes]

theorem logRun_membershipVerifier {r : ℕ} (out : MembershipOutput r) :
    (logRun (fun m ↦ (Id.run (keccak256With (fun x ↦ pure (σ x)) m)).toBytes)
      (membershipVerifier out)).1 = membershipWin σ out := by
  change replay σ (membershipVerifier out) = _
  rw [membershipVerifier, replay_bind, replay_pure, replay_relation]
  unfold membershipWin
  have hof : (List.ofFn fun i ↦ (out.1 i).toBytes) = (List.ofFn out.1).map Digest256.toBytes := by
    rw [List.map_ofFn]; rfl
  have hinj :
      ((Id.run (relationWithRoots (fun x ↦ pure (σ x)) out.1 out.2)).2.map Digest256.toBytes =
        (List.ofFn out.1).map Digest256.toBytes) ↔
      ((Id.run (relationWithRoots (fun x ↦ pure (σ x)) out.1 out.2)).2 = List.ofFn out.1) :=
    (List.map_injective_iff.mpr toBytes_injective).eq_iff
  congr 1
  simp only [decide_eq_decide, hof, ne_eq, hinj]

end leanDA.Proof.Quantum
