module

public import Proof.Quantum.Interface

/-! # Counting answers that create a collision or a membership forgery -/

@[expose] public section

open LeanDa LeanVM.Protocol Common
open scoped Classical

namespace leanDA.Proof.Quantum

variable {R S : Table} {T r : ℕ}

/-- Transport a tree by checking its root and propagating the check to each child. -/
private theorem treeChange (ok : DigestBytes → Prop)
    (move : ∀ a b, R a b → ok b → a.take 4 ≠ challengeDomain → S a b)
    (children : ∀ l u : DigestBytes, ∀ b,
      S (merkleNodeDomain ++ l.toList ++ u.toList) b → ok l ∧ ok u) :
    ∀ {n cells root}, Tree R n cells root → ok root → Tree S n cells root
  | 0, _, _, h, ho => move _ _ h ho (by rw [List.take_left' (by rfl)]; decide)
  | n + 1, _, _, ⟨l, u, h, hl, hu⟩, ho => by
    have hn := move _ _ h ho (by rw [List.append_assoc, List.take_left' (by rfl)]; decide)
    obtain ⟨hol, hou⟩ := children l u _ hn
    exact ⟨l, u, hn, treeChange ok move children hl hol, treeChange ok move children hu hou⟩

theorem Forgery.mono (h : ∀ a b, R a b → S a b) (hf : Forgery r R) : Forgery r S := by
  obtain ⟨roots, blobs, seed, hbad, hpass, hs, ht⟩ := hf
  exact ⟨roots, blobs, seed, hbad, hpass, h _ _ hs, fun i ↦
    treeChange (fun _ ↦ True) (fun a b ha _ _ ↦ h a b ha)
      (fun _ _ _ _ ↦ ⟨trivial, trivial⟩) (ht i) trivial⟩

private theorem tableLog
    (hsize : ∃ keys : Finset (List UInt8), keys.card ≤ T ∧ ∀ m d, R m d → m ∈ keys)
    (hfun : ∀ m d e, R m d → R m e → d = e) :
    ∃ log : List (List UInt8 × DigestBytes), log.length ≤ T ∧ ∀ m d, R m d → (m, d) ∈ log := by
  obtain ⟨keys, hcard, hkeys⟩ := hsize
  have chooseAnswer (m : List UInt8) : ∃ e, ∀ d, R m d → d = e := by
    by_cases hm : ∃ e, R m e
    · obtain ⟨e, he⟩ := hm
      exact ⟨e, fun d hd ↦ hfun m d e hd he⟩
    · exact ⟨Vector.replicate 32 0, fun d hd ↦ (hm ⟨d, hd⟩).elim⟩
  choose answer ha using chooseAnswer
  refine ⟨keys.toList.map fun m ↦ (m, answer m), by simpa using hcard, ?_⟩
  intro m d hd
  exact List.mem_map.mpr ⟨m, Finset.mem_toList.mpr (hkeys m d hd), Prod.ext rfl (ha m d hd).symm⟩

private theorem oldOutput (hc : ¬ Collision R) {m : List UInt8} {d : DigestBytes}
    (h : Collision (fun a b ↦ R a b ∨ a = m ∧ b = d)) : ∃ a, R a d := by
  obtain ⟨a, b, e, hab, ha, hb⟩ := h
  rcases ha with ha | ⟨rfl, rfl⟩
  · rcases hb with hb | ⟨_, rfl⟩
    · exact (hc ⟨a, b, e, hab, ha, hb⟩).elim
    · exact ⟨a, ha⟩
  · rcases hb with hb | ⟨rfl, _⟩
    · exact ⟨b, hb⟩
    · exact (hab rfl).elim

-- Keep the finite type abstract here so that membership never reduces the enumeration
-- of all 256-bit digests.
private theorem count_le {α : Type} [Fintype α] {p : α → Prop} [DecidablePred p]
    {s : Finset α} (h : ∀ d, p d → d ∈ s) :
    (Finset.univ.filter p).card ≤ s.card :=
  Finset.card_le_card fun d hd ↦ h d (Finset.mem_filter.mp hd).2

private theorem count_mono {α : Type} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ d, p d → q d) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  count_le fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h d hd⟩

private theorem count_le_add {α : Type} [Fintype α] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {s : Finset α} (h : ∀ d, p d → d ∈ s ∨ q d) :
    (Finset.univ.filter p).card ≤ s.card + (Finset.univ.filter q).card := by
  refine (count_le ?_).trans (Finset.card_union_le _ _)
  intro d hd
  exact Finset.mem_union.mpr ((h d hd).imp_right fun hq ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)

theorem card_collision_le
    (hsize : ∃ keys : Finset (List UInt8), keys.card ≤ T ∧ ∀ m d, R m d → m ∈ keys)
    (hfun : ∀ m d e, R m d → R m e → d = e) (hc : ¬ Collision R) (m : List UInt8) :
    (Finset.univ.filter fun d : DigestBytes ↦ Collision (fun a b ↦ R a b ∨ a = m ∧ b = d)).card ≤
      T := by
  obtain ⟨log, hlen, hlog⟩ := tableLog hsize hfun
  refine (count_le (s := (log.map Prod.snd).toFinset) ?_).trans
    ((List.toFinset_card_le _).trans (by simpa using hlen))
  intro d hd
  obtain ⟨a, ha⟩ := oldOutput hc hd
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, d), hlog _ _ ha, rfl⟩)

/-! A challenge key fixes all its roots. In the absence of collisions these in turn fix
all the rows, so the seed bound applies to a single batch, not a union over batches. -/

private theorem key_eq (hc : ¬ Collision R) {a b d} (ha : R a d) (hb : R b d) : a = b :=
  by_contra fun h ↦ hc ⟨a, b, d, h, ha, hb⟩

private theorem tree_eq (hc : ¬ Collision R) :
    ∀ {n x y root}, Tree R n x root → Tree R n y root → ∀ j < 2 ^ n, x j = y j
  | 0, _, _, _, hx, hy, j, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    exact Rom.cellBytes_injective (List.append_cancel_left (key_eq hc hx hy))
  | n + 1, _, _, _, ⟨l, u, hn, hl, hu⟩, ⟨l', u', hn', hl', hu'⟩, j, hj => by
    have he := congrArg Rom.parseNodeDigests (key_eq hc hn hn')
    rw [Rom.parseNodeDigests_node, Rom.parseNodeDigests_node] at he
    obtain ⟨rfl, htail⟩ := List.cons.inj he
    obtain ⟨rfl, _⟩ := List.cons.inj htail
    by_cases hjl : j < 2 ^ n
    · exact tree_eq hc hl hl' j hjl
    · rw [pow_succ] at hj
      have h := tree_eq hc hu hu' (j - 2 ^ n) (by omega)
      simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt hjl)] using h

private def committed (R : Table) (roots : Fin r → DigestBytes) (blobs : Fin r → Row) : Prop :=
  ∀ i, Tree R merkleDepth (fun j ↦ if h : j < cellsPerRow then rowCell (blobs i) ⟨j, h⟩
    else fun _ ↦ 0) (roots i)

private theorem committed_eq (hc : ¬ Collision R) {roots : Fin r → DigestBytes}
    {x y : Fin r → Row} (hx : committed R roots x) (hy : committed R roots y) : x = y := by
  funext i b
  have hj : b.val / cellSymbols < cellsPerRow := Nat.div_lt_of_lt_mul b.isLt
  have he := tree_eq hc (hx i) (hy i) (b.val / cellSymbols) hj
  rw [dite_eq_left hj, dite_eq_left hj] at he
  have h := congrFun he ⟨b.val % cellSymbols, Nat.mod_lt _ (by decide)⟩
  have hb : (⟨cellSymbols * (b.val / cellSymbols) + b.val % cellSymbols,
      by rw [Nat.div_add_mod]; exact b.isLt⟩ : Fin (2 ^ logM)) = b :=
    Fin.ext (Nat.div_add_mod _ _)
  simpa only [rowCell, hb] using h

private def newSeed (r : ℕ) (R : Table) (m : List UInt8) (d : DigestBytes) : Prop :=
  ∃ (roots : Fin r → DigestBytes) (blobs : Fin r → Row),
    challengeDomain ++ Rom.encodeRootsBytes (List.ofFn roots) = m ∧ committed R roots blobs ∧
    ¬ IsCodewordBatch blobs ∧ batchMembershipCheck (challengesOfSeed (digestOfBytes d)).1
      (challengesOfSeed (digestOfBytes d)).2 blobs = true

private theorem card_newSeed_le (hc : ¬ Collision R) (r : ℕ) (m : List UInt8) :
    (Finset.univ.filter (newSeed r R m)).card ≤ (2 ^ 13 - 1) ^ 2 := by
  by_cases hex : ∃ d, newSeed r R m d
  · obtain ⟨_, roots, blobs, hm, ht, hbad, _⟩ := hex
    refine (count_mono ?_).trans (card_bad_seed_le hbad)
    intro d hd
    obtain ⟨roots', blobs', hm', ht', _, hpass⟩ := hd
    have hr : roots' = roots := List.ofFn_injective
      (Rom.encodeRootsBytes_injective (List.append_cancel_left (hm'.trans hm.symm)))
    subst roots'
    rw [committed_eq hc ht' ht] at hpass
    exact hpass
  · refine (count_le (s := ∅) (fun d hd ↦ (hex ⟨d, hd⟩).elim)).trans ?_
    exact Nat.zero_le _

/-- When no old key mentions the new digest, a new tree cannot be used under an old
challenge. A new challenge is domain-separated from every query in its trees. -/
private theorem newSeed_of_forgery (hf : ¬ Forgery r R) {m : List UInt8} {d : DigestBytes}
    (hfresh : ∀ a b, R a b → d ∉ Rom.mentionedInKey r a)
    (h : Forgery r (fun a b ↦ R a b ∨ a = m ∧ b = d)) : newSeed r R m d := by
  obtain ⟨roots, blobs, seed, hbad, hpass, hs, ht⟩ := h
  have htree : committed R roots blobs := by
    intro i
    refine treeChange (fun b ↦ b ≠ d ∨ m.take 4 = challengeDomain) ?_ ?_ (ht i) ?_
    · rintro a b (ha | ⟨rfl, rfl⟩) ho hn
      · exact ha
      · exact (hn (ho.resolve_left (not_not.mpr rfl))).elim
    · intro l u b hb
      obtain ⟨hl, hu⟩ := Rom.mem_mentionedInKey_node r l u
      exact ⟨Or.inl (fun h ↦ hfresh _ _ hb (h ▸ hl)), Or.inl (fun h ↦ hfresh _ _ hb (h ▸ hu))⟩
    · rcases hs with hs | ⟨hm, _⟩
      · left
        intro he
        apply hfresh _ _ hs
        have hm := Rom.mem_mentionedInKey_roots challengeDomain (Or.inr rfl)
          (List.ofFn roots) (roots i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        rwa [List.length_ofFn, he] at hm
      · right
        rw [← hm, List.take_left' (by rfl)]
  rcases hs with hs | ⟨hm, rfl⟩
  · exact (hf ⟨roots, blobs, seed, hbad, hpass, hs, htree⟩).elim
  · exact ⟨roots, blobs, hm, htree, hbad, hpass⟩

theorem card_collision_or_forgery_le
    (hsize : ∃ keys : Finset (List UInt8), keys.card ≤ T ∧ ∀ m d, R m d → m ∈ keys)
    (hfun : ∀ m d e, R m d → R m e → d = e) (hc : ¬ Collision R) (hf : ¬ Forgery r R)
    (m : List UInt8) :
    (Finset.univ.filter fun d : DigestBytes ↦ Collision (fun a b ↦ R a b ∨ a = m ∧ b = d) ∨
      Forgery r (fun a b ↦ R a b ∨ a = m ∧ b = d)).card ≤ (r + 3) * T + (2 ^ 13 - 1) ^ 2 := by
  obtain ⟨log, hlen, hlog⟩ := tableLog hsize hfun
  have hcard := (List.toFinset_card_le (Rom.allMentioned r log)).trans
    ((Rom.allMentioned_length_le r log).trans (Nat.mul_le_mul_left _ hlen))
  refine (count_le_add ?_).trans (Nat.add_le_add hcard (card_newSeed_le hc r m))
  intro d hd
  rw [List.mem_toFinset]
  rcases hd with h | h
  · obtain ⟨a, ha⟩ := oldOutput hc h
    exact Or.inl (List.mem_flatMap.mpr ⟨(a, d), hlog _ _ ha, List.mem_cons_self⟩)
  · refine or_iff_not_imp_left.mpr fun hnew ↦ newSeed_of_forgery hf ?_ h
    intro a b ha hm
    exact hnew (List.mem_flatMap.mpr ⟨(a, b), hlog _ _ ha, List.mem_cons_of_mem _ hm⟩)

end leanDA.Proof.Quantum
