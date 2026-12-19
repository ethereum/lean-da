module

public import Proof.Quantum.Interface
public import Proof.Quantum.Encoding
public import Proof.Quantum.Paths

/-! # From bad hash answers to bad permutation paths

A fresh `k` query normally adds no path. A fresh `k'` query normally adds at most one,
whose message is fixed and whose digest has fibers of size at most `2^256`. The remaining
answers are covered by the two capacity error sets of the sponge analysis.
-/

@[expose] public section

open Quantum Quantum.Sponge Common Finset
open scoped Classical ENNReal

namespace leanDA.Proof.Quantum

structure Layout (X Z : Type) [AddCommGroup X] [AddCommGroup Z] [Fintype Z] where
  blocks : List UInt8 → List X
  injective : Function.Injective blocks
  nonempty : ∀ m, blocks m ≠ []
  output : X → DigestBytes
  mask : Z → X
  fiber : ∀ x z d, #(univ.filter fun y ↦ output (x + mask (z + y)) = d) ≤ 2^256
  size : Fintype.card Z = 2^512

def keccak : Layout KeccakRate KeccakCapacity :=
  ⟨blocks, blocks_injective, blocks_ne_nil, output, mask, card_mask_fiber_le, card_keccakCapacity⟩

/-- A monotone table event with a uniform one-answer bound. -/
structure Hazard (B : Table → Prop) (T n : ℕ) : Prop where
  mono : ∀ {R S : Table}, (∀ m d, R m d → S m d) → B R → B S
  empty : ¬ B (fun _ _ ↦ False)
  fresh : ∀ {R : Table}, (∃ keys : Finset (List UInt8), keys.card ≤ T ∧ ∀ m d, R m d → m ∈ keys) →
    (∀ m d e, R m d → R m e → d = e) → ¬ B R → ∀ m : List UInt8,
    #(univ.filter fun d : DigestBytes ↦ B (fun a b ↦ R a b ∨ a = m ∧ b = d)) ≤ n

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Fintype X] [Fintype Z]
  [DecidableEq X] [DecidableEq Z] (L : Layout X Z)
  {π : Equiv.Perm (X × Z)} {D E : Dbs X Z} {B : Table → Prop} {T n : ℕ}

def recorded (π : Equiv.Perm (X × Z)) (D : Dbs X Z) : Table := fun m d ↦
  ∃ t z, IsTail π D t z ∧ (decode π L.mask D t).2 = L.blocks m ∧
    L.output (decode π L.mask D t).1.1 = d

def bad (π : Equiv.Perm (X × Z)) (B : Table → Prop) : Set (Dbs X Z) :=
  {D | ¬ Good π D ∨ B (recorded L π D)}

private theorem stable (he : Extends E D) {t z} (ht : IsTail π D t z) :
    decode π L.mask E t = decode π L.mask D t := ht.decode_extends L.mask he

private theorem bad_mono (hb : Hazard B T n) (he : Extends E D) (h : D ∈ bad L π B) :
    E ∈ bad L π B := by
  rcases h with h | h
  · exact Or.inl fun hg ↦ h (hg.mono he)
  · refine Or.inr (hb.mono ?_ h)
    rintro m d ⟨t,z,ht,hm,hd⟩
    exact ⟨t,z,ht.mono he, by rwa [stable L he ht], by rwa [stable L he ht]⟩

theorem bad_upClosed (hb : Hazard B T n) : UpClosed (bad L π B) where
  h D h z u _ := bad_mono L (D := D) (E := {D with h := Function.update D.h z (some u)})
    hb ⟨fun _ _ hh ↦ hh, fun _ _ hh ↦ hh⟩ h
  k D h _ u hx := bad_mono L hb (extends_update_k (D := D) (y := u) hx) h
  k' D h _ u hx := bad_mono L hb (extends_update_k' (D := D) (y := u) hx) h

theorem bad_empty (hb : Hazard B T n) : emptyDbs ∉ bad L π B := by
  rintro (h | h)
  · exact h good_emptyDbs
  · apply hb.empty (hb.mono _ h)
    rintro m d ⟨t,z,ht,hm,-⟩
    obtain ⟨rfl, -⟩ := isTail_emptyDbs ht
    exact L.nonempty m hm.symm

private theorem recorded_size (hg : Good π D) (hk : D.k'.size < T) :
    ∃ keys : Finset (List UInt8), keys.card ≤ T ∧ ∀ m d, recorded L π D m d → m ∈ keys := by
  let key (z : Z) : List UInt8 :=
    if h : ∃ m, ∃ t, IsTail π D t z ∧ (decode π L.mask D t).2 = L.blocks m then h.choose else []
  refine ⟨(tailFinset π D).image key, card_image_le.trans ((card_hasTail_le hg).trans hk), ?_⟩
  intro m d hr
  obtain ⟨t,z,ht,hm,hd⟩ := hr
  refine mem_image.mpr ⟨z, mem_tailFinset.mpr ⟨t,ht⟩, ?_⟩
  have h : ∃ m, ∃ t, IsTail π D t z ∧ (decode π L.mask D t).2 = L.blocks m := ⟨m,t,ht,hm⟩
  obtain ⟨u,hu,he⟩ := h.choose_spec
  dsimp only [key]
  rw [dite_eq_left h]
  apply L.injective
  rw [← he, hg.1 z u t hu ht, hm]

private theorem recorded_fun (m d e) (hd : recorded L π D m d) (he : recorded L π D m e) : d = e := by
  obtain ⟨t,z,_,ht,rfl⟩ := hd
  obtain ⟨u,w,_,hu,rfl⟩ := he
  have eq := congrArg (absorbTail (spongePerm (L.mask, D.fill.2.1, D.fill.2.2) π)) (ht.trans hu.symm)
  unfold decode at eq
  rw [(absorb_unwind _ t).2, (absorb_unwind _ u).2] at eq
  rw [eq]

private theorem old_record (he : Extends E D) {m d t z} (ht : IsTail π D t z)
    (hm : (decode π L.mask E t).2 = L.blocks m) (hd : L.output (decode π L.mask E t).1.1 = d) :
    recorded L π D m d := by
  rw [stable L he ht] at hm hd
  exact ⟨t,z,ht,hm,hd⟩

/-- Outside the exceptional capacity set, one fixed message suffices for every fresh answer. -/
private theorem one_message (hg : Good π D) {x : X} (hx : D.k' x = none) :
    ∃ m zi, ∀ y ∉ badCompleteK' π D x, ∀ a b,
      recorded L π { D with k' := Function.update D.k' x (some y) } a b →
      recorded L π D a b ∨ a = m ∧ b = L.output (x + L.mask (zi + y)) := by
  by_cases hp : ∃ zi, (x, zi) ∈ IP π D
  · obtain ⟨zi, xp, zp, v, ⟨t,ht⟩, hk, he⟩ := hp
    let bs := (decode π L.mask D t).2 ++ [xp - (decode π L.mask D t).1.1]
    refine ⟨Function.invFun L.blocks bs, zi, ?_⟩
    rintro y hy a b ⟨u,z,hu,ha,hb⟩
    obtain ⟨hcases, hg'⟩ := update_k'_of_not_mem hg hx hy
    rcases hcases with ⟨hn,-⟩ | ⟨s,w,p,c,i,hs,hk₁,he₁,htails,-⟩
    · exact absurd ⟨xp,zp,v,⟨t,ht⟩,hk,he⟩ (hn zi)
    rcases (htails u z).mp hu with old | ⟨_, hz⟩
    · exact Or.inl (old_record L (extends_update_k' hx) old ha hb)
    have hi : i = zi := congrArg Prod.snd (hg.2 (x,i) ⟨p,w,c,⟨s,hs⟩,hk₁,he₁⟩
      (x,zi) ⟨xp,zp,v,⟨t,ht⟩,hk,he⟩ rfl)
    subst i z
    let E : Dbs X Z := { D with k' := Function.update D.k' x (some y) }
    have hext : Extends E D := extends_update_k' hx
    have hy' : E.k' x = some y := Function.update_self ..
    have hnew := hg'.1 _ u (t ++ [xp]) hu (.snoc (ht.mono hext) (hext.1 _ _ hk) he hy')
    rw [hnew, decode_last L.mask hext ht hk he hy'] at ha hb
    refine Or.inr ⟨?_, hb.symm⟩
    change bs = L.blocks a at ha
    rw [ha, Function.leftInverse_invFun L.injective a]
  · refine ⟨[], 0, ?_⟩
    rintro y hy a b ⟨t,z,ht,ha,hb⟩
    rcases (update_k'_of_not_mem hg hx hy).1 with ⟨-,h⟩ | ⟨s,w,p,c,i,hs,hk,he,-⟩
    · exact Or.inl (old_record L (extends_update_k' hx) ((h t z).mp ht) ha hb)
    · exact absurd ⟨i,p,w,c,⟨s,hs⟩,hk,he⟩ hp

private theorem count_fibers {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    (s e : Finset A) (v : Finset C) (f : A → C) (k : ℕ)
    (hf : ∀ c, #(univ.filter fun a ↦ f a = c) ≤ k)
    (hs : ∀ a ∈ s, a ∉ e → f a ∈ v) : s.card ≤ e.card + v.card * k := by
  let g := fun c ↦ univ.filter fun a ↦ f a = c
  refine le_trans (card_le_card (t := e ∪ v.biUnion g) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ k fun c _ ↦ hf c) _))
  intro a ha
  by_cases h : a ∈ e
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_biUnion.mpr ⟨f a, hs a ha h, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)

private theorem count_last (hπ : PermGood π 18) (hb : Hazard B T n) (hg : Good π D)
    (hn : ¬ B (recorded L π D)) (hk : D.k.size < T) (hk' : D.k'.size < T)
    {x : X} (hx : D.k' x = none) :
    #(univ.filter fun y ↦ ({ D with k' := Function.update D.k' x (some y) } : Dbs X Z) ∈ bad L π B) ≤
      54 * (T + 1)^3 + n * 2^256 := by
  obtain ⟨m,zi,hnew⟩ := one_message L hg hx
  let S := univ.filter fun d : DigestBytes ↦ B (fun a b ↦ recorded L π D a b ∨ a = m ∧ b = d)
  have hs : S.card ≤ n := hb.fresh (recorded_size L hg hk') (recorded_fun L) hn m
  refine le_trans (count_fibers _ (badCompleteK' π D x) S (fun y ↦ L.output (x + L.mask (zi + y)))
    _ (L.fiber x zi) ?_) (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hs))
  · intro y hy h
    have he := Or.resolve_left (mem_filter.mp hy).2 (not_not.mpr (good_update_k' hg hx h))
    simp only [S, mem_filter, mem_univ, true_and]
    exact hb.mono (hnew y h) he
  · exact (card_badCompleteK'_le hg hπ hk.le hk'.le).trans
      ((Nat.le_add_right _ T).trans (rateK'_le (G := 18) (by decide) T))

theorem bad_fresh (hπ : PermGood π 18) (hb : Hazard B T n) :
    FreshBound (bad L π B) T (((54 * (T + 1)^3 + n * 2^256 : ℕ) : ℝ≥0∞) / 2^512) where
  h D hd _ _ _ z _ := by
    have h : ∀ u, ({D with h := Function.update D.h z (some u)} : Dbs X Z) ∉ bad L π B :=
      fun u h ↦ hd (bad_mono L (D := {D with h := Function.update D.h z (some u)}) (E := D)
        hb ⟨fun _ _ hh ↦ hh, fun _ _ hh ↦ hh⟩ h)
    simp only [h, filter_false, card_empty, Nat.cast_zero, ENNReal.zero_div, zero_le]
  k D hd _ hk hk' x hx := by
    have hg : Good π D := by_contra fun h ↦ hd (Or.inl h)
    rw [L.size, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    refine le_trans (card_le_card (t := badAttachK π D x) ?_)
      ((card_badAttachK_le hg hπ hk.le hk'.le).trans ((rateK_le T 18).trans (Nat.le_add_right _ _)))
    intro y hy
    by_contra h
    rcases (mem_filter.mp hy).2 with hbad | hbad
    · exact hbad (good_update_k hg hx h)
    · apply hd (Or.inr (hb.mono _ hbad))
      rintro m d ⟨t,z,ht,hm,ho⟩
      exact old_record L (extends_update_k hx) ((isTail_update_k_iff hg hx h t z).mp ht) hm ho
  k' D hd _ hk hk' x hx := by
    rw [L.size, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    exact count_last L hπ hb (by_contra fun h ↦ hd (Or.inl h)) (fun h ↦ hd (Or.inr h)) hk hk' hx

end leanDA.Proof.Quantum
