module

public import Proof.Sponge.HashOracle
public import Proof.Common.Prob
public import Proof.Common.Indiff

@[expose] public section

/-!
# The model with a hash oracle is the real world of indifferentiability

The model with a hash oracle (`HSpec d`, `runH`) answers `π` on the `25` lanes; the real world of
the generic sponge's indifferentiability game (`Common.realGame`) answers `π` on the split state
`State d`. A game with its permutation queries read on the split state (`relabel`) has, in the real
world, the distribution it has in the model (`runH_relabel`), and the same permutation calls
(`queryCostAtMost_relabel`). The lazily sampled permutation through a bijection is the lazily
sampled permutation (`lazyPerm_relabel`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Sponge

open Common
open LeanVM.Semantics (KeccakState)

/-! ## A fresh answer through a bijection -/

section Avoiding

variable {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [SampleableType S₁]
  [Fintype S₂] [DecidableEq S₂] [SampleableType S₂]

omit [Fintype S₁] [DecidableEq S₁] [SampleableType S₁] [Fintype S₂] [DecidableEq S₂]
  [SampleableType S₂] in
theorem mem_map_equiv (e : S₁ ≃ S₂) (l : List S₁) (y : S₂) : y ∈ l.map e ↔ e.symm y ∈ l := by
  constructor
  · rintro hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    simpa using ha
  · intro hm
    exact List.mem_map.mpr ⟨e.symm y, hm, by simp⟩

/-- **A uniform draw avoiding a list, through a bijection**, is a uniform draw avoiding the
list's image. -/
theorem uniformAvoiding_map (e : S₁ ≃ S₂) (l : List S₁) :
    e <$> uniformAvoiding l =ᵈ uniformAvoiding (l.map e) := by
  by_cases h : ∃ y, y ∉ l
  · have h' : ∃ y, y ∉ l.map e := by
      obtain ⟨y, hy⟩ := h
      exact ⟨e y, fun hm ↦ hy (by simpa using hm)⟩
    have hcard : (Finset.univ.filter fun y ↦ y ∉ l.map e).card =
        (Finset.univ.filter fun y ↦ y ∉ l).card := by
      refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h)
        (fun y hy ↦ ⟨e y, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact fun hm ↦ hy (by simpa using List.mem_map_of_mem (f := e) hm)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa using hy
    refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun y ↦ ?_
    rw [prEvent_map]
    have e1 := Common.prEvent_uniformAvoiding h (fun x ↦ e x = y)
    have e2 := Common.prEvent_uniformAvoiding h' (fun x ↦ x = y)
    rw [e1, e2, hcard]
    congr 2
    by_cases hy : y ∈ l.map e
    · have hy' : e.symm y ∈ l := (mem_map_equiv e l y).mp hy
      rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
        refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_ <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      · exact hx.1 (hx.2 ▸ hy)
      · exact hx.1 (by rw [← e.symm_apply_apply x, hx.2]; exact hy')
    · have hy' : e.symm y ∉ l := fun hm ↦ hy ((mem_map_equiv e l y).mpr hm)
      rw [Finset.card_eq_one.mpr ⟨y, ?_⟩, Finset.card_eq_one.mpr ⟨e.symm y, ?_⟩]
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; simp
        · rintro rfl; exact ⟨hy', by simp⟩
      · ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · rintro rfl; exact ⟨hy, rfl⟩
  · have h' : ¬ ∃ y, y ∉ l.map e := by
      rintro ⟨y, hy⟩
      exact h ⟨e.symm y, fun hm ↦ hy (by simpa using List.mem_map_of_mem (f := e) hm)⟩
    simp only [uniformAvoiding, h, h', ↓reduceDIte]
    exact SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective

end Avoiding

/-! ## The lazily sampled permutation through a bijection -/

section Perm

variable {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁] [SampleableType S₁]
  [Fintype S₂] [DecidableEq S₂] [SampleableType S₂]

/-- The edges of a log, read through `f`. -/
def logMap (f : S₂ → S₁) (E : PermutationEdges S₂) : PermutationEdges S₁ :=
  E.map fun p ↦ (f p.1, f p.2)

/-- A query read through `e`. -/
def mapQ (e : S₁ ≃ S₂) : PermutationQuery S₁ → PermutationQuery S₂
  | .forward x => .forward (e x)
  | .inverse y => .inverse (e y)

omit [Fintype S₁] [SampleableType S₁] [Fintype S₂] [SampleableType S₂] in
theorem fwdLookup_logMap (e : S₁ ≃ S₂) (E : PermutationEdges S₂) (x : S₁) :
    forwardLookup (logMap e.symm E) x = (forwardLookup E (e x)).map e.symm := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = e x
    · subst h; simp [logMap, forwardLookup]
    · have h' : ¬ e.symm a = x := fun h' ↦ h (by rw [← h']; simp)
      simp only [logMap, List.map_cons, forwardLookup, h, h', ↓reduceIte] at ih ⊢
      exact ih

omit [Fintype S₁] [SampleableType S₁] [Fintype S₂] [SampleableType S₂] in
theorem invLookup_logMap (e : S₁ ≃ S₂) (E : PermutationEdges S₂) (y : S₁) :
    inverseLookup (logMap e.symm E) y = (inverseLookup E (e y)).map e.symm := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : b = e y
    · subst h; simp [logMap, inverseLookup]
    · have h' : ¬ e.symm b = y := fun h' ↦ h (by rw [← h']; simp)
      simp only [logMap, List.map_cons, inverseLookup, h, h', ↓reduceIte] at ih ⊢
      exact ih

/-- **The lazily sampled permutation through a bijection**: a query read through `e` against the
permutation on `S₂`, its answer and edges read back, is the query against the permutation on
`S₁` with the edges read back. -/
theorem lazyPerm_relabel (e : S₁ ≃ S₂) (q : PermutationQuery S₁) (E : PermutationEdges S₂) :
    Prod.map e.symm (logMap e.symm) <$> (lazyRandomPermutation (mapQ e q)).run E =ᵈ
      (lazyRandomPermutation q).run (logMap e.symm E) := by
  cases q with
  | forward x =>
    simp only [mapQ, lazyRandomPermutation, StateT.run_mk, fwdLookup_logMap]
    rcases h : forwardLookup E (e x) with _ | y
    · simp only [Option.map_none, Functor.map_map]
      have hl : (logMap e.symm E).map Prod.snd = (E.map Prod.snd).map e.symm := by
        simp [logMap, Function.comp_def]
      rw [hl]
      refine EvalDistEq.trans ?_ ((uniformAvoiding_map e.symm _).map
        fun y ↦ (y, (x, y) :: logMap e.symm E))
      rw [Functor.map_map]
      simp [logMap]
    · simp
  | inverse y =>
    simp only [mapQ, lazyRandomPermutation, StateT.run_mk, invLookup_logMap]
    rcases h : inverseLookup E (e y) with _ | x
    · simp only [Option.map_none, Functor.map_map]
      have hl : (logMap e.symm E).map Prod.fst = (E.map Prod.fst).map e.symm := by
        simp [logMap, Function.comp_def]
      rw [hl]
      refine EvalDistEq.trans ?_ ((uniformAvoiding_map e.symm _).map
        fun x ↦ (x, (x, y) :: logMap e.symm E))
      rw [Functor.map_map]
      simp [logMap]
    · simp

end Perm

/-! ## Stateful computations related through a projection of the state -/

section StRel

variable {σ₁ σ₂ α β : Type}

/-- Two stateful computations related through a projection of their states: run from any state
and its projection, they agree in distribution, the first's final state projected. -/
def StRel (proj : σ₁ → σ₂) (m₁ : StateT σ₁ ProbComp α) (m₂ : StateT σ₂ ProbComp α) : Prop :=
  ∀ s, Prod.map id proj <$> m₁.run s =ᵈ m₂.run (proj s)

theorem StRel.pure (proj : σ₁ → σ₂) (a : α) :
    StRel proj (pure a : StateT σ₁ ProbComp α) (pure a) := fun s ↦ by
  simp only [StateT.run_pure, map_pure, Prod.map_apply, id_eq]
  exact EvalDistEq.rfl

theorem StRel.bind {proj : σ₁ → σ₂} {m₁ : StateT σ₁ ProbComp α} {m₂ : StateT σ₂ ProbComp α}
    {k₁ : α → StateT σ₁ ProbComp β} {k₂ : α → StateT σ₂ ProbComp β} (h : StRel proj m₁ m₂)
    (hk : ∀ a, StRel proj (k₁ a) (k₂ a)) : StRel proj (m₁ >>= k₁) (m₂ >>= k₂) := fun s ↦ by
  simp only [StateT.run_bind, map_bind]
  calc (m₁.run s >>= fun z ↦ Prod.map id proj <$> (k₁ z.1).run z.2)
      =ᵈ (m₁.run s >>= fun z ↦ (k₂ z.1).run (proj z.2)) :=
        EvalDistEq.bind_right _ fun z ↦ hk z.1 z.2
    _ = ((Prod.map id proj <$> m₁.run s) >>= fun z ↦ (k₂ z.1).run z.2) := by
        rw [bind_map_left]; rfl
    _ =ᵈ (m₂.run (proj s) >>= fun z ↦ (k₂ z.1).run z.2) := EvalDistEq.bind_left (h s) _

theorem StRel.map {proj : σ₁ → σ₂} {m₁ : StateT σ₁ ProbComp α} {m₂ : StateT σ₂ ProbComp α}
    (h : StRel proj m₁ m₂) (f : α → β) : StRel proj (f <$> m₁) (f <$> m₂) := fun s ↦ by
  simp only [StateT.run_map, Functor.map_map]
  have := (h s).map (Prod.map f id)
  simp only [Functor.map_map] at this
  exact this

theorem absorbAll_rel {d : ℕ} {proj : σ₁ → σ₂} (π₁ : State d → StateT σ₁ ProbComp (State d))
    (π₂ : State d → StateT σ₂ ProbComp (State d)) (h : ∀ x, StRel proj (π₁ x) (π₂ x)) :
    ∀ (st : State d) (bs : List (Block d)),
      StRel proj (absorbAll π₁ st bs) (absorbAll π₂ st bs)
  | st, [] => StRel.pure proj st
  | st, B :: bs => by
    rw [absorbAll_cons, absorbAll_cons]
    exact StRel.bind (h _) fun y ↦ absorbAll_rel π₁ π₂ h y bs

end StRel

/-! ## The model with a hash oracle on the split state -/

variable {d : ℕ} (hd : d ≤ 17)

/-- The edges of a log on the split state, read on lanes. -/
abbrev projLog : PermutationEdges (State d) → PermutationEdges KeccakState :=
  logMap (stateEquiv hd).symm

/-- A forward query on the split state is the forward query on lanes, read on the split state. -/
theorem fwd_rel (x : State d) :
    StRel (projLog hd) (lazyRandomPermutation (.forward x))
      (toState d <$> lazyRandomPermutation (S := KeccakState) (.forward (ofState d x))) := by
  intro s
  have h := (lazyPerm_relabel (stateEquiv hd) (.forward (ofState d x)) s).map
    (Prod.map (toState d) id)
  simp only [mapQ, Functor.map_map] at h
  change _ =ᵈ _ at h
  rw [show (stateEquiv hd) (ofState d x) = x from toState_ofState hd x] at h
  have e : (fun a ↦ Prod.map (toState d) id (Prod.map (stateEquiv hd).symm
      (logMap (stateEquiv hd).symm) a)) = Prod.map id (projLog hd) := by
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Prod.map_apply, id_eq]
    exact Prod.ext (toState_ofState hd a) rfl
  rw [e] at h
  rw [StateT.run_map]
  exact h

/-- **A game of the model with its permutation queries read on the split state**: coins and the
hash as they are, a query `π x` or `π⁻¹ y` the query on the split `x` or `y`, its answer read back
on lanes. -/
def relabel : QueryImpl (HSpec d) (OracleComp (dSpec (List UInt8) (Out d) (State d)))
  | .inl n => liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inl n))
  | .inr (.inl m) => liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inr (.inl m)))
  | .inr (.inr q) => ofState d <$>
      liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inr (.inr (mapQ (stateEquiv hd) q))))

/-- Each query of the model is its query on the split state, the edges read on lanes. -/
theorem relabel_step (t : (HSpec d).Domain) (s : PermutationEdges (State d)) :
    Prod.map id (projLog hd) <$> ((realImpl (shakePadding d) iv ∘ₛ relabel hd) t).run s =ᵈ
      (hImpl d t).run (projLog hd s) := by
  rcases t with n | m | q
  · simp only [QueryImpl.apply_compose, relabel, simulateQ_spec_query, realImpl, hImpl]
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, map_bind, map_pure,
      Prod.map_apply, id_eq]
    exact EvalDistEq.rfl
  · simp only [QueryImpl.apply_compose, relabel, simulateQ_spec_query, realImpl, hImpl, hashOut,
      spongeWith]
    exact (StRel.map (absorbAll_rel _ _ (fwd_rel hd) _ _) _) s
  · simp only [QueryImpl.apply_compose, relabel, simulateQ_map, simulateQ_spec_query, realImpl,
      hImpl]
    have h := lazyPerm_relabel (stateEquiv hd) q s
    rw [StateT.run_map, Functor.map_map]
    exact h

/-- **A game of the model is the real world's game on the split state**: against the lazily
sampled permutations, they have one distribution. -/
theorem runH_relabel {α : Type} (G : OracleComp (HSpec d) α) :
    runH d G =ᵈ realGame (shakePadding d) iv (simulateQ (relabel hd) G) := by
  have h := map_run_simulateQ_evalDistEq_of_inv (realImpl (shakePadding d) iv ∘ₛ relabel hd)
    (hImpl d) (fun _ ↦ True) (projLog hd) (fun _ _ _ _ _ ↦ trivial)
    (fun t s _ ↦ relabel_step hd t s) G [] trivial
  have h2 := h.map Prod.fst
  simp only [Functor.map_map] at h2
  rw [runH, realGame, StateT.run'_eq, StateT.run'_eq, ← QueryImpl.simulateQ_compose]
  exact h2.symm

/-- **A game on the split state makes the game's permutation calls**, a hash of `n` bytes costing
the `⌊n / 136⌋ + 1` blocks of its padding. -/
theorem queryCostAtMost_relabel {α : Type} {G : OracleComp (HSpec d) α} {Q : ℕ}
    (h : QueryCostAtMost G (hashCost d) Q) :
    QueryCostAtMost (simulateQ (relabel hd) G) (queryCost (Dg := Out d) (shakePadding d)) Q := by
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inl n)) >>=
        fun u ↦ simulateQ (relabel hd) (k u)) _ Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨Nat.zero_le _, fun u ↦ ih u (h.2 u)⟩
    · change QueryCostAtMost (liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inr (.inl m)))
        >>= fun u ↦ simulateQ (relabel hd) (k u)) _ Q
      have hc : queryCost (Dg := Out d) (St := State d) (shakePadding d) (.inr (.inl m)) =
          hashCost d (.inr (.inl m)) := by
        simp only [queryCost, hashCost, shakePadding_pad, shakePad, length_padBlocks]
        rfl
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr
        ⟨hc ▸ h.1, fun u ↦ hc ▸ ih u (h.2 u)⟩
    · change QueryCostAtMost ((ofState d <$> liftM ((dSpec (List UInt8) (Out d) (State d)).query
        (.inr (.inr (mapQ (stateEquiv hd) q))))) >>= fun u ↦ simulateQ (relabel hd) (k u)) _ Q
      rw [bind_map_left]
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨h.1, fun u ↦ ih _ (h.2 _)⟩

end leanDA.Sponge

end
