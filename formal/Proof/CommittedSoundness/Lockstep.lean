module

public import Proof.CommittedSoundness.Coupling

@[expose] public section

/-!
# The miss log in lockstep with the challenge oracle

After fv-pq-da, `CommittedSoundness/Lockstep.lean`, and VCVio's
`FiatShamir/Sigma/Fork.lean`, with the hash point `M × Commit` replaced by the commitment `Com`.
`runTrace` is logged at the outer level, where only coins and the counted challenge oracle
`Sum.inr ()` are visible. The miss log of the simulator moves in lockstep with the outer
challenge queries:

* the miss log grows by one entry per outer challenge query (`runTrace_queryLog_length_eq`);
* each miss-log entry is cached with the answer at the matching outer challenge position
  (`runTrace_cache_outer_lockstep`);
* two runs whose outer logs share a prefix up to a challenge query (whose answers may differ)
  agree on the miss log up to and including that query (`runTrace_queryLog_take_eq`).

Two corollaries feed the replay fork: the fork point names an existing outer challenge query
(`runTrace_forkPoint_CfReachable`), and both branches of a successful contextual fork agree on
the commitment and on the miss log up to the fork point (`runTrace_com_eq_of_mem_contextFork`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanDa.CommittedSoundness

variable {Vec Com L : Type} [DecidableEq Com]

/-! ## One logged step of the simulator

A coin query is forwarded and logged; a random-oracle query either hits the cache and logs
nothing, or misses, logs one challenge query, caches its answer and appends the commitment to
the miss log. -/

private lemma support_step_inl (i : ℕ) (s : SimState Com L)
    (z : ((unifSpec + (Com →ₒ L)).Range (Sum.inl i) × SimState Com L) ×
      QueryLog (wrappedSpec L)) :
    z ∈ support ((simulateQ (wrappedSpec L).loggingOracle
      (((unifForward Com L + roImpl Com L) (Sum.inl i)).run s)).run) ↔
    ∃ u : (unifSpec + (Com →ₒ L)).Range (Sum.inl i),
      z = ((u, s), [⟨Sum.inl i, u⟩]) := by
  obtain ⟨c₀, l₀⟩ := s
  have hrun : ((unifForward Com L + roImpl Com L) (Sum.inl i)).run (c₀, l₀) =
      (liftM ((wrappedSpec L).query (Sum.inl i)) : OracleComp _ _) >>=
        fun u ↦ pure (u, (c₀, l₀)) := by
    simp [QueryImpl.add_apply_inl, unifForward]
  rw [hrun]
  change z ∈ support (simulateQ loggingOracle
      ((liftM ((wrappedSpec L).query (Sum.inl i)) : OracleComp _ _) >>=
        fun u ↦ (pure (u, (c₀, l₀)) : OracleComp _ _))).run ↔ _
  rw [OracleComp.run_simulateQ_loggingOracle_query_bind
    (spec := wrappedSpec L) (Sum.inl i) (fun u ↦ pure (u, (c₀, l₀)))]
  simp only [support_bind, support_map, support_query, Set.mem_univ, simulateQ_pure,
    WriterT.run_pure', support_pure, Set.image_singleton, Set.iUnion_const]
  exact Set.mem_iUnion.trans (exists_congr fun _ ↦ Set.mem_singleton_iff)

private lemma support_step_inr (com : Com) (s : SimState Com L)
    (z : ((unifSpec + (Com →ₒ L)).Range (Sum.inr com) × SimState Com L) ×
      QueryLog (wrappedSpec L)) :
    z ∈ support ((simulateQ (wrappedSpec L).loggingOracle
      (((unifForward Com L + roImpl Com L) (Sum.inr com)).run s)).run) ↔
    (∃ v, s.1 com = some v ∧ z = ((v, s), [])) ∨
    (s.1 com = none ∧ ∃ v,
      z = ((v, (s.1.cacheQuery com v, s.2 ++ [com])), [⟨Sum.inr (), v⟩])) := by
  obtain ⟨c₀, l₀⟩ := s
  by_cases hcache : c₀ com = none
  · have hrun : ((unifForward Com L + roImpl Com L) (Sum.inr com)).run (c₀, l₀) =
        (liftM ((wrappedSpec L).query (Sum.inr ())) : OracleComp _ _) >>=
          fun v ↦ pure (v, (c₀.cacheQuery com v, l₀ ++ [com])) := by
      rw [QueryImpl.add_apply_inr]
      exact roImpl_run_miss hcache
    rw [hrun]
    change z ∈ support (simulateQ loggingOracle
        ((liftM ((wrappedSpec L).query (Sum.inr ())) : OracleComp _ _) >>=
          fun v ↦ (pure (v, (c₀.cacheQuery com v, l₀ ++ [com])) :
            OracleComp _ _))).run ↔ _
    rw [OracleComp.run_simulateQ_loggingOracle_query_bind
      (spec := wrappedSpec L) (Sum.inr ())
      (fun v ↦ pure (v, (c₀.cacheQuery com v, l₀ ++ [com])))]
    simp only [support_bind, support_map, support_query, Set.mem_univ,
      simulateQ_pure, WriterT.run_pure', support_pure, Set.image_singleton,
      Set.iUnion_const]
    refine ⟨fun ⟨_, ⟨v, rfl⟩, hzeq⟩ ↦ Or.inr ⟨hcache, v, hzeq⟩, ?_⟩
    rintro (⟨v, hv, _⟩ | ⟨_, v, hzeq⟩)
    · exact absurd hv.symm (hcache ▸ Option.some_ne_none v)
    · exact ⟨_, ⟨v, rfl⟩, hzeq⟩
  · rcases Option.ne_none_iff_exists.mp hcache with ⟨v, hv⟩
    have hrun : ((unifForward Com L + roImpl Com L) (Sum.inr com)).run (c₀, l₀) =
        pure (v, (c₀, l₀)) := by
      rw [QueryImpl.add_apply_inr]
      exact roImpl_run_hit hv.symm
    rw [hrun]
    change z ∈ support (simulateQ loggingOracle
        (pure (v, (c₀, l₀)) : OracleComp _ _)).run ↔ _
    simp only [simulateQ_pure, WriterT.run_pure', support_pure]
    refine ⟨fun h ↦ Or.inl ⟨v, hv.symm, h⟩, ?_⟩
    rintro (⟨v', hv', hzeq⟩ | ⟨h0, _⟩)
    · obtain rfl : v = v' := Option.some_inj.mp (hv.trans hv')
      exact hzeq
    · exact absurd h0 (Option.ne_none_iff_exists.mpr ⟨v, hv⟩)

/-! ## Invariants of the logged simulation -/

/-- An invariant of the simulator state and the outer log that every logged step preserves
holds at the end of the logged simulation. -/
private theorem preservesInv_layered {γ : Type}
    (Inv : SimState Com L → QueryLog (wrappedSpec L) → Prop)
    (hstep : ∀ t (s : SimState Com L) (w : QueryLog (wrappedSpec L)),
      Inv s w →
      ∀ z ∈ support ((simulateQ (wrappedSpec L).loggingOracle
        (((unifForward Com L + roImpl Com L) t).run s)).run),
      Inv z.1.2 (w ++ z.2))
    (Y : OracleComp (unifSpec + (Com →ₒ L)) γ)
    (s₀ : SimState Com L) (w₀ : QueryLog (wrappedSpec L))
    (hinit : Inv s₀ w₀)
    {z : (γ × SimState Com L) × QueryLog (wrappedSpec L)}
    (hz : z ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run s₀)).run)) :
    Inv z.1.2 (w₀ ++ z.2) := by
  classical
  induction Y using OracleComp.inductionOn generalizing s₀ w₀ z with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
        support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simpa using hinit
  | query_bind t oa ih =>
      rw [run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', support_bind] at hz
      simp only [Set.mem_iUnion, support_map, Set.mem_image] at hz
      obtain ⟨us_w, hus_w, pw, hpw, rfl⟩ := hz
      simp only [Prod.map_fst, Prod.map_snd, id_eq, ← List.append_assoc]
      exact ih us_w.1.1 (s₀ := us_w.1.2) (w₀ := w₀ ++ us_w.2)
        (hstep t s₀ w₀ hinit us_w hus_w) hpw

/-- The miss log grows by the number of outer challenge queries. -/
private theorem queryLog_length_eq_outer_inr_count {γ : Type}
    (Y : OracleComp (unifSpec + (Com →ₒ L)) γ)
    (c₀ : (Com →ₒ L).QueryCache) (l₀ : List Com) {z : γ × SimState Com L}
    {outerLog : QueryLog (wrappedSpec L)} (hz : (z, outerLog) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run)) :
    z.2.2.length = l₀.length + outerLog.countQ (· = Sum.inr ()) := by
  have h := preservesInv_layered
    (Inv := fun s w ↦ s.2.length = l₀.length + w.countQ (· = Sum.inr ()))
    (hstep := ?_) Y (c₀, l₀) [] (by simp [QueryLog.countQ]) hz
  · simpa [List.nil_append] using h
  · intro t s w hI z hz
    cases t with
    | inl i =>
        rw [support_step_inl] at hz
        obtain ⟨u, rfl⟩ := hz
        simpa [QueryLog.countQ, QueryLog.getQ, QueryLog.countQ_append] using hI
    | inr com =>
        rw [support_step_inr] at hz
        rcases hz with ⟨v, _, rfl⟩ | ⟨_, v, rfl⟩
        · simpa using hI
        · have h1 : QueryLog.countQ (spec := wrappedSpec L)
              [⟨Sum.inr (), v⟩] (· = Sum.inr ()) = 1 := by
            simp [QueryLog.countQ, QueryLog.getQ]
          simp only [List.length_append, List.length_singleton, QueryLog.countQ_append, h1, hI]
          lia

/-- The miss log only extends `l₀`, the cache only grows, and every new miss-log entry is
cached with the answer at the matching outer challenge position. -/
private theorem queryLog_cache_outer_lockstep {γ : Type}
    (Y : OracleComp (unifSpec + (Com →ₒ L)) γ) (c₀ : (Com →ₒ L).QueryCache)
    (l₀ : List Com) {z : γ × SimState Com L}
    {outerLog : QueryLog (wrappedSpec L)}
    (hz : (z, outerLog) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run)) :
    (∃ l_new, z.2.2 = l₀ ++ l_new) ∧
    (∀ com ω, c₀ com = some ω → z.2.1 com = some ω) ∧
    (∀ i, l₀.length ≤ i → ∀ (h_hi : i < z.2.2.length),
      ∃ ω, z.2.1 (z.2.2[i]'h_hi) = some ω ∧
        QueryLog.getQueryValue? outerLog (Sum.inr ()) (i - l₀.length) = some ω) := by
  classical
  induction Y using OracleComp.inductionOn generalizing c₀ l₀ z outerLog with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hz
      obtain ⟨hz_eq, hlog_eq⟩ := hz
      subst hz_eq
      subst hlog_eq
      refine ⟨⟨[], by simp⟩, fun _ _ h ↦ h, ?_⟩
      intro i h_lo h_hi
      change i < l₀.length at h_hi
      lia
  | query_bind t oa ih =>
      rw [run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', support_bind] at hz
      simp only [Set.mem_iUnion, support_map, Set.mem_image] at hz
      obtain ⟨us_w, hus_w, pw, hpw, hz_eq⟩ := hz
      have hih := ih (u := us_w.1.1) (c₀ := us_w.1.2.1) (l₀ := us_w.1.2.2)
        (z := pw.1) (outerLog := pw.2) hpw
      have hz_eq' : (pw.1, us_w.2 ++ pw.2) = (z, outerLog) := by
        rw [show ((pw.1, us_w.2 ++ pw.2) : _ × QueryLog (wrappedSpec L)) =
              Prod.map id (fun x ↦ us_w.2 ++ x) pw from rfl]
        exact hz_eq
      obtain ⟨hz_eq1, hz_eq2⟩ := Prod.mk.inj hz_eq'
      subst hz_eq1
      subst hz_eq2
      cases t with
      | inl j =>
          rw [support_step_inl] at hus_w
          obtain ⟨u, rfl⟩ := hus_w
          obtain ⟨⟨l_new, hpref⟩, hmono, hlock⟩ := hih
          refine ⟨⟨l_new, hpref⟩, hmono, ?_⟩
          intro i h_lo h_hi
          obtain ⟨ω, hcache, hlog⟩ := hlock i h_lo h_hi
          refine ⟨ω, hcache, ?_⟩
          change QueryLog.getQueryValue?
            ((⟨Sum.inl j, u⟩ : (j : ℕ ⊕ Unit) × (wrappedSpec L).Range j) ::
              pw.2) (Sum.inr ()) (i - l₀.length) = some ω
          rw [QueryLog.getQueryValue?_cons_of_ne _ _ _ _ Sum.inl_ne_inr]
          exact hlog
      | inr com =>
          rw [support_step_inr] at hus_w
          rcases hus_w with ⟨v, _hcache, rfl⟩ | ⟨hcache, v, rfl⟩
          · obtain ⟨⟨l_new, hpref⟩, hmono, hlock⟩ := hih
            refine ⟨⟨l_new, hpref⟩, hmono, ?_⟩
            intro i h_lo h_hi
            obtain ⟨ω, hcacheω, hlogω⟩ := hlock i h_lo h_hi
            refine ⟨ω, hcacheω, ?_⟩
            change QueryLog.getQueryValue? ([] ++ pw.2)
              (Sum.inr ()) (i - l₀.length) = some ω
            rw [List.nil_append]
            exact hlogω
          · change L at v
            dsimp only at hcache
            obtain ⟨⟨l_new', hpref'⟩, hmono', hlock'⟩ := hih
            dsimp only at hpref' hmono' hlock'
            have hpref_z : pw.1.2.2 = l₀ ++ ([com] ++ l_new') := by
              rw [hpref']
              simp [List.append_assoc]
            refine ⟨⟨[com] ++ l_new', hpref_z⟩, ?_, ?_⟩
            · intro com' ω hmc'
              apply hmono'
              by_cases heq : com' = com
              · subst heq
                rw [hcache] at hmc'
                exact (Option.some_ne_none ω hmc'.symm).elim
              · rwa [QueryCache.cacheQuery_of_ne _ _ heq]
            · intro i h_lo h_hi
              by_cases hi_eq : i = l₀.length
              · subst hi_eq
                have hidx : pw.1.2.2[l₀.length]'h_hi = com := by
                  have h_hi'' : l₀.length < (l₀ ++ ([com] ++ l_new')).length := by
                    rwa [← List.append_assoc, ← hpref']
                  have hcongr : pw.1.2.2[l₀.length]'h_hi =
                      (l₀ ++ ([com] ++ l_new'))[l₀.length]'h_hi'' :=
                    List.getElem_of_eq hpref_z _
                  rw [hcongr, List.getElem_append_right (Nat.le_refl _)]
                  simp
                refine ⟨v, ?_, ?_⟩
                · rw [hidx]
                  exact hmono' com v (QueryCache.cacheQuery_self c₀ com v)
                · change QueryLog.getQueryValue?
                    ((⟨Sum.inr (), v⟩ : (j : ℕ ⊕ Unit) × (wrappedSpec L).Range j) ::
                      pw.2) (Sum.inr ()) (l₀.length - l₀.length) = some v
                  rw [Nat.sub_self]
                  exact QueryLog.getQueryValue?_cons_self_zero (Sum.inr ()) v pw.2
              · have h_lo' : (l₀ ++ [com]).length ≤ i := by
                  simp only [List.length_append, List.length_singleton]
                  lia
                obtain ⟨ω, hcacheω, hlogω⟩ := hlock' i h_lo' h_hi
                refine ⟨ω, hcacheω, ?_⟩
                obtain ⟨k, hk⟩ : ∃ k, i - l₀.length = k + 1 := ⟨i - l₀.length - 1, by lia⟩
                have hk_eq : k = i - (l₀ ++ [com]).length := by
                  simp only [List.length_append, List.length_singleton] at hk ⊢
                  lia
                change QueryLog.getQueryValue?
                  ((⟨Sum.inr (), v⟩ : (j : ℕ ⊕ Unit) × (wrappedSpec L).Range j) ::
                    pw.2) (Sum.inr ()) (i - l₀.length) = some ω
                rw [hk, QueryLog.getQueryValue?_cons_self_succ, hk_eq]
                exact hlogω

/-- The final miss log starts with `l₀`. -/
private theorem queryLog_extends_l₀ {γ : Type} (Y : OracleComp (unifSpec + (Com →ₒ L)) γ)
    (c₀ : (Com →ₒ L).QueryCache) (l₀ : List Com) {z : γ × SimState Com L}
    {outerLog : QueryLog (wrappedSpec L)}
    (h : (z, outerLog) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run)) :
    z.2.2.take l₀.length = l₀ := by
  classical
  induction Y using OracleComp.inductionOn generalizing c₀ l₀ z outerLog with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨hz_eq, _⟩ := h
      rw [hz_eq]
      exact List.take_length
  | query_bind t oa ih =>
      rw [run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind', support_bind] at h
      simp only [Set.mem_iUnion, support_map, Set.mem_image] at h
      obtain ⟨us_w, hus_w, pw, hpw, hz_eq⟩ := h
      obtain ⟨hzeq, _⟩ := Prod.mk.inj hz_eq
      subst hzeq
      cases t with
      | inl i =>
          rw [support_step_inl] at hus_w
          obtain ⟨u, rfl⟩ := hus_w
          exact ih u c₀ l₀ hpw
      | inr com =>
          rw [support_step_inr] at hus_w
          rcases hus_w with ⟨v, _, rfl⟩ | ⟨_, v, rfl⟩
          · exact ih v c₀ l₀ hpw
          · calc pw.1.2.2.take l₀.length
                = (pw.1.2.2.take (l₀ ++ [com]).length).take l₀.length := by
                    rw [List.take_take, min_eq_left (by simp [List.length_append])]
              _ = (l₀ ++ [com]).take l₀.length := by
                    rw [ih v (c₀.cacheQuery com v) (l₀ ++ [com]) hpw]
              _ = l₀ := List.take_left

/-- Two logged runs whose outer logs share the prefix `p` agree on the miss log up to
`l₀.length` plus the number of challenge queries in `p`. -/
private theorem inner_prefix_det {γ : Type} (Y : OracleComp (unifSpec + (Com →ₒ L)) γ)
    (c₀ : (Com →ₒ L).QueryCache) (l₀ : List Com) {z₁ z₂ : γ × SimState Com L}
    {outerLog₁ outerLog₂ : QueryLog (wrappedSpec L)}
    (h₁ : (z₁, outerLog₁) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run))
    (h₂ : (z₂, outerLog₂) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run))
    (p suffix₁ suffix₂ : QueryLog (wrappedSpec L))
    (hlog₁ : outerLog₁ = p ++ suffix₁)
    (hlog₂ : outerLog₂ = p ++ suffix₂) :
    z₁.2.2.take (l₀.length + p.countQ (· = Sum.inr ())) =
      z₂.2.2.take (l₀.length + p.countQ (· = Sum.inr ())) := by
  classical
  induction Y using OracleComp.inductionOn generalizing
      c₀ l₀ z₁ z₂ outerLog₁ outerLog₂ p suffix₁ suffix₂ with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
      obtain ⟨hz₁_eq, houter₁'⟩ := h₁
      obtain ⟨hz₂_eq, _⟩ := h₂
      rw [houter₁'] at hlog₁
      have hp_empty : p = [] := by
        cases p with
        | nil => rfl
        | cons _ _ => simp at hlog₁
      subst hp_empty
      simp only [QueryLog.countQ, QueryLog.getQ_nil, List.length_nil, add_zero]
      rw [hz₁_eq, hz₂_eq]
  | query_bind t oa ih =>
      rw [run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind',
        support_bind] at h₁ h₂
      simp only [Set.mem_iUnion, support_map, Set.mem_image] at h₁ h₂
      obtain ⟨us_w₁, hus_w₁, pw₁, hpw₁, hz_eq₁⟩ := h₁
      obtain ⟨us_w₂, hus_w₂, pw₂, hpw₂, hz_eq₂⟩ := h₂
      have hz_eq'₁ : (pw₁.1, us_w₁.2 ++ pw₁.2) = (z₁, outerLog₁) := hz_eq₁
      have hz_eq'₂ : (pw₂.1, us_w₂.2 ++ pw₂.2) = (z₂, outerLog₂) := hz_eq₂
      obtain ⟨rfl, hz_eq2₁⟩ := Prod.mk.inj hz_eq'₁
      obtain ⟨rfl, hz_eq2₂⟩ := Prod.mk.inj hz_eq'₂
      have houter₁_eq : us_w₁.2 ++ pw₁.2 = p ++ suffix₁ := hz_eq2₁.trans hlog₁
      have houter₂_eq : us_w₂.2 ++ pw₂.2 = p ++ suffix₂ := hz_eq2₂.trans hlog₂
      cases t with
      | inl i =>
          rw [support_step_inl] at hus_w₁ hus_w₂
          obtain ⟨u₁, rfl⟩ := hus_w₁
          obtain ⟨u₂, rfl⟩ := hus_w₂
          cases p with
          | nil =>
              simp only [QueryLog.countQ, QueryLog.getQ_nil, List.length_nil, add_zero]
              rw [queryLog_extends_l₀ (oa u₁) c₀ l₀ hpw₁,
                queryLog_extends_l₀ (oa u₂) c₀ l₀ hpw₂]
          | cons p_head p_tail =>
              simp only [List.cons_append, List.cons.injEq] at houter₁_eq houter₂_eq
              obtain ⟨hhead₁, htail₁⟩ := houter₁_eq
              obtain ⟨hhead₂, htail₂⟩ := houter₂_eq
              have hu_eq : u₁ = u₂ := by
                obtain ⟨_, hheq⟩ := Sigma.mk.inj (hhead₁.trans hhead₂.symm)
                exact eq_of_heq hheq
              subst hu_eq
              have hpH_fst : p_head.1 ≠ Sum.inr () := by
                rw [← hhead₁]
                intro h
                cases h
              have hp_count :
                  QueryLog.countQ (spec := wrappedSpec L) (p_head :: p_tail)
                      (· = Sum.inr ()) =
                    QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ()) := by
                simp [QueryLog.countQ, QueryLog.getQ_cons, hpH_fst]
              rw [hp_count]
              exact ih u₁ c₀ l₀ hpw₁ hpw₂ p_tail suffix₁ suffix₂ htail₁ htail₂
      | inr com =>
          rw [support_step_inr] at hus_w₁ hus_w₂
          rcases hus_w₁ with ⟨v₁, hsome₁, rfl⟩ | ⟨hnone₁, v₁, rfl⟩
          · rcases hus_w₂ with ⟨v₂, hsome₂, rfl⟩ | ⟨hnone₂, v₂, rfl⟩
            · dsimp only at hsome₁ hsome₂
              rw [hsome₁] at hsome₂
              obtain rfl := Option.some.inj hsome₂
              exact ih v₁ c₀ l₀ hpw₁ hpw₂ p suffix₁ suffix₂ houter₁_eq houter₂_eq
            · dsimp only at hsome₁ hnone₂
              rw [hsome₁] at hnone₂
              contradiction
          · rcases hus_w₂ with ⟨v₂, hsome₂, rfl⟩ | ⟨hnone₂, v₂, rfl⟩
            · dsimp only at hnone₁ hsome₂
              rw [hnone₁] at hsome₂
              contradiction
            · change L at v₁ v₂
              cases p with
              | nil =>
                  simp only [QueryLog.countQ, QueryLog.getQ_nil, List.length_nil, add_zero]
                  have take_eq : ∀ (v : L)
                      (pw : (γ × SimState Com L) × QueryLog (wrappedSpec L)),
                      pw ∈ support ((simulateQ (wrappedSpec L).loggingOracle
                        ((simulateQ (unifForward Com L + roImpl Com L)
                          (oa v)).run (c₀.cacheQuery com v, l₀ ++ [com]))).run) →
                      pw.1.2.2.take l₀.length = l₀ := fun v pw h ↦ by
                    have hext := queryLog_extends_l₀
                      (oa v) (c₀.cacheQuery com v) (l₀ ++ [com]) h
                    calc pw.1.2.2.take l₀.length
                        = (pw.1.2.2.take (l₀ ++ [com]).length).take l₀.length := by
                            rw [List.take_take, min_eq_left (by simp [List.length_append])]
                      _ = (l₀ ++ [com]).take l₀.length := by rw [hext]
                      _ = l₀ := List.take_left
                  rw [take_eq v₁ pw₁ hpw₁, take_eq v₂ pw₂ hpw₂]
              | cons p_head p_tail =>
                  simp only [List.cons_append, List.cons.injEq] at houter₁_eq houter₂_eq
                  obtain ⟨hhead₁, htail₁⟩ := houter₁_eq
                  obtain ⟨hhead₂, htail₂⟩ := houter₂_eq
                  have hv_eq : v₁ = v₂ := by
                    obtain ⟨_, hheq⟩ := Sigma.mk.inj (hhead₁.trans hhead₂.symm)
                    exact eq_of_heq hheq
                  subst hv_eq
                  have hpH_fst : p_head.1 = Sum.inr () := by
                    simpa using congrArg Sigma.fst hhead₁.symm
                  have hp_count :
                      QueryLog.countQ (spec := wrappedSpec L) (p_head :: p_tail)
                          (· = Sum.inr ()) =
                        QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ()) + 1 := by
                    simp [QueryLog.countQ, QueryLog.getQ_cons, hpH_fst]
                  rw [hp_count]
                  have hlen_eq : l₀.length +
                        (QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ()) + 1) =
                      (l₀ ++ [com]).length +
                        QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ()) := by
                    have : (l₀ ++ [com]).length = l₀.length + 1 := by
                      simp [List.length_append]
                    lia
                  rw [hlen_eq]
                  exact ih v₁ (c₀.cacheQuery com v₁) (l₀ ++ [com])
                    hpw₁ hpw₂ p_tail suffix₁ suffix₂ htail₁ htail₂

/-- `inner_prefix_det` one entry further: when the shared prefix `p` is followed in both
outer logs by a challenge query, with possibly different answers, the miss logs also agree on
the entry of that query. -/
private theorem inner_prefix_det_one_more_inr {γ : Type}
    (Y : OracleComp (unifSpec + (Com →ₒ L)) γ)
    (c₀ : (Com →ₒ L).QueryCache) (l₀ : List Com) {z₁ z₂ : γ × SimState Com L}
    {outerLog₁ outerLog₂ : QueryLog (wrappedSpec L)}
    (h₁ : (z₁, outerLog₁) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run))
    (h₂ : (z₂, outerLog₂) ∈ support
      ((simulateQ (wrappedSpec L).loggingOracle
        ((simulateQ (unifForward Com L + roImpl Com L) Y).run (c₀, l₀))).run))
    (p : QueryLog (wrappedSpec L))
    {v₁ v₂ : L} {rest₁ rest₂ : QueryLog (wrappedSpec L)}
    (hlog₁ : outerLog₁ = p ++ (⟨Sum.inr (), v₁⟩ :: rest₁))
    (hlog₂ : outerLog₂ = p ++ (⟨Sum.inr (), v₂⟩ :: rest₂)) :
    z₁.2.2.take (l₀.length + p.countQ (· = Sum.inr ()) + 1) =
      z₂.2.2.take (l₀.length + p.countQ (· = Sum.inr ()) + 1) := by
  classical
  induction Y using OracleComp.inductionOn generalizing
      c₀ l₀ z₁ z₂ outerLog₁ outerLog₂ p v₁ v₂ rest₁ rest₂ with
  | pure x =>
      simp only [simulateQ_pure, StateT.run_pure, WriterT.run_pure',
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁
      obtain ⟨_, houter₁'⟩ := h₁
      rw [houter₁'] at hlog₁
      simp at hlog₁
  | query_bind t oa ih =>
      rw [run_simulateQ_query_bind, simulateQ_bind, WriterT.run_bind',
        support_bind] at h₁ h₂
      simp only [Set.mem_iUnion, support_map, Set.mem_image] at h₁ h₂
      obtain ⟨us_w₁, hus_w₁, pw₁, hpw₁, hz_eq₁⟩ := h₁
      obtain ⟨us_w₂, hus_w₂, pw₂, hpw₂, hz_eq₂⟩ := h₂
      have hz_eq'₁ : (pw₁.1, us_w₁.2 ++ pw₁.2) = (z₁, outerLog₁) := hz_eq₁
      have hz_eq'₂ : (pw₂.1, us_w₂.2 ++ pw₂.2) = (z₂, outerLog₂) := hz_eq₂
      obtain ⟨rfl, hz_eq2₁⟩ := Prod.mk.inj hz_eq'₁
      obtain ⟨rfl, hz_eq2₂⟩ := Prod.mk.inj hz_eq'₂
      have houter₁_eq : us_w₁.2 ++ pw₁.2 = p ++ (⟨Sum.inr (), v₁⟩ :: rest₁) :=
        hz_eq2₁.trans hlog₁
      have houter₂_eq : us_w₂.2 ++ pw₂.2 = p ++ (⟨Sum.inr (), v₂⟩ :: rest₂) :=
        hz_eq2₂.trans hlog₂
      cases t with
      | inl i =>
          rw [support_step_inl] at hus_w₁ hus_w₂
          obtain ⟨u₁, rfl⟩ := hus_w₁
          obtain ⟨u₂, rfl⟩ := hus_w₂
          cases p with
          | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at houter₁_eq
              have hfalse := congrArg Sigma.fst houter₁_eq.1
              cases hfalse
          | cons p_head p_tail =>
              simp only [List.cons_append, List.cons.injEq] at houter₁_eq houter₂_eq
              obtain ⟨hhead₁, htail₁⟩ := houter₁_eq
              obtain ⟨hhead₂, htail₂⟩ := houter₂_eq
              have hu_eq : u₁ = u₂ := by
                obtain ⟨_, hheq⟩ := Sigma.mk.inj (hhead₁.trans hhead₂.symm)
                exact eq_of_heq hheq
              subst hu_eq
              have hpH_fst : p_head.1 ≠ Sum.inr () := by
                rw [← hhead₁]
                intro h
                cases h
              have hp_count :
                  QueryLog.countQ (spec := wrappedSpec L) (p_head :: p_tail)
                      (· = Sum.inr ()) =
                    QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ()) := by
                simp [QueryLog.countQ, QueryLog.getQ_cons, hpH_fst]
              rw [hp_count]
              exact ih u₁ c₀ l₀ hpw₁ hpw₂ p_tail htail₁ htail₂
      | inr com =>
          rw [support_step_inr] at hus_w₁ hus_w₂
          rcases hus_w₁ with ⟨w₁, hsome₁, rfl⟩ | ⟨hnone₁, w₁, rfl⟩
          · rcases hus_w₂ with ⟨w₂, hsome₂, rfl⟩ | ⟨hnone₂, w₂, rfl⟩
            · dsimp only at hsome₁ hsome₂
              rw [hsome₁] at hsome₂
              obtain rfl := Option.some.inj hsome₂
              exact ih w₁ c₀ l₀ hpw₁ hpw₂ p houter₁_eq houter₂_eq
            · dsimp only at hsome₁ hnone₂
              rw [hsome₁] at hnone₂
              contradiction
          · rcases hus_w₂ with ⟨w₂, hsome₂, rfl⟩ | ⟨hnone₂, w₂, rfl⟩
            · dsimp only at hnone₁ hsome₂
              rw [hnone₁] at hsome₂
              contradiction
            · change L at w₁ w₂
              cases p with
              | nil =>
                  simp only [QueryLog.countQ, QueryLog.getQ_nil, List.length_nil, add_zero]
                  have h₁' : pw₁.1.2.2.take (l₀ ++ [com]).length = l₀ ++ [com] :=
                    queryLog_extends_l₀ (oa w₁) (c₀.cacheQuery com w₁) (l₀ ++ [com]) hpw₁
                  have h₂' : pw₂.1.2.2.take (l₀ ++ [com]).length = l₀ ++ [com] :=
                    queryLog_extends_l₀ (oa w₂) (c₀.cacheQuery com w₂) (l₀ ++ [com]) hpw₂
                  have hlen : (l₀ ++ [com]).length = l₀.length + 1 := by
                    simp [List.length_append]
                  rw [← hlen, h₁', h₂']
              | cons p_head p_tail =>
                  simp only [List.cons_append, List.cons.injEq] at houter₁_eq houter₂_eq
                  obtain ⟨hhead₁, htail₁⟩ := houter₁_eq
                  obtain ⟨hhead₂, htail₂⟩ := houter₂_eq
                  have hw_eq : w₁ = w₂ := by
                    obtain ⟨_, hheq⟩ := Sigma.mk.inj (hhead₁.trans hhead₂.symm)
                    exact eq_of_heq hheq
                  subst hw_eq
                  have hpH_fst : p_head.1 = Sum.inr () := by
                    simpa using congrArg Sigma.fst hhead₁.symm
                  have hp_count :
                      QueryLog.countQ (spec := wrappedSpec L) (p_head :: p_tail)
                          (· = Sum.inr ()) =
                        QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ())
                          + 1 := by
                    simp [QueryLog.countQ, QueryLog.getQ_cons, hpH_fst]
                  rw [hp_count]
                  have hlen_eq : l₀.length +
                        (QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ())
                          + 1) + 1 =
                      (l₀ ++ [com]).length +
                        QueryLog.countQ (spec := wrappedSpec L) p_tail (· = Sum.inr ())
                          + 1 := by
                    have : (l₀ ++ [com]).length = l₀.length + 1 := by
                      simp [List.length_append]
                    lia
                  rw [hlen_eq]
                  exact ih w₁ (c₀.cacheQuery com w₁) (l₀ ++ [com])
                    hpw₁ hpw₂ p_tail htail₁ htail₂

/-! ## The recorded run -/

/-- The miss log of a logged run of `runTrace` has one entry per outer challenge query. -/
theorem runTrace_queryLog_length_eq (code : Set Vec) [DecidablePred (· ∈ code)]
    (commit : Vec → Com) (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec)
    {x : Trace Com L Vec} {outerLog : QueryLog (wrappedSpec L)}
    (hx : (x, outerLog) ∈ support (replayFirstRun (runTrace code commit checker adversary))) :
    x.queryLog.length = outerLog.countQ (· = Sum.inr ()) := by
  classical
  unfold replayFirstRun withQueryLog runTrace at hx
  simp only [bind_pure_comp, simulateQ_map, WriterT.run_map', support_map] at hx
  obtain ⟨a, ha_mem, ha_eq⟩ := hx
  have hxqueryLog : x.queryLog = a.1.2.2 := by
    simpa [Prod.map_apply, Trace.queryLog] using
      (congrArg Trace.queryLog (congrArg Prod.fst ha_eq)).symm
  have hlog_eq : a.2 = outerLog := by simpa [Prod.map_apply] using congrArg Prod.snd ha_eq
  rw [hxqueryLog, ← hlog_eq]
  simpa using queryLog_length_eq_outer_inr_count (γ := Com × Vec × L)
    (withChallenge adversary) ∅ [] (z := a.1) (outerLog := a.2) ha_mem

/-- In a logged run of `runTrace`, the `i`-th miss-log entry is cached with the answer to the
`i`-th outer challenge query. -/
theorem runTrace_cache_outer_lockstep (code : Set Vec) [DecidablePred (· ∈ code)]
    (commit : Vec → Com) (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec)
    {x : Trace Com L Vec} {outerLog : QueryLog (wrappedSpec L)}
    (hx : (x, outerLog) ∈ support (replayFirstRun (runTrace code commit checker adversary))) :
    ∀ i, ∀ (h_hi : i < x.queryLog.length),
      ∃ ω, x.roCache (x.queryLog[i]'h_hi) = some ω ∧
        QueryLog.getQueryValue? outerLog (Sum.inr ()) i = some ω := by
  classical
  unfold replayFirstRun withQueryLog runTrace at hx
  simp only [bind_pure_comp, simulateQ_map, WriterT.run_map', support_map] at hx
  obtain ⟨a, ha_mem, ha_eq⟩ := hx
  have hxqueryLog : x.queryLog = a.1.2.2 := by
    simpa [Prod.map_apply, Trace.queryLog] using
      (congrArg Trace.queryLog (congrArg Prod.fst ha_eq)).symm
  have hxroCache : x.roCache = a.1.2.1 := by
    simpa [Prod.map_apply, Trace.roCache] using
      (congrArg Trace.roCache (congrArg Prod.fst ha_eq)).symm
  have hlog_eq : a.2 = outerLog := by simpa [Prod.map_apply] using congrArg Prod.snd ha_eq
  intro i h_hi
  obtain ⟨_, _, hlock⟩ := queryLog_cache_outer_lockstep (γ := Com × Vec × L)
    (withChallenge adversary) ∅ [] (z := a.1) (outerLog := a.2) ha_mem
  obtain ⟨ω, hcache, hlog⟩ := hlock i (Nat.zero_le _) (hxqueryLog ▸ h_hi)
  refine ⟨ω, ?_, ?_⟩
  · rwa [hxroCache, List.getElem_of_eq hxqueryLog]
  · simpa [← hlog_eq] using hlog

/-- The fork point names an existing outer challenge query: `ReplayFork`'s `CfReachable`. -/
theorem runTrace_forkPoint_CfReachable (code : Set Vec) [DecidablePred (· ∈ code)]
    (commit : Vec → Com) (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec)
    (Q : ℕ) :
    CfReachable (runTrace code commit checker adversary)
      (fun j : ℕ ⊕ Unit ↦ match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
      (forkPoint Q) := by
  intro x log hx s hs
  have hslt : (↑s : ℕ) < log.countQ (· = Sum.inr ()) :=
    runTrace_queryLog_length_eq code commit checker adversary hx ▸
      (List.getElem?_eq_some_iff.mp (forkPoint_getElem?_eq_some_com hs)).1
  exact QueryLog.getQueryValue?_isSome_of_lt log (Sum.inr ()) ↑s hslt

/-- Two logged runs of `runTrace` whose outer logs share the prefix `p`, each followed by a
challenge query (with possibly different answers), agree on the first
`p.countQ (· = Sum.inr ()) + 1` miss-log entries. -/
theorem runTrace_queryLog_take_eq (code : Set Vec) [DecidablePred (· ∈ code)]
    (commit : Vec → Com) (checker : CodeChecker Vec L) (adversary : Adversary Com L Vec)
    {x₁ x₂ : Trace Com L Vec} {outerLog₁ outerLog₂ : QueryLog (wrappedSpec L)}
    (h₁ : (x₁, outerLog₁) ∈ support (replayFirstRun (runTrace code commit checker adversary)))
    (h₂ : (x₂, outerLog₂) ∈ support (replayFirstRun (runTrace code commit checker adversary)))
    (p : QueryLog (wrappedSpec L))
    {v₁ v₂ : L} {rest₁ rest₂ : QueryLog (wrappedSpec L)}
    (hlog₁ : outerLog₁ = p ++ (⟨Sum.inr (), v₁⟩ :: rest₁))
    (hlog₂ : outerLog₂ = p ++ (⟨Sum.inr (), v₂⟩ :: rest₂)) :
    x₁.queryLog.take (p.countQ (· = Sum.inr ()) + 1) =
      x₂.queryLog.take (p.countQ (· = Sum.inr ()) + 1) := by
  classical
  unfold replayFirstRun withQueryLog runTrace at h₁ h₂
  simp only [bind_pure_comp, simulateQ_map, WriterT.run_map', support_map] at h₁ h₂
  obtain ⟨a₁, ha_mem₁, ha_eq₁⟩ := h₁
  obtain ⟨a₂, ha_mem₂, ha_eq₂⟩ := h₂
  have hxqL₁ : x₁.queryLog = a₁.1.2.2 := by
    simpa [Prod.map_apply, Trace.queryLog] using
      (congrArg Trace.queryLog (congrArg Prod.fst ha_eq₁)).symm
  have hxqL₂ : x₂.queryLog = a₂.1.2.2 := by
    simpa [Prod.map_apply, Trace.queryLog] using
      (congrArg Trace.queryLog (congrArg Prod.fst ha_eq₂)).symm
  have hlog_eq₁ : a₁.2 = outerLog₁ := by
    simpa [Prod.map_apply] using congrArg Prod.snd ha_eq₁
  have hlog_eq₂ : a₂.2 = outerLog₂ := by
    simpa [Prod.map_apply] using congrArg Prod.snd ha_eq₂
  have hdet := inner_prefix_det_one_more_inr (γ := Com × Vec × L)
    (withChallenge adversary) ∅ []
    (z₁ := a₁.1) (z₂ := a₂.1) (outerLog₁ := a₁.2) (outerLog₂ := a₂.2)
    ha_mem₁ ha_mem₂ p (v₁ := v₁) (v₂ := v₂) (rest₁ := rest₁) (rest₂ := rest₂)
    (hlog_eq₁.trans hlog₁) (hlog_eq₂.trans hlog₂)
  simpa [hxqL₁, hxqL₂] using hdet

/-- Both branches of a successful contextual fork at the fork point `s` agree on the
commitment and on the miss log up to and including the fork point. -/
theorem runTrace_com_eq_of_mem_contextFork [DecidableEq L] (code : Set Vec)
    [DecidablePred (· ∈ code)] (commit : Vec → Com) (checker : CodeChecker Vec L)
    (adversary : Adversary Com L Vec) (Q : ℕ) (x₁ x₂ : Trace Com L Vec) (s : Fin (Q + 1))
    (hsup : some (x₁, x₂) ∈ support (contextFork (runTrace code commit checker adversary)
      (fun j : ℕ ⊕ Unit ↦ match j with | .inl _ => 0 | .inr () => Q) (Sum.inr ())
      (forkPoint Q)))
    (h₁ : forkPoint Q x₁ = some s)
    (h₂ : forkPoint Q x₂ = some s) :
    x₁.com = x₂.com ∧ x₁.queryLog.take (↑s + 1) = x₂.queryLog.take (↑s + 1) := by
  let qb : ℕ ⊕ Unit → ℕ := fun j ↦ match j with | .inl _ => 0 | .inr () => Q
  let cf := forkPoint (Com := Com) (L := L) (Vec := Vec) Q
  let main := runTrace code commit checker adversary
  obtain ⟨path, s', located, second, hpath, hcf₁, _hsecond, _hne, _hcf₂, hx₁, hx₂⟩ :=
    contextFork_success main qb (Sum.inr ()) cf hsup
  have hs' : s' = s := by
    apply Option.some.inj
    calc
      some s' = cf (PFunctor.FreeM.output main path) := hcf₁.symm
      _ = cf x₁ := by rw [hx₁]
      _ = some s := h₁
  subst s'
  let commonLog : QueryLog (wrappedSpec L) := located.occurrence.before.toList
  have hfirst := replayPathResult_mem_support_replayFirstRun main path hpath
  have hsecond := replayPathResult_mem_support_replayFirstRun main second.path
    (mem_support_replayFirstPath main second.path)
  have hxlog₁ : (x₁, (replayPathResult main path).2) ∈ support (replayFirstRun main) := by
    simpa [replayPathResult, pathLogResult, hx₁] using hfirst
  have hxlog₂ : (x₂, (replayPathResult main second.path).2) ∈
      support (replayFirstRun main) := by
    simpa [replayPathResult, pathLogResult, hx₂] using hsecond
  have hlog₁ : (replayPathResult main path).2 =
      commonLog ++
        (⟨Sum.inr (), located.completion.answer⟩ ::
          (replayPathResult (located.occurrence.resume
            located.completion.answer) located.completion.suffix).2) :=
    (congrArg (fun p ↦ (replayPathResult main p).2) located.path_eq.symm).trans
      (congrArg FreeMonoid.toList
        (located.occurrence.trace_plug located.completion.answer located.completion.suffix))
  have hlog₂ : (replayPathResult main second.path).2 =
      commonLog ++
        (⟨Sum.inr (), second.answer⟩ ::
          (replayPathResult (located.occurrence.resume second.answer) second.suffix).2) :=
    congrArg FreeMonoid.toList (located.occurrence.trace_plug second.answer second.suffix)
  have htakeEq := runTrace_queryLog_take_eq code commit checker adversary
    (x₁ := x₁) (x₂ := x₂)
    (outerLog₁ := (replayPathResult main path).2)
    (outerLog₂ := (replayPathResult main second.path).2)
    hxlog₁ hxlog₂ (p := commonLog)
    (v₁ := located.completion.answer) (v₂ := second.answer)
    (rest₁ := (replayPathResult (located.occurrence.resume
      located.completion.answer) located.completion.suffix).2)
    (rest₂ := (replayPathResult (located.occurrence.resume second.answer)
      second.suffix).2) hlog₁ hlog₂
  have hprefixCount : commonLog.countQ (fun x ↦ x = Sum.inr ()) = (↑s : ℕ) := by
    calc
      commonLog.countQ (fun x ↦ x = Sum.inr ()) =
          PFunctor.TraceList.occurrences (P := (wrappedSpec L).toPFunctor) (Sum.inr ())
            (FreeMonoid.ofList commonLog) := QueryLog.countQ_eq_occurrences commonLog (Sum.inr ())
      _ = (↑s : ℕ) := by
        simp [commonLog]
  rw [hprefixCount] at htakeEq
  refine ⟨?_, htakeEq⟩
  have htgt₁ : x₁.queryLog[(↑s : ℕ)]? = some x₁.com := forkPoint_getElem?_eq_some_com h₁
  have htgt₂ : x₂.queryLog[(↑s : ℕ)]? = some x₂.com := forkPoint_getElem?_eq_some_com h₂
  have hgetElemTake (l : List Com) :
      (l.take ((↑s : ℕ) + 1))[(↑s : ℕ)]? = l[(↑s : ℕ)]? :=
    List.getElem?_take_of_lt (Nat.lt_succ_self _)
  apply Option.some.inj
  rw [← htgt₁, ← htgt₂, ← hgetElemTake x₁.queryLog, ← hgetElemTake x₂.queryLog, htakeEq]

end LeanDa.CommittedSoundness

end
