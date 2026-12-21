module

public import Proof.Sponge.Birthday
public import Proof.Common.Indiff

@[expose] public section

/-!
# Collisions in the ideal world

In the ideal world of indifferentiability (`Common.idealGame`) the hash is a lazily sampled random
oracle and `π`, `π⁻¹` are answered by the simulator, which makes at most one hash query per
permutation query (`simulator_hashQueries`). A distinguisher that, within `q` permutation calls,
picks two messages and then hashes both, gets two different messages with the same hash with
probability at most `(q² + 1) / |Dg|` (`idealGame_collision_le`): either the cache already holds a
collision (birthday, `prEvent_cacheCollision_le`), or one of the two answers is fresh.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Sponge

open Common

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)

/-! ## Hash queries of the ideal world -/

omit [XorCancel Dg] [XorCancel E] [Fintype Dg] [Fintype E] [Fintype C] in
theorem liftM_sample_hashQueries {T : Type} [SampleableType T] :
    QueryCostAtMost (liftM ($ᵗ T) : OracleComp (unifSpec + roSpec Msg Dg) T)
      (hashQueries (Msg := Msg) (Dg := Dg)) 0 :=
  isWeightBound_liftM_probComp _ (fun _ ↦ rfl) _

omit [XorCancel Dg] [XorCancel E] [Fintype Dg] [Fintype E] [Fintype C] in
/-- The simulator's answer at a rooted node: at most one hash query. -/
theorem rootedAnswer_hashQueries (β : List (Dg × E)) :
    QueryCostAtMost (rootedAnswer (C := C) P β) (hashQueries (Msg := Msg) (Dg := Dg)) 1 := by
  unfold rootedAnswer
  split
  · rename_i m _
    refine QueryCostAtMost.mono
      (Q := hashQueries (Msg := Msg) (Dg := Dg) (Sum.inr m) + (0 + 0)) ?_ (by simp [hashQueries])
    exact (isWeightBound_query (hashQueries (Msg := Msg) (Dg := Dg)) (Sum.inr m)).bind
      fun (d : Dg) ↦
      (liftM_sample_hashQueries (T := E × C)).bind fun ec ↦
        isWeightBound_pure (((d, ec.1), ec.2) : SpState Dg E C) _ 0
  · exact liftM_sample_hashQueries.mono (Nat.zero_le _)

omit [XorCancel Dg] [XorCancel E] [Fintype Dg] [Fintype E] [Fintype C] in
/-- **The ideal world makes at most one hash query per permutation call**: a step of `idealImpl`
makes at most as many hash queries as the query's cost. -/
theorem idealImpl_hashQueries (t : (dSpec Msg Dg (SpState Dg E C)).Domain)
    (s : SimState Dg E C) :
    QueryCostAtMost ((idealImpl P t).run s) (hashQueries (Msg := Msg) (Dg := Dg))
      (queryCost (Dg := Dg) P t) := by
  rcases t with n | m | q
  · change QueryCostAtMost ((liftM (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
      OracleComp (unifSpec + roSpec Msg Dg) _) : StateT _ _ _).run s) _ 0
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
    exact (isWeightBound_liftM_probComp _ (fun _ ↦ rfl) _).bind fun _ ↦
      isWeightBound_pure _ _ 0
  · change QueryCostAtMost ((liftM ((roSpec Msg Dg).query m :
      OracleComp (unifSpec + roSpec Msg Dg) Dg) : StateT _ _ _).run s) _ (P.pad m).length
    simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift]
    have hpad : 1 ≤ (P.pad m).length := List.length_pos_iff.mpr (P.pad_ne_nil m)
    exact ((isWeightBound_query (hashQueries (Msg := Msg) (Dg := Dg)) (.inr m)).bind
      fun _ ↦ isWeightBound_pure _ _ 0).mono hpad
  · change QueryCostAtMost ((simulator P q).run s) _ 1
    rcases q with x | y
    · simp only [simulator, StateT.run_mk]
      split
      · exact isWeightBound_pure _ _ _
      · split
        · exact (rootedAnswer_hashQueries P _).bind fun _ ↦ isWeightBound_pure _ _ 0
        · exact (liftM_sample_hashQueries.bind fun _ ↦ isWeightBound_pure _ _ 0).mono
            (Nat.zero_le _)
    · simp only [simulator, StateT.run_mk]
      split
      · exact isWeightBound_pure _ _ _
      · exact (liftM_sample_hashQueries.bind fun _ ↦ isWeightBound_pure _ _ 0).mono
          (Nat.zero_le _)

/-! ## The two final hash queries -/

omit [XorOp Dg] [XorOp E] [DecidableEq E] [DecidableEq C] [Fintype E] [Fintype C]
  [SampleableType E] [SampleableType C] in
/-- From a cache without a collision, two hash queries of different messages have the same answer
with probability at most `1 / |Dg|`. -/
theorem prEvent_two_queries_le (c : (roSpec Msg Dg).QueryCache) (hc : ¬CacheCollision c)
    (x x' : Msg) :
    Pr{let b ← (roStep (hs := roSpec Msg Dg) x c >>= fun v ↦
        roStep (hs := roSpec Msg Dg) x' v.2 >>= fun w ↦
          (pure (decide (x ≠ x') && decide (v.1 = w.1)) : ProbComp Bool))}[b = true] ≤
      (Fintype.card Dg : ℝ≥0∞)⁻¹ := by
  classical
  by_cases hxx : x = x'
  · subst hxx
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_) bot_le
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨_, _, _, _, rfl⟩ := hb
    simp
  rcases hcx' : c x' with _ | w₀
  · -- the second answer is fresh
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun v hv ↦ ?_
    have hv2 : v.2 x' = none := by
      obtain ⟨hle, -⟩ := le_of_mem_support_roStep x c hv
      rcases h : c x with _ | u
      · rw [roStep_of_none h] at hv
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨u, -, rfl⟩ := hv
        rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxx)]
        exact hcx'
      · rw [roStep_of_some h] at hv
        simp only [support_pure, Set.mem_singleton_iff] at hv
        subst hv
        exact hcx'
    rw [roStep_of_none hv2, bind_assoc]
    simp only [pure_bind]
    refine le_of_eq ?_
    calc Pr{let b ← ($ᵗ Dg) >>= fun w ↦
            (pure (decide (x ≠ x') && decide (v.1 = w)) : ProbComp Bool)}[b = true]
        = Pr{let w ← $ᵗ Dg}[v.1 = w] := by
          rw [← bind_pure_comp]
          simp [hxx]
      _ = (Fintype.card Dg : ℝ≥0∞)⁻¹ := SampleableType.prEvent_uniformSample_eq_singleton' _
  · rcases hcx : c x with _ | v₀
    · -- the first answer is fresh, the second cached
      rw [roStep_of_none hcx, bind_assoc]
      simp only [pure_bind]
      have h2 : ∀ u : Dg, roStep (hs := roSpec Msg Dg) x' (c.cacheQuery x u) =
          pure (w₀, c.cacheQuery x u) := fun u ↦
        roStep_of_some (by rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxx)]; exact hcx')
      simp only [h2, pure_bind]
      refine le_of_eq ?_
      calc Pr{let b ← ($ᵗ Dg) >>= fun u ↦
              (pure (decide (x ≠ x') && decide (u = w₀)) : ProbComp Bool)}[b = true]
          = Pr{let u ← $ᵗ Dg}[u = w₀] := by
            rw [← bind_pure_comp]
            simp [hxx]
        _ = (Fintype.card Dg : ℝ≥0∞)⁻¹ := SampleableType.prEvent_uniformSample_eq_singleton _
    · -- both cached: a collision of the cache
      rw [roStep_of_some hcx, pure_bind, roStep_of_some hcx', pure_bind]
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_) bot_le
      simp only [support_pure, Set.mem_singleton_iff] at hb
      subst hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro _ heq
      exact hc ⟨x, x', hxx, by simp [hcx], by rw [hcx, hcx', heq]⟩

/-! ## The collision bound -/

/-- The hash query of message `x`. -/
def hashQuery (x : Msg) : OracleComp (dSpec Msg Dg (SpState Dg E C)) Dg :=
  liftM ((dSpec Msg Dg (SpState Dg E C)).query (.inr (.inl x)))

/-- Hash the two messages, if any, and return whether they are different with the same hash. -/
def collisionTail :
    Option (Msg × Msg) → OracleComp (dSpec Msg Dg (SpState Dg E C)) Bool
  | none => pure false
  | some (x, x') => do
    let y ← hashQuery (E := E) (C := C) x
    let y' ← hashQuery (E := E) (C := C) x'
    pure (decide (x ≠ x') && decide (y = y'))

/-- **Collisions in the ideal world.** A distinguisher that picks two messages within `q`
permutation calls (or none), then hashes both, gets two different messages with the same hash
with probability at most `(q² + 1) / |Dg|`. -/
theorem idealGame_collision_le
    (D₀ : OracleComp (dSpec Msg Dg (SpState Dg E C)) (Option (Msg × Msg))) (q : ℕ)
    (hD₀ : QueryCostAtMost D₀ (queryCost (Dg := Dg) P) q) :
    Pr{let b ← idealGame P iv (D₀ >>= collisionTail)}[b = true] ≤
      ((q ^ 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card Dg := by
  classical
  set X := (simulateQ (idealImpl P) D₀).run (SimState.init iv)
  have hX : QueryCostAtMost X (hashQueries (Msg := Msg) (Dg := Dg)) q :=
    isWeightBound_run_simulateQ (idealImpl P) _ _ (idealImpl_hashQueries P) hD₀ _
  have hgame : idealGame P iv (D₀ >>= collisionTail) =
      ((simulateQ (roSpec Msg Dg).romImpl X).run ∅ >>= fun z ↦
        (simulateQ (roSpec Msg Dg).romImpl
          ((simulateQ (idealImpl P) (collisionTail z.1.1)).run' z.1.2)).run' z.2) := by
    simp only [idealGame, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, X]
  rw [hgame]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z ↦ CacheCollision z.2) _
    (ε := (Fintype.card Dg : ℝ≥0∞)⁻¹) fun z _ hz ↦ ?_).trans ?_
  · rcases hz1 : z.1.1 with _ | ⟨x, x'⟩
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_) bot_le
      rw [StateT.run'_eq] at hb
      simp [collisionTail] at hb
      simp [hb]
    · have e1 : (simulateQ (idealImpl P) (collisionTail (some (x, x')))).run' z.1.2 =
          (do
            let y ← hq (hs := roSpec Msg Dg) x
            let y' ← hq (hs := roSpec Msg Dg) x'
            pure (decide (x ≠ x') && decide (y = y'))) := by
        simp [collisionTail, hashQuery, idealImpl, hq, StateT.run'_eq]
      have e : (simulateQ (roSpec Msg Dg).romImpl
          ((simulateQ (idealImpl P) (collisionTail (some (x, x')))).run' z.1.2)).run' z.2 =
          Prod.fst <$> (roStep (hs := roSpec Msg Dg) x z.2 >>= fun v ↦
            roStep (hs := roSpec Msg Dg) x' v.2 >>= fun w ↦
              (pure (decide (x ≠ x') && decide (v.1 = w.1), w.2) :
                ProbComp (Bool × (roSpec Msg Dg).QueryCache))) := by
        rw [e1]
        simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, run_hq,
          StateT.run_pure]
      rw [e, prEvent_map]
      refine le_of_eq_of_le ?_ (prEvent_two_queries_le z.2 hz x x')
      simp only [map_bind, map_pure]
  · calc Pr{let z ← (simulateQ (roSpec Msg Dg).romImpl X).run ∅}[CacheCollision z.2] +
          (Fintype.card Dg : ℝ≥0∞)⁻¹
        ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card Dg + (Fintype.card Dg : ℝ≥0∞)⁻¹ :=
          add_le_add_left (prEvent_cacheCollision_le X q hX) _
      _ = ((q ^ 2 + 1 : ℕ) : ℝ≥0∞) / Fintype.card Dg := by
          rw [Nat.cast_add, ENNReal.add_div, Nat.cast_one, one_div]

end leanDA.Sponge

end
