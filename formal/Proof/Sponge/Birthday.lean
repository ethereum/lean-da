module

public import Proof.Common.RomComm
public import Proof.Common.QueryCost
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# A birthday bound for the lazily sampled random oracle

Against the lazily sampled random oracle (`romImpl`), a computation that makes at most `N` hash
queries on every path ends with two different messages cached with the same answer with
probability at most `N² / |Dg|` (`prEvent_cacheCollision_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.Sponge

open Common

variable {Msg Dg : Type} [DecidableEq Msg] [DecidableEq Dg] [Fintype Dg] [SampleableType Dg]

/-- Two different messages cached with the same answer. -/
def CacheCollision (c : (roSpec Msg Dg).QueryCache) : Prop :=
  ∃ m m', m ≠ m' ∧ c m ≠ none ∧ c m = c m'

/-- The weight of a query in hash queries: a hash query one, a coin none. -/
def hashQueries : (unifSpec + roSpec Msg Dg).Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A fresh answer hits an answer cached at `S` with probability at most `|S| / |Dg|`. -/
theorem prEvent_hits_le (c : (roSpec Msg Dg).QueryCache) (S : Finset Msg) :
    Pr{let u ← $ᵗ Dg}[∃ m ∈ S, c m = some u] ≤ (S.card : ℝ≥0∞) / Fintype.card Dg := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  gcongr
  calc (Finset.univ.filter fun u ↦ ∃ m ∈ S, c m = some u).card
      ≤ (S.biUnion fun m ↦ (c m).toFinset).card := by
        refine Finset.card_le_card fun u hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨m, hm, hmu⟩ := hu
        exact Finset.mem_biUnion.mpr ⟨m, hm, by simp [hmu]⟩
    _ ≤ ∑ m ∈ S, ((c m).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ S, 1 := Finset.sum_le_sum fun m _ ↦ by cases c m <;> simp
    _ = S.card := by simp

/-- **Birthday bound, with a cache.** From a cache without a collision whose messages lie in `S`,
a computation with at most `N` hash queries on every path ends with a collision with probability at
most `N (|S| + N) / |Dg|`. -/
theorem prEvent_cacheCollision_le_of_cache {α : Type} (oa : OracleComp (unifSpec + roSpec Msg Dg) α)
    (N : ℕ) (hN : QueryCostAtMost oa (hashQueries (Msg := Msg) (Dg := Dg)) N) (S : Finset Msg)
    (c : (roSpec Msg Dg).QueryCache) (hS : ∀ m, c m ≠ none → m ∈ S) (hc : ¬CacheCollision c) :
    Pr{let z ← (simulateQ (roSpec Msg Dg).romImpl oa).run c}[CacheCollision z.2] ≤
      ((N * (S.card + N) : ℕ) : ℝ≥0∞) / Fintype.card Dg := by
  classical
  induction oa using OracleComp.inductionOn generalizing N S c with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    rw [map_pure, prEvent_pure_prop, ite_eq_right hc]
    exact bot_le
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hN
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases t with n | m
    · refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
      have hz2 : z.2 = c := by
        rw [roSim.run_apply_inl] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨_, -, rfl⟩ := hz
        rfl
      rw [hz2]
      exact ih z.1 N (hN.2 z.1) S c hS hc
    · change Pr{let z ← ((roSpec Msg Dg).romImpl (.inr m)).run c >>= fun z ↦
          (simulateQ (roSpec Msg Dg).romImpl (k z.1)).run z.2}[CacheCollision z.2] ≤ _
      rw [romImpl_inr_run]
      have hN1 : 1 ≤ N := hN.1
      have hk : ∀ u, QueryCostAtMost (k u) (hashQueries (Msg := Msg) (Dg := Dg)) (N - 1) := hN.2
      rcases hcm : c m with _ | v
      · rw [roStep_of_none hcm, bind_assoc]
        simp only [pure_bind]
        refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun u ↦ ∃ m' ∈ S, c m' = some u) _
          fun u _ hu ↦ ih u (N - 1) (hk u) (insert m S) (c.cacheQuery m u) ?_ ?_).trans ?_
        · intro m' hm'
          by_cases h : m' = m
          · exact h ▸ Finset.mem_insert_self _ _
          · rw [QueryCache.cacheQuery_of_ne _ _ h] at hm'
            exact Finset.mem_insert_of_mem (hS m' hm')
        · rintro ⟨a, b, hab, ha, heq⟩
          by_cases hma : a = m
          · subst hma
            have hb : b ≠ a := Ne.symm hab
            rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ hb] at heq
            exact hu ⟨b, hS b (by rw [← heq]; simp), heq.symm⟩
          · by_cases hmb : b = m
            · subst hmb
              rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_of_ne _ _ hma] at heq
              exact hu ⟨a, hS a (by rw [heq]; simp), heq⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ hma] at ha heq
              rw [QueryCache.cacheQuery_of_ne _ _ hmb] at heq
              exact hc ⟨a, b, hab, ha, heq⟩
        · have hins : (insert m S).card ≤ S.card + 1 := Finset.card_insert_le _ _
          calc Pr{let u ← $ᵗ Dg}[∃ m' ∈ S, c m' = some u] +
                ((((N - 1) * ((insert m S).card + (N - 1)) : ℕ) : ℝ≥0∞) / Fintype.card Dg)
              ≤ (S.card : ℝ≥0∞) / Fintype.card Dg +
                ((((N - 1) * ((insert m S).card + (N - 1)) : ℕ) : ℝ≥0∞) / Fintype.card Dg) :=
                add_le_add_left (prEvent_hits_le c S) _
            _ = ((S.card + (N - 1) * ((insert m S).card + (N - 1)) : ℕ) : ℝ≥0∞) /
                Fintype.card Dg := by
                rw [ENNReal.div_add_div_same, Nat.cast_add]
            _ ≤ ((N * (S.card + N) : ℕ) : ℝ≥0∞) / Fintype.card Dg := by
                gcongr
                obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
                simp only [Nat.add_sub_cancel]
                nlinarith
      · rw [roStep_of_some hcm, pure_bind]
        refine (ih v (N - 1) (hk v) S c hS hc).trans ?_
        gcongr
        · omega
        · omega

/-- **Birthday bound.** A computation with at most `N` hash queries on every path, run against the
lazily sampled random oracle from the empty cache, ends with two different messages cached with the
same answer with probability at most `N² / |Dg|`. -/
theorem prEvent_cacheCollision_le {α : Type} (oa : OracleComp (unifSpec + roSpec Msg Dg) α)
    (N : ℕ) (hN : QueryCostAtMost oa (hashQueries (Msg := Msg) (Dg := Dg)) N) :
    Pr{let z ← (simulateQ (roSpec Msg Dg).romImpl oa).run ∅}[CacheCollision z.2] ≤
      ((N ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card Dg := by
  have h := prEvent_cacheCollision_le_of_cache oa N hN ∅ ∅ (fun _ h ↦ absurd rfl h)
    (fun ⟨_, _, _, h, _⟩ ↦ h rfl)
  simpa [pow_two] using h

end leanDA.Sponge

end
