module

public import Proof.Sponge.Relabel
public import Proof.Sponge.Ideal
public import Proof.Truncate
public import Model.CollisionResistance

@[expose] public section

/-!
# Collision resistance of the hash in the random permutation model

The hash `hashWith π` (the first `5` lanes of SHAKE256 over `π`) is collision resistant in the
random permutation model: an adversary with at most `q` calls of `π` and `π⁻¹` in all, its own and
those that hash its two inputs, finds a collision with probability at most
`(q² + 1) / 2^320 + indiffBound 2^1600 2^512 q` (`collisionResistant_hashWith`).

The proof cuts the adversary to the budget (`truncateCalls`), reads it as a distinguisher of the
model with a hash oracle that hashes the two inputs when the budget allows (`distinguisher`), moves
to the real world of the sponge's indifferentiability (`runH_relabel`), then to the ideal world
(`Common.indifferentiability`), where the hash is a random oracle (`idealGame_collision_le`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanDA.CollisionResistance

open Model Common Games Sponge
open LeanVM.Protocol (Digest)
open LeanVM.Protocol.KeccakHash (hashWith)

/-! ## The cost of hashing -/

theorem withQueryCost_queryPermutation (x : KeccakState) :
    withQueryCost permutationCallCost (queryPermutation x) =
      (fun y ↦ (y, 1)) <$> queryPermutation x := by
  rw [queryPermutation, ← bind_pure (liftM _), withQueryCost_query_bind]
  simp [withQueryCost_pure, permutationCallCost]

theorem withQueryCost_absorbAll {d : ℕ} : ∀ (s : State d) (bs : List (Block d)),
    withQueryCost permutationCallCost (absorbAll (splitPerm queryPermutation) s bs) =
      (fun y ↦ (y, bs.length)) <$> absorbAll (splitPerm queryPermutation) s bs
  | s, [] => by simp [withQueryCost_pure]
  | s, B :: bs => by
    rw [absorbAll_cons, withQueryCost_bind, splitPerm, withQueryCost_map,
      withQueryCost_queryPermutation]
    simp only [Functor.map_map, bind_map_left, withQueryCost_absorbAll _ bs, map_bind,
      List.length_cons]
    refine bind_congr fun y ↦ ?_
    simp only [bind_pure_comp]
    congr 1
    funext z
    simp only [Prod.mk.injEq, true_and]
    omega

/-- The number of calls of `π` that hash `n` bytes: `⌊n / 136⌋ + 1`. -/
def hashCalls (data : List UInt8) : ℕ := data.length / 136 + 1

/-- **Hashing `n` bytes makes `⌊n / 136⌋ + 1` calls of `π`**, on every path. -/
theorem withQueryCost_hashOut {d : ℕ} (data : List UInt8) :
    withQueryCost permutationCallCost (hashOut d queryPermutation data) =
      (fun y ↦ (y, hashCalls data)) <$> hashOut d queryPermutation data := by
  rw [hashOut, spongeWith, withQueryCost_map, shakePadding_pad, withQueryCost_absorbAll,
    Functor.map_map, Functor.map_map, shakePad, length_padBlocks]
  rfl

/-- The hash is the first `5` lanes of the generic sponge's output. -/
theorem hashWith_eq_hashOut (data : List UInt8) :
    hashWith queryPermutation data = hashOut 5 queryPermutation data :=
  hashWith_eq queryPermutation data

/-! ## The game, its count split -/

/-- Hash the two inputs and return whether they are different with the same hash. -/
noncomputable def hashBoth (x x' : List UInt8) : OracleComp RandomPermutationOracles Bool := do
  let y ← hashOut 5 queryPermutation x
  let y' ← hashOut 5 queryPermutation x'
  pure (decide (x ≠ x') && decide (y = y'))

/-- The game after the adversary, which returned `r.1` with `r.2` calls: hash both inputs, and
count their calls. -/
noncomputable def afterAdversary (r : (List UInt8 × List UInt8) × ℕ) :
    OracleComp RandomPermutationOracles (Bool × ℕ) :=
  (fun b ↦ (b, r.2 + hashCalls r.1.1 + hashCalls r.1.2)) <$> hashBoth r.1.1 r.1.2

/-- **The collision game** is the adversary, its calls counted, then the hashing of its two inputs,
whose calls are known in advance. -/
theorem collisionGame_eq (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    collisionGame (hashWith queryPermutation) A =
      withQueryCost permutationCallCost A >>= afterAdversary := by
  simp only [collisionGame, withQueryCost_bind, bind_assoc]
  refine bind_congr fun r ↦ ?_
  obtain ⟨⟨x, x'⟩, c⟩ := r
  simp only [hashWith_eq_hashOut, withQueryCost_hashOut, withQueryCost_pure,
    bind_map_left, pure_bind, afterAdversary, hashBoth, map_bind, map_pure]
  simp only [Nat.add_zero, Nat.add_assoc]

/-- The event: the adversary wins within `q` calls. -/
def Within (q : ℕ) (z : Bool × ℕ) : Prop := z.1 = true ∧ z.2 ≤ q

section Impl

variable {σ : Type} (impl : QueryImpl RandomPermutationOracles (StateT σ ProbComp))

/-- Beyond the budget, the adversary does not win within it. -/
theorem prEvent_afterAdversary_eq_zero (q : ℕ) (r : (List UInt8 × List UInt8) × ℕ)
    (hr : q < r.2 + hashCalls r.1.1 + hashCalls r.1.2) (s : σ) :
    Pr{let z ← (simulateQ impl (afterAdversary r)).run' s}[Within q z] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_
  have hz' := support_simulateQ_run'_subset impl _ s hz
  simp only [afterAdversary, support_map, Set.mem_image] at hz'
  obtain ⟨b, -, rfl⟩ := hz'
  simp only [Within, not_and, not_le]
  intro _
  exact hr

end Impl

/-! ## The distinguisher -/

/-- The hash query of `x`, with the hash oracle. -/
def hQuery (x : List UInt8) : OracleComp (HSpec 5) (Out 5) :=
  liftM ((HSpec 5).query (.inr (.inl x)))

/-- The two inputs, if the adversary's `r.2` calls and those that hash them stay within `q`. -/
def budget (q : ℕ) (r : (List UInt8 × List UInt8) × ℕ) : Option (List UInt8 × List UInt8) :=
  if r.2 + hashCalls r.1.1 + hashCalls r.1.2 ≤ q then some r.1 else none

/-- Hash the two inputs, if any, with the hash oracle and return whether they collide. -/
def tailH : Option (List UInt8 × List UInt8) → OracleComp (HSpec 5) Bool
  | none => pure false
  | some (x, x') => do
    let y ← hQuery x
    let y' ← hQuery x'
    pure (decide (x ≠ x') && decide (y = y'))

/-- The adversary cut to `q` calls, with the hash oracle, then its two inputs if hashing them stays
within `q` calls in all. -/
noncomputable def pick (q : ℕ) (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    OracleComp (HSpec 5) (Option (List UInt8 × List UInt8)) :=
  withQueryCost (hashCost 5) (simulateQ (embed 5) (truncateCalls A q)) >>= fun r ↦
    pure (budget q r)

/-- **The distinguisher**: pick the two inputs, then hash them. -/
noncomputable def distinguisher (q : ℕ)
    (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    OracleComp (HSpec 5) Bool :=
  pick q A >>= tailH

/-- Expanded, the embedded game's count is the model's. -/
theorem simulateQ_expand_withQueryCost {α : Type} (A : OracleComp RandomPermutationOracles α) :
    simulateQ (expand 5) (withQueryCost (hashCost 5) (simulateQ (embed 5) A)) =
      withQueryCost permutationCallCost A := by
  induction A using OracleComp.inductionOn with
  | pure a => simp [withQueryCost_pure]
  | query_bind t k ih =>
    rw [simulateQ_query_bind, withQueryCost_query_bind]
    rcases t with n | q
    · change simulateQ (expand 5) (withQueryCost (hashCost 5)
        (liftM ((HSpec 5).query (.inl n)) >>= fun u ↦ simulateQ (embed 5) (k u))) = _
      rw [withQueryCost_query_bind]
      simp only [simulateQ_bind, simulateQ_pure, ih]
      rfl
    · change simulateQ (expand 5) (withQueryCost (hashCost 5)
        (liftM ((HSpec 5).query (.inr (.inr q))) >>= fun u ↦ simulateQ (embed 5) (k u))) = _
      rw [withQueryCost_query_bind]
      simp only [simulateQ_bind, simulateQ_pure, ih]
      rfl

theorem simulateQ_expand_hQuery (x : List UInt8) :
    simulateQ (expand 5) (hQuery x) = hashOut 5 queryPermutation x := by
  simp only [hQuery, simulateQ_spec_query]
  rfl

theorem simulateQ_expand_tailH (x x' : List UInt8) :
    simulateQ (expand 5) (tailH (some (x, x'))) = hashBoth x x' := by
  simp only [tailH, simulateQ_bind, simulateQ_expand_hQuery, simulateQ_pure, hashBoth]

/-- **The model's game, cut to the budget, is at most the distinguisher's win with the hash
oracle.** -/
theorem prEvent_collisionGame_le (q : ℕ)
    (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    Pr{let z ← runWithRandomPermutation (collisionGame (hashWith queryPermutation) A)}[
      Within q z] ≤ Pr{let b ← runH 5 (distinguisher q A)}[b = true] := by
  rw [← runWithRandomPermutation_expand, collisionGame_eq, runWithRandomPermutation,
    runWithRandomPermutation]
  refine (prEvent_withQueryCost_le_truncateCalls lazyRandomPermutationOracles A q afterAdversary
    (Within q) (fun a n s hn ↦ prEvent_afterAdversary_eq_zero _ q (a, n) (by simp only; omega) s)
    []).trans ?_
  have e : simulateQ (expand 5) (distinguisher q A) =
      withQueryCost permutationCallCost (truncateCalls A q) >>= fun r ↦
        simulateQ (expand 5) (tailH (budget q r)) := by
    rw [distinguisher, pick, bind_assoc, simulateQ_bind, simulateQ_expand_withQueryCost]
    simp only [pure_bind]
  rw [e, OracleComp.run'_simulateQ_bind, OracleComp.run'_simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun z ↦ ?_
  obtain ⟨⟨⟨x, x'⟩, c⟩, s⟩ := z
  by_cases h : c + hashCalls x + hashCalls x' ≤ q
  · simp only [budget, h, ite_true, simulateQ_expand_tailH, afterAdversary, simulateQ_map,
      StateT.run'_eq, StateT.run_map, Functor.map_map]
    exact prEvent_mono _ _ _ fun w hw ↦ hw.1
  · refine le_of_eq_of_le (prEvent_afterAdversary_eq_zero _ q _ (by simp only; omega) s) bot_le

/-! ## Its cost -/

theorem queryCostAtMost_embed {α : Type} {A : OracleComp RandomPermutationOracles α} {Q : ℕ}
    (h : QueryCostAtMost A permutationCallCost Q) :
    QueryCostAtMost (simulateQ (embed 5) A) (hashCost 5) Q := by
  induction A using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | q
    · exact (isWeightBound_query_bind_iff (spec := HSpec 5) _ (.inl n) _ _).mpr
        ⟨h.1, fun u ↦ ih u (h.2 u)⟩
    · exact (isWeightBound_query_bind_iff (spec := HSpec 5) _ (.inr (.inr q)) _ _).mpr
        ⟨h.1, fun u ↦ ih u (h.2 u)⟩

theorem queryCostAtMost_pick (q : ℕ)
    (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    QueryCostAtMost (pick q A) (hashCost 5) q :=
  queryCostAtMost_withQueryCost_bind _ _ q (queryCostAtMost_embed (truncateCalls_cost A q)) _
    fun _ _ _ ↦ trivial

theorem queryCostAtMost_distinguisher (q : ℕ)
    (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    QueryCostAtMost (distinguisher q A) (hashCost 5) q := by
  rw [distinguisher, pick, bind_assoc]
  simp only [pure_bind]
  refine queryCostAtMost_withQueryCost_bind _ _ q (queryCostAtMost_embed (truncateCalls_cost A q))
    _ fun a c hc ↦ ?_
  obtain ⟨x, x'⟩ := a
  by_cases h : c + hashCalls x + hashCalls x' ≤ q
  · simp only [budget, h, ite_true, tailH, hQuery]
    refine (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨?_, fun u ↦ ?_⟩
    · change hashCalls x ≤ q - c
      omega
    · refine (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨?_, fun u' ↦ trivial⟩
      change hashCalls x' ≤ q - c - hashCalls x
      omega
  · simp only [budget, h, ite_false, tailH]
    trivial

/-! ## The bound -/

/-- There are `2^64` lanes. -/
theorem card_uInt64 : Fintype.card UInt64 = 2 ^ 64 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

/-- There are `2^(64 n)` vectors of `n` lanes. -/
theorem card_vector_uInt64 (n : ℕ) : Fintype.card (Vector UInt64 n) = 2 ^ (64 * n) := by
  rw [instFintypeVector, Fintype.ofEquiv_card, Fintype.card_fun, card_uInt64, Fintype.card_fin,
    ← pow_mul]

theorem card_cap : Fintype.card Cap = 2 ^ 512 := by
  rw [card_vector_uInt64]

theorem card_out : Fintype.card (Out 5) = 2 ^ 320 := by
  rw [card_vector_uInt64]

/-- The bound of the sponge's indifferentiability on the Keccak state with a capacity of `512`
bits: `q² / 2^1600 + (q (2q + 1) + q (q + 1)) / 2^512 ≤ q² / 2^509`. -/
theorem indiffBound_le (q : ℕ) :
    indiffBound (Fintype.card (State 5)) (Fintype.card Cap) q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  have hS : Fintype.card (State 5) = 2 ^ 1600 := by
    simp only [State, SpState, Fintype.card_prod, Out, Rest, Cap, card_vector_uInt64]
    rw [← pow_add, ← pow_add]
  rw [indiffBound, hS, card_cap]
  have hq : q ≤ q ^ 2 := by nlinarith
  have hN : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 509 * 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← pow_add]
  have hNS : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 1600 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num)
  calc (q : ℝ≥0∞) * (q / ((2 ^ 1600 : ℕ) : ℝ≥0∞)) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞)
      ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        rw [mul_div_assoc', ← Nat.cast_mul, ← pow_two]
        exact ENNReal.div_le_div_left hNS _
    _ = ((q ^ 2 + (q * (2 * q + 1) + q * (q + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add (q ^ 2), ENNReal.add_div]
    _ ≤ ((8 * q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        nlinarith
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
        rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 509 : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- On the split state, hashing the two inputs is the ideal world's collision tail. -/
theorem simulateQ_relabel_tailH (hd : 5 ≤ 17) (o : Option (List UInt8 × List UInt8)) :
    simulateQ (relabel hd) (tailH o) = collisionTail (E := Rest 5) (C := Cap) o := by
  rcases o with _ | ⟨x, x'⟩
  · simp [tailH, collisionTail]
  · simp only [tailH, collisionTail, simulateQ_bind, simulateQ_pure, hQuery, hashQuery,
      simulateQ_spec_query]
    rfl

/-- **The distinguisher wins with probability at most `(q² + 1) / 2^320 + q² / 2^509`**: by the
sponge's indifferentiability, at most its win in the ideal world, where the hash is a random
oracle, plus the indifferentiability bound. -/
theorem prEvent_distinguisher_le (q : ℕ)
    (A : OracleComp RandomPermutationOracles (List UInt8 × List UInt8)) :
    Pr{let b ← runH 5 (distinguisher q A)}[b = true] ≤
      ((q ^ 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  have hd : 5 ≤ 17 := by norm_num
  have := shakePadding_lawful hd
  rw [(runH_relabel hd (distinguisher q A)).prEvent_eq (fun b ↦ b = true)]
  have hD := queryCostAtMost_relabel hd (queryCostAtMost_distinguisher q A)
  refine (indifferentiability (shakePadding 5) iv _ q hD (fun b ↦ b = true)).1.trans ?_
  gcongr
  · have e : simulateQ (relabel hd) (distinguisher q A) =
        simulateQ (relabel hd) (pick q A) >>= collisionTail := by
      rw [distinguisher, simulateQ_bind]
      exact bind_congr fun o ↦ simulateQ_relabel_tailH hd o
    rw [e]
    have h := idealGame_collision_le (shakePadding 5) iv _ q
      (queryCostAtMost_relabel hd (queryCostAtMost_pick q A))
    rwa [card_out, Nat.cast_pow, Nat.cast_ofNat] at h
  · exact indiffBound_le q

/-- **Collision resistance of the hash in the random permutation model**: an adversary with at most
`q` calls of `π` and `π⁻¹` in all, its own and those that hash its two inputs, finds a collision with
probability at most `(q² + 1) / 2^320 + q² / 2^509`. -/
theorem collisionResistant_hashWith :
    CollisionResistant (hashWith queryPermutation) fun q ↦
      ((q ^ 2 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  fun q A ↦ (prEvent_collisionGame_le q A).trans (prEvent_distinguisher_le q A)

end leanDA.CollisionResistance

end
