module

public import Proof.Sponge.Padding
public import Proof.Common.RandomPermutation
public import Proof.Common.Defs

@[expose] public section

/-!
# The model with a hash oracle, a proof device

The model has coins, `π` and `π⁻¹` (`RandomPermutationOracles`); every party hashes with SHAKE256
over `π`. The proofs reason with the first `d ≤ 17` lanes of SHAKE256 as one more oracle
(`HSpec d`), answered by the sponge over the same lazily sampled permutation (`hImpl`, `runH`), a
hash of `n` bytes costing its `⌊n / 136⌋ + 1` permutation calls (`hashCost`). A game with the hash
oracle, each hash call expanded into the sponge over `π` (`expand`), is a game of the model with the
same distribution (`runWithRandomPermutation_expand`).
-/

open OracleComp OracleSpec

namespace leanDA.Sponge

open Common
open LeanVM.Semantics (KeccakState)

variable (d : ℕ)

/-- The oracles of the model with a hash oracle: coins, the first `d` lanes of SHAKE256, `π` and
`π⁻¹`. -/
abbrev HSpec := dSpec (List UInt8) (Out d) KeccakState

/-- The first `d` lanes of SHAKE256 over a permutation `π` of the state, in any monad. -/
noncomputable def hashOut {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (data : List UInt8) : m (Out d) :=
  spongeWith (shakePadding d) iv (splitPerm π) data

/-- The cost of a query in permutation calls: a hash of `n` bytes `⌊n / 136⌋ + 1`, a call of `π` or
`π⁻¹` one, a coin none. -/
def hashCost : (HSpec d).Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.length / 136 + 1
  | .inr (.inr _) => 1

/-- The answers: coins forwarded, the hash the sponge over the lazily sampled permutation, `π` and
`π⁻¹` the lazily sampled permutation. -/
noncomputable def hImpl : QueryImpl (HSpec d) (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => hashOut d (fun x ↦ lazyRandomPermutation (.forward x)) m
  | .inr (.inr q) => lazyRandomPermutation q

/-- A game with the hash oracle, run against the lazily sampled random permutation from no edge. -/
noncomputable def runH {α : Type} (G : OracleComp (HSpec d) α) : ProbComp α :=
  (simulateQ (hImpl d) G).run' []

/-- **Each hash call expanded into the sponge over `π`**: coins, `π` and `π⁻¹` as they are. -/
noncomputable def expand : QueryImpl (HSpec d) (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.inl m) => hashOut d queryPermutation m
  | .inr (.inr q) => liftM (RandomPermutationOracles.query (.inr q))

/-- The model's oracles among those with the hash oracle. -/
def embed : QueryImpl RandomPermutationOracles (OracleComp (HSpec d))
  | .inl n => liftM ((HSpec d).query (.inl n))
  | .inr q => liftM ((HSpec d).query (.inr (.inr q)))

variable {d}

section Simulate

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Absorbing commutes with a simulation. -/
theorem simulateQ_absorbAll (impl : QueryImpl spec m)
    (π : State d → OracleComp spec (State d)) :
    ∀ (s : State d) (bs : List (Block d)),
      simulateQ impl (absorbAll π s bs) = absorbAll (fun x ↦ simulateQ impl (π x)) s bs
  | s, [] => by simp
  | s, B :: bs => by
    rw [absorbAll_cons, absorbAll_cons, simulateQ_bind]
    exact bind_congr fun y ↦ simulateQ_absorbAll impl π y bs

/-- **The hash commutes with a simulation.** -/
theorem simulateQ_hashOut (impl : QueryImpl spec m) (π : KeccakState → OracleComp spec KeccakState)
    (data : List UInt8) :
    simulateQ impl (hashOut d π data) = hashOut d (fun x ↦ simulateQ impl (π x)) data := by
  simp only [hashOut, spongeWith, simulateQ_map, simulateQ_absorbAll, splitPerm]
  rfl

end Simulate

/-- The model's answers to an expanded query are the answers with the hash oracle. -/
theorem lazy_compose_expand : lazyRandomPermutationOracles ∘ₛ expand d = hImpl d := by
  funext t
  rcases t with n | m | q
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl
  · rw [QueryImpl.apply_compose]
    change simulateQ _ (hashOut d queryPermutation m) = _
    rw [simulateQ_hashOut]
    simp only [hImpl]
    congr 1
    funext x
    simp [queryPermutation, lazyRandomPermutationOracles]
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl

/-- **An expanded game has the game's distribution.** -/
theorem runWithRandomPermutation_expand {α : Type} (G : OracleComp (HSpec d) α) :
    runWithRandomPermutation (simulateQ (expand d) G) = runH d G := by
  rw [runWithRandomPermutation, runH, ← QueryImpl.simulateQ_compose, lazy_compose_expand]

/-- **A game of the model, embedded then expanded, is itself.** -/
theorem simulateQ_expand_embed {α : Type} (A : OracleComp RandomPermutationOracles α) :
    simulateQ (expand d) (simulateQ (embed d) A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with n | q
  · simp [embed, expand]
  · simp [embed, expand]

end leanDA.Sponge

end
