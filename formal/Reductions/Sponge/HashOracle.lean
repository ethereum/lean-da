module

public import Reductions.Sponge.Lanes

@[expose] public section

/-!
# The model with a hash oracle

The model has coins, `π` and `π⁻¹` (`RandomPermutationOracles`); every party hashes with SHAKE256
over `π`. The reductions use the first `d ≤ 17` lanes of SHAKE256 as one more oracle (`HSpec d`):
the model's oracles embed into it (`embed`), and a hash of `n` bytes costs its `⌊n / 136⌋ + 1`
permutation calls (`hashCost`). A game with the hash oracle reads its permutation queries on the
split state (`relabel`), to be answered by the oracles of the sponge's indifferentiability game.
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

/-- The model's oracles among those with the hash oracle. -/
def embed : QueryImpl RandomPermutationOracles (OracleComp (HSpec d))
  | .inl n => liftM ((HSpec d).query (.inl n))
  | .inr q => liftM ((HSpec d).query (.inr (.inr q)))

/-! ## Permutation queries on the split state -/

/-- A query read through `f`. -/
def mapQ {S₁ S₂ : Type} (f : S₁ → S₂) : PermutationQuery S₁ → PermutationQuery S₂
  | .forward x => .forward (f x)
  | .inverse y => .inverse (f y)

variable {d}

/-- **A game of the model with its permutation queries read on the split state**: coins and the
hash as they are, a query `π x` or `π⁻¹ y` the query on the split `x` or `y`, its answer read back
on lanes. -/
def relabel : QueryImpl (HSpec d) (OracleComp (dSpec (List UInt8) (Out d) (State d)))
  | .inl n => liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inl n))
  | .inr (.inl m) => liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inr (.inl m)))
  | .inr (.inr q) => ofState d <$>
      liftM ((dSpec (List UInt8) (Out d) (State d)).query (.inr (.inr (mapQ (toState d) q))))

end leanDA.Sponge

end
