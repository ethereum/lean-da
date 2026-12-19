module

public import Model.RandomPermutationModel
import Proof.LeanDa.RpmEager

@[expose] public section

/-!
# leanDA: the random permutation model

Equivalence between the lazily sampled ideal permutation (`runWithRandomPermutation`) and
sampling a uniform bijection of `KeccakState` up front (`uniformPermutation`).
-/

namespace leanDA

open OracleComp Model

theorem randomPermutationModelEquiv {α : Type}
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation game =ᵈ
      uniformPermutation >>= fun σ ↦ simulateQ (permutationImpl σ) game :=
  runWithRandomPermutation_evalDistEq game

end leanDA

end
