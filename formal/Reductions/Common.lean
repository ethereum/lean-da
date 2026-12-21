module

public import Model.RandomPermutationModel

/-!
# The random-permutation model re-exported into `Common`

The definitions of `Reductions/Sponge/` and the proofs in `Proof/Common/` refer to the
random-permutation model in namespace `Common`; this module re-exports the definitions of
`Model/RandomPermutationModel.lean` so they are definitionally equal to `leanDA.Model`'s.
-/

@[expose] public section

open OracleComp OracleSpec

namespace Common

export leanDA.Model (PermutationQuery permutationOracleSpec PermutationEdges
  forwardLookup inverseLookup uniformAvoiding lazyRandomPermutation
  QueryCostAtMost RandomPermutationOracles permutationCallCost queryPermutation
  lazyRandomPermutationOracles runWithRandomPermutation permutationImpl uniformPermutation)

end Common

end
