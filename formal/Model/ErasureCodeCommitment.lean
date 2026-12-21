module

public import Model.ErasureCode
public import Model.RandomPermutationModel

/-!
# An erasure code commitment

The syntax of an erasure code commitment (Foundations of Data Availability Sampling, eprint
2023/1079, Definition 8) in the random permutation model: one commits to a message, and opens
positions of its codeword, symbol by symbol. The algorithms are computations over the model's
oracles (coins, `π` and `π⁻¹`). A hash that the scheme computes itself, such as the hash of a
Merkle tree, is a fixed function in its algorithms, not a call of `π`. There is no setup: the
scheme needs no commitment key.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanDA.Model

/-- An erasure code commitment for an erasure code: the code, the commitment to a message, which
returns a commitment and the state that openings are computed from, the opening of a position from
that state, and the verifier of a symbol at a position with an opening, against a commitment. -/
structure ErasureCodeCommitment (Message Position Symbol Commitment State Opening : Type) where
  code : ErasureCode Message Position Symbol
  commit : Message → OracleComp RandomPermutationOracles (Commitment × State)
  openAt : State → Position → OracleComp RandomPermutationOracles Opening
  verify : Commitment → Position → Symbol → Opening → OracleComp RandomPermutationOracles Bool

end leanDA.Model

end
