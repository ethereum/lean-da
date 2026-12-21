module

public import Model.ErasureCode
public import Model.RandomOracleModel

/-!
# An erasure code commitment

The syntax of an erasure code commitment (Foundations of Data Availability Sampling, eprint
2023/1079, Definition 8) in the random oracle model: one commits to a message, and opens positions
of its codeword, symbol by symbol. The algorithms are computations over the model's oracles (coins
and the random oracle `H`). There is no setup: the scheme needs no commitment key.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanDA.Model

/-- An erasure code commitment for an erasure code, with the random oracle `H` from `Input` to
`Output`: the code, the commitment to a message, which returns a commitment and the state that
openings are computed from, the opening of a position from that state, and the verifier of a
symbol at a position with an opening, against a commitment. -/
structure ErasureCodeCommitment (Input Output Message Position Symbol Commitment State Opening : Type)
    where
  code : ErasureCode Message Position Symbol
  commit : Message → OracleComp (RandomOracles Input Output) (Commitment × State)
  openAt : State → Position → OracleComp (RandomOracles Input Output) Opening
  verify : Commitment → Position → Symbol → Opening → OracleComp (RandomOracles Input Output) Bool

end leanDA.Model

end
