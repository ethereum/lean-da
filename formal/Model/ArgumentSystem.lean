module

public import Model.RandomPermutationModel

/-!
# An argument system

The syntax of a non-interactive argument system in the random permutation model: a prover that
proves a statement with a witness, and a verifier of a statement and a proof. Both are
computations over the model's oracles (coins, `π` and `π⁻¹`). There is no setup. The relation that
the argument proves is not part of the syntax: it is a parameter of the security notions.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace leanDA.Model

/-- A non-interactive argument system: the prover of a statement with a witness, which returns a
proof, and the verifier of a statement and a proof. -/
structure ArgumentSystem (Statement Witness Proof : Type) where
  prove : Statement → Witness → OracleComp RandomPermutationOracles Proof
  verify : Statement → Proof → OracleComp RandomPermutationOracles Bool

end leanDA.Model

end
