module

public import Model.Correctness
public import Model.ArgumentSystem
public import Reductions.CodeBinding
import Proof.Correctness

@[expose] public section

/-!
# leanDA: correctness

For every batch size `r`, every number of challenges `numChallenges` with `3 * numChallenges ≤ 17`
and every argument system that is complete for the relation of leanDA (`relation`) with failure
probability `failure q` against adversaries with at most `q` calls of `π` and `π⁻¹`, the scheme is
correct with failure probability `failure (q + challengeCalls numChallenges r)`: the honest prover
needs `challengeCalls numChallenges r` more calls of `π` to compute the challenges.
-/

namespace leanDA

open Model LeanDa
open scoped ENNReal

theorem correctness (r numChallenges : ℕ) (hd : 3 * numChallenges ≤ 17) {Proof : Type}
    (argumentSystem : ArgumentSystem (Statement numChallenges) (Fin r → Row) Proof)
    {failure : ℕ → ℝ≥0∞} (h : argumentSystem.Complete relation failure) :
    Correct (scheme r numChallenges argumentSystem)
      fun q ↦ failure (q + challengeCalls numChallenges r) :=
  Correctness.correct_scheme hd argumentSystem h

end leanDA

end
