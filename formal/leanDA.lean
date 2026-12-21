import Model.RandomPermutationModel
import Model.Costs
import Model.ErasureCode
import Model.ErasureCodeCommitment
import Model.Correctness
import Model.Completeness
import Model.PositionBinding
import Model.CodeBinding
import Model.CollisionResistance
import Model.ArgumentSystem
import Model.KnowledgeSoundness
import Scheme.Keccak
import Scheme.Field
import Scheme.Spec
import Statements.Correctness
import Statements.ErasureCode
import Statements.PositionBinding
import Statements.CodeBinding
import Statements.CollisionResistance
import Statements.RandomPermutationModel

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set on leanDA: the kernel does not check the proofs"
