import Model.RandomPermutationModel
import Model.ErasureCodeCommitment
import Model.Costs
import Scheme.Keccak
import Scheme.Field
import Scheme.Spec
import Statements.Completeness
import Statements.ErasureCode
import Statements.PositionBinding
import Statements.MembershipSoundness
import Statements.Costs
import Statements.RandomPermutationModel
import Proof.LeanDa.Completeness
import Proof.LeanDa.ErasureCode
import Proof.LeanDa.Subspace
import Proof.LeanDa.RomSecurity
import Proof.LeanDa.RpmSecurity
import Proof.LeanDa.Costs
import Proof.LeanDa.RpmEager

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set on leanDA: the kernel does not check the proofs"
