import Model.RandomPermutationModel
import Model.ErasureCodeCommitment
import Model.Costs
import Model.Quantum.RandomPermutationModel
import Model.Quantum.Adversary
import Model.Quantum.ErasureCodeCommitment
import Scheme.Keccak
import Scheme.Field
import Scheme.Spec
import Statements.Completeness
import Statements.ErasureCode
import Statements.PositionBinding
import Statements.MembershipSoundness
import Statements.QuantumSecurity
import Statements.Costs
import Statements.RandomPermutationModel
import Proof.LeanDa.Completeness
import Proof.LeanDa.ErasureCode
import Proof.LeanDa.Subspace
import Proof.LeanDa.RomSecurity
import Proof.LeanDa.RpmSecurity
import Proof.LeanDa.Costs
import Proof.LeanDa.RpmEager
import Proof.Quantum.Main

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set on leanDA: the kernel does not check the proofs"
