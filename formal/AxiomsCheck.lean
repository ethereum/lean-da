import leanDA

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanDA`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanDA.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.completeness

/-- info: 'leanDA.encodeRow_systematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.encodeRow_systematic

/-- info: 'leanDA.encodeRow_unique_of_symbols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.encodeRow_unique_of_symbols

/-- info: 'leanDA.encodeRow_unique_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.encodeRow_unique_of_cells

/-- info: 'leanDA.positionBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.positionBinding

/-- info: 'leanDA.membershipSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.membershipSoundness

/-- info: 'leanDA.qrpmPositionBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.qrpmPositionBinding

/-- info: 'leanDA.qrpmMembershipSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.qrpmMembershipSoundness

/-- info: 'leanDA.qrpmPositionBinding64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.qrpmPositionBinding64

/-- info: 'leanDA.qrpmMembershipSoundness64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.qrpmMembershipSoundness64

/-- info: 'leanDA.fixedCosts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.fixedCosts

/-- info: 'leanDA.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.randomPermutationModelEquiv

/-- info: 'leanDA.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanDA.randomPermutationModelEquiv_prEvent

/-! Executable scheme functions (`Scheme/Spec.lean`) use no `Classical.choice`. -/

/-- info: 'LeanDa.encodeRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.encodeRow

/-- info: 'LeanDa.blobRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.blobRoot

/-- info: 'LeanDa.openCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.openCell

/-- info: 'LeanDa.verifyCellKeccak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.verifyCellKeccak

/-- info: 'LeanDa.batchCommitmentKeccak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.batchCommitmentKeccak

/-- info: 'LeanDa.challengesKeccak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.challengesKeccak

/-- info: 'LeanDa.publicInputHashKeccak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.publicInputHashKeccak

/-- info: 'LeanDa.rowMembershipCheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.rowMembershipCheck

/-- info: 'LeanDa.batchMembershipCheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.batchMembershipCheck

/-- info: 'LeanDa.blobCommitmentToVersionedHash' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.blobCommitmentToVersionedHash

/-- info: 'LeanDa.dualCodewordAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.dualCodewordAt

/-- info: 'LeanDa.relationWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.relationWith

/-- info: 'LeanVM.Protocol.KeccakHash.keccak256' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Protocol.KeccakHash.keccak256

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanDA || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
