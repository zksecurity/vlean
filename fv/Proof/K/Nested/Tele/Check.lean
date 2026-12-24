import Proof.K.Nested.Tele
import Proof.K.CandidateSlots

set_option autoImplicit false
namespace VLean.K.Nested.Tele
open Swirl

private def rejectMutation (key : OracleCircuit) (member : LevelNorm.Member) (label : String)
    (edit : Air → Air) : IO Unit := do
  let some air := key.circuit.airs[member.air]? | throw (IO.userError s!"Missing AIR {member.air}")
  let altered := edit air
  if altered.zeros == air.zeros && altered.interactions == air.interactions then
    throw (IO.userError s!"Mutation left AIR {member.air} unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i == member.air then altered else a
  let changed := { key with circuit := { key.circuit with airs } }
  if checkInventory changed then
    throw (IO.userError s!"Telescope inventory accepted mutation ({label})")

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for m in ArrayOps.takeMembers ++ [dropZero, dropNil, dropCons, stripZero, stripStep,
      stripLZero, stripLStep, piAllStop, piAllStep, openZero, openStep, instPisNil, instPisStep,
      piDomsNil, piDomsStep, bvarSeqNil, bvarSeqSnoc, fvarSeqNil, fvarSeqSnoc] do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Telescope layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Telescope bus routing mismatch")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key &&
      Judgment.Stuck.checkConcat key && Shift.checkOne key && Levels.checkAir key do
    throw (IO.userError "Telescope store or helper layout mismatch")
  rejectMutation key dropZero "unlisted NpDropL provider" fun a =>
    let extra := { dropZero.provider with count := .neg (.cur 290) }
    { a with interactions := a.interactions ++ [extra] }
  rejectMutation key dropCons "missing tail request" fun a =>
    { a with interactions := a.interactions.erase (LevelNorm.need 93 198 [.cur 126, .cur 109, .cur 140]) }
  rejectMutation key piAllStop "missing non-Pi test" fun a =>
    { a with zeros := a.zeros.erase (LevelNorm.on 6 (.cur 33)) }
  rejectMutation key openStep "missing substitution request" fun a =>
    { a with interactions := a.interactions.erase (LevelNorm.need 8 165 [.cur 17, .cur 62, .lit 0, .cur 26]) }
  rejectMutation key bvarSeqSnoc "missing difference bound" fun a =>
    let split := LevelNorm.on 97 (.sub bvarIndex (.add (.cur 126) (.mul (.cur 127) (.lit 65536))))
    { a with zeros := a.zeros.erase split }
  rejectMutation key fvarSeqSnoc "missing zero level tag" fun a =>
    { a with zeros := a.zeros.erase (LevelNorm.on 99 (.cur 104)) }
  IO.println "Matched 22 telescope providers and rejected six layout and routing mutations"

end VLean.K.Nested.Tele

def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit | throw (IO.userError "Missing candidate circuit")
  VLean.K.Nested.Tele.checkConcrete key
