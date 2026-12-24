import Proof.K.Nested.Shift.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Shift
open Swirl
open LevelNorm (on need)

private def changeAir (key : OracleCircuit) (air : Nat) (edit : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.mapIdx fun i a =>
      if i = air then (edit a) else a } }

private def rejectMutation (key : OracleCircuit) (air : Nat) (label : String)
    (edit : Air → Air) : IO Unit := do
  let some a := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := edit a
  if altered.zeros == a.zeros && altered.interactions == a.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  if checkInventory (changeAir key air edit) then
    throw (IO.userError s!"Shift inventory accepted mutation ({label})")

def checkConcrete : IO Unit := do
  let some key := Generated.candidateCircuit | throw (IO.userError "K candidate circuit did not decode")
  unless (Generated.decodeCheckedKernel Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit did not pass checked decoding")
  for m in oneMembers ++ listMembers do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Shift layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Shift routing mismatch")
  rejectMutation key 252 "missing equality-row bound-variable tag" fun a =>
    { a with zeros := a.zeros.erase (on 0 (.cur 21)) }
  rejectMutation key 249 "pi body at unchanged depth" fun a =>
    let body := need 1 165 [.cur 4, .cur 61, .add (.lit 1) (.cur 22), .cur 13]
    { a with interactions := a.interactions.map fun i =>
        if i == body then need 1 165 [.cur 4, .cur 61, .cur 22, .cur 13] else i }
  rejectMutation key 238 "missing prefix request at a list hit" fun a =>
    { a with interactions := a.interactions.erase (need 6 197 [.cur 131, offset hitSite 112, .cur 124]) }
  rejectMutation key 251 "missing reverse request at a free-variable hit" fun a =>
    { a with interactions := a.interactions.erase (need 2 108 [.cur 38, .cur 31]) }
  IO.println "Matched 13 NpInst1 and 14 NpInstL providers in the checked candidate key"
  IO.println "Rejected four mutations of the shift providers"

end VLean.K.Nested.Shift

/-- Run with `lake env lean --run Proof/K/Nested/Shift/Check.lean`. -/
def main : IO Unit := VLean.K.Nested.Shift.checkConcrete
