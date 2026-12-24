import Proof.K.Nested.View.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl
open LevelNorm (need on)

private def rejectMutation (key : OracleCircuit) (label : String) (edit : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[239]? | throw (IO.userError "Missing View AIR")
  let altered := edit original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left View AIR unchanged ({label})")
  let airs := key.circuit.airs.mapIdx fun i a => if i = 239 then altered else a
  let modified := { key with circuit := { key.circuit with airs } }
  if checkInventory modified then
    throw (IO.userError s!"View inventory accepted mutation ({label})")

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (bus, rows) in buses do
    for m in rows do
      unless (key.circuit.airs[m.air]?).any m.matches do
        throw (IO.userError s!"View layout mismatch at bus {bus}, selector {m.selector}")
    unless Judgment.Normal.checkBus key bus rows do
      throw (IO.userError s!"View routing mismatch at bus {bus}")
  rejectMutation key "constructor prefix lookup omitted" fun a =>
    { a with interactions := a.interactions.erase (need 58 86 [.cur 117, .cur 83, .cur 114]) }
  rejectMutation key "block member address omitted" fun a =>
    { a with interactions := a.interactions.erase (need 59 28 (.cur 83 :: (List.range' 161 8).map .cur)) }
  rejectMutation key "source type rank decrease removed" fun a =>
    { a with interactions := a.interactions.erase (need 62 0 [.cur 135]) }
  rejectMutation key "definition provider equality removed" fun a =>
    { a with zeros := a.zeros.erase (LevelNorm.eq 66 150 (.cur 143)) }
  rejectMutation key "generated recursor arity omits large flag" fun a =>
    { a with interactions := a.interactions.map fun i =>
        if i == genRec.provider then { i with message := [.cur 83, .cur 93, .lit 3, .cur 159, .cur 144, .cur 96] }
        else i }
  rejectMutation key "block stage upper bound removed" fun a =>
    { a with interactions := a.interactions.erase (need 82 0 [.cur 149]) }
  IO.println "Matched 32 View provider registers and rejected six layout mutations"

end VLean.K.Nested.View
