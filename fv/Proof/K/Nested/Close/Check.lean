import Proof.K.Nested.Close.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Close
open Swirl
open LevelNorm (need on)

private def rejectMutation (key : OracleCircuit) (check : OracleCircuit → Bool)
    (air : Nat) (label : String) (edit : Air → Air) : IO Unit := do
  let some original := key.circuit.airs[air]? | throw (IO.userError s!"Missing AIR {air}")
  let altered := edit original
  if altered.zeros == original.zeros && altered.interactions == original.interactions then
    throw (IO.userError s!"Mutation left AIR {air} unchanged ({label})")
  let mutated := { key with circuit := { key.circuit with airs := key.circuit.airs.set air altered } }
  if check mutated then
    throw (IO.userError s!"Nested close inventory accepted mutation ({label})")

/-- Check each provider against the actual candidate and exercise one negative
control on each of the six buses. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  for m in absMembers ++ preMembers ++ dropMembers ++ closeMembers false ++ closeMembers true ++ mapMembers do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Nested close layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Nested close routing mismatch")
  rejectMutation key checkAbs 238 "abstraction under a lambda at unchanged depth" fun a =>
    let body := need 50 170 [.cur 100, .cur 127, .add (.lit 1) (.cur 130), .cur 109]
    { a with interactions := a.interactions.map fun i =>
        if i == body then need 50 170 [.cur 100, .cur 127, .cur 130, .cur 109] else i }
  rejectMutation key checkPre 238 "missing prefix range shortcut" fun a =>
    { a with interactions := a.interactions.erase (need 87 418 [.cur 103, .lit 0, .cur 112, .cur 100, .cur 115]) }
  rejectMutation key checkDrop 238 "unchecked zero level" fun a =>
    { a with zeros := a.zeros.erase (on 41 (.cur 141)) }
  rejectMutation key (fun key => checkClose key false) 249 "telescope body at unchanged index" fun a =>
    let body := need 2 172 [.cur 31, .add (.lit 1) (.cur 50), .cur 38, .cur 13, .cur 41]
    { a with interactions := a.interactions.map fun i =>
        if i == body then need 2 172 [.cur 31, .cur 50, .cur 38, .cur 13, .cur 41] else i }
  rejectMutation key (fun key => checkClose key true) 250 "missing lambda domain lookup" fun a =>
    { a with interactions := a.interactions.erase (need 1 8 [.cur 31, .cur 50, .cur 22]) }
  rejectMutation key checkMap 238 "missing mapped output cons" fun a =>
    { a with interactions := a.interactions.erase (need 67 60 [.cur 177, .cur 191, .cur 184]) }
  IO.println "Matched 37 providers of NpAbs1, NpAbsPre, NpDrop, NpCloseT, NpCloseL, and NpMap"
  IO.println "Rejected six mutations of the nested close and map providers"

end VLean.K.Nested.Close
