import Proof.K.Nested.Lift.Inventory

set_option autoImplicit false
namespace VLean.K.Nested.Lift
open Swirl
open LevelNorm (eq need)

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
    throw (IO.userError s!"Nested lift inventory accepted mutation ({label})")

def checkConcrete (key : OracleCircuit) : IO Unit := do
  for m in liftMembers ++ instMembers ++ rangeMembers do
    unless (key.circuit.airs[m.air]?).any m.matches do
      throw (IO.userError s!"Nested lift layout mismatch at AIR {m.air}, selector {m.selector}")
  unless checkInventory key do
    throw (IO.userError "Nested lift routing mismatch")
  rejectMutation key 238 "lift amount without a split range check" fun a =>
    { a with zeros := a.zeros.erase (eq 16 115 (.add (.cur 116) (.mul (.cur 117) (.lit 65536)))) }
  rejectMutation key 238 "InstantiateLift hit without the lift request" fun a =>
    { a with interactions := a.interactions.erase (need 28 167 [.cur 131, .cur 100, .lit 0, .cur 115]) }
  rejectMutation key 252 "Range hit with a missing output index constraint" fun a =>
    { a with zeros := a.zeros.erase (eq 4 40 rangeIndex) }
  rejectMutation key 253 "Range pi walks the body at unchanged cursor" fun a =>
    let body := need 6 418 [.cur 22, .cur 52, .cur 55, .add (.lit 1) (.cur 40), .cur 31]
    { a with interactions := a.interactions.map fun i =>
        if i == body then need 6 418 [.cur 22, .cur 52, .cur 55, .cur 40, .cur 31] else i }
  rejectMutation key 238 "unregistered provider on the lift bus" fun a =>
    { a with interactions := ⟨167, [.cur 103, .cur 115, .cur 100, .cur 118], .neg (.cur 215), 0⟩ ::
        a.interactions }
  rejectMutation key 238 "non-unit requester on the instantiation lift bus" fun a =>
    { a with interactions := ⟨168, [.cur 103, .cur 124, .cur 100, .cur 115], .lit 2, 1⟩ ::
        a.interactions }
  IO.println "Matched 12 NpLift, 13 NpInstLift and 9 NpRange providers in the checked candidate key"
  IO.println "Rejected six mutations of nested lift and range providers"

end VLean.K.Nested.Lift

open VLean.K in
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate slot decoding failed")
  unless importsAirMatches key && importRoutingMatches key && Exports.checkInventory key &&
      Stores.checkInventory key && Expressions.checkInventory key &&
      Arrays.checkInventory key && Arrays.checkGet key do
    throw (IO.userError "Shared K key or store checks failed")
  Nested.Lift.checkConcrete key
