import Proof.K.RecItem.Local

/-! Check the exact bus 82 and bus 40 registers in the generated production circuit. -/

set_option autoImplicit false
namespace VLean.K.RecItem
open Swirl

private def rejects (key : OracleCircuit) (id : Nat) (edit : Air → Air) : Bool :=
  let airs := key.circuit.airs.map fun a => if a.id == id then edit a else a
  !checkInventory { key with circuit := { key.circuit with airs } }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkInventory key do
    throw (IO.userError "K recursor item or import chain inventory failed")
  let registers := key.circuit.airs.flatMap (·.interactions)
  unless (registers.filter fun i => i.bus == 82 && i.weight == 0).length == 7 &&
      (registers.filter fun i => i.bus == 40).length == 3 do
    throw (IO.userError "K recursor item or chain register count changed")
  unless rejects key 7 (fun a => { a with zeros := a.zeros.erase importMask }) do
    throw (IO.userError "K imported rule allowed a missing provider mask")
  for p in localPlans do
    for it in [p.ctorRequest, p.recRequest, p.request] do
      unless rejects key p.air (fun a => { a with interactions := a.interactions.erase it }) do
        throw (IO.userError s!"K recursor item on AIR {p.air} allowed a missing bus {it.bus} read")
  IO.println "Matched seven K recursor item providers and rejected 19 changes to the layouts"

end VLean.K.RecItem
