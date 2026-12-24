import Proof.K.Slot.ImportValue

set_option autoImplicit false
namespace VLean.K.Slot.ImportValue
open Swirl

private def editProvider (key : OracleCircuit) (edit : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
    airs := key.circuit.airs.map fun a => if a.id == 51 then edit a else a } }

def checkConcrete : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate slot decoding failed")
  let some air := key.circuit.airs[51]?
    | throw (IO.userError "K candidate AIR 51 is missing")
  unless air.id == 51 && checkImportValue key && Judgment.Delta.checkValueProviders key do
    throw (IO.userError "K candidate AIR 51 differs from the imported value proof")
  let changeRegister (reg : Nat) := editProvider key fun a =>
    { a with interactions := a.interactions.modify reg fun it => { it with bus := 0 } }
  let noValueStep := editProvider key fun a =>
    { a with interactions := a.interactions.map fun it =>
        if it == Point.rowStep 116 68 then { it with bus := 0 } else it }
  let noSlotRequest := editProvider key fun a =>
    { a with interactions := a.interactions.map fun it =>
        if it.bus == 7 then { it with bus := 0 } else it }
  let noValueHash := editProvider key fun a =>
    { a with interactions := a.interactions.map fun it =>
        if it.bus == 29 && it.count == .cur 163 then { it with bus := 0 } else it }
  if checkImportValue noValueStep || checkImportValue (changeRegister 9) ||
      checkImportValue noSlotRequest || Judgment.Delta.checkValueProviders noValueHash then
    throw (IO.userError "An imported value guard accepted a damaged AIR 51")
  IO.println "Matched AIR 51 on the generated K key and rejected four damaged variants"

#eval checkConcrete

end VLean.K.Slot.ImportValue

#print axioms VLean.K.Slot.Interface.value_opening
#print axioms VLean.K.Slot.ValueOpening.typeOpening
#print axioms VLean.K.Slot.value_of_import
