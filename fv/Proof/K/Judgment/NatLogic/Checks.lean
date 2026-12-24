import Proof.K.Judgment.NatLogic.Rows

/-! Run this module with `lean --run` in the K proof environment. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatLogic
open Swirl

private def edit (key : OracleCircuit) (changeAir : Air → Air) : OracleCircuit :=
  { key with circuit := { key.circuit with
      airs := key.circuit.airs.map fun a => if a.id == 225 then changeAir a else a } }

private def dropRequest (key : OracleCircuit) (register : Nat) : OracleCircuit :=
  edit key fun a => { a with
    interactions := a.interactions.modify register fun it => { it with bus := 999 } }

def checkConcrete (key : OracleCircuit) : IO Unit := do
  unless checkLayout key do
    throw (IO.userError "K NatLogic or NatShift layout changed")
  let controls := [
    ("logic provider", dropRequest key 45),
    ("logic prefix", dropRequest key 29),
    ("logic operation bound", dropRequest key 21),
    ("shift provider", dropRequest key 117),
    ("shift right prefix", dropRequest key 144),
    ("shift right neighbor digit", dropRequest key 161),
    ("shift index bound", dropRequest key 133)]
  for (label, changed) in controls do
    if checkLayout changed then
      throw (IO.userError s!"NatLogic/NatShift layout accepted mutation: {label}")
  IO.println s!"Matched all five AIR 225 layouts and rejected {controls.length} mutations"

end VLean.K.Judgment.NatLogic

def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "Could not decode the production K key")
  VLean.K.Judgment.NatLogic.checkConcrete key
