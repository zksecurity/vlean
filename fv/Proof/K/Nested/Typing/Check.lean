import Proof.K.Nested.Typing.Judgments

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Swirl

/-- A provider which no inventory lists, on a selector column past every
listed one. -/
private def stray (bus : Nat) : Interaction := ⟨bus, [.cur 0], .neg (.cur 9999), 0⟩

/-- Match every provider layout used by the typing judgments on the candidate
key. Then add one unlisted provider to each of the joined families, which the
joint test must reject. -/
def checkConcrete (key : OracleCircuit) : IO Unit := do
  for (label, matched) in [("inference", Infer.checkInventory key), ("comparison", Compare.checkInventory key),
      ("view", View.checkInventory key), ("comparison helper", Compare.checkHelpers key),
      ("abstraction", Close.checkAbs key), ("telescope closing", Close.checkClose key false),
      ("range abstraction", Lift.checkRange key),
      ("declaration value", Judgment.Delta.checkValueProviders key)] do
    unless matched do throw (IO.userError s!"Nested typing {label} layout mismatch")
  unless checkInventory key do throw (IO.userError "Nested typing layout mismatch")
  let buses := [25, 165, 170, 172, 174, 240, 243, 248, 253, 254, 263, 264, 265, 266, 267, 268, 269, 418, 419]
  for bus in buses do
    let airs := key.circuit.airs.modify 0 fun a => { a with interactions := a.interactions ++ [stray bus] }
    if checkInventory { key with circuit := { key.circuit with airs } } then
      throw (IO.userError s!"Nested typing accepted an unlisted provider on bus {bus}")
  IO.println s!"Matched the nested typing layouts and rejected an unlisted provider on {buses.length} buses"

end VLean.K.Nested.Typing
