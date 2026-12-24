import Proof.K.Exports.Inventory

/-- Run with `lake env lean --run Proof/K/Exports/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate key failed to decode")
  unless VLean.K.Exports.checkInventory key do
    throw (IO.userError "K export AIR inventory changed")
  IO.println "Matched AIRs 3–5 and every local ExportTree participant in the K candidate key"
