import Proof.K.Literals.Layout

/-- Run with `lake env lean --run Proof/K/Literals/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless VLean.K.Literals.checkInventory key do
    throw (IO.userError "K literal inventory mismatch")
  IO.println "Matched literal headers, chunks, digit providers and count splits in candidateCircuit"
