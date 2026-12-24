import Proof.K.Spans.Inventory
open VLean.K

/-- Run with `lake env lean --run Proof/K/Spans/Check.lean`. -/
def main : IO Unit := do
  let some key := Generated.candidateCircuit | throw (IO.userError "K candidate circuit did not decode")
  unless Spans.checkInventory key do
    throw (IO.userError "AdmissionSpan inventory did not match the candidate circuit")
  IO.println "Matched AIR 207 and all bus 59 counts"
