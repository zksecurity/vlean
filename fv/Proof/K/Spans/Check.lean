import Proof.K.Spans.Inventory

open VLean.K

/-- Run with `lake env lean --run Proof/K/Spans/Check.lean`. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "Checked K candidate circuit did not decode")
  unless Stores.checkInventory key do
    throw (IO.userError "K store inventory did not match the candidate circuit")
  unless Spans.checkInventory key do
    throw (IO.userError "AdmissionSpan inventory did not match the candidate circuit")
  IO.println "Matched AIR 207 and all bus 59 counts"
