import Proof.K.Stores.Inventory

/-- Run with `lake env lean --run Proof/K/Stores/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless VLean.K.Stores.checkInventory key do
    throw (IO.userError "K store inventory did not match the candidate circuit")
  IO.println "Matched eight K store providers and all requester counts on buses 3 through 7"
