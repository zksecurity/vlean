import Proof.K.Levels.Air

/-- Run with `lake env lean --run Proof/K/Levels/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots matches some _ do
    throw (IO.userError "K candidate circuit failed its layout or compression count checks")
  unless VLean.K.Stores.checkInventory key do
    throw (IO.userError "K store inventory did not match the candidate circuit")
  unless VLean.K.Levels.checkAir key do
    throw (IO.userError "K level store differs from the constraints of the level proof")
  IO.println "Matched all 62 constraints and 28 interactions of the K level store"
