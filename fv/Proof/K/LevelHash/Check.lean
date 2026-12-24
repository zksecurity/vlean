import Proof.K.LevelHash.Routing

/-- Run with `lake env lean --run Proof/K/LevelHash/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless VLean.K.LevelHash.checkInventory key do
    throw (IO.userError "K level hash inventory mismatch")
  IO.println "Matched LevelHash, LevelsHash and LevelChain in candidateCircuit"

#print axioms VLean.K.LevelHash.provider_of_request
