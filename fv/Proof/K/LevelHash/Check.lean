import Proof.K.LevelHash

/-- Run with `lake env lean --run Proof/K/LevelHash/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit failed layout or compression count checks")
  unless VLean.K.Stores.checkInventory key && VLean.K.Levels.checkAir key do
    throw (IO.userError "K level store inventory mismatch")
  unless VLean.K.LevelHash.checkInventory key do
    throw (IO.userError "K level hash inventory mismatch")
  IO.println "Matched LevelHash, LevelsHash and LevelChain in candidateCircuit"

#print axioms VLean.K.LevelHash.readLevel
#print axioms VLean.K.LevelHash.readLevels
#print axioms VLean.K.LevelHash.provider_of_request
#print axioms VLean.K.LevelHash.seeds_of_replay
#print axioms VLean.K.LevelHash.level_reads_of_request
#print axioms VLean.K.LevelHash.chain_opening_of_request
#print axioms VLean.K.LevelHash.levels_opening_of_request
#print axioms VLean.K.LevelHash.level_fields_agree
#print axioms VLean.K.LevelHash.level_fields_agree_of_evaluate
#print axioms VLean.K.LevelHash.referenceAgreement
