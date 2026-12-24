import Proof.K.LevelNorm

/-- Run with `lake env lean --run Proof/K/LevelNorm/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit failed layout or compression count checks")
  unless VLean.K.Stores.checkInventory key && VLean.K.Levels.checkAir key do
    throw (IO.userError "K level store inventory mismatch")
  unless VLean.K.Arrays.checkInventory key && VLean.K.Arrays.checkGet key do
    throw (IO.userError "K level array store or lookup inventory mismatch")
  unless VLean.K.LevelNorm.checkInventory key do
    throw (IO.userError "K level normalization inventory mismatch")
  IO.println s!"Matched {VLean.K.LevelNorm.members.length} level rules on buses \
    {VLean.K.LevelNorm.buses} in candidateCircuit"

#print axioms VLean.K.LevelNorm.provider_of_request
#print axioms VLean.K.LevelNorm.Checked.offsets
#print axioms VLean.K.LevelNorm.Checked.flats
#print axioms VLean.K.LevelNorm.Checked.orders
#print axioms VLean.K.LevelNorm.Checked.dominations
#print axioms VLean.K.LevelNorm.descent
#print axioms VLean.K.LevelNorm.levelNorms
