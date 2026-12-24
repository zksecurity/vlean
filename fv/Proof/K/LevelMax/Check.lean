import Proof.K.LevelMax

/-- Run with `lake env lean --run Proof/K/LevelMax/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots matches some _ do
    throw (IO.userError "K candidate circuit failed its layout or compression count checks")
  unless VLean.K.Levels.checkAir key do
    throw (IO.userError "K level store differs from the constraints of the level proof")
  unless VLean.K.LevelMax.checkOffset key do
    throw (IO.userError "K LOffset providers differ from AIRs 105 and 106 of the offset proof")
  unless VLean.K.LevelMax.checkOrder key do
    throw (IO.userError "K LLt providers differ from the order members of AIR 229")
  unless VLean.K.LevelMax.checkMax key do
    throw (IO.userError "K LMaxS providers differ from the max members of AIR 228")
  unless VLean.K.LevelMax.checkIMax key do
    throw (IO.userError "K LIMaxS providers differ from the imax members of AIR 228")
  IO.println "Matched the 2 LOffset, 7 LLt, 8 LMaxS and 6 LIMaxS providers of the K circuit"
