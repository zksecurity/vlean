/- Run with `lake env lean --run Proof/K/ImportRouting/Check.lean`. -/
import Proof.K.ImportRouting

open VLean.K in
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K candidate slot decoding failed")
  unless importsAirMatches key do
    throw (IO.userError "K imports AIR differs from its checked syntax")
  unless importRoutingMatches key do
    throw (IO.userError "K import routing count check failed")
  IO.println "K candidate slots pass checked decoding, imports AIR matching, and import routing"
