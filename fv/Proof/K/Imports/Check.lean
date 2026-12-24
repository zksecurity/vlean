/- Run with `lake env lean --run Proof/K/Imports/Check.lean`. -/
import Proof.K.Imports.Air

open VLean.K

def main : IO Unit := do
  let some key := Generated.candidateCircuit
    | throw (IO.userError "K candidate key failed to decode")
  unless importsAirMatches key do
    throw (IO.userError "K candidate AIR 2 differs from the imports proof")
  IO.println "Matched K candidate AIR 2 against importsAir"
