import Proof.K.CandidateSlots
import Proof.K.Nested.Apps.Inventory

open VLean.K VLean.K.Nested.Apps VLean.Swirl

/-- Run with Lean's `--run` on the compiled proof library. -/
def main : IO Unit := do
  let some key := Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless checkRep key do
    throw (IO.userError "K NpRepF layout mismatch")
  unless checkErase key do
    throw (IO.userError "K NpErase layout mismatch")
  IO.println "Matched 12 NpRepF and 10 NpErase providers in candidateCircuit"
