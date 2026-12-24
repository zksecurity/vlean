import Proof.K.Slot.Staged.Inventory

open VLean.K

/-- Run with `lake env lean --run Proof/K/Slot/Staged/Check.lean`. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "Checked K candidate circuit did not decode")
  unless Slot.Staged.checkInventory key do
    throw (IO.userError "Bus 130 inventory did not match the checked K candidate")
  IO.println "Matched bus 130 request counts and staged slot providers on AIRs 212–214"
