import Proof.K.ExportCore.Inventory

/-- Run with `lake env lean --run Proof/K/ExportCore/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "K candidate key failed checked decoding")
  unless VLean.K.ExportCore.checkInventory key do
    throw (IO.userError "K ExportCore or JudgmentExport inventory changed")
  IO.println "Matched every local ExportCore and JudgmentExport interaction in the checked K candidate key"
