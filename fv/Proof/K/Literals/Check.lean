import Proof.K.Literals.Layout

/-- Run with `lake env lean --run Proof/K/Literals/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots).isSome do
    throw (IO.userError "K checked decoding failed")
  unless VLean.K.Stores.checkInventory key && VLean.K.Expressions.checkInventory key do
    throw (IO.userError "K expression store inventory mismatch")
  unless VLean.K.ClosedExpr.checkCommitInventory key do
    throw (IO.userError "K LiteralCommit inventory mismatch")
  unless VLean.K.Literals.checkInventory key do
    throw (IO.userError "K literal inventory mismatch")
  IO.println "Matched literal headers, chunks, digit providers, count splits and LiteralCommit in candidateCircuit"
