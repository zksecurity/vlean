import Proof.K.ClosedExpr

/-- Run with `lake env lean --run Proof/K/ClosedExpr/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit did not pass checked decoding")
  unless VLean.K.Stores.checkInventory key && VLean.K.Expressions.checkInventory key do
    throw (IO.userError "K Expr store inventory mismatch")
  unless VLean.K.ClosedExpr.checkInventory key do
    throw (IO.userError "K ExprHash provider inventory mismatch")
  unless VLean.K.ClosedExpr.checkHashInventory key do
    throw (IO.userError "K ExprHash compression inventory mismatch")
  unless VLean.K.ClosedExpr.checkCommitInventory key do
    throw (IO.userError "K LiteralCommit inventory mismatch")
  IO.println "Matched bus 29 providers, compression chains, and bus 92 LiteralCommit in candidateCircuit"

#print axioms VLean.K.ClosedExpr.provider_of_request
#print axioms VLean.K.ClosedExpr.ProviderRow.hash
#print axioms VLean.K.ClosedExpr.seeds_of_replay
#print axioms VLean.K.ClosedExpr.ProviderRow.literal_store
#print axioms VLean.K.ClosedExpr.ProviderRow.child_descent
#print axioms VLean.K.ClosedExpr.reads_of_request
