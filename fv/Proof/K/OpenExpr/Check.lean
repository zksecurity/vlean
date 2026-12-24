import Proof.K.OpenExpr.Execution

/-- Run with `lake env lean --run Proof/K/OpenExpr/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit did not pass checked decoding")
  unless VLean.K.Stores.checkInventory key && VLean.K.Expressions.checkInventory key do
    throw (IO.userError "K Expr store inventory mismatch")
  unless VLean.K.Judgment.checkBoundary key do
    throw (IO.userError "K judgment boundary inventory mismatch")
  for kind in VLean.K.OpenExpr.kinds do
    let some air := key.circuit.airs[kind.air]?
      | throw (IO.userError s!"Missing OpenExprHash AIR {kind.air}")
    unless kind.checkRow air do
      throw (IO.userError s!"OpenExprHash row inventory mismatch for AIR {kind.air}")
    if let some plan := kind.hashPlan then
      unless plan.interactions.all air.interactions.contains do
        throw (IO.userError s!"OpenExprHash compression inventory mismatch for AIR {kind.air}")
  unless VLean.K.OpenExpr.checkInventory key && VLean.K.OpenExpr.checkHashInventory key do
    throw (IO.userError "K bus 118 inventory mismatch")
  unless VLean.K.OpenExpr.checkOwnerInventory key do
    throw (IO.userError "K owner rank inventory mismatch")
  IO.println "Matched bus 118 routing and all eleven OpenExprHash layouts in candidateCircuit"

#print axioms VLean.K.OpenExpr.provider_of_request
#print axioms VLean.K.OpenExpr.ProviderRow.facts
#print axioms VLean.K.OpenExpr.RowFacts.child_obligation
#print axioms VLean.K.OpenExpr.ProviderRow.hash
#print axioms VLean.K.OpenExpr.seeds_of_replay
#print axioms VLean.K.OpenExpr.RowFacts.owner_obligation
#print axioms VLean.K.OpenExpr.request_induction
#print axioms VLean.K.OpenExpr.meaning_of_request
#print axioms VLean.K.OpenExpr.meanings_of_operands
#print axioms VLean.K.OpenExpr.meanings_of_imported
#print axioms VLean.K.OpenExpr.meaning_of_checked_batch
