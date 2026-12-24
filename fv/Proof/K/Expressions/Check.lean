import Proof.K.Expressions.Air

/-- Run with `lake env lean --run Proof/K/Expressions/Check.lean`. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.candidateCircuit
    | throw (IO.userError "K candidate circuit did not decode")
  unless (VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots).isSome do
    throw (IO.userError "K candidate circuit did not pass checked decoding")
  unless VLean.K.Stores.checkInventory key do
    throw (IO.userError "K store inventory did not match the candidate circuit")
  for arity in ([0, 1, 2, 3] : List (Fin 4)) do
    let some air := key.circuit.airs[(VLean.K.Stores.Store.expr arity).air]?
      | throw (IO.userError s!"Missing expression AIR {arity.val}")
    for (req, i) in (VLean.K.Expressions.requirements arity).zipIdx do
      unless req.matches air do
        throw (IO.userError s!"Expression AIR {arity.val} failed requirement {i}")
  unless VLean.K.Expressions.checkInventory key do
    throw (IO.userError "Expression inventory did not match the candidate circuit")
  IO.println "Matched the constructor, strict descent and attribute constraints on all four expression AIRs"
