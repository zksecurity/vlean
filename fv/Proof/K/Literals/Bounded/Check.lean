import Proof.K.Literals.Bounded.Layout

/-- Run with Lean's --run mode in the fv environment. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "K checked decoding failed")
  unless VLean.K.Stores.checkInventory key && VLean.K.Expressions.checkInventory key do
    throw (IO.userError "K expression store inventory mismatch")
  unless VLean.K.ClosedExpr.checkCommitInventory key && VLean.K.Literals.checkInventory key do
    throw (IO.userError "K literal inventory mismatch")
  unless VLean.K.Literals.Bounded.checkInventory key do
    throw (IO.userError "K NatBounded routing or AIR 86 size constraints changed")
  IO.println "Matched bus 102 routing and AIR 86 top-limb, word-count and padding constraints"
