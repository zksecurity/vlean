import Proof.K.Judgment.NatWords

open VLean.K VLean.K.Judgment

/-- Run with Lean's --run mode in the fv environment. -/
def main : IO Unit := do
  let some key := Generated.decodeCheckedKernel Generated.candidateSlots
    | throw (IO.userError "K checked decoding failed")
  unless Stores.checkInventory key && Expressions.checkInventory key && Arrays.checkInventory key do
    throw (IO.userError "K expression store inventory mismatch")
  unless ClosedExpr.checkCommitInventory key && Literals.checkInventory key do
    throw (IO.userError "K literal commitment, header, chunk or NatDigit layout changed")
  unless NatAdd.checkChain key do
    throw (IO.userError "K NatAdd routing or chain layout changed")
  unless NatWords.checkInventory key do
    throw (IO.userError "K NatWords routing or literal size layout changed")
  IO.println "Matched NatDigit, NatAdd and NatWords layouts on the checked production K key"
