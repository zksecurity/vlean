import Proof.K.Shape.Witness

/-- Run with `lake env lean --run Proof/K/Shape/Check.lean`. The key is the
one that `Expressions.Batch` fixes, and the checks are the static
hypotheses of `VLean.K.Shape.shapeGuards` on it. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "K checked decoding failed")
  unless VLean.K.Stores.checkInventory key && VLean.K.Expressions.checkInventory key do
    throw (IO.userError "K expression store inventory mismatch")
  unless VLean.K.Arrays.checkInventory key do
    throw (IO.userError "K array store inventory mismatch")
  unless VLean.K.Shape.checkInventory key do
    throw (IO.userError "K Shape bus routing or AIR 236 member layout changed")
  unless VLean.K.Shape.checkMutations key do
    throw (IO.userError "K Shape inventory accepted a mutated circuit")
  let provided : VLean.Swirl.Event := ((VLean.K.Shape.bus, [40]), -1)
  unless VLean.K.Shape.Witness.accepts key VLean.K.Shape.air VLean.K.Shape.Witness.constRow
      provided &&
      VLean.K.Shape.Witness.accepts key VLean.K.Shape.air VLean.K.Shape.Witness.otherRow
        provided do
    throw (IO.userError "AIR 236 rejected a witness row of a Shape member")
  IO.println "Matched bus 154 routing and both members of AIR 236 in candidateCircuit"
