import Proof.K.NatOp.Witness

open VLean.K.NatOp VLean.K.NatOp.Witness in
/-- Run with `lake env lean --run Proof/K/NatOp/Check.lean`. The key is the
one that `Expressions.Batch` fixes. The checks are the static hypothesis
of `VLean.K.NatOp.readsNatOp` on it, the facts about the pins on the
production parameters, and the rows of `Proof.K.NatOp.Witness` on AIR 11. -/
def main : IO Unit := do
  let some key := VLean.K.Generated.decodeCheckedKernel VLean.K.Generated.candidateSlots
    | throw (IO.userError "K checked decoding failed")
  unless VLean.K.Stores.checkInventory key do
    throw (IO.userError "K store inventory mismatch")
  unless checkInventory key do
    throw (IO.userError "K NatOp bus routing or the class and flag layout of AIR 11 changed")
  unless checkMutations key do
    throw (IO.userError "K NatOp inventory accepted a mutated circuit")
  unless named && checkPins VLean.K.Generated.concreteParams do
    throw (IO.userError "K parameters lack a pin, a sign pair of a pin or repeat a first limb")
  unless positive key do
    throw (IO.userError "AIR 11 rejected a slot row or provided another NatOp record")
  unless negative key do
    throw (IO.userError "AIR 11 accepted a slot row with another class or flag")
  IO.println "Matched bus 147 routing, register 33 and the class and flag layout of AIR 11, and checked 22 positive and 7 negative slot rows"
