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
  let params := VLean.K.Generated.concreteParams
  unless checkPins params do
    throw (IO.userError "K parameters lack a sign pair of a pin or repeat a first limb")
  for i in [:15] do
    unless provides key params (frame (slotCells params 7 1 (pinDigest params i)))
        ((bus, [7, VLean.Swirl.ofNat (i + 1), 0]), -1) do
      throw (IO.userError s!"AIR 11 did not provide class {i + 1} at its pinned address")
  unless provides key params (frame (slotCells params 7 1 plain)) ((bus, [7, 0, 0]), -1) &&
      provides key params (frame (slotCells params 7 1 (near params))) ((bus, [7, 0, 0]), -1) do
    throw (IO.userError "AIR 11 did not provide class 0 at an address that is not pinned")
  for kind in [6, 9, 10] do
    unless provides key params (frame (slotCells params 7 kind plain)) ((bus, [7, 0, 1]), -1) do
      throw (IO.userError s!"AIR 11 did not provide the eliminator flag of kind {kind}")
  unless !accepted key params (frame ((236, 2) :: slotCells params 7 1 (pinDigest params 0))) &&
      !accepted key params (frame ((236, 0) :: slotCells params 7 1 (pinDigest params 0))) &&
      !accepted key params (frame ((236, 1) :: slotCells params 7 1 plain)) &&
      !accepted key params (frame ((243, 0) :: slotCells params 7 6 plain)) &&
      !accepted key params (frame ((243, 1) :: slotCells params 7 1 plain)) do
    throw (IO.userError "AIR 11 accepted a slot row with another class or flag")
  IO.println "Matched bus 147 routing, register 33 and the class and flag layout of AIR 11 in candidateCircuit"
