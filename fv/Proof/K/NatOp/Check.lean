import Proof.K.NatOp.Witness

set_option autoImplicit false
namespace VLean.K.NatOp
open Witness

def checkConcrete (key : Swirl.OracleCircuit) : IO Unit := do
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

end VLean.K.NatOp
