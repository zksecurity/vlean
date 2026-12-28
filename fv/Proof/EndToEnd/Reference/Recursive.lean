import Proof.J.Generated
import Proof.L.Generated

/-! The three recursive circuits and the common setup used by the
end-to-end challenge. The kernel parameters come from the setup replay. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open J0.Encoding (unpack)

def recursiveKeys (kernel : Swirl.OracleCircuit) : Circuits where
  kernel := kernel
  link := L.Generated.recursiveCircuit
  firstJoin := J0.Encoding.recursiveCircuit
  join := J.Generated.recursiveCircuit

abbrev KernelSetup := OracleComp forwardSpec (Option (Array Swirl.F))

def recursiveSetup (kernel : KernelSetup) (node empty : Digest) :
    OracleComp forwardSpec (Option Setup) := do
  let some params ← kernel | return none
  let link ← L.Generated.setupParams node empty
  let join := (J0.Setup.mk (unpack node) (unpack empty)).params
  return some ⟨J.Generated.concretePin, fun
    | .K => params
    | .L => link
    | .J0 | .J => join⟩

end VLean.EndToEnd
