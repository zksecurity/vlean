import Proof.K.CandidateSlots
import Proof.K.SetupData

set_option autoImplicit false
namespace VLean.K
open EndToEnd (Digest forwardSpec compress)

private def distinctFirstLimbs (arena : Array Digest) (indices : Array Nat) : Bool := Id.run do
  let mut seen : Array Swirl.F := #[]
  for index in indices do
    let some digest := arena[index]? | return false
    let first := digest[0]
    if seen.contains first then return false
    seen := seen.push first
  return true

/-- Compute the candidate parameters by replaying the canonical setup with the shared forward
oracle. Reject collisions within either first-limb selector table in the production K store.
The parameter order is the concrete inventory order from `Proof.K.CandidateSlots`. -/
def setupParams : OracleComp forwardSpec (Option (Array Swirl.F)) := do
  let mut arena := SetupData.literals
  for (left, right) in SetupData.steps do
    let some a := arena[left]? | return none
    let some b := arena[right]? | return none
    arena := arena.push (← compress a b)
  unless distinctFirstLimbs arena SetupData.reservedNames do return none
  unless distinctFirstLimbs arena SetupData.natAddresses do return none
  return (SetupData.roots.mapM fun index => arena[index]?).map Generated.signedParams

end VLean.K
