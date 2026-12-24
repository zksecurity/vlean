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

def replaySetup (steps : List (Nat × Nat)) (initial : Array Digest) :
    OracleComp forwardSpec (Option (Array Digest)) := do
  let mut arena := initial
  for (left, right) in steps do
    let some a := arena[left]? | return none
    let some b := arena[right]? | return none
    arena := arena.push (← compress a b)
  return some arena

/-- Reject collisions within either first-limb selector table in the production K store. -/
def setupResult (arena : Array Digest) : Option (Array Swirl.F) :=
  if distinctFirstLimbs arena SetupData.reservedNames &&
      distinctFirstLimbs arena SetupData.natAddresses then
    (SetupData.roots.mapM fun index => arena[index]?).map Generated.signedParams
  else none

/-- Compute the candidate parameters by replaying the canonical setup with the shared forward
oracle. The parameter order is the concrete inventory order from `Proof.K.CandidateSlots`. -/
def setupParams : OracleComp forwardSpec (Option (Array Swirl.F)) := do
  let some arena ← replaySetup SetupData.steps.toList SetupData.literals | return none
  return setupResult arena

end VLean.K
