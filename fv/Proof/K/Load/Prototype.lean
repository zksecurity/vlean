import Proof.K.CandidateSlots

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace VLean.K.Generated

theorem candidateAir0 :
    ((decodeAir data0[0]! (candidateSlots 0)).filter (fun air => air.id == 0)).isSome = true := by
  decide +kernel

#print axioms candidateAir0

end VLean.K.Generated
