import Proof.K.CandidateSlots

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace VLean.K.Generated

/-- The first production AIR decodes and passes the index guard. -/
theorem candidateAir0 :
    ((decodeAir data0[0]! (candidateSlots 0)).filter (fun air => air.id == 0)).isSome = true := by
  decide +kernel

/-- AIR 3 exercises the slot-literal checks as well as the index guard. -/
theorem candidateAir3 :
    ((decodeAir data0[3]! (candidateSlots 3)).filter (fun air => air.id == 3)).isSome = true := by
  decide +kernel

#print axioms candidateAir0
#print axioms candidateAir3

end VLean.K.Generated
