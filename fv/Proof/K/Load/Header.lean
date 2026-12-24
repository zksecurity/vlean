import Proof.K.CandidateSlots
import Proof.K.Load.Varint
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace VLean.K.Generated

open VLean.K.Load
open private readNat from Proof.K.Encoding

private def air244Bytes : ByteArray :=
  data15[4]!.foldl (fun acc chunk => acc ++ chunk.toUTF8) ByteArray.empty

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Check the production parser's first two reads on the largest encoded AIR.
The header identifies AIR 244 and declares 3,741 expression nodes. -/
theorem candidateAir244_header :
    ((readNat air244Bytes).run 0 = some (244, 2)) ∧
    ((readNat air244Bytes).run 2 = some (3741, 5)) := by
  constructor
  · apply readNat_run_of_prefix air244Bytes 0 2 "q7".toUTF8.data.toList 244 2 <;> decide +kernel
  · apply readNat_run_of_prefix air244Bytes 2 3 "zq3".toUTF8.data.toList 3741 5 <;> decide +kernel

#print axioms candidateAir244_header

end VLean.K.Generated
