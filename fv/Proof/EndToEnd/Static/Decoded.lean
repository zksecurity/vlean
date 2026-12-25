import Proof.EndToEnd.Static.Certify

/-! The two checks that `decodeCheckedKernel` makes after decoding, and the
result: the checked decoder returns the explicit key. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VLean.EndToEnd.StaticChecks.Checked
open K.Generated

certify covers : heightLimit.covers K.Loaded.key.circuit.airs
certify counts : K.Compression.checkCounts K.Loaded.key

theorem decoded : decodeCheckedKernel candidateSlots = some K.Loaded.key :=
  decodeCheckedKernel_iff.mpr ⟨decodeCircuitChecked_iff.mpr ⟨K.Loaded.decodeCircuit_eq, covers⟩, counts⟩

end VLean.EndToEnd.StaticChecks.Checked
