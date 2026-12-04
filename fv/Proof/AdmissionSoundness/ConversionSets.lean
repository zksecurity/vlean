import Proof.AdmissionSoundness.ConversionCore

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.AdmissionSoundness.Conversion
open VLean.AdmissionRules VLean.AdmissionRules.Examples

theorem sliceCases {root : Cell} (mem : root ∈ slots) :
    dependencySlice store slots root = slots ∨
    dependencySlice store slots root = [2,1,0] ∨
    dependencySlice store slots root = [0] := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end VLean.AdmissionSoundness.Conversion
