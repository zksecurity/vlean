import Spec.Rules.Families.NestedReadings
import Proof.Families.NestedRoseData

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested

theorem publicReadings : PublicReadings block := by
  constructor
  · intro m mem
    rcases List.mem_cons.mp mem with rfl | bad
    · exact ⟨[],one,rfl,rfl⟩
    · exact False.elim (List.not_mem_nil bad)
  · rfl

end VLean.FamilySoundness.NestedRose
