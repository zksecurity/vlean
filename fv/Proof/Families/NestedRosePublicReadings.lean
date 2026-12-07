import Spec.Rules.Families.NestedReadings
import Spec.Rules.Families.NestedMajors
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

theorem publicMajors : PublicMajors block := by
  constructor
  · intro m mem
    rcases List.mem_cons.mp mem with rfl | bad
    · refine ⟨rose,.app (.bvar 5) (.bvar 0),[],?_,?_,rfl⟩
      · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
      · exact .spine_head _ (by intro f a eq; cases eq)
    · cases bad
  · intro a mem
    rcases List.mem_cons.mp mem with rfl | bad
    · refine ⟨children,.app (.bvar 4) (.bvar 0),0,[.zero],[rose],?_,?_,by decide⟩
      · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
      · exact .spine_app _ _ _ _ (.spine_head _ (by intro f a eq; cases eq))
    · cases bad

end VLean.FamilySoundness.NestedRose
