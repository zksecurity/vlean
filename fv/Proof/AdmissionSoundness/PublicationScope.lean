import Spec.AdmissionSoundness.ModelledPrefix
import Proof.AdmissionSoundness.Records

set_option autoImplicit false
namespace VLean.AdmissionSoundness

theorem pointPublicationScope (s : AdmissionRules.Store) (slots : List AdmissionRules.Cell) :
    PublicationScope (source s slots) Core.RecursorRows.emptyDeclarations
      fun c => ((target s slots).find? (slotNames.constant c)).isSome = true := by
  constructor
  · rintro _ _ _ _ ⟨i,hi,rfl,_⟩
    rw [foundSlot hi]; rfl
  · rintro _ _ _ ⟨i,hi,rfl,_⟩
    rw [foundSlot hi]; rfl
  all_goals intros; contradiction

end VLean.AdmissionSoundness
