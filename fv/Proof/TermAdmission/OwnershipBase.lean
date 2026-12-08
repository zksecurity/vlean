import Spec.TermAdmission.Admitted
import Proof.TermAdmission.Publication

/-! Publication facts shared by the history induction and the public nested step. -/

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families
open Core.Families.Nested

/-- Absence of a published type excludes old operand-independent literal pins
at an index. A family assigns those pins only to the entries it types. -/
def FreshPins (Γ : Context) : Prop := ∀ i, Fresh Γ i →
  Γ.1.natAddress i = false ∧ Γ.1.natCtorAddress i = none ∧ Γ.1.boolCtorAddress i = none

theorem nestedType {p : PublicBlock} {Γ : Context} {roles : Roles} {i : Nat} :
    HasType (p.published Γ roles) i ↔ HasType Γ i ∨ ∃ e ∈ p.constants, e.index = i := by
  constructor
  · rintro ⟨u,t,q,(old | ⟨_,r,mem,eq,_,_⟩)⟩
    · rcases old with old | ⟨e,mem,eq,_,_⟩
      · exact .inl ⟨u,t,q,old⟩
      · exact .inr ⟨e.constant,List.mem_append_left _ (List.mem_map_of_mem mem),eq⟩
    · exact .inr ⟨r.constant,List.mem_append_right _ (List.mem_map_of_mem mem),eq⟩
  · rintro (⟨u,t,q,old⟩ | ⟨e,mem,rfl⟩)
    · exact ⟨u,t,q,.inl (.inl old)⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
        exact ⟨e.universes,e.constant.type,0,.inl (.inr ⟨e,he,rfl,rfl,rfl⟩)⟩
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
        exact ⟨_,r.constant.type,0,.inr ⟨rfl,r,hr,rfl,rfl,rfl⟩⟩

end VLean.TermAdmission
