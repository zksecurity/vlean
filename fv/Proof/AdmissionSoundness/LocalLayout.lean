import Proof.AdmissionSoundness.FamilyLayout
import Proof.Families.Binders
import Proof.AdmissionSoundness.RecursorType

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

theorem memberParamsOrdered {s : Store} {j : Inputs s} {pubs : List Publication}
    (row : Admission s j pubs) {f : FamilyContext}
    (published : (⟨1,.free,.familyContext f⟩ : Publication) ∈ pubs) : OrderedBinders (s.terms f.params) := by
  cases row <;> simp [MemberPublication.outputs] at published
  case adm_family =>
    expose_names
    subst f
    rw [‹family = _›]
    have ordered := orderedOfLocals ‹j.read (.localsAfter fullIndices 0)›.2
    rw [concatList ‹j.read (.concat params indices fullIndices)›.2] at ordered
    exact ordered.left

theorem orderedPrefix {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (groups : GroupProviders s j) (ctors : CtorProviders s j) {g : FamilyGroupContext} {rec : Cell}
    {pubs : List Publication} (sealRow : Admission s j pubs)
    (out : (⟨1,.free,.familyGroup g rec⟩ : Publication) ∈ pubs) {f : FamilyContext}
    {o i} (pos : MemberPosition s j g i o f) : OrderedBinders (s.terms g.pre) := by
  obtain ⟨_,_,_,layout,motives,minors⟩ := sealedPositions v groups ctors sealRow out
  obtain ⟨_,row,hf⟩ := pos.memberRow
  have params := memberParamsOrdered row hf
  rw [pos.groupArrays.2.2.1] at params
  rw [layout]
  exact (params.join motives).join minors

end VLean.AdmissionSoundness
