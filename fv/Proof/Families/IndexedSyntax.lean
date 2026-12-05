import Spec.Rules.Families.Indexed
import Proof.Families.DeterministicOpening
import Proof.CoreSoundness.Levels

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission

theorem IndexedConstructor.fieldCount {ann ΓF ΓR b m c params pre motive minor res erased}
    (h : IndexedConstructor ann ΓF ΓR b m c params pre motive minor res erased)
    {arity : Nat} {last : Expr} (spine : PiTail c.type arity last) (nonPi : last.isPi = false) :
    params.length + c.numFields = arity := by
  obtain ⟨shifted,fields,_,_,indices,_,_,_,⟨shift,opening,_,count,_,_,_,_⟩,_⟩ := h.shape
  obtain ⟨_,tail,stop⟩ := PiTail.shiftRaw spine shift nonPi
  have length := opening.rawLength tail stop (appsNotPi rfl (params ++ indices))
  simpa only [List.length_append,count] using length

theorem IndexedMember.binderCount {roles ann Γ b m}
    (h : IndexedMember roles ann Γ b m)
    {arity : Nat} {u : Level} (spine : PiTail m.former.type arity (.sort u)) :
    b.numParams + m.numIndices = arity := by
  obtain ⟨_,_,params,indices,_,_,_,_,_,shifted,_,_,_,⟨np,ni,_,shift,opening,_,ending,_⟩,_⟩ := h.shape
  obtain ⟨_,tail⟩ := shiftedFormer spine shift
  have len := (opening.sortSpine tail ending).1
  simpa only [List.length_append,np,ni] using len.symm

private theorem nullaryHasNoFields {ann ΓF ΓR b m c params pre motive minor res erased}
    (h : IndexedConstructor ann ΓF ΓR b m c params pre motive minor res erased)
    (nullary : c.numFields = 0) : erased = true := by
  obtain ⟨_,fields,_,_,_,_,_,_,opened,sorts,_⟩ := h.shape
  have erase := sorts.visible
  have count := opened.fieldCount
  have noFields : fields = [] := List.length_eq_zero_iff.mp (count.trans nullary)
  rw [noFields] at erase
  exact erase.mpr (by simp)

theorem IndexedMember.singletonNullaryLarge {roles ann Γ b m} {c : Constructor}
    (h : IndexedMember roles ann Γ b m) (ctor : m.ctors = [c]) (nullary : c.numFields = 0) :
    b.large = true := by
  obtain ⟨_,l,_,_,_,_,minors,_,_,_,_,_,flags,_,elim,minorCount,flagCount,rows,_⟩ := h.shape
  have large := elim.large
  have ml : minors.length = 1 := minorCount.trans (by simp [ctor])
  have el : flags.length = 1 := flagCount.trans (by simp [ctor])
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp ml
  obtain ⟨flag,hflag⟩ := List.length_eq_one_iff.mp el
  have admitted := rows 0 c x flag (by simp [ctor]) (by simp [hx]) (by simp [hflag])
  have flagTrue := nullaryHasNoFields admitted nullary
  simp [ctor,hflag,flagTrue] at large
  exact large

end VLean.Core.Families
