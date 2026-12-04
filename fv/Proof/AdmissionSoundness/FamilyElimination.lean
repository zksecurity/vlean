import Proof.AdmissionSoundness.MinorFrame
import Proof.AdmissionSoundness.ErasedFields

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- The K bit is computed on the same row that publishes the recursor.
-- Its nullary fold reaches the actual constructor slot and its field list.
set_option maxHeartbeats 1500000 in
theorem publishedKShape {s : Store} {j : Inputs s} {reserved buses} (v : s.Valid j reserved buses)
    (providers : CtorProviders s j) {ps : List Publication} {f : FamilyContext}
    (member : Admission s j ps) (out : (⟨1,.free,.familyContext f⟩ : Publication) ∈ ps)
    (enabled : (⟨1,.free,.recK f.recursor (s.exprArray f.params).len f.rank⟩ : Publication) ∈ ps) :
    (s.terms f.block).length = 1 ∧ (s.terms f.ctors).length = 1 ∧
      (s.decodeLevel f.level).isZero = true ∧ ∃ c : CtorPosition s j f 0, s.terms c.fields = [] := by
  cases member <;> simp [MemberPublication.outputs] at out
  case adm_family =>
    expose_names
    subst f
    simp [MemberPublication.outputs,‹family = _›] at enabled
    have formula := ‹hasK = _›
    have nonzero : hasK ≠ 0 := by rw [← enabled]; decide
    have singleton : (s.exprArray block).len = 1 := by
      apply Classical.byContradiction
      intro h
      exact nonzero (by simp [formula,bit,h,Fin.mul_zero])
    have singleCtor : (s.exprArray ctors).len = 1 := by
      apply Classical.byContradiction
      intro h
      exact nonzero (by simp [formula,bit,h,Fin.mul_zero,Fin.zero_mul])
    have fieldless : nullary = 1 := by
      rcases ‹IsBit nullary› with z | one
      · exact (nonzero (by simp [formula,z,Fin.zero_mul,Fin.mul_zero])).elim
      · exact one
    have zflag : (s.level l).zero = 1 := by
      simpa [← enabled,fieldless,singleCtor,singleton,bit,Fin.one_mul,Fin.mul_one] using formula.symm
    have z := (v.levels l (by apply ‹s.allStored .level _›; simp)).2.2.2.1
    rw [z] at zflag
    have isZero : (s.decodeLevel l).isZero = true := by
      split at zflag
      · assumption
      · contradiction
    have arr (a : Cell) (h) := (v.exprArrays a (‹s.allStored .exprArray _› _ h)).2.1
    obtain ⟨c,_,_,last⟩ := licensedCtorPositions v providers ‹j.read (.familyChain ..)›.1 0
      (by rw [singleCtor]; decide)
    refine ⟨?_,?_,?_,c,List.length_eq_zero_iff.mp (last fieldless)⟩
    · rw [‹family = _›]; exact (arr block (by simp)).symm.trans (congrArg Fin.val singleton)
    · rw [‹family = _›]; exact (arr ctors (by simp)).symm.trans (congrArg Fin.val singleCtor)
    · simpa only [‹family = _›] using isZero

end VLean.AdmissionSoundness
