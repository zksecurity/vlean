import Spec.TermAdmission.ReservedPointMatches

set_option autoImplicit false
namespace VLean.TermAdmission.ReservedPointMatches
open VLean.Core.Admission VLean.Core.Families.Nested

theorem cases_of_matches {prior : List PublicBlock} {h : Reserved.History} {d : Point}
    (matched : Reserved.pointMatchesWithAutoParam prior h d = true) :
    Reserved.pointMatches h d = true ∨ Reserved.autoParamMatches prior d = true := by
  simpa only [Reserved.pointMatchesWithAutoParam, Bool.or_eq_true] using matched

theorem of_old {prior : List PublicBlock} {h : Reserved.History} {d : Point}
    (matched : Reserved.pointMatches h d = true) :
    Reserved.pointMatchesWithAutoParam prior h d = true := by
  simp only [Reserved.pointMatchesWithAutoParam, matched, Bool.true_or]

theorem of_auto {prior : List PublicBlock} {h : Reserved.History} {d : Point}
    (matched : Reserved.autoParamMatches prior d = true) :
    Reserved.pointMatchesWithAutoParam prior h d = true := by
  simp only [Reserved.pointMatchesWithAutoParam, matched, Bool.or_true]

theorem non_auto {prior : List PublicBlock} {h : Reserved.History} {d : Point}
    (name : d.name ≠ Reserved.autoParamName) :
    Reserved.pointMatchesWithAutoParam prior h d = Reserved.pointMatches h d := by
  have absent : Reserved.autoParamMatches prior d = false := by
    simp [Reserved.autoParamMatches, name]
  simp only [Reserved.pointMatchesWithAutoParam, absent, Bool.or_false]

/-- A point matched at the dispatcher under another name than `autoParam` is matched by the ordinary records. -/
theorem old_of_non_auto {prior : List PublicBlock} {h : Reserved.History} {d : Point}
    (name : d.name ≠ Reserved.autoParamName)
    (matched : Reserved.pointMatchesWithAutoParam prior h d = true) :
    Reserved.pointMatches h d = true := by
  rwa [non_auto name] at matched

/-- An `autoParam` match is a point named `autoParam`. -/
theorem auto_name {prior : List PublicBlock} {d : Point}
    (matched : Reserved.autoParamMatches prior d = true) : d.name = Reserved.autoParamName := by
  unfold Reserved.autoParamMatches at matched
  simp only [Bool.and_eq_true, beq_iff_eq] at matched
  exact matched.1.1

/-- `autoParam` is named by no stored record and no generated point. -/
theorem record_auto : Reserved.record Reserved.autoParamName = none := by decide

theorem generated_auto : Reserved.generatedPoints.lookup Reserved.autoParamName = none := by decide

end VLean.TermAdmission.ReservedPointMatches
