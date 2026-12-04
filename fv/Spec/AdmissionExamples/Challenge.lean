/-
Row-local smoke tests for point admission, application, family fields, nested
scan, template and specification rows, and the sorted family-member-name row.
Rust link by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
See crates/vlean-circuit/src/rule.rs Rule::{admission,construction},
rule/family.rs family_fields, rule/nested/{scan,map,publish}.rs and
rule/inductive.rs admission_airs. Store and hash observations are defined in
Spec.Rules.AdmissionExamples. Comparator checks these statements.
-/
import Spec.Rules.AdmissionExamples

set_option autoImplicit false

namespace VLean.AdmissionRules.Examples

open VLean.Core

theorem admitAxiom :
    Admission exampleStore exampleInputs [
      ⟨1, .free, .address 0 (label 10)⟩, ⟨1, .free, .exportCore 0 (label 14)⟩,
      ⟨1, .free, .admitted 0 2⟩, ⟨1, .free, .constType 0 0 1 2⟩] := by
  sorry

theorem admitDefinition :
    Admission exampleStore exampleInputs [
      ⟨1, .free, .address 1 (label 11)⟩, ⟨1, .free, .exportCore 1 (label 15)⟩,
      ⟨1, .free, .admitted 1 3⟩, ⟨1, .free, .constType 1 0 5 3⟩,
      ⟨1, .free, .constValue 1 1 3⟩] := by
  sorry

theorem applyTwoArguments :
    Apps (.bvar 2) [.bvar 1, .bvar 0] (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) := by
  sorry

theorem emptyFamilyFields :
    InductiveFamily exampleStore exampleInputs [⟨1, .free, .familyFields 0 0 0 1 2 1 1⟩] := by
  sorry

theorem startNestedScan :
    NestedTranslation exampleStore exampleInputs [⟨1, .free, .nestedScan initialBlock 0 0 0 0 1⟩] := by
  sorry

theorem checkEmptyTemplates :
    NestedRestore exampleStore exampleInputs [⟨1, .free, .nestedTemplatesChecked 0 0 1⟩] := by
  sorry

theorem startNestedSpecification :
    NestedPublish exampleStore exampleInputs [⟨1, .free, .nestedBlockSpec initialBlock 0 0 (label 32) 0 1⟩] := by
  sorry

theorem publishFirstFamilyName :
    DirectAdmission exampleStore exampleInputs exampleDirectInputs [
      ⟨1, .free, .familyName 0 0 (label 20)⟩] := by
  sorry

end VLean.AdmissionRules.Examples
