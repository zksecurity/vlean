/-
Admission non-vacuity examples, no soundness claim. The comparator checks
eight concrete derivations. Seven use the observations in Inputs.lean, and one
uses the decoded Apps helper directly.
No theorem covers this file as a general statement about admission.

Rust paths below are relative to crates/vlean-circuit/src/. The examples use
rule.rs Rule::admission and Rule::construction,
rule/family.rs Rule::family_fields, rule/nested/scan.rs Rule::nested_scan,
rule/nested/map.rs Rule::nested_check_templates, rule/nested/publish.rs
Rule::nested_spec and rule/inductive.rs admission_airs.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.AdmissionExamples.Inputs

set_option autoImplicit false

namespace VLean.AdmissionRules.Examples

open VLean.Core

theorem admitAxiom :
    Admission exampleStore exampleInputs [
      ⟨1, .free, .address 0 axiomAddress⟩, ⟨1, .free, .exportCore 0 axiomCore⟩,
      ⟨1, .free, .admitted 0 2⟩, ⟨1, .free, .constType 0 0 1 2⟩] := by
  sorry

theorem admitDefinition :
    Admission exampleStore exampleInputs [
      ⟨1, .free, .address 1 definitionAddress⟩, ⟨1, .free, .exportCore 1 definitionCore⟩,
      ⟨1, .free, .admitted 1 3⟩, ⟨1, .free, .constType 1 0 5 3⟩,
      ⟨1, .free, .constValue 1 1 3⟩] := by
  sorry

-- The decoded Apps helper applies the two arguments in array order.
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
    NestedPublish exampleStore exampleInputs [⟨1, .free, .nestedBlockSpec initialBlock 0 0 initialSpec 0 1⟩] := by
  sorry

theorem publishFirstFamilyName :
    DirectAdmission exampleStore exampleInputs exampleDirectInputs [
      ⟨1, .free, .familyName 0 0 (exampleName 20)⟩] := by
  sorry

end VLean.AdmissionRules.Examples
