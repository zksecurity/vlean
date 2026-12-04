/-
Proofs of the eight non-vacuity examples in Spec.AdmissionExamples.Challenge.
No theorem covers this file as a general result about admission. The comparator
checks these proofs against the challenge statements. The Rust correspondence
below concerns the trusted rules exercised by those statements.
Link to Rust: mirror by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c; no CI check of the correspondence.
-/
import Spec.AdmissionExamples.Inputs

set_option autoImplicit false

namespace VLean.AdmissionRules.Examples

open VLean.Core

private theorem formed (u : Level) : Circuit.Check exampleEnvironment RecursorRows.emptyDeclarations (.sort u) (.sort (.succ u)) :=
  .step (fun _ => False) (.core (.base (.check_sort _ ⟨rfl,rfl⟩))) (fun _ h => h.elim)

private theorem sameSort :
    Circuit.DefEq exampleEnvironment RecursorRows.emptyDeclarations (.sort (.succ .zero)) (.sort (.succ .zero)) false := by
  have off : LOffset (.succ .zero) .zero 1 :=
    .loffset_succ _ _ _ (.loffset_base _ (by intro u h; cases h))
  have norm : LNorm (.succ .zero) (.succ .zero) := .lnorm_atom _ _ _ off (.inl rfl)
  exact .step (fun _ => False) (.core (.base (.defeq_sort _ _ _ false false norm norm ⟨rfl,rfl,.inl rfl⟩))) (fun _ h => h.elim)

theorem admitAxiom :
    Admission exampleStore exampleInputs [
      ⟨1, .free, .address 0 axiomAddress⟩, ⟨1, .free, .exportCore 0 axiomCore⟩,
      ⟨1, .free, .admitted 0 2⟩, ⟨1, .free, .constType 0 0 1 2⟩] := by
  apply Admission.adm_axiom 0 0 1 13 13 1 1 2 1 0 1 propValue axiomAddress axiomInfo axiomCore
  all_goals first
    | rfl
    | solve | simp [Ranged, Lt28] <;> decide
    | solve | simp [Store.allStored, exampleStore]
    | solve | intro h; exact False.elim (h rfl)
    | (try intro _); apply And.intro
      · simp [exampleInputs, exampleStore, List.mem_cons]
      · first | trivial | exact formed _ | exact sameSort | change ∀ x : Value, _; simp [exampleStore,Inputs.meaning]

theorem admitDefinition :
    Admission exampleStore exampleInputs [
      ⟨1, .free, .address 1 definitionAddress⟩, ⟨1, .free, .exportCore 1 definitionCore⟩,
      ⟨1, .free, .admitted 1 3⟩, ⟨1, .free, .constType 1 0 5 3⟩,
      ⟨1, .free, .constValue 1 1 3⟩] := by
  apply Admission.adm_def 1 0 5 9 9 2 0 1 13 3 1 0 1 2 typeValue propValue definitionAddress definitionInfo definitionCore
  all_goals first
    | rfl
    | solve | simp [Ranged, Lt28] <;> decide
    | solve | simp [Store.allStored, exampleStore]
    | solve | intro h; exact False.elim (h rfl)
    | (try intro _); apply And.intro
      · simp [exampleInputs, exampleStore, List.mem_cons]
      · first | trivial | exact formed _ | exact sameSort | change ∀ x : Value, _; simp [exampleStore,Inputs.meaning]

theorem applyTwoArguments :
    Apps (.bvar 2) [.bvar 1, .bvar 0] (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) := by
  exact Apps.apps_snoc _ _ _ [.bvar 1] (Apps.apps_snoc _ _ _ [] (Apps.apps_nil _))

theorem emptyFamilyFields :
    InductiveFamily exampleStore exampleInputs [⟨1, .free, .familyFields 0 0 0 1 2 1 1⟩] := by
  apply InductiveFamily.family_fields_nil 0 0 2 1 0 1
  all_goals first | rfl | solve | simp [Ranged, Lt28] <;> decide | simp [Store.allStored, exampleStore]

theorem startNestedScan :
    NestedTranslation exampleStore exampleInputs [⟨1, .free, .nestedScan initialBlock 0 0 0 0 1⟩] := by
  apply NestedTranslation.nested_scan_nil 0 0 0 0 1 2 0 0 0 1 initialBlock
  all_goals first | rfl | solve | simp [Ranged, Lt28] <;> decide | simp [Store.allStored, exampleStore]

theorem checkEmptyTemplates :
    NestedRestore exampleStore exampleInputs [⟨1, .free, .nestedTemplatesChecked 0 0 1⟩] := by
  apply NestedRestore.nested_template_nil 0 0 1
  all_goals first | rfl | solve | simp [Ranged, Lt28] <;> decide | simp [Store.allStored, exampleStore]

theorem startNestedSpecification :
    NestedPublish exampleStore exampleInputs [⟨1, .free, .nestedBlockSpec initialBlock 0 0 initialSpec 0 1⟩] := by
  apply NestedPublish.nested_spec_nil 0 0 0 0 0 0 0 1 2 1 initialSpec initialBlock
  all_goals first | rfl | solve | simp [Ranged, Lt28] <;> decide | simp [Store.allStored, exampleStore]

theorem publishFirstFamilyName :
    DirectAdmission exampleStore exampleInputs exampleDirectInputs [
      ⟨1, .free, .familyName 0 0 (exampleName 20)⟩] := by
  apply DirectAdmission.family_member_name
  constructor
  · change 0 < 2 ^ 28
    decide
  · change nameOrderKey (exampleName 20) < nameOrderKey (exampleName 21)
    decide

end VLean.AdmissionRules.Examples
