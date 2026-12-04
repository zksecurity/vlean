/-
Row-local admission smoke tests for a concrete axiom, definition and application
spine. Rust link by inspection at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c,
crates/vlean-circuit/src/rule.rs Rule::{admission,construction}. Store and
hash observations are the fixtures in Spec.Rules.AdmissionExamples. Comparator
checks the solutions against these statements. No trusted external exporters.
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

end VLean.AdmissionRules.Examples
