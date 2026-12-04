import Spec.AdmissionExamples.Inputs
import Spec.Rules.AdmissionStore

set_option autoImplicit false

namespace VLean.AdmissionSoundness.Witness
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.Core

-- The slot defines Prop at type Type. Expression IDs 0, 1, 2 are the
-- three consecutive sorts used by its two Check rows.
def store : Store := { exampleStore with
  stored := fun t i => match t with
    | .expr | .level => i = 0 ∨ i = 1 ∨ i = 2
    | .slot | .axiomSet => i = 0
    | _ => False
  term := fun i => .sort (exampleLevel i)
  expr := fun i => ⟨2,i,0,0,0,0,0,0⟩
  slot := fun _ => ⟨1,0,1,0,1,0,2,label 21,label 11⟩
  earlierInner := fun a b => ∃ i e : Cell,
    (i = 0 ∨ i = 1 ∨ i = 2) ∧ (e = 0 ∨ e = 1 ∨ e = 2) ∧
    Expr.sort (exampleLevel i) = a ∧ Expr.sort (exampleLevel e) = b ∧ Lt28 i e }

def available : Fact → Prop
  | .check e t r => ((e = 0 ∧ t = 1) ∨ (e = 1 ∧ t = 2)) ∧ r = 1
  | .admissionSpan a b c d => a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 2
  | .exprHash e h => (e = 0 ∧ h = label 30) ∨ (e = 1 ∧ h = label 31)
  | .axiomUnion a b c d => a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  | .exprPrivate e p => store.stored .expr e ∧ p = 0
  | .slotPrivate e p => e = 0 ∧ p = 0
  | .address c h => c = 0 ∧ h = label 11
  | .exportCore c h => c = 0 ∧ h = label 15
  | .admitted c r => c = 0 ∧ r = 2
  | .constType c u t r => c = 0 ∧ u = 0 ∧ t = 1 ∧ r = 2
  | .constValue c v r => c = 0 ∧ v = 0 ∧ r = 2
  | _ => False

def inputs : Inputs store where
  available := available
  check := VLean.Core.Check exampleEnvironment
  infer := VLean.Core.Infer exampleEnvironment
  red := VLean.Core.Red exampleEnvironment
  defEq := VLean.Core.DefEq exampleEnvironment

def buses : StoreBuses where
  axiomPrefix _ _ _ _ := False
  imported _ := False
  exportOccurrence _ := False
  nameDepth _ := 1
  macroScoped _ := false
  namePrefix d sc h := d = 1 ∧ sc = 0 ∧ h = label 21

set_option allowUnsafeReducibility true in
attribute [local reducible] Ranged Lt28 Le28 IsBit Store.sameAxioms Store.exprAxioms Store.exprView Store.levelView store exampleStore inputs available

set_option maxRecDepth 8192 in
theorem valid : store.Valid inputs (fun _ => none) buses := by
  constructor
  case emptyAxiomsHash => rfl
  case emptyAxiomSet => intro _; rfl
  case axiomSets => rintro _ rfl; decide
  case nonemptyAxiomSet => rintro _ rfl; exact fun _ h => (h rfl).elim
  case axiomPrefixes => intro _ _ _ _ h; contradiction
  case axiomPrefixUnique => intro _ _ _ _ _ _ h; contradiction
  case expressionAxioms => intro i _; exact ⟨rfl,rfl,rfl⟩
  case ids =>
    intro t i h
    cases t <;> first | contradiction | (rcases h with rfl | rfl | rfl <;> decide) | (subst i; decide)
  case expressions =>
    intro i hi
    exact ⟨⟨hi,rfl⟩,rfl,rfl,by rcases hi with rfl | rfl | rfl <;> rfl,by exact (of_decide_eq_true rfl : Ranged 0),by exact (of_decide_eq_true rfl : Ranged 0),by exact (of_decide_eq_true rfl : Ranged 0)⟩
  case expressionPrivacy =>
    intro id p
    change (_ ∧ p = 0) ↔ _
    rfl
  case levels =>
    rintro i (rfl | rfl | rfl)
    · exact ⟨rfl,by decide,rfl,rfl,rfl⟩
    · exact ⟨⟨⟨Or.inl rfl, by decide⟩,rfl⟩,by decide,rfl,rfl,rfl⟩
    · exact ⟨⟨⟨Or.inr (Or.inl rfl), by decide⟩,rfl⟩,by decide,rfl,rfl,rfl⟩
  case exprArrays => intro _ h; contradiction
  case levelArrays => intro _ h; contradiction
  case slotPrivacy => intros; rfl
  case slots =>
    rintro i rfl
    refine ⟨by decide, by decide, by decide, by decide, Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Or.inr (Or.inl rfl), rfl, rfl, by decide⟩
    · exact fun _ => ⟨⟨Or.inr (Or.inl rfl), rfl⟩, trivial⟩
    · exact fun _ => ⟨⟨Or.inl rfl, rfl, rfl, by decide⟩, ⟨⟨Or.inl rfl, rfl⟩, trivial⟩,
        by decide, by decide⟩
    · intro h; contradiction
    · intro h; contradiction
    · intro _ h; contradiction
    · exact fun _ => ⟨⟨rfl,rfl⟩,trivial⟩
  case importedSlots => rintro _ rfl h; contradiction
  case inductiveBatchMode => rintro _ rfl _ h; exact (of_decide_eq_false rfl h).elim
  case admittedNames => rintro _ rfl _; exact ⟨by decide, by decide, by decide, fun _ => ⟨rfl,rfl,rfl⟩⟩
  case natPrimitivePublic => intros; rfl
  case exportedPublic => intro _ h; contradiction
  case publicNamesUnique => rintro _ _ rfl rfl; simp
  case admittedRank => rintro i r ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  case occurrenceBits => intro e a b h; rcases h with h | h | h | h <;> contradiction
  case annotationMatches =>
    rintro _ n rfl
    simp +decide [Store.binderAnnotationCount, annotationPins, label]
  case annotationEarlier => intros; rfl

end VLean.AdmissionSoundness.Witness
