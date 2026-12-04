import Proof.CoreSoundness.FamilyEmbedding
import Spec.AdmissionExamples.Inputs
import Spec.AdmissionSoundness.Trace

set_option autoImplicit false

namespace VLean.AdmissionSoundness.Witness
open VLean.AdmissionRules VLean.AdmissionRules.Examples VLean.Core

-- d : Type := Prop at rank 2, then axiom p : d at rank 4.
def exprId (i : Cell) := i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3
private def decoded (i : Cell) : Expr := if i = 3 then .const 0 [] else .sort (exampleLevel i)

def store : Store := { exampleStore with
  stored := fun t i => match t with
    | .expr => exprId i
    | .level => i = 0 ∨ i = 1 ∨ i = 2
    | .slot | .axiomSet => i = 0 ∨ i = 1
    | .levelArray => i = 0
    | .exprArray => False
  term := decoded
  expr := fun i => if i = 3 then ⟨3,0,0,0,0,0,0,0⟩ else ⟨2,i,0,0,0,0,0,0⟩
  slot := fun i => if i = 0 then ⟨1,0,1,0,1,0,2,label 21,label 11⟩
    else ⟨0,0,3,0,0,1,4,label 20,label 10⟩
  tagged := fun tag scalars payload => match tag with
    | .addrAxiom => if scalars = [0] ∧ payload = [label 20, label 32] then label 10 else label 0
    | .infoAxiom => if scalars = [0] ∧ payload = [label 32] then label 12 else label 0
    | _ => exampleStore.tagged tag scalars payload
  compress := fun a b => if a = label 0 ∧ b = label 10 then label 22 else label 0
  earlierInner := fun a b => ∃ i e, exprId i ∧ exprId e ∧ decoded i = a ∧ decoded e = b ∧ Lt28 i e }

def available : Fact → Prop
  | .check e t r => (((e = 0 ∧ t = 1) ∨ (e = 1 ∧ t = 2)) ∧ r = 1) ∨ (e = 3 ∧ t = 1 ∧ r = 3)
  | .admissionSpan a b c d => a = 0 ∧ b = 0 ∧ (c = 2 ∨ c = 4) ∧ c = d
  | .exprHash e h => (e = 0 ∧ h = label 30) ∨ (e = 1 ∧ h = label 31) ∨ (e = 3 ∧ h = label 32)
  | .axiomSingleton id address => id = 1 ∧ address = label 10
  | .axiomUnion a b c d => b = 0 ∧ d = 0 ∧ (a = 0 ∧ c = 0 ∨ a = 1 ∧ c = 1)
  | .exprPrivate e p => exprId e ∧ p = 0
  | .slotPrivate e p => (e = 0 ∨ e = 1) ∧ p = 0
  | .address c h => (c = 0 ∧ h = label 11) ∨ (c = 1 ∧ h = label 10)
  | .exportCore c h => (c = 0 ∧ h = label 15) ∨ (c = 1 ∧ h = label 14)
  | .admitted c r => (c = 0 ∨ c = 1) ∧ r = (store.slot c).rank
  | .constType c u t r => c ∈ [1,0] ∧ u = (store.slot c).u ∧ t = (store.slot c).ty ∧ r = (store.slot c).rank
  | .constValue c v r => c ∈ [1,0] ∧ (store.slot c).kind = 1 ∧ v = (store.slot c).value ∧ r = (store.slot c).rank
  | _ => False

def inputs : Inputs store where
  available := available
  check := VLean.Core.Check (source store [1,0])
  infer := VLean.Core.Infer (source store [1,0])
  red := VLean.Core.Red (source store [1,0])
  defEq := VLean.Core.DefEq (source store [1,0])

def buses : StoreBuses where
  axiomPrefix i n a h := i = 1 ∧ n = 1 ∧ a = label 10 ∧ h = label 22
  imported _ := False
  exportOccurrence _ := False
  nameDepth _ := 1
  macroScoped _ := false
  namePrefix d sc h := d = 1 ∧ sc = 0 ∧ (h = label 21 ∨ h = label 20)

private instance (i : Cell) : Decidable (Ranged i) := inferInstanceAs (Decidable (i.val < 2 ^ 28))
private instance (i j : Cell) : Decidable (Lt28 i j) := inferInstanceAs (Decidable (Ranged (j-i-1)))
private instance (i j : Cell) : Decidable (Le28 i j) := inferInstanceAs (Decidable (Ranged (j-i)))

theorem valid : store.Valid inputs (fun _ => none) buses := by
  constructor
  case emptyAxiomsHash => rfl
  case emptyAxiomSet => intro _; rfl
  case axiomSets => rintro _ (rfl | rfl) <;> exact ⟨by decide, by first | exact Or.inl rfl | exact Or.inr rfl,
      by decide, by decide⟩
  case nonemptyAxiomSet =>
    rintro _ (rfl | rfl)
    · exact fun _ ne => (ne rfl).elim
    · exact fun _ _ => ⟨_,rfl,rfl,rfl,rfl⟩
  case axiomPrefixes =>
    rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨Or.inr rfl,rfl,by decide,by decide,by decide,fun _ => rfl,fun ne => (ne rfl).elim⟩
  case axiomPrefixUnique => rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ ⟨_,_,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  case expressionAxioms => rintro _ (rfl | rfl | rfl | rfl) <;> exact ⟨Or.inl rfl, Or.inl rfl,rfl⟩
  case ids =>
    intro t i h
    cases t <;> first | contradiction | (rcases h with rfl | rfl | rfl | rfl <;> decide) | (rcases h with rfl | rfl | rfl <;> decide) | (rcases h with rfl | rfl <;> decide) | (subst i; decide)
  case expressions =>
    rintro i (rfl | rfl | rfl | rfl)
    all_goals refine ⟨?_,rfl,rfl,rfl,by decide,by decide,by decide⟩
    · exact ⟨Or.inl rfl,rfl⟩
    · exact ⟨Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨Or.inr (Or.inr rfl),rfl⟩
    · exact ⟨Or.inl rfl,rfl,rfl⟩
  case expressionPrivacy =>
    intro i p
    have eq : store.privateTerm (store.term i) = false := by
      by_cases h : i = 3 <;> simp [store,decoded,h, Store.privateTerm, exampleStore]
    rw [eq]; rfl
  case levels =>
    rintro i (rfl | rfl | rfl)
    · exact ⟨rfl,by decide,rfl,rfl,rfl⟩
    · exact ⟨⟨⟨Or.inl rfl, by decide⟩,rfl⟩,by decide,rfl,rfl,rfl⟩
    · exact ⟨⟨⟨Or.inr (Or.inl rfl), by decide⟩,rfl⟩,by decide,rfl,rfl,rfl⟩
  case exprArrays => intro _ h; contradiction
  case levelArrays => rintro _ rfl; exact ⟨by decide,rfl,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  case slotPrivacy => intros; rfl
  case slots =>
    rintro i (rfl | rfl)
    · refine ⟨by decide,by decide,by decide,by decide,Or.inr rfl,?_,?_,?_,?_,?_,?_,?_⟩
      · exact ⟨Or.inr (Or.inl rfl),rfl,rfl,by decide⟩
      · exact fun _ => ⟨⟨Or.inr (Or.inl rfl),rfl⟩,trivial⟩
      · exact fun _ => ⟨⟨Or.inl rfl,rfl,rfl,by decide⟩,⟨⟨Or.inl rfl,rfl⟩,trivial⟩,by decide,by decide⟩
      · intro h; contradiction
      · intro h; contradiction
      · intro _ h; contradiction
      · exact fun _ => ⟨⟨Or.inl rfl,rfl⟩,trivial⟩
    · refine ⟨by decide,by decide,by decide,by decide,Or.inl rfl,?_,?_,?_,fun _ => rfl,?_,?_,?_⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)),rfl,rfl,by decide⟩
      · exact fun _ => ⟨⟨Or.inr (Or.inr (Or.inr rfl)),rfl⟩,trivial⟩
      · intro h; contradiction
      · intro h; contradiction
      · intro _ h; contradiction
      · exact fun _ => ⟨⟨Or.inr rfl,rfl⟩,trivial⟩
  case importedSlots => rintro _ (rfl | rfl) h <;> contradiction
  case inductiveBatchMode => rintro _ (rfl | rfl) _ h <;> exact (of_decide_eq_false rfl h).elim
  case admittedNames =>
    rintro _ (rfl | rfl) _ <;> refine ⟨by decide,by decide,by decide,fun _ => ⟨rfl,rfl,?_⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  case natPrimitivePublic => intros; rfl
  case exportedPublic => intro _ h; contradiction
  case publicNamesUnique =>
    rintro _ _ (rfl | rfl) (rfl | rfl) _ _ h <;> first | rfl | exact (of_decide_eq_false rfl h).elim
  case admittedRank => rintro i r ⟨hi,rfl⟩; exact ⟨hi,rfl⟩
  case occurrenceBits => intro e a b h; rcases h with h | h | h | h <;> contradiction
  case annotationMatches =>
    rintro _ n (rfl | rfl) <;> simp +decide [Store.binderAnnotationCount, store, exampleStore, annotationPins, label]
  case annotationEarlier => intros; rfl

end VLean.AdmissionSoundness.Witness
