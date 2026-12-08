import Proof.CoreSoundness.LocalGuards

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core
open VLean.Core.Recursive (Fact Derivation)
variable {s : Environment} {ds : RecursorRows.Declarations} {K A : Nat → Prop} {P : Fact → Prop}

theorem coreStep (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) {f : Fact} (k : Subjects K f)
    (row : Core.Recursive.RowWith (corePolicy checked s ds.toDeclarations P) s ds.toDeclarations P f) :
    Output K f ∧ Core.Recursive.RowWith (corePolicy checked (source s A) (tables ds A).toDeclarations (Filter K P))
      (source s A) (tables ds A).toDeclarations (Filter K P) f := by
  cases row with
  | base h =>
    have replay := @baseReplay s K A P checked f cl.toClosedBase sub prod
    have output := @baseOut s K P checked f cl.toClosedBase prod
    cases checked <;> exact ⟨output h k,.base (replay h k)⟩
  | reduce h =>
    obtain ⟨ko,r⟩ := projectionRed checked cl sub prod k h
    exact ⟨ko,.reduce r⟩
  | check_proj c i x t h closed =>
    obtain ⟨ko,r⟩ := projectionType checked cl sub prod (x := x) (kind := .check) (fun _ _ => rfl)
      (fun _ _ hit => checkOut prod hit) k h
    exact ⟨ko,.check_proj c i x t r closed⟩
  | infer_proj c i x t h closed =>
    obtain ⟨ko,r⟩ := projectionType checked cl sub prod (x := x) (kind := .infer) (fun _ _ => rfl)
      (fun _ _ hit => inferOut prod hit) k h
    exact ⟨ko,.infer_proj c i x t r closed⟩
  | structureEq h => exact ⟨trivial,.structureEq (structureEq checked cl sub prod k.1 k.2 h)⟩

abbrev Rule (checked : Bool) (s : Environment) (ds : RecursorRows.Declarations) (P : Fact → Prop) :=
  Core.Recursive.FullRowWith (policy checked s ds P) s ds P

theorem fullStep (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) {f : Fact} (k : Subjects K f) (row : Rule checked s ds P f) :
    Output K f ∧ Rule checked (source s A) (tables ds A) (Filter K P) f := by
  cases row with
  | core h =>
    have replay := coreStep (s := s) (P := P) checked cl sub prod k
    cases checked <;> obtain ⟨ko,r⟩ := replay h <;> exact ⟨ko,.core r⟩
  | iota h =>
    obtain ⟨ko,r⟩ := iota checked cl sub prod k h
    exact ⟨ko,.iota r⟩
  | lift h =>
    obtain ⟨ko,r⟩ := quotient (ds := ds) checked sub prod k h
    exact ⟨ko,.lift r⟩
  | ind h =>
    obtain ⟨ko,r⟩ := quotient (ds := ds) false sub prod k h
    exact ⟨ko,.ind r⟩
  | guard h => exact ⟨trivial,.guard (guards cl sub prod k h)⟩

theorem replayFull (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    {f : Fact} (tree : Derivation (Rule checked s ds) f) :
    Subjects K f → Output K f ∧ Derivation (Rule checked (source s A) (tables ds A)) f := by
  induction tree with
  | step inputs row _ ih =>
    intro k
    obtain ⟨ko,r⟩ := fullStep checked cl sub (fun i p ki => (ih i p ki).1) k row
    exact ⟨ko,.step (Filter K inputs) r (fun i ⟨p,ki⟩ => (ih i p ki).2)⟩

theorem replayChecked (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    {f : Fact} (tree : Recursive.Full s ds f) (subjects : Subjects K f) :
    Output K f ∧ Recursive.Full (source s A) (tables ds A) f := by
  obtain ⟨out,sliced⟩ := replayFull true cl sub
    (tree.mapRows Recursive.schemaFullRow : Derivation (Rule true s ds) f) subjects
  exact ⟨out,sliced.mapRows Recursive.concreteFullRow⟩

end VLean.CoreSoundness.Locality
