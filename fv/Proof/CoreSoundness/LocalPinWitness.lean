import Proof.CoreSoundness.LocalPins
import Spec.CoreExamples.Examples

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core

private def mixed : Environment := { Examples.natConstructorEnv with
  stringAddress := fun c => if c = 3 then some .stringType else none
  constType := fun c n t p => Examples.natConstructorEnv.constType c n t p ∨
    (c = 3 ∧ n = 0 ∧ t = .sort (.succ .zero) ∧ p = 2) }

private def allowed (c : Nat) := decide (c < 3)
private def keep (c : Nat) := c < 3

private theorem typeAt (c : Nat) (hc : c < 3) : mixed.constType c 0 (Examples.natConstructorType c) 1 :=
  .inl ⟨hc,rfl,rfl,rfl⟩

private theorem closed : Closed (pinSource mixed allowed) RecursorRows.emptyDeclarations keep := by
  refine ⟨⟨?_,?_,?_⟩,fun _ _ _ h => h.elim,fun _ _ _ _ _ _ h => h.elim⟩
  · intro c n t p kc ty
    rcases ty with ⟨_,_,rfl,_⟩ | ⟨rfl,_,rfl,_⟩
    · cases c with
      | zero => trivial
      | succ c => cases c with
        | zero => exact Nat.zero_lt_succ _
        | succ _ => exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
    · trivial
  · intro c v p _ h; exact h.elim
  · intro c n _ _ pin _
    simpa [allowed,keep] using (pinTest.mp pin).1

private theorem checkLiteral : PinTree true mixed RecursorRows.emptyDeclarations allowed
    (.check (.natLit 0) (.const 0 [])) := by
  apply Core.Recursive.Derivation.step (fun _ => False) _ (fun _ h => h.elim)
  apply Core.Recursive.FullRowWith.core
  apply Core.Recursive.RowWith.base
  exact Core.Recursive.BaseRow.check_nat 0 0 1 _ (by unfold natBounded; decide) rfl (typeAt 0 (by decide))
    ⟨⟨1,1,_,rfl,typeAt 1 (by decide)⟩,⟨2,1,_,rfl,typeAt 2 (by decide)⟩⟩ ⟨rfl,rfl⟩

private theorem blocked : ¬PinTree false mixed RecursorRows.emptyDeclarations allowed
    (.check (.strLit "") (.const 3 [])) := by
  intro tree
  cases tree with
  | step _ row _ =>
    cases row with
    | core row =>
      cases row with
      | base br => cases br with | check_string => contradiction

private theorem packing : PinTree false mixed RecursorRows.emptyDeclarations (fun _ => false)
    (.red (.app (.const 2 []) (.natLit 1)) (.natLit 2)) := by
  let one : Primitive.Literal := ⟨[1],by decide⟩
  let two : Primitive.Literal := ⟨[2],by decide⟩
  refine .step (fun _ => False) (.core (.base ?_)) (fun _ h => h.elim)
  exact .red_nat_succ_lit two one one 2 1 _ _ (.natLit 1) (by unfold natBounded; decide)
    false (fun h => nomatch h) (fun _ => rfl) false (fun h => nomatch h) (fun _ => rfl) rfl rfl (by decide)
    (.nat_add_snoc 0 false false .nat_add_nil rfl) rfl (typeAt 2 (by decide)) trivial ⟨rfl,rfl⟩

theorem unusedPin :
    ∃ (s : Environment) (keep : Nat → Prop) (eligible : Nat → Bool),
      Closed (pinSource s eligible) RecursorRows.emptyDeclarations keep ∧
      (∀ c, eligible c = true → keep c) ∧
      s.stringAddress 3 = some .stringType ∧ s.constType 3 0 (.sort (.succ .zero)) 2 ∧
      ¬keep 3 ∧ ¬ClosedBase s keep ∧
      Circuit.Check s RecursorRows.emptyDeclarations (.strLit "") (.const 3 []) ∧
      ¬PinTree false s RecursorRows.emptyDeclarations eligible (.check (.strLit "") (.const 3 [])) ∧
      PinTree true s RecursorRows.emptyDeclarations eligible (.check (.natLit 0) (.const 0 [])) ∧
      Checked.Check (source s keep) (tables RecursorRows.emptyDeclarations keep) (.natLit 0) (.const 0 []) ∧
      PinTree false s RecursorRows.emptyDeclarations (fun _ => false)
        (.red (.app (.const 2 []) (.natLit 1)) (.natLit 2)) := by
  have ty : mixed.constType 3 0 (.sort (.succ .zero)) 2 := .inr ⟨rfl,rfl,rfl,rfl⟩
  have none : ¬keep 3 := Nat.lt_irrefl _
  refine ⟨mixed,keep,allowed,closed,(by simp [allowed,keep]),rfl,ty,none,fun cl => none ?_,?_,
    blocked,checkLiteral,(replayPins true closed (fun _ h => h) checkLiteral trivial).2.2,packing⟩
  · exact cl.pinned _ _ _ _ (.inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩) ty
  · exact .step (fun _ => False) (.core (.base (.check_string "" 3 2 _ rfl ty trivial ⟨rfl,rfl⟩))) (fun _ h => h.elim)

end VLean.CoreSoundness.Locality
