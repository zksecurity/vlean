import Proof.Families.NestedRejectionBlocks
import Proof.TermAdmission.UserListElimination

/-!
The histories before the hidden-container blocks are admitted: `UserList`, and `UserList` followed by
`def Alias : Type → Type := fun X => UserList X`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Admission
open VLean.Core.Families.Example (appCheck piCheck)
open VLean.TermAdmission.UserListElimination (before reachesFamily freshFour typedFormer substFormer
  checkSortOne lamCheck)

theorem listPrior_admitted : ∃ Γ, Admits listPrior Γ := ⟨_, reachesFamily⟩

def two : Level := .succ one

theorem checkAliasType : Core.Check before.1 before.2 (.pi (.sort one) (.sort one)) (.sort two) :=
  piCheck (Γ := before) (A := .sort one) (B := .sort one) checkSortOne checkSortOne (.limax_same _) rfl

theorem checkAliasBody : Core.Check before.1 before.2 (.lam (.sort one) (listOf (.bvar 0)))
    (.pi (.sort one) (.sort one)) := by
  have fn : Core.Check before.1 before.2 (.const 0 [.zero]) (.pi (.sort one) (.sort one)) :=
    Core.Recursive.baseFull (.check_const _ _ _ _ _ _ rfl typedFormer substFormer ⟨rfl,rfl⟩)
  have arg : Core.Check before.1 before.2 (.fvar 0 (.sort one)) (.sort one) :=
    Core.Recursive.baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have opened := appCheck (Γ := before) (B := .sort one) fn arg rfl (by decide) ⟨rfl,rfl⟩
  exact lamCheck (d := 0) (b := listOf (.bvar 0)) (T := .sort one) checkSortOne opened (by decide)
    ⟨rfl,rfl⟩ trivial (by decide)

theorem aliasStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames → Reserved.pointMatches (canonical listPrior) p = true)
    before aliasPoint (publishPoint before aliasPoint) := by
  refine .admit freshFour (fun p => (of_decide_eq_false (by decide) p).elim)
    ⟨rfl,rfl,by decide⟩ two ⟨_, checkAliasType, .inl rfl⟩ ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    exact ⟨⟨rfl,rfl,by decide⟩, _, checkAliasBody, .inl rfl⟩
  · intro v bad; cases bad

theorem aliasNames : NewNames listPrior (.point aliasPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (aliasPoint.index,aliasPoint.name) := List.mem_singleton.mp hc
  obtain rfl : prev = .family NestedRose.listBlock := List.mem_singleton.mp hp
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem aliasPrior_admitted : ∃ Γ, Admits aliasPrior Γ :=
  ⟨_, .point reachesFamily aliasNames aliasStep.dispatch⟩

end VLean.FamilySoundness.NestedRejection
