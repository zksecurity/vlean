import Proof.Families.NestedRejectionWFamily
import Proof.TermAdmission.NaturalLiteralExample

/-!
The history before the class-agreement control is admitted: the canonical `Nat`, the family `W` and
`def N : Type := Nat`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRejection
open VLean.Core VLean.Core.Families VLean.Core.Admission
open Core.Recursive (baseFull)

abbrev natBefore : Context := VLean.TermAdmission.NaturalLiteral.before
abbrev wRoles : Roles := Reserved.roles (canonical [.family natBlock])
abbrev wAnn : Nat → Option Nat := Reserved.annotations (canonical [.family natBlock])
abbrev wBefore : Context := published wRoles natBefore wBlock

theorem wTypes : ∀ e ∈ wBlock.entries, Closed e.universes e.constant.type := by
  intro e he
  change e ∈ [⟨wMember.former,.former 0,0⟩,⟨wmkCtor.toConstant,.ctor 0 0,0⟩,⟨wMember.recursor,.recursor 0,1⟩] at he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

theorem wBodies : ∀ c ∈ wMember.ctors, Closed 1 c.rhs := by
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨rfl,rfl,Nat.le_of_ble_eq_true rfl⟩

theorem wStep : FamilyStep wRoles wAnn natBefore wBlock wBefore :=
  .recursive wMember WFamily.certificate (by decide) (by decide) rfl wTypes wBodies

theorem wFresh : ∀ e ∈ wBlock.entries, Fresh natBefore e.constant.index := by
  intro e he n t q h
  change e ∈ [⟨wMember.former,.former 0,0⟩,⟨wmkCtor.toConstant,.ctor 0 0,0⟩,⟨wMember.recursor,.recursor 0,1⟩] at he
  rcases h with old | ⟨e', he', eq, _, _⟩
  · exact old
  · change e' ∈ [_,_,_,_] at he'
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;> cases eq

theorem wNames : NewNames [.family natBlock] (.family wBlock) := by
  intro c hc prev hp old ho
  obtain rfl : prev = .family natBlock := List.mem_singleton.mp hp
  change c ∈ [_,_,_] at hc
  change old ∈ [_,_,_,_] at ho
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc ho
  rcases hc with rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem wAdmitted : Admits [.family wBlock,.family natBlock] wBefore :=
  .family VLean.TermAdmission.NaturalLiteral.reachesFamily wFresh wNames
    (fun e mem pin => by
      change e ∈ [_,_,_] at mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl <;> exact absurd pin (by decide))
    wStep

theorem nFresh : Fresh wBefore 7 := by
  intro n t q h
  rcases h with (old | ⟨e', he', eq, _, _⟩) | ⟨e', he', eq, _, _⟩
  · exact old
  · change e' ∈ [_,_,_,_] at he'
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl <;> cases eq
  · change e' ∈ [_,_,_] at he'
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he'
    rcases he' with rfl | rfl | rfl <;> cases eq

theorem nStep : PointStep
    (fun p => p.name ∈ Reserved.protectedNames →
      Reserved.pointMatches (canonical [.family wBlock,.family natBlock]) p = true)
    wBefore nPoint (publishPoint wBefore nPoint) := by
  refine .admit nFresh (fun p => (of_decide_eq_false (by decide) p).elim) ⟨rfl,rfl,by decide⟩
    (.succ one) ⟨_, baseFull (.check_sort _ ⟨rfl,rfl⟩), .inl rfl⟩ ?_ ?_
  · intro v h
    obtain rfl := Option.some.inj h
    refine ⟨⟨rfl,rfl,by decide⟩, _, ?_, .inl rfl⟩
    exact baseFull (.check_const _ _ 0 _ _ _ rfl (.inl VLean.TermAdmission.NaturalLiteral.typedFormer)
      (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
  · intro v bad; cases bad

theorem nNames : NewNames [.family wBlock,.family natBlock] (.point nPoint) := by
  intro c hc prev hp old ho
  obtain rfl : c = (nPoint.index,nPoint.name) := List.mem_singleton.mp hc
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · change old ∈ [_,_,_] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide
  · change old ∈ [_,_,_,_] at ho
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem wnatPrior_admitted : ∃ Γ, Admits wnatPrior Γ :=
  ⟨_, .point wAdmitted nNames nStep.dispatch⟩

end VLean.FamilySoundness.NestedRejection
