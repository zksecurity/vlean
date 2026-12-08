/- The axiom-free basis of the standard-axiom division witness. In this
   ordering the class projections and indexed families already exist when
   the exported order-decider proofs need them. -/
import Proof.TermAdmission.NatDivisionRealClasses
import Proof.TermAdmission.NatLeBelowFamily
import Proof.TermAdmission.NatWitnessHEq
import Proof.TermAdmission.NatWitnessAnd
import Proof.TermAdmission.NatWitnessEq

set_option autoImplicit false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatDivRealBasis
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex)
open NatBleWitness (freshFamilyNames)
open NatDivRealClasses (hsubInstPrior hsubInstContext reachesHSubInst)
open Core.Families.Example.Equality.Relocated renaming block → eqBlock, member → eqMember, constructor → eqCtor

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev eqPrior := .family eqBlock :: hsubInstPrior
abbrev eqContext := published (Reserved.roles (canonical hsubInstPrior)) hsubInstContext eqBlock

private abbrev eqEntries : List Entry :=
  [⟨eqMember.former,.former 0,1⟩,⟨eqCtor.toConstant,.ctor 0 0,1⟩,⟨eqMember.recursor,.recursor 0,2⟩]

theorem reachesEq : Admits eqPrior eqContext := by
  refine .family reachesHSubInst ?_ ?_ (fun _ _ _ => by decide)
    (Core.Families.Example.Equality.Relocated.admission _ _ _)
  · intro e mem
    change e ∈ eqEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesHSubInst (by decide)
  · apply freshFamilyNames
    intro e mem
    change e ∈ eqEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

abbrev heqPrior := .family NatWitnessHEq.block :: eqPrior
abbrev heqContext := published (Reserved.roles (canonical eqPrior)) eqContext NatWitnessHEq.block

private abbrev heqEntries : List Entry :=
  [⟨NatWitnessHEq.member.former,.former 0,1⟩,⟨NatWitnessHEq.ctor.toConstant,.ctor 0 0,1⟩,
    ⟨NatWitnessHEq.member.recursor,.recursor 0,2⟩]

theorem reachesHEq : Admits heqPrior heqContext := by
  refine .family reachesEq ?_ ?_ (fun _ _ _ => by decide) (NatWitnessHEq.familyStep _ _ _)
  · intro e mem
    change e ∈ heqEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesEq (by decide)
  · apply freshFamilyNames
    intro e mem
    change e ∈ heqEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

abbrev andPrior := .family NatWitnessAnd.block :: heqPrior
abbrev andContext := published (Reserved.roles (canonical heqPrior)) heqContext NatWitnessAnd.block

private abbrev andEntries : List Entry :=
  [⟨NatWitnessAnd.member.former,.former 0,0⟩,⟨NatWitnessAnd.ctor.toConstant,.ctor 0 0,0⟩,
    ⟨NatWitnessAnd.member.recursor,.recursor 0,1⟩]

theorem reachesAnd : Admits andPrior andContext := by
  refine .family reachesHEq ?_ ?_ (fun e h g => (NatWitnessAnd.unprotected e h g).elim) (NatWitnessAnd.familyStep _ _)
  · intro e mem
    change e ∈ andEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> exact freshIndex reachesHEq (by decide)
  · apply freshFamilyNames
    intro e mem
    change e ∈ andEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide

abbrev belowPrior := .family NatLeBelow.block :: andPrior
abbrev belowContext := published (Reserved.roles (canonical andPrior)) andContext NatLeBelow.block

private abbrev belowEntries : List Entry :=
  [⟨NatLeBelow.member.former,.former 0,0⟩,⟨NatLeBelow.reflCtor.toConstant,.ctor 0 0,0⟩,
    ⟨NatLeBelow.nextCtor.toConstant,.ctor 0 1,0⟩,⟨NatLeBelow.member.recursor,.recursor 0,0⟩]

theorem reachesBelow : Admits belowPrior belowContext := by
  refine NatLeBelow.reached reachesAnd ?_ ?_ ?_ (by decide) (by decide) (by decide)
  · intro e mem
    change e ∈ belowEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact freshIndex reachesAnd (by decide)
  · apply freshFamilyNames
    intro e mem
    change e ∈ belowEntries at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> decide
  · let n := NatDivComparePrefix.natAtBeq
    have lf := NatDivOrderPrefix.leSlots.le
    have lr := NatDivOrderPrefix.leSlots.refl
    have ls := NatDivOrderPrefix.leSlots.step
    exact ⟨by have := n.former; keepRead,by have := n.succ; keepRead,
      by keepRead,by keepRead,by keepRead⟩

private def axiomFree : Declaration → Bool
  | .point ⟨_,_,_,_,.axiomDecl⟩ => false
  | _ => true

theorem noObjectAxioms (p : Point) (mem : Declaration.point p ∈ belowPrior) :
    p.value ≠ .axiomDecl := by
  have all : belowPrior.all axiomFree = true := by decide
  have h := List.all_eq_true.mp all _ mem
  intro eq
  cases p with
  | mk i name us type value =>
    change value = .axiomDecl at eq
    subst value
    cases h

end VLean.TermAdmission.NatDivRealBasis
