/- Admit the exact Nat order primitives that the exported decider proofs
   depend on, before either decider has entered the history. -/
import Proof.TermAdmission.NatDivisionRealPrerequisites

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace VLean.TermAdmission.NatDivRealPreOrder
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L S)
open NatAddWitness (freshIndex freshName)
open NatDivRealPrereq (eqOfHeqPrior eqOfHeqContext reachesEqOfHeq)

local macro "readSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | apply Or.inl)

abbrev natLeSucc := NatRealLeSucc.point 942
abbrev leSuccPrior := .point natLeSucc :: eqOfHeqPrior
abbrev leSuccContext := publishPoint eqOfHeqContext natLeSucc

theorem leReads : NatDivisionLeReads.Reads eqOfHeqContext := by
  let old := NatDivOrderPrefix.leClassSlots
  have cls : NatWitnessLE.Slots eqOfHeqContext := by
    have := old.data
    have := old.parent
    have := old.fields
    exact ⟨by readSlot,by readSlot,by readSlot,rfl,by readSlot,by readSlot⟩
  have ls : NatDec.LeSlots 21 eqOfHeqContext := by constructor <;> readSlot
  exact ⟨ls,⟨cls,by readSlot,by readSlot,rfl,rfl,by readSlot,by readSlot,rfl,rfl⟩,rfl,rfl⟩

theorem reachesLeSucc : Admits leSuccPrior leSuccContext := by
  have slots : NatAddWitnessCases.NatSlots eqOfHeqContext := by constructor <;> readSlot
  exact .point reachesEqOfHeq (freshName (by decide)) (NatRealLeSucc.step
    ⟨slots,leReads,by readSlot,by readSlot⟩ (freshIndex reachesEqOfHeq (by decide))
    (fun h => ((by decide : natLeSucc.name ∉ Reserved.protectedNames) h).elim))

abbrev zeroMatch := NatPropMatch.matchPoint 940 false
abbrev zeroMatchPrior := .point zeroMatch :: leSuccPrior
abbrev zeroMatchContext := publishPoint leSuccContext zeroMatch
abbrev predMatch := NatPropMatch.matchPoint 941 true
abbrev predMatchPrior := .point predMatch :: zeroMatchPrior
abbrev predMatchContext := publishPoint zeroMatchContext predMatch

theorem reachesZeroMatch : Admits zeroMatchPrior zeroMatchContext := by
  have slots : NatPropMatch.Slots leSuccContext :=
    ⟨by constructor <;> readSlot,by constructor <;> readSlot,by readSlot⟩
  exact .point reachesLeSucc (freshName (by decide)) (NatPropMatch.matchStep
    slots (freshIndex reachesLeSucc (by decide))
    (fun h => ((by decide : zeroMatch.name ∉ Reserved.protectedNames) h).elim))

theorem reachesPredMatch : Admits predMatchPrior predMatchContext := by
  have slots : NatPropMatch.Slots zeroMatchContext :=
    ⟨by constructor <;> readSlot,by constructor <;> readSlot,by readSlot⟩
  exact .point reachesZeroMatch (freshName (by decide)) (NatPropMatch.matchStep
    slots (freshIndex reachesZeroMatch (by decide))
    (fun h => ((by decide : predMatch.name ∉ Reserved.protectedNames) h).elim))

abbrev zeroHelper := NatZeroLeReal.helperPoint 944 940
abbrev zeroHelperPrior := .point zeroHelper :: predMatchPrior
abbrev zeroHelperContext := publishPoint predMatchContext zeroHelper

local macro "zeroRead" : tactic => `(tactic| (
  let l := leReads.leUnfold.cls
  let o := NatPredWitness.numeralSlots.basis
  let r := NatAddWitness.matchRecFacts
  have := l.data
  have := l.parent
  have := l.fields
  have := o.data
  have := o.parent
  have := o.fields
  have := r.recData
  have := r.recItem
  have := r.ctorOf
  have := r.ctorData
  have := NatAddWitness.pprodIndData
  have := NatAddWitness.pprodParent
  have := NatAddWitness.pprodFields
  refine ⟨?_,?_,by readSlot,by readSlot,?_,?_,?_,by readSlot⟩
  · refine ⟨by constructor <;> readSlot,by constructor <;> readSlot,?_,by readSlot,rfl,rfl,rfl,rfl⟩
    refine ⟨?_,by readSlot,by readSlot,by readSlot,by readSlot,rfl,rfl,rfl,rfl⟩
    exact ⟨by constructor <;> readSlot,by readSlot,by readSlot,by readSlot,rfl,by readSlot,by readSlot⟩
  · refine ⟨by constructor <;> readSlot,?_,rfl,rfl⟩
    exact ⟨⟨by readSlot,by readSlot,by readSlot,rfl,by readSlot,by readSlot⟩,
      by readSlot,by readSlot,rfl,rfl,by readSlot,by readSlot,rfl,rfl⟩
  · exact ⟨by readSlot,by readSlot,rfl,rfl⟩
  · exact ⟨by constructor <;> readSlot,rfl,rfl,rfl,rfl,rfl,rfl,by readSlot,by readSlot,by readSlot,by readSlot,rfl,rfl⟩
  · exact ⟨by readSlot,by readSlot,rfl,by readSlot,by readSlot,by readSlot⟩))

theorem reachesZeroHelper : Admits zeroHelperPrior zeroHelperContext := by
  have s : NatZeroLeReal.Reads predMatchContext := by zeroRead
  exact .point reachesPredMatch (freshName (by decide)) (NatZeroLeReal.helperStep s (by readSlot)
    (freshIndex reachesPredMatch (by decide))
    (fun h => ((by decide : zeroHelper.name ∉ Reserved.protectedNames) h).elim))

abbrev zeroLePoint := NatZeroLeReal.theoremPoint 945 944
abbrev zeroLePrior := .point zeroLePoint :: zeroHelperPrior
abbrev zeroLeContext := publishPoint zeroHelperContext zeroLePoint

theorem reachesZeroLe : Admits zeroLePrior zeroLeContext := by
  have s : NatZeroLeReal.Reads zeroHelperContext := by zeroRead
  exact .point reachesZeroHelper (freshName (by decide)) (NatZeroLeReal.theoremStep s (by readSlot)
    (freshIndex reachesZeroHelper (by decide))
    (fun h => ((by decide : zeroLePoint.name ∉ Reserved.protectedNames) h).elim))

end VLean.TermAdmission.NatDivRealPreOrder
