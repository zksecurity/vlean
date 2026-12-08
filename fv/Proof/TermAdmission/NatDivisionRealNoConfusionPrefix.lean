/- Install the actual noConfusion_of_Nat proof chain on the axiom-free
   basis of the division witness, before the order decider. -/
import Proof.TermAdmission.NatDivisionRealPreOrder
import Proof.TermAdmission.NatDivisionNoConfusionReal
import Proof.TermAdmission.NatDivisionAuxMatch

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivRealNoConfusionPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L S)
open NatAddWitness (freshIndex freshName)
open NatDivRealPreOrder (zeroLePrior zeroLeContext reachesZeroLe)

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

abbrev matcher := NatAuxMatch.matchPoint 1004
abbrev matcherPrior := .point matcher :: zeroLePrior
abbrev matcherContext := publishPoint zeroLeContext matcher

theorem reachesMatcher : Admits matcherPrior matcherContext := by
  have s : NatAuxMatch.Slots zeroLeContext :=
    ⟨by constructor <;> readSlot,by constructor <;> readSlot,by readSlot⟩
  exact .point reachesZeroLe (freshName (by decide)) (NatAuxMatch.matchStep s
    (freshIndex reachesZeroLe (by decide)) (fun h => ((by decide : matcher.name ∉ Reserved.protectedNames) h).elim))

abbrev congrPoint := NatDivCongr.congrPoint 954 397
abbrev congrPrior := .point congrPoint :: matcherPrior
abbrev congrContext := publishPoint matcherContext congrPoint

theorem reachesCongr : Admits congrPrior congrContext := by
  have s : NatDivCongr.Reads matcherContext := by constructor <;> readSlot
  exact .point reachesMatcher (freshName (by decide)) (NatDivCongr.congrStep s
    (freshIndex reachesMatcher (by decide)) (by readSlot)
    (fun h => ((by decide : congrPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem boolData : NatDivPrefix.boolContext.2.indData 15 0 0 2 0 :=
  .inr ⟨BoolWitness.exampleMember true,.head _,rfl,rfl,rfl,rfl,rfl⟩

local macro "ncRead" : tactic => `(tactic| (
  let rr := NatAddWitness.matchRecFacts
  let zr := NatAddWitness.matchZeroFacts
  let fr := NatAddWitness.matchFamilyFacts
  let br := NatDivPrefix.boolColumns
  have := rr.recData
  have := rr.recItem
  have := rr.ctorOf
  have := rr.ctorData
  have := zr.recItem
  have := zr.ctorOf
  have := zr.ctorData
  have := fr.indData
  have := NatAddWitness.pprodIndData
  have := NatAddWitness.pprodFields
  have := NatAddWitness.pprodParent
  have := boolData
  refine ⟨?_,?_,?_,?_,by readSlot,by readSlot,by readSlot,by readSlot⟩
  · exact ⟨by constructor <;> readSlot,by constructor <;> readSlot,by readSlot⟩
  · refine ⟨?_,?_,?_,?_,rfl,by readSlot,by readSlot,?_,?_,?_,?_,?_,rfl,(by intro h; cases h),?_,?_,
      rfl,rfl,by readSlot,rfl,rfl,rfl,rfl,by readSlot⟩
    · exact ⟨rfl,by readSlot,rfl,by readSlot,rfl,by readSlot⟩
    · exact ⟨by constructor <;> readSlot,rfl,rfl,rfl,rfl,rfl,rfl,
        by readSlot,by readSlot,by readSlot,by readSlot,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,by readSlot,by readSlot,by readSlot,by decide⟩
    · exact ⟨by readSlot,by readSlot,rfl,by readSlot,by readSlot,by readSlot⟩
    · exact ⟨rfl,rfl,by readSlot,by readSlot⟩
    · exact ⟨rfl,rfl,by readSlot,by readSlot⟩
    · exact ⟨rfl,rfl,by readSlot,by readSlot⟩
    · exact ⟨rfl,rfl,by readSlot,by readSlot⟩
    · exact ⟨rfl,rfl,by readSlot,by readSlot⟩
    · exact ⟨rfl,rfl,by readSlot⟩
    · refine ⟨rfl,rfl,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
      · intro b; cases b <;> rfl
      · intro b; cases b <;> rfl
      · intro b; cases b <;> rfl
      · intro b; cases b <;> decide
      · have := br.data; readSlot
      · intro b; have := br.item b; readSlot
      · intro b; have := br.parent b; readSlot
      · intro b; have := br.fields b; readSlot
      · readSlot
      · readSlot
  · exact ⟨by readSlot,by readSlot,rfl,rfl⟩
  · exact ⟨by readSlot,by readSlot,rfl,by readSlot,by readSlot,by readSlot⟩))

abbrev auxHelper := NatAuxReal.helperPoint 956 1004
abbrev helperPrior := .point auxHelper :: congrPrior
abbrev helperContext := publishPoint congrContext auxHelper

theorem reachesHelper : Admits helperPrior helperContext := by
  have s : NatAuxReal.Reads congrContext := by ncRead
  exact .point reachesCongr (freshName (by decide)) (NatAuxReal.helperStep s (by readSlot)
    (freshIndex reachesCongr (by decide)) (fun h => ((by decide : auxHelper.name ∉ Reserved.protectedNames) h).elim))

abbrev auxPoint := NatAuxReal.auxPoint 955 956
abbrev auxPrior := .point auxPoint :: helperPrior
abbrev auxContext := publishPoint helperContext auxPoint

theorem reachesAux : Admits auxPrior auxContext := by
  have s : NatAuxReal.Reads helperContext := by ncRead
  exact .point reachesHelper (freshName (by decide)) (NatAuxReal.auxStep s (by readSlot)
    (freshIndex reachesHelper (by decide)) (fun h => ((by decide : auxPoint.name ∉ Reserved.protectedNames) h).elim))

abbrev noConf := NatNoConfusionReal.noPoint 192 955 954
abbrev noConfPrior := .point noConf :: auxPrior
abbrev noConfContext := publishPoint auxContext noConf

theorem reachesNoConf : Admits noConfPrior noConfContext := by
  have s : NatNoConfusionReal.Reads auxContext :=
    ⟨by ncRead,by constructor <;> readSlot⟩
  exact .point reachesAux (freshName (by decide)) (NatNoConfusionReal.noStep s
    (by readSlot) (by readSlot) (freshIndex reachesAux (by decide))
    (fun h => ((by decide : noConf.name ∉ Reserved.protectedNames) h).elim))

end VLean.TermAdmission.NatDivRealNoConfusionPrefix
