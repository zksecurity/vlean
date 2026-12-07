/- Assembly of an admitted Nat.ble history and a literal result. Bool sits at slots 15 to 18,
then Nat.ble.match_1, Nat.ble._f and Nat.ble at 19, 20 and 21. -/
import Proof.TermAdmission.NatBleWitnessBool
import Proof.TermAdmission.NatBleWitnessMatch
import Proof.TermAdmission.NatBleWitnessHelper
import Proof.TermAdmission.NatBleWitnessPoint

set_option autoImplicit false
namespace VLean.TermAdmission.NatBleWitness
open Core Core.Admission Core.Families
open NatAddWitness
open NatAddGo (RecFacts BelowFacts goPoint)

theorem recFactsPublished {G : Context} (h : RecFacts G) (roles : Roles) :
    RecFacts (published roles G boolBlock) := by
  refine ⟨h.nat.published roles boolBlock,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.kindRec
  · exact h.kindCtor
  · exact h.privRec
  · exact h.privCtor
  · exact h.privRhs
  · exact h.univRec
  · exact .inl h.recData
  · exact .inl h.recItem
  · exact .inl h.ctorOf
  · exact .inl h.ctorData
  · exact h.succClass
  · exact h.succElim

theorem belowFactsPublished {G : Context} (h : BelowFacts G) (roles : Roles) :
    BelowFacts (published roles G boolBlock) :=
  ⟨.inl h.declared,h.value,h.plain,h.noElim⟩

abbrev matchBlePrior : List Declaration := .point NatBleMatch.matchPoint :: boolPrior
abbrev matchBleContext : Context := publishPoint boolContext NatBleMatch.matchPoint
abbrev helperBlePrior : List Declaration := .point NatBleHelper.point :: matchBlePrior
abbrev helperBleContext : Context := publishPoint matchBleContext NatBleHelper.point
abbrev blePrior : List Declaration := .point NatBlePoint.blePoint :: helperBlePrior
abbrev bleContext : Context := publishPoint helperBleContext NatBlePoint.blePoint

theorem natBool : NatAddWitnessCases.NatSlots boolContext :=
  ((matchRecFacts.nat.point goPoint).point NatAddBrecOn.point).published _ boolBlock

theorem casesBool : boolContext.1.constType 11 1 NatAddWitnessCases.casesType 0 :=
  .inl (.inl (.inl (.inl (NatAddWitnessCases.casesAfter belowContext))))

theorem reachesBleMatch : Admits matchBlePrior matchBleContext :=
  .point (reachesBool goStep) (freshName (by decide))
    (NatBleMatch.matchStepFor boolPrior natBool casesBool (freshIndex (reachesBool goStep) (by decide)))

theorem boolFormerType : boolContext.1.constType 15 0 (.sort (.succ .zero)) 0 :=
  .inr ⟨⟨(BoolWitness.exampleMember true).former,.former 0,0⟩,by rw [boolBlockEntries]; exact .head _,rfl,rfl,rfl⟩

theorem boolFalseType : boolContext.1.constType 16 0 NatBleHelper.B 0 :=
  .inr ⟨⟨(BoolWitness.exampleLeft true).toConstant,.ctor 0 0,0⟩,by rw [boolBlockEntries]; exact .tail _ (.head _),
    rfl,rfl,rfl⟩

theorem boolTrueType : boolContext.1.constType 17 0 NatBleHelper.B 0 :=
  .inr ⟨⟨(BoolWitness.exampleRight true).toConstant,.ctor 0 1,0⟩,
    by rw [boolBlockEntries]; exact .tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem helperSlots : NatBleHelper.Slots matchBleContext := by
  refine ⟨natBool.point NatBleMatch.matchPoint,?_,NatBleMatch.matchAfter boolContext,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact .inl (.inl (.inl (.inl matchBelowFacts.declared)))
  · exact .inl (.inl (.inl brecSlots.basis.pprod))
  · exact .inl (.inl (.inl brecSlots.mkTy))
  · exact .inl pprodParent
  · exact .inl pprodFields
  · exact .inl pprodIndData
  · exact .inl boolFormerType
  · exact .inl boolTrueType
  · exact .inl boolFalseType

end VLean.TermAdmission.NatBleWitness
