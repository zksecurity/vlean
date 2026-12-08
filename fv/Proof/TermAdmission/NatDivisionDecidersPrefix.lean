/- The order deciders and Nat constructor index in the shared division prefix. -/
import Proof.TermAdmission.NatDivisionComparisonPrefix

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivDeciderPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatDivComparePrefix (beqContext beqPrior reachesBeq natAtBeq)
open NatDivOrderPrefix
open NatDec

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev idxPrior := .point ctorIdxPoint :: beqPrior
abbrev idxContext := publishPoint beqContext ctorIdxPoint

theorem reachesIdx : Admits idxPrior idxContext := by
  have hc : beqContext.1.constType 11 1 NatAddWitnessCases.casesType 0 := by
    have := NatAddWitnessCases.casesAfter NatAddWitness.belowContext
    keepRead
  exact .point reachesBeq (freshName (by decide)) (ctorIdxStep ⟨natAtBeq,hc,rfl,rfl,rfl⟩
    (freshIndex reachesBeq (by decide)) (fun h => ((by decide : ctorIdxPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleTy : NatDivComparePrefix.bleContext.1.constType 21 0 (.pi N (.pi N BoolWitness.choice)) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem leProjTy : leProjContext.1.constType 74 1 NatWitnessLE.projType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem leInstTy : leInstContext.1.constType 75 0 NatWitnessLE.instType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem ltProjTy : ltProjContext.1.constType 79 1 NatWitnessLT.projType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem ltInstTy : ltInstContext.1.constType 80 0 NatWitnessLT.instType 0 := .inr ⟨rfl,rfl,rfl⟩

private theorem leFacts : LeSlots 21 idxContext := by
  refine ⟨.inl natAtBeq.former,?_,?_,?_,?_,?_⟩
  · have := NatDivPrefix.boolReads.choiceType; keepRead
  · have := NatDivPrefix.reflectsTy; keepRead
  · have := bleTy; keepRead
  · have := leProjTy; keepRead
  · have := leInstTy; keepRead

abbrev witnessPrior := .point (witnessPoint 21) :: idxPrior
abbrev witnessContext := publishPoint idxContext (witnessPoint 21)
abbrev thmPrior := .point (thmPoint 21) :: witnessPrior
abbrev thmContext := publishPoint witnessContext (thmPoint 21)
abbrev decLePrior := .point (decLePoint 21) :: thmPrior
abbrev decLeContext := publishPoint thmContext (decLePoint 21)
abbrev decLtPrior := .point decLtPoint :: decLePrior
abbrev decLtContext := publishPoint decLeContext decLtPoint

theorem reachesWitness : Admits witnessPrior witnessContext :=
  .point reachesIdx (freshName (by decide)) (witnessStep leFacts (freshIndex reachesIdx (by decide))
    (fun h => ((by decide : (witnessPoint 21).name ∉ Reserved.protectedNames) h).elim))

private theorem keepsLe {G : Context} (keep : ∀ {i a t p}, idxContext.1.constType i a t p → G.1.constType i a t p) :
    LeSlots 21 G :=
  ⟨keep leFacts.nat,keep leFacts.bool,keep leFacts.refl,keep leFacts.ble,keep leFacts.leFormer,keep leFacts.leInst⟩

theorem reachesThm : Admits thmPrior thmContext :=
  .point reachesWitness (freshName (by decide))
    (thmStep (keepsLe (by intro i a t p h; keepRead)) (.inr ⟨rfl,rfl,rfl⟩) (freshIndex reachesWitness (by decide))
      (fun h => ((by decide : (thmPoint 21).name ∉ Reserved.protectedNames) h).elim))

private theorem decFacts : DecSlots 21 thmContext := by
  refine ⟨keepsLe (by intro i a t p h; keepRead),?_,?_,.inr ⟨rfl,rfl,rfl⟩⟩
  · have := NatDivPrefix.decSlots.former; keepRead
  · have := NatDivPrefix.decSlots.ctor; keepRead

theorem reachesDecLe : Admits decLePrior decLeContext :=
  .point reachesThm (freshName (by decide)) (decLeStep decFacts (freshIndex reachesThm (by decide))
    (fun h => ((by decide : (decLePoint 21).name ∉ Reserved.protectedNames) h).elim))

private theorem leClass : NatWitnessLE.Slots decLeContext := by
  let c := NatDivOrderPrefix.leClassSlots
  exact ⟨by have := c.data; keepRead,by have := c.parent; keepRead,by have := c.fields; keepRead,rfl,
    by have := c.former; keepRead,by have := c.ctor; keepRead⟩
private theorem ltClass : NatWitnessLT.Slots decLeContext := by
  let c := NatDivOrderPrefix.ltClassSlots
  exact ⟨by have := c.data; keepRead,by have := c.parent; keepRead,by have := c.fields; keepRead,rfl,
    by have := c.former; keepRead,by have := c.ctor; keepRead⟩

private theorem leUnfold : NatOrderUnfold.LeUnfold decLeContext := by
  have pv : leProjContext.1.constValue 74 NatWitnessLE.projValue 0 := .inr ⟨rfl,rfl⟩
  have iv : leInstContext.1.constValue 75 NatWitnessLE.instValue 0 := .inr ⟨rfl,rfl⟩
  exact ⟨leClass,by have := leProjTy; keepRead,by keepRead,rfl,rfl,
    by have := leInstTy; keepRead,by keepRead,rfl,rfl⟩

private theorem ltUnfold : NatOrderUnfold.LtUnfold decLeContext := by
  have pv : ltProjContext.1.constValue 79 NatWitnessLT.projValue 0 := .inr ⟨rfl,rfl⟩
  have iv : ltInstContext.1.constValue 80 NatWitnessLT.instValue 0 := .inr ⟨rfl,rfl⟩
  exact ⟨ltClass,by have := ltProjTy; keepRead,by keepRead,rfl,rfl,
    by have := ltInstTy; keepRead,by keepRead,rfl,rfl⟩

theorem ltFacts : LtSlots 21 decLeContext := by
  have v : ltContext.1.constValue 70 NatLt.ltValue 0 := .inr ⟨rfl,rfl⟩
  exact ⟨⟨keepsLe (by intro i a t p h; keepRead),.inl decFacts.decF,.inl decFacts.decC,.inl decFacts.proof⟩,
    .inr ⟨rfl,rfl,rfl⟩,ltUnfold.projType,ltUnfold.instType,leUnfold,ltUnfold,by keepRead,
    by have := NatDivOrderPrefix.ltTy; keepRead,rfl,rfl,rfl,rfl,rfl,rfl,
    by have := natAtBeq.succ; keepRead⟩

theorem reachesDecLt : Admits decLtPrior decLtContext :=
  .point reachesDecLe (freshName (by decide)) (decLtStep ltFacts (freshIndex reachesDecLe (by decide))
    (fun h => ((by decide : decLtPoint.name ∉ Reserved.protectedNames) h).elim))

theorem authenticated :
    canonical decLtPrior 176 = some thmName ∧
    canonical decLtPrior 177 = some decLeName ∧
    canonical decLtPrior 178 = some decLtName ∧
    canonical decLtPrior 179 = some ctorIdxName := by decide

end VLean.TermAdmission.NatDivDeciderPrefix
