/- Reuse the checked Nat.ble and Nat.beq bodies in the division history,
   whose Bool, Unit and recursor slots are already present. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatDivisionOrderPrefix
import Proof.TermAdmission.NatBeqWitness
import Proof.TermAdmission.NatDecExactness

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivComparePrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName belowLevelOne brecSlots pprodParent pprodFields pprodIndData)
open NatDivOrderPrefix (ltInstPrior ltInstContext reachesLtInst)
open NatAddGo (BelowFacts RecFacts)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

private theorem natAtOrder : NatAddWitnessCases.NatSlots ltInstContext := by
  let ns := NatAddWitnessCases.natSlotsBefore
  exact ⟨by have := ns.former; keepRead,by have := ns.zero; keepRead,
    by have := ns.succ; keepRead,by have := ns.recursor; keepRead⟩
private theorem casesAtOrder : ltInstContext.1.constType 11 1 NatAddWitnessCases.casesType 0 := by
  have := NatAddWitnessCases.casesAfter NatAddWitness.belowContext
  keepRead
private theorem belowAtOrder : BelowFacts ltInstContext := by
  let h := NatSubWitness.subBelowFacts
  exact ⟨by have := h.declared; keepRead,by have := h.value; keepRead,rfl,rfl⟩
private theorem recAtOrder : RecFacts ltInstContext := by
  let r := NatSubWitness.subRecFacts
  exact ⟨natAtOrder,rfl,rfl,rfl,rfl,rfl,rfl,by have := r.recData; keepRead,
    by have := r.recItem; keepRead,by have := r.ctorOf; keepRead,by have := r.ctorData; keepRead,rfl,rfl⟩
private theorem boolAtOrder : NatBoolCases.Slots ltInstContext := by
  let s := NatDivPrefix.boolReads
  exact ⟨by have := s.choiceType; keepRead,by have := s.low; keepRead,
    by have := s.high; keepRead,by have := s.recursor; keepRead⟩

abbrev bleMatchPrior := .point NatBleMatch.matchPoint :: ltInstPrior
abbrev bleMatchContext := publishPoint ltInstContext NatBleMatch.matchPoint
abbrev bleHelperPrior := .point NatBleHelper.point :: bleMatchPrior
abbrev bleHelperContext := publishPoint bleMatchContext NatBleHelper.point
abbrev blePrior := .point NatBlePoint.blePoint :: bleHelperPrior
abbrev bleContext := publishPoint bleHelperContext NatBlePoint.blePoint

theorem reachesBleMatch : Admits bleMatchPrior bleMatchContext :=
  .point reachesLtInst (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatBleMatch.matchStepFor ltInstPrior natAtOrder
    casesAtOrder (freshIndex reachesLtInst (by decide))))

private theorem bleHelperSlots : NatBleHelper.Slots bleMatchContext := by
  refine ⟨natAtOrder.point NatBleMatch.matchPoint,.inl belowAtOrder.declared,NatBleMatch.matchAfter ltInstContext,
    ?_,?_,rfl,?_,?_,?_,.inl boolAtOrder.choiceType,.inl boolAtOrder.high,.inl boolAtOrder.low⟩
  · have := brecSlots.basis.pprod; keepRead
  · have := brecSlots.mkTy; keepRead
  · have := pprodParent; keepRead
  · have := pprodFields; keepRead
  · have := pprodIndData; keepRead

private theorem bleBelowSucc : NatBleHelper.BelowSuccAt bleMatchContext :=
  ⟨NatAddGo.residualAt L L NatBleHelper.motive NatBleHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar (belowAtOrder.point _ (by decide)) (recAtOrder.point _ (by decide) (by decide))
      L L belowLevelOne (p := NatBleHelper.motive) rfl 0 N⟩

theorem reachesBleHelper : Admits bleHelperPrior bleHelperContext :=
  .point reachesBleMatch (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatBleHelper.step bleHelperSlots bleBelowSucc (freshIndex reachesBleMatch (by decide))))

private theorem brecAtOrder : ltInstContext.1.constType 14 1 NatAddBrecOn.brecType 0 := by
  have : NatAddWitness.brecContext.1.constType 14 1 NatAddBrecOn.brecType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead

theorem reachesBle : Admits blePrior bleContext :=
  .point reachesBleHelper (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatBlePoint.step ⟨bleHelperSlots.nat.point _, .inl (.inl boolAtOrder.choiceType),
      .inl (.inl brecAtOrder),.inr ⟨rfl,rfl,rfl⟩⟩ (by decide) (freshIndex reachesBleHelper (by decide))))

private theorem natAtBle : NatAddWitnessCases.NatSlots bleContext :=
  (bleHelperSlots.nat.point NatBleHelper.point).point NatBlePoint.blePoint
private theorem unitAtBle : NatBeqMatch.UnitSlots bleContext := by
  let u := NatBeqUnit.unitSlots NatAddWitness.brecContext
  exact ⟨by have := u.ty; keepRead,by have := u.unit; keepRead⟩
private theorem belowAtBle : BelowFacts bleContext :=
  ((belowAtOrder.point NatBleMatch.matchPoint (by decide)).point NatBleHelper.point (by decide)).point
    NatBlePoint.blePoint (by decide)
private theorem recAtBle : RecFacts bleContext :=
  ((recAtOrder.point NatBleMatch.matchPoint (by decide) (by decide)).point NatBleHelper.point
    (by decide) (by decide)).point NatBlePoint.blePoint (by decide) (by decide)

abbrev beqMatchPrior := .point NatBeqMatch.matchPoint :: blePrior
abbrev beqMatchContext := publishPoint bleContext NatBeqMatch.matchPoint
abbrev beqHelperPrior := .point NatBeqHelper.point :: beqMatchPrior
abbrev beqHelperContext := publishPoint beqMatchContext NatBeqHelper.point
abbrev beqPrior := .point NatBeqPoint.beqPoint :: beqHelperPrior
abbrev beqContext := publishPoint beqHelperContext NatBeqPoint.beqPoint

theorem reachesBeqMatch : Admits beqMatchPrior beqMatchContext :=
  .point reachesBle (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatBeqMatch.matchStepFor blePrior natAtBle unitAtBle (.inl (.inl (.inl casesAtOrder)))
      (freshIndex reachesBle (by decide))))

private theorem beqHelperSlots : NatBeqHelper.Slots beqMatchContext := by
  refine ⟨natAtBle.point _,.inl belowAtBle.declared,NatBeqMatch.matchAfter bleContext,?_,?_,rfl,?_,?_,?_,
    ?_,?_,?_,⟨.inl unitAtBle.ty,.inl unitAtBle.unit⟩⟩
  · have := brecSlots.basis.pprod; keepRead
  · have := brecSlots.mkTy; keepRead
  · have := pprodParent; keepRead
  · have := pprodFields; keepRead
  · have := pprodIndData; keepRead
  · have := boolAtOrder.choiceType; keepRead
  · have := boolAtOrder.high; keepRead
  · have := boolAtOrder.low; keepRead

private theorem beqBelowSucc : NatBleHelper.BelowSuccAt beqMatchContext :=
  ⟨NatAddGo.residualAt L L NatBleHelper.motive NatBleHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar (belowAtBle.point _ (by decide)) (recAtBle.point _ (by decide) (by decide))
      L L belowLevelOne (p := NatBleHelper.motive) rfl 0 N⟩

theorem reachesBeqHelper : Admits beqHelperPrior beqHelperContext :=
  .point reachesBeqMatch (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatBeqHelper.step beqHelperSlots beqBelowSucc (freshIndex reachesBeqMatch (by decide))))

theorem reachesBeq : Admits beqPrior beqContext := by
  let s : NatBeqPoint.Slots beqHelperContext :=
    ⟨beqHelperSlots.nat.point _,.inl beqHelperSlots.boolTy,
      by have := brecAtOrder; keepRead,.inr ⟨rfl,rfl,rfl⟩⟩
  exact .point reachesBeqHelper (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatBeqPoint.step s (by decide) (freshIndex reachesBeqHelper (by decide))))

theorem natAtBeq : NatAddWitnessCases.NatSlots beqContext :=
  (beqHelperSlots.nat.point NatBeqHelper.point).point NatBeqPoint.beqPoint

theorem names : canonical beqPrior 21 = some ConLeche.natBleName ∧
    canonical beqPrior 26 = some ConLeche.natBeqName := by decide

end VLean.TermAdmission.NatDivComparePrefix
