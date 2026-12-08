/- Assembly of an admitted Nat.beq history and literal results. After the Bool block at slots 15
to 18 come Unit and Unit.unit at 22 and 23, then Nat.beq.match_1, Nat.beq._f and Nat.beq at 24,
25 and 26. -/
import Proof.TermAdmission.NatBleWitness
import Proof.TermAdmission.NatBeqWitnessUnit
import Proof.TermAdmission.NatBeqWitnessMatch
import Proof.TermAdmission.NatBeqWitnessHelper
import Proof.TermAdmission.NatBeqWitnessPoint

set_option autoImplicit false
namespace VLean.TermAdmission.NatBeqWitness
open Core Core.Admission Core.Families
open NatAddWitness NatBleWitness
open Core.Families.Example.Natural (N L)
open NatAddGo (RecFacts BelowFacts goPoint)
open NatBeqUnit (unitPoint unitCtorPoint)

abbrev unitPrior : List Declaration := .point unitPoint :: boolPrior
abbrev unitContext : Context := publishPoint boolContext unitPoint
abbrev unitCtorPrior : List Declaration := .point unitCtorPoint :: unitPrior
abbrev unitCtorContext : Context := publishPoint unitContext unitCtorPoint
abbrev matchBeqPrior : List Declaration := .point NatBeqMatch.matchPoint :: unitCtorPrior
abbrev matchBeqContext : Context := publishPoint unitCtorContext NatBeqMatch.matchPoint
abbrev helperBeqPrior : List Declaration := .point NatBeqHelper.point :: matchBeqPrior
abbrev helperBeqContext : Context := publishPoint matchBeqContext NatBeqHelper.point
abbrev beqPrior : List Declaration := .point NatBeqPoint.beqPoint :: helperBeqPrior
abbrev beqContext : Context := publishPoint helperBeqContext NatBeqPoint.beqPoint

theorem unitAuthenticated : Reserved.pointMatches (canonical boolPrior) unitPoint = true := by decide
theorem unitCtorAuthenticated : Reserved.pointMatches (canonical unitPrior) unitCtorPoint = true := by decide

theorem reachesUnit : Admits unitPrior unitContext :=
  .point (reachesBool goStep) (freshName (by decide))
    (NatBeqUnit.unitStep (.inl (.inl brecSlots.basis.punit))
      (freshIndex (reachesBool goStep) (by decide)) (fun _ => unitAuthenticated))

theorem reachesUnitCtor : Admits unitCtorPrior unitCtorContext :=
  .point reachesUnit (freshName (by decide))
    (NatBeqUnit.unitCtorStep (.inl (.inl (.inl (.inl (.inl (.inl punitUnit))))))
      (freshIndex reachesUnit (by decide)) (fun _ => unitCtorAuthenticated))

theorem natUnit : NatAddWitnessCases.NatSlots unitCtorContext :=
  (natBool.point unitPoint).point unitCtorPoint

theorem reachesBeqMatch : Admits matchBeqPrior matchBeqContext :=
  .point reachesUnitCtor (freshName (by decide))
    (NatBeqMatch.matchStepFor unitCtorPrior natUnit (NatBeqUnit.unitSlots boolContext) (.inl (.inl casesBool))
      (freshIndex reachesUnitCtor (by decide)))


theorem beqRecFacts : RecFacts matchBeqContext :=
  ((((recFactsPublished ((matchRecFacts.point goPoint (by decide) (by decide)).point NatAddBrecOn.point
    (by decide) (by decide)) _).point unitPoint (by decide) (by decide)).point unitCtorPoint
    (by decide) (by decide)).point NatBeqMatch.matchPoint (by decide) (by decide))

theorem beqBelowFacts : BelowFacts matchBeqContext :=
  ((((belowFactsPublished ((matchBelowFacts.point goPoint (by decide)).point NatAddBrecOn.point (by decide)) _).point
    unitPoint (by decide)).point unitCtorPoint (by decide)).point NatBeqMatch.matchPoint (by decide))

theorem helperSlots : NatBeqHelper.Slots matchBeqContext := by
  refine ⟨natUnit.point NatBeqMatch.matchPoint,?_,NatBeqMatch.matchAfter unitCtorContext,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl matchBelowFacts.declared)))))
  · exact .inl (.inl (.inl (.inl (.inl brecSlots.basis.pprod))))
  · exact .inl (.inl (.inl (.inl (.inl brecSlots.mkTy))))
  · exact .inl pprodParent
  · exact .inl pprodFields
  · exact .inl pprodIndData
  · exact .inl (.inl (.inl boolFormerType))
  · exact .inl (.inl (.inl boolTrueType))
  · exact .inl (.inl (.inl boolFalseType))
  · exact ⟨.inl (NatBeqUnit.unitSlots boolContext).ty,.inl (NatBeqUnit.unitSlots boolContext).unit⟩

theorem helperBelowSucc : NatBleHelper.BelowSuccAt matchBeqContext :=
  ⟨NatAddGo.residualAt L L NatBleHelper.motive NatBleHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar beqBelowFacts beqRecFacts L L belowLevelOne (p := NatBleHelper.motive) rfl 0 N⟩

theorem reachesBeqHelper : Admits helperBeqPrior helperBeqContext :=
  .point reachesBeqMatch (freshName (by decide))
    (NatBeqHelper.step helperSlots helperBelowSucc (freshIndex reachesBeqMatch (by decide)))

theorem beqAuthenticated :
    Reserved.pointMatches (canonical helperBeqPrior) NatBeqPoint.beqPoint = true := by decide

theorem beqSlots : NatBeqPoint.Slots helperBeqContext :=
  ⟨helperSlots.nat.point NatBeqHelper.point,
   .inl (.inl (.inl (.inl boolFormerType))),
   .inl (.inl (.inl (.inl (.inl (.inr ⟨rfl,rfl,rfl⟩))))),
   .inr ⟨rfl,rfl,rfl⟩⟩

theorem reachesBeq : Admits beqPrior beqContext :=
  .point reachesBeqHelper (freshName (by decide))
    (NatBeqPoint.step beqSlots beqAuthenticated (freshIndex reachesBeqHelper (by decide)))

end VLean.TermAdmission.NatBeqWitness
