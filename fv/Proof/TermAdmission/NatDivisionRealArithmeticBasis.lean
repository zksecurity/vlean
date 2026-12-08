/- The exported Nat.div declaration and its proof closure, admitted from
   the empty context. Only already-proved type and reduction rows are replayed. -/
import Proof.TermAdmission.NatDivisionRealComparisonPrefix
import Proof.TermAdmission.NatDivisionAndCasesOnReal
import Proof.TermAdmission.NatDivisionRealLeTransitive
import Proof.TermAdmission.NatDivisionRealSubtraction
import Proof.TermAdmission.NatDivisionRealEntryPoints
import Proof.TermAdmission.NatDivisionFuelReal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivisionRealArithmeticBasis
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealComparisonPrefix (decLeProofPrior decLeProofContext reachesDecLeProof decLeProofReads)
open NatDivRealReadSupport (Reads)

local macro "readSlot" : tactic => `(tactic|
  repeat' first
  | assumption | rfl
  | exact .inr ⟨rfl,rfl,rfl⟩
  | exact .inr ⟨rfl,rfl⟩
  | exact .inr ⟨_,.head _,rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
  | exact .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩
  | apply Or.inl
  | (first | (intro h; cases h; done))
  | decide)

local macro "replayReads" old:term : tactic => `(tactic| (
  let s := $old
  have := s.literals
  have := s.literals.slots
  have := s.recf
  have := s.zerof
  have := s.fam.indData
  have := s.pprod
  have := s.proj
  have := s.bool
  have := s.ofnat
  have := s.le
  have := s.lt
  have := s.add
  have := s.hadd
  have := s.sub
  have := s.hsub
  constructor <;> readSlot))


private theorem andSlots0 : RecordedAndProjection.Slots NatDivRealBasis.andContext :=
  ⟨.inr ⟨_,.head _,rfl,rfl,rfl⟩,.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩,rfl,
    .inr ⟨NatWitnessAnd.member,.head _,NatWitnessAnd.ctor,rfl,rfl,rfl⟩,
    .inr ⟨NatWitnessAnd.member,.head _,rfl,rfl,rfl,rfl,rfl⟩,
    .inr ⟨NatWitnessAnd.member,.head _,NatWitnessAnd.ctor,.head _,rfl,rfl,rfl⟩⟩

abbrev decLePoint := NatSourceNatdecLe.point 177
abbrev decLePrior := .point decLePoint :: decLeProofPrior
abbrev decLeContext := publishPoint decLeProofContext decLePoint

theorem reachesDecLe : Admits decLePrior decLeContext := by
  have s : NatSourceNatdecLe.Reads decLeProofContext := by replayReads decLeProofReads
  exact .point reachesDecLeProof (freshName (by decide)) (NatSourceNatdecLe.step s
    (freshIndex reachesDecLeProof (by decide))
    (fun h => ((by decide : decLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem decLeReads : Reads decLeContext :=
  decLeProofReads.point decLePoint (by decide)

abbrev decLtPoint := NatSourceNatdecLt.point 178
abbrev decLtPrior := .point decLtPoint :: decLePrior
abbrev decLtContext := publishPoint decLeContext decLtPoint

theorem reachesDecLt : Admits decLtPrior decLtContext := by
  have s : NatSourceNatdecLt.Reads decLeContext := by replayReads decLeReads
  exact .point reachesDecLe (freshName (by decide)) (NatSourceNatdecLt.step s
    (freshIndex reachesDecLe (by decide))
    (fun h => ((by decide : decLtPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem decLtReads : Reads decLtContext :=
  decLeReads.point decLtPoint (by decide)

abbrev leReflPoint := NatProofNatle_refl.point 190
abbrev leReflPrior := .point leReflPoint :: decLtPrior
abbrev leReflContext := publishPoint decLtContext leReflPoint

theorem reachesLeRefl : Admits leReflPrior leReflContext := by
  have s : NatProofNatle_refl.Reads decLtContext := by replayReads decLtReads
  exact .point reachesDecLt (freshName (by decide)) (NatProofNatle_refl.step s
    (freshIndex reachesDecLt (by decide))
    (fun h => ((by decide : leReflPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem leReflReads : Reads leReflContext :=
  decLtReads.point leReflPoint (by decide)

abbrev ltAddOnePoint := NatProofNatlt_add_one.point 930
abbrev ltAddOnePrior := .point ltAddOnePoint :: leReflPrior
abbrev ltAddOneContext := publishPoint leReflContext ltAddOnePoint

theorem reachesLtAddOne : Admits ltAddOnePrior ltAddOneContext := by
  have s : NatProofNatlt_add_one.Reads leReflContext := by replayReads leReflReads
  exact .point reachesLeRefl (freshName (by decide)) (NatProofNatlt_add_one.step s
    (freshIndex reachesLeRefl (by decide))
    (fun h => ((by decide : ltAddOnePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem ltAddOneReads : Reads ltAddOneContext :=
  leReflReads.point ltAddOnePoint (by decide)

abbrev ltSuccSelfPoint := NatProofNatlt_succ_self.point 188
abbrev ltSuccSelfPrior := .point ltSuccSelfPoint :: ltAddOnePrior
abbrev ltSuccSelfContext := publishPoint ltAddOneContext ltSuccSelfPoint

theorem reachesLtSuccSelf : Admits ltSuccSelfPrior ltSuccSelfContext := by
  have s : NatProofNatlt_succ_self.Reads ltAddOneContext := by replayReads ltAddOneReads
  exact .point reachesLtAddOne (freshName (by decide)) (NatProofNatlt_succ_self.step s
    (freshIndex reachesLtAddOne (by decide))
    (fun h => ((by decide : ltSuccSelfPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem ltSuccSelfReads : Reads ltSuccSelfContext :=
  ltAddOneReads.point ltSuccSelfPoint (by decide)

abbrev andCasesPoint := NatProofAndCasesOn.point 1000
abbrev andCasesPrior := .point andCasesPoint :: ltSuccSelfPrior
abbrev andCasesContext := publishPoint ltSuccSelfContext andCasesPoint

theorem reachesAndCases : Admits andCasesPrior andCasesContext := by
  have s : NatProofAndCasesOn.Reads ltSuccSelfContext := by
    let a := andSlots0
    have := a.former
    have := a.ctor
    have := a.parent
    have := a.ind
    have := a.fields
    exact ⟨by readSlot,by readSlot,rfl,rfl,rfl,
      ⟨by readSlot,by readSlot,rfl,by readSlot,by readSlot,by readSlot⟩⟩
  exact .point reachesLtSuccSelf (freshName (by decide)) (NatProofAndCasesOn.step s
    (freshIndex reachesLtSuccSelf (by decide))
    (fun h => ((by decide : andCasesPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem andCasesReads : Reads andCasesContext :=
  ltSuccSelfReads.point andCasesPoint (by decide)

abbrev natNoConfTypePoint := NatProofNatNoConfusionType.point 992
abbrev natNoConfTypePrior := .point natNoConfTypePoint :: andCasesPrior
abbrev natNoConfTypeContext := publishPoint andCasesContext natNoConfTypePoint

theorem reachesNatNoConfType : Admits natNoConfTypePrior natNoConfTypeContext := by
  have s : NatProofNatNoConfusionType.Reads andCasesContext := by replayReads andCasesReads
  exact .point reachesAndCases (freshName (by decide)) (NatProofNatNoConfusionType.step s
    (freshIndex reachesAndCases (by decide))
    (fun h => ((by decide : natNoConfTypePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem natNoConfTypeReads : Reads natNoConfTypeContext :=
  andCasesReads.point natNoConfTypePoint (by decide)

abbrev natNoConfPoint := NatProofNatNoConfusion.point 991
abbrev natNoConfPrior := .point natNoConfPoint :: natNoConfTypePrior
abbrev natNoConfContext := publishPoint natNoConfTypeContext natNoConfPoint

theorem reachesNatNoConf : Admits natNoConfPrior natNoConfContext := by
  have s : NatProofNatNoConfusion.Reads natNoConfTypeContext := by replayReads natNoConfTypeReads
  exact .point reachesNatNoConfType (freshName (by decide)) (NatProofNatNoConfusion.step s
    (freshIndex reachesNatNoConfType (by decide))
    (fun h => ((by decide : natNoConfPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natNoConfReads : Reads natNoConfContext :=
  natNoConfTypeReads.point natNoConfPoint (by decide)

end VLean.TermAdmission.NatDivisionRealArithmeticBasis
