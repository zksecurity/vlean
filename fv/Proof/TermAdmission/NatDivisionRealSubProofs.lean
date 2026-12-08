/- The exported Nat.div declaration and its proof closure, admitted from
   the empty context. Only already-proved type and reduction rows are replayed. -/
import Proof.TermAdmission.NatDivisionRealOrderProofs
import Proof.TermAdmission.NatDivisionAndCasesOnReal
import Proof.TermAdmission.NatDivisionRealLeTransitive
import Proof.TermAdmission.NatDivisionRealSubtraction
import Proof.TermAdmission.NatDivisionRealEntryPoints
import Proof.TermAdmission.NatDivisionFuelReal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivisionRealSubProofs
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealComparisonPrefix (decLeProofPrior decLeProofContext reachesDecLeProof decLeProofReads)
open NatDivRealReadSupport (Reads)
open NatDivisionRealOrderProofs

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
  have := s.recf.recData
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


abbrev notSuccSelfMatchPoint := NatProof_privateInitPrelude0NatNot_succ_le_selfMatch_1_1.point 993
abbrev notSuccSelfMatchPrior := .point notSuccSelfMatchPoint :: leOfLtSuccPrior
abbrev notSuccSelfMatchContext := publishPoint leOfLtSuccContext notSuccSelfMatchPoint

theorem reachesNotSuccSelfMatch : Admits notSuccSelfMatchPrior notSuccSelfMatchContext := by
  have s : NatProof_privateInitPrelude0NatNot_succ_le_selfMatch_1_1.Reads leOfLtSuccContext := by replayReads leOfLtSuccReads
  exact .point reachesLeOfLtSucc (freshName (by decide)) (NatProof_privateInitPrelude0NatNot_succ_le_selfMatch_1_1.step s
    (freshIndex reachesLeOfLtSucc (by decide))
    (fun h => ((by decide : notSuccSelfMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem notSuccSelfMatchReads : Reads notSuccSelfMatchContext :=
  leOfLtSuccReads.point notSuccSelfMatchPoint (by decide)

abbrev notSuccSelfWorkerPoint := NatProofNatNot_succ_le_self_f.point 986
abbrev notSuccSelfWorkerPrior := .point notSuccSelfWorkerPoint :: notSuccSelfMatchPrior
abbrev notSuccSelfWorkerContext := publishPoint notSuccSelfMatchContext notSuccSelfWorkerPoint

theorem reachesNotSuccSelfWorker : Admits notSuccSelfWorkerPrior notSuccSelfWorkerContext := by
  have s : NatProofNatNot_succ_le_self_f.Reads notSuccSelfMatchContext := by replayReads notSuccSelfMatchReads
  exact .point reachesNotSuccSelfMatch (freshName (by decide)) (NatProofNatNot_succ_le_self_f.step s
    (freshIndex reachesNotSuccSelfMatch (by decide))
    (fun h => ((by decide : notSuccSelfWorkerPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem notSuccSelfWorkerReads : Reads notSuccSelfWorkerContext :=
  notSuccSelfMatchReads.point notSuccSelfWorkerPoint (by decide)

abbrev notSuccSelfPoint := NatProofNatNot_succ_le_self.point 985
abbrev notSuccSelfPrior := .point notSuccSelfPoint :: notSuccSelfWorkerPrior
abbrev notSuccSelfContext := publishPoint notSuccSelfWorkerContext notSuccSelfPoint

theorem reachesNotSuccSelf : Admits notSuccSelfPrior notSuccSelfContext := by
  have s : NatProofNatNot_succ_le_self.Reads notSuccSelfWorkerContext := by replayReads notSuccSelfWorkerReads
  exact .point reachesNotSuccSelfWorker (freshName (by decide)) (NatProofNatNot_succ_le_self.step s
    (freshIndex reachesNotSuccSelfWorker (by decide))
    (fun h => ((by decide : notSuccSelfPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem notSuccSelfReads : Reads notSuccSelfContext :=
  notSuccSelfWorkerReads.point notSuccSelfPoint (by decide)

abbrev ltIrreflPoint := NatProofNatLt_irrefl.point 984
abbrev ltIrreflPrior := .point ltIrreflPoint :: notSuccSelfPrior
abbrev ltIrreflContext := publishPoint notSuccSelfContext ltIrreflPoint

theorem reachesLtIrrefl : Admits ltIrreflPrior ltIrreflContext := by
  have s : NatProofNatLt_irrefl.Reads notSuccSelfContext := by replayReads notSuccSelfReads
  exact .point reachesNotSuccSelf (freshName (by decide)) (NatProofNatLt_irrefl.step s
    (freshIndex reachesNotSuccSelf (by decide))
    (fun h => ((by decide : ltIrreflPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem ltIrreflReads : Reads ltIrreflContext :=
  notSuccSelfReads.point ltIrreflPoint (by decide)

abbrev ltSuccOfLePoint := NatProofNatLt_succ_of_le.point 994
abbrev ltSuccOfLePrior := .point ltSuccOfLePoint :: ltIrreflPrior
abbrev ltSuccOfLeContext := publishPoint ltIrreflContext ltSuccOfLePoint

theorem reachesLtSuccOfLe : Admits ltSuccOfLePrior ltSuccOfLeContext := by
  have s : NatProofNatLt_succ_of_le.Reads ltIrreflContext := by replayReads ltIrreflReads
  exact .point reachesLtIrrefl (freshName (by decide)) (NatProofNatLt_succ_of_le.step s
    (freshIndex reachesLtIrrefl (by decide))
    (fun h => ((by decide : ltSuccOfLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem ltSuccOfLeReads : Reads ltSuccOfLeContext :=
  ltIrreflReads.point ltSuccOfLePoint (by decide)

abbrev predLePoint := NatProofNatPred_le.point 996
abbrev predLePrior := .point predLePoint :: ltSuccOfLePrior
abbrev predLeContext := publishPoint ltSuccOfLeContext predLePoint

theorem reachesPredLe : Admits predLePrior predLeContext := by
  have s : NatProofNatPred_le.Reads ltSuccOfLeContext := by replayReads ltSuccOfLeReads
  exact .point reachesLtSuccOfLe (freshName (by decide)) (NatProofNatPred_le.step s
    (freshIndex reachesLtSuccOfLe (by decide))
    (fun h => ((by decide : predLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem predLeReads : Reads predLeContext :=
  ltSuccOfLeReads.point predLePoint (by decide)

abbrev subLePoint := NatProofNatSub_le.point 995
abbrev subLePrior := .point subLePoint :: predLePrior
abbrev subLeContext := publishPoint predLeContext subLePoint

theorem reachesSubLe : Admits subLePrior subLeContext := by
  have s : NatProofNatSub_le.Reads predLeContext := by replayReads predLeReads
  exact .point reachesPredLe (freshName (by decide)) (NatProofNatSub_le.step s
    (freshIndex reachesPredLe (by decide))
    (fun h => ((by decide : subLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem subLeReads : Reads subLeContext :=
  predLeReads.point subLePoint (by decide)

abbrev succSubSuccPoint := NatProofNatSucc_sub_succ_eq_sub.point 997
abbrev succSubSuccPrior := .point succSubSuccPoint :: subLePrior
abbrev succSubSuccContext := publishPoint subLeContext succSubSuccPoint

theorem reachesSuccSubSucc : Admits succSubSuccPrior succSubSuccContext := by
  have s : NatProofNatSucc_sub_succ_eq_sub.Reads subLeContext := by replayReads subLeReads
  exact .point reachesSubLe (freshName (by decide)) (NatProofNatSucc_sub_succ_eq_sub.step s
    (freshIndex reachesSubLe (by decide))
    (fun h => ((by decide : succSubSuccPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem succSubSuccReads : Reads succSubSuccContext :=
  subLeReads.point succSubSuccPoint (by decide)

abbrev subLtMatchPoint := NatProof_privateInitPrelude0NatSub_ltMatch_1_1.point 998
abbrev subLtMatchPrior := .point subLtMatchPoint :: succSubSuccPrior
abbrev subLtMatchContext := publishPoint succSubSuccContext subLtMatchPoint

theorem reachesSubLtMatch : Admits subLtMatchPrior subLtMatchContext := by
  have s : NatProof_privateInitPrelude0NatSub_ltMatch_1_1.Reads succSubSuccContext := by replayReads succSubSuccReads
  exact .point reachesSuccSubSucc (freshName (by decide)) (NatProof_privateInitPrelude0NatSub_ltMatch_1_1.step s
    (freshIndex reachesSuccSubSucc (by decide))
    (fun h => ((by decide : subLtMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem subLtMatchReads : Reads subLtMatchContext :=
  succSubSuccReads.point subLtMatchPoint (by decide)

abbrev subLtPoint := NatProofNatSub_lt.point 983
abbrev subLtPrior := .point subLtPoint :: subLtMatchPrior
abbrev subLtContext := publishPoint subLtMatchContext subLtPoint

theorem reachesSubLt : Admits subLtPrior subLtContext := by
  have s : NatProofNatSub_lt.Reads subLtMatchContext := by replayReads subLtMatchReads
  exact .point reachesSubLtMatch (freshName (by decide)) (NatProofNatSub_lt.step s
    (freshIndex reachesSubLtMatch (by decide))
    (fun h => ((by decide : subLtPoint.name ∉ Reserved.protectedNames) h).elim))

theorem subLtReads : Reads subLtContext :=
  subLtMatchReads.point subLtPoint (by decide)

end VLean.TermAdmission.NatDivisionRealSubProofs
