/- The exact dependency chain of the order decider, with no object-language
   proof proxies. Each step reads the already-published slots it needs. -/
import Proof.TermAdmission.NatDivisionRealReadSupport
import Proof.TermAdmission.NatDivisionRealLeInduction
import Proof.TermAdmission.NatDivisionRealBleWorkers
import Proof.TermAdmission.NatDivisionRealComparisons
import Proof.TermAdmission.NatDivisionLeOfBleWorker
import Proof.TermAdmission.NatDivisionDecLeReal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivRealComparisonPrefix
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealNoConfusionPrefix (noConfPrior noConfContext reachesNoConf)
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

private theorem noConfReads : Reads noConfContext := NatDivRealReadSupport.basis

abbrev succLeMatchPoint := NatProof_privateInitPrelude0NatSucc_le_succMatch_1_7.point 963
abbrev succLeMatchPrior := .point succLeMatchPoint :: noConfPrior
abbrev succLeMatchContext := publishPoint noConfContext succLeMatchPoint

theorem reachesSuccLeMatch : Admits succLeMatchPrior succLeMatchContext := by
  have s : NatProof_privateInitPrelude0NatSucc_le_succMatch_1_7.Reads noConfContext := by replayReads noConfReads
  exact .point reachesNoConf (freshName (by decide)) (NatProof_privateInitPrelude0NatSucc_le_succMatch_1_7.step s
    (freshIndex reachesNoConf (by decide))
    (fun h => ((by decide : succLeMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem succLeMatchReads : Reads succLeMatchContext :=
  noConfReads.point succLeMatchPoint (by decide)

abbrev succLePoint := NatProofNatSucc_le_succ.point 958
abbrev succLePrior := .point succLePoint :: succLeMatchPrior
abbrev succLeContext := publishPoint succLeMatchContext succLePoint

theorem reachesSuccLe : Admits succLePrior succLeContext := by
  have s : NatProofNatSucc_le_succ.Reads succLeMatchContext := by replayReads succLeMatchReads
  exact .point reachesSuccLeMatch (freshName (by decide)) (NatProofNatSucc_le_succ.step s
    (freshIndex reachesSuccLeMatch (by decide))
    (fun h => ((by decide : succLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem succLeReads : Reads succLeContext :=
  succLeMatchReads.point succLePoint (by decide)

abbrev bleOrderMatchPoint := NatProofNatLeOfBleMatch.point 969
abbrev bleOrderMatchPrior := .point bleOrderMatchPoint :: succLePrior
abbrev bleOrderMatchContext := publishPoint succLeContext bleOrderMatchPoint

theorem reachesBleOrderMatch : Admits bleOrderMatchPrior bleOrderMatchContext := by
  have s : NatProofNatLeOfBleMatch.Reads succLeContext := by replayReads succLeReads
  exact .point reachesSuccLe (freshName (by decide)) (NatProofNatLeOfBleMatch.step s
    (freshIndex reachesSuccLe (by decide))
    (fun h => ((by decide : bleOrderMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleOrderMatchReads : Reads bleOrderMatchContext :=
  succLeReads.point bleOrderMatchPoint (by decide)

abbrev bleOrderWorkerPoint := NatProofNatLeOfBleWorker.point 946
abbrev bleOrderWorkerPrior := .point bleOrderWorkerPoint :: bleOrderMatchPrior
abbrev bleOrderWorkerContext := publishPoint bleOrderMatchContext bleOrderWorkerPoint

theorem reachesBleOrderWorker : Admits bleOrderWorkerPrior bleOrderWorkerContext := by
  have s : NatProofNatLeOfBleWorker.Reads bleOrderMatchContext := by replayReads bleOrderMatchReads
  exact .point reachesBleOrderMatch (freshName (by decide)) (NatProofNatLeOfBleWorker.step s
    (freshIndex reachesBleOrderMatch (by decide))
    (fun h => ((by decide : bleOrderWorkerPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleOrderWorkerReads : Reads bleOrderWorkerContext :=
  bleOrderMatchReads.point bleOrderWorkerPoint (by decide)

abbrev leOfBlePoint := NatProofNatLe_of_ble_eq_true.point 947
abbrev leOfBlePrior := .point leOfBlePoint :: bleOrderWorkerPrior
abbrev leOfBleContext := publishPoint bleOrderWorkerContext leOfBlePoint

theorem reachesLeOfBle : Admits leOfBlePrior leOfBleContext := by
  have s : NatProofNatLe_of_ble_eq_true.Reads bleOrderWorkerContext := by replayReads bleOrderWorkerReads
  exact .point reachesBleOrderWorker (freshName (by decide)) (NatProofNatLe_of_ble_eq_true.step s
    (freshIndex reachesBleOrderWorker (by decide))
    (fun h => ((by decide : leOfBlePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem leOfBleReads : Reads leOfBleContext :=
  bleOrderWorkerReads.point leOfBlePoint (by decide)

abbrev bleSelfMatchPoint := NatProof_privateInitPrelude0NatBle_self_eq_trueMatch_1_1.point 973
abbrev bleSelfMatchPrior := .point bleSelfMatchPoint :: leOfBlePrior
abbrev bleSelfMatchContext := publishPoint leOfBleContext bleSelfMatchPoint

theorem reachesBleSelfMatch : Admits bleSelfMatchPrior bleSelfMatchContext := by
  have s : NatProof_privateInitPrelude0NatBle_self_eq_trueMatch_1_1.Reads leOfBleContext := by replayReads leOfBleReads
  exact .point reachesLeOfBle (freshName (by decide)) (NatProof_privateInitPrelude0NatBle_self_eq_trueMatch_1_1.step s
    (freshIndex reachesLeOfBle (by decide))
    (fun h => ((by decide : bleSelfMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleSelfMatchReads : Reads bleSelfMatchContext :=
  leOfBleReads.point bleSelfMatchPoint (by decide)

abbrev bleSelfWorkerPoint := NatProofNatBle_self_eq_true_f.point 972
abbrev bleSelfWorkerPrior := .point bleSelfWorkerPoint :: bleSelfMatchPrior
abbrev bleSelfWorkerContext := publishPoint bleSelfMatchContext bleSelfWorkerPoint

theorem reachesBleSelfWorker : Admits bleSelfWorkerPrior bleSelfWorkerContext := by
  have s : NatProofNatBle_self_eq_true_f.Reads bleSelfMatchContext := by replayReads bleSelfMatchReads
  exact .point reachesBleSelfMatch (freshName (by decide)) (NatProofNatBle_self_eq_true_f.step s
    (freshIndex reachesBleSelfMatch (by decide))
    (fun h => ((by decide : bleSelfWorkerPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleSelfWorkerReads : Reads bleSelfWorkerContext :=
  bleSelfMatchReads.point bleSelfWorkerPoint (by decide)

abbrev bleSelfPoint := NatProofNatBle_self_eq_true.point 971
abbrev bleSelfPrior := .point bleSelfPoint :: bleSelfWorkerPrior
abbrev bleSelfContext := publishPoint bleSelfWorkerContext bleSelfPoint

theorem reachesBleSelf : Admits bleSelfPrior bleSelfContext := by
  have s : NatProofNatBle_self_eq_true.Reads bleSelfWorkerContext := by replayReads bleSelfWorkerReads
  exact .point reachesBleSelfWorker (freshName (by decide)) (NatProofNatBle_self_eq_true.step s
    (freshIndex reachesBleSelfWorker (by decide))
    (fun h => ((by decide : bleSelfPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleSelfReads : Reads bleSelfContext :=
  bleSelfWorkerReads.point bleSelfPoint (by decide)

abbrev bleSuccMatchPoint := NatProofNatBleSuccMatch.point 976
abbrev bleSuccMatchPrior := .point bleSuccMatchPoint :: bleSelfPrior
abbrev bleSuccMatchContext := publishPoint bleSelfContext bleSuccMatchPoint

theorem reachesBleSuccMatch : Admits bleSuccMatchPrior bleSuccMatchContext := by
  have s : NatProofNatBleSuccMatch.Reads bleSelfContext := by replayReads bleSelfReads
  exact .point reachesBleSelf (freshName (by decide)) (NatProofNatBleSuccMatch.step s
    (freshIndex reachesBleSelf (by decide))
    (fun h => ((by decide : bleSuccMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleSuccMatchReads : Reads bleSuccMatchContext :=
  bleSelfReads.point bleSuccMatchPoint (by decide)

abbrev bleSuccWorkerPoint := NatProofNatBle_succ_eq_true_f.point 975
abbrev bleSuccWorkerPrior := .point bleSuccWorkerPoint :: bleSuccMatchPrior
abbrev bleSuccWorkerContext := publishPoint bleSuccMatchContext bleSuccWorkerPoint

theorem reachesBleSuccWorker : Admits bleSuccWorkerPrior bleSuccWorkerContext := by
  have s : NatProofNatBle_succ_eq_true_f.Reads bleSuccMatchContext := by replayReads bleSuccMatchReads
  exact .point reachesBleSuccMatch (freshName (by decide)) (NatProofNatBle_succ_eq_true_f.step s
    (freshIndex reachesBleSuccMatch (by decide))
    (fun h => ((by decide : bleSuccWorkerPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleSuccWorkerReads : Reads bleSuccWorkerContext :=
  bleSuccMatchReads.point bleSuccWorkerPoint (by decide)

abbrev bleSuccPoint := NatProofNatBle_succ_eq_true.point 974
abbrev bleSuccPrior := .point bleSuccPoint :: bleSuccWorkerPrior
abbrev bleSuccContext := publishPoint bleSuccWorkerContext bleSuccPoint

theorem reachesBleSucc : Admits bleSuccPrior bleSuccContext := by
  have s : NatProofNatBle_succ_eq_true.Reads bleSuccWorkerContext := by replayReads bleSuccWorkerReads
  exact .point reachesBleSuccWorker (freshName (by decide)) (NatProofNatBle_succ_eq_true.step s
    (freshIndex reachesBleSuccWorker (by decide))
    (fun h => ((by decide : bleSuccPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleSuccReads : Reads bleSuccContext :=
  bleSuccWorkerReads.point bleSuccPoint (by decide)

abbrev leBleMatchPoint := NatProof_privateInitPrelude0NatBle_eq_true_of_leMatch_1_7.point 977
abbrev leBleMatchPrior := .point leBleMatchPoint :: bleSuccPrior
abbrev leBleMatchContext := publishPoint bleSuccContext leBleMatchPoint

theorem reachesLeBleMatch : Admits leBleMatchPrior leBleMatchContext := by
  have s : NatProof_privateInitPrelude0NatBle_eq_true_of_leMatch_1_7.Reads bleSuccContext := by replayReads bleSuccReads
  exact .point reachesBleSucc (freshName (by decide)) (NatProof_privateInitPrelude0NatBle_eq_true_of_leMatch_1_7.step s
    (freshIndex reachesBleSucc (by decide))
    (fun h => ((by decide : leBleMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem leBleMatchReads : Reads leBleMatchContext :=
  bleSuccReads.point leBleMatchPoint (by decide)

abbrev bleOfLePoint := NatProofNatBle_eq_true_of_le.point 970
abbrev bleOfLePrior := .point bleOfLePoint :: leBleMatchPrior
abbrev bleOfLeContext := publishPoint leBleMatchContext bleOfLePoint

theorem reachesBleOfLe : Admits bleOfLePrior bleOfLeContext := by
  have s : NatProofNatBle_eq_true_of_le.Reads leBleMatchContext := by replayReads leBleMatchReads
  exact .point reachesLeBleMatch (freshName (by decide)) (NatProofNatBle_eq_true_of_le.step s
    (freshIndex reachesLeBleMatch (by decide))
    (fun h => ((by decide : bleOfLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem bleOfLeReads : Reads bleOfLeContext :=
  leBleMatchReads.point bleOfLePoint (by decide)

abbrev notLeOfNotBlePoint := NatProofNatNot_le_of_not_ble_eq_true.point 948
abbrev notLeOfNotBlePrior := .point notLeOfNotBlePoint :: bleOfLePrior
abbrev notLeOfNotBleContext := publishPoint bleOfLeContext notLeOfNotBlePoint

theorem reachesNotLeOfNotBle : Admits notLeOfNotBlePrior notLeOfNotBleContext := by
  have s : NatProofNatNot_le_of_not_ble_eq_true.Reads bleOfLeContext := by replayReads bleOfLeReads
  exact .point reachesBleOfLe (freshName (by decide)) (NatProofNatNot_le_of_not_ble_eq_true.step s
    (freshIndex reachesBleOfLe (by decide))
    (fun h => ((by decide : notLeOfNotBlePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem notLeOfNotBleReads : Reads notLeOfNotBleContext :=
  bleOfLeReads.point notLeOfNotBlePoint (by decide)

abbrev decLeProofPoint := NatRealDecLe.point 176
abbrev decLeProofPrior := .point decLeProofPoint :: notLeOfNotBlePrior
abbrev decLeProofContext := publishPoint notLeOfNotBleContext decLeProofPoint

theorem reachesDecLeProof : Admits decLeProofPrior decLeProofContext := by
  have s : NatRealDecLe.Reads notLeOfNotBleContext := by replayReads notLeOfNotBleReads
  exact .point reachesNotLeOfNotBle (freshName (by decide)) (NatRealDecLe.step s
    (freshIndex reachesNotLeOfNotBle (by decide))
    (fun h => ((by decide : decLeProofPoint.name ∉ Reserved.protectedNames) h).elim))

theorem decLeProofReads : Reads decLeProofContext :=
  notLeOfNotBleReads.point decLeProofPoint (by decide)

end VLean.TermAdmission.NatDivRealComparisonPrefix
