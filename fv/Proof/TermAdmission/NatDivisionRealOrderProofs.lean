/- The exported Nat.div declaration and its proof closure, admitted from
   the empty context. Only already-proved type and reduction rows are replayed. -/
import Proof.TermAdmission.NatDivisionRealArithmeticBasis
import Proof.TermAdmission.NatDivisionAndCasesOnReal
import Proof.TermAdmission.NatDivisionRealLeTransitive
import Proof.TermAdmission.NatDivisionRealSubtraction
import Proof.TermAdmission.NatDivisionRealEntryPoints
import Proof.TermAdmission.NatDivisionFuelReal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace VLean.TermAdmission.NatDivisionRealOrderProofs
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatDivRealComparisonPrefix (decLeProofPrior decLeProofContext reachesDecLeProof decLeProofReads)
open NatDivRealReadSupport (Reads)
open NatDivisionRealArithmeticBasis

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


abbrev notSuccZeroPoint := NatProofNatNot_succ_le_zero.point 990
abbrev notSuccZeroPrior := .point notSuccZeroPoint :: natNoConfPrior
abbrev notSuccZeroContext := publishPoint natNoConfContext notSuccZeroPoint

theorem reachesNotSuccZero : Admits notSuccZeroPrior notSuccZeroContext := by
  have s : NatProofNatNot_succ_le_zero.Reads natNoConfContext := by replayReads natNoConfReads
  exact .point reachesNatNoConf (freshName (by decide)) (NatProofNatNot_succ_le_zero.step s
    (freshIndex reachesNatNoConf (by decide))
    (fun h => ((by decide : notSuccZeroPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem notSuccZeroReads : Reads notSuccZeroContext :=
  natNoConfReads.point notSuccZeroPoint (by decide)

abbrev leTransMatchPoint := NatProof_privateInitPrelude0NatLe_transMatch_1_10.point 982
abbrev leTransMatchPrior := .point leTransMatchPoint :: notSuccZeroPrior
abbrev leTransMatchContext := publishPoint notSuccZeroContext leTransMatchPoint

theorem reachesLeTransMatch : Admits leTransMatchPrior leTransMatchContext := by
  have s : NatProof_privateInitPrelude0NatLe_transMatch_1_10.Reads notSuccZeroContext := by replayReads notSuccZeroReads
  exact .point reachesNotSuccZero (freshName (by decide)) (NatProof_privateInitPrelude0NatLe_transMatch_1_10.step s
    (freshIndex reachesNotSuccZero (by decide))
    (fun h => ((by decide : leTransMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem leTransMatchReads : Reads leTransMatchContext :=
  notSuccZeroReads.point leTransMatchPoint (by decide)

abbrev leTransPoint := NatProofNatLe_trans.point 981
abbrev leTransPrior := .point leTransPoint :: leTransMatchPrior
abbrev leTransContext := publishPoint leTransMatchContext leTransPoint

theorem reachesLeTrans : Admits leTransPrior leTransContext := by
  have s : NatProofNatLe_trans.Reads leTransMatchContext := by replayReads leTransMatchReads
  exact .point reachesLeTransMatch (freshName (by decide)) (NatProofNatLe_trans.step s
    (freshIndex reachesLeTransMatch (by decide))
    (fun h => ((by decide : leTransPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem leTransReads : Reads leTransContext :=
  leTransMatchReads.point leTransPoint (by decide)

abbrev ltOfLtLePoint := NatProofNatLt_of_lt_of_le.point 980
abbrev ltOfLtLePrior := .point ltOfLtLePoint :: leTransPrior
abbrev ltOfLtLeContext := publishPoint leTransContext ltOfLtLePoint

theorem reachesLtOfLtLe : Admits ltOfLtLePrior ltOfLtLeContext := by
  have s : NatProofNatLt_of_lt_of_le.Reads leTransContext := by replayReads leTransReads
  exact .point reachesLeTrans (freshName (by decide)) (NatProofNatLt_of_lt_of_le.step s
    (freshIndex reachesLeTrans (by decide))
    (fun h => ((by decide : ltOfLtLePoint.name ∉ Reserved.protectedNames) h).elim))

private theorem ltOfLtLeReads : Reads ltOfLtLeContext :=
  leTransReads.point ltOfLtLePoint (by decide)

abbrev predLePredMatchPoint := NatProof_privateInitPrelude0NatPred_le_predMatch_1_1.point 989
abbrev predLePredMatchPrior := .point predLePredMatchPoint :: ltOfLtLePrior
abbrev predLePredMatchContext := publishPoint ltOfLtLeContext predLePredMatchPoint

theorem reachesPredLePredMatch : Admits predLePredMatchPrior predLePredMatchContext := by
  have s : NatProof_privateInitPrelude0NatPred_le_predMatch_1_1.Reads ltOfLtLeContext := by replayReads ltOfLtLeReads
  exact .point reachesLtOfLtLe (freshName (by decide)) (NatProof_privateInitPrelude0NatPred_le_predMatch_1_1.step s
    (freshIndex reachesLtOfLtLe (by decide))
    (fun h => ((by decide : predLePredMatchPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem predLePredMatchReads : Reads predLePredMatchContext :=
  ltOfLtLeReads.point predLePredMatchPoint (by decide)

abbrev predLePredPoint := NatProofNatPred_le_pred.point 988
abbrev predLePredPrior := .point predLePredPoint :: predLePredMatchPrior
abbrev predLePredContext := publishPoint predLePredMatchContext predLePredPoint

theorem reachesPredLePred : Admits predLePredPrior predLePredContext := by
  have s : NatProofNatPred_le_pred.Reads predLePredMatchContext := by replayReads predLePredMatchReads
  exact .point reachesPredLePredMatch (freshName (by decide)) (NatProofNatPred_le_pred.step s
    (freshIndex reachesPredLePredMatch (by decide))
    (fun h => ((by decide : predLePredPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem predLePredReads : Reads predLePredContext :=
  predLePredMatchReads.point predLePredPoint (by decide)

abbrev leOfSuccPoint := NatProofNatLe_of_succ_le_succ.point 987
abbrev leOfSuccPrior := .point leOfSuccPoint :: predLePredPrior
abbrev leOfSuccContext := publishPoint predLePredContext leOfSuccPoint

theorem reachesLeOfSucc : Admits leOfSuccPrior leOfSuccContext := by
  have s : NatProofNatLe_of_succ_le_succ.Reads predLePredContext := by replayReads predLePredReads
  exact .point reachesPredLePred (freshName (by decide)) (NatProofNatLe_of_succ_le_succ.step s
    (freshIndex reachesPredLePred (by decide))
    (fun h => ((by decide : leOfSuccPoint.name ∉ Reserved.protectedNames) h).elim))

private theorem leOfSuccReads : Reads leOfSuccContext :=
  predLePredReads.point leOfSuccPoint (by decide)

abbrev leOfLtSuccPoint := NatProofNatLe_of_lt_succ.point 1001
abbrev leOfLtSuccPrior := .point leOfLtSuccPoint :: leOfSuccPrior
abbrev leOfLtSuccContext := publishPoint leOfSuccContext leOfLtSuccPoint

theorem reachesLeOfLtSucc : Admits leOfLtSuccPrior leOfLtSuccContext := by
  have s : NatProofNatLe_of_lt_succ.Reads leOfSuccContext := by replayReads leOfSuccReads
  exact .point reachesLeOfSucc (freshName (by decide)) (NatProofNatLe_of_lt_succ.step s
    (freshIndex reachesLeOfSucc (by decide))
    (fun h => ((by decide : leOfLtSuccPoint.name ∉ Reserved.protectedNames) h).elim))

theorem leOfLtSuccReads : Reads leOfLtSuccContext :=
  leOfSuccReads.point leOfLtSuccPoint (by decide)

end VLean.TermAdmission.NatDivisionRealOrderProofs
