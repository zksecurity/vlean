/- Replay and publish the exact exported arithmetic proofs needed by String. -/
import Proof.TermAdmission.StringRealOrder2
import Proof.TermAdmission.StringRealHistoryReads
import Proof.TermAdmission.StringReal_privateInitPrelude0OrElimMatch_1_1
import Proof.TermAdmission.StringRealOrElim
import Proof.TermAdmission.StringRealId
import Proof.TermAdmission.StringRealOrResolve_right
import Proof.TermAdmission.StringRealNatLt_of_not_le
import Proof.TermAdmission.StringRealDecidableIsTrue
import Proof.TermAdmission.StringRealNatNot_lt_zero

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
namespace VLean.TermAdmission.StringRealOrder3
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open StringRealReadSupport (Reads)
open scoped StringRealHistoryReads
open StringRealOrder2 (natlt_or_gePrior natlt_or_geContext reachesNatlt_or_ge natlt_or_geReads)

abbrev privateinitprelude0orelimmatch_1_1Point := StringReal_privateInitPrelude0OrElimMatch_1_1.point 1118
abbrev privateinitprelude0orelimmatch_1_1Prior := .point privateinitprelude0orelimmatch_1_1Point :: natlt_or_gePrior
abbrev privateinitprelude0orelimmatch_1_1Context := publishPoint natlt_or_geContext privateinitprelude0orelimmatch_1_1Point

theorem reachesPrivateinitprelude0orelimmatch_1_1 : Admits privateinitprelude0orelimmatch_1_1Prior privateinitprelude0orelimmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0OrElimMatch_1_1.Reads natlt_or_geContext := by replayHistoryReads(natlt_or_geReads, reachesNatlt_or_ge)
  exact .point reachesNatlt_or_ge (freshName (by decide)) (StringReal_privateInitPrelude0OrElimMatch_1_1.step s
    (freshIndex reachesNatlt_or_ge (by decide))
    (fun h => ((by decide : privateinitprelude0orelimmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0orelimmatch_1_1Reads : Reads privateinitprelude0orelimmatch_1_1Context :=
  natlt_or_geReads.point privateinitprelude0orelimmatch_1_1Point (by decide)

abbrev orelimPoint := StringRealOrElim.point 1119
abbrev orelimPrior := .point orelimPoint :: privateinitprelude0orelimmatch_1_1Prior
abbrev orelimContext := publishPoint privateinitprelude0orelimmatch_1_1Context orelimPoint

theorem reachesOrelim : Admits orelimPrior orelimContext := by
  have s : StringRealOrElim.Reads privateinitprelude0orelimmatch_1_1Context := by replayHistoryReads(privateinitprelude0orelimmatch_1_1Reads, reachesPrivateinitprelude0orelimmatch_1_1)
  exact .point reachesPrivateinitprelude0orelimmatch_1_1 (freshName (by decide)) (StringRealOrElim.step s
    (freshIndex reachesPrivateinitprelude0orelimmatch_1_1 (by decide))
    (fun h => ((by decide : orelimPoint.name ∉ Reserved.protectedNames) h).elim))

theorem orelimReads : Reads orelimContext :=
  privateinitprelude0orelimmatch_1_1Reads.point orelimPoint (by decide)

abbrev idPoint := StringRealId.point 1116
abbrev idPrior := .point idPoint :: orelimPrior
abbrev idContext := publishPoint orelimContext idPoint

theorem reachesId : Admits idPrior idContext := by
  have s : StringRealId.Reads orelimContext := by replayHistoryReads(orelimReads, reachesOrelim)
  exact .point reachesOrelim (freshName (by decide)) (StringRealId.step s
    (freshIndex reachesOrelim (by decide))
    (fun h => ((by decide : idPoint.name ∉ Reserved.protectedNames) h).elim))

theorem idReads : Reads idContext :=
  orelimReads.point idPoint (by decide)

abbrev orresolve_rightPoint := StringRealOrResolve_right.point 1120
abbrev orresolve_rightPrior := .point orresolve_rightPoint :: idPrior
abbrev orresolve_rightContext := publishPoint idContext orresolve_rightPoint

theorem reachesOrresolve_right : Admits orresolve_rightPrior orresolve_rightContext := by
  have s : StringRealOrResolve_right.Reads idContext := by replayHistoryReads(idReads, reachesId)
  exact .point reachesId (freshName (by decide)) (StringRealOrResolve_right.step s
    (freshIndex reachesId (by decide))
    (fun h => ((by decide : orresolve_rightPoint.name ∉ Reserved.protectedNames) h).elim))

theorem orresolve_rightReads : Reads orresolve_rightContext :=
  idReads.point orresolve_rightPoint (by decide)

abbrev natlt_of_not_lePoint := StringRealNatLt_of_not_le.point 1132
abbrev natlt_of_not_lePrior := .point natlt_of_not_lePoint :: orresolve_rightPrior
abbrev natlt_of_not_leContext := publishPoint orresolve_rightContext natlt_of_not_lePoint

theorem reachesNatlt_of_not_le : Admits natlt_of_not_lePrior natlt_of_not_leContext := by
  have s : StringRealNatLt_of_not_le.Reads orresolve_rightContext := by replayHistoryReads(orresolve_rightReads, reachesOrresolve_right)
  exact .point reachesOrresolve_right (freshName (by decide)) (StringRealNatLt_of_not_le.step s
    (freshIndex reachesOrresolve_right (by decide))
    (fun h => ((by decide : natlt_of_not_lePoint.name ∉ Reserved.protectedNames) h).elim))

theorem natlt_of_not_leReads : Reads natlt_of_not_leContext :=
  orresolve_rightReads.point natlt_of_not_lePoint (by decide)

abbrev decidableistruePoint := StringRealDecidableIsTrue.point 1109
abbrev decidableistruePrior := .point decidableistruePoint :: natlt_of_not_lePrior
abbrev decidableistrueContext := publishPoint natlt_of_not_leContext decidableistruePoint

theorem reachesDecidableistrue : Admits decidableistruePrior decidableistrueContext := by
  have s : StringRealDecidableIsTrue.Reads natlt_of_not_leContext := by replayHistoryReads(natlt_of_not_leReads, reachesNatlt_of_not_le)
  exact .point reachesNatlt_of_not_le (freshName (by decide)) (StringRealDecidableIsTrue.step s
    (freshIndex reachesNatlt_of_not_le (by decide))
    (fun h => ((by decide : decidableistruePoint.name ∉ Reserved.protectedNames) h).elim))

theorem decidableistrueReads : Reads decidableistrueContext :=
  natlt_of_not_leReads.point decidableistruePoint (by decide)

abbrev natnot_lt_zeroPoint := StringRealNatNot_lt_zero.point 1121
abbrev natnot_lt_zeroPrior := .point natnot_lt_zeroPoint :: decidableistruePrior
abbrev natnot_lt_zeroContext := publishPoint decidableistrueContext natnot_lt_zeroPoint

theorem reachesNatnot_lt_zero : Admits natnot_lt_zeroPrior natnot_lt_zeroContext := by
  have s : StringRealNatNot_lt_zero.Reads decidableistrueContext := by replayHistoryReads(decidableistrueReads, reachesDecidableistrue)
  exact .point reachesDecidableistrue (freshName (by decide)) (StringRealNatNot_lt_zero.step s
    (freshIndex reachesDecidableistrue (by decide))
    (fun h => ((by decide : natnot_lt_zeroPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natnot_lt_zeroReads : Reads natnot_lt_zeroContext :=
  decidableistrueReads.point natnot_lt_zeroPoint (by decide)

end VLean.TermAdmission.StringRealOrder3
