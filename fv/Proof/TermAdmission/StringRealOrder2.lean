/- Replay and publish the exact exported arithmetic proofs needed by String. -/
import Proof.TermAdmission.StringRealOrder1
import Proof.TermAdmission.StringRealHistoryReads
import Proof.TermAdmission.StringRealNatLe_succ_of_le
import Proof.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_1
import Proof.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_3
import Proof.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_5
import Proof.TermAdmission.StringRealNatLt_or_ge_f
import Proof.TermAdmission.StringRealNatLt_or_ge

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
namespace VLean.TermAdmission.StringRealOrder2
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open StringRealReadSupport (Reads)
open scoped StringRealHistoryReads
open StringRealOrder1 (nateq_or_lt_of_lePrior nateq_or_lt_of_leContext reachesNateq_or_lt_of_le nateq_or_lt_of_leReads)

abbrev natle_succ_of_lePoint := StringRealNatLe_succ_of_le.point 1129
abbrev natle_succ_of_lePrior := .point natle_succ_of_lePoint :: nateq_or_lt_of_lePrior
abbrev natle_succ_of_leContext := publishPoint nateq_or_lt_of_leContext natle_succ_of_lePoint

theorem reachesNatle_succ_of_le : Admits natle_succ_of_lePrior natle_succ_of_leContext := by
  have s : StringRealNatLe_succ_of_le.Reads nateq_or_lt_of_leContext := by replayHistoryReads(nateq_or_lt_of_leReads, reachesNateq_or_lt_of_le)
  exact .point reachesNateq_or_lt_of_le (freshName (by decide)) (StringRealNatLe_succ_of_le.step s
    (freshIndex reachesNateq_or_lt_of_le (by decide))
    (fun h => ((by decide : natle_succ_of_lePoint.name ∉ Reserved.protectedNames) h).elim))

theorem natle_succ_of_leReads : Reads natle_succ_of_leContext :=
  nateq_or_lt_of_leReads.point natle_succ_of_lePoint (by decide)

abbrev privateinitprelude0natlt_or_gematch_1_1Point := StringReal_privateInitPrelude0NatLt_or_geMatch_1_1.point 1122
abbrev privateinitprelude0natlt_or_gematch_1_1Prior := .point privateinitprelude0natlt_or_gematch_1_1Point :: natle_succ_of_lePrior
abbrev privateinitprelude0natlt_or_gematch_1_1Context := publishPoint natle_succ_of_leContext privateinitprelude0natlt_or_gematch_1_1Point

theorem reachesPrivateinitprelude0natlt_or_gematch_1_1 : Admits privateinitprelude0natlt_or_gematch_1_1Prior privateinitprelude0natlt_or_gematch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatLt_or_geMatch_1_1.Reads natle_succ_of_leContext := by replayHistoryReads(natle_succ_of_leReads, reachesNatle_succ_of_le)
  exact .point reachesNatle_succ_of_le (freshName (by decide)) (StringReal_privateInitPrelude0NatLt_or_geMatch_1_1.step s
    (freshIndex reachesNatle_succ_of_le (by decide))
    (fun h => ((by decide : privateinitprelude0natlt_or_gematch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natlt_or_gematch_1_1Reads : Reads privateinitprelude0natlt_or_gematch_1_1Context :=
  natle_succ_of_leReads.point privateinitprelude0natlt_or_gematch_1_1Point (by decide)

abbrev privateinitprelude0natlt_or_gematch_1_3Point := StringReal_privateInitPrelude0NatLt_or_geMatch_1_3.point 1123
abbrev privateinitprelude0natlt_or_gematch_1_3Prior := .point privateinitprelude0natlt_or_gematch_1_3Point :: privateinitprelude0natlt_or_gematch_1_1Prior
abbrev privateinitprelude0natlt_or_gematch_1_3Context := publishPoint privateinitprelude0natlt_or_gematch_1_1Context privateinitprelude0natlt_or_gematch_1_3Point

theorem reachesPrivateinitprelude0natlt_or_gematch_1_3 : Admits privateinitprelude0natlt_or_gematch_1_3Prior privateinitprelude0natlt_or_gematch_1_3Context := by
  have s : StringReal_privateInitPrelude0NatLt_or_geMatch_1_3.Reads privateinitprelude0natlt_or_gematch_1_1Context := by replayHistoryReads(privateinitprelude0natlt_or_gematch_1_1Reads, reachesPrivateinitprelude0natlt_or_gematch_1_1)
  exact .point reachesPrivateinitprelude0natlt_or_gematch_1_1 (freshName (by decide)) (StringReal_privateInitPrelude0NatLt_or_geMatch_1_3.step s
    (freshIndex reachesPrivateinitprelude0natlt_or_gematch_1_1 (by decide))
    (fun h => ((by decide : privateinitprelude0natlt_or_gematch_1_3Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natlt_or_gematch_1_3Reads : Reads privateinitprelude0natlt_or_gematch_1_3Context :=
  privateinitprelude0natlt_or_gematch_1_1Reads.point privateinitprelude0natlt_or_gematch_1_3Point (by decide)

abbrev privateinitprelude0natlt_or_gematch_1_5Point := StringReal_privateInitPrelude0NatLt_or_geMatch_1_5.point 1124
abbrev privateinitprelude0natlt_or_gematch_1_5Prior := .point privateinitprelude0natlt_or_gematch_1_5Point :: privateinitprelude0natlt_or_gematch_1_3Prior
abbrev privateinitprelude0natlt_or_gematch_1_5Context := publishPoint privateinitprelude0natlt_or_gematch_1_3Context privateinitprelude0natlt_or_gematch_1_5Point

theorem reachesPrivateinitprelude0natlt_or_gematch_1_5 : Admits privateinitprelude0natlt_or_gematch_1_5Prior privateinitprelude0natlt_or_gematch_1_5Context := by
  have s : StringReal_privateInitPrelude0NatLt_or_geMatch_1_5.Reads privateinitprelude0natlt_or_gematch_1_3Context := by replayHistoryReads(privateinitprelude0natlt_or_gematch_1_3Reads, reachesPrivateinitprelude0natlt_or_gematch_1_3)
  exact .point reachesPrivateinitprelude0natlt_or_gematch_1_3 (freshName (by decide)) (StringReal_privateInitPrelude0NatLt_or_geMatch_1_5.step s
    (freshIndex reachesPrivateinitprelude0natlt_or_gematch_1_3 (by decide))
    (fun h => ((by decide : privateinitprelude0natlt_or_gematch_1_5Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natlt_or_gematch_1_5Reads : Reads privateinitprelude0natlt_or_gematch_1_5Context :=
  privateinitprelude0natlt_or_gematch_1_3Reads.point privateinitprelude0natlt_or_gematch_1_5Point (by decide)

abbrev natlt_or_ge_fPoint := StringRealNatLt_or_ge_f.point 1130
abbrev natlt_or_ge_fPrior := .point natlt_or_ge_fPoint :: privateinitprelude0natlt_or_gematch_1_5Prior
abbrev natlt_or_ge_fContext := publishPoint privateinitprelude0natlt_or_gematch_1_5Context natlt_or_ge_fPoint

theorem reachesNatlt_or_ge_f : Admits natlt_or_ge_fPrior natlt_or_ge_fContext := by
  have s : StringRealNatLt_or_ge_f.Reads privateinitprelude0natlt_or_gematch_1_5Context := by replayHistoryReads(privateinitprelude0natlt_or_gematch_1_5Reads, reachesPrivateinitprelude0natlt_or_gematch_1_5)
  exact .point reachesPrivateinitprelude0natlt_or_gematch_1_5 (freshName (by decide)) (StringRealNatLt_or_ge_f.step s
    (freshIndex reachesPrivateinitprelude0natlt_or_gematch_1_5 (by decide))
    (fun h => ((by decide : natlt_or_ge_fPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natlt_or_ge_fReads : Reads natlt_or_ge_fContext :=
  privateinitprelude0natlt_or_gematch_1_5Reads.point natlt_or_ge_fPoint (by decide)

abbrev natlt_or_gePoint := StringRealNatLt_or_ge.point 1131
abbrev natlt_or_gePrior := .point natlt_or_gePoint :: natlt_or_ge_fPrior
abbrev natlt_or_geContext := publishPoint natlt_or_ge_fContext natlt_or_gePoint

theorem reachesNatlt_or_ge : Admits natlt_or_gePrior natlt_or_geContext := by
  have s : StringRealNatLt_or_ge.Reads natlt_or_ge_fContext := by replayHistoryReads(natlt_or_ge_fReads, reachesNatlt_or_ge_f)
  exact .point reachesNatlt_or_ge_f (freshName (by decide)) (StringRealNatLt_or_ge.step s
    (freshIndex reachesNatlt_or_ge_f (by decide))
    (fun h => ((by decide : natlt_or_gePoint.name ∉ Reserved.protectedNames) h).elim))

theorem natlt_or_geReads : Reads natlt_or_geContext :=
  natlt_or_ge_fReads.point natlt_or_gePoint (by decide)

end VLean.TermAdmission.StringRealOrder2
