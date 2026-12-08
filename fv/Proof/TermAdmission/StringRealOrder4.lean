/- Replay and publish the exact exported arithmetic proofs needed by String. -/
import Proof.TermAdmission.StringRealOrder3
import Proof.TermAdmission.StringRealHistoryReads
import Proof.TermAdmission.StringRealDecidableCasesOn
import Proof.TermAdmission.StringReal_privateInitPrelude0NatModCoreGo_ltMatch_1_1
import Proof.TermAdmission.StringRealNatModCoreGo_lt
import Proof.TermAdmission.StringReal_privateInitPrelude0NatModCore_ltMatch_1_1
import Proof.TermAdmission.StringRealNatModCore_lt

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
namespace VLean.TermAdmission.StringRealOrder4
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open StringRealReadSupport (Reads)
open scoped StringRealHistoryReads
open StringRealOrder3 (natnot_lt_zeroPrior natnot_lt_zeroContext reachesNatnot_lt_zero natnot_lt_zeroReads)

abbrev decidablecasesonPoint := StringRealDecidableCasesOn.point 1108
abbrev decidablecasesonPrior := .point decidablecasesonPoint :: natnot_lt_zeroPrior
abbrev decidablecasesonContext := publishPoint natnot_lt_zeroContext decidablecasesonPoint

theorem reachesDecidablecaseson : Admits decidablecasesonPrior decidablecasesonContext := by
  have s : StringRealDecidableCasesOn.Reads natnot_lt_zeroContext := by replayHistoryReads(natnot_lt_zeroReads, reachesNatnot_lt_zero)
  exact .point reachesNatnot_lt_zero (freshName (by decide)) (StringRealDecidableCasesOn.step s
    (freshIndex reachesNatnot_lt_zero (by decide))
    (fun h => ((by decide : decidablecasesonPoint.name ∉ Reserved.protectedNames) h).elim))

theorem decidablecasesonReads : Reads decidablecasesonContext :=
  natnot_lt_zeroReads.point decidablecasesonPoint (by decide)

abbrev privateinitprelude0natmodcorego_ltmatch_1_1Point := StringReal_privateInitPrelude0NatModCoreGo_ltMatch_1_1.point 1133
abbrev privateinitprelude0natmodcorego_ltmatch_1_1Prior := .point privateinitprelude0natmodcorego_ltmatch_1_1Point :: decidablecasesonPrior
abbrev privateinitprelude0natmodcorego_ltmatch_1_1Context := publishPoint decidablecasesonContext privateinitprelude0natmodcorego_ltmatch_1_1Point

theorem reachesPrivateinitprelude0natmodcorego_ltmatch_1_1 : Admits privateinitprelude0natmodcorego_ltmatch_1_1Prior privateinitprelude0natmodcorego_ltmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatModCoreGo_ltMatch_1_1.Reads decidablecasesonContext := by replayHistoryReads(decidablecasesonReads, reachesDecidablecaseson)
  exact .point reachesDecidablecaseson (freshName (by decide)) (StringReal_privateInitPrelude0NatModCoreGo_ltMatch_1_1.step s
    (freshIndex reachesDecidablecaseson (by decide))
    (fun h => ((by decide : privateinitprelude0natmodcorego_ltmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natmodcorego_ltmatch_1_1Reads : Reads privateinitprelude0natmodcorego_ltmatch_1_1Context :=
  decidablecasesonReads.point privateinitprelude0natmodcorego_ltmatch_1_1Point (by decide)

abbrev natmodcorego_ltPoint := StringRealNatModCoreGo_lt.point 1135
abbrev natmodcorego_ltPrior := .point natmodcorego_ltPoint :: privateinitprelude0natmodcorego_ltmatch_1_1Prior
abbrev natmodcorego_ltContext := publishPoint privateinitprelude0natmodcorego_ltmatch_1_1Context natmodcorego_ltPoint

theorem reachesNatmodcorego_lt : Admits natmodcorego_ltPrior natmodcorego_ltContext := by
  have s : StringRealNatModCoreGo_lt.Reads privateinitprelude0natmodcorego_ltmatch_1_1Context := by replayHistoryReads(privateinitprelude0natmodcorego_ltmatch_1_1Reads, reachesPrivateinitprelude0natmodcorego_ltmatch_1_1)
  exact .point reachesPrivateinitprelude0natmodcorego_ltmatch_1_1 (freshName (by decide)) (StringRealNatModCoreGo_lt.step s
    (freshIndex reachesPrivateinitprelude0natmodcorego_ltmatch_1_1 (by decide))
    (fun h => ((by decide : natmodcorego_ltPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natmodcorego_ltReads : Reads natmodcorego_ltContext :=
  privateinitprelude0natmodcorego_ltmatch_1_1Reads.point natmodcorego_ltPoint (by decide)

abbrev privateinitprelude0natmodcore_ltmatch_1_1Point := StringReal_privateInitPrelude0NatModCore_ltMatch_1_1.point 1134
abbrev privateinitprelude0natmodcore_ltmatch_1_1Prior := .point privateinitprelude0natmodcore_ltmatch_1_1Point :: natmodcorego_ltPrior
abbrev privateinitprelude0natmodcore_ltmatch_1_1Context := publishPoint natmodcorego_ltContext privateinitprelude0natmodcore_ltmatch_1_1Point

theorem reachesPrivateinitprelude0natmodcore_ltmatch_1_1 : Admits privateinitprelude0natmodcore_ltmatch_1_1Prior privateinitprelude0natmodcore_ltmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatModCore_ltMatch_1_1.Reads natmodcorego_ltContext := by replayHistoryReads(natmodcorego_ltReads, reachesNatmodcorego_lt)
  exact .point reachesNatmodcorego_lt (freshName (by decide)) (StringReal_privateInitPrelude0NatModCore_ltMatch_1_1.step s
    (freshIndex reachesNatmodcorego_lt (by decide))
    (fun h => ((by decide : privateinitprelude0natmodcore_ltmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natmodcore_ltmatch_1_1Reads : Reads privateinitprelude0natmodcore_ltmatch_1_1Context :=
  natmodcorego_ltReads.point privateinitprelude0natmodcore_ltmatch_1_1Point (by decide)

abbrev natmodcore_ltPoint := StringRealNatModCore_lt.point 1137
abbrev natmodcore_ltPrior := .point natmodcore_ltPoint :: privateinitprelude0natmodcore_ltmatch_1_1Prior
abbrev natmodcore_ltContext := publishPoint privateinitprelude0natmodcore_ltmatch_1_1Context natmodcore_ltPoint

theorem reachesNatmodcore_lt : Admits natmodcore_ltPrior natmodcore_ltContext := by
  have s : StringRealNatModCore_lt.Reads privateinitprelude0natmodcore_ltmatch_1_1Context := by replayHistoryReads(privateinitprelude0natmodcore_ltmatch_1_1Reads, reachesPrivateinitprelude0natmodcore_ltmatch_1_1)
  exact .point reachesPrivateinitprelude0natmodcore_ltmatch_1_1 (freshName (by decide)) (StringRealNatModCore_lt.step s
    (freshIndex reachesPrivateinitprelude0natmodcore_ltmatch_1_1 (by decide))
    (fun h => ((by decide : natmodcore_ltPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natmodcore_ltReads : Reads natmodcore_ltContext :=
  privateinitprelude0natmodcore_ltmatch_1_1Reads.point natmodcore_ltPoint (by decide)

end VLean.TermAdmission.StringRealOrder4
