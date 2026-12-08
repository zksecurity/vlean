/- Replay and publish the exact exported arithmetic proofs needed by String. -/
import Proof.TermAdmission.StringRealOrder4
import Proof.TermAdmission.StringRealHistoryReads
import Proof.TermAdmission.StringRealNatZero_lt_succ
import Proof.TermAdmission.StringReal_privateInitPrelude0NatMod_ltMatch_1_1
import Proof.TermAdmission.StringReal_privateInitPrelude0NatMod_ltMatch_1_3
import Proof.TermAdmission.StringRealNatMod_lt

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
namespace VLean.TermAdmission.StringRealOrder5
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open StringRealReadSupport (Reads)
open scoped StringRealHistoryReads
open StringRealOrder4 (natmodcore_ltPrior natmodcore_ltContext reachesNatmodcore_lt natmodcore_ltReads)

abbrev natzero_lt_succPoint := StringRealNatZero_lt_succ.point 1100
abbrev natzero_lt_succPrior := .point natzero_lt_succPoint :: natmodcore_ltPrior
abbrev natzero_lt_succContext := publishPoint natmodcore_ltContext natzero_lt_succPoint

theorem reachesNatzero_lt_succ : Admits natzero_lt_succPrior natzero_lt_succContext := by
  have s : StringRealNatZero_lt_succ.Reads natmodcore_ltContext := by replayHistoryReads(natmodcore_ltReads, reachesNatmodcore_lt)
  exact .point reachesNatmodcore_lt (freshName (by decide)) (StringRealNatZero_lt_succ.step s
    (freshIndex reachesNatmodcore_lt (by decide))
    (fun h => ((by decide : natzero_lt_succPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natzero_lt_succReads : Reads natzero_lt_succContext :=
  natmodcore_ltReads.point natzero_lt_succPoint (by decide)

abbrev privateinitprelude0natmod_ltmatch_1_1Point := StringReal_privateInitPrelude0NatMod_ltMatch_1_1.point 1136
abbrev privateinitprelude0natmod_ltmatch_1_1Prior := .point privateinitprelude0natmod_ltmatch_1_1Point :: natzero_lt_succPrior
abbrev privateinitprelude0natmod_ltmatch_1_1Context := publishPoint natzero_lt_succContext privateinitprelude0natmod_ltmatch_1_1Point

theorem reachesPrivateinitprelude0natmod_ltmatch_1_1 : Admits privateinitprelude0natmod_ltmatch_1_1Prior privateinitprelude0natmod_ltmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatMod_ltMatch_1_1.Reads natzero_lt_succContext := by replayHistoryReads(natzero_lt_succReads, reachesNatzero_lt_succ)
  exact .point reachesNatzero_lt_succ (freshName (by decide)) (StringReal_privateInitPrelude0NatMod_ltMatch_1_1.step s
    (freshIndex reachesNatzero_lt_succ (by decide))
    (fun h => ((by decide : privateinitprelude0natmod_ltmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natmod_ltmatch_1_1Reads : Reads privateinitprelude0natmod_ltmatch_1_1Context :=
  natzero_lt_succReads.point privateinitprelude0natmod_ltmatch_1_1Point (by decide)

abbrev privateinitprelude0natmod_ltmatch_1_3Point := StringReal_privateInitPrelude0NatMod_ltMatch_1_3.point 1139
abbrev privateinitprelude0natmod_ltmatch_1_3Prior := .point privateinitprelude0natmod_ltmatch_1_3Point :: privateinitprelude0natmod_ltmatch_1_1Prior
abbrev privateinitprelude0natmod_ltmatch_1_3Context := publishPoint privateinitprelude0natmod_ltmatch_1_1Context privateinitprelude0natmod_ltmatch_1_3Point

theorem reachesPrivateinitprelude0natmod_ltmatch_1_3 : Admits privateinitprelude0natmod_ltmatch_1_3Prior privateinitprelude0natmod_ltmatch_1_3Context := by
  have s : StringReal_privateInitPrelude0NatMod_ltMatch_1_3.Reads privateinitprelude0natmod_ltmatch_1_1Context := by replayHistoryReads(privateinitprelude0natmod_ltmatch_1_1Reads, reachesPrivateinitprelude0natmod_ltmatch_1_1)
  exact .point reachesPrivateinitprelude0natmod_ltmatch_1_1 (freshName (by decide)) (StringReal_privateInitPrelude0NatMod_ltMatch_1_3.step s
    (freshIndex reachesPrivateinitprelude0natmod_ltmatch_1_1 (by decide))
    (fun h => ((by decide : privateinitprelude0natmod_ltmatch_1_3Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natmod_ltmatch_1_3Reads : Reads privateinitprelude0natmod_ltmatch_1_3Context :=
  privateinitprelude0natmod_ltmatch_1_1Reads.point privateinitprelude0natmod_ltmatch_1_3Point (by decide)

abbrev natmod_ltPoint := StringRealNatMod_lt.point 374
abbrev natmod_ltPrior := .point natmod_ltPoint :: privateinitprelude0natmod_ltmatch_1_3Prior
abbrev natmod_ltContext := publishPoint privateinitprelude0natmod_ltmatch_1_3Context natmod_ltPoint

theorem reachesNatmod_lt : Admits natmod_ltPrior natmod_ltContext := by
  have s : StringRealNatMod_lt.Reads privateinitprelude0natmod_ltmatch_1_3Context := by replayHistoryReads(privateinitprelude0natmod_ltmatch_1_3Reads, reachesPrivateinitprelude0natmod_ltmatch_1_3)
  exact .point reachesPrivateinitprelude0natmod_ltmatch_1_3 (freshName (by decide)) (StringRealNatMod_lt.step s
    (freshIndex reachesPrivateinitprelude0natmod_ltmatch_1_3 (by decide))
    (fun h => ((by decide : natmod_ltPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natmod_ltReads : Reads natmod_ltContext :=
  privateinitprelude0natmod_ltmatch_1_3Reads.point natmod_ltPoint (by decide)

end VLean.TermAdmission.StringRealOrder5
