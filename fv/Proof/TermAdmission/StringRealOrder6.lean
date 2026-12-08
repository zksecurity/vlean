/- Replay and publish the exact exported arithmetic proofs needed by String. -/
import Proof.TermAdmission.StringRealOrder5
import Proof.TermAdmission.StringRealHistoryReads
import Proof.TermAdmission.StringReal_privateInitPrelude0NatAdd_pos_rightMatch_1_1
import Proof.TermAdmission.StringRealNatAdd_pos_right
import Proof.TermAdmission.StringReal_privateInitPrelude0NatMul_posMatch_1_1
import Proof.TermAdmission.StringRealNatMul_pos
import Proof.TermAdmission.StringReal_privateInitPrelude0NatPow_posMatch_1_1
import Proof.TermAdmission.StringRealNatPow_pos_f
import Proof.TermAdmission.StringRealNatPow_pos
import Proof.TermAdmission.StringRealBitVecOfNat_proof_1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
namespace VLean.TermAdmission.StringRealOrder6
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open StringRealReadSupport (Reads)
open scoped StringRealHistoryReads
open StringRealOrder5 (natmod_ltPrior natmod_ltContext reachesNatmod_lt natmod_ltReads)

abbrev privateinitprelude0natadd_pos_rightmatch_1_1Point := StringReal_privateInitPrelude0NatAdd_pos_rightMatch_1_1.point 1101
abbrev privateinitprelude0natadd_pos_rightmatch_1_1Prior := .point privateinitprelude0natadd_pos_rightmatch_1_1Point :: natmod_ltPrior
abbrev privateinitprelude0natadd_pos_rightmatch_1_1Context := publishPoint natmod_ltContext privateinitprelude0natadd_pos_rightmatch_1_1Point

theorem reachesPrivateinitprelude0natadd_pos_rightmatch_1_1 : Admits privateinitprelude0natadd_pos_rightmatch_1_1Prior privateinitprelude0natadd_pos_rightmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatAdd_pos_rightMatch_1_1.Reads natmod_ltContext := by replayHistoryReads(natmod_ltReads, reachesNatmod_lt)
  exact .point reachesNatmod_lt (freshName (by decide)) (StringReal_privateInitPrelude0NatAdd_pos_rightMatch_1_1.step s
    (freshIndex reachesNatmod_lt (by decide))
    (fun h => ((by decide : privateinitprelude0natadd_pos_rightmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natadd_pos_rightmatch_1_1Reads : Reads privateinitprelude0natadd_pos_rightmatch_1_1Context :=
  natmod_ltReads.point privateinitprelude0natadd_pos_rightmatch_1_1Point (by decide)

abbrev natadd_pos_rightPoint := StringRealNatAdd_pos_right.point 1102
abbrev natadd_pos_rightPrior := .point natadd_pos_rightPoint :: privateinitprelude0natadd_pos_rightmatch_1_1Prior
abbrev natadd_pos_rightContext := publishPoint privateinitprelude0natadd_pos_rightmatch_1_1Context natadd_pos_rightPoint

theorem reachesNatadd_pos_right : Admits natadd_pos_rightPrior natadd_pos_rightContext := by
  have s : StringRealNatAdd_pos_right.Reads privateinitprelude0natadd_pos_rightmatch_1_1Context := by replayHistoryReads(privateinitprelude0natadd_pos_rightmatch_1_1Reads, reachesPrivateinitprelude0natadd_pos_rightmatch_1_1)
  exact .point reachesPrivateinitprelude0natadd_pos_rightmatch_1_1 (freshName (by decide)) (StringRealNatAdd_pos_right.step s
    (freshIndex reachesPrivateinitprelude0natadd_pos_rightmatch_1_1 (by decide))
    (fun h => ((by decide : natadd_pos_rightPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natadd_pos_rightReads : Reads natadd_pos_rightContext :=
  privateinitprelude0natadd_pos_rightmatch_1_1Reads.point natadd_pos_rightPoint (by decide)

abbrev privateinitprelude0natmul_posmatch_1_1Point := StringReal_privateInitPrelude0NatMul_posMatch_1_1.point 1103
abbrev privateinitprelude0natmul_posmatch_1_1Prior := .point privateinitprelude0natmul_posmatch_1_1Point :: natadd_pos_rightPrior
abbrev privateinitprelude0natmul_posmatch_1_1Context := publishPoint natadd_pos_rightContext privateinitprelude0natmul_posmatch_1_1Point

theorem reachesPrivateinitprelude0natmul_posmatch_1_1 : Admits privateinitprelude0natmul_posmatch_1_1Prior privateinitprelude0natmul_posmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatMul_posMatch_1_1.Reads natadd_pos_rightContext := by replayHistoryReads(natadd_pos_rightReads, reachesNatadd_pos_right)
  exact .point reachesNatadd_pos_right (freshName (by decide)) (StringReal_privateInitPrelude0NatMul_posMatch_1_1.step s
    (freshIndex reachesNatadd_pos_right (by decide))
    (fun h => ((by decide : privateinitprelude0natmul_posmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natmul_posmatch_1_1Reads : Reads privateinitprelude0natmul_posmatch_1_1Context :=
  natadd_pos_rightReads.point privateinitprelude0natmul_posmatch_1_1Point (by decide)

abbrev natmul_posPoint := StringRealNatMul_pos.point 1104
abbrev natmul_posPrior := .point natmul_posPoint :: privateinitprelude0natmul_posmatch_1_1Prior
abbrev natmul_posContext := publishPoint privateinitprelude0natmul_posmatch_1_1Context natmul_posPoint

theorem reachesNatmul_pos : Admits natmul_posPrior natmul_posContext := by
  have s : StringRealNatMul_pos.Reads privateinitprelude0natmul_posmatch_1_1Context := by replayHistoryReads(privateinitprelude0natmul_posmatch_1_1Reads, reachesPrivateinitprelude0natmul_posmatch_1_1)
  exact .point reachesPrivateinitprelude0natmul_posmatch_1_1 (freshName (by decide)) (StringRealNatMul_pos.step s
    (freshIndex reachesPrivateinitprelude0natmul_posmatch_1_1 (by decide))
    (fun h => ((by decide : natmul_posPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natmul_posReads : Reads natmul_posContext :=
  privateinitprelude0natmul_posmatch_1_1Reads.point natmul_posPoint (by decide)

abbrev privateinitprelude0natpow_posmatch_1_1Point := StringReal_privateInitPrelude0NatPow_posMatch_1_1.point 1105
abbrev privateinitprelude0natpow_posmatch_1_1Prior := .point privateinitprelude0natpow_posmatch_1_1Point :: natmul_posPrior
abbrev privateinitprelude0natpow_posmatch_1_1Context := publishPoint natmul_posContext privateinitprelude0natpow_posmatch_1_1Point

theorem reachesPrivateinitprelude0natpow_posmatch_1_1 : Admits privateinitprelude0natpow_posmatch_1_1Prior privateinitprelude0natpow_posmatch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatPow_posMatch_1_1.Reads natmul_posContext := by replayHistoryReads(natmul_posReads, reachesNatmul_pos)
  exact .point reachesNatmul_pos (freshName (by decide)) (StringReal_privateInitPrelude0NatPow_posMatch_1_1.step s
    (freshIndex reachesNatmul_pos (by decide))
    (fun h => ((by decide : privateinitprelude0natpow_posmatch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0natpow_posmatch_1_1Reads : Reads privateinitprelude0natpow_posmatch_1_1Context :=
  natmul_posReads.point privateinitprelude0natpow_posmatch_1_1Point (by decide)

abbrev natpow_pos_fPoint := StringRealNatPow_pos_f.point 1106
abbrev natpow_pos_fPrior := .point natpow_pos_fPoint :: privateinitprelude0natpow_posmatch_1_1Prior
abbrev natpow_pos_fContext := publishPoint privateinitprelude0natpow_posmatch_1_1Context natpow_pos_fPoint

theorem reachesNatpow_pos_f : Admits natpow_pos_fPrior natpow_pos_fContext := by
  have s : StringRealNatPow_pos_f.Reads privateinitprelude0natpow_posmatch_1_1Context := by replayHistoryReads(privateinitprelude0natpow_posmatch_1_1Reads, reachesPrivateinitprelude0natpow_posmatch_1_1)
  exact .point reachesPrivateinitprelude0natpow_posmatch_1_1 (freshName (by decide)) (StringRealNatPow_pos_f.step s
    (freshIndex reachesPrivateinitprelude0natpow_posmatch_1_1 (by decide))
    (fun h => ((by decide : natpow_pos_fPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natpow_pos_fReads : Reads natpow_pos_fContext :=
  privateinitprelude0natpow_posmatch_1_1Reads.point natpow_pos_fPoint (by decide)

abbrev natpow_posPoint := StringRealNatPow_pos.point 1107
abbrev natpow_posPrior := .point natpow_posPoint :: natpow_pos_fPrior
abbrev natpow_posContext := publishPoint natpow_pos_fContext natpow_posPoint

theorem reachesNatpow_pos : Admits natpow_posPrior natpow_posContext := by
  have s : StringRealNatPow_pos.Reads natpow_pos_fContext := by replayHistoryReads(natpow_pos_fReads, reachesNatpow_pos_f)
  exact .point reachesNatpow_pos_f (freshName (by decide)) (StringRealNatPow_pos.step s
    (freshIndex reachesNatpow_pos_f (by decide))
    (fun h => ((by decide : natpow_posPoint.name ∉ Reserved.protectedNames) h).elim))

theorem natpow_posReads : Reads natpow_posContext :=
  natpow_pos_fReads.point natpow_posPoint (by decide)

abbrev bitvecofnat_proof_1Point := StringRealBitVecOfNat_proof_1.point 377
abbrev bitvecofnat_proof_1Prior := .point bitvecofnat_proof_1Point :: natpow_posPrior
abbrev bitvecofnat_proof_1Context := publishPoint natpow_posContext bitvecofnat_proof_1Point

theorem reachesBitvecofnat_proof_1 : Admits bitvecofnat_proof_1Prior bitvecofnat_proof_1Context := by
  have s : StringRealBitVecOfNat_proof_1.Reads natpow_posContext := by replayHistoryReads(natpow_posReads, reachesNatpow_pos)
  exact .point reachesNatpow_pos (freshName (by decide)) (StringRealBitVecOfNat_proof_1.step s
    (freshIndex reachesNatpow_pos (by decide))
    (fun h => ((by decide : bitvecofnat_proof_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem bitvecofnat_proof_1Reads : Reads bitvecofnat_proof_1Context :=
  natpow_posReads.point bitvecofnat_proof_1Point (by decide)

end VLean.TermAdmission.StringRealOrder6
