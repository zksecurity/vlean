/- Replay and publish the exact exported arithmetic proofs needed by String. -/
import Proof.TermAdmission.StringRealMulClasses
import Proof.TermAdmission.StringRealHistoryReads
import Proof.TermAdmission.StringRealDecidableIsFalse
import Proof.TermAdmission.StringRealGEGe
import Proof.TermAdmission.StringRealOrCasesOn
import Proof.TermAdmission.StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_1
import Proof.TermAdmission.StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_3
import Proof.TermAdmission.StringRealNatEq_or_lt_of_le_f
import Proof.TermAdmission.StringRealNatEq_or_lt_of_le

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
namespace VLean.TermAdmission.StringRealOrder1
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open StringRealReadSupport (Reads)
open scoped StringRealHistoryReads
open StringRealMulClasses (hmulInstPrior hmulInstContext reachesHMulInst)

private theorem hmulInstReads : Reads hmulInstContext := StringRealReadSupport.basis

abbrev decidableisfalsePoint := StringRealDecidableIsFalse.point 1110
abbrev decidableisfalsePrior := .point decidableisfalsePoint :: hmulInstPrior
abbrev decidableisfalseContext := publishPoint hmulInstContext decidableisfalsePoint

theorem reachesDecidableisfalse : Admits decidableisfalsePrior decidableisfalseContext := by
  have s : StringRealDecidableIsFalse.Reads hmulInstContext := by replayHistoryReads(hmulInstReads, reachesHMulInst)
  exact .point reachesHMulInst (freshName (by decide)) (StringRealDecidableIsFalse.step s
    (freshIndex reachesHMulInst (by decide))
    (fun h => ((by decide : decidableisfalsePoint.name ∉ Reserved.protectedNames) h).elim))

theorem decidableisfalseReads : Reads decidableisfalseContext :=
  hmulInstReads.point decidableisfalsePoint (by decide)

abbrev gegePoint := StringRealGEGe.point 1117
abbrev gegePrior := .point gegePoint :: decidableisfalsePrior
abbrev gegeContext := publishPoint decidableisfalseContext gegePoint

theorem reachesGege : Admits gegePrior gegeContext := by
  have s : StringRealGEGe.Reads decidableisfalseContext := by replayHistoryReads(decidableisfalseReads, reachesDecidableisfalse)
  exact .point reachesDecidableisfalse (freshName (by decide)) (StringRealGEGe.step s
    (freshIndex reachesDecidableisfalse (by decide))
    (fun h => ((by decide : gegePoint.name ∉ Reserved.protectedNames) h).elim))

theorem gegeReads : Reads gegeContext :=
  decidableisfalseReads.point gegePoint (by decide)

abbrev orcasesonPoint := StringRealOrCasesOn.point 1115
abbrev orcasesonPrior := .point orcasesonPoint :: gegePrior
abbrev orcasesonContext := publishPoint gegeContext orcasesonPoint

theorem reachesOrcaseson : Admits orcasesonPrior orcasesonContext := by
  have s : StringRealOrCasesOn.Reads gegeContext := by replayHistoryReads(gegeReads, reachesGege)
  exact .point reachesGege (freshName (by decide)) (StringRealOrCasesOn.step s
    (freshIndex reachesGege (by decide))
    (fun h => ((by decide : orcasesonPoint.name ∉ Reserved.protectedNames) h).elim))

theorem orcasesonReads : Reads orcasesonContext :=
  gegeReads.point orcasesonPoint (by decide)

abbrev privateinitprelude0nateq_or_lt_of_lematch_1_1Point := StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_1.point 1125
abbrev privateinitprelude0nateq_or_lt_of_lematch_1_1Prior := .point privateinitprelude0nateq_or_lt_of_lematch_1_1Point :: orcasesonPrior
abbrev privateinitprelude0nateq_or_lt_of_lematch_1_1Context := publishPoint orcasesonContext privateinitprelude0nateq_or_lt_of_lematch_1_1Point

theorem reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_1 : Admits privateinitprelude0nateq_or_lt_of_lematch_1_1Prior privateinitprelude0nateq_or_lt_of_lematch_1_1Context := by
  have s : StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_1.Reads orcasesonContext := by replayHistoryReads(orcasesonReads, reachesOrcaseson)
  exact .point reachesOrcaseson (freshName (by decide)) (StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_1.step s
    (freshIndex reachesOrcaseson (by decide))
    (fun h => ((by decide : privateinitprelude0nateq_or_lt_of_lematch_1_1Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0nateq_or_lt_of_lematch_1_1Reads : Reads privateinitprelude0nateq_or_lt_of_lematch_1_1Context :=
  orcasesonReads.point privateinitprelude0nateq_or_lt_of_lematch_1_1Point (by decide)

abbrev privateinitprelude0nateq_or_lt_of_lematch_1_3Point := StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_3.point 1126
abbrev privateinitprelude0nateq_or_lt_of_lematch_1_3Prior := .point privateinitprelude0nateq_or_lt_of_lematch_1_3Point :: privateinitprelude0nateq_or_lt_of_lematch_1_1Prior
abbrev privateinitprelude0nateq_or_lt_of_lematch_1_3Context := publishPoint privateinitprelude0nateq_or_lt_of_lematch_1_1Context privateinitprelude0nateq_or_lt_of_lematch_1_3Point

theorem reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_3 : Admits privateinitprelude0nateq_or_lt_of_lematch_1_3Prior privateinitprelude0nateq_or_lt_of_lematch_1_3Context := by
  have s : StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_3.Reads privateinitprelude0nateq_or_lt_of_lematch_1_1Context := by replayHistoryReads(privateinitprelude0nateq_or_lt_of_lematch_1_1Reads, reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_1)
  exact .point reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_1 (freshName (by decide)) (StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_3.step s
    (freshIndex reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_1 (by decide))
    (fun h => ((by decide : privateinitprelude0nateq_or_lt_of_lematch_1_3Point.name ∉ Reserved.protectedNames) h).elim))

theorem privateinitprelude0nateq_or_lt_of_lematch_1_3Reads : Reads privateinitprelude0nateq_or_lt_of_lematch_1_3Context :=
  privateinitprelude0nateq_or_lt_of_lematch_1_1Reads.point privateinitprelude0nateq_or_lt_of_lematch_1_3Point (by decide)

abbrev nateq_or_lt_of_le_fPoint := StringRealNatEq_or_lt_of_le_f.point 1127
abbrev nateq_or_lt_of_le_fPrior := .point nateq_or_lt_of_le_fPoint :: privateinitprelude0nateq_or_lt_of_lematch_1_3Prior
abbrev nateq_or_lt_of_le_fContext := publishPoint privateinitprelude0nateq_or_lt_of_lematch_1_3Context nateq_or_lt_of_le_fPoint

theorem reachesNateq_or_lt_of_le_f : Admits nateq_or_lt_of_le_fPrior nateq_or_lt_of_le_fContext := by
  have s : StringRealNatEq_or_lt_of_le_f.Reads privateinitprelude0nateq_or_lt_of_lematch_1_3Context := by replayHistoryReads(privateinitprelude0nateq_or_lt_of_lematch_1_3Reads, reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_3)
  exact .point reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_3 (freshName (by decide)) (StringRealNatEq_or_lt_of_le_f.step s
    (freshIndex reachesPrivateinitprelude0nateq_or_lt_of_lematch_1_3 (by decide))
    (fun h => ((by decide : nateq_or_lt_of_le_fPoint.name ∉ Reserved.protectedNames) h).elim))

theorem nateq_or_lt_of_le_fReads : Reads nateq_or_lt_of_le_fContext :=
  privateinitprelude0nateq_or_lt_of_lematch_1_3Reads.point nateq_or_lt_of_le_fPoint (by decide)

abbrev nateq_or_lt_of_lePoint := StringRealNatEq_or_lt_of_le.point 1128
abbrev nateq_or_lt_of_lePrior := .point nateq_or_lt_of_lePoint :: nateq_or_lt_of_le_fPrior
abbrev nateq_or_lt_of_leContext := publishPoint nateq_or_lt_of_le_fContext nateq_or_lt_of_lePoint

theorem reachesNateq_or_lt_of_le : Admits nateq_or_lt_of_lePrior nateq_or_lt_of_leContext := by
  have s : StringRealNatEq_or_lt_of_le.Reads nateq_or_lt_of_le_fContext := by replayHistoryReads(nateq_or_lt_of_le_fReads, reachesNateq_or_lt_of_le_f)
  exact .point reachesNateq_or_lt_of_le_f (freshName (by decide)) (StringRealNatEq_or_lt_of_le.step s
    (freshIndex reachesNateq_or_lt_of_le_f (by decide))
    (fun h => ((by decide : nateq_or_lt_of_lePoint.name ∉ Reserved.protectedNames) h).elim))

theorem nateq_or_lt_of_leReads : Reads nateq_or_lt_of_leContext :=
  nateq_or_lt_of_le_fReads.point nateq_or_lt_of_lePoint (by decide)

end VLean.TermAdmission.StringRealOrder1
