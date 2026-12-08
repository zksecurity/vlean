/- An admitted history of the exact String.ofList identity, using the
   exported theorem proofs rather than object-language axiom proxies. -/
import Proof.TermAdmission.StringRealMapPrefix
import Proof.TermAdmission.StringWitnessSuffix
import Proof.TermAdmission.StringWitnessFlatMap
import Proof.TermAdmission.StringWitnessRealProof
import Proof.TermAdmission.PointStepLift

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringRealFinal
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open StringRealMapPrefix (mapPrior mapContext reachesMap)
open StringWitnessSuffix (vf sf)
open StringWitnessRealProof (point)
open scoped StringRealReadSupport
open StringWitness (ofListPoint)
open scoped StringRealNatPrefix StringRealCharPrefix StringRealListPrefix

abbrev flatPrior := .point StringWitnessFlatMap.point :: mapPrior
abbrev flatContext := publishPoint mapContext StringWitnessFlatMap.point
abbrev encodePrior := .point StringWitnessEncode.point :: flatPrior
abbrev encodeContext := publishPoint flatContext StringWitnessEncode.point
abbrev validPrior := .family vf :: encodePrior
abbrev validContext := published (Reserved.roles (canonical encodePrior)) encodeContext vf
abbrev stringPrior := .family sf :: validPrior
abbrev stringContext := published (Reserved.roles (canonical validPrior)) validContext sf
abbrev proofPrior := .point point :: stringPrior
abbrev proofContext := publishPoint stringContext point
abbrev finalPrior := .point ofListPoint :: proofPrior
abbrev finalContext := publishPoint proofContext ofListPoint

theorem reachesFlat : Admits flatPrior flatContext := by
  have f : StringRealFlattenPrefix.flattenContext.1.constType 395 1 StringWitnessFlatMap.flattenType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : StringWitnessFlatMap.Slots mapContext :=
    ⟨by have := StringRealListPrefix.listFormer; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead⟩
  witnessPoint reachesMap (StringWitnessFlatMap.step s)

theorem reachesEncode : Admits encodePrior encodeContext := by
  have fold : StringRealStoragePrefix.toByteContext.1.constType 392 0 StringWitnessEncode.toByteArrayType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have c : StringRealUtf8Prefix.utf8Context.1.constType 373 0 StringWitnessUtf8Char.type 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : StringWitnessEncode.Slots flatContext := ⟨by have := StringRealListPrefix.listFormer; keepWitnessRead,
    by have := StringRealUtf8Prefix.charTy; keepWitnessRead,by have := StringRealStoragePrefix.bufTy; keepWitnessRead,
    by have := StringRealUtf8Prefix.byteTy; keepWitnessRead,by keepWitnessRead,
    .inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead⟩
  witnessPoint reachesFlat (StringWitnessEncode.step s)

private theorem eqTy : NatDivRealBasis.eqContext.1.constType 170 1 QuotientPackage.eqType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩

private theorem eqReflTy : NatDivRealBasis.eqContext.1.constType 171 1 (ExportedRfl.type (.param 0)) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

private theorem encoded : StringWitnessSuffix.FinalTypes encodeContext := ⟨
  by have := StringRealUtf8Prefix.charTy; keepWitnessRead,
  by have := StringRealListPrefix.listFormer; keepWitnessRead,
  by have := StringRealStoragePrefix.bufTy; keepWitnessRead,
  by have := eqTy; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩

theorem reachesValid : Admits validPrior validContext := by
  witnessFamily reachesEncode (StringWitnessSuffix.validityStep encoded (by decide) (by decide) (by decide))

private theorem validTy : validContext.1.constType 204 0 StringWitnessValidity.formerType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem validCtor : validContext.1.constType 205 0 StringWitnessValidity.ctorType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

theorem reachesString : Admits stringPrior stringContext := by
  have byTy : validContext.1.constType 203 0 (.sort L) 0 := .inl encoded.bytes
  witnessFamily reachesValid (StringWitnessSuffix.stringStep byTy validTy (by decide) (by decide))

private theorem stringTy : stringContext.1.constType 202 0 (.sort L) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem stringCtor : stringContext.1.constType 216 0 (WitnessStringFamilies.ctorType false) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

local macro "readValidation" : tactic => `(tactic|
  exact ⟨by have := encoded.list; keepWitnessRead,by have := encoded.char; keepWitnessRead,
    by have := encoded.utf8; keepWitnessRead,by have := validTy; keepWitnessRead⟩)

theorem reachesProof : Admits proofPrior proofContext := by
  have s : StringWitnessRealProof.Reads stringContext :=
    ⟨by readValidation,by have := encoded.bytes; keepWitnessRead,
      by have := validCtor; keepWitnessRead,by recordedSlot⟩
  witnessPoint reachesString (StringWitnessRealProof.step s)

theorem reachesOfList : Admits finalPrior finalContext := by
  have s : StringWitness.Slots proofContext :=
    ⟨by have := encoded.list; keepWitnessRead,by have := encoded.char; keepWitnessRead,
      by have := stringTy; keepWitnessRead,by have := stringCtor; keepWitnessRead,
      by have := encoded.utf8; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  -- String.ofList uses the authenticated match explicitly.
  exact .point reachesProof (NatAddWitness.freshName (by decide))
    (PointStep.dispatch
      (StringWitness.ofListStep s (NatAddWitness.freshIndex reachesProof (by decide)) (by decide)))

end VLean.TermAdmission.StringRealFinal
