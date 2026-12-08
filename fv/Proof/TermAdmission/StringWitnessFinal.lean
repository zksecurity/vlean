/- A concrete admitted history of the exact String.ofList identity and the
   four literal rules for a Unicode entry. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.StringWitnessMapPrefix
import Proof.TermAdmission.StringWitnessSuffix
import Proof.TermAdmission.StringWitnessFlatMap
import Proof.TermAdmission.StringWitnessRealProof

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringWitnessFinal
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L)
open StringWitnessMapPrefix (mapPrior mapContext reachesMap)
open StringWitnessSuffix (vf sf)
open StringWitnessRealProof (rflPoint rflSlot point)
open StringWitness (ofListPoint)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessListPrefix

abbrev flatPrior := .point StringWitnessFlatMap.point :: mapPrior
abbrev flatContext := publishPoint mapContext StringWitnessFlatMap.point
abbrev encodePrior := .point StringWitnessEncode.point :: flatPrior
abbrev encodeContext := publishPoint flatContext StringWitnessEncode.point
abbrev validPrior := .family vf :: encodePrior
abbrev validContext := published (Reserved.roles (canonical encodePrior)) encodeContext vf
abbrev stringPrior := .family sf :: validPrior
abbrev stringContext := published (Reserved.roles (canonical validPrior)) validContext sf
abbrev rflPrior := .point rflPoint :: stringPrior
abbrev rflContext := publishPoint stringContext rflPoint
abbrev proofPrior := .point point :: rflPrior
abbrev proofContext := publishPoint rflContext point
abbrev finalPrior := .point ofListPoint :: proofPrior
abbrev finalContext := publishPoint proofContext ofListPoint

theorem reachesFlat : Admits flatPrior flatContext := by
  have f : StringWitnessFlattenPrefix.flattenContext.1.constType 395 1 StringWitnessFlatMap.flattenType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : StringWitnessFlatMap.Slots mapContext :=
    ⟨by have := StringWitnessListPrefix.listFormer; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead⟩
  witnessPoint reachesMap (StringWitnessFlatMap.step s)

theorem reachesEncode : Admits encodePrior encodeContext := by
  have fold : StringWitnessStoragePrefix.toByteContext.1.constType 392 0 StringWitnessEncode.toByteArrayType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have c : StringWitnessUtf8Prefix.utf8Context.1.constType 373 0 StringWitnessUtf8Char.type 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have s : StringWitnessEncode.Slots flatContext := ⟨by have := StringWitnessListPrefix.listFormer; keepWitnessRead,
    by have := StringWitnessUtf8Prefix.charTy; keepWitnessRead,by have := StringWitnessStoragePrefix.bufTy; keepWitnessRead,
    by have := StringWitnessUtf8Prefix.byteTy; keepWitnessRead,by keepWitnessRead,
    .inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead⟩
  witnessPoint reachesFlat (StringWitnessEncode.step s)

private theorem eqTy : NatDivTheoremPrefix.eqContext.1.constType 170 1 QuotientPackage.eqType 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩

private theorem eqReflTy : NatDivTheoremPrefix.eqContext.1.constType 171 1 (ExportedRfl.type (.param 0)) 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

private theorem encoded : StringWitnessSuffix.FinalTypes encodeContext := ⟨
  by have := StringWitnessUtf8Prefix.charTy; keepWitnessRead,
  by have := StringWitnessListPrefix.listFormer; keepWitnessRead,
  by have := StringWitnessStoragePrefix.bufTy; keepWitnessRead,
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

theorem reachesRfl : Admits rflPrior rflContext := by
  have et : stringContext.1.constType 170 1 QuotientPackage.eqType 0 := by
    have := eqTy; keepWitnessRead
  have er : stringContext.1.constType 171 1 (ExportedRfl.type (.param 0)) 0 := by
    have := eqReflTy; keepWitnessRead
  witnessPoint reachesString (ExportedRfl.step et er)

theorem reachesProof : Admits proofPrior proofContext := by
  have s : StringWitnessRealProof.Reads rflContext :=
    ⟨by readValidation,by have := encoded.bytes; keepWitnessRead,
      by have := validCtor; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesRfl (StringWitnessRealProof.step s)

theorem reachesOfList : Admits finalPrior finalContext := by
  have s : StringWitness.Slots proofContext :=
    ⟨by have := encoded.list; keepWitnessRead,by have := encoded.char; keepWitnessRead,
      by have := stringTy; keepWitnessRead,by have := stringCtor; keepWitnessRead,
      by have := encoded.utf8; keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  -- String.ofList uses the authenticated match explicitly.
  exact .point reachesProof (NatAddWitness.freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (StringWitness.ofListStep s (NatAddWitness.freshIndex reachesProof (by decide)) (by decide)))

theorem names : canonical finalPrior 202 = some ConLeche.stringName ∧
    canonical finalPrior 208 = some ConLeche.stringOfListName := by decide

private local instance (d : Declaration) : Decidable (Covered d) := by
  cases d <;> unfold Covered <;> infer_instance
private local instance (d : Declaration) : Decidable (ArithmeticCovered d) := by
  cases d <;> unfold ArithmeticCovered <;> infer_instance
private local instance (d : Declaration) : Decidable (StringCovered d) := by
  cases d <;> unfold StringCovered <;> infer_instance

theorem covered : ∀ d ∈ finalPrior, StringCovered d := by decide
theorem outside : ¬ ArithmeticCovered (.point ofListPoint) := by decide

theorem literals : StringWitness.LiteralSlots finalContext := by
  have n : NatAddWitnessCases.NatSlots finalContext := by readWitnessNat
  have d : Core.NatSlots finalContext.1 := ⟨⟨1,0,_,rfl,n.zero⟩,⟨2,0,_,rfl,n.succ⟩⟩
  have cn : StringWitnessCharCompletion.charOfNatContext.1.constType 211 0 NatWitnessCharOfNat.ofNatType 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  have ch : finalContext.1.constType 201 0 (.sort L) 0 := by have := encoded.char; keepWitnessRead
  have nn : finalContext.1.constType 209 1 Example.ListStringSlots.nilDeclType 0 := by
    have := StringWitnessListPrefix.listNil
    keepWitnessRead
  have cs : finalContext.1.constType 210 1 Example.ListStringSlots.consDeclType 0 := by
    have := StringWitnessListPrefix.listCons
    keepWitnessRead
  exact ⟨d,rfl,by have := stringTy; keepWitnessRead,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,
    ⟨rfl,ch⟩,⟨rfl,nn⟩,⟨rfl,cs⟩,⟨rfl,by keepWitnessRead⟩⟩

end VLean.TermAdmission.StringWitnessFinal
