/- The concrete admitted array and byte fold dependency chain. -/
import Proof.TermAdmission.StringWitnessListAppendPrefix
import Proof.TermAdmission.StringWitnessArrayFamily
import Proof.TermAdmission.StringWitnessByteFamily
import Proof.TermAdmission.StringWitnessByteLoop

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace VLean.TermAdmission.StringWitnessStoragePrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (L N)
open Core.Recursive (baseFull)
open Core.Families.Example (appCheck)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessUtf8Prefix
  StringWitnessListPrefix StringWitnessListAppendPrefix
open StringWitnessListAppendPrefix (concatPrior concatContext reachesConcat)
open StringWitnessUtf8Char (B)
open StringWitnessArrayEmpty

abbrev arrPrior := .family StringWitnessArrayFamily.block :: concatPrior
abbrev arrContext := published (Reserved.roles (canonical concatPrior)) concatContext StringWitnessArrayFamily.block
abbrev bufPrior := .family StringWitnessByteFamily.block :: arrPrior
abbrev bufContext := published (Reserved.roles (canonical arrPrior)) arrContext StringWitnessByteFamily.block
abbrev arrCapPrior := .point capPoint :: bufPrior
abbrev arrCapContext := publishPoint bufContext capPoint
abbrev arrEmptyPrior := .point emptyPoint :: arrCapPrior
abbrev arrEmptyContext := publishPoint arrCapContext emptyPoint
abbrev arrListPrior := .point StringWitnessArrayPush.toListPoint :: arrEmptyPrior
abbrev arrListContext := publishPoint arrEmptyContext StringWitnessArrayPush.toListPoint
abbrev arrPushPrior := .point StringWitnessArrayPush.pushPoint :: arrListPrior
abbrev arrPushContext := publishPoint arrListContext StringWitnessArrayPush.pushPoint
abbrev bufCasesPrior := .point StringWitnessByteCases.casesPoint :: arrPushPrior
abbrev bufCasesContext := publishPoint arrPushContext StringWitnessByteCases.casesPoint
abbrev bufMatchPrior := .point StringWitnessByteCases.matchPoint :: bufCasesPrior
abbrev bufMatchContext := publishPoint bufCasesContext StringWitnessByteCases.matchPoint
abbrev bufPushPrior := .point StringWitnessBytePush.point :: bufMatchPrior
abbrev bufPushContext := publishPoint bufMatchContext StringWitnessBytePush.point
abbrev bufCapPrior := .point byteCapPoint :: bufPushPrior
abbrev bufCapContext := publishPoint bufPushContext byteCapPoint
abbrev bufEmptyPrior := .point byteEmptyPoint :: bufCapPrior
abbrev bufEmptyContext := publishPoint bufCapContext byteEmptyPoint
abbrev foldMatchPrior := .point StringWitnessByteLoopMatch.point :: bufEmptyPrior
abbrev foldMatchContext := publishPoint bufEmptyContext StringWitnessByteLoopMatch.point
abbrev foldHelperPrior := .point StringWitnessByteLoop.helper :: foldMatchPrior
abbrev foldHelperContext := publishPoint foldMatchContext StringWitnessByteLoop.helper
abbrev foldPrior := .point StringWitnessByteLoop.loopPoint :: foldHelperPrior
abbrev foldContext := publishPoint foldHelperContext StringWitnessByteLoop.loopPoint
abbrev toBytePrior := .point StringWitnessByteLoop.topPoint :: foldPrior
abbrev toByteContext := publishPoint foldContext StringWitnessByteLoop.topPoint

theorem reachesArr : Admits arrPrior arrContext := by
  have t : concatContext.1.constType 200 1 Example.ListStringSlots.formerType 0 := by
    have := StringWitnessListPrefix.listFormer
    keepWitnessRead
  witnessFamily reachesConcat (StringWitnessArrayFamily.familyStep _ _ t (by decide))

theorem arrTy : arrContext.1.constType 281 1 arrayFormer 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem arrCtor : arrContext.1.constType 282 1 arrayCtor 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
private theorem arrData : arrContext.2.indData 281 1 0 1 0 :=
  .inr ⟨StringWitnessArrayFamily.member,.head _,rfl,rfl,rfl,rfl,rfl⟩
private theorem arrParent : arrContext.2.ctorOf 282 281 0 :=
  .inr ⟨StringWitnessArrayFamily.member,.head _,StringWitnessArrayFamily.ctor,rfl,rfl,rfl⟩
private theorem arrFields : arrContext.2.ctorData 282 1 1 0 :=
  .inr ⟨StringWitnessArrayFamily.member,.head _,StringWitnessArrayFamily.ctor,.head _,rfl,rfl,rfl⟩

theorem reachesBuf : Admits bufPrior bufContext := by
  let roles := Reserved.roles (canonical arrPrior)
  have st : StringWitnessByteFamily.Needs roles arrContext := by
    refine ⟨fun es => ?_⟩
    let Δ := withTypes (withColumns arrContext StringWitnessByteFamily.block roles) StringWitnessByteFamily.block roles es
    have c : Δ.1.constType 281 1 arrayFormer 0 := .inl arrTy
    have b : Δ.1.constType 284 0 (.sort L) 0 := by have := StringWitnessUtf8Prefix.byteTy; keepWitnessRead
    have t : LInstS arrayFormer [.zero] (.pi (.sort L) (.sort L)) := StringWitnessArrayFamily.instF .zero
    exact appCheck (Γ := Δ) (B := .sort L)
      (baseFull (.check_const _ _ 0 _ _ _ rfl c t ⟨rfl,rfl⟩))
      (NatAddWitnessCases.fixedConst b rfl rfl rfl) rfl (by decide) ⟨rfl,rfl⟩
  witnessFamily reachesArr (StringWitnessByteFamily.familyStep _ _ st (by decide))

theorem bufTy : bufContext.1.constType 203 0 (.sort L) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem bufCtor : bufContext.1.constType 287 0 (.pi AT BA) 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem bufRec : bufContext.1.constType 288 1 (StringWitnessByteCases.recType (.param 0)) 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

local macro "readEmpty" g:term : tactic => `(tactic|
  exact ⟨by readWitnessNat,by have := arrTy; keepWitnessRead,by have := arrCtor; keepWitnessRead,
    by have := StringWitnessListPrefix.listNil; keepWitnessRead,by readWitnessNumeral($g,0)⟩)
local macro "readBuf" : tactic => `(tactic|
  exact ⟨by have := bufTy; keepWitnessRead,by have := StringWitnessUtf8Prefix.byteTy; keepWitnessRead,
    by have := arrTy; keepWitnessRead,by have := bufCtor; keepWitnessRead⟩)
local macro "readArr" : tactic => `(tactic|
  exact ⟨by have := arrData; keepWitnessRead,by have := arrParent; keepWitnessRead,
    by have := arrFields; keepWitnessRead,rfl,by have := arrTy; keepWitnessRead,
    by have := arrCtor; keepWitnessRead,by have := StringWitnessListPrefix.listFormer; keepWitnessRead⟩)
local macro "readBufEmpty" g:term : tactic => `(tactic|
  (have a : arrEmptyContext.1.constType 381 1 emptyType 0 := .inr ⟨rfl,rfl,rfl⟩
   exact ⟨by readWitnessNat,by have := StringWitnessUtf8Prefix.byteTy; keepWitnessRead,
    by have := bufTy; keepWitnessRead,by have := bufCtor; keepWitnessRead,
    by keepWitnessRead,by readWitnessNumeral($g,0)⟩))
scoped macro "readWitnessByteLoop" : tactic => `(tactic|
  (have d := StringWitnessListAppendPrefix.casesTy
   exact ⟨by have := bufTy; keepWitnessRead,by have := StringWitnessUtf8Prefix.byteTy; keepWitnessRead,
     by have := StringWitnessListPrefix.listFormer; keepWitnessRead,by have := StringWitnessListPrefix.listNil; keepWitnessRead,
     by have := StringWitnessListPrefix.listCons; keepWitnessRead,by keepWitnessRead⟩))

theorem reachesArrCap : Admits arrCapPrior arrCapContext := by
  witnessPoint reachesBuf (capStep (by readEmpty bufContext))
theorem reachesArrEmpty : Admits arrEmptyPrior arrEmptyContext := by
  witnessPoint reachesArrCap (emptyStep (G := arrCapContext) (by readEmpty arrCapContext) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesArrList : Admits arrListPrior arrListContext := by
  witnessPoint reachesArrEmpty (StringWitnessArrayPush.toListStep (by readArr))
theorem reachesArrPush : Admits arrPushPrior arrPushContext := by
  have ct : concatContext.1.constType 370 1 StringWitnessArrayPush.concatType 0 := .inr ⟨rfl,rfl,rfl⟩
  witnessPoint reachesArrList (StringWitnessArrayPush.pushStep (G := arrListContext) (by readArr)
    (.inr ⟨rfl,rfl,rfl⟩) (by keepWitnessRead))
theorem reachesBufCases : Admits bufCasesPrior bufCasesContext := by
  have r : arrPushContext.1.constType 288 1 (StringWitnessByteCases.recType (.param 0)) 0 := by
    have := bufRec
    keepWitnessRead
  witnessPoint reachesArrPush (StringWitnessByteCases.casesStep (by readBuf) r)
theorem reachesBufMatch : Admits bufMatchPrior bufMatchContext := by
  witnessPoint reachesBufCases (StringWitnessByteCases.matchStep (G := bufCasesContext) (by readBuf) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesBufPush : Admits bufPushPrior bufPushContext := by
  have i : arrPushContext.1.constType 383 1 StringWitnessArrayPush.pushType 0 := .inr ⟨rfl,rfl,rfl⟩
  have r : StringWitnessBytePush.Slots bufMatchContext :=
    ⟨by readBuf,.inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead,rfl,rfl⟩
  witnessPoint reachesBufMatch (StringWitnessBytePush.step r)
theorem reachesBufCap : Admits bufCapPrior bufCapContext := by
  witnessPoint reachesBufPush (byteCapStep (by readBufEmpty bufPushContext))
theorem reachesBufEmpty : Admits bufEmptyPrior bufEmptyContext := by
  witnessPoint reachesBufCap (byteEmptyStep (G := bufCapContext) (by readBufEmpty bufCapContext) (.inr ⟨rfl,rfl,rfl⟩))
theorem reachesFoldMatch : Admits foldMatchPrior foldMatchContext := by
  witnessPoint reachesBufEmpty (StringWitnessByteLoopMatch.step (by readWitnessByteLoop))
theorem reachesFoldHelper : Admits foldHelperPrior foldHelperContext := by
  have p : bufPushContext.1.constType 386 0 StringWitnessBytePush.type 0 := .inr ⟨rfl,rfl,rfl⟩
  have s : StringWitnessByteLoop.Slots foldMatchContext := ⟨by readWitnessByteLoop,by readWitnessListRows,
    by readWitnessListProd,.inr ⟨rfl,rfl,rfl⟩,by keepWitnessRead⟩
  witnessPoint reachesFoldMatch (StringWitnessByteLoop.helperStep s)
theorem reachesFold : Admits foldPrior foldContext := by
  have bc := StringWitnessListAppendPrefix.brecTy
  have s : StringWitnessByteLoop.LoopSlots foldHelperContext :=
    ⟨by readWitnessByteLoop,by keepWitnessRead,.inr ⟨rfl,rfl,rfl⟩⟩
  witnessPoint reachesFoldHelper (StringWitnessByteLoop.loopStep s)
theorem reachesToByte : Admits toBytePrior toByteContext := by
  have z : bufEmptyContext.1.constType 388 0 BA 0 := .inr ⟨rfl,rfl,rfl⟩
  witnessPoint reachesFold (StringWitnessByteLoop.topStep (G := foldContext) (by readWitnessByteLoop)
    (.inr ⟨rfl,rfl,rfl⟩) (by keepWitnessRead))

theorem byteFoldName : canonical toBytePrior 392 = some StringWitnessByteLoopMatch.owner := by decide

end VLean.TermAdmission.StringWitnessStoragePrefix
