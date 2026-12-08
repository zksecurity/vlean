/- Assemble the exported List.append and List.concat over the List fold. -/
import Proof.TermAdmission.StringWitnessUtf8Prefix
import Proof.TermAdmission.StringWitnessListFun

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringWitnessListAppendPrefix
open Core Core.Admission Core.Families
open StringWitnessListPrefix (brecContext belowTy)
open StringWitnessUtf8Prefix (utf8Prior utf8Context reachesUtf8)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix StringWitnessListPrefix

abbrev appendMatchPrior := .point (StringListMatch.matchPoint true) :: utf8Prior
abbrev appendMatchContext := publishPoint utf8Context (StringListMatch.matchPoint true)
abbrev appendFunPrior := .point (StringListFun.funPoint true) :: appendMatchPrior
abbrev appendFunContext := publishPoint appendMatchContext (StringListFun.funPoint true)
abbrev appendPrior := .point (StringListFun.topPoint true) :: appendFunPrior
abbrev appendContext := publishPoint appendFunContext (StringListFun.topPoint true)
abbrev concatMatchPrior := .point (StringListMatch.matchPoint false) :: appendPrior
abbrev concatMatchContext := publishPoint appendContext (StringListMatch.matchPoint false)
abbrev concatFunPrior := .point (StringListFun.funPoint false) :: concatMatchPrior
abbrev concatFunContext := publishPoint concatMatchContext (StringListFun.funPoint false)
abbrev concatPrior := .point (StringListFun.topPoint false) :: concatFunPrior
abbrev concatContext := publishPoint concatFunContext (StringListFun.topPoint false)

theorem casesTy : StringWitnessListPrefix.casesContext.1.constType 360 2
    Example.ListStringSlots.CasesOn.cTy 0 := .inr ⟨rfl,rfl,rfl⟩

theorem brecTy : brecContext.1.constType 364 2 StringWitnessListBrecOn.brecType 0 := .inr ⟨rfl,rfl,rfl⟩

scoped macro "readWitnessListMatch" : tactic => `(tactic|
  (have d := casesTy
   exact ⟨by have := StringWitnessListPrefix.listFormer; keepWitnessRead,
     by have := StringWitnessListPrefix.listNil; keepWitnessRead,
     by have := StringWitnessListPrefix.listCons; keepWitnessRead,by keepWitnessRead⟩))

scoped macro "readWitnessListProd" : tactic => `(tactic|
  (let a := NatDivisionWitness.pprodReads
   exact ⟨by have := a.prodTy; keepWitnessRead,by have := a.mkTy; keepWitnessRead,
     rfl,by have := a.parent; keepWitnessRead,by have := a.fields; keepWitnessRead,
     by have := a.ind; keepWitnessRead⟩))

theorem reachesAppendMatch : Admits appendMatchPrior appendMatchContext := by
  witnessPoint reachesUtf8 (StringListMatch.matchStep true (by readWitnessListMatch))

theorem reachesAppendFun : Admits appendFunPrior appendFunContext := by
  have s : StringListFun.FunSlots true appendMatchContext :=
    ⟨by readWitnessListMatch,.inr ⟨rfl,rfl,rfl⟩,by readWitnessListRows,by readWitnessListProd⟩
  witnessPoint reachesAppendMatch (StringListFun.funStep true s)

theorem reachesAppend : Admits appendPrior appendContext := by
  have t := StringListFun.funAfter true appendMatchContext
  have q : StringListFun.TopSlots true appendFunContext :=
    ⟨by readWitnessListMatch,t,by have := brecTy; keepWitnessRead⟩
  witnessPoint reachesAppendFun (StringListFun.topStep true q)

theorem reachesConcatMatch : Admits concatMatchPrior concatMatchContext := by
  witnessPoint reachesAppend (StringListMatch.matchStep false (by readWitnessListMatch))

theorem reachesConcatFun : Admits concatFunPrior concatFunContext := by
  have t : StringListFun.FunSlots false concatMatchContext :=
    ⟨by readWitnessListMatch,.inr ⟨rfl,rfl,rfl⟩,by readWitnessListRows,by readWitnessListProd⟩
  witnessPoint reachesConcatMatch (StringListFun.funStep false t)

theorem reachesConcat : Admits concatPrior concatContext := by
  have read := StringListFun.funAfter false concatMatchContext
  have q : StringListFun.TopSlots false concatFunContext :=
    ⟨by readWitnessListMatch,read,by have := brecTy; keepWitnessRead⟩
  witnessPoint reachesConcatFun (StringListFun.topStep false q)

theorem names : canonical concatPrior 367 = some (ConLeche.listName.str "append") ∧
    canonical concatPrior 370 = some (ConLeche.listName.str "concat") := by decide

end VLean.TermAdmission.StringWitnessListAppendPrefix
