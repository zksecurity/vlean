/- Admit the exact List recursion machinery after the character history. -/
import Proof.TermAdmission.StringWitnessCharCompletion
import Proof.TermAdmission.StringWitnessListBrecGo

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace VLean.TermAdmission.StringWitnessListPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.ListStringSlots (block member nilCtor consCtor formerType nilDeclType consDeclType
  recursorType nilBody consBody)
open StringWitnessFinPrefix (listContext)
open StringWitnessCharCompletion (charOfNatContext charOfNatPrior reachesCharOfNat)
open scoped StringWitnessNatPrefix StringWitnessFinPrefix

abbrev casesPrior := .point Example.ListStringSlots.CasesOn.point :: charOfNatPrior
abbrev casesContext := publishPoint charOfNatContext Example.ListStringSlots.CasesOn.point
abbrev belowPrior := .point StringWitnessListBelow.point :: casesPrior
abbrev belowContext := publishPoint casesContext StringWitnessListBelow.point
abbrev goPrior := .point StringWitnessListBrecGo.point :: belowPrior
abbrev goContext := publishPoint belowContext StringWitnessListBrecGo.point
abbrev brecPrior := .point StringWitnessListBrecOn.point :: goPrior
abbrev brecContext := publishPoint goContext StringWitnessListBrecOn.point

theorem listFormer : listContext.1.constType 200 1 formerType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
theorem listNil : listContext.1.constType 209 1 nilDeclType 0 := .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
theorem listCons : listContext.1.constType 210 1 consDeclType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩
theorem listRec : listContext.1.constType 218 2 recursorType 0 :=
  .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

scoped macro "readWitnessList" : tactic => `(tactic|
  exact ⟨by have := listFormer; keepWitnessRead,by have := listNil; keepWitnessRead,
    by have := listCons; keepWitnessRead,by have := listRec; keepWitnessRead⟩)
scoped macro "readWitnessListBelow" : tactic => `(tactic|
  (let a := NatAddWitness.brecSlots.basis
   let b := NatDivisionWitness.pprodReads
   exact ⟨by readWitnessList,by have := a.punit; keepWitnessRead,by have := b.prodTy; keepWitnessRead⟩))

theorem reachesCases : Admits casesPrior casesContext := by
  witnessPoint reachesCharOfNat (Example.ListStringSlots.CasesOn.step (by readWitnessList))
theorem reachesBelow : Admits belowPrior belowContext := by
  witnessPoint reachesCases (StringWitnessListBelow.step (by readWitnessListBelow))

theorem belowTy : belowContext.1.constType 361 2 StringWitnessListBelow.declaredType 0 :=
  .inr ⟨rfl,rfl,rfl⟩
theorem belowValue : belowContext.1.constValue 361 StringWitnessListBelow.value 0 := .inr ⟨rfl,rfl⟩

theorem recData : listContext.1.recData 218 4 0 0 :=
  .inr ⟨member,.head _,rfl,rfl,rfl⟩
theorem nilRec : listContext.2.recItem 218 0 0 209 nilBody :=
  .inr ⟨member,.head _,nilCtor,rfl,rfl,rfl,rfl,rfl⟩
theorem nilOf : listContext.2.ctorOf 209 200 0 :=
  .inr ⟨member,.head _,nilCtor,rfl,rfl,rfl⟩
theorem nilData : listContext.2.ctorData 209 1 0 0 :=
  .inr ⟨member,.head _,nilCtor,.head _,rfl,rfl,rfl⟩
theorem consRec : listContext.2.recItem 218 1 2 210 consBody :=
  .inr ⟨member,.head _,consCtor,rfl,rfl,rfl,rfl,rfl⟩
theorem consOf : listContext.2.ctorOf 210 200 1 :=
  .inr ⟨member,.head _,consCtor,rfl,rfl,rfl⟩
theorem consData : listContext.2.ctorData 210 1 2 0 :=
  .inr ⟨member,.head _,consCtor,.tail _ (.head _),rfl,rfl,rfl⟩
theorem indData : listContext.2.indData 200 1 0 2 1 :=
  .inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩

scoped macro "readWitnessListRows" : tactic => `(tactic|
  exact ⟨by readWitnessList,rfl,rfl,by have := belowTy; keepWitnessRead,by have := belowValue; keepWitnessRead,
    by have := recData; keepWitnessRead,rfl,rfl,rfl,rfl,rfl,by decide,rfl,by have := nilRec; keepWitnessRead,
    by have := nilOf; keepWitnessRead,by have := nilData; keepWitnessRead,rfl,rfl,by decide,rfl,
    by have := consRec; keepWitnessRead,by have := consOf; keepWitnessRead,
    by have := consData; keepWitnessRead,rfl,rfl,by have := indData; keepWitnessRead⟩)

theorem reachesGo : Admits goPrior goContext := by
  let r := NatDivisionWitness.pprodReads
  let a := NatAddWitness.brecSlots.basis
  have unit := NatAddWitness.punitUnit
  have s : StringWitnessListBrecGo.Slots belowContext :=
    ⟨by readWitnessListRows,⟨rfl,rfl,rfl,rfl⟩,rfl,
      by have := a.punit; keepWitnessRead,by keepWitnessRead,
      by have := r.prodTy; keepWitnessRead,by have := r.mkTy; keepWitnessRead⟩
  witnessPoint reachesBelow (StringWitnessListBrecGo.step s)

theorem reachesBrec : Admits brecPrior brecContext := by
  let p := NatDivisionWitness.pprodReads
  have s : StringWitnessListBrecOn.Slots goContext :=
    ⟨by readWitnessListBelow,.inl belowTy,.inr ⟨rfl,rfl,rfl⟩,
      by have := p.mkTy; keepWitnessRead,rfl,by have := p.parent; keepWitnessRead,
      by have := p.fields; keepWitnessRead,by have := p.ind; keepWitnessRead⟩
  witnessPoint reachesGo (StringWitnessListBrecOn.step s)

theorem names :
    canonical brecPrior 360 = some (ConLeche.listName.str "casesOn") ∧
    canonical brecPrior 361 = some (ConLeche.listName.str "below") ∧
    canonical brecPrior 362 = some ((ConLeche.listName.str "brecOn").str "go") ∧
    canonical brecPrior 364 = some (ConLeche.listName.str "brecOn") := by decide

end VLean.TermAdmission.StringWitnessListPrefix
