/- A common admitted prefix for the division family. It extends the
   subtraction history with canonical Boolean reflection and the exported
   dependent conditional. The only object-language axiom in this prefix
   supplies the proof of Decidable.reflects_decide. -/
import Proof.TermAdmission.PointStepLift
import Proof.TermAdmission.NatDivisionAddPrefix
import Proof.TermAdmission.NatReflectsReduction
import Proof.TermAdmission.NatReflectsDecideWitness
import Proof.TermAdmission.NatWitnessTrueFamily
import Proof.TermAdmission.NatWitnessFalseElim

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivPrefix
open Core Core.Admission Core.Families
open NatAddWitness (freshIndex freshName)
open NatBleWitness (freshFamilyNames)
open NatReflectsReduction (BoolColumns DeltaReads)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)
private abbrev boolBlock := NatBleWitness.boolBlock
private abbrev boolEntries := boolBlock.entries
abbrev boolPrior := .family boolBlock :: NatDivAddPrefix.addPrior
abbrev boolContext := published (Reserved.roles (canonical NatDivAddPrefix.addPrior)) NatDivAddPrefix.addContext boolBlock
private abbrev bs := BoolWitness.exampleMember true
private abbrev low := BoolWitness.exampleLeft true
private abbrev high := BoolWitness.exampleRight true
private abbrev entries₁ : List Entry :=
  [⟨bs.former,.former 0,0⟩,⟨low.toConstant,.ctor 0 0,0⟩,⟨high.toConstant,.ctor 0 1,0⟩,⟨bs.recursor,.recursor 0,1⟩]

theorem reachesBool : Admits boolPrior boolContext := by
  refine .family NatDivAddPrefix.reachesAdd ?_ ?_ (fun _ _ _ => by decide)
    (BoolWitness.exampleDirectAdmission true _ _ _)
  · intro e he
    change e ∈ entries₁ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact freshIndex NatDivAddPrefix.reachesAdd (by decide)
  · apply freshFamilyNames
    intro e he
    change e ∈ entries₁ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

theorem boolReads : NatBoolCases.Slots boolContext :=
  ⟨.inr ⟨_,.head _,rfl,rfl,rfl⟩,.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩,
    .inr ⟨_,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩,
    .inr ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩⟩

private abbrev falseBlock := NatFalseFamily.block
private abbrev fs := NatFalseFamily.member
abbrev falsePrior := .family falseBlock :: boolPrior
abbrev falseContext := published (Reserved.roles (canonical boolPrior)) boolContext falseBlock
private abbrev entries₂ : List Entry := [⟨fs.former,.former 0,0⟩,⟨fs.recursor,.recursor 0,1⟩]

theorem reachesFalse : Admits falsePrior falseContext := by
  refine .family reachesBool ?_ ?_ (fun _ _ _ => by decide) (NatFalseFamily.step _ _ _)
  · intro e he
    change e ∈ entries₂ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl <;> exact freshIndex reachesBool (by decide)
  · apply freshFamilyNames
    intro e he
    change e ∈ entries₂ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl <;> decide

private abbrev trueBlock := NatTrueFamily.block
private abbrev ts := NatTrueFamily.member
abbrev truePrior := .family trueBlock :: falsePrior
abbrev trueContext := published (Reserved.roles (canonical falsePrior)) falseContext trueBlock
private abbrev entries₃ : List Entry :=
  [⟨ts.former,.former 0,0⟩,⟨NatTrueFamily.introCtor.toConstant,.ctor 0 0,0⟩,⟨ts.recursor,.recursor 0,1⟩]

theorem reachesTrue : Admits truePrior trueContext := by
  refine .family reachesFalse ?_ ?_ (fun _ _ _ => by decide) (NatTrueFamily.familyStep _ _ _)
  · intro e he
    change e ∈ entries₃ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesFalse (by decide)
  · apply freshFamilyNames
    intro e he
    change e ∈ entries₃ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem typeFalse : falseContext.1.constType 153 0 (.sort .zero) 0 :=
  .inr ⟨_,.head _,rfl,rfl,rfl⟩
private theorem falseRec : falseContext.1.constType 154 1 NatFalseFamily.recType 0 :=
  .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩

abbrev notPrior := .point NatFalseFamily.notPoint :: truePrior
abbrev notContext := publishPoint trueContext NatFalseFamily.notPoint

theorem reachesNot : Admits notPrior notContext :=
  .point reachesTrue (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatFalseFamily.notStep (freshIndex reachesTrue (by decide)) (.inl typeFalse)))

abbrev elimPrior := .point NatFalseElim.point :: notPrior
abbrev elimContext := publishPoint notContext NatFalseElim.point

theorem reachesElim : Admits elimPrior elimContext :=
  .point reachesNot (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (NatFalseElim.step (.inl (.inl typeFalse))
    (.inl (.inl falseRec)) (freshIndex reachesNot (by decide))))

private theorem boolReadsAt {G : Context}
    (keep : ∀ {i u t q}, boolContext.1.constType i u t q → G.1.constType i u t q) :
    NatBoolCases.Slots G := ⟨keep boolReads.choiceType,keep boolReads.low,keep boolReads.high,keep boolReads.recursor⟩

abbrev casesPrior := .point NatBoolCases.point :: elimPrior
abbrev casesContext := publishPoint elimContext NatBoolCases.point

theorem reachesCases : Admits casesPrior casesContext :=
  .point reachesElim (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatBoolCases.step (boolReadsAt (by intro i u t q h; keepRead)) (freshIndex reachesElim (by decide))))

abbrev matchPrior := .point NatReflectsMatch.point :: casesPrior
abbrev matchContext := publishPoint casesContext NatReflectsMatch.point

theorem reachesMatch : Admits matchPrior matchContext :=
  .point reachesCases (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatReflectsMatch.step (boolReadsAt (by intro i u t q h; keepRead)) (.inr ⟨rfl,rfl,rfl⟩)
      (freshIndex reachesCases (by decide))))

private theorem notTy : notContext.1.constType 155 0 (.pi (.sort .zero) (.sort .zero)) 0 :=
  .inr ⟨rfl,rfl,rfl⟩
private theorem casesTy : casesContext.1.constType 157 1 NatBoolCases.casesType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem matchTy : matchContext.1.constType 158 1 NatReflectsMatch.matchType 0 := .inr ⟨rfl,rfl,rfl⟩
abbrev reflectsPrior := .point NatReflects.point :: matchPrior
abbrev reflectsContext := publishPoint matchContext NatReflects.point

theorem reachesReflects : Admits reflectsPrior reflectsContext :=
  .point reachesMatch (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatReflects.step (boolReadsAt (by intro i u t q h; keepRead)) matchTy
      (by have := notTy; keepRead) (freshIndex reachesMatch (by decide))))

theorem reflectsTy : reflectsContext.1.constType 159 0 NatReflects.declType 0 := .inr ⟨rfl,rfl,rfl⟩
private abbrev decidableBlock := DecidableClass.block
private abbrev ds := DecidableClass.member
private abbrev dc := DecidableClass.ctor
private abbrev entries₄ : List Entry :=
  [⟨ds.former,.former 0,0⟩,⟨dc.toConstant,.ctor 0 0,0⟩,⟨ds.recursor,.recursor 0,1⟩]
abbrev decPrior := .family decidableBlock :: reflectsPrior
abbrev decContext := published (Reserved.roles (canonical reflectsPrior)) reflectsContext decidableBlock

theorem reachesDec : Admits decPrior decContext := by
  have n : DecidableClass.Needs reflectsContext := ⟨(boolReadsAt (by intro i u t q h; keepRead)).choiceType,reflectsTy⟩
  apply DecidableClass.reached reachesReflects n (by decide) (by decide) _ _ (by decide)
  · intro e he
    change e ∈ entries₄ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesReflects (by decide)
  · apply freshFamilyNames
    intro e he
    change e ∈ entries₄ at he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

theorem decSlots : DecidableClass.Slots decContext := DecidableClass.publishedSlots _ reflectsContext
theorem decNeeds : DecidableClass.Needs decContext :=
  ⟨(boolReadsAt (by intro i u t q h; keepRead)).choiceType,.inl reflectsTy⟩

abbrev decidePrior := .point DecidableClass.projPoint :: decPrior
abbrev decideContext := publishPoint decContext DecidableClass.projPoint

theorem reachesDecide : Admits decidePrior decideContext :=
  .point reachesDec (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (DecidableClass.projStep decNeeds decSlots (freshIndex reachesDec (by decide))
      (fun h => ((by decide : DecidableClass.projPoint.name ∉ Reserved.protectedNames) h).elim)))

private theorem decideTy : decideContext.1.constType 165 0 DecidableClass.projType 0 := .inr ⟨rfl,rfl,rfl⟩
private theorem decFormation : NatReflectsDecide.Needs decideContext :=
  ⟨.inl decSlots.former,decideTy,.inl decNeeds.refl⟩
abbrev proxyPrior := .point NatReflectsDecide.proxy :: decidePrior
abbrev proxyContext := publishPoint decideContext NatReflectsDecide.proxy

theorem reachesProxy : Admits proxyPrior proxyContext :=
  .point reachesDecide (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatReflectsDecide.proxyStep decFormation (freshIndex reachesDecide (by decide))
      (fun h => ((by decide : NatReflectsDecide.proxy.name ∉ Reserved.protectedNames) h).elim)))

abbrev theoremPrior := .point NatReflectsDecide.point :: proxyPrior
abbrev theoremContext := publishPoint proxyContext NatReflectsDecide.point

theorem reachesProof : Admits theoremPrior theoremContext :=
  .point reachesProxy (freshName (by decide))
    (VLean.Core.Admission.PointStep.dispatch (NatReflectsDecide.step ⟨.inl decFormation.dec,.inl decFormation.decides,.inl decFormation.reflects⟩
      (freshIndex reachesProxy (by decide)) (.inr ⟨rfl,rfl,rfl⟩)
      (fun h => ((by decide : NatReflectsDecide.point.name ∉ Reserved.protectedNames) h).elim)))

theorem boolColumns : BoolColumns theoremContext := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro b; cases b <;> rfl
  · intro b; cases b <;> rfl
  · intro b; cases b <;> rfl
  · intro b; cases b <;> decide
  · exact .inl (.inl (.inl (.inr ⟨bs,.head _,rfl,rfl,rfl⟩)))
  · intro b
    cases b
    · exact .inl (.inl (.inl (.inr ⟨bs,.head _,low,rfl,rfl,rfl,rfl,rfl⟩)))
    · exact .inl (.inl (.inl (.inr ⟨bs,.head _,high,rfl,rfl,rfl,rfl,rfl⟩)))
  · intro b
    cases b
    · exact .inl (.inl (.inl (.inr ⟨bs,.head _,low,rfl,rfl,rfl⟩)))
    · exact .inl (.inl (.inl (.inr ⟨bs,.head _,high,rfl,rfl,rfl⟩)))
  · intro b
    cases b
    · exact .inl (.inl (.inl (.inr ⟨bs,.head _,low,.head _,rfl,rfl,rfl⟩)))
    · exact .inl (.inl (.inl (.inr ⟨bs,.head _,high,.tail _ (.head _),rfl,rfl,rfl⟩)))
  · have := boolReads.choiceType; keepRead
  · have := boolReads.recursor; keepRead

private theorem reflectDelta : DeltaReads theoremContext := by
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact .inl (.inl (.inl (.inr ⟨rfl,rfl⟩)))
  · have := reflectsTy; keepRead
  · exact .inl (.inl (.inl (.inl (.inr ⟨rfl,rfl⟩))))
  · have := matchTy; keepRead
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨rfl,rfl⟩)))))
  · have := casesTy; keepRead

def ditePoint := DiteWitness.ditePoint 157 155 182
abbrev ditePrior := .point ditePoint :: theoremPrior
abbrev diteContext := publishPoint theoremContext ditePoint

theorem reachesDite : Admits ditePrior diteContext := by
  have br := boolReadsAt (G := theoremContext) (by intro i u t q h; keepRead)
  have facts : DiteWitness.Needs 157 155 182 theoremContext := by
    refine ⟨br.choiceType,br.low,br.high,?_,?_,?_,?_,?_,.inr ⟨rfl,rfl,rfl⟩,
      NatReflectsReduction.convertsFalse boolColumns reflectDelta,
      NatReflectsReduction.convertsTrue boolColumns reflectDelta⟩
    · exact reflectDelta.reflectT
    · have := decSlots.former; keepRead
    · have := decideTy; keepRead
    · exact reflectDelta.casesT
    · have := notTy; keepRead
  exact .point reachesProof (freshName (by decide)) (VLean.Core.Admission.PointStep.dispatch (DiteWitness.step facts (freshIndex reachesProof (by decide))
    (fun h => ((by decide : ditePoint.name ∉ Reserved.protectedNames) h).elim)))

theorem authenticated :
    canonical ditePrior 166 = some (.str .anonymous "dite") ∧
    canonical ditePrior 159 = some NatReflectsMatch.reflectsName ∧
    canonical ditePrior 165 = some DecidableClass.projName := by decide

end VLean.TermAdmission.NatDivPrefix
