/- Install the exact division matcher after the theorem dependencies.
   The adapter is generic in the HEq family certificate and gives all
   its other premises from the admitted prefix. -/
import Proof.TermAdmission.NatDivisionTheoremPrefix
import Proof.TermAdmission.NatDivisionRefutation
import Proof.TermAdmission.NatWitnessHEq

set_option autoImplicit false
set_option maxRecDepth 100000
namespace VLean.TermAdmission.NatDivMatcherPrefix
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N L)
open NatAddWitness (freshIndex freshName)
open NatDivTheoremPrefix (fuelContext fuelPrior reachesFuel fuelSupportAt)

local macro "keepRead" : tactic => `(tactic| repeat' first | assumption | apply Or.inl)

abbrev heqBlock := NatWitnessHEq.block
abbrev heqRole := Reserved.roles (canonical fuelPrior)
abbrev heqPrior := .family heqBlock :: fuelPrior
abbrev heqContext := published heqRole fuelContext heqBlock
abbrev HEqStep :=
  FamilyStep heqRole (Reserved.annotations (canonical fuelPrior)) fuelContext heqBlock heqContext

private def heqEntries : List Entry :=
  let m := NatWitnessHEq.member
  [⟨m.former,.former 0,1⟩,⟨NatWitnessHEq.ctor.toConstant,.ctor 0 0,1⟩,⟨m.recursor,.recursor 0,2⟩]

theorem reachesHEq (cert : HEqStep) : Admits heqPrior heqContext := by
  refine .family reachesFuel ?_ ?_ (fun _ _ _ => by decide) cert
  · intro e he
    change e ∈ heqEntries at he
    simp only [heqEntries,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> exact freshIndex reachesFuel (by decide)
  · apply NatBleWitness.freshFamilyNames
    intro e he
    change e ∈ heqEntries at he
    simp only [heqEntries,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem nat : NatAddWitnessCases.NatSlots heqContext := fuelSupportAt.nat.published _ _

private theorem recFacts : NatAddGo.RecFacts heqContext := by
  let r := NatAddWitness.matchRecFacts
  exact ⟨nat,rfl,rfl,rfl,rfl,rfl,rfl,by have := r.recData; keepRead,
    by have := r.recItem; keepRead,by have := r.ctorOf; keepRead,by have := r.ctorData; keepRead,rfl,rfl⟩
private theorem zeroFacts : NatAddGo.ZeroFacts heqContext := by
  let z := NatAddWitness.matchZeroFacts
  exact ⟨rfl,rfl,rfl,by have := z.recItem; keepRead,by have := z.ctorOf; keepRead,
    by have := z.ctorData; keepRead,by decide⟩

private theorem boolFacts : NatReflectsReduction.BoolColumns heqContext := by
  let b := NatDivPrefix.boolColumns
  refine ⟨rfl,rfl,?_,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> decide
  · have := b.data; keepRead
  · intro x; have := b.item x; keepRead
  · intro x; have := b.parent x; keepRead
  · intro x; have := b.fields x; keepRead
  · have := b.former; keepRead
  · have := b.recursor; keepRead

private theorem caseTy : heqContext.1.constType 11 1 NatAddWitnessCases.casesType 0 := by
  have := NatAddWitnessCases.casesAfter NatAddWitness.belowContext
  keepRead
private theorem caseVal : heqContext.1.constValue 11 NatAddWitnessCases.casesValue 0 := by
  have : NatAddWitness.casesContext.1.constValue 11 NatAddWitnessCases.casesValue 0 := .inr ⟨rfl,rfl⟩
  keepRead
private theorem idxTy : heqContext.1.constType 179 0 NatDec.ctorIdxType 0 := by
  have : NatDivDeciderPrefix.idxContext.1.constType 179 0 NatDec.ctorIdxType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem idxVal : heqContext.1.constValue 179 NatDec.ctorIdxValue 0 := by
  have : NatDivDeciderPrefix.idxContext.1.constValue 179 NatDec.ctorIdxValue 0 := .inr ⟨rfl,rfl⟩
  keepRead
private theorem beqTy : heqContext.1.constType 26 0 NatBeqPoint.beqType 0 := by
  have : NatDivComparePrefix.beqContext.1.constType 26 0 NatBeqPoint.beqType 0 := .inr ⟨rfl,rfl,rfl⟩
  keepRead
private theorem bFalseTy : heqContext.1.constType 16 0 BoolWitness.choice 0 := by
  have := NatDivPrefix.boolReads.low
  keepRead
private theorem refutation : NatDivRefutation.Slots heqContext :=
  ⟨recFacts,zeroFacts,boolFacts,caseTy,caseVal,rfl,rfl,idxTy,idxVal,rfl,rfl,rfl,beqTy,rfl,bFalseTy,rfl,rfl⟩

private theorem matcherSlots : NatDivMatch.Slots 150 26 heqContext := by
  let o := fuelSupportAt.order
  let t := o.ltUnfold
  have lo : NatOrderUnfold.LtUnfold heqContext :=
    ⟨⟨.inl t.cls.data,.inl t.cls.parent,.inl t.cls.fields,rfl,.inl t.cls.former,.inl t.cls.ctor⟩,
      .inl t.projType,t.projValue,rfl,rfl,.inl t.instType,t.instValue,rfl,rfl⟩
  have leC : NatDivOrderPrefix.casesContext.1.constType 69 0 NatLeFamily.casesType 0 := .inr ⟨rfl,rfl,rfl⟩
  have fe : NatDivPrefix.elimContext.1.constType 156 1 NatDivMatch.feType 0 := .inr ⟨rfl,rfl,rfl⟩
  have ft : NatDivPrefix.falseContext.1.constType 153 0 (.sort .zero) 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have eqF : NatDivTheoremPrefix.eqContext.1.constType 170 1 NatDivMatch.eqType 0 := .inr ⟨_,.head _,rfl,rfl,rfl⟩
  have eqR : NatDivTheoremPrefix.eqContext.1.constType 171 1 NatDivMatch.eqReflType 0 :=
    .inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩
  have nc : NatDivTheoremPrefix.noConfContext.1.constType 192 1 (NatDivMatch.ncType 150 26) 0 :=
    .inr ⟨rfl,rfl,rfl⟩
  refine ⟨nat.former,nat.succ,nat.zero,caseTy,lo.projType,lo.instType,?_,?_,?_,?_,?_,?_,?_,?_,
    .inr ⟨_,.head _,rfl,rfl,rfl⟩,.inr ⟨_,.tail _ (.head _),rfl,rfl,rfl⟩,
    rfl,rfl,idxTy,?_,lo,o.natLtValue,.inl o.natLtType,rfl,rfl,rfl,rfl⟩
  · have := NatDivOrderPrefix.leSlots.le; keepRead
  · have := NatDivOrderPrefix.leSlots.refl; keepRead
  · have := NatDivOrderPrefix.leSlots.step; keepRead
  all_goals keepRead

abbrev matchPrior := .point NatDivMatch.matchPoint :: heqPrior
abbrev matchContext := publishPoint heqContext NatDivMatch.matchPoint

theorem reachesMatch (cert : HEqStep) : Admits matchPrior matchContext :=
  .point (reachesHEq cert) (freshName (by decide))
    (NatDivMatch.matchStep ⟨matcherSlots,NatDivRefutation.converts refutation⟩
      (freshIndex (reachesHEq cert) (by decide))
      (fun h => ((by decide : NatDivMatch.matchPoint.name ∉ Reserved.protectedNames) h).elim))

theorem authenticated :
    canonical matchPrior 184 = some ((ConLeche.natDivName.str "go").str "match_1") := by decide

end VLean.TermAdmission.NatDivMatcherPrefix
