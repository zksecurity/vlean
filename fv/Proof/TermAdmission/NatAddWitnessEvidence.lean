/- Exact slot evidence from the admitted Nat.add prefix. -/
import Proof.TermAdmission.NatAddWitnessHistory
import Proof.TermAdmission.NatAddWitnessGo
import Proof.TermAdmission.NatAddWitnessHelper

set_option autoImplicit false
namespace VLean.TermAdmission.NatAddWitness
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (N Z S L U recType succBody wrap member succCtor)
open NatAddWitnessCases (NatSlots casesPoint matchPoint)
open NatAddGo (RecFacts BelowFacts)
open NatAddBelow (resultLevel)

theorem pprodRecFacts : RecFacts pprodContext := by
  refine ⟨natSlotsPProd,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl⟩
  · exact .inl (.inl (.inr ⟨member,.head _,rfl,rfl,rfl⟩))
  · exact .inl (.inl (.inr ⟨member,.head _,succCtor,rfl,rfl,rfl,rfl,rfl⟩))
  · exact .inl (.inl (.inr ⟨member,.head _,succCtor,rfl,rfl,rfl⟩))
  · exact .inl (.inl (.inr ⟨member,.head _,succCtor,.tail _ (.head _),rfl,rfl,rfl⟩))

theorem matchRecFacts : RecFacts matchContext :=
  ((pprodRecFacts.point NatAddBelow.point (by decide) (by decide)).point casesPoint
    (by decide) (by decide)).point matchPoint (by decide) (by decide)

theorem matchBelowFacts : BelowFacts matchContext :=
  ((BelowFacts.of_point pprodContext).point casesPoint (by decide)).point matchPoint (by decide)

theorem belowLevelOne : LInstLS resultLevel [L] L :=
  .linstls_max _ _ _ _ _ _ (by decide) (.linstls_skip _ _ rfl)
    (NaturalLiteral.levelAt L) (.lmax_same _)

theorem helperBelowSucc {G : Context} (nat : RecFacts G) (below : BelowFacts G) :
    NatAddHelper.BelowSuccAt G :=
  ⟨NatAddGo.residualAt L L NatAddPoint.motive NatAddHelper.predecessor,rfl,
    NatAddGo.belowSuccFvar below nat L L belowLevelOne (p := NatAddPoint.motive) rfl 1 N⟩

theorem pprodMkType : pprodContext.1.constType 8 2 (StructuralShape.pprodCtor 7) 0 :=
  .inr ⟨PProdBlock.ce,.tail _ (.head _),rfl,rfl,rfl⟩

theorem pprodParent : pprodContext.2.ctorOf 8 7 0 :=
  .inr ⟨PProdBlock.member,.head _,PProdBlock.ctor,rfl,rfl,rfl⟩

theorem pprodFields : pprodContext.2.ctorData 8 2 2 0 :=
  .inr ⟨PProdBlock.member,.head _,PProdBlock.ctor,.head _,rfl,rfl,rfl⟩

theorem pprodIndData : pprodContext.2.indData 7 2 0 1 0 :=
  .inr ⟨PProdBlock.member,.head _,rfl,rfl,rfl,rfl,rfl⟩

theorem matchZeroFacts : NatAddGo.ZeroFacts matchContext := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,by decide⟩
  · exact .inl (.inl (.inr ⟨member,.head _,Example.Natural.zeroCtor,rfl,rfl,rfl,rfl,rfl⟩))
  · exact .inl (.inl (.inr ⟨member,.head _,Example.Natural.zeroCtor,rfl,rfl,rfl⟩))
  · exact .inl (.inl (.inr ⟨member,.head _,Example.Natural.zeroCtor,.head _,rfl,rfl,rfl⟩))

theorem matchFamilyFacts : NatAddGo.FamilyFacts matchContext :=
  ⟨rfl,rfl,.inl (.inl (.inr ⟨member,.head _,rfl,rfl,rfl,rfl,rfl⟩))⟩

theorem punitUnit : pprodContext.1.constType 5 1 (.const 4 [U]) 0 :=
  .inl (.inr ⟨PUnitBlock.ce,.tail _ (.head _),rfl,rfl,rfl⟩)

end VLean.TermAdmission.NatAddWitness
