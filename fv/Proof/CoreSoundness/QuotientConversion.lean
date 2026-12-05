import Proof.CoreSoundness.RecursorConversion
import Proof.CoreSoundness.QuotientLift

set_option autoImplicit false
namespace VLean.Core.Recursive.QuotientConversion
open VLean.CoreSoundness
open VLean.Core VLean.Core.Examples VLean.Core.Examples.Lift
open ConLeche.Model

def ds : RecursorRows.Declarations where
  universeCount := fun _ => 0
  ctorOf := fun _ _ _ => False
  indData := fun _ _ _ _ _ => False
  ctorData := fun _ _ _ _ => False
  isInd := fun _ => false
  exprPrivate := fun _ => false
  recK := fun _ _ _ => False
  recItem := fun _ _ _ _ _ => False

theorem projectionFacts {n : Names} {env : ConLeche.Env} : ProjectionAgreement ds.toDeclarations n env := by
  constructor; intros; contradiction
theorem bodyFacts {n : Names} {env : ConLeche.Env} : ProjectionBodiesAgree ds.toDeclarations n env := by
  intro _ _ _ _ _ _ h; cases h
theorem structureFacts {n : Names} {env : ConLeche.Env} : StructureAgreement ds.toDeclarations n env := by
  constructor; intros; contradiction
theorem recFacts {env : ConLeche.Env} : RecursorAgreement source ds names env := by
  constructor
  · intro _ _ _ _ _ h; cases h
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
theorem domainFacts {env : ConLeche.Env} : RecursorDomainAgreement source ds names env := by
  constructor; intros; contradiction
theorem kFacts {env : ConLeche.Env} : RecursorKAgreement source ds names env := by
  intro _ _ _ _ _ h; cases h

theorem indFacts : QuotientIndAgreement source names := by
  constructor; rintro _ _ hd addr (⟨rfl,_⟩ | ⟨rfl,_⟩) <;> cases hd

private abbrev J := Full source ds
private def pre := [carrier,relation,propSort,fn,respects]
private def ctor := [carrier,relation,proofArg].foldl Expr.app (.const 1 [.zero])
private def w : QuotientRows.Row := ⟨0,1,2,2,[.zero],[.zero],pre ++ [ctor],pre,[],[carrier,relation,proofArg],
  ctor,ctor,fn,proofArg⟩
theorem fire : J (.red typedCall (.app fn proofArg)) := by
  apply deriveFull
  apply Core.Recursive.FullRowWith.lift
  apply QuotientRows.ReductionWith.red_quot_lift w .zero (.succ .zero)
  · exact ⟨rfl,rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,.inr ⟨rfl,rfl,rfl,rfl⟩⟩
  · rfl
  · exact .inl rfl
  · refine ⟨carrier,carrier,relation,relation,?_,?_,fun h => (h rfl).elim,?_,?_,fun h => (h rfl).elim⟩ <;> exact getOfLookup rfl
  · exact ⟨IotaWitness.spine _ _ _,rfl,rfl,getOfLookup rfl,.inl rfl,IotaWitness.spine _ _ _,rfl,getOfLookup rfl,rfl⟩
  · exact .inr ⟨carrier,carrier,getOfLookup rfl,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),fun h => (h rfl).elim⟩
  · exact ⟨rfl,rfl⟩

theorem equality : J (.defeq typedCall carrier true) := by
  have red : J (.red typedCall carrier) := baseFull (.red_trans _ _ _ fire (beta rfl (by decide) ⟨rfl,rfl⟩) ⟨rfl,rfl⟩)
  exact baseFull (.defeq_red _ _ _ true true false red (fun h => nomatch h) (fun _ => rfl)
    (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨rfl,rfl,.inr rfl⟩)

theorem checks : J (.check (.app (.fvar 4 (.pi carrier propSort)) (.fvar 3 typedCall)) propSort) :=
  baseFull (.check_app _ _ _ carrier propSort typedCall _ (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (.inl rfl) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)) (fun _ => equality) (.inst_skip _ _ _ rfl (by decide)) ⟨rfl,rfl⟩)

end VLean.Core.Recursive.QuotientConversion
