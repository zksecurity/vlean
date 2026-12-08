import Proof.CoreSoundness.SharedWitnessModel
import Proof.CoreSoundness.KWitness
import Proof.CoreSoundness.Agreements
import Proof.CoreSoundness.StringRowsWitness
import Proof.CoreSoundness.StringWitness
import Proof.CoreSoundness.QuotientConversion
import Proof.CoreSoundness.FamilyEmbedding
import Proof.TermAdmission.AgreementTransport
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness.SharedWitness
open VLean.Core VLean.Core.Examples
open SharedWitnessModel (target)
open VLean.TermAdmission (PublicationScope preserveAgreements)

private theorem extended {s ds names E} (ag : CoreSoundness.Agreements s ds names E)
    (keep : ∀ i, target.find? (names.constant i) = E.find? (names.constant i))
    (tables : ∀ i, target.findTable? (names.constant i) = E.findTable? (names.constant i)) :
    CoreSoundness.Agreements s ds names target :=
  preserveAgreements (present := fun _ => True) ag
    (by constructor <;> intros <;> first | trivial | exact ⟨trivial,trivial⟩)
    (fun i _ => keep i) (fun i _ => tables i)

private theorem kAg : CoreSoundness.Agreements KWitness.source KWitness.ds KWitness.names target := by
  apply extended KWitness.allAgreements
  all_goals intro i; rcases i with _ | _ | i <;> rfl

private theorem etaAg : CoreSoundness.Agreements EtaWitness.source EtaWitness.ds EtaWitness.names target := by
  apply extended EtaWitness.allAgreements
  all_goals intro i; rcases i with _ | _ | i <;> rfl

private theorem liftAg :
    CoreSoundness.Agreements Lift.source RecursorRows.emptyDeclarations Lift.names target := by
  apply extended (noFamilyRows QuotientLift.agrees (fun _ _ _ _ h => h.elim)
    QuotientLift.liftPins Recursive.QuotientConversion.indFacts)
  all_goals intro i; rcases i with _ | _ | _ | i <;> rfl

private theorem indAg :
    CoreSoundness.Agreements quotEnv RecursorRows.emptyDeclarations QuotientWitness.names target := by
  have lift := (show QuotientLiftAgreement quotEnv QuotientWitness.names from by
    constructor
    · rintro c _ ⟨_,h,lt,_,_,_⟩
      change c < 2 at lt
      have disj : c = 0 ∨ c = 1 := by omega
      rcases disj with rfl | rfl <;> cases h
    · rintro c _ ⟨_,addr,lt,_,_,_⟩
      change c < 2 at lt
      have disj : c = 0 ∨ c = 1 := by omega
      rcases disj with rfl | rfl
      · cases addr
      · rfl)
  apply extended (noFamilyRows QuotientWitness.agrees (fun _ _ _ _ h => h.elim) lift QuotientWitness.indPin)
  all_goals intro i; rcases i with _ | _ | i <;> rfl

private theorem literalAg :
    CoreSoundness.Agreements stringEnv RecursorRows.emptyDeclarations DataWitness.names target := by
  let old := DataWitness.agrees
  have ag : EnvironmentAgreement stringEnv DataWitness.names DataWitness.target := by
    constructor
    · intro c q t k cls nz _ _
      change 0 = k at cls
      omega
    · intro _ _ _ _ h; cases h
    · intro c q t b pin typed
      exact old.natCtorLookup c q t b pin (.inl typed)
    · intro c q t pin typed
      exact old.stringLookup c q t pin (.inl typed)
    · intro c a q pin h
      exact old.stringHead c a q pin ⟨h.1,.inl h.2⟩
    · intro c q t pin typed
      exact old.natLookup c q t pin (.inl typed)
    · intro c a q t typed
      exact old.typeLookup c a q t (.inl typed)
    · intro _ _ _ _ _ _ h; cases h
  apply extended (noFamilyRows ag (fun _ _ _ _ h => h.elim) (noLift (fun _ => rfl)) (noInd (fun _ => rfl)))
  all_goals intro i; unfold DataWitness.names; dsimp only; split <;> rfl

theorem witness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (env : ConLeche.Env), Nonempty (ConLeche.Model.EnvModel V env) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.UsesGuard s ds .opaqueHead e true ∧ Recursive.UsesIota s ds .k e out) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.UsesIota s ds .eta e out) ∧
      (∃ s ds names e out c v args, CoreSoundness.Agreements s ds names env ∧
        Spine e (.const c [.zero,v]) args ∧
        Recursive.Rooted (Recursive.FullRow s ds) (fun reads => Recursive.LiftStep s reads e out)) ∧
      (∃ s ds names e out, CoreSoundness.Agreements s ds names env ∧
        Recursive.Rooted (Recursive.FullRow s ds) (fun reads =>
          QuotientRows.Induction s (Recursive.Red reads) (Recursive.DefEq reads) e out)) ∧
      (∃ s ds names nat str, CoreSoundness.Agreements s ds names env ∧
        Core.Check s ds (.natLit 0) (.const nat []) ∧ Core.Check s ds (.strLit "") (.const str [])) := by
  refine ⟨target, SharedWitnessModel.modeled V, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_,_,_,_,_,kAg,⟨_,KWitness.opaqueGuardAt,fun _ h => h⟩,Recursive.kUsage KWitness.fires⟩
  · exact ⟨_,_,_,_,_,etaAg,Recursive.etaUsage EtaWitness.fires⟩
  · let args := [Lift.carrier,Lift.relation,propSort,Lift.fn,Lift.proofArg,
      [Lift.carrier,Lift.relation,Lift.proofArg].foldl Expr.app (.const 1 [.zero])]
    refine ⟨_,_,_,Lift.checkedCall,.app Lift.fn Lift.proofArg,0,.succ .zero,args,liftAg,?_⟩
    exact ⟨IotaWitness.spine 0 [.zero,.succ .zero] args,_,Recursive.liftBase QuotientLift.checkedRow,
      fun f h => Recursive.fullLegacy (Recursive.strengthenedBase_iff.mp h)⟩
  · exact ⟨_,_,_,_,_,indAg,_,QuotientRows.toInduction (QuotientWitness.callReduces _),fun _ h => h⟩
  · refine ⟨_,_,_,6,0,literalAg,?_,?_⟩
    · exact Recursive.baseFull (.check_nat _ 6 1 _ (by unfold natBounded; decide) rfl
        ⟨by decide,rfl,rfl,rfl⟩ StringWitness.literalSlots.1 ⟨rfl,rfl⟩)
    · exact Recursive.baseFull (.check_string _ 0 1 _ rfl
        ⟨by decide,rfl,rfl,rfl⟩ StringWitness.literalSlots ⟨rfl,rfl⟩)

end VLean.CoreSoundness.SharedWitness
