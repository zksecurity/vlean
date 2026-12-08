import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.FamilyEmbedding
import Proof.CoreSoundness.GuardConversion
import Proof.CoreSoundness.LocalData
import Proof.CoreSoundness.KWitness
import Proof.CoreSoundness.EtaWitness
import Proof.CoreSoundness.QuotientConversion
import Proof.CoreSoundness.ConversionWitness
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

namespace IotaWitness
open Recursive.NatConversion (projectionFacts bodyFacts structureFacts kFacts domainFacts)
theorem allAgreements : Agreements source ds names LiteralWitness.target :=
  ⟨agrees,projectionFacts,bodyFacts,structureFacts,recFacts,domainFacts,kFacts,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩

theorem succDomain : CoreSoundness.RecursorDomainAgreement succSource succDS names LiteralWitness.target := by
  constructor
  rintro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl ⟨rfl,rfl,rfl,rfl⟩
    ⟨_,rfl,rfl,rfl,rfl⟩ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩ rec ck sel us args major dom body lvls _ len _ peel head
  change some ConLeche.natRecA = _ at rec
  change some ConLeche.natSuccA = _ at ck
  cases rec; cases ck; cases sel
  match args,len with
  | [a,b,c],_ =>
    change some (ConLeche.Expr.forallE (.const ConLeche.natName []) _) = some (.forallE dom body) at peel
    cases peel; cases head; rfl

theorem succAll : Agreements succSource succDS names LiteralWitness.target := by
  refine ⟨succAgrees,?_,?_,?_,succFacts,succDomain,?_,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩
  · constructor; rintro _ _ _ _ _ _ ⟨_,_,_,h,_⟩; contradiction
  · rintro _ _ _ _ _ _ _ ⟨_,_,_,h,_⟩; contradiction
  · constructor; rintro _ _ ⟨_,_,_,h,_⟩; contradiction
  · intro _ _ _ _ _ _ h; cases h
theorem zeroUse : Recursive.UsesIota source ds .ordinary ((args ++ [Expr.const 1 []]).foldl Expr.app (.const 3 [u]))
    (args.foldl Expr.app (rhs u)) := by
  refine ⟨Recursive.legacy true _,?_,fun _ h => Recursive.fullLegacy h⟩
  apply Core.Recursive.IotaStep.red_iota _ _ row
  · exact ⟨rfl,rfl,spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact spine 1 [] []
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    exact .linsts_lam _ _ _ _ _ rfl (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
      (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ 0 rfl)))) (.linsts_skip _ _ rfl rfl)
  · apply Or.inl
    refine ⟨0,0,2,0,2,0,rt,.app (.bvar 3) (.bvar 0),Examples.typeSort,u,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.pi_tail_nil _,.lp_succ _⟩
    exact .pi_tail_step _ _ _ 3 (.pi_tail_step _ _ _ 2 (.pi_tail_step _ _ _ 1
      (.pi_tail_step _ _ _ 0 (.pi_tail_nil _))))
  · exact ⟨rfl,rfl⟩

theorem succUse : Recursive.UsesIota succSource succDS .succ ((args ++ [sx]).foldl Expr.app (.const 3 [u]))
    (.app (args.foldl Expr.app (rhsSucc u)) x) := by
  refine ⟨Recursive.legacy true _,?_,fun _ h => Recursive.fullLegacy h⟩
  apply Core.Recursive.IotaStep.red_iota_succ _ _ x sw
  · exact ⟨rfl,rfl,spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · rfl
  · apply VLean.Core.Induction.NatSafe.nat_safe_stuck (.const 2 []) x _ ⟨rfl,rfl⟩
    exact .stuck_succ 2 x x true rfl rfl rfl false (fun h => nomatch h) (fun _ => rfl)
      (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h)))
  · exact spine 2 [] [x]
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    change LInstS (rhsSucc (.param 0)) [u] (rhsSucc u)
    repeat' first | exact .linsts_skip _ _ rfl rfl | apply LInstS.linsts_lam _ _ _ _ _ rfl
                  | apply LInstS.linsts_pi _ _ _ _ _ rfl | apply LInstS.linsts_app _ _ _ _ _ rfl
                  | exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
                  | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _)
                      (.linstls_param _ _ _ (.lget_last [] _ _ rfl)))
  · apply Or.inl
    refine ⟨0,1,2,0,2,0,rt,.app (.bvar 3) (.bvar 0),Examples.typeSort,u,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.pi_tail_nil _,.lp_succ _⟩
    repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · exact ⟨rfl,rfl⟩

theorem manyUse : Recursive.UsesGuard source ds .many
    ((args ++ [Expr.fvar 0 (.const 0 [])]).foldl Expr.app (.const 3 [u])) true := by
  refine ⟨Recursive.legacy true source,?_,fun _ h => Recursive.fullLegacy h⟩
  have g := stuck
  cases g
  apply RecursorRows.GuardAt.stuck_rec <;> assumption

end IotaWitness

namespace AndWitness
theorem allAgreements : Agreements source ds names target :=
  ⟨agrees,projectionFacts,bodiesAgree,structureFacts,recFacts,domainFacts,kFacts,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩
end AndWitness

namespace StructureModel
def tables : RecursorRows.Declarations :=
  { RecursorRows.emptyDeclarations with toDeclarations := Examples.rowDeclarations.toDeclarations }

theorem allAgreements : Agreements source tables names target := by
  refine ⟨agrees,projectionFacts,bodiesAgree,structureFacts,?_,?_,?_,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩
  · constructor
    · intro _ _ _ _ _ h; cases h
    · rintro _ _ _ _ _ _ _ ⟨rfl,rfl,_⟩ ⟨_,rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
    · rintro _ _ _ ⟨_,rfl,_⟩; exact ⟨_,_,rfl⟩
    · intro _ _ _ _ _ _ _ _ _ _ h; cases h
  · constructor; intros; contradiction
  · intro _ _ _ _ _ _ h; cases h
end StructureModel

namespace KWitness
theorem allAgreements : Agreements source ds names target := by
  refine ⟨agrees,?_,?_,?_,recFacts,?_,kFacts,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩
  · constructor; rintro _ _ _ _ _ _ ⟨_,_,h,_⟩; contradiction
  · rintro _ _ _ _ _ _ _ ⟨_,_,h,_⟩; contradiction
  · constructor; rintro _ _ ⟨_,_,h,_⟩; contradiction
  · constructor
    rintro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl ⟨rfl,rfl,rfl,rfl⟩
      ⟨_,rfl,rfl,rfl,rfl⟩ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩ rec ck sel us args major dom body lvls ar len cl peel head
    change some ConLeche.eqRecA = _ at rec
    change some ConLeche.eqReflA = _ at ck
    cases rec; cases ck; cases sel
    match args,len,us,ar with
    | [a,b,m,h,i],_,[u,v],_ =>
      have ca := cl a (by simp)
      have cb := cl b (by simp)
      simp [ConLeche.piResidual,ConLeche.BasisDSL.piI,ConLeche.BasisDSL.pi,
        ConLeche.BasisDSL.ap2,ConLeche.BasisDSL.ap3,ConLeche.BasisDSL.bv,ConLeche.BasisDSL.cnst,
        ConLeche.Expr.instantiate1,ConLeche.Expr.instantiateLevelParams,AndWitness.unchanged ca,AndWitness.unchanged cb] at peel
      obtain ⟨rfl,rfl⟩ := peel
      cases head
      rfl
end KWitness

end VLean.CoreSoundness
