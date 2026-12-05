import Proof.CoreSoundness.TermScope
import Proof.CoreSoundness.AgreementConstruction
import Proof.CoreSoundness.FamilyInduction
import Proof.CoreSoundness.IotaWitness
import ConLeche.Model.IndTier

set_option autoImplicit false
namespace VLean.CoreSoundness.EtaWitness
open VLean.Core ConLeche.Model

private def fn : ConLeche.Name := .str .anonymous "U"
private def kn := fn.str "u"
private def rn := fn.str "rec"
private def vn : ConLeche.Name := .str .anonymous "v"
def names : Names := ⟨fun c => match c with | 0 => fn | 1 => kn | _ => rn,fun _ => vn⟩
private def U := Expr.const 0 []
private def unit := Expr.const 1 []
private def mt (v : Level) := Expr.pi U (.sort v)
private def minor := Expr.app (.bvar 0) unit
private def rest := Expr.app (.bvar 2) (.bvar 0)
private def rt := Expr.pi (mt (.param 0)) (.pi minor (.pi U rest))
private def rhs (v : Level) := Expr.lam (mt v) (.lam minor (.bvar 0))
private def one := Level.succ .zero
private def args := [Expr.lam U U,unit]
private def major := Expr.fvar 0 U

private def cv : ConLeche.ConstantVal := ⟨fn,[],.sort (.succ .zero)⟩
private def ctor : ConLeche.ConstantInfo := .ctorInfo ⟨kn,[],.const fn []⟩ 0 0 fn
private def recDecl : ConLeche.ConstantInfo :=
  .recInfo ⟨rn,[vn],term names id rt⟩ 2 2 false [⟨kn,0,.plain,term names id (rhs (.param 0))⟩]
def block : ConLeche.Declaration := .indDecl [.indInfo cv {},ctor,recDecl] 0
private def ind : ConLeche.ConstantInfo := .indInfo cv {eta := true,all := [fn],ctors := [kn],neverZero := true}
private def table : ConLeche.ProjTable := ⟨fn,[],0,kn,0,#[]⟩
def target : ConLeche.Env := ⟨[recDecl,ctor,ind],[table]⟩

attribute [local cbv_eval] Std.HashMap.isEmpty_insert ConLeche.whnfCore_unfold ConLeche.whnf_unfold
  ConLeche.inferTypeCore_unfold ConLeche.inferTypeIO_unfold ConLeche.isDefEqCore_unfold

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem accepted : ConLeche.checkDeclsPure .verified (ConLeche.pureOps .verified) [] [block] =
    .ok target := by cbv

theorem modeled (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) :=
  (checkDeclsPure_inv (indTier (V := V)) accepted).nonempty

def source : Environment := { Examples.natEnv with
  kind := fun c => if c = 1 then .ctorSlot else if c = 2 then .recursorSlot else .other
  natAddress := fun _ => false
  recData := fun r p i q => r = 2 ∧ p = 2 ∧ i = 0 ∧ q = 3
  constType := fun c ar t p => p = 3 ∧ ((c = 2 ∧ ar = 1 ∧ t = rt) ∨
    (c = 0 ∧ ar = 0 ∧ t = Examples.typeSort)) }

def ds : RecursorRows.Declarations := { IotaWitness.ds with
  universeCount := fun c => if c = 2 then 1 else 0
  ctorData := fun k np nf q => k = 1 ∧ np = 0 ∧ nf = 0 ∧ q = 3
  indData := fun c np ni nc rf => c = 0 ∧ np = 0 ∧ ni = 0 ∧ nc = 1 ∧ rf = 0
  recItem := fun r j f k body => r = 2 ∧ j = 0 ∧ f = 0 ∧ k = 1 ∧ body = rhs (.param 0) }

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro _ _ _ k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨h,_⟩; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨recDecl,rfl,rfl,by decide,rfl⟩
    · exact ⟨ind,rfl,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

theorem recFacts : RecursorAgreement source ds names target := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨_,_,_,rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ _ _ cv mi rp ik rs ⟨rfl,rfl,rfl,rfl,rfl⟩ found
    change some recDecl = _ at found
    cases found
    refine ⟨_,rfl,rfl,rfl,?_⟩
    rintro _ _ cc np nf cf caps ⟨_,rfl,rfl⟩ ck fam us xs
    change some ctor = _ at ck
    change some ind = _ at fam
    cases ck; cases fam; rfl

theorem projectionFacts : ProjectionAgreement ds.toDeclarations names target := by
  constructor
  rintro _ _ _ _ _ _ _ ⟨rfl,rfl,_⟩ ⟨_,rfl,rfl,rfl⟩
  exact ⟨table,rfl,rfl,rfl,rfl,rfl⟩

theorem structureFacts : StructureAgreement ds.toDeclarations names target := by
  constructor
  rintro _ _ ⟨rfl,_⟩ cv caps h
  change some ind = _ at h
  cases h; rfl

private def row : RecursorRows.Row := ⟨2,1,3,0,[one],[],args,[],[],major,unit,[],[],rhs (.param 0),rhs one⟩

theorem fires : IotaEtaReduction source ds ((args ++ [major]).foldl Expr.app (.const 2 [one]))
    (args.foldl Expr.app (rhs one)) := by
  apply IotaEtaReduction.red_iota_eta _ _ major row
  · exact ⟨rfl,rfl,IotaWitness.spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · apply EtaFabrication.eta_major major unit U U 0 1 [] [] []
    · exact ⟨IotaWitness.spine 1 [] [],⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,3,⟨rfl,rfl,rfl,rfl⟩⟩
    · exact IotaWitness.spine 0 [] []
    · exact .infer_fvar _ _ ⟨rfl,rfl⟩
    · exact .inl rfl
    · exact .eta_fields_nil
    · exact .eta_data _ ⟨Examples.typeSort,one,.infer_const 0 0 3 [] Examples.typeSort _ rfl
        ⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩,.inl rfl,rfl⟩
    · rfl
  · exact .stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h))
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact IotaWitness.spine 1 [] []
  · exact ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,.linsts_lam _ _ _ _ _ rfl
      (.linsts_pi _ _ _ _ _ rfl (.linsts_skip _ _ rfl rfl)
        (.linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ 0 rfl)))) (.linsts_skip _ _ rfl rfl),rfl⟩
  · exact ⟨0,0,3,0,3,0,rt,rest,Examples.typeSort,one,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,
      ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,.pi_tail_step _ _ _ 2 (.pi_tail_step _ _ _ 1 (.pi_tail_step _ _ _ 0 (.pi_tail_nil _))),
      ⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.pi_tail_nil _,.lp_succ _⟩
  · exact ⟨rfl,rfl⟩

theorem callScope : TermScoped (fun i => i < 1) ((args ++ [major]).foldl Expr.app (.const 2 [one])) := by
  simp [args,major,unit,U,TermScoped,Expr.lbr,Expr.fvb]

theorem unitEquality : StructureEquality source ds.toDeclarations .unit (.fvar 0 U) (.fvar 1 U) true := by
  have head (i : Nat) : Spine (.fvar i U) (.fvar i U) [] := .spine_head _ (fun _ _ h => nomatch h)
  have noDelta (i : Nat) : StructureRows.DeltaFree source (.fvar i U) := ⟨_,[],head i,trivial⟩
  have normal (i : Nat) : Normal source (.fvar i U) 2 :=
    .normal_stuck _ _ true (.inr rfl) (.stuck_fvar _ _ _ [] rfl (head i))
  exact .defeq_unit _ _ U U U 0 1 3 [] [] true true (noDelta 0) (noDelta 1)
    rfl (IotaWitness.spine 0 [] []) ⟨rfl,rfl,rfl⟩ (.infer_fvar _ _ ⟨rfl,rfl⟩)
    (.inl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ (.infer_fvar _ _ ⟨rfl,rfl⟩)
    (by simp) (normal 0) (normal 1) (fun h => nomatch h) ⟨rfl,rfl,.inr rfl⟩

theorem allAgreements : CoreSoundness.Agreements source ds names target := by
  refine ⟨agrees,projectionFacts,?_,structureFacts,recFacts,?_,?_,noLift (fun _ => rfl),noInd (fun _ => rfl)⟩
  · rintro _ _ _ _ _ _ _ _ ⟨_,_,rfl,_⟩ _ _ _ _ _ _ _ _ i hi
    omega
  · constructor
    rintro r k j nf rh c ord np fields q p i rank cv ik rules cc count rule ⟨rfl,rfl,rfl,rfl⟩
      ⟨_,rfl,rfl,rfl,rfl⟩ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩ rec ck sel us args major dom body lvls ar len cl peel head
    change some recDecl = _ at rec
    change some ctor = _ at ck
    cases rec; cases ck; cases sel
    match args,len with
    | [a,b],_ =>
      change some (ConLeche.Expr.forallE (.const fn []) _) = some (.forallE dom body) at peel
      cases peel; cases head; rfl
  · rintro _ _ _ _ _ _ h; cases h

end VLean.CoreSoundness.EtaWitness
