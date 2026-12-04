import Proof.CoreSoundness.RecursorConversion
import ConLeche.Model.IndTier

set_option autoImplicit false
namespace VLean.CoreSoundness.AndWitness
open VLean.Core ConLeche.Model
open VLean.CoreSoundness.Recursive (Full baseFull deriveFull openOne openInst)

def names : Names := ⟨fun c => match c with
  | 0 => ConLeche.andName | 1 => ConLeche.andIntroName | _ => ConLeche.andRecName,
  fun _ => ConLeche.BasisDSL.uN⟩
def prop := Expr.sort .zero
def andApp (a b : Expr) := Expr.app (.app (.const 0 []) a) b
def mk (a b l r : Expr) := [a,b,l,r].foldl Expr.app (.const 1 [])
def ft := Expr.pi prop (.pi prop prop)
def ct := Expr.pi prop (.pi prop (.pi (.bvar 1) (.pi (.bvar 1) (andApp (.bvar 3) (.bvar 2)))))
def motiveTy (u : Level) := Expr.pi (andApp (.bvar 1) (.bvar 0)) (.sort u)
def minorTy := Expr.pi (.bvar 2) (.pi (.bvar 2) (.app (.bvar 2) (mk (.bvar 4) (.bvar 3) (.bvar 1) (.bvar 0))))
def rt (u : Level) := Expr.pi prop (.pi prop (.pi (motiveTy u) (.pi minorTy
  (.pi (andApp (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))
def rhs (u : Level) := Expr.lam prop (.lam prop (.lam (motiveTy u) (.lam minorTy
  (.lam (.bvar 3) (.lam (.bvar 3) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))))
def ind := ConLeche.ConstantInfo.indInfo ConLeche.andRaw.toConstantVal
  {eta := true,all := [ConLeche.andName], nparams := 2, ctors := [ConLeche.andIntroName]}
def table : ConLeche.ProjTable := ⟨ConLeche.andName,[],2,ConLeche.andIntroName,2,#[.bvar 2,.bvar 1]⟩
def target : ConLeche.Env := ⟨[ConLeche.andRecRaw,ConLeche.andIntroRaw,ind],[table]⟩
def block := ConLeche.Declaration.indDecl ConLeche.andPin 2
def source : Environment := { Examples.natEnv with
  kind := fun c => if c = 1 then .ctorSlot else if c = 2 then .recursorSlot else .other
  natAddress := fun _ => false
  recData := fun r p i q => r = 2 ∧ p = 4 ∧ i = 0 ∧ q = 3
  constType := fun c ar t p => p = 3 ∧ ((c = 2 ∧ ar = 1 ∧ t = rt (.param 0)) ∨
    (c = 0 ∧ ar = 0 ∧ t = ft) ∨ (c = 1 ∧ ar = 0 ∧ t = ct)) }

def ds : RecursorRows.Declarations := { IotaWitness.ds with
  universeCount := fun c => if c = 2 then 1 else 0
  ctorData := fun k np nf q => k = 1 ∧ np = 2 ∧ nf = 2 ∧ q = 3
  indData := fun c np ni nc rf => c = 0 ∧ np = 2 ∧ ni = 0 ∧ nc = 1 ∧ rf = 0
  recItem := fun r j f k body => r = 2 ∧ j = 0 ∧ f = 2 ∧ k = 1 ∧ body = rhs (.param 0) }

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro _ _ _ k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨h,_⟩; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨ConLeche.andRecRaw,rfl,rfl,by decide,rfl⟩
    · exact ⟨ind,rfl,rfl,.nil,rfl⟩
    · exact ⟨ConLeche.andIntroRaw,rfl,rfl,.nil,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

theorem recFacts : RecursorAgreement source ds names target := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨_,_,_,rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ _ _ cv mi rp ik rs ⟨rfl,rfl,rfl,rfl,rfl⟩ rec
    change some ConLeche.andRecRaw = _ at rec
    cases rec
    refine ⟨_,rfl,rfl,rfl,?_⟩
    rintro _ _ cc np nf cf caps ⟨_,rfl,rfl⟩ ck fam us xs
    change some ConLeche.andIntroRaw = _ at ck
    change some ind = _ at fam
    cases ck; cases fam; rfl

theorem kFacts : RecursorKAgreement source ds names target := by
  rintro _ _ _ _ _ _ h; contradiction

theorem projectionFacts : ProjectionAgreement ds.toDeclarations names target := by
  constructor
  rintro _ _ _ _ _ _ ⟨rfl,rfl,_,_,rfl⟩ ⟨rfl,_,_⟩ ⟨_,_,rfl,rfl⟩
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
theorem structureFacts : StructureAgreement ds.toDeclarations names target := by
  constructor; rintro _ _ ⟨rfl,_⟩ cv caps h
  change some ind = _ at h
  cases h; rfl

theorem unchanged {a v : ConLeche.Expr} {d : Nat} (h : a.looseBVarsBounded 0 = true) :
    a.instantiate1 v d = a := ConLeche.Expr.instantiate1_eq_self (by
      rw [ConLeche.Expr.looseBVarsBounded_iff] at h ⊢; omega)

theorem domainFacts : Recursive.RecursorDomainAgreement source ds names target := by
  constructor
  rintro r k j nf rhs c ord np fields q p i rank cv ik rules cc count rl ⟨rfl,rfl,rfl,rfl⟩
    ⟨_,rfl,rfl,rfl,rfl⟩ ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩ rec ck sel us args major dom body lvls _arity len cl peel head
  change some ConLeche.andRecRaw = _ at rec
  change some ConLeche.andIntroRaw = _ at ck
  cases rec; cases ck; cases sel
  match args, len with
  | [a,b,m,h],_ =>
    have ca := cl a (by simp)
    have cb := cl b (by simp)
    simp [ConLeche.piResidual,ConLeche.BasisDSL.piI,ConLeche.BasisDSL.pi,
      ConLeche.BasisDSL.ap2,ConLeche.BasisDSL.bv,ConLeche.BasisDSL.cnst,
      ConLeche.Expr.instantiate1,ConLeche.Expr.instantiateLevelParams,unchanged ca,unchanged cb] at peel
    obtain ⟨rfl,rfl⟩ := peel
    cases head
    simp [ConLeche.recFireComparands,ConLeche.BasisDSL.rule,ConLeche.Expr.getAppArgs]

theorem bodiesAgree : ProjectionBodiesAgree ds.toDeclarations names target := by
  rintro _ _ _ _ _ _ ⟨rfl,rfl,_⟩ ⟨_,rfl,_,_,rfl⟩ ⟨_,_,rfl,rfl⟩ tbl cv np nf T found ck
  change some table = _ at found
  change some ConLeche.andIntroRaw = _ at ck
  cases found; cases ck
  intro i hi us ps x hu hp cx cps a b residual
  obtain rfl : us = [] := List.length_eq_zero_iff.mp hu
  match ps,hp with
  | [A,B],_ =>
    have ca := cps A (by simp)
    have cb := cps B (by simp)
    have idx : i = 0 ∨ i = 1 := by omega
    rcases idx with rfl | rfl
    all_goals
      simp [ConLeche.piResidual,ConLeche.etaProjs,ConLeche.BasisDSL.piI,ConLeche.BasisDSL.pi,
        ConLeche.BasisDSL.ap2,ConLeche.BasisDSL.bv,ConLeche.BasisDSL.cnst,
        ConLeche.Expr.instantiate1,ConLeche.Expr.instantiateLevelParams,unchanged ca,unchanged cb] at residual
      obtain ⟨rfl,rfl⟩ := residual
    · change (ConLeche.Expr.bvar 2).instantiateList [x,B,A] = A
      rw [ConLeche.Expr.instantiateList]; simpa using (ConLeche.Expr.instantiateList_eq_self (vs := [x,B]) ca)
    · change (ConLeche.Expr.bvar 1).instantiateList [x,B,A] = B
      rw [ConLeche.Expr.instantiateList]; simpa using (ConLeche.Expr.instantiateList_eq_self (vs := [x]) cb)

def a := Expr.fvar 0 prop
def b := Expr.fvar 1 prop
def l := Expr.fvar 2 a
def r := Expr.fvar 3 b
def fam := andApp a b
def major := mk a b l r
def u := Level.succ (.succ .zero)
def params := [a,b,Expr.lam fam (.sort (.succ .zero)),Expr.lam a (.lam b prop)]
def call := (params ++ [major]).foldl Expr.app (.const 2 [u])
def result := [l,r].foldl Expr.app (params.foldl Expr.app (rhs u))
def row : RecursorRows.Row := ⟨2,1,3,0,[u],[],params,[],[],major,major,[a,b],[l,r],rhs (.param 0),rhs u⟩

private abbrev J := Full source ds
local macro "universeCert" : tactic => `(tactic|
  repeat' first | exact .linst_skip _ _ rfl rfl | apply LInst.linst_pi _ _ _ _ _ rfl
                | exact .linst_sort _ _ _ rfl (.linstl_param _ _ _ (.lget_last [] _ _ rfl)))
local macro "peelAny" : tactic => `(tactic|
  repeat' first | apply Recursive.PeelArgs.step _ _ _ _ _ _ trivial (openInst _ _ _ rfl (by decide)) | exact .nil _)
local macro "peelChecked" : tactic => `(tactic|
  repeat' first | (apply Recursive.PeelArgs.step _ _ _ _ _ _ ⟨_,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),fun h => (h rfl).elim⟩
                    (openInst _ _ _ rfl (by decide))) | exact .nil _)

theorem certificate : Recursive.IotaCertificate source ds J row := by
  refine ⟨0,0,3,rt (.param 0),.app (.bvar 2) (.bvar 0),rt u,fam,.app (.lam fam (.sort (.succ .zero))) (.bvar 0),ct,ct,fam,[],[a,b],[],[],[],.const 0 [],
    ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩,?_,?_,?_,IotaWitness.spine 0 [] [a,b],
    rfl,.inl rfl,.cons (fun h => (h rfl).elim) (.cons (fun h => (h rfl).elim) .nil),
    ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩,.linst_skip _ _ rfl rfl,?_,(fun ne => (ne rfl).elim)⟩
  · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _
  · universeCert
  · peelAny
  · peelChecked

theorem fires : J (.red call result) := by
  apply deriveFull
  apply Core.Recursive.FullRowWith.iota
  apply RecursorRows.ReductionWith.red_iota _ _ row
  · exact ⟨rfl,rfl,IotaWitness.spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact IotaWitness.spine 1 [] [a,b,l,r]
  · refine ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    repeat' first | exact .linsts_skip _ _ rfl rfl | apply LInstS.linsts_lam _ _ _ _ _ rfl
                  | apply LInstS.linsts_pi _ _ _ _ _ rfl
                  | exact .linsts_sort _ _ _ rfl (.linstls_param _ _ _ (.lget_last [] _ _ rfl))
  · exact .inr certificate
  · exact ⟨rfl,rfl⟩

private theorem familyType : Full source ds (.infer fam prop) := by
  apply baseFull
  apply Core.Recursive.BaseRow.infer_app _ _ (.pi prop prop) prop prop _
  · apply baseFull
    apply Core.Recursive.BaseRow.infer_app _ _ ft prop (.pi prop prop) _
    · exact baseFull (.infer_const 0 0 3 [] ft ft rfl ⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩ (.linsts_skip _ _ rfl rfl) ⟨rfl,rfl⟩)
    · exact .inl rfl
    · exact .inst_skip _ _ _ rfl (by decide)
    · exact ⟨rfl,rfl⟩
  · exact .inl rfl
  · exact .inst_skip _ _ _ rfl (by decide)
  · exact ⟨rfl,rfl⟩

private theorem guard (i : Nat) (hi : i < 2) : ProjectionGuard (Core.Recursive.Infer J)
    (Core.Recursive.Red J) ct [] 2 i := by
  refine ⟨ct,.linst_skip _ _ rfl rfl,?_⟩
  intro j hj
  have two : j = 0 ∨ j = 1 := by omega
  rcases two with rfl | rfl
  · refine ⟨a,.pi b fam,?_,fun _ => ⟨prop,.zero,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,rfl⟩⟩
    repeat' first | apply OpenProjectionBinders.bind _ _ _ _ _ _ (openInst _ _ _ rfl (by decide)) | exact .done _ _
  · refine ⟨b,fam,?_,fun _ => ⟨prop,.zero,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,rfl⟩⟩
    repeat' first | apply OpenProjectionBinders.bind _ _ _ _ _ _ (openInst _ _ _ rfl (by decide)) | exact .done _ _

def subj := Expr.fvar 4 fam
private theorem cursor : ProjectionRows.Cursor (Core.Recursive.Infer J) (Core.Recursive.Red J)
    0 subj 2 true ct [a,b] (.pi a (.pi b fam)) := by
  apply ProjectionRows.Cursor.proj_cursor_param [a] b
  · apply ProjectionRows.Cursor.proj_cursor_param [] a
    · exact .proj_cursor_nil
    · decide
    · exact openInst _ _ _ rfl (by decide)
  · decide
  · exact openInst _ _ _ rfl (by decide)

theorem secondProjection : Full source ds (.check (.proj 0 1 subj) b) := by
  apply deriveFull
  apply Core.Recursive.FullRowWith.core
  apply Core.Recursive.RowWith.check_proj
  · apply projectionView.mpr
    refine ⟨fam,fam,ct,ct,ft,1,2,3,0,3,2,[],[a,b],[.proj 0 0 subj],.zero,rfl,by decide,⟨rfl,rfl,rfl⟩,
      IotaWitness.spine 0 [] [a,b],rfl,.linsts_skip _ _ rfl rfl,baseFull (.check_fvar _ _ ⟨rfl,rfl⟩),
      .inl rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩,
      ?_,trivial,⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩,.inr (guard 1 (by decide))⟩
    · apply ProjectionRows.Result.proj_result_proof _ fam ⟨prop,.zero,familyType,.inl rfl,rfl⟩
      · exact .proj_cursor_proof [a,b] _ _ _ cursor (by decide) rfl
          ⟨prop,.zero,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,rfl⟩ (.inst_skip _ _ _ rfl (by decide))
      · exact ⟨prop,.zero,baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem stuckOne : RecursorRows.GuardAt source ds (Core.Recursive.buses ds J) .one
    ((params ++ [subj]).foldl Expr.app (.const 2 [u])) true := by
  exact .stuck_rec_one _ subj subj fam prop prop 2 0 2 0 1 2 3 0
    ⟨rfl,[u],_,params,[],[],3,IotaWitness.spine _ _ _,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,.inl rfl⟩
    (baseFull (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h))))
    ⟨fam,[],[a,b],baseFull (.infer_fvar _ _ ⟨rfl,rfl⟩),.inl rfl,IotaWitness.spine 0 [] [a,b],rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    ⟨rfl,rfl,rfl⟩ rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) (fun _ => familyType) (fun _ => rfl) (.inl rfl) (fun _ => rfl)

theorem computes : Full source ds (.red call prop) :=
  baseFull (.red_trans _ _ _ fires (Recursive.betaChainRow (k := 7) rfl rfl) ⟨rfl,rfl⟩)

end VLean.CoreSoundness.AndWitness
