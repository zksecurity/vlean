import Proof.CoreSoundness.TermScope
import Proof.CoreSoundness.FamilyInduction
import Proof.CoreSoundness.RecursorConversion
import Spec.CoreSoundness.Agreements.RecursorK
import Proof.CoreSoundness.IotaWitness
import ConLeche.Model.BasisEq
import ConLeche.Model.Fold

set_option autoImplicit false
namespace VLean.CoreSoundness.KWitness
open VLean.Core ConLeche.Model

private def prop := Expr.sort .zero
private def one := Level.succ .zero
def val := Expr.pi prop (.pi (.bvar 0) (.bvar 1))
private def eqE (u : Level) (α a b : Expr) := Expr.app (.app (.app (.const 0 [u]) α) a) b
private def reflE (u : Level) (α a : Expr) := Expr.app (.app (.const 1 [u]) α) a
private def eqTy (u : Level) := Expr.pi (.sort u) (.pi (.bvar 0) (.pi (.bvar 1) prop))
private def reflTy (u : Level) := Expr.pi (.sort u) (.pi (.bvar 0) (eqE u (.bvar 1) (.bvar 0) (.bvar 0)))
private def motiveTy (u v : Level) := Expr.pi (.bvar 1) (.pi (eqE u (.bvar 2) (.bvar 1) (.bvar 0)) (.sort v))
private def minorTy (u : Level) := Expr.app (.app (.bvar 0) (.bvar 1)) (reflE u (.bvar 2) (.bvar 1))
private def rhs (u v : Level) := Expr.lam (.sort u) (.lam (.bvar 0) (.lam (motiveTy u v) (.lam (minorTy u) (.bvar 0))))
private def endTy := Expr.app (.app (.bvar 3) (.bvar 1)) (.bvar 0)
private def recTy := Expr.pi (.sort (.param 1)) (.pi (.bvar 0) (.pi (motiveTy (.param 1) (.param 0))
  (.pi (minorTy (.param 1)) (.pi (.bvar 3) (.pi (eqE (.param 1) (.bvar 4) (.bvar 3) (.bvar 0)) endTy)))))
def args := [prop,val,Expr.lam prop (.lam (eqE one prop val (.bvar 0)) prop),val]
def family := eqE one prop val val
private def major := Expr.fvar 0 family
private def fab := reflE one prop val
def call := (args ++ [val,major]).foldl Expr.app (.const 2 [one,one])
def target := eqEnv₃ ConLeche.Env.empty

def names : Names := ⟨fun c => match c with
  | 0 => ConLeche.eqName | 1 => ConLeche.eqReflName | _ => ConLeche.eqName.str "rec",
  fun i => .num .anonymous i⟩

def source : Environment := { Examples.natEnv with
  kind := fun c => if c = 1 then .ctorSlot else if c = 2 then .recursorSlot else .other
  natAddress := fun _ => false
  recData := fun r p i q => r = 2 ∧ p = 4 ∧ i = 1 ∧ q = 3
  constType := fun c ar t p => p = 3 ∧ ((c = 2 ∧ ar = 2 ∧ t = recTy) ∨
    (c = 0 ∧ ar = 1 ∧ t = eqTy (.param 0)) ∨ (c = 1 ∧ ar = 1 ∧ t = reflTy (.param 0))) }

def ds : RecursorRows.Declarations := { IotaWitness.ds with
  universeCount := fun c => if c = 2 then 2 else 1
  ctorData := fun k np nf q => k = 1 ∧ np = 2 ∧ nf = 0 ∧ q = 3
  recK := fun r np q => r = 2 ∧ np = 2 ∧ q = 3
  recItem := fun r j f k body => r = 2 ∧ j = 0 ∧ f = 0 ∧ k = 1 ∧ body = rhs (.param 1) (.param 0)
  indData := fun c np ni nc rf => c = 0 ∧ np = 2 ∧ ni = 1 ∧ nc = 1 ∧ rf = 0 }

theorem model (V : Type _) [ConLeche.SetTheory V] : Nonempty (EnvModel V target) := by
  obtain ⟨_,m,_,_⟩ := declBasisEq consTransport (EnvModel.empty (V := V)) (env₃ := target) ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨m⟩

theorem agrees : EnvironmentAgreement source names target := by
  constructor
  · intro _ _ _ k cls _ _; change (0 : Nat) = k at cls; omega
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨h,_⟩; cases h
  · intro _ _ _ h; cases h
  · rintro _ _ _ _ ⟨rfl,⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨ConLeche.eqRecA,rfl,rfl,by decide,rfl⟩
    · exact ⟨ConLeche.eqI,rfl,rfl,by decide,rfl⟩
    · exact ⟨ConLeche.eqReflA,rfl,rfl,by decide,rfl⟩
  · intro _ _ _ _ _ _ h; contradiction

theorem recFacts : RecursorAgreement source ds names target := by
  constructor
  · rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩; exact ⟨_,_,_,rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨_,rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨_,_,rfl⟩
  · rintro _ _ _ _ _ cv mi rp ik rs ⟨rfl,rfl,rfl,rfl,rfl⟩ found
    change some ConLeche.eqRecA = _ at found
    cases found
    refine ⟨_,rfl,rfl,rfl,?_⟩
    rintro _ _ cc np nf cf caps ⟨_,rfl,rfl⟩ ck fam us xs
    change some ConLeche.eqReflA = _ at ck
    change some ConLeche.eqI = _ at fam
    cases ck; cases fam; rfl

theorem kFacts : RecursorKAgreement source ds names target := by
  rintro _ _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ _ cv ik rules found
  change some ConLeche.eqRecA = _ at found
  cases found; rfl

private def row : RecursorRows.Row :=
  ⟨2,1,3,0,[one,one],[one],args,[val],[],major,fab,[prop,val],[],rhs (.param 1) (.param 0),rhs one one⟩

local macro "level_sub" : tactic => `(tactic|
  first | exact .linstls_param _ _ _ (.lget_last [] one 0 rfl)
        | exact .linstls_param _ _ _ (.lget_last [one] one 1 rfl)
        | exact .linstls_param _ _ _ (.lget_prev [one] one one 0 (by decide) (.lget_last [] one 0 rfl)))
local syntax "univ_sub" : tactic
local macro_rules | `(tactic| univ_sub) => `(tactic|
  first | exact .linsts_skip _ _ rfl rfl
        | exact .linsts_sort _ _ _ rfl (by level_sub)
        | exact .linsts_const _ _ _ _ rfl (.linstas_snoc [] [] _ _ _ (.linstas_nil _) (by level_sub))
        | apply LInstS.linsts_app <;> first | rfl | univ_sub
        | apply LInstS.linsts_pi <;> first | rfl | univ_sub
        | apply LInstS.linsts_lam <;> first | rfl | univ_sub)
local syntax "term_sub" : tactic
local macro_rules | `(tactic| term_sub) => `(tactic|
  first | exact .inst_skip _ _ _ rfl (by decide)
        | exact .inst_var _ _ _ _ rfl (by decide) (by decide) (.get_last [] _ 0 rfl)
        | apply Inst.inst_app <;> first | rfl | term_sub
        | apply Inst.inst_pi <;> first | rfl | term_sub)

private theorem sortOfFamily : Infer source family prop := by
  have head : Infer source (.const 0 [one]) (eqTy one) :=
    .infer_const 0 1 3 _ (eqTy (.param 0)) _ rfl ⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩ (by univ_sub) ⟨rfl,rfl⟩
  have h₁ : Infer source (.app (.const 0 [one]) prop) (.pi prop (.pi prop prop)) :=
    .infer_app _ _ _ _ _ _ head (.inl rfl) (by term_sub) ⟨rfl,rfl⟩
  have h₂ : Infer source (.app (.app (.const 0 [one]) prop) val) (.pi prop prop) :=
    .infer_app _ _ _ _ _ _ h₁ (.inl rfl) (by term_sub) ⟨rfl,rfl⟩
  exact .infer_app _ _ _ _ _ _ h₂ (.inl rfl) (by term_sub) ⟨rfl,rfl⟩

private theorem typeOfFab : Infer source fab family := by
  have head : Infer source (.const 1 [one]) (reflTy one) :=
    .infer_const 1 1 3 _ (reflTy (.param 0)) _ rfl ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩ (by univ_sub) ⟨rfl,rfl⟩
  have h₁ : Infer source (.app (.const 1 [one]) prop) (.pi prop (eqE one prop (.bvar 0) (.bvar 0))) :=
    .infer_app _ _ _ _ _ _ head (.inl rfl) (by term_sub) ⟨rfl,rfl⟩
  exact .infer_app _ _ _ _ _ _ h₁ (.inl rfl) (by term_sub) ⟨rfl,rfl⟩

theorem fires : IotaKReduction source ds call (args.foldl Expr.app (rhs one one)) := by
  have it : Infer source major family := .infer_fvar _ _ ⟨rfl,rfl⟩
  have sh : Spine fab (.const 1 [one]) [prop,val] := IotaWitness.spine 1 [one] [prop,val]
  have eq : DefEq source major fab true := .defeq_irrel _ _ family prop family .zero true true
    (by decide) (by decide) it sortOfFamily (.inl rfl) rfl typeOfFab (fun h => (h rfl).elim)
    (.normal_stuck _ _ true (.inl rfl) (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h))))
    (.normal_shape _ _ (.inl rfl) (.shape_const _ _ _ _ sh rfl (by decide) (by decide))) ⟨rfl,rfl,.inr rfl⟩
  apply IotaKReduction.red_iota_k (s := source) (ds := ds) _ _ row _ _ _ _ _ family family 0 [val] it (.inl rfl)
    (fun _ => eq) rfl ⟨rfl,rfl,rfl⟩ _ rfl rfl _ 3 ⟨rfl,rfl,rfl,rfl⟩ recTy endTy _
    _ prop sortOfFamily ⟨.zero,.inl rfl,rfl⟩ ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl,IotaWitness.spine _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact sh
  · exact ⟨rfl,rfl,rfl⟩
  · rfl
  · exact IotaWitness.spine 0 [one] [prop,val,val]
  · exact ⟨rfl,rfl,by decide,⟨rfl,rfl,rfl,rfl,rfl⟩,by univ_sub,rfl⟩
  · exact ⟨rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  · repeat' first | apply PiTail.pi_tail_step | exact .pi_tail_nil _

theorem callScope : TermScoped (fun i => i < 1) call := by
  simp [call,args,major,family,val,prop,eqE,one,TermScoped,Expr.lbr,Expr.fvb]

-- The open proof blocks this K recursor's major; the opaque guard reads its genuine K flag.
theorem opaqueGuardAt : RecursorRows.GuardAt source ds (Core.Recursive.buses (Recursive.Full source ds)) .opaqueHead call true := by
  apply RecursorRows.GuardAt.stuck_rec_opaque _ major major major 2 2 3 [] true false
  · exact ⟨rfl,[one,one],_,args,[val],[],3,IotaWitness.spine _ _ _,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,.inl rfl⟩
  · exact fun _ => Recursive.baseFull (.stuck_fvar _ _ _ [] rfl (.spine_head _ (fun _ _ h => nomatch h)))
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun h => nomatch h
  · exact .spine_head _ (fun _ _ h => nomatch h)
  · exact fun h => nomatch h

theorem opaqueGuard : Recursive.Full source ds (.stuck call true) :=
  Recursive.deriveFull (.guard ⟨_,opaqueGuardAt⟩)

theorem arguments : ∃ (xs : List Expr) (ty out : Expr), xs.length = 5 ∧
    TermScoped (fun i => i < 1) ((xs ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [one,one])) ∧
    IotaKReduction source ds ((xs ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [one,one])) out ∧
    (xs ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [one,one]) ≠ out ∧
    Recursive.Full source ds (.stuck ((xs ++ [Expr.fvar 0 ty]).foldl Expr.app (.const 2 [one,one])) true) :=
  ⟨args ++ [val],family,_,rfl,callScope,fires,(fun h => nomatch h),opaqueGuard⟩

end VLean.CoreSoundness.KWitness
