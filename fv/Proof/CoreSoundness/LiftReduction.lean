import Proof.CoreSoundness.Quotient
import Spec.CoreSoundness.Quotient
import Proof.CoreSoundness.QuotientLift
import Proof.CoreSoundness.Recursor
import ConLeche.SetModel.BasisTypesEq

set_option autoImplicit false
namespace VLean.CoreSoundness.LiftProof
open VLean.Core ConLeche.SetTheory ConLeche.SetModel ConLeche.Model ConLeche.Sem
open ConLeche (ρ₀)
variable {V : Type _} [ConLeche.SetTheory V]

private theorem fitStep {f a A : V} {B : V → V} {xs : List V}
    (mem : f ∈ˢ piV A B) (ok : SpineOk f (a :: xs)) (nonpoint : appList f (a :: xs) ≠ pt) :
    a ∈ˢ A ∧ app f a ∈ˢ B a := by
  have hn : f ≠ pt := fun h => nonpoint (h ▸ appList_pt _)
  have ha := ok.1.mem (mem_piSet_of_mem_piV mem hn)
  exact ⟨ha, app_mem_piV mem ha⟩

private theorem liftFit {u v : Nat} {A R B f h q : V}
    (ok : SpineOk (quotLiftV V u v) [A,R,B,f,h,q])
    (hn : appList (quotLiftV V u v) [A,R,B,f,h,q] ≠ pt) :
    A ∈ˢ (univ u : V) ∧ R ∈ˢ relSpace V A ∧ B ∈ˢ (univ v : V) ∧
      f ∈ˢ piV A (fun _ => B) ∧ h ∈ˢ quotInvSpace V A R f ∧ q ∈ˢ quotSet u A R := by
  obtain ⟨a,m⟩ := fitStep (quotLiftV_mem V u v) ok hn
  obtain ⟨r,m⟩ := fitStep m ok.2 hn
  obtain ⟨b,m⟩ := fitStep m ok.2.2 hn
  obtain ⟨f,m⟩ := fitStep m ok.2.2.2 hn
  obtain ⟨h,m⟩ := fitStep m ok.2.2.2.2 hn
  exact ⟨a,r,b,f,h,(fitStep m ok.2.2.2.2.2 hn).1⟩

private theorem mkFit {u : Nat} {A R x : V}
    (ok : SpineOk (quotMkV V u) [A,R,x]) (hn : appList (quotMkV V u) [A,R,x] ≠ pt) :
    A ∈ˢ (univ u : V) ∧ R ∈ˢ relSpace V A ∧ x ∈ˢ A := by
  obtain ⟨a,m⟩ := fitStep (quotMkV_mem V u) ok hn
  obtain ⟨r,m⟩ := fitStep m ok.2 hn
  exact ⟨a,r,(fitStep m ok.2.2 hn).1⟩

private theorem spineForm {e head : Expr} {args : List Expr} (s : Spine e head args) :
    e = args.foldl Expr.app head := by
  induction s <;> simp_all

private theorem positive {u : Level} (h : Pos u) (n : Names) (φ : ConLeche.Name → Nat) :
    0 < (level n u).eval φ := by
  rw [readLevel]
  induction h <;> simp_all [value] <;> (first | omega | (split <;> omega))

open ConLeche.Model.Rules
private theorem fireSound {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {d u v : Nat}
    {us vs : List ConLeche.Level} {A R B f h q A' R' x : ConLeche.Expr}
    (liftVal : M ConLeche.quotLiftName (us.map (fun l => l.eval φ)) = quotLiftV V u v)
    (mkVal : M ConLeche.quotMkName (vs.map (fun l => l.eval φ)) = quotMkV V u)
    (step : RedSem M φ d q (ConLeche.Expr.mkAppN (.const ConLeche.quotMkName vs) [A',R',x]))
    (domains : DefEqSem M φ d A A') (relations : DefEqSem M φ d R R')
    (checked : u = 0 → ∃ t, InferSemFull M φ d x t ∧ DefEqSem M φ d t A) :
    RedSem M φ d (ConLeche.Expr.mkAppN (.const ConLeche.quotLiftName us) [A,R,B,f,h,q]) (.app f x) := by
  intro frame
  have arg := Frame.spine frame
  simp only [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs, List.nil_append] at arg
  obtain ⟨fm,sub,red⟩ := step (arg q (by simp)).1
  have ctor := Frame.spine fm
  simp only [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs, List.nil_append] at ctor
  have fromCtor y (hy : y ∈ [A',R',x]) := LeavesSub.trans (ctor y hy).2 (LeavesSub.trans sub (arg q (by simp)).2)
  refine ⟨Frame.mkAppN (as := [x]) (arg f (by simp)).1 (by simpa using (ctor x (by simp)).1), ?_, ?_⟩
  · intro l hl
    rw [ConLeche.Expr.fvarLeaves] at hl
    exact (List.mem_append.mp hl).elim ((arg f (by simp)).2 l) (fromCtor x (by simp) l)
  · intro σ placed wd hn
    let val := eval M φ σ ρ₀
    obtain ⟨_,den,ok⟩ := (WD_mkAppN_iff _ _).mp wd
    rw [eval_mkAppN_appList, eval_const, liftVal] at hn ⊢
    rw [eval_const, liftVal] at ok
    obtain ⟨a,r,b,fn,inv,major⟩ := liftFit ok hn
    have result (dx : WellDenoted M φ σ ρ₀ x) (mem : val x ∈ˢ val A)
        (cls : val q = quotClass u (val A) (val R) (val x)) :
        WellDenoted M φ σ ρ₀ (.app f x) ∧ appList (quotLiftV V u v)
          [val A,val R,val B,val f,val h,val q] = app (val f) (val x) := by
      refine And.intro (show WellDenoted M φ σ ρ₀ (.app f x) from
        ⟨den f (by simp),dx,appliesTo_of_mem_piV fn (IsTy_of_mem_univ a) mem⟩) ?_
      exact (show appList (quotLiftV V u v) [val A,val R,val B,val f,val h,val q] =
          app (val f) (val x) from cls ▸ quotLiftV_fired a r b fn inv mem)
    by_cases zero : u = 0
    · obtain ⟨t,xt,ta⟩ := checked zero
      obtain ⟨ft,st,typed⟩ := xt (ctor x (by simp)).1
      have px := placed.of_subset (fromCtor x (by simp))
      obtain ⟨dx,dt,mem⟩ := typed σ px
      have eq := ta ft (arg A (by simp)).1 σ (px.of_subset st) (placed.of_subset (arg A (by simp)).2)
        dt.1 (den A (by simp)) dt.2.ne_pt (IsTy_of_mem_univ a).ne_pt
      obtain ⟨_,_,hq⟩ := quotClass_surj major
      exact result dx (by simpa only [val,← eq] using mem) (by simpa [val,quotClass,zero] using hq)
    · have nq := ne_pt_of_mem_strict (strict_quotSet zero _ _) major
      obtain ⟨wm,em⟩ := red σ (placed.of_subset (arg q (by simp)).2) (den q (by simp)) nq
      obtain ⟨_,dm,om⟩ := (WD_mkAppN_iff _ _).mp wm
      rw [eval_mkAppN_appList,eval_const,mkVal] at em
      rw [eval_const,mkVal] at om
      obtain ⟨a',r',mem⟩ := mkFit om (em ▸ nq)
      have ea : val A = val A' := domains (arg A (by simp)).1 (ctor A' (by simp)).1 σ
        (placed.of_subset (arg A (by simp)).2) (placed.of_subset (fromCtor A' (by simp)))
        (den A (by simp)) (dm A' (by simp)) (IsTy_of_mem_univ a).ne_pt (IsTy_of_mem_univ a').ne_pt
      have er : val R = val R' := (IsTy_relSpace V (val A)).eq_of_ne_pt r (ea ▸ r')
        (relations (arg R (by simp)).1 (ctor R' (by simp)).1 σ (placed.of_subset (arg R (by simp)).2)
          (placed.of_subset (fromCtor R' (by simp))) (den R (by simp)) (dm R' (by simp)))
      exact result (dm x (by simp)) (ea ▸ mem) (ea ▸ er ▸ em.trans (quotMkV_app V a' r' mem))

private theorem scopedHead {P : Nat → Prop} (args : List Expr) (e : Expr)
    (h : Scoped P (args.foldl Expr.app e)) : Scoped P e := by
  induction args generalizing e with
  | nil => exact h
  | cons _ xs ih => exact (ih _ h).1

theorem sound {source : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement source n env) (qa : QuotientLiftAgreement source n)
    (w : World) (φ : ConLeche.Name → Nat) {e out : Expr} (row : LiftReduction source e out)
    (sc : Scoped w.available e) : RedSem m.M φ w.depth (term n w.index e) (term n w.index out) := by
  obtain ⟨r,u,v,e,out,lh,mh,first,levels,params,fire,rep,_⟩ := row
  obtain ⟨sp,np,args,fn,step,ctor,nc,x,output⟩ := fire
  obtain ⟨a,a',rel,rel',ha,ha',da,hr,hr',dr⟩ := params
  obtain ⟨b,f,h,pre⟩ : ∃ b f h, r.prefix = [a,rel,b,f,h] := by
    have i := lookupExpr ha
    have j := lookupExpr hr
    match r.prefix, np, i, j with
    | [a₀,r₀,b,f,h],_,i,j => exact ⟨b,f,h,by simpa using And.intro i j⟩
  have xs : r.ctorArgs = [a',rel',r.x] := by
    have i := lookupExpr ha'
    have j := lookupExpr hr'
    have k := lookupExpr x
    match r.ctorArgs, nc, i, j, k with
    | [a₀,r₀,x₀],_,i,j,k => simp_all
  have func := lookupExpr fn
  rw [pre] at func
  have fnEq : f = r.fn := by simpa using func
  subst f
  have clv : ∃ l, r.ctorLevels = [l] ∧ (level n u).eval φ = (level n l).eval φ := by
    have sem : [value (fun i => φ (n.levelParam i)) u] =
        r.ctorLevels.map (value (fun i => φ (n.levelParam i))) := by
      rcases levels with same | cmp
      · rw [← same,first]; rfl
      · simpa [first] using arrayValue (fun i => φ (n.levelParam i)) cmp
    obtain ⟨l,rest⟩ := List.map_eq_cons_iff.mp sem.symm
    obtain ⟨tail,shape,eq,nilTail⟩ := rest
    cases tail <;> simp_all [readLevel]
  obtain ⟨l,clv,ev⟩ := clv
  have form := spineForm sp
  rw [args,pre,first,List.foldl_append] at form
  have cform := spineForm ctor
  rw [xs,clv] at cform
  rw [form] at sc ⊢
  simp only [output,RecursorProof.translateApps]
  apply Red.appSpine_sound
  have scope := scopedHead _ _ sc
  change Scoped w.available (.app (.app (.app (.app (.app (.app _ a) rel) b) r.fn) h) r.major) at scope
  have cscope := reduceScope step scope.2
  rw [cform] at cscope
  change Scoped w.available (.app (.app (.app _ a') rel') r.x) at cscope
  let tr := term n w.index
  let ul := (level n u).eval φ
  let vl := (level n v).eval φ
  have lpin := qa.liftLookup _ _ lh
  have mpin := qa.mkLookup _ _ mh
  obtain ⟨ci,found,len,_⟩ := ag.typeLookup _ _ _ _ lh.2.2
  rw [lpin] at found
  have lv : m.M ConLeche.quotLiftName [ul,vl] = quotLiftV V ul vl :=
    m.laws.basis_pinned.val found (by decide) (by simpa using len.symm) rfl
  obtain ⟨ci,found,len,_⟩ := ag.typeLookup _ _ _ _ mh.2.2
  rw [mpin] at found
  have mv : m.M ConLeche.quotMkName [ul] = quotMkV V ul :=
    m.laws.basis_pinned.val found (by decide) (by simpa using len.symm) rfl
  have ms := redOr (φ := φ) ag w step (m := m)
  rw [cform] at ms
  change RedSem _ _ _ _ (ConLeche.Expr.mkAppN (.const (n.constant r.ctor) [level n l]) [tr a',tr rel',tr r.x]) at ms
  rw [mpin] at ms
  change RedSem _ _ _ (ConLeche.Expr.mkAppN (.const (n.constant r.elim) [level n u,level n v])
    [tr a,tr rel,tr b,tr r.fn,tr h,tr r.major]) (.app (tr r.fn) (tr r.x))
  rw [lpin]
  apply fireSound lv (by simpa only [List.map_cons,List.map_nil,← ev] using mv) ms
    ((opt fun ne => eqSem m ag (da ne)) w scope.1.1.1.1.1.2 cscope.1.1.2)
    ((opt fun ne => eqSem m ag (dr ne)) w scope.1.1.1.1.2 cscope.1.2)
  intro zero
  rcases rep with pos | ⟨a₀,t,get,check,conv⟩
  · exact False.elim ((Nat.ne_of_gt (positive pos n φ)) zero)
  · have same := lookupExpr get
    rw [pre] at same
    have : a = a₀ := by simpa using same
    subst a₀
    exact ⟨tr t,(checkSem m ag check w cscope.2).1,
      (opt fun ne => eqSem m ag (conv ne)) w (checkScope check _ cscope.2) scope.1.1.1.1.1.2⟩

end VLean.CoreSoundness.LiftProof
