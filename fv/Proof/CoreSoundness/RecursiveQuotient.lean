import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.RecursiveIota
import Proof.CoreSoundness.LiftReduction

set_option autoImplicit false
namespace VLean.Core.Recursive
open VLean.CoreSoundness
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem ConLeche.SetTheory ConLeche.SetModel
open VLean.Core.Recursive (Fact)
open LiftProof QuotientProof
variable {V : Type _} [ConLeche.SetTheory V] {inputs : Fact → Prop}

theorem liftValue {source : Environment} {n : Names} {env : ConLeche.Env} (m : EnvModel V env)
    (ag : EnvironmentAgreement source n env) (qa : QuotientLiftAgreement source n)
    (w : World) (φ : ConLeche.Name → Nat) (ih : ∀ {i}, inputs i → Motive m n φ i) {e out : Expr} (row : LiftStep source inputs e out)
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
  have cscope := (optionalRed @ih step).scope _ scope.2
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
  have ms := (optionalRed @ih step).value w scope.2
  rw [cform] at ms
  change RedSem _ _ _ _ (ConLeche.Expr.mkAppN (.const (n.constant r.ctor) [level n l]) [tr a',tr rel',tr r.x]) at ms
  rw [mpin] at ms
  change RedSem _ _ _ (ConLeche.Expr.mkAppN (.const (n.constant r.elim) [level n u,level n v])
    [tr a,tr rel,tr b,tr r.fn,tr h,tr r.major]) (.app (tr r.fn) (tr r.x))
  rw [lpin]
  apply fireSound lv (by simpa only [List.map_cons,List.map_nil,← ev] using mv) ms
    ((opt fun ne => ih (i := .defeq _ _ _) (da ne)) w scope.1.1.1.1.1.2 cscope.1.1.2)
    ((opt fun ne => ih (i := .defeq _ _ _) (dr ne)) w scope.1.1.1.1.2 cscope.1.2)
  intro zero
  rcases rep with pos | ⟨a₀,t,get,check,conv⟩
  · exact False.elim ((Nat.ne_of_gt (positiveEval n φ pos)) zero)
  · have same := lookupExpr get
    rw [pre] at same
    have : a = a₀ := by simpa using same
    subst a₀
    exact ⟨tr t,((ih check).2 w cscope.2).1,
      (opt fun ne => (conv ne).elim (fun mode h => ih (i := .defeq _ _ mode) h)) w ((ih check).1 _ cscope.2) scope.1.1.1.1.1.2⟩

theorem indValue {src : Environment} {n : Names} {env : ConLeche.Env}
    (m : EnvModel V env) (φ : ConLeche.Name → Nat) (ag : EnvironmentAgreement src n env)
    (qa : QuotientIndAgreement src n) (wld : World) (ih : ∀ {i}, inputs i → Motive m n φ i) {e out : Expr}
    (h : QuotientRows.Reduction src (Core.Recursive.Red inputs) (Core.Recursive.DefEq inputs) .ind e out) :
    Scoped wld.available e → RedSem m.M φ wld.depth (term n wld.index e) (term n wld.index out) := by
  intro sc
  let r := wld.index
  let d := wld.depth
  cases h with
  | red_quot_ind w =>
    have fire : QuotientRows.Fire (Core.Recursive.Red inputs) w w.first 4 e out := by assumption
    have recHead : QuotientRows.Head src w.elim w.recProvider .ind := by assumption
    have arity : w.first.length = 1 := by assumption
    obtain ⟨head,_,args,fn,step,ctor,_,x,rfl⟩ := fire
    obtain ⟨kind,address,type⟩ := recHead
    have pin := qa.indLookup _ _ kind address type
    obtain ⟨ci,found,len,_⟩ := ag.typeLookup _ _ _ _ type
    rw [pin] at found
    have trans := spineAgreement n r _ _ _ head
    intro fe
    have fmem := List.mem_of_getElem? (lookupExpr fn)
    have ff := argument head fe (show w.fn ∈ w.args by rw [args]; simp [fmem])
    have fm := argument head fe (show w.major ∈ w.args by rw [args]; simp)
    have stepSem : RedSem m.M φ d (term n r w.major) (term n r w.constructorApp) := by
      rcases step with same | deriv
      · rw [same]; exact Red.refl_sound
      · exact (ih deriv).value wld (StructureProof.spineScope head sc (by rw [args]; simp))
    obtain ⟨fmk,sub,_⟩ := stepSem fm.1
    have fx := argument ctor fmk (List.mem_of_getElem? (lookupExpr x))
    have xt : LeavesSub (term n r w.x) (term n r e) := LeavesSub.trans fx.2 (LeavesSub.trans sub fm.2)
    have tail (y : ConLeche.Expr) (mem : y ∈ w.tail.map (term n r)) :
        Frame d y ∧ LeavesSub y (term n r e) := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      exact argument head fe (show z ∈ w.args by rw [args]; simp [hz])
    rw [RecursorProof.translateApps]
    change Frame d (ConLeche.Expr.mkAppN (.app (term n r w.fn) (term n r w.x)) _) ∧ _
    have argFrame := Frame.mkAppN ff.1 (as := [term n r w.x]) (by simpa using fx.1)
    refine ⟨Frame.mkAppN argFrame (fun y hy => (tail y hy).1), ?_, ?_⟩
    · intro l hl
      rcases ConLeche.fvarLeaves_mkAppN hl with first | ⟨y,hy,leaf⟩
      · change l ∈ (ConLeche.Expr.app (term n r w.fn) (term n r w.x)).fvarLeaves at first
        rw [ConLeche.Expr.fvarLeaves] at first
        exact (List.mem_append.mp first).elim (ff.2 l) (xt l)
      · exact (tail y hy).2 l leaf
    · intro σ _ _ nonpoint
      exfalso
      apply nonpoint
      have form := (ConLeche.Expr.mkAppN_getApp (term n r e)).symm
      rw [trans.1,trans.2] at form
      rw [form,eval_mkAppN]
      simp only [term,eval_const,pin]
      have size : ((w.first.map (level n)).map (fun l => l.eval φ)).length = ci.toConstantVal.levelParams.length := by
        simpa [len] using arity
      rw [m.laws.basis_pinned.val found (by decide) size (show pinnedVal ConLeche.quotIndName _ = some (pt : V) by rfl)]
      exact foldPoint _ _

theorem quotientShape (n : Names) {e out : Expr} {row : QuotientRows.Row} {us : List Level} {np : Nat}
    {red : Expr → Expr → Prop} (scopes : ∀ a b, red a b → ScopeResult a b)
    (fire : QuotientRows.Fire red row us np e out) : ScopeResult e out ∧ ¬ RigidHead e := by
  obtain ⟨sp,_,args,fn,step,ctor,_,x,rfl⟩ := fire
  constructor
  · intro P sc
    have mem {x} (hx : x ∈ row.prefix) : x ∈ row.args := by rw [args]; simp [hx]
    have major := StructureProof.spineScope sp sc (show row.major ∈ row.args by rw [args]; simp)
    have csc : Scoped P row.constructorApp := step.elim (fun h => h ▸ major) (fun h => scopes _ _ h _ major)
    exact scopeApps _ _ ⟨StructureProof.spineScope sp sc (mem (List.mem_of_getElem? (lookupExpr fn))),
      StructureProof.spineScope ctor csc (List.mem_of_getElem? (lookupExpr x))⟩
      (fun a ha => StructureProof.spineScope sp sc (by rw [args]; simp [ha]))
  · have head := (spineAgreement n id _ _ _ sp).1
    cases e <;> simp_all [RigidHead,term,ConLeche.Expr.getAppFn]

end VLean.Core.Recursive
