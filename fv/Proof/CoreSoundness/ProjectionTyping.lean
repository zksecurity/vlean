import Proof.CoreSoundness.FamilyInduction
import Proof.CoreSoundness.Agreements.ProjectionBodies
import Proof.CoreSoundness.Projection
import Proof.CoreSoundness.ProjectionGuard
import Proof.CoreSoundness.ProjectionLevels
import Proof.CoreSoundness.Iota
import Proof.CoreSoundness.StructureEquality
import ConLeche.Model.Rules.InferSoundG
import Proof.CoreSoundness.RuleObservations

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

def ProjectionTypeUsing (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop)
    (instanceCheck : Expr → List Level → Expr → Prop)
    (guard : Expr → List Level → Nat → Nat → Expr → Nat → Level → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ∃ (ty family ctorTy shifted ft : Expr) (k nf q rf p count : Nat) (us : List Level)
    (params fields : List Expr) (u : Level), us.length = ds.universeCount c ∧ i < nf ∧
    ds.ctorOf k c 0 ∧
    -- added: known restriction for indexed single-constructor families accepted by infer_proj.
    Spine family (.const c us) params ∧ fields.length = i ∧
    LInstS ctorTy us shifted ∧ typing x ty ∧ (ty = family ∨ red ty family) ∧
    -- added: indexed families lack a projection typing law at params ++ indices.
    ds.indData c params.length 0 1 rf ∧ ds.ctorData k params.length nf q ∧
    s.constType k us.length ctorTy q ∧
    ProjectionRows.Result infer red c x family shifted (params ++ fields) params.length out ∧
    instanceCheck ctorTy us shifted ∧
    -- added: authenticate the family former at the universe arity already checked for its instance.
    s.constType c us.length ft p ∧ guard ctorTy us params.length i ft count u

def ProjectionView (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeUsing s ds typing infer red (fun _ _ _ => True)
    -- added: the fast path needs a syntactic former sort. Generic proof fields can also use a reducible former.
    (fun ctorTy us np idx ft count u =>
      (PiTail ft count (.sort u) ∧ u.isZero = false) ∨ ProjectionGuard infer red ctorTy us np idx) c i x out

theorem projectionView {s : Environment} {ds : ProjectionRows.Declarations}
    {typing infer red : Expr → Expr → Prop} {c i : Nat} {x t : Expr} :
    ProjectionType s ds typing infer red c i x t ↔ ProjectionView s ds typing infer red c i x t := by
  constructor
  · rintro ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,ar,ix,ord,sp,len,sub,xt,step,ind,cd,kty,res,rfl,ft,p,count,u,fty,g⟩
    exact ⟨ty,f,kt,shift,ft,k,nf,q,rf,p,count,us,ps,fs,u,ar,ix,ord,by simpa using sp,len,sub,xt,step,ind,cd,kty,res,trivial,fty,g⟩
  · rintro ⟨ty,f,kt,shift,ft,k,nf,q,rf,p,count,us,ps,fs,u,ar,ix,ord,sp,len,sub,xt,step,ind,cd,kty,res,_,fty,g⟩
    exact ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,[],fs,ar,ix,ord,by simpa using sp,len,sub,xt,step,ind,cd,kty,res,rfl,ft,p,count,u,fty,g⟩

-- Preserve the specialization that always asks for the former's raw result sort.
def ProjectionTypeWith (s : Environment) (ds : ProjectionRows.Declarations)
    (typing infer red : Expr → Expr → Prop)
    (instanceCheck : Expr → List Level → Expr → Prop)
    (guard : Expr → List Level → Nat → Nat → Level → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeUsing s ds typing infer red instanceCheck
    (fun kt us np i ft count u => PiTail ft count (.sort u) ∧ guard kt us np i u) c i x out

-- Original projection predicate, with both its plain-instance and raw-sort restrictions.
-- ProjectionProof.plainProjection_iff checks the specialization against the original definition.
def ProjectionTypeRow (s : Environment) (ds : ProjectionRows.Declarations)
    (typing : Expr → Expr → Prop) (c i : Nat) (x out : Expr) : Prop :=
  ProjectionTypeWith s ds typing (Infer s) (Red s) LInst (fun _ _ _ _ u => u.isZero = false) c i x out

end VLean.CoreSoundness

namespace VLean.CoreSoundness.ProjectionProof
open VLean.Core ConLeche.Model ConLeche.Model.Rules ConLeche.Sem
open ConLeche.Rules (Grade)
variable {V : Type _} [ConLeche.SetTheory V] {s : Environment} {n : Names} {env : ConLeche.Env}
variable {ds : ProjectionRows.Declarations} {φ : ConLeche.Name → Nat}

-- The original restriction is exactly the plain-instance specialization.
theorem plainProjection_iff {typing : Expr → Expr → Prop} {c i : Nat} {x out : Expr} :
    ProjectionTypeRow s ds typing c i x out ↔
      ProjectionTypeWith s ds typing (Infer s) (Red s) LInst (fun _ _ _ _ u => u.isZero = false) c i x out := Iff.rfl

theorem ofPlain {typing : Expr → Expr → Prop} {c i : Nat} {x out : Expr}
    (h : ProjectionTypeRow s ds typing c i x out) :
    ProjectionType s ds typing (Infer s) (Red s) c i x out := by
  obtain ⟨ty,f,kt,shift,ft,k,nf,q,rf,p,count,us,ps,fs,u,arity,idx,ord,sp,len,sub,xt,step,ind,cd,
    kty,result,_,fty,tail,nz⟩ := h
  apply projectionView.mpr
  exact ⟨ty,f,kt,shift,ft,k,nf,q,rf,p,count,us,ps,fs,u,arity,idx,ord,sp,len,sub,xt,step,ind,cd,
    kty,result,trivial,fty,Or.inl ⟨tail,nz⟩⟩

-- The circuit's store flag and con-leche agree even on a raw universe parameter.
private theorem zeroFlag (n : Names) (u : Level) :
    (level n u).isAlwaysZero = u.isZero := by
  induction u with
  | zero | param | succ => rfl
  | imax a b _ ih => exact ih
  | max a b ha hb =>
    simp only [level,Level.isZero,ConLeche.Level.isAlwaysZero,ConLeche.Level.zeronessOf] at *
    rw [← ha,← hb]
    cases (level n a).zeronessOf with
    | never => rfl
    | ifAllZero xs =>
      cases (level n b).zeronessOf with
      | never => cases xs <;> rfl
      | ifAllZero ys => cases xs <;> cases ys <;> rfl

private theorem cursorFields {a b : Expr → Expr → Prop} {c np : Nat} {x t o : Expr}
    {flag : Bool} {args : List Expr} (h : ProjectionRows.Cursor a b c x np flag t args o)
    (n : Names) (r : Nat → Nat) :
    (args.drop np).map (term n r) = ConLeche.etaProjs (n.constant c) (term n r x) (args.length - np) := by
  induction h with
  | proj_cursor_nil => simp [ConLeche.etaProjs]
  | proj_cursor_param p arg _ _ _ _ small =>
    rw [List.drop_of_length_le (by simp; omega),Nat.sub_eq_zero_of_le (by simp; omega)]
    rfl
  | proj_cursor_field p a b out prev field _ _ ih | proj_cursor_proof p a b out prev field _ _ _ ih =>
    rw [List.drop_append_of_le_length field,List.map_append,ih]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [show p.length + 1 - np = (p.length - np) + 1 by omega]
    simp [ConLeche.etaProjs,List.range_succ,term]

private theorem atFamily {g : Grade} (m : EnvModel V env) (ag : EnvironmentAgreement s n env)
    (w : World) {ty f x : Expr} {c : Nat} {us : List Level} {ps : List Expr}
    (sc : Scoped w.available x) (infer : g = .io → Infer s x ty)
    (ht : InferSem m.M φ g w.depth (term n w.index x) (term n w.index ty))
    (step : ty = f ∨ Red s ty f) (sp : Spine f (.const c us) ps) :
    InferSem m.M φ g w.depth (term n w.index x) (term n w.index f) := by
  cases g with
  | io => exact StructureProof.inferFamily m ag w (infer rfl) sc step sp
  | full =>
    intro fx
    obtain ⟨ft,st,X⟩ := ht fx
    obtain ⟨ff,sf,Y⟩ := redOr (m := m) (φ := φ) ag w step ft
    refine ⟨ff,LeavesSub.trans sf st,?_⟩
    intro σ ok
    obtain ⟨dx,dt,mem⟩ := X σ ok
    obtain ⟨df,eq⟩ := Y σ (ok.of_subset st) dt.1 dt.2.ne_pt
    exact ⟨dx,⟨df,eq ▸ dt.2⟩,eq ▸ mem⟩

theorem typeRow {g : Grade} {typing infer red : Expr → Expr → Prop} (m : EnvModel V env)
    (ag : EnvironmentAgreement s n env) (pa : ProjectionAgreement ds n env)
    (bodies : ProjectionBodiesAgree ds n env) (w : World) {c i : Nat} {x out : Expr}
    (row : ProjectionType s ds typing infer red c i x out)
    (atHead : ∀ {ty f c us ps}, typing x ty → (ty = f ∨ red ty f) → Spine f (.const c us) ps →
      InferSem m.M φ g w.depth (term n w.index x) (term n w.index f))
    (sortEvidence : ProjectionGuardProof.SortEvidence m n φ infer red) :
    InferSem m.M φ g w.depth (term n w.index (.proj c i x)) (term n w.index out) := by
  obtain ⟨ty,f,kt,shift,ft,k,nf,q,rf,p,count,us,ps,fs,u,arity,idx,ord,sp,len,sub,xt,step,ind,cd,
    kty,result,_,fty,pos⟩ := projectionView.mp row
  obtain ⟨tbl,found,kEq,pEq,fEq,uEq⟩ := pa.tableLookup _ _ _ _ _ _ ind ord cd
  have ent := ConLeche.Env.findProj?_of_table found (show i < tbl.numFields by omega)
  obtain ⟨_,_,_,_,cc,T,hk,lk,_⟩ := m.laws.proj_ok _ _ found
  rw [kEq] at hk
  obtain ⟨ci,ck,ka,nd,ktEq⟩ := ag.typeLookup _ _ _ _ kty
  rw [hk] at ck; cases ck
  obtain ⟨⟨cf,caps,hf,lf⟩,_⟩ := (m.laws.tower_ok φ).table _ _ found
  obtain ⟨ci,ch,_,_,ftEq⟩ := ag.typeLookup _ _ _ _ fty
  rw [hf] at ch; cases ch
  change cf.type = term (declarationNames n cf.levelParams) id ft at ftEq
  change cc.type = term (declarationNames n cc.levelParams) id kt at ktEq
  obtain ⟨head,args⟩ := spineAgreement n w.index _ _ _ sp
  have fam := atHead xt step sp
  have hg : ProjGuardSem env m.M φ (tbl.entry i) (us.map (level n)) := by
    intro cv np nf T' ck ulen hh
    rcases pos with ⟨tail,pos⟩ | guard
    · refine Or.inl ⟨cf,caps,level (declarationNames n cf.levelParams) u,?_,?_,?_⟩
      · simpa only [ConLeche.ProjTable.entry,(ConLeche.Env.findTable?_mem found).2.1] using hf
      · rw [ftEq]; exact RecursorProof.resultSort tail _
      · exact (zeroFlag _ u).trans pos
    · apply Or.inr (Or.inl ?_)
      have same : cv = cc := by
        change env.find? tbl.ctor = _ at ck
        rw [kEq,hk] at ck
        exact (ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj ck)).1.symm
      subst cv
      exact ProjectionGuardProof.rowsWith m sortEvidence guard hk ktEq nd ka.symm
        pEq rfl
  have proj := Infer.proj_soundG m fam Red.refl_sound (fun _ => .refl) head ent
    (by simp [args,ConLeche.ProjTable.entry,pEq]) (by simp [ConLeche.ProjTable.entry,uEq,arity]) hg
  have fields : fs.map (term n w.index) = ConLeche.etaProjs (n.constant c) (term n w.index x) i := by
    cases result <;> (have h := cursorFields (n := n) (r := w.index) (by assumption :
      ProjectionRows.Cursor _ _ c x ps.length _ shift (ps ++ fs) _) ; simpa [len] using h)
  obtain ⟨b,res⟩ := resultResidual n w.index result
  rw [List.map_append,fields] at res
  have templates := universeView n φ cc.levelParams us nd ka.symm sub w.index
  rw [← ktEq] at templates
  obtain ⟨raw,b',res',eq⟩ := ProjectionLevels.residual
    (ProjectionLevels.template (ProjectionLevels.translatedClosed n _ _ (universeClosed sub)) templates) res
  apply ProjectionLevels.transfer proj
  intro frame
  have fx := (Frame.proj frame).1
  rw [args]
  rw [bodies c k ps.length nf q rf ord ind cd tbl cc _ _ T found hk i idx _ _ _
    (by simp [uEq,arity]) (by simp) fx.2.1 _ _ _ res']
  · exact eq.symm
  · intro a ha
    exact (Frame.spine ((asIO fam fx).1) a (args ▸ ha)).1.2.1

theorem typing (m : EnvModel V env) (ag : EnvironmentAgreement s n env) (pa : ProjectionAgreement ds n env)
    (ba : ProjectionBodiesAgree ds n env) (w : World) {b : Bool} {e out : Expr}
    (h : ProjectionTyping s ds b e out) (sc : Scoped w.available e) :
    InferSem m.M φ (if b then .full else .io) w.depth (term n w.index e) (term n w.index out) := by
  cases h with
  | check_proj _ _ _ _ row _ =>
    exact typeRow (g := .full) m ag pa ba w row
      (fun h step sp => atFamily m ag w sc (fun h => nomatch h) (checkSem m ag h w sc).1 step sp)
      (ProjectionGuardProof.sortEvidence m ag)
  | infer_proj _ _ _ _ row _ =>
    exact typeRow (g := .io) m ag pa ba w row
      (fun h step sp => StructureProof.inferFamily m ag w h sc step sp) (ProjectionGuardProof.sortEvidence m ag)

end VLean.CoreSoundness.ProjectionProof
