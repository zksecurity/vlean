import Proof.CoreSoundness.ErasedRows
import Proof.CoreSoundness.LocalBase

set_option autoImplicit false
namespace VLean.CoreSoundness.Locality
open VLean.Core VLean.Core.ProjectionRows
open VLean.Core.Recursive (Fact)
variable {s : Environment} {ds : RecursorRows.Declarations} {K A : Nat → Prop} {P : Fact → Prop}

theorem getKept {xs : List Expr} {i : Nat} {e : Expr} (all : All K xs) (get : Get xs i e) : Kept K e :=
  all _ (List.mem_of_getElem? (lookupExpr get))

theorem sortFlag (prod : Produces K P) {e : Expr} {b : Bool}
    (flag : SortFlag (Core.Recursive.Infer P) (Core.Recursive.Red P) e b) (ke : Kept K e) :
    SortFlag (Core.Recursive.Infer (Filter K P)) (Core.Recursive.Red (Filter K P)) e b := by
  obtain ⟨t,l,it,red,z⟩ := flag
  exact ⟨t,l,⟨it,ke⟩,opt red (inferOut prod it ke),z⟩

private theorem opened {n d : Nat} {a b : Expr} (op : OpenProjectionBinders n d a b) (ka : Kept K a) :
    Kept K b := by
  induction op with
  | done => exact ka
  | bind _ _ _ _ _ _ step _ ih => exact ih (openKept step ka.2 ka.1)

private theorem guard (prod : Produces K P) {kt : Expr} {us : List Level} {np i : Nat} (ktK : Kept K kt)
    (g : ProjectionGuard (Core.Recursive.Infer P) (Core.Recursive.Red P) kt us np i) :
    ProjectionGuard (Core.Recursive.Infer (Filter K P)) (Core.Recursive.Red (Filter K P)) kt us np i := by
  obtain ⟨raw,sub,rows⟩ := g
  refine ⟨raw,sub,fun j hj => ?_⟩
  obtain ⟨a,b,op,flag⟩ := rows j hj
  exact ⟨a,b,op,fun cond => sortFlag prod (flag cond) (opened op (plainKept sub ktK)).1⟩

private theorem cursor (prod : Produces K P) {c np : Nat} {x t o : Expr} {prop : Bool} {args : List Expr}
    (h : Cursor (Core.Recursive.Infer P) (Core.Recursive.Red P) c x np prop t args o)
    (head : Kept K t) (major : Kept K x)
    (parameters : ∀ j a, j < np → args[j]? = some a → Kept K a) :
    Kept K o ∧ Cursor (Core.Recursive.Infer (Filter K P)) (Core.Recursive.Red (Filter K P)) c x np prop t args o := by
  induction h with
  | proj_cursor_nil => exact ⟨head,.proj_cursor_nil⟩
  | proj_cursor_param p arg a b out prev bound op ih =>
    obtain ⟨kp,prev'⟩ := ih (fun j v jn hj => parameters j v jn (by
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      simpa [List.getElem?_append,hj'] using hj))
    have ka := parameters p.length arg bound (by simp)
    exact ⟨openKept op kp.2 ka,.proj_cursor_param _ _ _ _ _ prev' bound op⟩
  | proj_cursor_field p a b out prev bound ind op ih =>
    obtain ⟨kp,prev'⟩ := ih (fun j v jn hj => parameters j v jn (by
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      simpa [List.getElem?_append,hj'] using hj))
    exact ⟨openKept op kp.2 major,.proj_cursor_field _ _ _ _ prev' bound ind op⟩
  | proj_cursor_proof p a b out prev bound isProp flag op ih =>
    obtain ⟨kp,prev'⟩ := ih (fun j v jn hj => parameters j v jn (by
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      simpa [List.getElem?_append,hj'] using hj))
    exact ⟨openKept op kp.2 major,.proj_cursor_proof _ _ _ _ prev' bound isProp (sortFlag prod flag kp.1) op⟩

private theorem result (prod : Produces K P) {c : Nat} {x family t out : Expr} {ps fs : List Expr}
    (h : Result (Core.Recursive.Infer P) (Core.Recursive.Red P) c x family t (ps ++ fs) ps.length out)
    (head : Kept K t) (major : Kept K x) (fk : Kept K family) (params : All K ps) :
    Kept K out ∧ Result (Core.Recursive.Infer (Filter K P)) (Core.Recursive.Red (Filter K P))
      c x family t (ps ++ fs) ps.length out := by
  have ka (j : Nat) (a : Expr) (hj : j < ps.length) (h : (ps ++ fs)[j]? = some a) : Kept K a :=
    params _ (List.mem_of_getElem? (by simpa [List.getElem?_append,hj] using h : ps[j]? = some a))
  cases h with
  | proj_result_data _ sort cur =>
    obtain ⟨ko,c'⟩ := cursor prod cur head major ka
    exact ⟨ko.1,.proj_result_data _ _ (sortFlag prod sort fk) c'⟩
  | proj_result_proof _ sort cur field =>
    obtain ⟨ko,c'⟩ := cursor prod cur head major ka
    exact ⟨ko.1,.proj_result_proof _ _ (sortFlag prod sort fk) c' (sortFlag prod field ko.1)⟩

def corePolicy (checked : Bool) (s : Environment) (ds : ProjectionRows.Declarations) (P : Fact → Prop) :
    Core.Recursive.CoreConditions :=
  if checked then Recursive.corePremises s ds P else Core.Recursive.transcribedCore

theorem projectionType (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) {kind : Expr → Expr → Fact} (typ : ∀ x t, Subjects K (kind x t) = Kept K x)
    (outK : ∀ x t, P (kind x t) → Kept K x → Kept K t)
    {c i : Nat} {x out : Expr} (kx : Kept K x)
    (row : TypeRowWith (corePolicy checked s ds.toDeclarations P).projection s ds.toDeclarations
      (fun x t => P (kind x t)) (Core.Recursive.Infer P) (Core.Recursive.Red P) c i x out) :
    Kept K out ∧ TypeRowWith (corePolicy checked (source s A) (tables ds A).toDeclarations (Filter K P)).projection
      (source s A) (tables ds A).toDeclarations (fun x t => Filter K P (kind x t))
      (Core.Recursive.Infer (Filter K P)) (Core.Recursive.Red (Filter K P)) c i x out := by
  obtain ⟨ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,arity,ix,ord,sp,len,lu,xt,step,ind,cd,kty,res,cond⟩ := row
  have kt0 := outK _ _ xt kx
  have kf := optionalOut prod step kt0
  obtain ⟨kc,allArgs⟩ := spineKept sp kf
  have kk := (cl.family _ _ _ ord).mpr kc
  have ctorTy := cl.type _ _ _ _ kk kty
  obtain ⟨ko,res'⟩ := result prod res (levelsKept lu ctorTy) kx kf (fun a ha => allArgs _ (List.mem_append_left _ ha))
  refine ⟨ko,ty,f,kt,shift,k,nf,q,rf,us,ps,is,fs,arity,ix,⟨sub _ kk,sub _ kc,ord⟩,sp,len,lu,
    ⟨xt,(typ _ _).symm ▸ kx⟩,opt step kt0,⟨sub _ kc,ind⟩,⟨sub _ kk,cd⟩,⟨sub _ kk,kty⟩,res',?_⟩
  cases checked
  · trivial
  · obtain ⟨nil,ft,p,count,u,fty,hg⟩ := cond
    exact ⟨nil,ft,p,count,u,⟨sub _ kc,fty⟩,hg.imp_right (guard prod ctorTy)⟩

private theorem field (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    {c i : Nat} {e out : Expr} (ke : Kept K e)
    (h : FieldRowWith (corePolicy checked s ds.toDeclarations P).field ds.toDeclarations c i e out) :
    Kept K out ∧ FieldRowWith (corePolicy checked (source s A) (tables ds A).toDeclarations (Filter K P)).field
      (tables ds A).toDeclarations c i e out := by
  obtain ⟨k,np,nf,j,q,us,args,cd,bound,ord,sp,get,g⟩ := h
  obtain ⟨kk,ka⟩ := spineKept sp ke
  have kc := (cl.family _ _ _ ord).mp kk
  refine ⟨getKept ka get,k,np,nf,j,q,us,args,⟨sub _ kk,cd⟩,bound,⟨sub _ kk,sub _ kc,ord⟩,sp,get,?_⟩
  cases checked
  · trivial
  · obtain ⟨j0,⟨rf,idata⟩,sat,arity⟩ := g
    exact ⟨j0,⟨rf,sub _ kc,idata⟩,sat,arity⟩

theorem projectionRed (checked : Bool) (cl : Closed s ds K) (sub : ∀ i, K i → A i)
    (prod : Produces K P) {kind : ReductionKind} {e out : Expr} (ke : Kept K e)
    (row : ReductionWith (corePolicy checked s ds.toDeclarations P).field ds.toDeclarations
      (Core.Recursive.Red P) (Core.Recursive.StringExpansion P) kind e out) :
    Kept K out ∧ ReductionWith (corePolicy checked (source s A) (tables ds A).toDeclarations (Filter K P)).field
      (tables ds A).toDeclarations (Core.Recursive.Red (Filter K P)) (Core.Recursive.StringExpansion (Filter K P)) kind e out := by
  cases row with
  | red_proj c i x major out step h closed =>
    obtain ⟨ko,h'⟩ := field checked cl sub (optionalOut prod step ke) h
    exact ⟨ko,.red_proj _ _ _ _ _ (opt step ke) h' closed⟩
  | red_proj_string c i x ex major out str lit expand step h closed =>
    have kex := prod _ expand trivial
    obtain ⟨ko,h'⟩ := field checked cl sub (optionalOut prod step kex) h
    exact ⟨ko,.red_proj_string _ _ _ _ _ _ _ (opt lit ke) ⟨expand,trivial⟩ (opt step kex) h' closed⟩

end VLean.CoreSoundness.Locality
