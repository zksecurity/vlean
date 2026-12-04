import Proof.Families.Close
import Proof.Families.Binders
import Proof.Families.ProjectionBodies
import ConLeche.Model.Inductives.StructBody

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness
open ConLeche.Expr

-- The major domain is under all prefix and index binders. Closing them
-- replaces a local at position i by the bound variable length - 1 - i.
def bindLocals : List Nat → ConLeche.Expr → ConLeche.Expr
  | [], e => e
  | d :: ds, e => (bindLocals ds e).abstract1 d ds.length

private theorem bindFree (ds : List Nat) (k : Nat) (a : ConLeche.Expr) (h : k ∉ ds) :
    bindLocals ds (.fvar k a) = .fvar k a := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp_all [bindLocals,abstract1]

theorem bindAt {ds : List Nat} (distinct : ds.Nodup) {i d : Nat} (atD : ds[i]? = some d)
    (a : ConLeche.Expr) : bindLocals ds (.fvar d a) = .bvar (ds.length - 1 - i) := by
  induction ds generalizing i with
  | nil => simp at atD
  | cons h t ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj atD
      simp [bindLocals,bindFree _ _ _ (List.nodup_cons.mp distinct).1,abstract1]
    | succ i =>
      change t[i]? = some d at atD
      rw [bindLocals,ih (List.nodup_cons.mp distinct).2 atD,abstract1]
      simp only [List.length_cons]; congr 1 <;> omega

private theorem abstractApps (ds : List ConLeche.Expr) (h : ConLeche.Expr) (d k : Nat) :
    (mkAppN h ds).abstract1 d k = mkAppN (h.abstract1 d k) (ds.map (·.abstract1 d k)) := by
  induction ds generalizing h with
  | nil => rfl
  | cons a xs ih => exact ih (.app h a)

theorem bindApps (ks : List Nat) (n : ConLeche.Name) (us : List ConLeche.Level)
    (ds : List ConLeche.Expr) :
    bindLocals ks (mkAppN (.const n us) ds) = mkAppN (.const n us) (ds.map (bindLocals ks)) := by
  induction ks with
  | nil => simp [bindLocals]
  | cons k ks ih => simp only [bindLocals,ih,abstractApps,abstract1,List.map_map]; rfl

private theorem abstractDomain {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {a b : ConLeche.Expr} (tel : e.stripPis k = some (ds,.forallE a b)) (d start : Nat) :
    ∃ qs b', (e.abstract1 d start).stripPis k =
      some (qs,.forallE (a.abstract1 d (start+k)) b') := by
  induction k generalizing e ds start with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tel)
    exact ⟨[],_,rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ys,z⟩,ht,eq⟩ := Option.map_eq_some_iff.mp tel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨qs,b',h⟩ := ih ht (start+1)
      refine ⟨A.abstract1 d start :: qs,b',?_⟩
      simp [abstract1,stripPis,h,show start + 1 + k = start + (k + 1) by omega]

theorem closedMajor (names : Names) (xs : List VLean.Expr)
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (a b : ConLeche.Expr) :
    ∃ ds b', (closePiAt names id xs (.forallE a b)).stripPis xs.length =
      some (ds,.forallE (bindLocals (xs.map localDepth) a) b') := by
  induction xs with
  | nil => exact ⟨[],b,rfl⟩
  | cons x xs ih =>
    obtain ⟨bs,b',h⟩ := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    obtain ⟨qs,z,hz⟩ := abstractDomain h (localDepth x) 0
    have vx := vars x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl k A =>
      refine ⟨term names id A :: qs,z,?_⟩
      simpa [closePiAt,stripPis,bindLocals,localDepth] using congrArg
        (Option.map fun (p : List ConLeche.Expr × ConLeche.Expr) => (term names id A :: p.1,p.2)) hz

private theorem abstractTail {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {body : ConLeche.Expr} (tel : e.stripPis k = some (ds,body)) (d start : Nat) :
    ∃ qs, (e.abstract1 d start).stripPis k = some (qs,body.abstract1 d (start+k)) := by
  induction k generalizing e ds start with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tel)
    exact ⟨[],rfl⟩
  | succ k ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ys,z⟩,ht,eq⟩ := Option.map_eq_some_iff.mp tel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨qs,h⟩ := ih ht (start+1)
      refine ⟨A.abstract1 d start :: qs,?_⟩
      simp [abstract1,stripPis,h,show start + 1 + k = start + (k + 1) by omega]

theorem closedTail (names : Names) (xs : List VLean.Expr)
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x))
    (body : ConLeche.Expr) :
    ∃ ds, (closePiAt names id xs body).stripPis xs.length = some (ds,bindLocals (xs.map localDepth) body) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨bs,h⟩ := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    obtain ⟨qs,hz⟩ := abstractTail h (localDepth x) 0
    have vx := vars x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl k A =>
      refine ⟨term names id A :: qs,?_⟩
      simpa [closePiAt,stripPis,bindLocals,localDepth] using congrArg
        (Option.map fun (p : List ConLeche.Expr × ConLeche.Expr) => (term names id A :: p.1,p.2)) hz

theorem bindApp (ks : List Nat) (a b : ConLeche.Expr) :
    bindLocals ks (.app a b) = .app (bindLocals ks a) (bindLocals ks b) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [bindLocals,ih,abstract1]

private theorem openPosition (names : Names) {xs : List VLean.Expr} (ordered : OrderedBinders xs)
    (ks : List ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
    (len : args.length = xs.length) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (i : Nat) (x : VLean.Expr) (atX : xs[i]? = some x) :
    args[i]? = some (instSeq args (args.length-1)
      ((bindLocals (xs.map localDepth) (term names id x)).instantiateLevelParams ks us)) := by
  obtain ⟨d,a,hx⟩ : ∃ d a, x = .fvar d a :=
    ⟨_,_,ordered.locals x (List.mem_of_getElem? atX)⟩
  subst x
  have indexed : (xs.map localDepth)[i]? = some d := by simp [List.getElem?_map,atX,localDepth]
  have bounded := (List.getElem?_eq_some_iff.mp atX).1
  have bound := bindAt (ordered.increasing.imp (fun lt => Nat.ne_of_lt lt)) indexed (term names id a)
  simp only [term,id_eq,bound,List.length_map,instantiateLevelParams]
  have hit := instSeq_bvar args (args.length-1) (xs.length-1-i) closed (by omega) (by omega)
  rwa [show args.length-1-(xs.length-1-i) = i by omega] at hit

-- Open the major of the published recursor at arbitrary actual parameters,
-- motives, minors and indices. The family levels and the parameter prefix are
-- exactly the comparands used by a direct recursor firing.
theorem directMajorDomain (names : Names) (params more : List VLean.Expr)
    (ordered : OrderedBinders (params ++ more)) (extra : List ConLeche.Expr)
    (n : ConLeche.Name) (vs : List ConLeche.Level) (tail : ConLeche.Expr)
    (ks : List ConLeche.Name) (us : List ConLeche.Level) (args : List ConLeche.Expr)
    (len : args.length = (params ++ more).length) (closed : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    {dom body : ConLeche.Expr}
    (res : ConLeche.piResidual ((closePiAt names id (params ++ more)
      (.forallE (mkAppN (.const n vs) (params.map (term names id) ++ extra)) tail)).instantiateLevelParams ks us)
        args = some (.forallE dom body)) :
    dom.getAppFn = .const n (vs.map (ConLeche.Level.subst ks us)) ∧
    dom.getAppArgs.take params.length = args.take params.length := by
  let xs := params ++ more
  let inst := fun e => instSeq args (args.length-1)
    ((bindLocals (xs.map localDepth) e).instantiateLevelParams ks us)
  obtain ⟨ds,b,peel⟩ := closedMajor names xs ordered.locals
    (mkAppN (.const n vs) (params.map (term names id) ++ extra)) tail
  have eq := residualDomain ks us args (len ▸ peel) res
  rw [bindApps,ConLeche.instantiateLevelParams_mkAppN,instSeq_mkAppN] at eq
  have same := ConLeche.instSeq_eq_self_of_bounded args (args.length-1)
    (e := ConLeche.Expr.const n (vs.map (ConLeche.Level.subst ks us))) (k := 0) rfl (by omega)
  simp only [instantiateLevelParams,same,List.map_map,List.map_append] at eq
  rw [eq,ConLeche.Expr.getAppFn_mkAppN,ConLeche.Expr.getAppArgs_mkAppN]
  constructor
  · rfl
  · change ((params.map (fun x => inst (term names id x))) ++ (extra.map inst)).take params.length = _
    rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < params.length
    · have h := openPosition names ordered ks us args len closed i params[i]
        (by simp [List.getElem?_append_left hi,hi])
      simpa [List.getElem?_map,List.getElem?_take,hi,inst,xs] using h.symm
    · simp [List.getElem?_take,hi]

end VLean.AdmissionSoundness
