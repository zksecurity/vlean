import Proof.Families.MajorDomain

set_option autoImplicit false
namespace VLean.TermAdmission
open VLean.Core VLean.CoreSoundness
open ConLeche.Expr

/-- `bindLocals` for a term under `s` binders already crossed: the abstraction of each local
sits `s` deeper. -/
def bindLocalsAt (s : Nat) : List Nat → ConLeche.Expr → ConLeche.Expr
  | [], e => e
  | d :: ds, e => (bindLocalsAt s ds e).abstract1 d (s + ds.length)

theorem bindLocalsAt_zero (ds : List Nat) (e : ConLeche.Expr) : bindLocalsAt 0 ds e = bindLocals ds e := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,bindLocals,ih,Nat.zero_add]

theorem bindLocalsAt_forallE (s : Nat) (ds : List Nat) (A B : ConLeche.Expr) :
    bindLocalsAt s ds (.forallE A B) = .forallE (bindLocalsAt s ds A) (bindLocalsAt (s+1) ds B) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [bindLocalsAt,ih,abstract1]
    congr 2; omega

theorem bindLocalsAt_app (s : Nat) (ds : List Nat) (f a : ConLeche.Expr) :
    bindLocalsAt s ds (.app f a) = .app (bindLocalsAt s ds f) (bindLocalsAt s ds a) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,ih,abstract1]

theorem piTele_abstract1 (x : ConLeche.Expr) (d k : Nat) :
    (x.abstract1 d k).piTele = ((x.piTele).1, (x.piTele).2.abstract1 d (k + (x.piTele).1)) := by
  induction x generalizing k with
  | forallE A B _ ih =>
    simp only [abstract1,piTele]
    rw [ih (k+1)]
    simp only [Prod.mk.injEq, true_and]
    congr 1; omega
  | fvar i t => by_cases h : i = d <;> simp [abstract1,piTele,h]
  | _ => simp [abstract1,piTele]

theorem piTele_bindLocalsAt (s : Nat) (ds : List Nat) (e : ConLeche.Expr) :
    (bindLocalsAt s ds e).piTele = ((e.piTele).1, bindLocalsAt (s + (e.piTele).1) ds (e.piTele).2) := by
  induction ds with
  | nil => simp [bindLocalsAt]
  | cons d ds ih =>
    simp only [bindLocalsAt, piTele_abstract1, ih]
    simp only [Prod.mk.injEq, true_and]
    congr 1; omega


theorem getAppFn_abstract1 (x : ConLeche.Expr) (d k : Nat) :
    (x.abstract1 d k).getAppFn = x.getAppFn.abstract1 d k := by
  induction x generalizing k with
  | app f a ihf _ => simp only [abstract1,getAppFn,ihf]
  | fvar i t => by_cases h : i = d <;> simp [abstract1,getAppFn,h]
  | _ => simp [abstract1,getAppFn]

theorem getAppFn_bindLocalsAt (s : Nat) (ds : List Nat) (e : ConLeche.Expr) :
    (bindLocalsAt s ds e).getAppFn = bindLocalsAt s ds e.getAppFn := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [bindLocalsAt,getAppFn_abstract1,ih]

theorem bindLocalsAt_fvar_free (s : Nat) (ds : List Nat) (k : Nat) (a : ConLeche.Expr) (h : k ∉ ds) :
    bindLocalsAt s ds (.fvar k a) = .fvar k a := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.mem_cons,not_or] at h
    simp [bindLocalsAt,ih h.2,abstract1,h.1]

theorem bindLocalsAt_fvar_at (s : Nat) {ds : List Nat} (distinct : ds.Nodup) {i d : Nat} (atD : ds[i]? = some d)
    (a : ConLeche.Expr) : bindLocalsAt s ds (.fvar d a) = .bvar (s + ds.length - 1 - i) := by
  induction ds generalizing i with
  | nil => simp at atD
  | cons h t ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj atD
      simp [bindLocalsAt,bindLocalsAt_fvar_free _ _ _ _ (List.nodup_cons.mp distinct).1,abstract1]
    | succ i =>
      change t[i]? = some d at atD
      rw [bindLocalsAt,ih (List.nodup_cons.mp distinct).2 atD,abstract1]
      simp only [List.length_cons]; congr 1; omega

theorem stripPis_abstract1_mapIdx {k : Nat} {e : ConLeche.Expr} {ds : List ConLeche.Expr}
    {body : ConLeche.Expr} (tel : e.stripPis k = some (ds,body)) (d s : Nat) :
    (e.abstract1 d s).stripPis k = some (ds.mapIdx (fun j a => a.abstract1 d (s+j)), body.abstract1 d (s+k)) := by
  induction k generalizing e ds s with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tel)
    rfl
  | succ k ih =>
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ys,z⟩,ht,eq⟩ := Option.map_eq_some_iff.mp tel
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have := ih ht (s+1)
      have h2 : (fun j (a : ConLeche.Expr) => a.abstract1 d (s+1+j)) = fun j a => a.abstract1 d (s + (j+1)) := by
        funext j a; rw [show s+1+j = s+(j+1) by omega]
      rw [h2] at this
      change (stripPis k (B.abstract1 d (s+1))).map _ = _
      rw [this]
      simp only [Option.map_some,List.mapIdx_cons,Nat.add_zero]
      rw [show s+1+k = s+(k+1) by omega]

/-- The domain of the `q`-th local of a closed telescope, in the telescope's own context. -/
def closeDoms (ns : Names) (xs : List VLean.Expr) : List ConLeche.Expr :=
  xs.mapIdx fun q x => bindLocals ((xs.map localDepth).take q) (term ns id (localDomain x))

theorem closePiAt_cons (ns : Names) (d : Nat) (a : VLean.Expr) (xs : List VLean.Expr) (body : ConLeche.Expr) :
    closePiAt ns id (.fvar d a :: xs) body =
      .forallE (term ns id a) ((closePiAt ns id xs body).abstract1 d 0) := rfl

theorem closeDoms_cons (ns : Names) (d : Nat) (a : VLean.Expr) (xs : List VLean.Expr) :
    closeDoms ns (.fvar d a :: xs) =
      term ns id a :: (closeDoms ns xs).mapIdx (fun j a' => a'.abstract1 d (0+j)) := by
  unfold closeDoms
  rw [List.mapIdx_cons]
  simp only [List.map_cons,List.take_zero,bindLocals,localDomain]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_mapIdx,List.take_succ_cons,bindLocals,List.length_take,
      List.length_map,localDepth,Nat.zero_add]
    have : j < xs.length := by simpa using h1
    rw [Nat.min_eq_left (Nat.le_of_lt this)]

theorem closePiAt_strip (ns : Names) (xs : List VLean.Expr)
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x)) (body : ConLeche.Expr) :
    (closePiAt ns id xs body).stripPis xs.length =
      some (closeDoms ns xs, bindLocals (xs.map localDepth) body) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tl := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    have tel := stripPis_abstract1_mapIdx tl (localDepth x) 0
    have vx := vars x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl k A =>
      rw [closePiAt_cons,List.length_cons]
      change (stripPis xs.length ((closePiAt ns id xs body).abstract1 k 0)).map _ = _
      rw [show localDepth (.fvar k A) = k from rfl] at tel
      rw [tel,closeDoms_cons]
      simp [bindLocals,localDepth]

theorem piTele_closePiAt (ns : Names) (xs : List VLean.Expr)
    (vars : ∀ x ∈ xs, x = .fvar (localDepth x) (localDomain x)) (e : ConLeche.Expr) :
    (closePiAt ns id xs e).piTele =
      (xs.length + (e.piTele).1, bindLocalsAt (e.piTele).1 (xs.map localDepth) (e.piTele).2) := by
  induction xs with
  | nil => simp [closePiAt,bindLocalsAt]
  | cons x xs ih =>
    have tl := ih (fun y hy => vars _ (List.mem_cons_of_mem _ hy))
    have vx := vars x List.mem_cons_self
    cases x <;> cases vx
    case fvar.refl k A =>
      rw [closePiAt_cons]
      simp only [piTele,piTele_abstract1,tl,localDepth,List.map_cons,bindLocalsAt,List.length_cons,
        List.length_map,Prod.mk.injEq]
      constructor
      · omega
      · congr 1; omega

theorem stripPis_bindLocalsAt {k : Nat} {e : ConLeche.Expr} {xs : List ConLeche.Expr} {body : ConLeche.Expr}
    (tel : e.stripPis k = some (xs,body)) (s : Nat) (ds : List Nat) :
    (bindLocalsAt s ds e).stripPis k =
      some (xs.mapIdx (fun i a => bindLocalsAt (s+i) ds a),bindLocalsAt (s+k) ds body) := by
  induction ds with
  | nil =>
    simp only [bindLocalsAt,tel]
    congr 2
    apply List.ext_getElem <;> simp
  | cons d ds ih =>
    have := stripPis_abstract1_mapIdx ih d (s+ds.length)
    simp only [bindLocalsAt,this,List.mapIdx_mapIdx]
    congr 2
    · apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_mapIdx,Function.comp,bindLocalsAt]
      congr 1; omega
    · congr 1; omega

theorem getAppArgs_abstract1 (x : ConLeche.Expr) (d k : Nat) :
    (x.abstract1 d k).getAppArgs = x.getAppArgs.map (·.abstract1 d k) := by
  induction x generalizing k with
  | app f a ihf _ => simp [abstract1,getAppArgs,ihf]
  | fvar i t => by_cases h : i = d <;> simp [abstract1,getAppArgs,h]
  | _ => simp [abstract1,getAppArgs]

theorem getAppArgs_bindLocalsAt (s : Nat) (ds : List Nat) (e : ConLeche.Expr) :
    (bindLocalsAt s ds e).getAppArgs = e.getAppArgs.map (bindLocalsAt s ds) := by
  induction ds with
  | nil => simp [bindLocalsAt]
  | cons d ds ih => simp only [bindLocalsAt,getAppArgs_abstract1,ih,List.map_map]; rfl

theorem dropVars_bvar : ∀ (n k : Nat), n ≤ k → (ConLeche.Expr.bvar k).dropVars n = .bvar (k - n)
  | 0, k, _ => rfl
  | n+1, k, h => by
    have : k ≠ 0 := by omega
    have e : (ConLeche.Expr.bvar k).instantiate1 (.sort .zero) = .bvar (k-1) := by
      simp [ConLeche.Expr.instantiate1,this]
    simp only [ConLeche.Expr.dropVars,e]
    rw [dropVars_bvar n (k-1) (by omega)]
    congr 1; omega

end VLean.TermAdmission
