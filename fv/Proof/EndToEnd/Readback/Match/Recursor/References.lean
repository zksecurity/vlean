import Proof.K.History.Closure.Ordinary
import Proof.TermAdmission.PublicSupport

/-! The references of the recursors of an ordinary family step.

`Closure.familyKept` bounds the constants of the stored terms, but not the
owners of their projections. The public reader names these owners too. The type
of a recursor is checked, so it has full references. A stored equation copies
its binders from this type, and closing a telescope keeps every owner. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Match.Support
open Core Core.Families TermAdmission
open K.History.Closure (Receives recursorClosed ctorEntry)

variable {K : Nat → Prop}

theorem refs_beforeAbs {e t : Expr} {xs : List Expr} {d k : Nat} (h : Abs e xs d k t)
    (refs : References K t) (binders : ∀ x ∈ xs, References K x) : References K e := by
  induction h with
  | abs_hit _ _ _ _ _ _ _ entry =>
    exact binders _ (List.mem_of_getElem? (CoreSoundness.lookupExpr entry))
  | _ => (try simp only [References] at *) <;> grind

theorem refs_abs {e t : Expr} {xs : List Expr} {d k : Nat} (h : Abs e xs d k t)
    (refs : References K e) : References K t := by
  induction h <;> (try simp only [References] at *) <;> grind

theorem refs_apps {e : Expr} {xs : List Expr} :
    References K (apps e xs) ↔ References K e ∧ ∀ x ∈ xs, References K x := by
  induction xs generalizing e with
  | nil => simp [apps]
  | cons x xs ih =>
    change References K (apps (.app e x) xs) ↔ _
    rw [ih]
    simp only [References, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem refs_beforeClosePi {e out : Expr} {xs : List Expr} (close : ClosePi Abs e xs out)
    (refs : References K out) : References K e ∧ ∀ x ∈ xs, References K x := by
  induction close with
  | close_pi_nil => exact ⟨refs, by simp⟩
  | close_pi_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    obtain ⟨⟨annotation, body⟩, before⟩ := ih refs
    have last : References K (.fvar d ty) := annotation
    refine ⟨refs_beforeAbs ab body (by simpa using last), ?_⟩
    intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact before x old
    · obtain rfl := List.mem_singleton.mp new; exact last

theorem refs_closeLam {e out : Expr} {xs : List Expr} (close : CloseLam Abs e xs out)
    (body : References K e) (binders : ∀ x ∈ xs, References K x) : References K out := by
  induction close with
  | close_lam_nil => exact body
  | close_lam_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    exact ih ⟨binders (.fvar d ty) (List.mem_append_right _ List.mem_cons_self), refs_abs ab body⟩
      (fun x mem => binders x (List.mem_append_left _ mem))

theorem refs_lamPrefix {t e tail : Expr} {n : Nat} (shape : LamPrefix t e n tail)
    (type : References K t) (body : References K tail) : References K e := by
  induction shape with
  | lam_prefix_nil => exact body
  | lam_prefix_step _ _ _ _ _ _ ih => exact ⟨type.1, ih type.2 body⟩

theorem refs_beforeFoldPi {ds : List Expr} {e : Expr} (refs : References K (ds.foldr Expr.pi e)) :
    ∀ d ∈ ds, References K d := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact refs.1
    · exact ih refs.2 x mem

private theorem call_refs {motive recApplied x hypType call : Expr} {indices args : List Expr}
    (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
    (recur : CloseLam Abs (.app (apps recApplied indices) (apps x args)) args call)
    (type : References K hypType) (head : References K recApplied) : References K call := by
  obtain ⟨⟨motiveApp, field⟩, binders⟩ := refs_beforeClosePi hyp type
  exact refs_closeLam recur ⟨refs_apps.mpr ⟨head, (refs_apps.mp motiveApp).2⟩, field⟩ binders

private theorem rule_refs {pre fields hyps calls : List Expr} {result minorType rhs : Expr} {depth : Nat}
    (binders : ∀ x ∈ pre, References K x) (member : .fvar depth minorType ∈ pre)
    (type : ClosePi Abs result (fields ++ hyps) minorType)
    (recursion : (∀ h ∈ hyps, References K h) → ∀ c ∈ calls, References K c)
    (body : CloseLam Abs (apps (apps (.fvar depth minorType) fields) calls) (pre ++ fields) rhs) :
    References K rhs := by
  have minor := binders _ member
  have vars := (refs_beforeClosePi type minor).2
  have fieldRefs := fun x mem => vars x (List.mem_append_left _ mem)
  exact refs_closeLam body
    (refs_apps.mpr ⟨refs_apps.mpr ⟨minor, fieldRefs⟩,
      recursion fun h mem => vars h (List.mem_append_right _ mem)⟩)
    fun x mem => (List.mem_append.mp mem).elim (binders x) (fieldRefs x)

/-- The recursor type of a member and its equations refer only to `K`. -/
structure RecursorRefs (K : Nat → Prop) (m : Member) : Prop where
  type : References K m.recursor.type
  rhs : ∀ c ∈ m.ctors, References K c.rhs

variable {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block}

private theorem recursor_refs (h : Receives K before b) {t : Expr}
    (formed : ∃ u, Check (withTypes (withColumns before b roles) b roles b.entries).1
      (withTypes (withColumns before b roles) b roles b.entries).2 t (.sort u))
    (closed : t.fvb = 0) : References K t := by
  obtain ⟨u, check⟩ := formed
  exact closedCheckReferences (h.stage fun _ mem => mem) check closed

private theorem indexed_refs {m : Member} (family : IndexedMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    RecursorRefs K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_, _, params, indices, _, _, minors, motiveDepth, majorDepth, _, _, motiveType, erasure,
    _, _, minorCount, flagCount, rows, shape⟩ := family.shape
  have recursor := recursor_refs h shape.formed (recursorClosed types mem)
  have binders := (refs_beforeClosePi shape.typeShape recursor).2
  refine ⟨recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minors) (i := j) (by omega)
  have row := rows j c _ _ at' minor (List.getElem?_eq_getElem (by omega))
  obtain ⟨_, fields, _, _, _, depth, minorType, _, _, _, equation, _⟩ := row.shape
  have inPrefix := List.mem_of_getElem? minor
  rw [equation.localExpr] at inPrefix
  apply rule_refs (hyps := []) (calls := []) (fields := fields) (depth := depth) (minorType := minorType)
    (fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx)))
    (List.mem_append_right _ (List.mem_cons_of_mem _ inPrefix))
    (by simpa only [List.append_nil] using equation.typeShape) (by simp)
  simpa only [apps, List.foldl_nil, equation.localExpr] using equation.equationBody

private theorem recursive_calls {ΓF : Context} {m : Member}
    {params fields domains hyps calls walked recs : List Expr}
    {motive recApplied : Expr} {depth : Nat} {flag : Bool}
    (fold : RecursiveFields ann ΓF b m params depth motive recApplied fields domains hyps calls walked recs flag)
    (head : References K recApplied) :
    (∀ t ∈ hyps, References K t) → ∀ c ∈ calls, References K c := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ hypType _ _ _ _ _ _ _ hyp recur ih =>
    intro all c mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun t ht => all t (List.mem_append_left _ ht)) c old
    · obtain rfl := List.mem_singleton.mp new
      exact call_refs hyp recur (all (.fvar _ _) (List.mem_append_right _ (List.mem_singleton_self _))) head

private theorem recursive_refs {m : Member}
    (family : RecursiveMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    RecursorRefs K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_, _, params, indices, _, _, minors, motiveDepth, majorDepth, _, _, motiveType, erasure, recursion,
    _, _, minorCount, flagCount, recCount, _, rows, shape⟩ := family.shape
  have recursor := recursor_refs h shape.formed (recursorClosed types mem)
  have binders := (refs_beforeClosePi shape.typeShape recursor).2
  have pre := fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minors) (i := j) (by omega)
  have row := rows j c _ _ _ at' minor (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fold, _, equation, _⟩ := row.shape
  have inPrefix := List.mem_of_getElem? minor
  rw [equation.localExpr] at inPrefix
  apply rule_refs pre (List.mem_append_right _ (List.mem_cons_of_mem _ inPrefix)) equation.typeShape
    (recursive_calls fold (refs_apps.mpr ⟨h.recursor mem, pre⟩))
  simpa only [equation.localExpr] using equation.equationBody

private theorem mutual_calls {ΓF : Context} {params pre motives fields domains hyps calls walked recs : List Expr}
    {depth : Nat} {flag : Bool}
    (fold : MutualFields ann ΓF b params pre motives depth fields domains hyps calls walked recs flag)
    (binders : ∀ x ∈ pre, References K x) (heads : ∀ m ∈ b.members, K m.recursor.index) :
    (∀ t ∈ hyps, References K t) → ∀ c ∈ calls, References K c := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ target _ _ _ member _ _ _ hyp recur ih =>
    intro all c mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun t ht => all t (List.mem_append_left _ ht)) c old
    · obtain rfl := List.mem_singleton.mp new
      exact call_refs hyp recur (all (.fvar _ _) (List.mem_append_right _ (List.mem_singleton_self _)))
        (refs_apps.mpr ⟨heads target (List.mem_of_getElem? member), binders⟩)

private theorem mutual_refs {L : MutualLayout}
    (family : MutualFamily roles ann (withColumns before b roles) b L)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b)
    {m : Member} (mem : m ∈ b.members) : RecursorRefs K m := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨ml, layout⟩ : ∃ ml, L.members[i]? = some ml :=
    ⟨_, List.getElem?_eq_getElem (by rw [family.memberCount]; exact lt)⟩
  have checked := family.members i m _ at' layout
  have recursor := recursor_refs h checked.recursor.formed (recursorClosed types mem)
  have binders := (refs_beforeClosePi checked.recursor.typeShape recursor).2
  have pre := fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨recursor, ?_⟩
  intro c hc
  obtain ⟨j, atc⟩ := List.mem_iff_getElem?.mp hc
  have ltc := (List.getElem?_eq_some_iff.mp atc).1
  obtain ⟨cl, row⟩ : ∃ cl, ml.ctors[j]? = some cl :=
    ⟨_, List.getElem?_eq_getElem (by rw [checked.ctorCount]; exact ltc)⟩
  have ctor := checked.ctors j c _ atc row
  have inPrefix : cl.minor ∈ L.prefixVars :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? layout,
      List.mem_map_of_mem (List.mem_of_getElem? row)⟩)
  exact rule_refs pre inPrefix ctor.minor.typeShape
    (mutual_calls ctor.fold pre fun _ hm => h.recursor hm) ctor.minor.equationBody

private theorem direct_ctor_refs {ΓR : Context} {m : Member} {l : Level} {j : Nat} {c : Constructor}
    {minor : Expr} (step : DirectConstructor ann (withColumns before b roles) ΓR b m l j c minor)
    (recursor : References K m.recursor.type) (minorRefs : References K minor) : References K c.rhs := by
  obtain ⟨field, read, rfl, body⟩ := step.shape
  cases read with
  | nullary => exact refs_lamPrefix body recursor trivial
  | field => exact refs_lamPrefix body recursor ⟨minorRefs.1, trivial, trivial⟩

private theorem direct_shape_refs {ΓR : Context} {m : Member} {minorTypes : List Expr}
    (shape : DirectRecursorShape ΓR b m minorTypes) (recursor : References K m.recursor.type) :
    ∀ t ∈ minorTypes, References K t := by
  rw [shape.typeShape] at recursor
  exact refs_beforeFoldPi recursor.2

private theorem direct_refs {m : Member} (family : DirectMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    RecursorRefs K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l, minorTypes, sort, _, shape, rows⟩ := family.shape
  have recursor := recursor_refs h shape.formed (recursorClosed types mem)
  refine ⟨recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minorTypes) (i := j) (by rw [shape.minorCount]; exact lt)
  exact direct_ctor_refs (rows j c _ at' minor) recursor
    (direct_shape_refs shape recursor _ (List.mem_of_getElem? minor))

private theorem direct_recursive_refs {m : Member}
    (family : DirectRecursiveMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    RecursorRefs K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l, minorTypes, flags, sort, _, shape, flagCount, _, rows⟩ := family.shape
  have recursor := recursor_refs h shape.formed (recursorClosed types mem)
  refine ⟨recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minorTypes) (i := j) (by rw [shape.minorCount]; exact lt)
  have flag := List.getElem?_eq_getElem (l := flags) (i := j) (by rw [flagCount]; exact lt)
  have row := rows j c _ _ at' minor flag
  generalize flags[j]'_ = recursive at row
  cases row with
  | ordinary step =>
    exact direct_ctor_refs step recursor (direct_shape_refs shape recursor _ (List.mem_of_getElem? minor))
  | recursive _ type _ body _ =>
    refine refs_lamPrefix body recursor ⟨h.former mem, ⟨trivial, trivial⟩, refs_apps.mpr ⟨h.recursor mem, ?_⟩⟩
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    trivial

/-- The recursors of an ordinary step refer only to constants that are typed
before the step or published by it. -/
theorem family_refs {after : Context} (step : FamilyStep roles ann before b after) (h : Receives K before b) :
    ∀ m ∈ b.members, RecursorRefs K m := by
  have only {m : Member} (single : b.members = [m]) (refs : RecursorRefs K m) :
      ∀ m ∈ b.members, RecursorRefs K m := by
    rw [single]; intro x hx; exact List.mem_singleton.mp hx ▸ refs
  cases step with
  | nonrecursive m family _ _ _ types => exact only family.single (indexed_refs family types h)
  | recursive m family _ _ _ types => exact only family.single (recursive_refs family types h)
  | «mutual» layout family _ _ _ types => exact fun _ mem => mutual_refs family types h mem
  | empty m family _ _ _ types =>
    exact only family.single ⟨recursor_refs h family.formed
      (recursorClosed types (family.single ▸ List.mem_singleton_self m)), by simp [family.noConstructors]⟩
  | direct m family _ _ _ types => exact only family.single (direct_refs family types h)
  | directRecursive m family _ _ _ types => exact only family.single (direct_recursive_refs family types h)

end VLean.EndToEnd.Match.Support
