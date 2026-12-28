import Proof.EndToEnd.Selection.Literal.Terms
import Proof.K.History.Closure.Ordinary

/-! The literals in the stored terms of an ordinary family step have their slot
observations in the published context.

The checks of the step run in stages that already hold the block's own columns
and only a part of its types. So a literal paid at a stage is paid after the
publication, also when its slot is an entry of the block. A stored equation has
no check of its own. It copies its binders from the checked recursor type, and
closing a telescope keeps every literal. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Selection.Literal
open Core Core.Families TermAdmission
open K.History.Closure (formerClosed recursorClosed ctorClosed entryMember)

/-! ### Monotonicity -/

/-- Equal literal pins and slot types, and more types. -/
structure Extends (s t : Environment) : Prop where
  natAddress : t.natAddress = s.natAddress
  natCtorAddress : t.natCtorAddress = s.natCtorAddress
  stringAddress : t.stringAddress = s.stringAddress
  slotType : t.slotType = s.slotType
  constType : ∀ c n a q, s.constType c n a q → t.constType c n a q

theorem Extends.safe {s t : Environment} (ext : Extends s t) {e : VLean.Expr} (safe : Safe s e) :
    Safe t e := by
  have nat : NatPaid s → NatPaid t := by
    rintro ⟨i, a, q, pin, read⟩
    exact ⟨i, a, q, by rw [ext.natAddress]; exact pin, ext.constType _ _ _ _ read⟩
  have ctor (b) : NatCtorSlot s b → NatCtorSlot t b := by
    rintro ⟨c, p, a, pin, read⟩
    exact ⟨c, p, a, by rw [ext.natCtorAddress]; exact pin, ext.constType _ _ _ _ read⟩
  have slot (k a) : StringSlot s k a → StringSlot t k a := by
    rintro ⟨c, p, pin, read⟩
    exact ⟨c, p, by rw [ext.stringAddress]; exact pin,
      by rw [ext.slotType]; exact ext.constType _ _ _ _ read⟩
  have str : StringPaid s → StringPaid t := by
    rintro ⟨⟨i, a, q, pin, read⟩, ⟨zero, succ⟩, ofList, nil, cons, ofNat⟩
    exact ⟨⟨i, a, q, by rw [ext.stringAddress]; exact pin, ext.constType _ _ _ _ read⟩,
      ⟨ctor _ zero, ctor _ succ⟩, slot _ _ ofList, slot _ _ nil, slot _ _ cons, slot _ _ ofNat⟩
  induction e <;> simp_all only [Safe] <;> tauto

variable {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Families.Block}

theorem columns_extends : Extends (withColumns before b roles).1 (published roles before b).1 :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => .inl⟩

theorem stage_extends {es : List Entry} (inside : ∀ e ∈ es, e ∈ b.entries) :
    Extends (withTypes (withColumns before b roles) b roles es).1 (published roles before b).1 := by
  rw [columnsStage]
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => .imp_right fun ⟨e, mem, eq⟩ => ⟨e, inside e mem, eq⟩⟩

/-! ### Telescopes -/

variable {s : Environment}

theorem safe_beforeAbs {e t : VLean.Expr} {xs : List VLean.Expr} {d k : Nat} (h : Abs e xs d k t)
    (safe : Safe s t) (binders : ∀ x ∈ xs, Safe s x) : Safe s e := by
  induction h with
  | abs_hit _ _ _ _ _ _ _ entry =>
    exact binders _ (List.mem_of_getElem? (CoreSoundness.lookupExpr entry))
  | _ => (try simp only [Safe] at *); grind

theorem safe_abs {e t : VLean.Expr} {xs : List VLean.Expr} {d k : Nat} (h : Abs e xs d k t)
    (safe : Safe s e) : Safe s t := by
  induction h <;> (try simp only [Safe] at *) <;> grind

theorem safe_apps {e : VLean.Expr} {xs : List VLean.Expr} :
    Safe s (apps e xs) ↔ Safe s e ∧ ∀ x ∈ xs, Safe s x := by
  induction xs generalizing e with
  | nil => simp [apps]
  | cons x xs ih =>
    change Safe s (apps (.app e x) xs) ↔ _
    rw [ih]
    simp only [Safe, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem safe_beforeClosePi {e out : VLean.Expr} {xs : List VLean.Expr} (close : ClosePi Abs e xs out)
    (safe : Safe s out) : Safe s e ∧ ∀ x ∈ xs, Safe s x := by
  induction close with
  | close_pi_nil => exact ⟨safe, by simp⟩
  | close_pi_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    obtain ⟨⟨annotation, body⟩, before⟩ := ih safe
    have last : Safe s (.fvar d ty) := annotation
    refine ⟨safe_beforeAbs ab body (by simpa using last), ?_⟩
    intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact before x old
    · obtain rfl := List.mem_singleton.mp new; exact last

theorem safe_closeLam {e out : VLean.Expr} {xs : List VLean.Expr} (close : CloseLam Abs e xs out)
    (body : Safe s e) (binders : ∀ x ∈ xs, Safe s x) : Safe s out := by
  induction close with
  | close_lam_nil => exact body
  | close_lam_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    exact ih ⟨binders (.fvar d ty) (List.mem_append_right _ List.mem_cons_self), safe_abs ab body⟩
      (fun x mem => binders x (List.mem_append_left _ mem))

theorem safe_lamPrefix {t e tail : VLean.Expr} {n : Nat} (shape : LamPrefix t e n tail)
    (type : Safe s t) (body : Safe s tail) : Safe s e := by
  induction shape with
  | lam_prefix_nil => exact body
  | lam_prefix_step _ _ _ _ _ _ ih => exact ⟨type.1, ih type.2 body⟩

theorem safe_beforeFoldPi {ds : List VLean.Expr} {e : VLean.Expr}
    (safe : Safe s (ds.foldr VLean.Expr.pi e)) : ∀ d ∈ ds, Safe s d := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact safe.1
    · exact ih safe.2 x mem

private theorem call_safe {motive recApplied x hypType call : VLean.Expr}
    {indices args : List VLean.Expr}
    (hyp : ClosePi Abs (.app (apps motive indices) (apps x args)) args hypType)
    (recur : CloseLam Abs (.app (apps recApplied indices) (apps x args)) args call)
    (type : Safe s hypType) (head : Safe s recApplied) : Safe s call := by
  obtain ⟨⟨motiveApp, field⟩, binders⟩ := safe_beforeClosePi hyp type
  exact safe_closeLam recur ⟨safe_apps.mpr ⟨head, (safe_apps.mp motiveApp).2⟩, field⟩ binders

private theorem rule_safe {pre fields hyps calls : List VLean.Expr} {result minorType rhs : VLean.Expr}
    {depth : Nat} (binders : ∀ x ∈ pre, Safe s x) (member : .fvar depth minorType ∈ pre)
    (type : ClosePi Abs result (fields ++ hyps) minorType)
    (recursion : (∀ h ∈ hyps, Safe s h) → ∀ c ∈ calls, Safe s c)
    (body : CloseLam Abs (apps (apps (.fvar depth minorType) fields) calls) (pre ++ fields) rhs) :
    Safe s rhs := by
  have minor := binders _ member
  have vars := (safe_beforeClosePi type minor).2
  have fieldSafe := fun x mem => vars x (List.mem_append_left _ mem)
  exact safe_closeLam body
    (safe_apps.mpr ⟨safe_apps.mpr ⟨minor, fieldSafe⟩,
      recursion fun h mem => vars h (List.mem_append_right _ mem)⟩)
    fun x mem => (List.mem_append.mp mem).elim (binders x) (fieldSafe x)

/-! ### The six kinds of steps -/

/-- The literals of the stored terms of one member are paid in `s`. -/
structure MemberSafe (s : Environment) (m : Member) : Prop where
  former : Safe s m.former.type
  recursor : Safe s m.recursor.type
  ctors : ∀ c ∈ m.ctors, Safe s c.type ∧ Safe s c.rhs

private theorem former_safe {t : VLean.Expr} (formed : ∃ u, HasSort (withColumns before b roles) t u)
    (closed : t.fvb = 0) : Safe (published roles before b).1 t := by
  obtain ⟨_, _, check, _⟩ := formed
  exact columns_extends.safe (of_check check closed)

private theorem ctor_safe {t : VLean.Expr}
    (formed : ∃ u, HasSort (withTypes (withColumns before b roles) b roles b.formers) t u)
    (closed : t.fvb = 0) : Safe (published roles before b).1 t := by
  obtain ⟨_, _, check, _⟩ := formed
  exact (stage_extends fun e mem => List.mem_append_left _ (List.mem_append_left _ mem)).safe
    (of_check check closed)

private theorem recursor_safe {t : VLean.Expr}
    (formed : ∃ u, Check (withTypes (withColumns before b roles) b roles b.entries).1
      (withTypes (withColumns before b roles) b roles b.entries).2 t (.sort u))
    (closed : t.fvb = 0) : Safe (published roles before b).1 t := by
  obtain ⟨_, check⟩ := formed
  exact (stage_extends fun _ mem => mem).safe (of_check check closed)

private theorem indexed_safe {m : Member}
    (family : IndexedMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) :
    MemberSafe (published roles before b).1 m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_, _, params, indices, _, _, minors, motiveDepth, majorDepth, _, _, motiveType, erasure,
    _, _, minorCount, flagCount, rows, shape⟩ := family.shape
  have recursor := recursor_safe shape.formed (recursorClosed types mem)
  have binders := (safe_beforeClosePi shape.typeShape recursor).2
  refine ⟨former_safe family.formed (formerClosed types mem), recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minors) (i := j) (by omega)
  have row := rows j c _ _ at' minor (List.getElem?_eq_getElem (by omega))
  obtain ⟨_, fields, _, _, _, depth, minorType, _, _, _, equation, _⟩ := row.shape
  refine ⟨ctor_safe row.formed (ctorClosed types mem hc), ?_⟩
  have inPrefix := List.mem_of_getElem? minor
  rw [equation.localExpr] at inPrefix
  apply rule_safe (hyps := []) (calls := []) (fields := fields) (depth := depth) (minorType := minorType)
    (fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx)))
    (List.mem_append_right _ (List.mem_cons_of_mem _ inPrefix))
    (by simpa only [List.append_nil] using equation.typeShape) (by simp)
  simpa only [apps, List.foldl_nil, equation.localExpr] using equation.equationBody

private theorem recursive_calls {ΓF : Context} {m : Member}
    {params fields domains hyps calls walked recs : List VLean.Expr}
    {motive recApplied : VLean.Expr} {depth : Nat} {flag : Bool}
    (fold : RecursiveFields ann ΓF b m params depth motive recApplied fields domains hyps calls walked recs flag)
    (head : Safe s recApplied) : (∀ t ∈ hyps, Safe s t) → ∀ c ∈ calls, Safe s c := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ hypType _ _ _ _ _ _ _ hyp recur ih =>
    intro all c mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun t ht => all t (List.mem_append_left _ ht)) c old
    · obtain rfl := List.mem_singleton.mp new
      exact call_safe hyp recur (all (.fvar _ _) (List.mem_append_right _ (List.mem_singleton_self _))) head

private theorem recursive_safe {m : Member}
    (family : RecursiveMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) :
    MemberSafe (published roles before b).1 m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_, _, params, indices, _, _, minors, motiveDepth, majorDepth, _, _, motiveType, erasure, recursion,
    _, _, minorCount, flagCount, recCount, _, rows, shape⟩ := family.shape
  have recursor := recursor_safe shape.formed (recursorClosed types mem)
  have binders := (safe_beforeClosePi shape.typeShape recursor).2
  have pre := fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨former_safe family.formed (formerClosed types mem), recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minors) (i := j) (by omega)
  have row := rows j c _ _ _ at' minor (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, fold, _, equation, _⟩ := row.shape
  refine ⟨ctor_safe row.formed (ctorClosed types mem hc), ?_⟩
  have inPrefix := List.mem_of_getElem? minor
  rw [equation.localExpr] at inPrefix
  apply rule_safe pre (List.mem_append_right _ (List.mem_cons_of_mem _ inPrefix)) equation.typeShape
    (recursive_calls fold (safe_apps.mpr ⟨trivial, pre⟩))
  simpa only [equation.localExpr] using equation.equationBody

private theorem mutual_calls {ΓF : Context}
    {params pre motives fields domains hyps calls walked recs : List VLean.Expr}
    {depth : Nat} {flag : Bool}
    (fold : MutualFields ann ΓF b params pre motives depth fields domains hyps calls walked recs flag)
    (binders : ∀ x ∈ pre, Safe s x) : (∀ t ∈ hyps, Safe s t) → ∀ c ∈ calls, Safe s c := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ target _ _ _ member _ _ _ hyp recur ih =>
    intro all c mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun t ht => all t (List.mem_append_left _ ht)) c old
    · obtain rfl := List.mem_singleton.mp new
      exact call_safe hyp recur (all (.fvar _ _) (List.mem_append_right _ (List.mem_singleton_self _)))
        (safe_apps.mpr ⟨trivial, binders⟩)

private theorem mutual_safe {L : MutualLayout}
    (family : MutualFamily roles ann (withColumns before b roles) b L)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
    {m : Member} (mem : m ∈ b.members) : MemberSafe (published roles before b).1 m := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨ml, layout⟩ : ∃ ml, L.members[i]? = some ml :=
    ⟨_, List.getElem?_eq_getElem (by rw [family.memberCount]; exact lt)⟩
  have checked := family.members i m _ at' layout
  have recursor := recursor_safe checked.recursor.formed (recursorClosed types mem)
  have binders := (safe_beforeClosePi checked.recursor.typeShape recursor).2
  have pre := fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨former_safe (family.formed m mem) (formerClosed types mem), recursor, ?_⟩
  intro c hc
  obtain ⟨j, atc⟩ := List.mem_iff_getElem?.mp hc
  have ltc := (List.getElem?_eq_some_iff.mp atc).1
  obtain ⟨cl, row⟩ : ∃ cl, ml.ctors[j]? = some cl :=
    ⟨_, List.getElem?_eq_getElem (by rw [checked.ctorCount]; exact ltc)⟩
  have ctor := checked.ctors j c _ atc row
  refine ⟨ctor_safe ctor.formed (ctorClosed types mem hc), ?_⟩
  have inPrefix : cl.minor ∈ L.prefixVars :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? layout,
      List.mem_map_of_mem (List.mem_of_getElem? row)⟩)
  exact rule_safe pre inPrefix ctor.minor.typeShape (mutual_calls ctor.fold pre) ctor.minor.equationBody

private theorem empty_safe {m : Member} (family : EmptyMember roles (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) :
    MemberSafe (published roles before b).1 m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_, sort⟩ := family.formerSort
  exact ⟨sort ▸ trivial, recursor_safe family.formed (recursorClosed types mem),
    by simp [family.noConstructors]⟩

/-- The direct constructor reads its field before the block's types. -/
private theorem direct_ctor_safe {ΓR : Context} {m : Member} {l : Level} {j : Nat} {c : Constructor}
    {minor : VLean.Expr} (step : DirectConstructor ann (withColumns before b roles) ΓR b m l j c minor)
    (recursor : Safe (published roles before b).1 m.recursor.type)
    (minorSafe : Safe (published roles before b).1 minor) :
    Safe (published roles before b).1 c.type ∧ Safe (published roles before b).1 c.rhs := by
  obtain ⟨field, read, rfl, body⟩ := step.shape
  cases read with
  | nullary _ shape => exact ⟨shape ▸ trivial, safe_lamPrefix body recursor trivial⟩
  | field domain shifted _ shape closed _ formed =>
    obtain ⟨_, sort, _⟩ := formed
    exact ⟨shape ▸ ⟨former_safe ⟨_, sort⟩ closed.1, trivial⟩,
      safe_lamPrefix body recursor ⟨minorSafe.1, trivial, trivial⟩⟩

private theorem direct_shape_safe {ΓR : Context} {m : Member} {minorTypes : List VLean.Expr}
    (shape : DirectRecursorShape ΓR b m minorTypes) (recursor : Safe s m.recursor.type) :
    ∀ t ∈ minorTypes, Safe s t := by
  rw [shape.typeShape] at recursor
  exact safe_beforeFoldPi recursor.2

private theorem direct_safe {m : Member}
    (family : DirectMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) :
    MemberSafe (published roles before b).1 m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l, minorTypes, sort, _, shape, rows⟩ := family.shape
  have recursor := recursor_safe shape.formed (recursorClosed types mem)
  refine ⟨sort ▸ trivial, recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minorTypes) (i := j) (by rw [shape.minorCount]; exact lt)
  exact direct_ctor_safe (rows j c _ at' minor) recursor
    (direct_shape_safe shape recursor _ (List.mem_of_getElem? minor))

private theorem direct_recursive_safe {m : Member}
    (family : DirectRecursiveMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) :
    MemberSafe (published roles before b).1 m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l, minorTypes, flags, sort, _, shape, flagCount, _, rows⟩ := family.shape
  have recursor := recursor_safe shape.formed (recursorClosed types mem)
  refine ⟨sort ▸ trivial, recursor, ?_⟩
  intro c hc
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minorTypes) (i := j) (by rw [shape.minorCount]; exact lt)
  have flag := List.getElem?_eq_getElem (l := flags) (i := j) (by rw [flagCount]; exact lt)
  have row := rows j c _ _ at' minor flag
  generalize flags[j]'_ = recursive at row
  cases row with
  | ordinary step =>
    exact direct_ctor_safe step recursor (direct_shape_safe shape recursor _ (List.mem_of_getElem? minor))
  | recursive _ type _ body _ =>
    refine ⟨type ▸ ⟨trivial, trivial⟩,
      safe_lamPrefix body recursor ⟨trivial, ⟨trivial, trivial⟩, safe_apps.mpr ⟨trivial, ?_⟩⟩⟩
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    trivial

theorem members_safe {after : Context} (step : FamilyStep roles ann before b after) :
    ∀ m ∈ b.members, MemberSafe after.1 m := by
  have only {m : Member} (single : b.members = [m]) (safe : MemberSafe (published roles before b).1 m) :
      ∀ m ∈ b.members, MemberSafe (published roles before b).1 m := by
    rw [single]; intro x hx; exact List.mem_singleton.mp hx ▸ safe
  cases step with
  | nonrecursive m family _ _ _ types => exact only family.single (indexed_safe family types)
  | recursive m family _ _ _ types => exact only family.single (recursive_safe family types)
  | «mutual» layout family _ _ _ types => exact fun _ mem => mutual_safe family types mem
  | empty m family _ _ _ types => exact only family.single (empty_safe family types)
  | direct m family _ _ _ types => exact only family.single (direct_safe family types)
  | directRecursive m family _ _ _ types => exact only family.single (direct_recursive_safe family types)

/-- Every literal in a declared type or a stored equation of an ordinary family
step has its slot observations in the context after the step. The indices of the
block need not be fresh, because the stages of the step already replace the
columns at these indices. -/
theorem family_safe {after : Context} {B : Families.Block} (step : FamilyStep roles ann before B after) :
    (∀ e ∈ B.entries, Safe after.1 e.constant.type) ∧
      (∀ m ∈ B.members, ∀ c ∈ m.ctors, Safe after.1 c.rhs) := by
  have safe := members_safe step
  refine ⟨fun e mem => ?_, fun m mem c hc => ((safe m mem).ctors c hc).2⟩
  obtain ⟨m, hm, eq | eq | ⟨c, hc, eq⟩⟩ := entryMember mem
  · exact eq ▸ (safe m hm).former
  · exact eq ▸ (safe m hm).recursor
  · rw [eq]; exact ((safe m hm).ctors c hc).1

end VLean.EndToEnd.Selection.Literal

#print axioms VLean.EndToEnd.Selection.Literal.family_safe
