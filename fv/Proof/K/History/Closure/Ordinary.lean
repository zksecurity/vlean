import Proof.K.History.Closure.Closing
import Proof.Families.PrefixReferences
import Proof.Families.StageContexts

/-! Every term published by an ordinary family step mentions only the constants
typed after the step. The step's own checks give the types. The stored
equations copy the binders of the checked recursor type. -/

set_option autoImplicit false
namespace VLean.K.History.Closure
open VLean.Core VLean.Core.Families VLean.CoreSoundness.Locality VLean.TermAdmission

variable {roles : Roles} {ann : Nat → Option Nat} {before : Context} {b : Block}

/-- The stored terms of one member mention only constants in `K`. -/
structure MemberKept (K : Nat → Prop) (m : Member) : Prop where
  former : Kept K m.former.type
  recursor : Kept K m.recursor.type
  ctors : ∀ c ∈ m.ctors, Kept K c.type ∧ Kept K c.rhs

theorem formerEntry {m : Member} (mem : m ∈ b.members) : ∃ e ∈ b.entries, e.constant = m.former := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨⟨m.former,.former i,_⟩,List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩)),rfl⟩

theorem recursorEntry {m : Member} (mem : m ∈ b.members) : ∃ e ∈ b.entries, e.constant = m.recursor := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨⟨m.recursor,.recursor i,_⟩,List.mem_append_right _
    (List.mem_map.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,rfl⟩),rfl⟩

theorem ctorEntry {m : Member} {c : Constructor} (mem : m ∈ b.members) (ctor : c ∈ m.ctors) :
    ∃ e ∈ b.entries, e.constant = c.toConstant := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ctor
  exact ⟨⟨c.toConstant,.ctor i j,_⟩,List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(m,i),List.mk_mem_zipIdx_iff_getElem?.mpr hit,
      List.mem_map.mpr ⟨(c,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,rfl⟩⟩)),rfl⟩

theorem entryMember {e : Entry} (mem : e ∈ b.entries) : ∃ m ∈ b.members,
    e.constant = m.former ∨ e.constant = m.recursor ∨ ∃ c ∈ m.ctors, e.constant = c.toConstant := by
  rcases List.mem_append.mp mem with old | new
  · rcases List.mem_append.mp old with former | ctor
    · obtain ⟨⟨m,i⟩,hit,rfl⟩ := List.mem_map.mp former
      exact ⟨m,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit),.inl rfl⟩
    · obtain ⟨⟨m,i⟩,hit,row⟩ := List.mem_flatMap.mp ctor
      obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp row
      exact ⟨m,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit),
        .inr (.inr ⟨c,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hj),rfl⟩)⟩
  · obtain ⟨⟨m,i⟩,hit,rfl⟩ := List.mem_map.mp new
    exact ⟨m,List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hit),.inr (.inl rfl)⟩

/-- What a slice must contain to receive the published block. The stages of
the step expose no other typed constant. -/
structure Receives (K : Nat → Prop) (before : Context) (b : Block) : Prop where
  prior : ∀ i, HasType before i → K i
  entries : ∀ e ∈ b.entries, K e.constant.index

theorem publishedReceives : Receives (HasType (published roles before b)) before b :=
  ⟨fun _ ⟨u,t,q,h⟩ => ⟨u,t,q,.inl h⟩,fun e mem => ⟨_,_,0,.inr ⟨e,mem,rfl,rfl,rfl⟩⟩⟩

namespace Receives
variable {K : Nat → Prop} (h : Receives K before b)
include h

theorem former {m : Member} (mem : m ∈ b.members) : K m.former.index := by
  obtain ⟨e,he,eq⟩ := formerEntry mem; exact eq ▸ h.entries e he

theorem recursor {m : Member} (mem : m ∈ b.members) : K m.recursor.index := by
  obtain ⟨e,he,eq⟩ := recursorEntry mem; exact eq ▸ h.entries e he

theorem ctor {m : Member} {c : Constructor} (mem : m ∈ b.members) (hc : c ∈ m.ctors) : K c.index := by
  obtain ⟨e,he,eq⟩ := ctorEntry mem hc
  have := h.entries e he
  rwa [eq] at this

theorem stage {es : List Entry} (inside : ∀ e ∈ es, e ∈ b.entries) (i : Nat)
    (typed : HasType (withTypes (withColumns before b roles) b roles es) i) : K i := by
  obtain ⟨u,t,q,old | ⟨e,mem,rfl,_,_⟩⟩ := typed
  · exact h.prior i ⟨u,t,q,old⟩
  · exact h.entries e (inside e mem)

theorem columns_kept {t u : Expr} (check : Check (withColumns before b roles).1 (withColumns before b roles).2 t u)
    (closed : t.fvb = 0) : Kept K t :=
  closedCheckKept (Γ := withColumns before b roles) h.prior check closed

theorem former_kept {m : Member} (formed : ∃ u, HasSort (withColumns before b roles) m.former.type u)
    (closed : m.former.type.fvb = 0) : Kept K m.former.type := by
  obtain ⟨u,t,check,_⟩ := formed
  exact h.columns_kept check closed

theorem ctor_kept {t : Expr}
    (formed : ∃ u, HasSort (withTypes (withColumns before b roles) b roles b.formers) t u)
    (closed : t.fvb = 0) : Kept K t := by
  obtain ⟨u,a,check,_⟩ := formed
  exact closedCheckKept (h.stage fun e mem => List.mem_append_left _ (List.mem_append_left _ mem)) check closed

theorem recursor_kept {t : Expr}
    (formed : ∃ u, Check (withTypes (withColumns before b roles) b roles b.entries).1
      (withTypes (withColumns before b roles) b roles b.entries).2 t (.sort u))
    (closed : t.fvb = 0) : Kept K t := by
  obtain ⟨u,check⟩ := formed
  exact closedCheckKept (h.stage fun _ mem => mem) check closed

end Receives

section Closed
variable (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type)
include types

theorem formerClosed {m : Member} (mem : m ∈ b.members) : m.former.type.fvb = 0 := by
  obtain ⟨e,he,eq⟩ := formerEntry mem; exact eq ▸ (types e he).1

theorem recursorClosed {m : Member} (mem : m ∈ b.members) : m.recursor.type.fvb = 0 := by
  obtain ⟨e,he,eq⟩ := recursorEntry mem; exact eq ▸ (types e he).1

theorem ctorClosed {m : Member} {c : Constructor} (mem : m ∈ b.members) (hc : c ∈ m.ctors) :
    c.type.fvb = 0 := by
  obtain ⟨e,he,eq⟩ := ctorEntry mem hc
  have := (types e he).1
  rwa [eq] at this
end Closed

variable {K : Nat → Prop}

theorem indexedKept {m : Member} (family : IndexedMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    MemberKept K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_,_,params,indices,_,_,minors,motiveDepth,majorDepth,_,_,motiveType,erasure,
    _,_,minorCount,flagCount,rows,shape⟩ := family.shape
  have recursor := h.recursor_kept shape.formed (recursorClosed types mem)
  have binders := (beforeClosePi shape.typeShape recursor).2
  refine ⟨h.former_kept family.formed (formerClosed types mem),recursor,?_⟩
  intro c hc
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minors) (i := j) (by omega)
  have row := rows j c _ _ at' minor (List.getElem?_eq_getElem (by omega))
  obtain ⟨_,fields,_,_,_,depth,minorType,_,_,_,equation,_⟩ := row.shape
  refine ⟨h.ctor_kept row.formed (ctorClosed types mem hc),?_⟩
  have inPrefix := List.mem_of_getElem? minor
  rw [equation.localExpr] at inPrefix
  apply ruleKept (hyps := []) (calls := []) (fields := fields) (depth := depth) (minorType := minorType)
    (fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx)))
    (List.mem_append_right _ (List.mem_cons_of_mem _ inPrefix))
    (by simpa only [List.append_nil] using equation.typeShape) (by simp)
  simpa only [apps,List.foldl_nil,equation.localExpr] using equation.equationBody

theorem recursiveCalls {ΓF : Context} {m : Member} {params fields domains hyps calls walked recs : List Expr}
    {motive recApplied : Expr} {depth : Nat} {flag : Bool}
    (fold : RecursiveFields ann ΓF b m params depth motive recApplied fields domains hyps calls walked recs flag)
    (head : Kept K recApplied) : (∀ t ∈ hyps, Kept K t) → ∀ c ∈ calls, Kept K c := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ hypType _ _ _ _ _ _ _ hyp recur ih =>
    intro all c mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun t ht => all t (List.mem_append_left _ ht)) c old
    · obtain rfl := List.mem_singleton.mp new
      exact callKept hyp recur (all (.fvar _ _) (List.mem_append_right _ (List.mem_singleton_self _))) head

theorem recursiveKept {m : Member} (family : RecursiveMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    MemberKept K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨_,_,params,indices,_,_,minors,motiveDepth,majorDepth,_,_,motiveType,erasure,recursion,
    _,_,minorCount,flagCount,recCount,_,rows,shape⟩ := family.shape
  have recursor := h.recursor_kept shape.formed (recursorClosed types mem)
  have binders := (beforeClosePi shape.typeShape recursor).2
  have pre := fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨h.former_kept family.formed (formerClosed types mem),recursor,?_⟩
  intro c hc
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minors) (i := j) (by omega)
  have row := rows j c _ _ _ at' minor (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,fold,_,equation,_⟩ := row.shape
  refine ⟨h.ctor_kept row.formed (ctorClosed types mem hc),?_⟩
  have inPrefix := List.mem_of_getElem? minor
  rw [equation.localExpr] at inPrefix
  apply ruleKept pre (List.mem_append_right _ (List.mem_cons_of_mem _ inPrefix)) equation.typeShape
    (recursiveCalls fold (appsKept (e := .const m.recursor.index _) (h.recursor mem) pre))
  simpa only [equation.localExpr] using equation.equationBody

theorem mutualCalls {ΓF : Context} {params pre motives fields domains hyps calls walked recs : List Expr}
    {depth : Nat} {flag : Bool}
    (fold : MutualFields ann ΓF b params pre motives depth fields domains hyps calls walked recs flag)
    (binders : ∀ x ∈ pre, Kept K x) (heads : ∀ m ∈ b.members, K m.recursor.index) :
    (∀ t ∈ hyps, Kept K t) → ∀ c ∈ calls, Kept K c := by
  induction fold with
  | nil => simp
  | plain _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ target _ _ _ member _ _ _ hyp recur ih =>
    intro all c mem
    rcases List.mem_append.mp mem with old | new
    · exact ih (fun t ht => all t (List.mem_append_left _ ht)) c old
    · obtain rfl := List.mem_singleton.mp new
      exact callKept hyp recur (all (.fvar _ _) (List.mem_append_right _ (List.mem_singleton_self _)))
        (appsKept (e := recursorHead b target) (heads target (List.mem_of_getElem? member)) binders)

theorem mutualKept {L : MutualLayout} (family : MutualFamily roles ann (withColumns before b roles) b L)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b)
    {m : Member} (mem : m ∈ b.members) : MemberKept K m := by
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp at').1
  obtain ⟨ml,layout⟩ : ∃ ml, L.members[i]? = some ml :=
    ⟨_,List.getElem?_eq_getElem (by rw [family.memberCount]; exact lt)⟩
  have checked := family.members i m _ at' layout
  have recursor := h.recursor_kept checked.recursor.formed (recursorClosed types mem)
  have binders := (beforeClosePi checked.recursor.typeShape recursor).2
  have pre := fun x hx => binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  refine ⟨h.former_kept (family.formed m mem) (formerClosed types mem),recursor,?_⟩
  intro c hc
  obtain ⟨j,atc⟩ := List.mem_iff_getElem?.mp hc
  have ltc := (List.getElem?_eq_some_iff.mp atc).1
  obtain ⟨cl,row⟩ : ∃ cl, ml.ctors[j]? = some cl :=
    ⟨_,List.getElem?_eq_getElem (by rw [checked.ctorCount]; exact ltc)⟩
  have ctor := checked.ctors j c _ atc row
  refine ⟨h.ctor_kept ctor.formed (ctorClosed types mem hc),?_⟩
  have inPrefix : cl.minor ∈ L.prefixVars :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? layout,
      List.mem_map_of_mem (List.mem_of_getElem? row)⟩)
  exact ruleKept pre inPrefix ctor.minor.typeShape
    (mutualCalls ctor.fold pre fun _ hm => h.recursor hm) ctor.minor.equationBody

theorem emptyKept {m : Member} (family : EmptyMember roles (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    MemberKept K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l,sort⟩ := family.formerSort
  exact ⟨sort ▸ trivial,h.recursor_kept family.formed (recursorClosed types mem),
    by simp [family.noConstructors]⟩

/-- The direct constructor reads its field before the block's types. -/
theorem directCtorKept {ΓR : Context} {m : Member} {l : Level} {j : Nat} {c : Constructor} {minor : Expr}
    (step : DirectConstructor ann (withColumns before b roles) ΓR b m l j c minor)
    (h : Receives K before b) (mem : m ∈ b.members)
    (recursor : Kept K m.recursor.type) (minorKept : Kept K minor) : Kept K c.type ∧ Kept K c.rhs := by
  obtain ⟨field,read,rfl,body⟩ := step.shape
  cases read with
  | nullary _ shape => exact ⟨shape ▸ h.former mem,lamPrefixKept body recursor trivial⟩
  | field domain shifted _ shape closed _ formed =>
    obtain ⟨_,⟨_,check,_⟩,_⟩ := formed
    exact ⟨shape ▸ ⟨h.columns_kept check closed.1,h.former mem⟩,
      lamPrefixKept body recursor ⟨minorKept.1,trivial,trivial⟩⟩

theorem directShapeKept {ΓR : Context} {m : Member} {minorTypes : List Expr}
    (shape : DirectRecursorShape ΓR b m minorTypes) (recursor : Kept K m.recursor.type) :
    ∀ t ∈ minorTypes, Kept K t := by
  rw [shape.typeShape] at recursor
  exact beforeFoldPi recursor.2

theorem directKept {m : Member} (family : DirectMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    MemberKept K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l,minorTypes,sort,_,shape,rows⟩ := family.shape
  have recursor := h.recursor_kept shape.formed (recursorClosed types mem)
  refine ⟨sort ▸ trivial,recursor,?_⟩
  intro c hc
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minorTypes) (i := j) (by rw [shape.minorCount]; exact lt)
  exact directCtorKept (rows j c _ at' minor) h mem recursor
    (directShapeKept shape recursor _ (List.mem_of_getElem? minor))

theorem directRecursiveKept {m : Member}
    (family : DirectRecursiveMember roles ann (withColumns before b roles) b m)
    (types : ∀ e ∈ b.entries, Families.Closed e.universes e.constant.type) (h : Receives K before b) :
    MemberKept K m := by
  have mem : m ∈ b.members := family.single ▸ List.mem_singleton_self m
  obtain ⟨l,minorTypes,flags,sort,_,shape,flagCount,_,rows⟩ := family.shape
  have recursor := h.recursor_kept shape.formed (recursorClosed types mem)
  refine ⟨sort ▸ trivial,recursor,?_⟩
  intro c hc
  obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp hc
  have lt := (List.getElem?_eq_some_iff.mp at').1
  have minor := List.getElem?_eq_getElem (l := minorTypes) (i := j) (by rw [shape.minorCount]; exact lt)
  have flag := List.getElem?_eq_getElem (l := flags) (i := j) (by rw [flagCount]; exact lt)
  have row := rows j c _ _ at' minor flag
  generalize flags[j]'_ = recursive at row
  cases row with
  | ordinary step =>
    exact directCtorKept step h mem recursor (directShapeKept shape recursor _ (List.mem_of_getElem? minor))
  | recursive _ type _ body _ =>
    refine ⟨type ▸ ⟨h.former mem,h.former mem⟩,lamPrefixKept body recursor ⟨h.former mem,⟨trivial,trivial⟩,?_⟩⟩
    refine appsKept (e := .const m.recursor.index _) (h.recursor mem) ?_
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    trivial

/-- Every stored term of an ordinary family step mentions only constants
that are typed before the step or published by it. -/
theorem familyKept {after : Context} (step : FamilyStep roles ann before b after) (h : Receives K before b) :
    ∀ m ∈ b.members, MemberKept K m := by
  have only {m : Member} (single : b.members = [m]) (kept : MemberKept K m) :
      ∀ m ∈ b.members, MemberKept K m := by
    rw [single]; intro x hx; exact List.mem_singleton.mp hx ▸ kept
  cases step with
  | nonrecursive m family _ _ _ types => exact only family.single (indexedKept family types h)
  | recursive m family _ _ _ types => exact only family.single (recursiveKept family types h)
  | «mutual» layout family _ _ _ types => exact fun _ mem => mutualKept family types h mem
  | empty m family _ _ _ types => exact only family.single (emptyKept family types h)
  | direct m family _ _ _ types => exact only family.single (directKept family types h)
  | directRecursive m family _ _ _ types => exact only family.single (directRecursiveKept family types h)

end VLean.K.History.Closure
