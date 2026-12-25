import Proof.K.History.Locality.Family.Judgments

/-! The empty rule and the direct rules replay in an agreeing context. The
domain of a direct field is checked before the block; the recursor and the
equations are checked with the types of every entry. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Families
open CoreSoundness
open CoreSoundness.Locality (Kept All)
open Closure (Receives MemberKept beforeAbs)

variable {K : Nat → Prop} {Γ Δ ΓR ΔR : Context} {roles : Roles} {ann : Nat → Option Nat}
  {b : Block} {m : Member}

/-- The references of a closed lambda bound those of every binder annotation. -/
theorem beforeCloseLam {e out : Expr} {xs : List Expr} (close : CloseLam Abs e xs out)
    (kept : Kept K out) : Kept K e ∧ ∀ x ∈ xs, Kept K x := by
  induction close with
  | close_lam_nil => exact ⟨kept, by simp⟩
  | close_lam_snoc _ ty _ _ d pre _ ab _ _ _ ih =>
    obtain ⟨⟨annotation, body⟩, before⟩ := ih kept
    have last : Kept K (.fvar d ty) := annotation
    refine ⟨beforeAbs ab body (by simpa [All] using last), fun x mem => ?_⟩
    exact (List.mem_append.mp mem).elim (before x) fun new => List.mem_singleton.mp new ▸ last

/-- **The empty rule.** -/
theorem Stages.empty (S : Stages K roles Γ Δ b) (kept : MemberKept K m) (h : EmptyMember roles Γ b m) :
    EmptyMember roles Δ b m :=
  { h with formed := h.formed.imp fun _ check => (S.entries.check check kept.recursor).2 }

theorem Transfer.directShape (R : Transfer K ΓR ΔR) {minorTypes : List Expr} (kept : Kept K m.recursor.type)
    (h : DirectRecursorShape ΓR b m minorTypes) : DirectRecursorShape ΔR b m minorTypes :=
  { h with formed := h.formed.imp fun _ check => (R.check check kept).2 }

/-- Each direct equation chooses its own prefix. The stored body closes over
the prefix and the fields, so its references bound theirs. -/
theorem Transfer.directEquation (R : Transfer K ΓR ΔR) {c : Constructor} {prefixVars fields : List Expr}
    {openedRhs : Expr} (body : Kept K c.rhs) (ctor : K c.index) (recursor : K m.recursor.index)
    (h : DirectEquation ΓR b m c prefixVars fields openedRhs) :
    DirectEquation ΔR b m c prefixVars fields openedRhs := by
  have binders := (beforeCloseLam h.bodyShape body).2
  have vars := fun x mem => binders x (List.mem_append_right _ mem)
  exact { h with
    check := R.equation h.check recursor (fun x mem => binders x (List.mem_append_left _ mem)) vars (by simp)
      (appsKept (e := .const c.index _) ctor vars) body }

theorem Transfer.directConstructor (T : Transfer K Γ Δ) (R : Transfer K ΓR ΔR) {l : Level} {j : Nat}
    {c : Constructor} {minor : Expr} (type : Kept K c.type) (body : Kept K c.rhs) (ctor : K c.index)
    (recursor : K m.recursor.index) (h : DirectConstructor ann Γ ΓR b m l j c minor) :
    DirectConstructor ann Δ ΔR b m l j c minor := by
  obtain ⟨⟨field, read, shape⟩, pre, fields, opened, equation⟩ := h
  refine ⟨⟨field, ?_, shape⟩, pre, fields, opened, R.directEquation body ctor recursor equation⟩
  cases read with
  | nullary count typeShape => exact .nullary count typeShape
  | field domain shifted count typeShape closed independent formed bare positive shift =>
    rw [typeShape] at type
    exact .field domain shifted count typeShape closed independent
      (formed.imp fun _ => And.imp_left fun sort => T.hasSort sort type.1) bare positive shift

/-- **The direct rule without recursion.** -/
theorem Stages.direct (S : Stages K roles Γ Δ b) (receives : Receives K Γ b) (kept : MemberKept K m)
    (h : DirectMember roles ann Γ b m) : DirectMember roles ann Δ b m := by
  have mem : m ∈ b.members := h.single ▸ List.mem_singleton_self m
  obtain ⟨l, minorTypes, sort, elimination, shape, rows⟩ := h.shape
  refine { h with
    shape := ⟨l, minorTypes, sort, elimination, S.entries.directShape kept.recursor shape,
      fun j c minor hc hm => ?_⟩ }
  have at' := List.mem_of_getElem? hc
  exact S.early.directConstructor S.entries (kept.ctors c at').1 (kept.ctors c at').2
    (receives.ctor mem at') (receives.recursor mem) (rows j c minor hc hm)

/-- **The direct rule with recursion.** -/
theorem Stages.directRecursive (S : Stages K roles Γ Δ b) (receives : Receives K Γ b)
    (kept : MemberKept K m) (h : DirectRecursiveMember roles ann Γ b m) :
    DirectRecursiveMember roles ann Δ b m := by
  have mem : m ∈ b.members := h.single ▸ List.mem_singleton_self m
  obtain ⟨l, minorTypes, flags, sort, elimination, shape, flagCount, any, rows⟩ := h.shape
  refine { h with
    shape := ⟨l, minorTypes, flags, sort, elimination, S.entries.directShape kept.recursor shape,
      flagCount, any, fun j c minor flag hc hm hf => ?_⟩ }
  have at' := List.mem_of_getElem? hc
  have ctor := receives.ctor mem at'
  have recursor := receives.recursor mem
  cases rows j c minor flag hc hm hf with
  | ordinary step =>
    exact .ordinary (S.early.directConstructor S.entries (kept.ctors c at').1 (kept.ctors c at').2
      ctor recursor step)
  | recursive count type minorShape body equation =>
    obtain ⟨pre, fields, opened, equation⟩ := equation
    exact .recursive count type minorShape body
      ⟨pre, fields, opened, S.entries.directEquation (kept.ctors c at').2 ctor recursor equation⟩

end VLean.K.History.Locality
