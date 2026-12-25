import Proof.K.History.Locality.Family.Indexed

/-! The rule for one recursive member replays in an agreeing context. The fold
over the fields reads the context only to open and reduce recursive domains. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Families
open CoreSoundness
open CoreSoundness.Locality (Kept plainKept)
open Closure (Receives MemberKept)

variable {K : Nat → Prop} {Γ Δ ΓR ΔR : Context} {roles : Roles} {ann : Nat → Option Nat}
  {b : Block} {m : Member}

theorem Transfer.recursiveView (T : Transfer K Γ Δ) {params args domains : List Expr} {depth : Nat}
    {domain terminal cursor : Expr} (kept : Kept K domain)
    (h : RecursiveFieldView ann Γ b m params depth domain terminal args domains cursor) :
    RecursiveFieldView ann Δ b m params depth domain terminal args domains cursor :=
  { h with
    opens := T.opens h.opens kept (by simp)
    reduces := T.reduces h.reduces (h.opens.references T.closed kept (by simp)).2.2 }

theorem Transfer.recursiveFields (T : Transfer K Γ Δ)
    {params fields domains hyps calls walked recs : List Expr} {depth : Nat} {motive recApplied : Expr} {flag : Bool}
    (h : RecursiveFields ann Γ b m params depth motive recApplied fields domains hyps calls walked recs flag)
    (kept : ∀ A ∈ domains, Kept K A) :
    RecursiveFields ann Δ b m params depth motive recApplied fields domains hyps calls walked recs flag := by
  induction h with
  | nil => exact .nil
  | plain _ _ _ _ _ _ _ _ _ _ absent ih =>
    exact .plain _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem)) absent
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ view absent ih =>
    exact .erased _ _ _ _ _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem))
      (T.recursiveView (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view) absent
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view target result hyp recur ih =>
    exact .recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem))
      (T.recursiveView (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view)
      target result hyp recur

theorem Transfer.recursiveConstructor (T : Transfer K Γ Δ) (R : Transfer K ΓR ΔR) {c : Constructor}
    {params prefixVars : List Expr} {motive minor : Expr} {level : Level} {erasable recursive : Bool}
    (type : Kept K c.type) (body : Kept K c.rhs) (ctor : K c.index) (recursor : K m.recursor.index)
    (binders : ∀ x ∈ prefixVars, Kept K x) (shared : ∀ x ∈ params, Kept K x)
    (h : RecursiveConstructor ann Γ ΓR b m c params prefixVars motive minor level erasable recursive) :
    RecursiveConstructor ann Δ ΔR b m c params prefixVars motive minor level erasable recursive := by
  obtain ⟨shifted, fields, paramDomains, domains, resultIndices, hyps, calls, walked, recs, depth, minorType,
    sorts, opening, formed, fold, separation, minorShape, equation⟩ := h.shape
  obtain ⟨vars, doms, indices⟩ := openingKept T.closed opening.shift opening.telescope type shared
  have telescope := T.opens opening.telescope (plainKept opening.shift type)
    (by simpa only [List.take_left] using shared)
  exact ⟨h.formed.imp fun _ sort => T.hasSort sort type, shifted, fields, paramDomains, domains,
    resultIndices, hyps, calls, walked, recs, depth, minorType, sorts,
    { opening with telescope := telescope },
    T.fieldSorts formed doms, T.recursiveFields fold doms, separation, minorShape,
    R.equation equation recursor binders vars indices
      (appsKept (e := .const c.index _) ctor fun x mem =>
        (List.mem_append.mp mem).elim (shared x) (vars x)) body⟩

/-- **The recursive rule.** -/
theorem Stages.recursive (S : Stages K roles Γ Δ b) (receives : Receives K Γ b) (kept : MemberKept K m)
    (h : RecursiveMember roles ann Γ b m) : RecursiveMember roles ann Δ b m := by
  have mem : m ∈ b.members := h.single ▸ List.mem_singleton_self m
  obtain ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth, majorDepth,
    shifted, terminal, motiveType, erasure, recursion, opening, elimination, minorCount, flagCount, recCount,
    any, rows, recursor⟩ := h.shape
  have binders := prefixKept recursor kept.recursor
  refine { h with
    formed := h.formed.imp fun _ sort => S.early.hasSort sort kept.former
    shape := ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth, majorDepth,
      shifted, terminal, motiveType, erasure, recursion, S.formers.former kept.former opening, elimination,
      minorCount, flagCount, recCount, any, fun i c x flag rec hc hx hf hr => ?_,
      S.entries.recursorShape recursor kept.recursor⟩ }
  have at' := List.mem_of_getElem? hc
  exact S.formers.recursiveConstructor S.entries (kept.ctors c at').1 (kept.ctors c at').2
    (receives.ctor mem at') (receives.recursor mem) binders
    (fun x hx => binders x (List.mem_append_left _ hx)) (rows i c x flag rec hc hx hf hr)

end VLean.K.History.Locality
