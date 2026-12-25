import Proof.K.History.Locality.Family.Judgments

/-! The rule for one member without recursion replays in an agreeing context. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Families
open CoreSoundness
open CoreSoundness.Locality (Kept plainKept)
open Closure (Receives MemberKept)

variable {K : Nat → Prop} {Γ Δ ΓR ΔR : Context} {roles : Roles} {ann : Nat → Option Nat}
  {b : Block} {m : Member}

theorem Transfer.former (T : Transfer K Γ Δ) {params indices paramDomains indexDomains : List Expr}
    {shifted terminal : Expr} {result level : Level} (type : Kept K m.former.type)
    (h : IndexedFormerOpening ann Γ b m params indices paramDomains indexDomains shifted terminal result level) :
    IndexedFormerOpening ann Δ b m params indices paramDomains indexDomains shifted terminal result level := by
  have subject := plainKept h.shift type
  obtain ⟨_, domains, last⟩ := h.telescope.references T.closed subject (by simp)
  exact { h with
    telescope := T.opens h.telescope subject (by simp)
    indexDomainSorts := fun A mem => (h.indexDomainSorts A mem).imp fun _ sort =>
      T.hasSort sort (domains A (List.mem_append_right _ mem))
    resultSort := T.reduces h.resultSort last }

theorem Transfer.indexedConstructor (T : Transfer K Γ Δ) (R : Transfer K ΓR ΔR) {c : Constructor}
    {params prefixVars : List Expr} {motive minor : Expr} {level : Level} {erasable : Bool}
    (type : Kept K c.type) (body : Kept K c.rhs) (ctor : K c.index) (recursor : K m.recursor.index)
    (binders : ∀ x ∈ prefixVars, Kept K x) (shared : ∀ x ∈ params, Kept K x)
    (h : IndexedConstructor ann Γ ΓR b m c params prefixVars motive minor level erasable) :
    IndexedConstructor ann Δ ΔR b m c params prefixVars motive minor level erasable := by
  obtain ⟨shifted, fields, paramDomains, domains, resultIndices, depth, minorType, sorts,
    opening, formed, minorShape, equation⟩ := h.shape
  obtain ⟨vars, doms, indices⟩ := openingKept T.closed opening.shift opening.telescope type shared
  have telescope := T.opens opening.telescope (plainKept opening.shift type)
    (by simpa only [List.take_left] using shared)
  exact ⟨h.formed.imp fun _ sort => T.hasSort sort type, shifted, fields, paramDomains, domains,
    resultIndices, depth, minorType, sorts,
    { opening with telescope := telescope },
    T.fieldSorts formed doms, minorShape,
    R.equation equation recursor binders vars indices
      (appsKept (e := .const c.index _) ctor fun x mem =>
        (List.mem_append.mp mem).elim (shared x) (vars x)) body⟩

/-- **The nonrecursive rule.** -/
theorem Stages.indexed (S : Stages K roles Γ Δ b) (receives : Receives K Γ b) (kept : MemberKept K m)
    (h : IndexedMember roles ann Γ b m) : IndexedMember roles ann Δ b m := by
  have mem : m ∈ b.members := h.single ▸ List.mem_singleton_self m
  obtain ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth, majorDepth,
    shifted, terminal, motiveType, erasure, opening, elimination, minorCount, flagCount, rows, recursor⟩ := h.shape
  have binders := prefixKept recursor kept.recursor
  refine { h with
    formed := h.formed.imp fun _ sort => S.early.hasSort sort kept.former
    shape := ⟨result, level, params, indices, paramDomains, indexDomains, minors, motiveDepth, majorDepth,
      shifted, terminal, motiveType, erasure, S.formers.former kept.former opening, elimination, minorCount,
      flagCount, fun i c x flag hc hx hf => ?_, S.entries.recursorShape recursor kept.recursor⟩ }
  have at' := List.mem_of_getElem? hc
  exact S.formers.indexedConstructor S.entries (kept.ctors c at').1 (kept.ctors c at').2
    (receives.ctor mem at') (receives.recursor mem) binders
    (fun x hx => binders x (List.mem_append_left _ hx)) (rows i c x flag hc hx hf)

end VLean.K.History.Locality
