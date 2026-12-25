import Proof.K.History.Locality.Family.Judgments

/-! The rule for a mutual block replays in an agreeing context, with the same
chosen layout. -/

set_option autoImplicit false
namespace VLean.K.History.Locality
open Core Core.Families
open CoreSoundness
open CoreSoundness.Locality (Kept plainKept)
open Closure (Receives MemberKept)

variable {K : Nat → Prop} {Γ Δ ΓR ΔR : Context} {roles : Roles} {ann : Nat → Option Nat}
  {b : Block} {m : Member}

theorem Transfer.mutualView (T : Transfer K Γ Δ) {params args domains : List Expr} {depth : Nat}
    {domain terminal cursor : Expr} (kept : Kept K domain)
    (h : MutualFieldView ann Γ b params depth domain terminal args domains cursor) :
    MutualFieldView ann Δ b params depth domain terminal args domains cursor :=
  { h with
    opens := T.opens h.opens kept (by simp)
    reduces := T.reduces h.reduces (h.opens.references T.closed kept (by simp)).2.2 }

theorem Transfer.mutualFields (T : Transfer K Γ Δ)
    {params pre motives fields domains hyps calls walked recs : List Expr} {depth : Nat} {flag : Bool}
    (h : MutualFields ann Γ b params pre motives depth fields domains hyps calls walked recs flag)
    (kept : ∀ A ∈ domains, Kept K A) :
    MutualFields ann Δ b params pre motives depth fields domains hyps calls walked recs flag := by
  induction h with
  | nil => exact .nil
  | plain _ _ _ _ _ _ _ _ _ _ absent ih =>
    exact .plain _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem)) absent
  | erased _ _ _ _ _ _ _ _ _ _ _ _ _ _ view absent ih =>
    exact .erased _ _ _ _ _ _ _ _ _ _ _ _ _ (ih fun A mem => kept A (List.mem_append_left _ mem))
      (T.mutualView (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view) absent
  | recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view member motiveAt shape result hyp recur ih =>
    exact .recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (ih fun A mem => kept A (List.mem_append_left _ mem))
      (T.mutualView (kept _ (List.mem_append_right _ (List.mem_singleton_self _))) view)
      member motiveAt shape result hyp recur

/-- One former. Every former after the first shares the parameters, so these
must already be retained. -/
theorem Transfer.mutualFormer (T : Transfer K Γ Δ) {i : Nat} {params : List Expr} {level : Level}
    {ml : MutualMemberLayout} (type : Kept K m.former.type) (shared : ∀ x ∈ params, Kept K x)
    (h : MutualFormerOpening ann Γ b i m params level ml) : MutualFormerOpening ann Δ b i m params level ml := by
  have subject := plainKept h.shift type
  have previous : ∀ x ∈ (params ++ ml.indices).take (if i = 0 then 0 else params.length), Kept K x := by
    split
    · simp
    · simpa only [List.take_left] using shared
  obtain ⟨_, domains, last⟩ := h.telescope.references T.closed subject previous
  exact { h with
    telescope := T.opens h.telescope subject previous
    indexDomainSorts := fun A mem => (h.indexDomainSorts A mem).imp fun _ sort =>
      T.hasSort sort (domains A (List.mem_append_right _ mem))
    resultSort := T.reduces h.resultSort last }

theorem Transfer.mutualConstructor (T : Transfer K Γ Δ) (R : Transfer K ΓR ΔR) {L : MutualLayout}
    {motive : Expr} {c : Constructor} {cl : MutualConstructorLayout}
    (type : Kept K c.type) (body : Kept K c.rhs) (ctor : K c.index) (recursor : K m.recursor.index)
    (binders : ∀ x ∈ L.prefixVars, Kept K x) (shared : ∀ x ∈ L.params, Kept K x)
    (h : MutualConstructor ann Γ ΓR b L m motive c cl) : MutualConstructor ann Δ ΔR b L m motive c cl := by
  obtain ⟨vars, doms, indices⟩ := openingKept T.closed h.opening.shift h.opening.telescope type shared
  exact { h with
    formed := h.formed.imp fun _ sort => T.hasSort sort type
    opening := { h.opening with
      telescope := T.opens h.opening.telescope (plainKept h.opening.shift type)
        (by simpa only [List.take_left] using shared) }
    sorts := T.fieldSorts h.sorts doms
    fold := T.mutualFields h.fold doms
    equation := R.equation h.equation recursor binders vars indices
      (appsKept (e := .const c.index _) ctor fun x mem =>
        (List.mem_append.mp mem).elim (shared x) (vars x)) body }

/-- **The mutual rule.** -/
theorem Stages.mutual (S : Stages K roles Γ Δ b) (receives : Receives K Γ b) {L : MutualLayout}
    (kept : ∀ m ∈ b.members, MemberKept K m) (h : MutualFamily roles ann Γ b L) :
    MutualFamily roles ann Δ b L := by
  refine { h with
    formed := fun m mem => (h.formed m mem).imp fun _ sort => S.early.hasSort sort (kept m mem).former
    members := fun i m ml hm hl => ?_ }
  have mem := List.mem_of_getElem? hm
  have checked := h.members i m ml hm hl
  have binders := prefixKept checked.recursor (kept m mem).recursor
  have shared : ∀ x ∈ L.params, Kept K x := fun x hx =>
    binders x (List.mem_append_left _ (List.mem_append_left _ hx))
  exact { checked with
    former := S.formers.mutualFormer (kept m mem).former shared checked.former
    ctors := fun j c cl hc hj =>
      have at' := List.mem_of_getElem? hc
      S.formers.mutualConstructor S.entries ((kept m mem).ctors c at').1 ((kept m mem).ctors c at').2
        (receives.ctor mem at') (receives.recursor mem) binders shared (checked.ctors j c cl hc hj)
    recursor := S.entries.recursorShape checked.recursor (kept m mem).recursor }

end VLean.K.History.Locality
