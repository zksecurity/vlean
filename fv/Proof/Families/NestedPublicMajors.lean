import Proof.Families.NestedCheckedInstall

/-!
The syntactic readings of the major binders of a nested public block's recursor types: every
original recursor's major is its family at the block's universes applied first to the leading
parameter binders, and every auxiliary recursor's major has a head constant outside the block's
formers. Positive walks over the literal Pi spine and the literal application spine only.
-/

set_option autoImplicit false
namespace VLean.Core.Families.Nested

/-- The variables the leading parameters have at the major binder, when `mi` binders precede it. -/
def leadingParamBvars (np mi : Nat) : List Expr :=
  (List.range np).map fun j => .bvar (mi - 1 - j)

structure PublicMajors (p : PublicBlock) : Prop where
  /-- the major of an original member's recursor is the member's former at the block's universes,
  applied first to the leading parameters -/
  original : ∀ m ∈ p.original.members, ∃ dom body args,
    PiTail m.recursor.type (p.recPrefix + m.numIndices) (.pi dom body) ∧
    Spine dom (.const m.former.index (universes p.original.numUniverses p.original.large.toNat)) args ∧
    args.take p.original.numParams = leadingParamBvars p.original.numParams (p.recPrefix + m.numIndices)
  /-- the major of an auxiliary recursor is headed by a constant that is no former of the block -/
  auxiliary : ∀ a ∈ p.auxiliary, ∃ dom body h us args,
    PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
    Spine dom (.const h us) args ∧ h ∉ p.original.members.map (·.former.index)

end VLean.Core.Families.Nested

namespace VLean.FamilySoundness.NestedPublicMajors
open VLean.Core VLean.CoreSoundness

/-- A literal Pi spine of `k` binders ending in a Pi is a `stripPis` telescope of the translation. -/
theorem piTail_stripPis (n : Names) {t : Expr} {k : Nat} {dom body : Expr}
    (h : PiTail t k (.pi dom body)) :
    ∃ pre, (term n id t).stripPis k = some (pre, .forallE (term n id dom) (term n id body)) := by
  generalize e : Expr.pi dom body = tail at h
  induction h with
  | pi_tail_nil t => subst e; exact ⟨[], rfl⟩
  | pi_tail_step a b tail k prev ih =>
    obtain ⟨pre, hpre⟩ := ih e
    exact ⟨term n id a :: pre, by simp [term, ConLeche.Expr.stripPis, hpre]⟩

/-- The head and arguments of a literal application spine survive the translation. -/
theorem spine_term (n : Names) {e h : Expr} {args : List Expr} (s : Spine e h args) :
    (term n id e).getAppFn = (term n id h).getAppFn ∧
    (term n id e).getAppArgs = (term n id h).getAppArgs ++ args.map (term n id) := by
  induction s with
  | spine_head e _ => simp
  | spine_app f a h args _ ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · simpa [term, ConLeche.Expr.getAppFn] using ih1
    · simp [term, ConLeche.Expr.getAppArgs, ih2]

end VLean.FamilySoundness.NestedPublicMajors
