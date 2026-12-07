import Proof.Families.NestedCheckedInstall
import Spec.Rules.Families.NestedMajors

set_option autoImplicit false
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
