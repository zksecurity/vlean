import Spec.Rules.Families
import Proof.CoreSoundness.Substitution
import ConLeche.Model.Rules.Motive

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness ConLeche.Sem ConLeche.Model.Rules

-- Every variable in the stripped type was already present in the domain.
-- A type reached through a wrapper consequently uses the same local context.
private theorem argumentProperty (P : Expr → Prop) (left : ∀ f x, P (.app f x) → P f)
    (right : ∀ f x, P (.app f x) → P x)
    {e h : Expr} {xs : List Expr} (sp : Spine e h xs) (pe : P e) : ∀ x ∈ xs, P x := by
  induction sp with
  | spine_head => simp
  | spine_app f a h xs _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih (left f a pe) x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact right _ _ pe

theorem Strips.subexpression {annotations : Nat → Option Nat} {e a : Expr}
    (h : Strips annotations e a) (P : Expr → Prop)
    (left : ∀ f x, P (.app f x) → P f) (right : ∀ f x, P (.app f x) → P x) (pe : P e) : P a := by
  induction h with
  | keep => exact pe
  | wrapper sp _ _ ih => exact ih (argumentProperty P left right sp pe _ List.mem_cons_self)

theorem Strips.context {annotations : Nat → Option Nat} {e a : Expr}
    (h : Strips annotations e a) (w : World) (n : Names)
    (sc : Scoped w.available e) (fr : Frame w.depth (term n w.index e)) :
    Scoped w.available a ∧ Frame w.depth (term n w.index a) ∧ LeavesSub (term n w.index a) (term n w.index e) := by
  refine ⟨h.subexpression _ (fun _ _ h => h.1) (fun _ _ h => h.2) sc,
    h.subexpression _ (fun _ _ h => (Frame.app h).1) (fun _ _ h => (Frame.app h).2) fr,?_⟩
  apply h.subexpression (fun x => LeavesSub (term n w.index x) (term n w.index e))
  · exact fun _ _ h => LeavesSub.trans LeavesSub.app_fn h
  · exact fun _ _ h => LeavesSub.trans LeavesSub.app_arg h
  · exact fun _ h => h

end VLean.Core.Families
