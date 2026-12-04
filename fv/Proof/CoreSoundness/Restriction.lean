import Proof.CoreSoundness.BaseInduction

set_option autoImplicit false

namespace VLean.CoreSoundness

open VLean.Core

macro "eraseRules" : tactic =>
  `(tactic| first
    | (intros; apply Core.Check.check_string <;> assumption)
    | (intros; apply Core.Check.check_nat <;> assumption)
    | (intros; apply Core.Check.check_fvar <;> assumption)
    | (intros; apply Core.Check.check_sort <;> assumption)
    | (intros; apply Core.Check.check_const <;> assumption)
    | (intros; apply Core.Check.check_app <;> assumption)
    | (intros; apply Core.Check.check_app_open <;> assumption)
    | (intros; apply Core.Check.check_lam <;> assumption)
    | (intros; apply Core.Check.check_pi <;> assumption)
    | (intros; apply Core.Check.check_let <;> assumption)
    | (intros; apply Core.Infer.infer_string <;> assumption)
    | (intros; apply Core.Infer.infer_nat <;> assumption)
    | (intros; apply Core.Infer.infer_fvar <;> assumption)
    | (intros; apply Core.Infer.infer_sort <;> assumption)
    | (intros; apply Core.Infer.infer_const <;> assumption)
    | (intros; apply Core.Infer.infer_app <;> assumption)
    | (intros; apply Core.Infer.infer_lam <;> assumption)
    | (intros; apply Core.Infer.infer_pi <;> assumption)
    | (intros; apply Core.Infer.infer_let <;> assumption)
    | (intros; apply Core.Infer.infer_check <;> assumption)
    | (intros; apply Core.DefEq.defeq_delta_nat <;> assumption)
    | (intros; apply Core.DefEq.defeq_proj <;> assumption)
    | (intros; apply Core.DefEq.defeq_string <;> assumption)
    | (intros; apply Core.DefEq.defeq_symm <;> assumption)
    | (intros; apply Core.DefEq.defeq_red <;> assumption)
    | (intros; apply Core.DefEq.defeq_red_ev <;> assumption)
    | (intros; apply Core.DefEq.defeq_app <;> assumption)
    | (intros; apply Core.DefEq.defeq_app_ev <;> assumption)
    | (intros; apply Core.DefEq.defeq_lam <;> assumption)
    | (intros; apply Core.DefEq.defeq_pi <;> assumption)
    | (intros; apply Core.StringExpansion.string_expand <;> assumption)
    | (intros; apply Core.DefEq.defeq_sort <;> assumption)
    | (intros; apply Core.DefEq.defeq_const <;> assumption)
    | (intros; apply Core.DefEq.defeq_eta <;> assumption)
    | (intros; apply Core.DefEq.defeq_irrel <;> assumption))

private theorem eraseCheck {env : Environment} {a t : Expr} (h : Check env a t) :
    Core.Check env a t := by
  apply Check.rec (motive_1 := fun a t _ => Core.Check env a t)
    (motive_2 := fun a t _ => Core.Infer env a t)
    (motive_3 := fun a b m _ => Core.DefEq env a b m)
    (motive_4 := fun str out _ => Core.StringExpansion env str out) (t := h) <;> eraseRules

private theorem eraseInfer {env : Environment} {a t : Expr} (h : Infer env a t) :
    Core.Infer env a t := by
  apply Infer.rec (motive_1 := fun a t _ => Core.Check env a t)
    (motive_2 := fun a t _ => Core.Infer env a t)
    (motive_3 := fun a b m _ => Core.DefEq env a b m)
    (motive_4 := fun str out _ => Core.StringExpansion env str out) (t := h) <;> eraseRules

private theorem eraseDefEq {env : Environment} {a b : Expr} {m : Bool} (h : DefEq env a b m) :
    Core.DefEq env a b m := by
  apply DefEq.rec (motive_1 := fun a t _ => Core.Check env a t)
    (motive_2 := fun a t _ => Core.Infer env a t)
    (motive_3 := fun a b m _ => Core.DefEq env a b m)
    (motive_4 := fun str out _ => Core.StringExpansion env str out) (t := h) <;> eraseRules

theorem eraseCertificates (env : Environment) :
    (∀ a b, Red env a b → Core.Red env a b) ∧
    (∀ a b mode, DefEq env a b mode → Core.DefEq env a b mode) ∧
    (∀ a t, Check env a t → Core.Check env a t) ∧
    (∀ a t, Infer env a t → Core.Infer env a t) :=
  ⟨fun _ _ h => h, fun _ _ _ => eraseDefEq, fun _ _ => eraseCheck, fun _ _ => eraseInfer⟩

end VLean.CoreSoundness
