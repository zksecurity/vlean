import Spec.CompactInst.Rules

set_option autoImplicit false
namespace VLean.CompactInst
open VLean.Core

theorem sound (e : Expr) (s : List Expr) (k : Nat) (out : Expr)
    (h : Core.CompactInst e s k out) : Inst e s k out := by
  have scope : ∀ {e s k out}, Core.CompactInst e s k out → arrayLbr s = 0 := by
    intro e s k out h
    induction h <;> assumption
  induction h with
  | inst_skip e s k sc bound => exact .inst_skip e s k sc bound
  | inst_var i x s k sc cutoff inside entry => exact .inst_var i x s k sc cutoff inside entry
  | inst_proj c i x out s k target ih => exact .inst_proj c i x out s k (scope target) ih
  | inst_app a b a' b' s k ha hb iha ihb => exact .inst_app a b a' b' s k (scope ha) iha ihb
  | inst_lam a b a' b' s k ha hb iha ihb => exact .inst_lam a b a' b' s k (scope ha) iha ihb
  | inst_pi a b a' b' s k ha hb iha ihb => exact .inst_pi a b a' b' s k (scope ha) iha ihb
  | inst_let a v b a' v' b' s k ha hv hb iha ihv ihb => exact .inst_let a v b a' v' b' s k (scope ha) iha ihv ihb
  | inst_app_skip_fn a b b' s k bound hb ih => exact .inst_app a b a b' s k (scope hb) (.inst_skip a s k (scope hb) bound) ih
  | inst_app_skip_arg a b a' s k ha bound ih => exact .inst_app a b a' b s k (scope ha) ih (.inst_skip b s k (scope ha) bound)
  | inst_lam_skip_domain a b b' s k bound hb ih => exact .inst_lam a b a b' s k (scope hb) (.inst_skip a s k (scope hb) bound) ih
  | inst_pi_skip_domain a b b' s k bound hb ih => exact .inst_pi a b a b' s k (scope hb) (.inst_skip a s k (scope hb) bound) ih

theorem complete (e : Expr) (s : List Expr) (k : Nat) (out : Expr)
    (h : Inst e s k out) : Core.CompactInst e s k out := by
  induction h <;> first | exact .inst_skip _ _ _ ‹_› ‹_› | exact .inst_var _ _ _ _ ‹_› ‹_› ‹_› ‹_› | exact .inst_proj _ _ _ _ _ _ (by assumption) | exact .inst_app _ _ _ _ _ _ (by assumption) (by assumption) | exact .inst_lam _ _ _ _ _ _ (by assumption) (by assumption) | exact .inst_pi _ _ _ _ _ _ (by assumption) (by assumption) | exact .inst_let _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)

theorem witness :
    Core.CompactInst (.app (.bvar 0) (.bvar 1)) [.sort .zero] 1
      (.app (.bvar 0) (.sort .zero)) := by
  apply Core.CompactInst.inst_app_skip_fn
  · decide
  · apply Core.CompactInst.inst_var
    · decide
    · decide
    · decide
    · exact Get.get_last [] (.sort .zero) 0 (by decide)

end VLean.CompactInst
