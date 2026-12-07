import Spec.TermAdmission.PointDeclarations

set_option autoImplicit false
namespace VLean.TermAdmission.Example
open VLean.Core VLean.Core.Admission

-- Compute the candidates, then justify them with the term relations. The
-- examples use only Pi, lambda, application and the atomic variable forms.
def bind (d k : Nat) : Expr → Expr
  | .fvar i t => if d = i then .bvar k else .fvar i t
  | .app a b => .app (bind d k a) (bind d k b)
  | .pi a b => .pi (bind d k a) (bind d (k+1) b)
  | .lam a b => .lam (bind d k a) (bind d (k+1) b)
  | .letE t a b => .letE (bind d k t) (bind d k a) (bind d (k+1) b)
  | .proj c i a => .proj c i (bind d k a)
  | e => e

def agrees (d : Nat) (A : Expr) : Expr → Prop
  | .fvar i a => d = i → A = a
  | .app a b | .lam a b | .pi a b => agrees d A a ∧ agrees d A b
  | .letE t a b => agrees d A t ∧ agrees d A a ∧ agrees d A b
  | .proj _ _ a => agrees d A a
  | _ => True

theorem bindCorrect (e : Expr) (d k : Nat) (A : Expr) (h : agrees d A e) :
    Abs e [.fvar d A] d k (bind d k e) := by
  have scope : AbstractionScope [.fvar d A] d := .snoc [] d A (.nil _)
  induction e generalizing k <;> try exact .abs_skip _ _ _ _ scope (Nat.zero_le _)
  case fvar i a ih =>
    by_cases hit : d = i
    · obtain rfl := hit
      obtain rfl := h rfl
      simpa [bind] using Abs.abs_hit d 0 A [.fvar d A] d k scope (.get_last [] _ _ rfl)
    · simpa [bind,hit] using Abs.abs_keep i a [.fvar d A] d k scope
  case app => exact .abs_app _ _ _ _ _ _ _ scope (by apply_assumption; exact h.1) (by apply_assumption; exact h.2)
  case pi => exact .abs_pi _ _ _ _ _ _ _ scope (by apply_assumption; exact h.1) (by apply_assumption; exact h.2)
  case lam => exact .abs_lam _ _ _ _ _ _ _ scope (by apply_assumption; exact h.1) (by apply_assumption; exact h.2)
  case proj => exact .abs_proj _ _ _ _ _ _ _ scope (by apply_assumption; exact h)
  case letE =>
    exact .abs_let _ _ _ _ _ _ _ _ _ scope (by apply_assumption; exact h.1)
      (by apply_assumption; exact h.2.1) (by apply_assumption; exact h.2.2)

end VLean.TermAdmission.Example
