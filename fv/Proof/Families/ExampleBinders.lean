import Spec.Rules.Families

set_option autoImplicit false
namespace VLean.Core.Families.Example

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

-- innermost binder first
def close (pi : Bool) : List Expr → Expr → Expr
  | [], e => e
  | .fvar d A :: xs, e => close pi xs ((if pi then Expr.pi else Expr.lam) A (bind d 0 e))
  | _ :: xs, e => close pi xs e

def closable (pi : Bool) : List Expr → Expr → Prop
  | [], e => e.lbr = 0
  | .fvar d A :: xs, e =>
    e.lbr = 0 ∧ agrees d A e ∧ (bind d 0 e).fvb ≤ d ∧
    (close pi (.fvar d A :: xs) e).lbr = 0 ∧
    closable pi xs ((if pi then Expr.pi else Expr.lam) A (bind d 0 e))
  | _ :: _, _ => False

theorem closePis (xs : List Expr) (e : Expr) (h : closable true xs e) :
    ClosePi Abs e xs.reverse (close true xs e) := by
  induction xs generalizing e with
  | nil => exact .close_pi_nil _ h
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d A =>
      rw [List.reverse_cons]
      exact .close_pi_snoc _ _ _ _ _ _ h.2.2.1 (bindCorrect _ _ _ _ h.2.1) (ih _ h.2.2.2.2) h.1 h.2.2.2.1

theorem closeLams (xs : List Expr) (e : Expr) (h : closable false xs e) :
    CloseLam Abs e xs.reverse (close false xs e) := by
  induction xs generalizing e with
  | nil => exact .close_lam_nil _ h
  | cons x xs ih =>
    cases x <;> try contradiction
    case fvar d A =>
      rw [List.reverse_cons]
      exact .close_lam_snoc _ _ _ _ _ _ h.2.2.1 (bindCorrect _ _ _ _ h.2.1) (ih _ h.2.2.2.2) h.1 h.2.2.2.1

end VLean.Core.Families.Example
