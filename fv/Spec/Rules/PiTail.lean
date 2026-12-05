/- Syntactic Pi telescope traversal for projection typing and recursor firing.
Rust: rule/nested.rs Rule::binder_tail, inspected at e26f0ca3. -/
import Spec.Rules.Substitution

set_option autoImplicit false
namespace VLean.Core

inductive PiTail : Expr → Nat → Expr → Prop where
  -- rule/nested.rs Rule::binder_tail(PI, Bus::PiTail, false) for "pi-tail-nil"
  | pi_tail_nil (t : Expr) : PiTail t 0 t
  -- rule/nested.rs Rule::binder_tail(PI, Bus::PiTail, true) for "pi-tail-step"
  | pi_tail_step (a b tail : Expr) (n : Nat) (prev : PiTail b n tail)
      : PiTail (.pi a b) (n + 1) tail

end VLean.Core
