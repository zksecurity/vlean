import Spec.Rules.Term

set_option autoImplicit false

namespace VLean

namespace Core

-- store.rs expression_air, FVAR arm: the type has no loose bound variables
-- (a.lbr = 0) and all its free variables precede this index (a.fvb ≤ i).
-- Annotations themselves are validated expression rows, recursively.
def TermScoped (available : Nat → Prop) : Expr → Prop
  | .fvar i t => available i ∧ t.lbr = 0 ∧ t.fvb ≤ i ∧ TermScoped available t
  | .app f x | .lam f x | .pi f x => TermScoped available f ∧ TermScoped available x
  | .letE t v b => TermScoped available t ∧ TermScoped available v ∧ TermScoped available b
  | .proj _ _ t => TermScoped available t
  | _ => True

end Core

end VLean
