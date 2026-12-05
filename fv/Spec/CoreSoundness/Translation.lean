import Spec.Rules.NamedSyntax

set_option autoImplicit false

namespace VLean.CoreSoundness

-- The transport proofs use availability and the order of variables in annotations.
-- StoreScoped below additionally checks bound-variable closure of every annotation.
def Scoped (available : Nat → Prop) : Expr → Prop
  | .fvar i t => available i ∧ t.fvb ≤ i ∧ Scoped available t
  | .app f x | .lam f x | .pi f x => Scoped available f ∧ Scoped available x
  | .letE t v b => Scoped available t ∧ Scoped available v ∧ Scoped available b
  | .proj _ _ t => Scoped available t
  | _ => True

end VLean.CoreSoundness
