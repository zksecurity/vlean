import Spec.Rules.Term
import ConLeche.Kernel.Expr

set_option autoImplicit false

namespace VLean.CoreSoundness

structure Names where
  constant : Nat → ConLeche.Name
  levelParam : Nat → ConLeche.Name

def level (names : Names) : Level → ConLeche.Level
  | .zero => .zero
  | .param i => .param (names.levelParam i)
  | .succ u => .succ (level names u)
  | .max u v => .max (level names u) (level names v)
  | .imax u v => .imax (level names u) (level names v)

-- The identity map preserves all fvar indices, including those in annotations.
def term (names : Names) (index : Nat → Nat) : Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar i t => .fvar (index i) (term names index t)
  | .sort u => .sort (level names u)
  | .const c us => .const (names.constant c) (us.map (level names))
  | .app f x => .app (term names index f) (term names index x)
  | .lam a b => .lam (term names index a) (term names index b)
  | .pi a b => .forallE (term names index a) (term names index b)
  | .letE t v b => .letE (term names index t) (term names index v) (term names index b)
  | .proj c i t => .proj (names.constant c) i (term names index t)
  | .natLit n => .lit (.natVal n)
  | .strLit s => .lit (.strVal s)

-- The transport proofs use availability and the order of variables in annotations.
-- StoreScoped below additionally checks bound-variable closure of every annotation.
def Scoped (available : Nat → Prop) : Expr → Prop
  | .fvar i t => available i ∧ t.fvb ≤ i ∧ Scoped available t
  | .app f x | .lam f x | .pi f x => Scoped available f ∧ Scoped available x
  | .letE t v b => Scoped available t ∧ Scoped available v ∧ Scoped available b
  | .proj _ _ t => Scoped available t
  | _ => True

-- store.rs expression_air, FVAR arm: the type has no loose bound variables
-- (a.lbr = 0) and all its free variables precede this index (a.fvb ≤ i).
-- Annotations themselves are validated expression rows, recursively.
def StoreScoped (available : Nat → Prop) : Expr → Prop
  | .fvar i t => available i ∧ t.lbr = 0 ∧ t.fvb ≤ i ∧ StoreScoped available t
  | .app f x | .lam f x | .pi f x => StoreScoped available f ∧ StoreScoped available x
  | .letE t v b => StoreScoped available t ∧ StoreScoped available v ∧ StoreScoped available b
  | .proj _ _ t => StoreScoped available t
  | _ => True

end VLean.CoreSoundness
