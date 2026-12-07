import Proof.CoreSoundness.Agreements.Environment

set_option autoImplicit false

namespace VLean.CoreSoundness

-- Reindex free variables in the source language, including their type annotations.
def reindex (index : Nat → Nat) : Expr → Expr
  | .fvar i t => .fvar (index i) (reindex index t)
  | .app f x => .app (reindex index f) (reindex index x)
  | .lam a b => .lam (reindex index a) (reindex index b)
  | .pi a b => .pi (reindex index a) (reindex index b)
  | .letE t v b => .letE (reindex index t) (reindex index v) (reindex index b)
  | .proj c i t => .proj c i (reindex index t)
  | e => e

end VLean.CoreSoundness
