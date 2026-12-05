import Spec.CoreSoundness.Agreements.Environment

set_option autoImplicit false

namespace VLean.CoreSoundness

-- Compare expression structure at fixed universe values. This retains the
-- levels of sorts and every argument of constants, including in annotations.
def numberLevel : Nat → ConLeche.Level
  | 0 => .zero
  | n + 1 => .succ (numberLevel n)

def atAssignment (φ : ConLeche.Name → Nat) : ConLeche.Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar i t => .fvar i (atAssignment φ t)
  | .sort u => .sort (numberLevel (u.eval φ))
  | .const n us => .const n (us.map (fun u => numberLevel (u.eval φ)))
  | .app f x => .app (atAssignment φ f) (atAssignment φ x)
  | .lam a b => .lam (atAssignment φ a) (atAssignment φ b)
  | .forallE a b => .forallE (atAssignment φ a) (atAssignment φ b)
  | .letE t v b => .letE (atAssignment φ t) (atAssignment φ v) (atAssignment φ b)
  | .proj n i t => .proj n i (atAssignment φ t)
  | .lit l => .lit l

-- The universeSupport theorem proves these three facts for every assignment.
open VLean.Core in
structure UniverseSupport (names : Names) (φ : ConLeche.Name → Nat) : Prop where
  zero : ∀ u, Core.Zero u → (level names u).eval φ = 0
  positive : ∀ u, Pos u → 0 < (level names u).eval φ
  parameters : ∀ us start, LevelParams us start →
    us = (List.range us.length).map (fun i => Level.param (start + i))

end VLean.CoreSoundness
