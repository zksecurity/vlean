import Spec.CoreSoundness.Model
import Spec.Rules.QuotientRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

structure QuotientLiftAgreement (source : Environment) (names : Names) : Prop where
  -- The validated eliminator slot and its type provider identify Quot.lift.
  liftLookup : ∀ c p, QuotientRows.Head source c p .lift → names.constant c = ConLeche.quotLiftName
  -- The validated constructor slot and its type provider identify Quot.mk.
  mkLookup : ∀ c p, QuotientRows.Head source c p .mk → names.constant c = ConLeche.quotMkName

inductive LiftReduction (source : Environment) : Expr → Expr → Prop where
  | red_quot_lift (w : QuotientRows.Row) (u v : Level) (e out : Expr)
      (recHead : QuotientRows.Head source w.elim w.recProvider .lift)
      (ctorHead : QuotientRows.Head source w.ctor w.ctorProvider .mk)
      (arity : w.first = [u])
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : QuotientRows.Parameters (DefEq source) w)
      (fire : QuotientRows.Fire (Red source) w (w.first ++ [v]) 5 e out)
      -- added: certify positivity, or check the representative against the eliminator's carrier.
      (representative : Pos u ∨ ∃ a t, Get w.prefix 0 a ∧ Check source w.x t ∧
        (t ≠ a → DefEq source t a true))
      (closed : closedPair e out) : LiftReduction source e out

end VLean.CoreSoundness
