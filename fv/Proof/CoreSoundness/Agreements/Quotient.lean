/- Identify the reserved eliminator and constructor names for quotient reduction. -/
import Proof.CoreSoundness.Agreements.Environment
import Spec.Rules.QuotientRows

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

structure QuotientLiftAgreement (source : Environment) (names : Names) : Prop where
  -- The validated eliminator slot and its type provider identify Quot.lift.
  liftLookup : ∀ c p, QuotientRows.Head source c p .lift → names.constant c = ConLeche.quotLiftName
  -- The validated constructor slot and its type provider identify Quot.mk.
  mkLookup : ∀ c p, QuotientRows.Head source c p .mk → names.constant c = ConLeche.quotMkName

end VLean.CoreSoundness
