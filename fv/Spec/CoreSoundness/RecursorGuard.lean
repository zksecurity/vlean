import Spec.CoreSoundness.Recursor

set_option autoImplicit false
namespace VLean.CoreSoundness
open VLean.Core

-- Each guard exposes a neutral subject. With RecData agreement the indicated major sits
-- at the installed recursor's major index. Neither conclusion asserts normalisation.
structure RecursorGuardClaims (source : Environment) (names : Names) (env : ConLeche.Env)
    (r : Reindexing) : Prop where
  neutral : ∀ ds buses e flag, RecursorRows.Guard source ds buses e flag →
    (term names r.index e).ioNeutral = true
  major : ∀ ds, RecursorAgreement source ds names env → ∀ buses e flag,
    RecursorRows.Guard source ds buses e flag →
    ∃ (c : Nat) (us : List Level) (cv : ConLeche.ConstantVal) (mi rp : Nat)
      (isK : Bool) (rules : List ConLeche.RecRule) (x y : Expr),
      (term names r.index e).getAppFn = .const (names.constant c) (us.map (level names)) ∧
      env.find? (names.constant c) = some (.recInfo cv mi rp isK rules) ∧
      (term names r.index e).getAppArgs[mi]? = some (term names r.index x) ∧ (x = y ∨ buses.red x y) ∧
      (buses.stuck y true ∨ ∃ k vs args, Spine y (.const k vs) args ∧ source.kind k = .theoremSlot)

end VLean.CoreSoundness
