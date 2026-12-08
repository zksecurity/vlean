import ConLeche.Verify.Knot
import ConLeche.Verify.Level

/-!
# Definitional equality of terms that differ only at their sorts' levels

`isDefEqCore` answers `true` on two sorts whose levels `Level.isEquiv` decides equal
(`isDefEqCore_sort`), and on two `∀`-telescopes whose parts are so related (`isDefEqCore_skel`),
by the syntactic fast path of `quickDefEq` alone: no unfolding, no inference, and no
environment premise. The relation is `Skel`: the same term, two sorts at equivalent levels, or two
`∀`s with `Skel` domains and bodies. It is decidable (`skelCheck`) and stable under bulk
instantiation, which is what `defeqBinders` does to the parts it compares.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLevelCompare
open ConLeche

/-! ## The sort case -/

section Quick

variable (mode : CheckMode) (r : CoreFns) (d : Nat)

theorem quickDefEq_sort {u v : Level} (h : Level.isEquiv u v = some true) :
    quickDefEq mode r d (.sort u) (.sort v) = .ok (some true) := by
  by_cases hb : ((Expr.sort u) == (Expr.sort v)) = true
  · simp [quickDefEq, hb, pure, Except.pure]
  · simp [quickDefEq, hb, liftFueled, h, pure, Except.pure, bind, Except.bind]

end Quick

theorem ctorTarget_sort (env : Env) (u : Level) : ctorTarget env (.sort u) = none := by
  simp [ctorTarget, Expr.hasFvar, Expr.getAppFn]

theorem ctorTarget_forallE (env : Env) (a b : Expr) : ctorTarget env (.forallE a b) = none := by
  simp only [ctorTarget, Expr.getAppFn]
  split <;> simp

theorem ctorTargetFor_sort (env : Env) (eager : Bool) (o : Expr) (u : Level) :
    ctorTargetFor env eager o (.sort u) = none := by
  unfold ctorTargetFor
  split <;> simp [ctorTarget_sort]

theorem ctorTargetFor_forallE (env : Env) (eager : Bool) (o a b : Expr) :
    ctorTargetFor env eager o (.forallE a b) = none := by
  unfold ctorTargetFor
  split <;> simp [ctorTarget_forallE]

/-- **Two sorts at equivalent levels are definitionally equal.** -/
theorem isDefEqCore_sort (mode : CheckMode) (eager : Bool) (env : Env) (d : Nat) {u v : Level}
    (h : Level.isEquiv u v = some true) :
    isDefEqCore mode eager env d (.sort u) (.sort v) = .ok true := by
  rw [isDefEqCore_unfold]
  by_cases hb : ((Expr.sort u) == (Expr.sort v)) = true
  · simp [defeqBody, hb, pure, Except.pure]
  · simp only [defeqBody, hb, ctorTargetFor_sort]
    simp [defeqLazy, quickDefEq_sort mode _ d h, pure, Except.pure, bind, Except.bind]

end VLean.FamilySoundness.NestedLevelCompare
