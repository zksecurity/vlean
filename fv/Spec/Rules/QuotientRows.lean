/-
Reduction rows for Quot.lift and Quot.ind.
Rust: rule/quotient.rs Rule::quotient_reduction; rule.rs Rule::reduction;
crates/vlean-hash/src/quotient.rs quotient package pins.
Inspected at commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
Assume validated slot addresses, level arities and prefix-ordered arrays. Recursive
bus facts are parameters. Lift takes two universes, induction and mk take one each.
Recursive contains the quotient guards. RecursiveRecursor puts both reductions on the
shared reduction judgment. Quot.lift checks its representative when positivity does not suffice.
-/
import Spec.Rules.Strings
import Spec.Rules.LevelOrder
set_option autoImplicit false
namespace VLean.Core.QuotientRows

-- quotient_reduction checks the member kind and pinned package address, and
-- asks ConstType for the validated slot's own type at the member's fixed arity.
def Head (env : Environment) (c p : Nat) (m : QuotPin) : Prop :=
  env.kind c = (match m with | .mk => .quotMkSlot | .lift => .quotLiftSlot | .ind => .quotIndSlot) ∧
  env.quotAddress c = some m ∧ env.constType c (match m with | .lift => 2 | _ => 1) (env.slotType c) p

structure Row where
  elim : Nat
  ctor : Nat
  recProvider : Nat
  ctorProvider : Nat
  first : List Level
  ctorLevels : List Level
  args : List Expr
  «prefix» : List Expr
  tail : List Expr
  ctorArgs : List Expr
  major : Expr
  constructorApp : Expr
  fn : Expr
  x : Expr

-- quotient_reduction reads both parameters from the eliminator and constructor
-- arrays. Each comparison is in eager mode regardless of the enclosing usage.
def Parameters (eq : Expr → Expr → Bool → Prop) (w : Row) : Prop :=
  ∃ (a b rel rel' : Expr), Get w.prefix 0 a ∧ Get w.ctorArgs 0 b ∧ (a ≠ b → eq a b true) ∧
    Get w.prefix 1 rel ∧ Get w.ctorArgs 1 rel' ∧ (rel ≠ rel' → eq rel rel' true)

def Fire (red : Expr → Expr → Prop) (w : Row) (us : List Level) (nPrefix : Nat) (e out : Expr) : Prop :=
  Spine e (.const w.elim us) w.args ∧ w.prefix.length = nPrefix ∧ w.args = (w.prefix ++ [w.major]) ++ w.tail ∧
  Get w.prefix 3 w.fn ∧ (w.major = w.constructorApp ∨ red w.major w.constructorApp) ∧ Spine w.constructorApp (.const w.ctor w.ctorLevels) w.ctorArgs ∧
  w.ctorArgs.length = 3 ∧ Get w.ctorArgs 2 w.x ∧ out = w.tail.foldl Expr.app (.app w.fn w.x)

inductive ReductionWith (representative : Row → Level → Prop) (env : Environment)
    (red : Expr → Expr → Prop) (eq : Expr → Expr → Bool → Prop) : QuotPin → Expr → Expr → Prop where
  -- rule/quotient.rs Rule::quotient_reduction(true) for "quot-lift", rule.rs Rule::conclusion
  | red_quot_lift (w : Row) (u v : Level) (e out : Expr) (recHead : Head env w.elim w.recProvider .lift)
      (ctorHead : Head env w.ctor w.ctorProvider .mk) (arity : w.first = [u])
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters eq w) (fire : Fire red w (w.first ++ [v]) 5 e out)
      (checked : representative w u) (closed : closedPair e out) : ReductionWith representative env red eq .lift e out
  -- rule/quotient.rs Rule::quotient_reduction(false) for "quot-ind", rule.rs Rule::conclusion
  | red_quot_ind (w : Row) (e out : Expr) (recHead : Head env w.elim w.recProvider .ind)
      (ctorHead : Head env w.ctor w.ctorProvider .mk) (arity : w.first.length = 1)
      (levels : w.first = w.ctorLevels ∨ LevelEqArray w.first w.ctorLevels)
      (params : Parameters eq w) (fire : Fire red w w.first 4 e out)
      (closed : closedPair e out) : ReductionWith representative env red eq .ind e out


abbrev Induction (env : Environment) (red : Expr → Expr → Prop) (eq : Expr → Expr → Bool → Prop) :=
  ReductionWith (fun _ _ => True) env red eq .ind

end VLean.Core.QuotientRows
