/-
Natural reduction rows awaiting integration with the closed Red/DefEq induction.
The standalone rows below are transcribed, with no correctness theorem. The sixteen arithmetic helper rows have their own comparator challenge. The step,
stuckness, normality and equality inputs below represent the corresponding premise
buses, so this file alone gives no closure or model theorem about reductions.

natural.rs natural_reduction, power.rs power_reduction,
shift.rs shift_count and shift_reduction, and guard.rs primitive_value, delta_nat,
delta_open and stuck in crates/vlean-circuit/src/rule. LiteralValid and NatDigit
use canonical little-endian 24-bit words from literal.rs; the zero digit count
denotes zero. Address tests for the primitive operations use the class order in
crates/vlean-hash/src/reserved.rs. Inspection at 389aed5b. Validated store field
bounds and the decoding of repeated identifiers follow Spec.Rules.Term.
Indices and literal sizes can exceed the circuit's 28-bit natural-field and literal
word-count bounds. Such extra helper instances are unused by validated reduction rows.
-/
import Spec.Rules.Reduction
import Spec.Rules.NatArithmetic

set_option autoImplicit false
namespace VLean.Core.Primitive
open Arithmetic

inductive ReductionRow (env : Environment)
    (red : Expr → Expr → Prop) (stuck : Expr → Bool → Prop) : Expr → Expr → Prop where
  -- guard.rs delta_nat(left) and primitive_value
  | red_delta_nat_left (c p : Nat) (v t a b w : Expr) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (first : a = w ∨ red a w) (halt : stuck w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      ReductionRow env red stuck (app₂ c a b) (.app (.app v a) b)
  -- guard.rs delta_nat(right) and primitive_value
  | red_delta_nat_right (c p : Nat) (v t a b w wa : Expr) (x : Literal) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (first : a = wa ∨ red a wa) (literal : x.expr = wa ∨ red x.expr wa)
      (second : b = w ∨ red b w) (halt : stuck w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      ReductionRow env red stuck (app₂ c a b) (.app (.app v a) b)

-- guard.rs stuck("succ")
inductive StuckRow (env : Environment) (red : Expr → Expr → Prop) (stuck : Expr → Bool → Prop) :
    Expr → Bool → Prop where
  | stuck_succ (c : Nat) (v w : Expr) (inner : Bool) (closed : (Expr.app (.const c []) v).lbr = 0)
      (succClass : env.natOpClass c = 15) (elim : env.eliminator c = false)
      (step : v = w ∨ red v w) (halt : stuck w inner) :
      StuckRow env red stuck (.app (.const c []) v) false

-- guard.rs delta_open, primitive_value and other_side. Apps on a decoded array
-- builds its application in prefix-to-last order (rule.rs construction).
inductive EqualityRow (env : Environment) (red : Expr → Expr → Prop)
    (eq : Expr → Expr → Bool → Prop) (safe : Expr → Expr → Prop) (normal : Expr → Nat → Prop) :
    Expr → Expr → Bool → Prop where
  | defeq_delta_nat (c p : Nat) (v t a b full safeB : Expr) (args : List Expr) (strict mode : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (spine : args.foldl Expr.app (.const c []) = a) (arity : args.length ≤ 2)
      (rest : args.foldl Expr.app v ≠ b → eq (args.foldl Expr.app v) b strict)
      (reduce : b = full ∨ red b full)
      (openPair : args.length = 2 → ¬(a.fvb = 0 ∧ full.fvb = 0))
      (lazy : args.length = 2 → strict = false)
      (safety : safePremise safe full safeB (primitiveClass env.observations full ≠ 0 ∧
        ((a.fvb = 0 ∧ full.fvb = 0) ∨ strict = true)))
      (guard : primitiveClass env.observations full = 0 → normal full 2)
      (output : DefEqOutput a b strict mode) : EqualityRow env red eq safe normal a b mode

end VLean.Core.Primitive
