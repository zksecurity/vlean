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

-- guard.rs stuck("succ")
inductive StuckRow (env : Environment) (red : Expr → Expr → Prop) (stuck : Expr → Bool → Prop) :
    Expr → Bool → Prop where
  | stuck_succ (c : Nat) (v w : Expr) (inner : Bool) (closed : (Expr.app (.const c []) v).lbr = 0)
      (succClass : env.natOpClass c = 15) (elim : env.eliminator c = false)
      (step : v = w ∨ red v w) (halt : stuck w inner) :
      StuckRow env red stuck (.app (.const c []) v) false

end VLean.Core.Primitive
