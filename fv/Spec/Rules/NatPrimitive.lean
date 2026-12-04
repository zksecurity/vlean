/-
Natural reduction rows awaiting integration with the closed Red/DefEq induction.
The sixteen arithmetic helper rows have their own comparator challenge. The step,
stuckness, normality and equality inputs below represent the corresponding premise
buses, so this file alone gives no closure or model theorem about reductions.

natural.rs natural_constructor and natural_reduction, power.rs power_reduction,
shift.rs shift_count and shift_reduction, and guard.rs primitive_value, delta_nat,
delta_open and stuck in crates/vlean-circuit/src/rule. LiteralValid and NatDigit
use canonical little-endian 24-bit words from literal.rs; the zero digit count
denotes zero. Address tests for the primitive operations use the class order in
crates/vlean-hash/src/reserved.rs. Inspection at 389aed5b. Validated store field
bounds and the decoding of repeated identifiers follow Spec.Rules.Term.
-/
import Spec.Rules.Reduction
import Spec.Rules.NatArithmetic

set_option autoImplicit false
namespace VLean.Core.Primitive
open Arithmetic

structure Literal where
  digits : Digits
  canonical : digits.getLast? ≠ some 0

def Literal.expr (x : Literal) : Expr := .natLit (decode x.digits)

-- literal.rs literal_hash authenticates the rounded-up byte length.
def Literal.words (x : Literal) : Nat := ((decode x.digits).log2 / 8 + 1 + 7) / 8

-- natural.rs complete_nat_sum covers both inputs and the output with zero final carry.
def Sum (a b v : Literal) : Prop :=
  NatAdd a.digits b.digits v.digits (max (max a.digits.length b.digits.length) v.digits.length) false

-- Standalone inputs for the Nat.zero and Bool constructor address lookups.
-- Integration requires admission to tie each positive pin to the corresponding model name.
structure Pins where
  natZero : Nat → Prop
  boolCtor : Nat → Bool → Prop

-- natural.rs natural_reduction, up to the operation-specific checks.
-- Each operand and its decoded literal reach the same optional reduct.
def Binary (env : Environment) (red : Expr → Expr → Prop) (cls slot provider : Nat)
    (ty a b wa wb : Expr) (x y : Literal) : Prop :=
  env.natOpClass slot = cls ∧ env.constType slot 0 ty provider ∧
  (a = wa ∨ red a wa) ∧ (x.expr = wa ∨ red x.expr wa) ∧
  (b = wb ∨ red b wb) ∧ (y.expr = wb ∨ red y.expr wb)

def app₂ (c : Nat) (a b : Expr) : Expr := .app (.app (.const c []) a) b

-- power.rs power_reduction: split the bounded word and exponent counts into
-- 12-bit halves before checking the size cap on their product.
def PowerSize (x : Literal) (lo hi : Nat) : Prop :=
  let wl := x.words % 4096
  let wh := x.words / 4096
  let kl := lo % 4096
  let kh := lo / 4096 + hi * 4096
  let cross := wl * kh + wh * kl
  let high := wh * kh
  x.words < 2 ^ 27 ∧ hi ≤ 1 ∧ cross ≤ 4096 ∧ high ≤ 1 ∧
    wl * kl + cross * 4096 + high * base ≤ 16777216

-- shift.rs shift_count: q has 28 bits and the carry is below 24. The
-- low word is ranged after subtracting the carry times the limb base.
def ShiftCount (q s lo hi : Nat) : Prop :=
  q < 2 ^ 28 ∧ ∃ carry < 24, lo < base ∧
    (q % base) * 24 + s = lo + carry * base ∧ hi = (q / base) * 24 + carry

inductive ReductionRow (env : Environment) (pins : Pins)
    (red : Expr → Expr → Prop) (stuck : Expr → Bool → Prop) : Expr → Expr → Prop where
  -- natural.rs natural_constructor("nat-zero")
  | red_nat_zero (x : Literal) (c p : Nat) (t : Expr) (empty : x.digits.length = 0)
      (address : pins.natZero c) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.const c [])) : ReductionRow env pins red stuck x.expr (.const c [])
  -- natural.rs natural_constructor("nat-succ")
  | red_nat_succ (x pred one : Literal) (c p : Nat) (t : Expr)
      (bounded : natBounded (decode x.digits)) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natOpClass c = 15) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.app (.const c []) pred.expr)) :
      ReductionRow env pins red stuck x.expr (.app (.const c []) pred.expr)
  -- natural.rs natural_constructor("nat-succ-lit")
  | red_nat_succ_lit (x pred one : Literal) (c p : Nat) (t a wa : Expr)
      (bounded : natBounded (decode x.digits)) (arg : a = wa ∨ red a wa)
      (literal : pred.expr = wa ∨ red pred.expr wa) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natOpClass c = 15) (decl : env.constType c 0 t p)
      (output : closedPair (.app (.const c []) a) x.expr) :
      ReductionRow env pins red stuck (.app (.const c []) a) x.expr
  -- natural.rs natural_reduction("nat-add")
  | red_nat_add (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 1 c p t a b wa wb x y)
      (sum : Sum x y v)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-sub")
  | red_nat_sub (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 2 c p t a b wa wb x y)
      (sum : Sum y v x)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-sub-trunc")
  | red_nat_sub_trunc (c p : Nat) (t a b wa wb : Expr) (x y v gap : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 2 c p t a b wa wb x y)
      (zero : v.digits.length = 0) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-mul")
  | red_nat_mul (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 3 c p t a b wa wb x y)
      (product : NatProduct x.digits y.digits v.digits)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-div-zero")
  | red_nat_div_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 4 c p t a b wa wb x y)
      (zero : y.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-mod-zero")
  | red_nat_mod_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 5 c p t a b wa wb x y)
      (zero : y.digits.length = 0) (result : v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-div")
  | red_nat_div (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 4 c p t a b wa wb x y)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = q.expr)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-mod")
  | red_nat_mod (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 5 c p t a b wa wb x y)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = rem.expr)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-gcd-left")
  | red_nat_gcd_left (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 6 c p t a b wa wb x y)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum productB v ua)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-gcd-right")
  | red_nat_gcd_right (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 6 c p t a b wa wb x y)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum ua v productB)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-land")
  | red_nat_land (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 10 c p t a b wa wb x y)
      (logic : NatLogic x.digits y.digits v.digits 0
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-lor")
  | red_nat_lor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 11 c p t a b wa wb x y)
      (logic : NatLogic x.digits y.digits v.digits 1
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-xor")
  | red_nat_xor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 12 c p t a b wa wb x y)
      (logic : NatLogic x.digits y.digits v.digits 2
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-pow") and power.rs power_reduction
  | red_nat_pow (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 7 c p t a b wa wb x y)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (size : PowerSize x (digit y.digits 0) (digit y.digits 1))
      (power : NatPower x.digits (digit y.digits 0) (digit y.digits 1) v.digits)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-pow-base") and power.rs power_reduction
  | red_nat_pow_base (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 7 c p t a b wa wb x y)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (shortBase : x.digits.length ≤ 1) (smallBase : digit x.digits 0 ≤ 1)
      (atZero : y.digits.length = 0 → v.digits.length = 1 ∧ digit v.digits 0 = 1)
      (atPositive : y.digits.length ≠ 0 → v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-shift-left-zero") and shift.rs shift_reduction
  | red_nat_shift_left_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 13 c p t a b wa wb x y)
      (zero : x.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-shift-right-zero") and shift.rs shift_reduction
  | red_nat_shift_right_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 14 c p t a b wa wb x y)
      (bl bh : Nat) (zero : v.digits.length = 0)
      (count : ShiftCount x.digits.length 0 bl bh)
      (high : y.digits.length < 3 → bh ≤ digit y.digits 1)
      (low : y.digits.length < 3 → bh = digit y.digits 1 → bl ≤ digit y.digits 0)
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-shift-left") and shift.rs shift_reduction
  | red_nat_shift_left (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 13 c p t a b wa wb x y)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (words : x.words ≤ 16777216) (wordShift : q < 2 ^ 26)
      (size : x.words * 8 + q * 3 + (if 7 < s then 1 else 0) +
        (if 15 < s then 1 else 0) + 1 ≤ 16777216 * 8) (fits : v.digits.length ≤ x.digits.length + q + 1)
      (shift : NatShift x.digits v.digits q s false (x.digits.length + q + 1))
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-shift-right") and shift.rs shift_reduction
  | red_nat_shift_right (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (inputs : Binary env red 14 c p t a b wa wb x y)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (inside : q < x.digits.length) (fits : v.digits.length ≤ x.digits.length - q)
      (shift : NatShift x.digits v.digits q s true (x.digits.length - q))
      (output : closedPair (app₂ c a b) v.expr) : ReductionRow env pins red stuck (app₂ c a b) v.expr
  -- natural.rs natural_reduction("nat-beq-true")
  | red_nat_beq_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (inputs : Binary env red 8 c p t a b wa wb x y)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : pins.boolCtor resultSlot true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (same : x.expr = y.expr)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : ReductionRow env pins red stuck (app₂ c a b) (.const resultSlot [])
  -- natural.rs natural_reduction("nat-beq-less")
  | red_nat_beq_less (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (inputs : Binary env red 8 c p t a b wa wb x y)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : pins.boolCtor resultSlot false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : ReductionRow env pins red stuck (app₂ c a b) (.const resultSlot [])
  -- natural.rs natural_reduction("nat-beq-greater")
  | red_nat_beq_greater (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (inputs : Binary env red 8 c p t a b wa wb x y)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : pins.boolCtor resultSlot false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : ReductionRow env pins red stuck (app₂ c a b) (.const resultSlot [])
  -- natural.rs natural_reduction("nat-ble-true")
  | red_nat_ble_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (inputs : Binary env red 9 c p t a b wa wb x y)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : pins.boolCtor resultSlot true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : ReductionRow env pins red stuck (app₂ c a b) (.const resultSlot [])
  -- natural.rs natural_reduction("nat-ble-false")
  | red_nat_ble_false (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (inputs : Binary env red 9 c p t a b wa wb x y)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : pins.boolCtor resultSlot false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : ReductionRow env pins red stuck (app₂ c a b) (.const resultSlot [])
  -- guard.rs delta_nat(left) and primitive_value
  | red_delta_nat_left (c p : Nat) (v t a b w : Expr) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (first : a = w ∨ red a w) (halt : stuck w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      ReductionRow env pins red stuck (app₂ c a b) (.app (.app v a) b)
  -- guard.rs delta_nat(right) and primitive_value
  | red_delta_nat_right (c p : Nat) (v t a b w wa : Expr) (x : Literal) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (first : a = wa ∨ red a wa) (literal : x.expr = wa ∨ red x.expr wa)
      (second : b = w ∨ red b w) (halt : stuck w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      ReductionRow env pins red stuck (app₂ c a b) (.app (.app v a) b)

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
