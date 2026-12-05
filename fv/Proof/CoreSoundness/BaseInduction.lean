import Spec.CoreSoundness.Agreements.Environment

/- Induction presentations used by the base-fragment proofs. BaseEquivalence checks
both presentations against the trusted row constructors in both directions. -/
set_option autoImplicit false
namespace VLean.Core
open Arithmetic Primitive
namespace Induction
mutual

inductive Red (env : Environment) (packing : Prop) : Expr → Expr → Prop where
  -- rule.rs Rule::reduction("beta"), singleton, inst, conclusion
  | red_beta (a b x out : Expr) (openBody : Inst b [x] 0 out)
      (output : closedPair (.app (.lam a b) x) out) : Red env packing (.app (.lam a b) x) out
  -- rule.rs Rule::reduction("zeta"), singleton, inst, conclusion
  | red_zeta (a v b out : Expr) (openBody : Inst b [v] 0 out)
      (output : closedPair (.letE a v b) out) : Red env packing (.letE a v b) out
  -- rule.rs Rule::reduction("delta"), const_args, premise, conclusion
  | red_delta (c n provider : Nat) (us : List Level) (v t out : Expr)
      (arity : us.length = n) (classZero : env.natOpClass c = 0)
      (elim : env.eliminator c = false) (value : env.constValue c v provider)
      (typeFact : env.constType c n t provider) (instantiate : LInstS v us out)
      (output : closedPair (.const c us) out) : Red env packing (.const c us) out
  -- rule.rs Rule::reduction("app"), premise, conclusion
  | red_app (f f' a : Expr) (step : Red env packing f f')
      (output : closedPair (.app f a) (.app f' a)) : Red env packing (.app f a) (.app f' a)
  -- rule.rs Rule::reduction("trans"), premise, conclusion
  | red_trans (e mid out : Expr) (first : Red env packing e mid) (second : Red env packing mid out)
      (output : closedPair e out) : Red env packing e out

  -- rule/natural.rs Rule::natural_constructor("nat-zero")
  | red_nat_zero (x : Literal) (c p : Nat) (t : Expr) (empty : x.digits.length = 0)
      (address : env.natCtorAddress c = some false) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.const c [])) : Red env packing x.expr (.const c [])
  -- rule/natural.rs Rule::natural_constructor("nat-succ")
  | red_nat_succ (x pred one : Literal) (c p : Nat) (t : Expr)
      (bounded : natBounded (decode x.digits)) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.app (.const c []) pred.expr)) :
      Red env packing x.expr (.app (.const c []) pred.expr)
  -- rule/natural.rs Rule::natural_constructor("nat-succ-lit")
  | red_nat_succ_lit (x pred one : Literal) (c p : Nat) (t a wa : Expr)
      (bounded : natBounded (decode x.digits)) (argPresent : Bool)
      (arg : argPresent = true → Red env packing a wa) (argSame : argPresent = false → a = wa)
      (litPresent : Bool) (literal : litPresent = true → Red env packing pred.expr wa)
      (litSame : litPresent = false → pred.expr = wa) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (support : packing)
      (output : closedPair (.app (.const c []) a) x.expr) :
      Red env packing (.app (.const c []) a) x.expr

  -- rule/natural.rs Rule::natural_reduction("nat-add")
  | red_nat_add (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 1) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (sum : Sum x y v)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-sub")
  | red_nat_sub (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 2) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (sum : Sum y v x)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-sub-trunc")
  | red_nat_sub_trunc (c p : Nat) (t a b wa wb : Expr) (x y v gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 2) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : v.digits.length = 0) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-beq-true")
  | red_nat_beq_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (same : x.expr = y.expr)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env packing (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-beq-less")
  | red_nat_beq_less (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env packing (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-beq-greater")
  | red_nat_beq_greater (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env packing (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-ble-true")
  | red_nat_ble_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 9) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env packing (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-ble-false")
  | red_nat_ble_false (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 9) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env packing (app₂ c a b) (.const resultSlot [])

  -- rule/natural.rs Rule::natural_reduction("nat-mul")
  | red_nat_mul (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 3) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (product : NatProduct x.digits y.digits v.digits)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-div-zero")
  | red_nat_div_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 4) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : y.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-mod-zero")
  | red_nat_mod_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 5) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : y.digits.length = 0) (result : v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-div")
  | red_nat_div (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 4) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = q.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-mod")
  | red_nat_mod (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 5) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = rem.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- In both gcd rows fx, fy, w and productB denote the circuit fields x, y, v and vb.
  -- rule/natural.rs Rule::natural_reduction("nat-gcd-left")
  | red_nat_gcd_left (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 6) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum productB v ua)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-gcd-right")
  | red_nat_gcd_right (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 6) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum ua v productB)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr

  -- rule/natural.rs Rule::natural_reduction("nat-land")
  | red_nat_land (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 10) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 0
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-lor")
  | red_nat_lor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 11) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 1
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-xor")
  | red_nat_xor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 12) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 2
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-pow") and rule/power.rs Rule::power_reduction
  | red_nat_pow (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 7) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (size : PowerSize x (digit y.digits 0) (digit y.digits 1))
      (power : NatPower x.digits (digit y.digits 0) (digit y.digits 1) v.digits)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-pow-base") and rule/power.rs Rule::power_reduction
  | red_nat_pow_base (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 7) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (shortBase : x.digits.length ≤ 1) (smallBase : digit x.digits 0 ≤ 1)
      (atZero : y.digits.length = 0 → v.digits.length = 1 ∧ digit v.digits 0 = 1)
      (atPositive : y.digits.length ≠ 0 → v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-left-zero") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_left_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 13) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : x.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-right-zero") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_right_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 14) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (bl bh : Nat) (zero : v.digits.length = 0)
      (count : ShiftCount x.digits.length 0 bl bh)
      (high : y.digits.length < 3 → bh ≤ digit y.digits 1)
      (low : y.digits.length < 3 → bh = digit y.digits 1 → bl ≤ digit y.digits 0)
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-left") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_left (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 13) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (words : x.words ≤ base) (wordShift : q < 2 ^ 26)
      (size : x.words * 8 + q * 3 + (if 7 < s then 1 else 0) +
        (if 15 < s then 1 else 0) + 1 ≤ base * 8) (fits : v.digits.length ≤ x.digits.length + q + 1)
      (shift : NatShift x.digits v.digits q s false (x.digits.length + q + 1))
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-right") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_right (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 14) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env packing) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env packing) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (inside : q < x.digits.length) (fits : v.digits.length ≤ x.digits.length - q)
      (shift : NatShift x.digits v.digits q s true (x.digits.length - q))
      (output : closedPair (app₂ c a b) v.expr) : Red env packing (app₂ c a b) v.expr

  -- rule/guard.rs Rule::delta_nat(false) for "delta-nat-left", Rule::primitive_value
  | red_delta_nat_left (c p : Nat) (v t a b w : Expr) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (firstPresent : Bool) (first : firstPresent = true → Red env packing a w)
      (firstSame : firstPresent = false → a = w) (halt : Stuck env packing w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      Red env packing (app₂ c a b) (.app (.app v a) b)
  -- rule/guard.rs Rule::delta_nat(true) for "delta-nat-right", Rule::primitive_value
  | red_delta_nat_right (c p : Nat) (v t a b w wa : Expr) (x : Literal) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (firstPresent : Bool) (first : firstPresent = true → Red env packing a wa)
      (firstSame : firstPresent = false → a = wa) (literalPresent : Bool) (literal : literalPresent = true → Red env packing x.expr wa)
      (literalSame : literalPresent = false → x.expr = wa)
      (secondPresent : Bool) (second : secondPresent = true → Red env packing b w)
      (secondSame : secondPresent = false → b = w) (halt : Stuck env packing w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      Red env packing (app₂ c a b) (.app (.app v a) b)

inductive Stuck (env : Environment) (packing : Prop) : Expr → Bool → Prop where
  -- rule/guard.rs Rule::stuck("fvar")
  | stuck_fvar (w ty : Expr) (level : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.fvar level ty) args) : Stuck env packing w true
  -- rule/guard.rs Rule::stuck("const")
  | stuck_const (w : Expr) (c : Nat) (us : List Level) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.const c us) args)
      (kind : env.kind c = .axiomSlot ∨ env.kind c = .opaqueSlot) : Stuck env packing w true

  -- rule/guard.rs Rule::stuck("proj")
  | stuck_proj (w x reduced : Expr) (c i : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.proj c i x) args) (present : Bool)
      (step : present = true → Red env packing x reduced) (same : present = false → x = reduced)
      (neutral : Stuck env packing reduced true) : Stuck env packing w true

  -- rule/guard.rs Rule::stuck("quot")
  | stuck_quot (w major m : Expr) (c : Nat) (us : List Level) (args preArgs tail : List Expr)
      (lift neutral : Bool) (closed : w.lbr = 0) (spine : Spine w (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (length : preArgs.length = 4 + lift.toNat) (split : args = (preArgs ++ [major]) ++ tail)
      (present : Bool)
      (step : present = true → Red env packing major m) (same : present = false → major = m) (stuck : Stuck env packing m neutral) : Stuck env packing w true

  -- rule/guard.rs Rule::stuck("succ")
  | stuck_succ (c : Nat) (v w : Expr) (inner : Bool) (closed : (Expr.app (.const c []) v).lbr = 0)
      (succClass : env.natOpClass c = 15) (elim : env.eliminator c = false)
      (present : Bool) (step : present = true → Red env packing v w)
      (same : present = false → v = w) (halt : Stuck env packing w inner) :
      Stuck env packing (.app (.const c []) v) false


end

inductive Normal (env : Environment) (packing : Prop) : Expr → Nat → Prop where
  -- rule/guard.rs Rule::normal("shape")
  | normal_shape (e : Expr) (l : Nat) (mode : l = 1 ∨ l = 2)
      (shape : Shape env e) : Normal env packing e l
  -- rule/guard.rs Rule::normal("stuck")
  | normal_stuck (e : Expr) (l : Nat) (neutral : Bool) (mode : l = 1 ∨ l = 2)
      (stuck : Stuck env packing e neutral) : Normal env packing e l

  -- rule/guard.rs Rule::normal("proj") fixes the cheap projection mode to one.
  | normal_proj (e x xHead : Expr) (c i : Nat) (args xArgs : List Expr)
      (head : Spine e (.proj c i x) args) (inner : Normal env packing x 1)
      (target : Spine x xHead xArgs) (allowed : cheapProjHead env xHead) : Normal env packing e 1

  -- rule/guard.rs Rule::normal("partial-rec"): before the major premise
  | normal_partial_rec (e : Expr) (l r np ni p : Nat) (us : List Level) (args : List Expr)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const r us) args)
      (recursor : env.kind r = .recursorSlot) (publicSlot : env.slotPrivate r = false)
      (data : env.recData r np ni p) (partialSpine : args.length ≤ np + ni) : Normal env packing e l

  -- rule/guard.rs Rule::normal("partial-quot")
  | normal_partial_quot (e : Expr) (l c : Nat) (us : List Level) (args : List Expr) (lift : Bool)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (partialSpine : args.length ≤ 4 + lift.toNat) : Normal env packing e l

inductive NatSafe (env : Environment) (packing : Prop) : Expr → Expr → Prop where
  -- rule/guard.rs Rule::nat_safe(false)
  | nat_safe_red (e w : Expr) (step : Red env packing e w)
      (closed : closedPair e w) : NatSafe env packing e w
  -- rule/guard.rs Rule::nat_safe(true)
  | nat_safe_stuck (head w : Expr) (neutral : Stuck env packing (.app head w) false)
      (closed : closedPair (.app head w) w) : NatSafe env packing (.app head w) w


end Induction
namespace BaseView

abbrev Red (s : Environment) := VLean.Core.Induction.Red s True
abbrev Stuck (s : Environment) := VLean.Core.Induction.Stuck s True
abbrev NatSafe (s : Environment) := VLean.Core.Induction.NatSafe s True
abbrev Normal (s : Environment) := VLean.Core.Induction.Normal s True

mutual

inductive Check (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::typing(true, "string"), literal.rs literal_hash, Rule::conclusion
  | check_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (output : closedPair (.strLit s) (.const c [])) : Check env (.strLit s) (.const c [])
  -- rule.rs Rule::typing(true, "nat"), literal.rs literal_hash, Rule::conclusion
  | check_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (output : closedPair (.natLit n) (.const c [])) : Check env (.natLit n) (.const c [])
  -- rule.rs Rule::typing(true, "fvar"), Rule::conclusion
  | check_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) : Check env (.fvar d a) a
  -- rule.rs Rule::typing(true, "sort"), Rule::conclusion
  | check_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      : Check env (.sort u) (.sort (.succ u))
  -- rule.rs Rule::typing(true, "const"), Rule::conclusion
  | check_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) : Check env (.const c us) out
  -- rule.rs Rule::typing(true, "app"), Rule::conclusion
  | check_app (f x ft a b a' out : Expr) (function : Check env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (argument : Check env x a')
      (domain : a' ≠ a → DefEq env a' a true) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) : Check env (.app f x) out
  -- rule.rs Rule::typing(true, "app-open"), Rule::conclusion
  | check_app_open (f x ft a b a' out : Expr) (function : Check env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (argument : Check env x a')
      (domain : a' ≠ a → DefEq env a' a false) (guard : notEager env x)
      (instantiate : Inst b [x] 0 out) (output : closedPair (.app f x) out) : Check env (.app f x) out
  -- rule.rs Rule::typing(true, "lam"), Rule::conclusion
  | check_lam (a b opened bodyType resultBody s : Expr) (d : Nat) (u : Level)
      (fresh : (Expr.lam a b).fvb ≤ d) (openBody : Inst b [.fvar d a] 0 opened)
      (domain : Check env a s) (toSort : s = .sort u ∨ Red env s (.sort u))
      (body : Check env opened bodyType) (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody)
      (bound : resultBody.fvb ≤ d) (output : closedPair (.lam a b) (.pi a resultBody))
      : Check env (.lam a b) (.pi a resultBody)
  -- rule.rs Rule::typing(true, "pi"), Rule::conclusion
  | check_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Check env a s)
      (domainSort : s = .sort u ∨ Red env s (.sort u)) (body : Check env opened t)
      (bodySort : t = .sort v ∨ Red env t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) : Check env (.pi a b) (.sort uv)
  -- rule.rs Rule::typing(true, "let"), Rule::conclusion
  | check_let (a v b opened t s vt : Expr) (u : Level) (openBody : Inst b [v] 0 opened)
      (domain : Check env a s) (toSort : s = .sort u ∨ Red env s (.sort u)) (value : Check env v vt)
      (sameType : vt ≠ a → DefEq env vt a false) (body : Check env opened t)
      (output : closedPair (.letE a v b) t) : Check env (.letE a v b) t

inductive Infer (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::typing(false, "string"), literal.rs literal_hash, Rule::conclusion
  | infer_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (output : closedPair (.strLit s) (.const c [])) : Infer env (.strLit s) (.const c [])
  -- rule.rs Rule::typing(false, "nat"), literal.rs literal_hash, Rule::conclusion
  | infer_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (output : closedPair (.natLit n) (.const c [])) : Infer env (.natLit n) (.const c [])
  -- rule.rs Rule::typing(false, "fvar"), Rule::conclusion
  | infer_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) : Infer env (.fvar d a) a
  -- rule.rs Rule::typing(false, "sort"), Rule::conclusion
  | infer_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      : Infer env (.sort u) (.sort (.succ u))
  -- rule.rs Rule::typing(false, "const"), Rule::conclusion
  | infer_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) : Infer env (.const c us) out
  -- rule.rs Rule::typing(false, "app"), Rule::conclusion
  | infer_app (f x ft a b out : Expr) (function : Infer env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) : Infer env (.app f x) out
  -- rule.rs Rule::typing(false, "lam"), Rule::conclusion
  | infer_lam (a b opened bodyType resultBody : Expr) (d : Nat) (fresh : (Expr.lam a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (body : Infer env opened bodyType)
      (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody) (bound : resultBody.fvb ≤ d)
      (output : closedPair (.lam a b) (.pi a resultBody)) : Infer env (.lam a b) (.pi a resultBody)
  -- rule.rs Rule::typing(false, "pi"), Rule::conclusion
  | infer_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Infer env a s)
      (domainSort : s = .sort u ∨ Red env s (.sort u)) (body : Infer env opened t)
      (bodySort : t = .sort v ∨ Red env t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) : Infer env (.pi a b) (.sort uv)
  -- rule.rs Rule::typing(false, "let"), Rule::conclusion
  | infer_let (a v b opened t : Expr) (openBody : Inst b [v] 0 opened) (body : Infer env opened t)
      (output : closedPair (.letE a v b) t) : Infer env (.letE a v b) t
  -- rule.rs Rule::typing(false, "check"), Rule::conclusion
  | infer_check (e t : Expr) (checked : Check env e t) (output : closedPair e t) : Infer env e t

inductive DefEq (env : Environment) : Expr → Expr → Bool → Prop where
  -- rule/guard.rs Rule::delta_open, primitive_value and other_side.
  | defeq_delta_nat (c p : Nat) (v t a b full safeB : Expr) (args : List Expr) (strict mode : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (spine : args.foldl Expr.app (.const c []) = a) (arity : args.length ≤ 2)
      (rest : args.foldl Expr.app v ≠ b → DefEq env (args.foldl Expr.app v) b strict)
      (reduce : b = full ∨ Red env b full)
      (openPair : args.length = 2 → ¬(a.fvb = 0 ∧ full.fvb = 0))
      (lazy : args.length = 2 → strict = false)
      (safety : safePremise (NatSafe env) full safeB (primitiveClass env.observations full ≠ 0 ∧
        ((a.fvb = 0 ∧ full.fvb = 0) ∨ strict = true)))
      (guard : primitiveClass env.observations full = 0 → Normal env full 2)
      (output : DefEqOutput a b strict mode) : DefEq env a b mode

  -- rule.rs Rule::equality("proj"), defeq_optional, defeq_conclusion
  | defeq_proj (c i : Nat) (x y : Expr) (strict mode : Bool)
      (targets : x ≠ y → DefEq env x y strict)
      (normalLeft : Normal env (.proj c i x) 1) (normalRight : Normal env (.proj c i y) 1)
      (output : DefEqOutput (.proj c i x) (.proj c i y) strict mode) :
      DefEq env (.proj c i x) (.proj c i y) mode
  -- rule/string.rs Rule::string_defeq: the right head is String.ofList at no levels.
  | defeq_string (s : String) (c provider : Nat) (arg expanded normalized : Expr) (strict mode : Bool)
      (expansion : StringExpansion env s expanded) (head : stringConstant env c .ofList 0 provider)
      (step : expanded = normalized ∨ Red env expanded normalized)
      (tail : normalized ≠ .app (.const c []) arg → DefEq env normalized (.app (.const c []) arg) strict)
      (output : DefEqOutput (.strLit s) (.app (.const c []) arg) strict mode) :
      DefEq env (.strLit s) (.app (.const c []) arg) mode
  -- rule.rs Rule::equality("symm"), Rule::premise, Rule::defeq_conclusion
  | defeq_symm (a b : Expr) (strict mode : Bool)
      (reverse : DefEq env b a strict)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("red"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_red (a a' b : Expr) (strict mode present : Bool)
      (step : Red env a a')
      (tail : present = true → DefEq env a' b strict)
      (atEnd : present = false → a' = b)
      (terminal : present = false → Shape env b)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("red-ev"); rule/guard.rs Rule::reduction_sides
  | defeq_red_ev (a a' b full safe p s sortL : Expr) (l : Level) (strict mode proof present : Bool)
      (step : Red env a a')
      (tail : present = true → DefEq env a' b strict)
      (atEnd : present = false → a' = b)
      (terminalProof : proof = true → present = false)
      (unusedFull : ¬(present = false ∧ proof = false) → full = b)
      (toFull : b = full ∨ Red env b full)
      (safety : safePremise (NatSafe env) full safe
        (present = false ∧ proof = false ∧ primitiveClass env.observations full ≠ 0 ∧
          ¬(primitiveClass env.observations full = 15 ∧ positiveLiteral a) ∧
          (strict = true ∨ full.fvb = 0)))
      (fullNormal : present = false ∧ proof = false ∧ primitiveClass env.observations full = 0 →
        Normal env full 2)
      (proofNormal : proof = true → Normal env b 1)
      (proofType : proof = true → Infer env b p)
      (typeSort : proof = true → Infer env p s)
      (unusedSort : proof = false → s = sortL)
      (toSort : s = sortL ∨ Red env s sortL)
      (sortNode : proof = true → sortL = .sort l)
      (propLevel : proof = true → l = .zero)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("app"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_app (f x g y : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env f g strict)
      (arguments : x ≠ y → DefEq env x y strict)
      (leftShape : Shape env (.app f x)) (rightShape : Shape env (.app g y))
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("app-ev"); rule/guard.rs Rule::congruence_sides
  | defeq_app_ev (f x g y aSafe bSafe : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env f g strict)
      (arguments : x ≠ y → DefEq env x y strict)
      (sides : congruenceSides env.observations (NatSafe env) (Normal env) (.app f x) (.app g y) aSafe bSafe strict)
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("lam"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_lam (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d)
      (freshRight : (Expr.lam a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env s' t' strict)
      (output : DefEqOutput (.lam a s) (.lam a' t) strict mode) :
      DefEq env (.lam a s) (.lam a' t) mode
  -- rule.rs Rule::equality("pi"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_pi (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.pi a s).fvb ≤ d)
      (freshRight : (Expr.pi a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env s' t' strict)
      (output : DefEqOutput (.pi a s) (.pi a' t) strict mode) :
      DefEq env (.pi a s) (.pi a' t) mode
  -- rule.rs Rule::equality("sort"), Rule::need, Rule::defeq_conclusion
  | defeq_sort (u v n : Level) (strict mode : Bool)
      (leftNorm : LNorm u n) (rightNorm : LNorm v n)
      (output : DefEqOutput (.sort u) (.sort v) strict mode) :
      DefEq env (.sort u) (.sort v) mode
  -- rule.rs Rule::equality("const"), Rule::premise, Rule::defeq_conclusion
  | defeq_const (c : Nat) (us vs : List Level) (strict mode : Bool)
      (whenUnfolded : env.observations.isDefOrThm c = true → us = vs)
      (levels : LevelEqArray us vs)
      (output : DefEqOutput (.const c us) (.const c vs) strict mode) :
      DefEq env (.const c us) (.const c vs) mode
  -- rule.rs Rule::equality("eta"), Rule::delta_free, Rule::fresh, Rule::inst
  | defeq_eta (a s f head : Expr) (args : List Expr) (a' b ty s' : Expr)
      (d : Nat) (strict mode : Bool)
      (decompose : Spine f head args) (headGuard : deltaFreeHead env.observations head)
      (nonLambda : f.isLam = false)
      (typeOf : Infer env f ty) (toPi : ty = .pi a' b ∨ Red env ty (.pi a' b))
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d) (freshRight : f.fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (bodies : s' ≠ .app f (.fvar d a) → DefEq env s' (.app f (.fvar d a)) strict)
      (normalRight : Normal env f 2)
      (output : DefEqOutput (.lam a s) f strict mode) :
      DefEq env (.lam a s) f mode
  -- rule.rs Rule::equality("irrel"), Rule::optional, Rule::defeq_optional
  | defeq_irrel (a b p s q : Expr) (l : Level) (strict mode : Bool)
      (lambdaGuard : ¬(a.isLam = true ∧ b.isLam = true))
      (piGuard : ¬(a.isPi = true ∧ b.isPi = true))
      (typeOfLeft : Infer env a p) (typeOfType : Infer env p s)
      (toSort : s = .sort l ∨ Red env s (.sort l))
      (propLevel : l.isZero = true)
      (typeOfRight : Infer env b q)
      (types : p ≠ q → DefEq env p q strict)
      (normalLeft : Normal env a 1) (normalRight : Normal env b 1)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode

inductive StringExpansion (env : Environment) : String → Expr → Prop where
  -- rule/string.rs Rule::string_rule("expand"), string_constant, Rule::conclusion
  | string_expand (s : String) (list type : Expr) (c provider : Nat)
      (characters : StringList env s 0 list) (head : stringConstant env c .ofList 0 provider)
      (literal : Check env (.strLit s) type) : StringExpansion env s (.app (.const c []) list)

end

end BaseView

end VLean.Core

namespace VLean.CoreSoundness
open VLean.Core
abbrev Red (s : Environment) := VLean.Core.Induction.Red s (NatCtorSlot s false)
theorem ofRawNatReduction {s : Environment} {e t : Expr} (zero : NatCtorSlot s false)
    (h : Core.BaseView.Red s e t) : Red s e t := by
  change Core.Induction.Red s (NatCtorSlot s false) e t
  rwa [propext (iff_true_intro zero)]

abbrev Stuck (s : Environment) := VLean.Core.Induction.Stuck s (NatCtorSlot s false)
abbrev NatSafe (s : Environment) := VLean.Core.Induction.NatSafe s (NatCtorSlot s false)
abbrev Normal (s : Environment) := VLean.Core.Induction.Normal s (NatCtorSlot s false)
mutual

inductive Check (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::typing(true, "string"), literal.rs literal_hash, Rule::conclusion
  | check_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (support : StringSlots env)
      (output : closedPair (.strLit s) (.const c [])) : Check env (.strLit s) (.const c [])
  -- rule.rs Rule::typing(true, "nat"), literal.rs literal_hash, Rule::conclusion
  | check_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (support : NatSlots env)
      (output : closedPair (.natLit n) (.const c [])) : Check env (.natLit n) (.const c [])
  -- rule.rs Rule::typing(true, "fvar"), Rule::conclusion
  | check_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) : Check env (.fvar d a) a
  -- rule.rs Rule::typing(true, "sort"), Rule::conclusion
  | check_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      : Check env (.sort u) (.sort (.succ u))
  -- rule.rs Rule::typing(true, "const"), Rule::conclusion
  | check_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) : Check env (.const c us) out
  -- rule.rs Rule::typing(true, "app"), Rule::conclusion
  | check_app (f x ft a b a' out : Expr) (function : Check env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (argument : Check env x a')
      (domain : a' ≠ a → DefEq env a' a true) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) : Check env (.app f x) out
  -- rule.rs Rule::typing(true, "app-open"), Rule::conclusion
  | check_app_open (f x ft a b a' out : Expr) (function : Check env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (argument : Check env x a')
      (domain : a' ≠ a → DefEq env a' a false) (guard : notEager env x)
      (instantiate : Inst b [x] 0 out) (output : closedPair (.app f x) out) : Check env (.app f x) out
  -- rule.rs Rule::typing(true, "lam"), Rule::conclusion
  | check_lam (a b opened bodyType resultBody s : Expr) (d : Nat) (u : Level)
      (fresh : (Expr.lam a b).fvb ≤ d) (openBody : Inst b [.fvar d a] 0 opened)
      (domain : Check env a s) (toSort : s = .sort u ∨ Red env s (.sort u))
      (body : Check env opened bodyType) (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody)
      (bound : resultBody.fvb ≤ d) (output : closedPair (.lam a b) (.pi a resultBody))
      : Check env (.lam a b) (.pi a resultBody)
  -- rule.rs Rule::typing(true, "pi"), Rule::conclusion
  | check_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Check env a s)
      (domainSort : s = .sort u ∨ Red env s (.sort u)) (body : Check env opened t)
      (bodySort : t = .sort v ∨ Red env t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) : Check env (.pi a b) (.sort uv)
  -- rule.rs Rule::typing(true, "let"), Rule::conclusion
  | check_let (a v b opened t s vt : Expr) (u : Level) (openBody : Inst b [v] 0 opened)
      (domain : Check env a s) (toSort : s = .sort u ∨ Red env s (.sort u)) (value : Check env v vt)
      (sameType : vt ≠ a → DefEq env vt a false) (body : Check env opened t)
      (output : closedPair (.letE a v b) t) : Check env (.letE a v b) t

inductive Infer (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::typing(false, "string"), literal.rs literal_hash, Rule::conclusion
  | infer_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (support : StringSlots env)
      (output : closedPair (.strLit s) (.const c [])) : Infer env (.strLit s) (.const c [])
  -- rule.rs Rule::typing(false, "nat"), literal.rs literal_hash, Rule::conclusion
  | infer_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (support : NatSlots env)
      (output : closedPair (.natLit n) (.const c [])) : Infer env (.natLit n) (.const c [])
  -- rule.rs Rule::typing(false, "fvar"), Rule::conclusion
  | infer_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) : Infer env (.fvar d a) a
  -- rule.rs Rule::typing(false, "sort"), Rule::conclusion
  | infer_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      : Infer env (.sort u) (.sort (.succ u))
  -- rule.rs Rule::typing(false, "const"), Rule::conclusion
  | infer_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) : Infer env (.const c us) out
  -- rule.rs Rule::typing(false, "app"), Rule::conclusion
  | infer_app (f x ft a b out : Expr) (function : Infer env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) : Infer env (.app f x) out
  -- rule.rs Rule::typing(false, "lam"), Rule::conclusion
  | infer_lam (a b opened bodyType resultBody : Expr) (d : Nat) (fresh : (Expr.lam a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (body : Infer env opened bodyType)
      (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody) (bound : resultBody.fvb ≤ d)
      (output : closedPair (.lam a b) (.pi a resultBody)) : Infer env (.lam a b) (.pi a resultBody)
  -- rule.rs Rule::typing(false, "pi"), Rule::conclusion
  | infer_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Infer env a s)
      (domainSort : s = .sort u ∨ Red env s (.sort u)) (body : Infer env opened t)
      (bodySort : t = .sort v ∨ Red env t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) : Infer env (.pi a b) (.sort uv)
  -- rule.rs Rule::typing(false, "let"), Rule::conclusion
  | infer_let (a v b opened t : Expr) (openBody : Inst b [v] 0 opened) (body : Infer env opened t)
      (output : closedPair (.letE a v b) t) : Infer env (.letE a v b) t
  -- rule.rs Rule::typing(false, "check"), Rule::conclusion
  | infer_check (e t : Expr) (checked : Check env e t) (output : closedPair e t) : Infer env e t

inductive DefEq (env : Environment) : Expr → Expr → Bool → Prop where
  -- rule/guard.rs Rule::delta_open, primitive_value and other_side.
  | defeq_delta_nat (c p : Nat) (v t a b full safeB : Expr) (args : List Expr) (strict mode : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (spine : args.foldl Expr.app (.const c []) = a) (arity : args.length ≤ 2)
      (rest : args.foldl Expr.app v ≠ b → DefEq env (args.foldl Expr.app v) b strict)
      (reduce : b = full ∨ Red env b full)
      (openPair : args.length = 2 → ¬(a.fvb = 0 ∧ full.fvb = 0))
      (lazy : args.length = 2 → strict = false)
      (safety : safePremise (NatSafe env) full safeB (primitiveClass env.observations full ≠ 0 ∧
        ((a.fvb = 0 ∧ full.fvb = 0) ∨ strict = true)))
      (guard : primitiveClass env.observations full = 0 → Normal env full 2)
      (output : DefEqOutput a b strict mode) : DefEq env a b mode

  -- rule.rs Rule::equality("proj"), defeq_optional, defeq_conclusion
  | defeq_proj (c i : Nat) (x y : Expr) (strict mode : Bool)
      (targets : x ≠ y → DefEq env x y strict)
      (normalLeft : Normal env (.proj c i x) 1) (normalRight : Normal env (.proj c i y) 1)
      (output : DefEqOutput (.proj c i x) (.proj c i y) strict mode) :
      DefEq env (.proj c i x) (.proj c i y) mode
  -- rule/string.rs Rule::string_defeq: the right head is String.ofList at no levels.
  | defeq_string (s : String) (c provider : Nat) (arg expanded normalized : Expr) (strict mode : Bool)
      (expansion : StringExpansion env s expanded) (head : stringConstant env c .ofList 0 provider)
      (step : expanded = normalized ∨ Red env expanded normalized)
      (tail : normalized ≠ .app (.const c []) arg → DefEq env normalized (.app (.const c []) arg) strict)
      (output : DefEqOutput (.strLit s) (.app (.const c []) arg) strict mode) :
      DefEq env (.strLit s) (.app (.const c []) arg) mode
  -- rule.rs Rule::equality("symm"), Rule::premise, Rule::defeq_conclusion
  | defeq_symm (a b : Expr) (strict mode : Bool)
      (reverse : DefEq env b a strict)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("red"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_red (a a' b : Expr) (strict mode present : Bool)
      (step : Red env a a')
      (tail : present = true → DefEq env a' b strict)
      (atEnd : present = false → a' = b)
      (terminal : present = false → Shape env b)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("red-ev"); rule/guard.rs Rule::reduction_sides
  | defeq_red_ev (a a' b full safe p s sortL : Expr) (l : Level) (strict mode proof present : Bool)
      (step : Red env a a')
      (tail : present = true → DefEq env a' b strict)
      (atEnd : present = false → a' = b)
      (terminalProof : proof = true → present = false)
      (unusedFull : ¬(present = false ∧ proof = false) → full = b)
      (toFull : b = full ∨ Red env b full)
      (safety : safePremise (NatSafe env) full safe
        (present = false ∧ proof = false ∧ primitiveClass env.observations full ≠ 0 ∧
          ¬(primitiveClass env.observations full = 15 ∧ positiveLiteral a) ∧
          (strict = true ∨ full.fvb = 0)))
      (fullNormal : present = false ∧ proof = false ∧ primitiveClass env.observations full = 0 →
        Normal env full 2)
      (proofNormal : proof = true → Normal env b 1)
      (proofType : proof = true → Infer env b p)
      (typeSort : proof = true → Infer env p s)
      (unusedSort : proof = false → s = sortL)
      (toSort : s = sortL ∨ Red env s sortL)
      (sortNode : proof = true → sortL = .sort l)
      (propLevel : proof = true → l = .zero)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("app"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_app (f x g y : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env f g strict)
      (arguments : x ≠ y → DefEq env x y strict)
      (leftShape : Shape env (.app f x)) (rightShape : Shape env (.app g y))
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("app-ev"); rule/guard.rs Rule::congruence_sides
  | defeq_app_ev (f x g y aSafe bSafe : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env f g strict)
      (arguments : x ≠ y → DefEq env x y strict)
      (sides : congruenceSides env.observations (NatSafe env) (Normal env) (.app f x) (.app g y) aSafe bSafe strict)
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("lam"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_lam (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d)
      (freshRight : (Expr.lam a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env s' t' strict)
      -- added: full typing gives membership for the left opened body when the bodies differ.
      (u v : Expr) (comparisonMode : Bool) (leftType : s' ≠ t' → Check env s' u)
      -- added: the right opened body also needs membership when the bodies differ.
      (rightType : s' ≠ t' → Check env t' v)
      -- added: the two memberships must be in definitionally equal types.
      (bodyTypes : s' ≠ t' → u ≠ v → DefEq env u v comparisonMode)
      (output : DefEqOutput (.lam a s) (.lam a' t) strict mode) :
      DefEq env (.lam a s) (.lam a' t) mode
  -- rule.rs Rule::equality("pi"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_pi (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.pi a s).fvb ≤ d)
      (freshRight : (Expr.pi a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env s' t' strict)
      (output : DefEqOutput (.pi a s) (.pi a' t) strict mode) :
      DefEq env (.pi a s) (.pi a' t) mode
  -- rule.rs Rule::equality("sort"), Rule::need, Rule::defeq_conclusion
  | defeq_sort (u v n : Level) (strict mode : Bool)
      (leftNorm : LNorm u n) (rightNorm : LNorm v n)
      (output : DefEqOutput (.sort u) (.sort v) strict mode) :
      DefEq env (.sort u) (.sort v) mode
  -- rule.rs Rule::equality("const"), Rule::premise, Rule::defeq_conclusion
  | defeq_const (c : Nat) (us vs : List Level) (strict mode : Bool)
      (whenUnfolded : env.observations.isDefOrThm c = true → us = vs)
      (levels : LevelEqArray us vs)
      (output : DefEqOutput (.const c us) (.const c vs) strict mode) :
      DefEq env (.const c us) (.const c vs) mode
  -- rule.rs Rule::equality("eta"), Rule::delta_free, Rule::fresh, Rule::inst
  | defeq_eta (a s f head : Expr) (args : List Expr) (a' b ty s' : Expr)
      (d : Nat) (strict mode : Bool)
      (decompose : Spine f head args) (headGuard : deltaFreeHead env.observations head)
      (nonLambda : f.isLam = false)
      (typeOf : Infer env f ty) (toPi : ty = .pi a' b ∨ Red env ty (.pi a' b))
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d) (freshRight : f.fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (bodies : s' ≠ .app f (.fvar d a) → DefEq env s' (.app f (.fvar d a)) strict)
      -- added: obtain full typing of the open body for the eta comparison.
      (u expected : Expr) (comparisonMode : Bool) (bodyType : Check env s' u)
      -- added: compute the function's codomain at this same variable.
      (openExpected : Inst b [.fvar d a] 0 expected)
      -- added: compare the full body type with the instantiated codomain.
      (bodyTypes : u ≠ expected → DefEq env u expected comparisonMode)
      (normalRight : Normal env f 2)
      (output : DefEqOutput (.lam a s) f strict mode) :
      DefEq env (.lam a s) f mode
  -- rule.rs Rule::equality("irrel"), Rule::optional, Rule::defeq_optional
  | defeq_irrel (a b p s q : Expr) (l : Level) (strict mode : Bool)
      (lambdaGuard : ¬(a.isLam = true ∧ b.isLam = true))
      (piGuard : ¬(a.isPi = true ∧ b.isPi = true))
      (typeOfLeft : Infer env a p) (typeOfType : Infer env p s)
      (toSort : s = .sort l ∨ Red env s (.sort l))
      (propLevel : l.isZero = true)
      (typeOfRight : Infer env b q)
      (types : p ≠ q → DefEq env p q strict)
      (normalLeft : Normal env a 1) (normalRight : Normal env b 1)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode

inductive StringExpansion (env : Environment) : String → Expr → Prop where
  -- rule/string.rs Rule::string_rule("expand"), string_constant, Rule::conclusion
  | string_expand (s : String) (list type : Expr) (c provider : Nat)
      (characters : StringList env s 0 list) (head : stringConstant env c .ofList 0 provider)
      (literal : Check env (.strLit s) type) : StringExpansion env s (.app (.const c []) list)

end

end VLean.CoreSoundness
