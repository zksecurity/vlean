/-
Term-level reduction, guards and the environment they read. The core meets row-level
admission through constType, constValue and the slot observations. The admission
rows publish ConstType and ConstValue facts. Soundness assumes that those facts agree
with a con-leche model; deriving that agreement from admission is open.

Rust: rule.rs Rule::reduction; rule/guard.rs Rule::shape, Rule::normal, Rule::stuck,
Rule::nat_safe and Rule::delta_nat; rule/{natural,product,power,shift}.rs for the
27 natural literal rows; store.rs nat_primitive_class; literal.rs literal_hash;
crates/vlean-hash/src/reserved.rs nat_primitive_addresses.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated rows and ranged arithmetic for the Rust correspondence. Environment
is unrestricted as a Lean type. Slot kind .other collects IND and the Quot type itself.
natCtorAddress and natOpClass are separate observations; validated slots identify
the successor address with class 15. Operand literals in Lean have unbounded size
where the circuit bounds every literal's size. Shared providers preserve rank equality.
Presence flags preserve optional reads when different identifiers decode alike.
Lists are in prefix-to-last order. Shape and Normal do not require lbr = 0.
ProjectionRows, RecursorRows and QuotientRows contain the standalone reductions.
RecursorRows contains the remaining three stuck guards. Batch-imported Red facts
are outside this relation. Soundness covers the Red rows here, including both primitive
delta fallbacks. Shape, Stuck, Normal and NatSafe are admitted as guards with no
semantic interpretation of their own.
-/

import Spec.Rules.Substitution
import Spec.Rules.Guards
import Spec.Rules.NatLiteral

set_option autoImplicit false

namespace VLean.Core

inductive SlotKind where
  | definition | theoremSlot | opaqueSlot | axiomSlot | ctorSlot | recursorSlot | quotMkSlot | quotLiftSlot | quotIndSlot | other

inductive StringPin where
  | stringType | ofList | listNil | listCons | charType | charOfNat

inductive QuotPin where
  | mk | lift | ind

-- Slot.kind, NatOp.class and NatOp.elim, and equality of Address to the eagerReduce pin.
-- ConstType and ConstValue are the available ranked bus facts (slot.u, slot.ty, slot.value).
structure Environment where
  kind : Nat → SlotKind
  natOpClass : Nat → Nat
  eliminator : Nat → Bool
  eagerReduce : Nat → Bool
  constType : Nat → Nat → Expr → Nat → Prop
  constValue : Nat → Expr → Nat → Prop
  -- Address equals vlean_hash::nat_address() on this validated slot.
  natAddress : Nat → Bool
  -- Address equals nat_constructor_address(false) for zero or (true) for successor.
  natCtorAddress : Nat → Option Bool := fun _ => none
  -- Address equals bool_constructor_address(value).
  boolCtorAddress : Nat → Option Bool := fun _ => none
  stringAddress : Nat → Option StringPin
  -- Address matches the fixed quotient package member of this name.
  quotAddress : Nat → Option QuotPin
  slotType : Nat → Expr
  -- SlotPrivate and RecData from the declaration providers. The last operand
  -- of recData is the premise's rank; its two counts locate the major argument.
  slotPrivate : Nat → Bool
  recData : Nat → Nat → Nat → Nat → Prop

-- literal.rs literal_hash authenticates the byte length, rounds it up to 64-bit
-- words, and compares with vlean_hash::NAT_MAX_WORDS. Zero occupies one byte.
def natBounded (n : Nat) : Prop := Primitive.literalWordCount n ≤ Arithmetic.base

def Environment.observations (env : Environment) : ConstEnv where
  isDefOrThm c := match env.kind c with
    | .definition | .theoremSlot => true
    | .opaqueSlot | .axiomSlot | .ctorSlot | .recursorSlot | .quotMkSlot | .quotLiftSlot | .quotIndSlot | .other => false
  natOpClass := env.natOpClass

-- rule/guard.rs Rule::not_eager compares the address irrespective of the level array.
def notEager (env : Environment) : Expr → Prop
  | .app (.app (.const c _) _) _ => env.eagerReduce c = false
  | _ => True

-- rule/guard.rs Rule::shape: the shared row also recognizes literal heads.
def otherHead (head : Expr) (args : List Expr) : Prop :=
  match head with
  | .fvar .. | .sort _ | .pi .. | .natLit _ | .strLit _ => True
  | .lam .. => args.length = 0
  | _ => False

inductive Shape (env : Environment) : Expr → Prop where
  -- rule/guard.rs Rule::shape("const")
  | shape_const (e : Expr) (c : Nat) (us : List Level) (args : List Expr)
      (spine : Spine e (.const c us) args) (elim : env.eliminator c = false)
      (binary : env.natOpClass c ≠ 0 → env.natOpClass c ≠ 15 → args.length ≠ 2)
      (unary : env.natOpClass c = 15 → args.length ≠ 1) : Shape env e
  -- rule/guard.rs Rule::shape("other")
  | shape_other (e head : Expr) (args : List Expr) (spine : Spine e head args)
      (allowed : otherHead head args) : Shape env e

-- rule.rs Rule::conclusion checks both expression operands on Check, Infer and Red.
def closedPair (e t : Expr) : Prop := e.lbr = 0 ∧ t.lbr = 0

open Arithmetic Primitive

mutual

inductive Red (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::reduction("beta"), singleton, inst, conclusion
  | red_beta (a b x out : Expr) (openBody : Inst b [x] 0 out)
      (output : closedPair (.app (.lam a b) x) out) : Red env (.app (.lam a b) x) out
  -- rule.rs Rule::reduction("zeta"), singleton, inst, conclusion
  | red_zeta (a v b out : Expr) (openBody : Inst b [v] 0 out)
      (output : closedPair (.letE a v b) out) : Red env (.letE a v b) out
  -- rule.rs Rule::reduction("delta"), const_args, premise, conclusion
  | red_delta (c n provider : Nat) (us : List Level) (v t out : Expr)
      (arity : us.length = n) (classZero : env.natOpClass c = 0)
      (elim : env.eliminator c = false) (value : env.constValue c v provider)
      (typeFact : env.constType c n t provider) (instantiate : LInstS v us out)
      (output : closedPair (.const c us) out) : Red env (.const c us) out
  -- rule.rs Rule::reduction("app"), premise, conclusion
  | red_app (f f' a : Expr) (step : Red env f f')
      (output : closedPair (.app f a) (.app f' a)) : Red env (.app f a) (.app f' a)
  -- rule.rs Rule::reduction("trans"), premise, conclusion
  | red_trans (e mid out : Expr) (first : Red env e mid) (second : Red env mid out)
      (output : closedPair e out) : Red env e out

  -- rule/natural.rs Rule::natural_constructor("nat-zero")
  | red_nat_zero (x : Literal) (c p : Nat) (t : Expr) (empty : x.digits.length = 0)
      (address : env.natCtorAddress c = some false) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.const c [])) : Red env x.expr (.const c [])
  -- rule/natural.rs Rule::natural_constructor("nat-succ")
  | red_nat_succ (x pred one : Literal) (c p : Nat) (t : Expr)
      (bounded : natBounded (decode x.digits)) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.app (.const c []) pred.expr)) :
      Red env x.expr (.app (.const c []) pred.expr)
  -- rule/natural.rs Rule::natural_constructor("nat-succ-lit")
  | red_nat_succ_lit (x pred one : Literal) (c p : Nat) (t a wa : Expr)
      (bounded : natBounded (decode x.digits)) (argPresent : Bool)
      (arg : argPresent = true → Red env a wa) (argSame : argPresent = false → a = wa)
      (litPresent : Bool) (literal : litPresent = true → Red env pred.expr wa)
      (litSame : litPresent = false → pred.expr = wa) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (output : closedPair (.app (.const c []) a) x.expr) :
      Red env (.app (.const c []) a) x.expr

  -- rule/natural.rs Rule::natural_reduction("nat-add")
  | red_nat_add (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 1) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (sum : Sum x y v)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-sub")
  | red_nat_sub (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 2) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (sum : Sum y v x)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-sub-trunc")
  | red_nat_sub_trunc (c p : Nat) (t a b wa wb : Expr) (x y v gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 2) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : v.digits.length = 0) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-beq-true")
  | red_nat_beq_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (same : x.expr = y.expr)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-beq-less")
  | red_nat_beq_less (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-beq-greater")
  | red_nat_beq_greater (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 8) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-ble-true")
  | red_nat_ble_true (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 9) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some true)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (sum : Sum x gap y)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env (app₂ c a b) (.const resultSlot [])
  -- rule/natural.rs Rule::natural_reduction("nat-ble-false")
  | red_nat_ble_false (c p : Nat) (t a b wa wb : Expr) (x y : Literal)
      (address : env.natOpClass c = 9) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (resultSlot resultProvider : Nat) (resultTy : Expr)
      (boolAddress : env.boolCtorAddress resultSlot = some false)
      (boolDecl : env.constType resultSlot 0 resultTy resultProvider) (gap : Literal) (positive : 0 < gap.digits.length) (sum : Sum y gap x)
      (output : closedPair (app₂ c a b) (.const resultSlot [])) : Red env (app₂ c a b) (.const resultSlot [])

  -- rule/natural.rs Rule::natural_reduction("nat-mul")
  | red_nat_mul (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 3) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (product : NatProduct x.digits y.digits v.digits)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-div-zero")
  | red_nat_div_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 4) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : y.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-mod-zero")
  | red_nat_mod_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 5) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : y.digits.length = 0) (result : v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-div")
  | red_nat_div (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 4) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = q.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-mod")
  | red_nat_mod (c p : Nat) (t a b wa wb : Expr) (x y v q rem product gap : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 5) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (positive : 0 < gap.digits.length)
      (mul : NatProduct y.digits q.digits product.digits) (dividend : Sum product rem x)
      (divisor : Sum rem gap y) (result : v.expr = rem.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- In both gcd rows fx, fy, w and productB denote the circuit fields x, y, v and vb.
  -- rule/natural.rs Rule::natural_reduction("nat-gcd-left")
  | red_nat_gcd_left (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 6) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum productB v ua)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-gcd-right")
  | red_nat_gcd_right (c p : Nat) (t a b wa wb : Expr) (x y v fx fy u w ua productB : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 6) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (factorX : NatProduct v.digits fx.digits x.digits)
      (factorY : NatProduct v.digits fy.digits y.digits) (leftMultiple : NatProduct u.digits x.digits ua.digits)
      (rightMultiple : NatProduct w.digits y.digits productB.digits) (difference : Sum ua v productB)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr

  -- rule/natural.rs Rule::natural_reduction("nat-land")
  | red_nat_land (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 10) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 0
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-lor")
  | red_nat_lor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 11) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 1
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-xor")
  | red_nat_xor (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 12) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (logic : NatLogic x.digits y.digits v.digits 2
        (max (max x.digits.length y.digits.length) v.digits.length))
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-pow") and rule/power.rs Rule::power_reduction
  | red_nat_pow (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 7) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (size : PowerSize x (digit y.digits 0) (digit y.digits 1))
      (power : NatPower x.digits (digit y.digits 0) (digit y.digits 1) v.digits)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-pow-base") and rule/power.rs Rule::power_reduction
  | red_nat_pow_base (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 7) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (length : y.digits.length ≤ 2) (high : digit y.digits 1 < 256)
      (shortBase : x.digits.length ≤ 1) (smallBase : digit x.digits 0 ≤ 1)
      (atZero : y.digits.length = 0 → v.digits.length = 1 ∧ digit v.digits 0 = 1)
      (atPositive : y.digits.length ≠ 0 → v.expr = x.expr)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-left-zero") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_left_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 13) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (zero : x.digits.length = 0) (result : v.digits.length = 0)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-right-zero") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_right_zero (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 14) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (bl bh : Nat) (zero : v.digits.length = 0)
      (count : ShiftCount x.digits.length 0 bl bh)
      (high : y.digits.length < 3 → bh ≤ digit y.digits 1)
      (low : y.digits.length < 3 → bh = digit y.digits 1 → bl ≤ digit y.digits 0)
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-left") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_left (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 13) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (words : x.words ≤ base) (wordShift : q < 2 ^ 26)
      (size : x.words * 8 + q * 3 + (if 7 < s then 1 else 0) +
        (if 15 < s then 1 else 0) + 1 ≤ base * 8) (fits : v.digits.length ≤ x.digits.length + q + 1)
      (shift : NatShift x.digits v.digits q s false (x.digits.length + q + 1))
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr
  -- rule/natural.rs Rule::natural_reduction("nat-shift-right") and rule/shift.rs Rule::shift_reduction
  | red_nat_shift_right (c p : Nat) (t a b wa wb : Expr) (x y v : Literal)
      (bounded : natBounded (decode v.digits))
      (address : env.natOpClass c = 14) (decl : env.constType c 0 t p)
      (left right : ReadFlags)
      (leftSteps : left.steps (Red env) a x.expr wa) (leftSkips : left.skips a x.expr wa)
      (rightSteps : right.steps (Red env) b y.expr wb) (rightSkips : right.skips b y.expr wb)
      (q s : Nat) (length : y.digits.length ≤ 2) (bits : s < 24)
      (count : ShiftCount q s (digit y.digits 0) (digit y.digits 1))
      (inside : q < x.digits.length) (fits : v.digits.length ≤ x.digits.length - q)
      (shift : NatShift x.digits v.digits q s true (x.digits.length - q))
      (output : closedPair (app₂ c a b) v.expr) : Red env (app₂ c a b) v.expr

  -- rule/guard.rs Rule::delta_nat(false) for "delta-nat-left", Rule::primitive_value
  | red_delta_nat_left (c p : Nat) (v t a b w : Expr) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (firstPresent : Bool) (first : firstPresent = true → Red env a w)
      (firstSame : firstPresent = false → a = w) (halt : Stuck env w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      Red env (app₂ c a b) (.app (.app v a) b)
  -- rule/guard.rs Rule::delta_nat(true) for "delta-nat-right", Rule::primitive_value
  | red_delta_nat_right (c p : Nat) (v t a b w wa : Expr) (x : Literal) (neutral : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (firstPresent : Bool) (first : firstPresent = true → Red env a wa)
      (firstSame : firstPresent = false → a = wa) (literalPresent : Bool) (literal : literalPresent = true → Red env x.expr wa)
      (literalSame : literalPresent = false → x.expr = wa)
      (secondPresent : Bool) (second : secondPresent = true → Red env b w)
      (secondSame : secondPresent = false → b = w) (halt : Stuck env w neutral)
      (output : closedPair (app₂ c a b) (.app (.app v a) b)) :
      Red env (app₂ c a b) (.app (.app v a) b)

inductive Stuck (env : Environment) : Expr → Bool → Prop where
  -- rule/guard.rs Rule::stuck("fvar")
  | stuck_fvar (w ty : Expr) (level : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.fvar level ty) args) : Stuck env w true
  -- rule/guard.rs Rule::stuck("const")
  | stuck_const (w : Expr) (c : Nat) (us : List Level) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.const c us) args)
      (kind : env.kind c = .axiomSlot ∨ env.kind c = .opaqueSlot) : Stuck env w true

  -- rule/guard.rs Rule::stuck("proj")
  | stuck_proj (w x reduced : Expr) (c i : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.proj c i x) args) (present : Bool)
      (step : present = true → Red env x reduced) (same : present = false → x = reduced)
      (neutral : Stuck env reduced true) : Stuck env w true

  -- rule/guard.rs Rule::stuck("quot")
  | stuck_quot (w major m : Expr) (c : Nat) (us : List Level) (args preArgs tail : List Expr)
      (lift neutral : Bool) (closed : w.lbr = 0) (spine : Spine w (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (length : preArgs.length = 4 + lift.toNat) (split : args = (preArgs ++ [major]) ++ tail)
      (present : Bool)
      (step : present = true → Red env major m) (same : present = false → major = m) (stuck : Stuck env m neutral) : Stuck env w true

  -- rule/guard.rs Rule::stuck("succ")
  | stuck_succ (c : Nat) (v w : Expr) (inner : Bool) (closed : (Expr.app (.const c []) v).lbr = 0)
      (succClass : env.natOpClass c = 15) (elim : env.eliminator c = false)
      (present : Bool) (step : present = true → Red env v w)
      (same : present = false → v = w) (halt : Stuck env w inner) :
      Stuck env (.app (.const c []) v) false


end

-- rule/guard.rs Rule::normal, projection head tests on the reduced subject.
def cheapProjHead (env : Environment) : Expr → Prop
  | .strLit _ => False
  | .const c _ => env.kind c ≠ .ctorSlot
  | _ => True

inductive Normal (env : Environment) : Expr → Nat → Prop where
  -- rule/guard.rs Rule::normal("shape")
  | normal_shape (e : Expr) (l : Nat) (mode : l = 1 ∨ l = 2)
      (shape : Shape env e) : Normal env e l
  -- rule/guard.rs Rule::normal("stuck")
  | normal_stuck (e : Expr) (l : Nat) (neutral : Bool) (mode : l = 1 ∨ l = 2)
      (stuck : Stuck env e neutral) : Normal env e l

  -- rule/guard.rs Rule::normal("proj") fixes the cheap projection mode to one.
  | normal_proj (e x xHead : Expr) (c i : Nat) (args xArgs : List Expr)
      (head : Spine e (.proj c i x) args) (inner : Normal env x 1)
      (target : Spine x xHead xArgs) (allowed : cheapProjHead env xHead) : Normal env e 1

  -- rule/guard.rs Rule::normal("partial-rec"): before the major premise
  | normal_partial_rec (e : Expr) (l r np ni p : Nat) (us : List Level) (args : List Expr)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const r us) args)
      (recursor : env.kind r = .recursorSlot) (publicSlot : env.slotPrivate r = false)
      (data : env.recData r np ni p) (partialSpine : args.length ≤ np + ni) : Normal env e l

  -- rule/guard.rs Rule::normal("partial-quot")
  | normal_partial_quot (e : Expr) (l c : Nat) (us : List Level) (args : List Expr) (lift : Bool)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (partialSpine : args.length ≤ 4 + lift.toNat) : Normal env e l

inductive NatSafe (env : Environment) : Expr → Expr → Prop where
  -- rule/guard.rs Rule::nat_safe(false)
  | nat_safe_red (e w : Expr) (step : Red env e w)
      (closed : closedPair e w) : NatSafe env e w
  -- rule/guard.rs Rule::nat_safe(true)
  | nat_safe_stuck (head w : Expr) (neutral : Stuck env (.app head w) false)
      (closed : closedPair (.app head w) w) : NatSafe env (.app head w) w

end VLean.Core
