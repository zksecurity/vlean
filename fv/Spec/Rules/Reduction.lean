/-
Guards and reduction for the represented declaration kinds. Rust paths below are relative to
crates/vlean-circuit/src. Environment bundles the two external judgments, ConstType and
ConstValue (admission/boundary providers), and the slot observations. The shared provider
index in red-delta preserves equality of the two supplied ranks after erasing height bounds.
The constructor tag tests Slot.kind = CTOR in the cheap projection guard. The other tag
collects unrepresented kinds after the definition/theorem, axiom/opaque and constructor tests.
The partial recursor guard uses RecData. Iota and quotient reductions are outside Red. Shape and Normal do not require lbr = 0.
Imported Red judgments from judgment.rs opening are outside scope.
No well-formedness is assumed of Environment. In particular classes may exceed 15 and
observations do not establish slot existence. Expr allows unranged indices and fvars
with loose bvars or a larger fvb in their type. On these inputs the relation can exceed
the circuit's. Soundness requires store and environment well-formedness hypotheses.
Omitted guards: stuck-succ, stuck-rec, stuck-rec-one and stuck-rec-opaque. Omitted reductions:
red-nat-ble-true, red-nat-ble-false,
red-nat-beq-true, red-nat-beq-less, red-nat-beq-greater, red-nat-sub, red-nat-sub-trunc,
red-nat-mul, red-nat-div, red-nat-div-zero, red-nat-mod, red-nat-mod-zero, red-nat-gcd-left,
red-nat-gcd-right, red-nat-land, red-nat-lor, red-nat-xor, red-nat-pow-base, red-nat-pow,
red-nat-shift-left, red-nat-shift-right, red-nat-shift-left-zero, red-nat-shift-right-zero,
red-nat-add, red-proj, red-delta-nat-left, red-delta-nat-right, red-iota, red-iota-succ,
red-iota-k, red-iota-eta, red-quot-lift, red-quot-ind, red-proj-string, red-iota-string.
Spec.Rules.NatPrimitive records the natural primitive and fallback rows.
Spec.Rules.QuotientRows records both quotient eliminator reductions.
Spec.Rules.ProjectionRows transcribes red-proj and red-proj-string separately.
Spec.Rules.RecursorRows records the five iota and three stuck-recursor rows separately.
Omissions only remove derivations. The shared shape-other and NatSafe rows retain
their actual tests. No retained Stuck constructor supplies false. Primitive evaluation
binary rows are omitted and red-delta requires class zero, so NatSafe has no producer for
an application headed by a binary primitive solely from its arithmetic. The red-ev and app-ev rules
therefore require the safe-witness gate to be off for such subjects.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c. Link by inspection only.
Assume validated rows and ranged arithmetic. Distinct identifiers may denote the
same payload. Each retained rule includes its circuit derivations after decoding.
Ranks are erased for finite derivations. Lists are in prefix-to-last order.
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
  natCtorAddress : Nat → Option Bool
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
def natBounded (n : Nat) : Prop := (n.log2 / 8 + 1 + 7) / 8 ≤ 16777216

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
  -- rule/guard.rs Rule::shape (shape-const)
  | shape_const (e : Expr) (c : Nat) (us : List Level) (args : List Expr)
      (spine : Spine e (.const c us) args) (elim : env.eliminator c = false)
      (binary : env.natOpClass c ≠ 0 → env.natOpClass c ≠ 15 → args.length ≠ 2)
      (unary : env.natOpClass c = 15 → args.length ≠ 1) : Shape env e
  -- rule/guard.rs Rule::shape (shape-other)
  | shape_other (e head : Expr) (args : List Expr) (spine : Spine e head args)
      (allowed : otherHead head args) : Shape env e

-- rule.rs Rule::conclusion checks both expression operands on Check, Infer and Red.
def closedPair (e t : Expr) : Prop := e.lbr = 0 ∧ t.lbr = 0

open Arithmetic Primitive

inductive Red (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::reduction (red-beta), singleton, inst, conclusion
  | red_beta (a b x out : Expr) (openBody : Inst b [x] 0 out)
      (output : closedPair (.app (.lam a b) x) out) : Red env (.app (.lam a b) x) out
  -- rule.rs Rule::reduction (red-zeta), singleton, inst, conclusion
  | red_zeta (a v b out : Expr) (openBody : Inst b [v] 0 out)
      (output : closedPair (.letE a v b) out) : Red env (.letE a v b) out
  -- rule.rs Rule::reduction (red-delta), const_args, premise, conclusion
  | red_delta (c n provider : Nat) (us : List Level) (v t out : Expr)
      (arity : us.length = n) (classZero : env.natOpClass c = 0)
      (elim : env.eliminator c = false) (value : env.constValue c v provider)
      (typeFact : env.constType c n t provider) (instantiate : LInstS v us out)
      (output : closedPair (.const c us) out) : Red env (.const c us) out
  -- rule.rs Rule::reduction (red-app), premise, conclusion
  | red_app (f f' a : Expr) (step : Red env f f')
      (output : closedPair (.app f a) (.app f' a)) : Red env (.app f a) (.app f' a)
  -- rule.rs Rule::reduction (red-trans), premise, conclusion
  | red_trans (e mid out : Expr) (first : Red env e mid) (second : Red env mid out)
      (output : closedPair e out) : Red env e out

  -- natural.rs natural_constructor("nat-zero")
  | red_nat_zero (x : Literal) (c p : Nat) (t : Expr) (empty : x.digits.length = 0)
      (address : env.natCtorAddress c = some false) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.const c [])) : Red env x.expr (.const c [])
  -- natural.rs natural_constructor("nat-succ")
  | red_nat_succ (x pred one : Literal) (c p : Nat) (t : Expr)
      (bounded : natBounded (decode x.digits)) (unitLength : one.digits.length = 1)
      (unitDigit : digit one.digits 0 = 1) (nonzero : 0 < max pred.digits.length x.digits.length)
      (sum : NatAdd pred.digits one.digits x.digits (max pred.digits.length x.digits.length) false)
      (address : env.natCtorAddress c = some true) (decl : env.constType c 0 t p)
      (output : closedPair x.expr (.app (.const c []) pred.expr)) :
      Red env x.expr (.app (.const c []) pred.expr)
  -- natural.rs natural_constructor("nat-succ-lit")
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

inductive Stuck (env : Environment) : Expr → Bool → Prop where
  -- rule/guard.rs Rule::stuck (stuck-fvar)
  | stuck_fvar (w ty : Expr) (level : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.fvar level ty) args) : Stuck env w true
  -- rule/guard.rs Rule::stuck (stuck-const)
  | stuck_const (w : Expr) (c : Nat) (us : List Level) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.const c us) args)
      (kind : env.kind c = .axiomSlot ∨ env.kind c = .opaqueSlot) : Stuck env w true

  -- rule/guard.rs Rule::stuck ("proj")
  | stuck_proj (w x reduced : Expr) (c i : Nat) (args : List Expr) (closed : w.lbr = 0)
      (spine : Spine w (.proj c i x) args) (step : x = reduced ∨ Red env x reduced)
      (neutral : Stuck env reduced true) : Stuck env w true

  -- rule/guard.rs Rule::stuck ("quot")
  | stuck_quot (w major m : Expr) (c : Nat) (us : List Level) (args preArgs tail : List Expr)
      (lift neutral : Bool) (closed : w.lbr = 0) (spine : Spine w (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (length : preArgs.length = 4 + lift.toNat) (split : args = (preArgs ++ [major]) ++ tail)
      (step : major = m ∨ Red env major m) (stuck : Stuck env m neutral) : Stuck env w true

-- rule/guard.rs Rule::normal, projection head tests on the reduced subject.
def cheapProjHead (env : Environment) : Expr → Prop
  | .strLit _ => False
  | .const c _ => env.kind c ≠ .ctorSlot
  | _ => True

inductive Normal (env : Environment) : Expr → Nat → Prop where
  -- rule/guard.rs Rule::normal (normal-shape)
  | normal_shape (e : Expr) (l : Nat) (mode : l = 1 ∨ l = 2)
      (shape : Shape env e) : Normal env e l
  -- rule/guard.rs Rule::normal (normal-stuck)
  | normal_stuck (e : Expr) (l : Nat) (neutral : Bool) (mode : l = 1 ∨ l = 2)
      (stuck : Stuck env e neutral) : Normal env e l

  -- rule/guard.rs Rule::normal ("proj") fixes the cheap projection mode to one.
  | normal_proj (e x xHead : Expr) (c i : Nat) (args xArgs : List Expr)
      (head : Spine e (.proj c i x) args) (inner : Normal env x 1)
      (target : Spine x xHead xArgs) (allowed : cheapProjHead env xHead) : Normal env e 1

  -- rule/guard.rs Rule::normal ("partial-rec"): before the major premise
  | normal_partial_rec (e : Expr) (l r np ni p : Nat) (us : List Level) (args : List Expr)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const r us) args)
      (recursor : env.kind r = .recursorSlot) (publicSlot : env.slotPrivate r = false)
      (data : env.recData r np ni p) (partialSpine : args.length ≤ np + ni) : Normal env e l

  -- rule/guard.rs Rule::normal ("partial-quot")
  | normal_partial_quot (e : Expr) (l c : Nat) (us : List Level) (args : List Expr) (lift : Bool)
      (mode : l = 1 ∨ l = 2) (spine : Spine e (.const c us) args)
      (kind : env.kind c = (if lift then .quotLiftSlot else .quotIndSlot))
      (partialSpine : args.length ≤ 4 + lift.toNat) : Normal env e l

inductive NatSafe (env : Environment) : Expr → Expr → Prop where
  -- rule/guard.rs Rule::nat_safe (nat-safe-red)
  | nat_safe_red (e w : Expr) (step : Red env e w)
      (closed : closedPair e w) : NatSafe env e w
  -- rule/guard.rs Rule::nat_safe (nat-safe-stuck)
  | nat_safe_stuck (head w : Expr) (neutral : Stuck env (.app head w) false)
      (closed : closedPair (.app head w) w) : NatSafe env (.app head w) w

end VLean.Core
