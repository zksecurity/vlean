/- Environment observations and head tests shared by the recursive circuit rows. -/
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

-- The definition/theorem read uses the kind of this same slot.
def Environment.isDefOrThm (env : Environment) (c : Nat) : Bool :=
  match env.kind c with
  | .definition | .theoremSlot => true
  | _ => false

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

-- rule/guard.rs Rule::normal, projection head tests on the reduced subject.
def cheapProjHead (env : Environment) : Expr → Prop
  | .strLit _ => False
  | .const c _ => env.kind c ≠ .ctorSlot
  | _ => True

end VLean.Core

namespace VLean
open Core

-- rule/guard.rs Rule::primitive and Rule::subject_primitive. Zero means
-- unrecognized. Class 15 is Nat.succ; the other nonzero classes are binary.
def primitiveClass (env : Environment) : Expr → Nat
  | .app (.app (.const c []) _) _ =>
    if env.natOpClass c = 15 then 0 else env.natOpClass c
  | .app (.const c []) _ => if env.natOpClass c = 15 then 15 else 0
  | _ => 0

-- rule/guard.rs Rule::congruence_sides, in lookup order.
def congruenceSides (env : Environment) (natSafe : Expr → Expr → Prop)
    (normal : Expr → Nat → Prop) (a b aSafe bSafe : Expr) (strict : Bool) : Prop :=
  let ka := primitiveClass env a
  let kb := primitiveClass env b
  let offset := ka = 15 ∧ kb = 15
  let evaluates := (a.fvb = 0 ∧ b.fvb = 0) ∨ strict = true
  safePremise natSafe a aSafe (ka ≠ 0 ∧ ¬offset ∧ evaluates) ∧
  safePremise natSafe b bSafe (kb ≠ 0 ∧ ¬offset ∧ evaluates) ∧
  (ka = 0 → normal a 2) ∧
  (kb = 0 → normal b 2)

-- rule.rs Rule::delta_free inspects a slot only for a constant spine head.
def deltaFreeHead (env : Environment) : Expr → Prop
  | .const c _ => env.isDefOrThm c = false
  | _ => True

end VLean
