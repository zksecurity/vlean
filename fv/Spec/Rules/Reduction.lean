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

-- rule/guard.rs Rule::normal, projection head tests on the reduced subject.
def cheapProjHead (env : Environment) : Expr → Prop
  | .strLit _ => False
  | .const c _ => env.kind c ≠ .ctorSlot
  | _ => True

end VLean.Core
