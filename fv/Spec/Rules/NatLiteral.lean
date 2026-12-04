/-
Canonical 24-bit natural literals and the completed addition bus used by the
natural reductions in rule/natural.rs. LiteralValid forbids a leading zero
limb. Literal.words follows the byte count in literal.rs. Inspected at 389aed5b.
-/
import Spec.Rules.Term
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

end VLean.Core.Primitive
