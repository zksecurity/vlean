/-
Canonical 24-bit natural literals and the completed addition bus used by the
natural reductions in rule/natural.rs. PowerSize and ShiftCount mirror the bounded
operand splits in rule/power.rs and rule/shift.rs. LiteralValid forbids a leading zero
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

-- Each optional premise is enabled by unequal circuit identifiers. A false
-- flag forces equality after decoding. A true flag requires the bus fact even
-- if distinct identifiers happen to represent equal terms.
structure ReadFlags where
  argument : Bool
  literal : Bool

def ReadFlags.present (f : ReadFlags) (fromLiteral : Bool) : Bool :=
  if fromLiteral then f.literal else f.argument

def ReadFlags.steps (f : ReadFlags) (red : Expr → Expr → Prop) (a lit w : Expr) : Prop :=
  ∀ fromLiteral : Bool, f.present fromLiteral = true → red (if fromLiteral then lit else a) w

def ReadFlags.skips (f : ReadFlags) (a lit w : Expr) : Prop :=
  ∀ fromLiteral : Bool, f.present fromLiteral = false → (if fromLiteral then lit else a) = w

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

end VLean.Core.Primitive
