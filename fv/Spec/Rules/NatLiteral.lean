/-
Canonical natural operands, rounded word counts, addition certificates, optional
operand reads, and bounds on exponentiation and shifts.
Rust: literal.rs literal_hash; rule/natural.rs Rule::complete_nat_sum and
Rule::natural_reduction; rule/power.rs Rule::power_reduction; rule/shift.rs Rule::shift_count.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Literal.canonical (the circuit's LiteralValid) excludes a leading zero limb. Operand
literals in Lean have unbounded size; the circuit bounds every literal's size.
The separate natCtorAddress and natOpClass observations agree on Nat.succ (class 15)
on validated circuit slots. Presence flags preserve reads between distinct identifiers
that decode to equal terms.
NatArithmetic contains the helper judgments. Reduction and Typing contain the
consuming primitive rules. The definitions here support soundness and add no catalog rows.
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
def literalWordCount (n : Nat) : Nat := (n.log2 / 8 + 1 + 7) / 8

def Literal.words (x : Literal) : Nat := literalWordCount (decode x.digits)

-- rule/natural.rs Rule::complete_nat_sum covers both inputs and the output with zero final carry.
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

-- rule/power.rs Rule::power_reduction: split the bounded word and exponent counts into
-- 12-bit halves before checking the size cap on their product.
def PowerSize (x : Literal) (lo hi : Nat) : Prop :=
  let wl := x.words % 4096
  let wh := x.words / 4096
  let kl := lo % 4096
  let kh := lo / 4096 + hi * 4096
  let cross := wl * kh + wh * kl
  let high := wh * kh
  x.words < 2 ^ 27 ∧ hi ≤ 1 ∧ cross ≤ 4096 ∧ high ≤ 1 ∧
    wl * kl + cross * 4096 + high * base ≤ base

-- rule/shift.rs Rule::shift_count: q has 28 bits and the carry is below 24. The
-- low word is ranged after subtracting the carry times the limb base.
def ShiftCount (q s lo hi : Nat) : Prop :=
  q < 2 ^ 28 ∧ ∃ carry < 24, lo < base ∧
    (q % base) * 24 + s = lo + carry * base ∧ hi = (q / base) * 24 + carry

end VLean.Core.Primitive
