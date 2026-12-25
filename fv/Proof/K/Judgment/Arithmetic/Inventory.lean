import Proof.K.Judgment.Stuck.Inventory
import Proof.K.Judgment.LiteralTyping.Rows

/-! The Red providers of the natural arithmetic groups of the exported K
circuit, in the order of `crates/vlean-circuit/src/groups.rs`. AIR 221 is
`group-natural-comparison`, AIR 222 is `group-natural-difference` and AIR
223 is `group-natural-product`. The polynomials and requests come from
`Rule::natural_constructor`, `Rule::natural_reduction` and
`Rule::complete_nat_sum` in `crates/vlean-circuit/src/rule/natural.rs`,
`Rule::power_reduction` in `rule/power.rs`, `Rule::shift_reduction` and
`Rule::shift_count` in `rule/shift.rs` and `Rule::literal_length` and
`Rule::product_digit` in `rule/product.rs`, with `Rule::premise`,
`Rule::optional`, `Rule::implicit_pin` and `Rule::literal_member` in
`crates/vlean-circuit/src/rule.rs` and `Spec::maximum`, `Spec::less_than`,
`Spec::is_zero` and `Spec::bits` in `crates/vlean-circuit/src/air.rs`.

A member lays its schema fields out after the selectors in alphabetical
order: an expression takes its identifier and eight fields, a slot its
identifier and twenty-three fields, and the rank its value, two limbs and
the two limbs of its predecessor. The lists below name only what the
proofs read. In particular they omit the LiteralValid requests on bus 94
and the AxiomSet request of `Rule::implicit_pin` on bus 34, for which the
Lean rules have no premise. `Implicit` lists those AxiomSet requests. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl
open LevelNorm (Member Split on eq need natural)
open Normal (record tagTests)
open Stuck (OptionalRed child boolPoly gated)
open LiteralTyping (pinned)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A constant without universe arguments at a pinned address
(`Rule::ex` with `CONST`, `Rule::la`, the Address request and the
ConstType premise): the expression record at `head`, the slot record at
`slot`, the five stored fields of the level array at `levels`, the first
parameter of the address, the type column and the rank column of the
premise. -/
structure Pinned where
  head : Nat
  slot : Nat
  levels : Nat
  pin : Nat
  ty : Nat
  rank : Nat
  deriving DecidableEq

def Pinned.zeros (p : Pinned) (sel : Nat) : List Swirl.Expr :=
  [eq sel (p.head + 1) (k 3), eq sel (p.head + 2) (c p.slot), on sel (c p.levels)]

def Pinned.array (p : Pinned) (sel : Nat) : Interaction :=
  need sel 6 (c (p.head + 3) :: (List.range' p.levels 5).map c)

def Pinned.address (p : Pinned) (sel : Nat) : Interaction :=
  need sel 28 (c p.slot :: pinned p.pin)

def Pinned.premise (p : Pinned) (sel : Nat) : Interaction :=
  need sel 24 [c p.slot, k 0, c p.ty, c p.rank]

def Pinned.reads (p : Pinned) (sel : Nat) : List Interaction :=
  [record sel 3 p.head 9, record sel 7 p.slot 24, p.array sel, p.address sel, p.premise sel]

def Pinned.split (p : Pinned) (sel parent : Nat) : Split := child (c sel) parent p.rank

/-- `Spec::maximum` of two counts: a bit at `bit`, its product with
`difference` in the next column, and the two limbs of `distance` after
that. The difference is the left count minus the right one, and the
distance is the right count minus the left one plus twice the product. -/
structure Maximum where
  bit : Nat
  difference : Swirl.Expr
  distance : Swirl.Expr
  deriving DecidableEq

def Maximum.zeros (m : Maximum) (sel : Nat) : List Swirl.Expr :=
  [boolPoly sel m.bit, on sel (c m.bit *ₑ m.difference -ₑ c (m.bit + 1))]

def Maximum.split (m : Maximum) (sel : Nat) : Split :=
  ⟨c sel, m.distance, m.bit + 2, m.bit + 3⟩

/-- `Spec::maximum` of the counts at `left` and `right` in the four columns
from `bit`. The expression builder orders the terms of a polynomial by
column. -/
def Maximum.pair (left right bit : Nat) : Maximum :=
  ⟨bit,
    if left < right then c left +ₑ c right *ₑ k (-1) else c right *ₑ k (-1) +ₑ c left,
    if left < right then c left *ₑ k (-1) +ₑ c right +ₑ c (bit + 1) *ₑ k 2
    else c right +ₑ c left *ₑ k (-1) +ₑ c (bit + 1) *ₑ k 2⟩

/-- `Spec::maximum` of an earlier maximum, the sum of the columns `right`
and `product`, and the count at `last`. -/
def Maximum.chain (right product last bit : Nat) : Maximum :=
  ⟨bit,
    if last < right then c last *ₑ k (-1) +ₑ c right +ₑ c product
    else c right +ₑ c last *ₑ k (-1) +ₑ c product,
    if last < right then
      c last +ₑ c right *ₑ k (-1) +ₑ c product *ₑ k (-1) +ₑ c (bit + 1) *ₑ k 2
    else c right *ₑ k (-1) +ₑ c last +ₑ c product *ₑ k (-1) +ₑ c (bit + 1) *ₑ k 2⟩

/-- The largest of three counts, as `Rule::complete_nat_sum` and the logic
rows compute the length of a helper request: `Spec::maximum` of the counts
at `left` and `right` in the four columns from `bit`, then of that maximum
and the count at `last` in the next four. -/
structure Largest where
  left : Nat
  right : Nat
  last : Nat
  bit : Nat
  deriving DecidableEq

def Largest.first (g : Largest) : Maximum := .pair g.left g.right g.bit

def Largest.second (g : Largest) : Maximum := .chain g.right (g.bit + 1) g.last (g.bit + 4)

def Largest.zeros (g : Largest) (sel : Nat) : List Swirl.Expr :=
  g.first.zeros sel ++ g.second.zeros sel

def Largest.splits (g : Largest) (sel : Nat) : List Split := [g.first.split sel, g.second.split sel]

def Largest.value (g : Largest) : Swirl.Expr := c g.last +ₑ c (g.bit + 5)

/-- `Rule::lt` of zero and the count at `col`: the predecessor of the count
has its two limbs at `low` and the next column. -/
def positiveCount (sel col low : Nat) : Split := ⟨c sel, k (-1) +ₑ c col, low, low + 1⟩

/-- `Spec::less_than` with a zero left operand, forced to hold: the flag at
`bit` equals one and equals the gate at `bit + 1` of the range check of
`value - 1`. -/
structure Positive where
  bit : Nat
  previous : Swirl.Expr
  deriving DecidableEq

def Positive.zeros (p : Positive) (sel : Nat) : List Swirl.Expr :=
  [eq sel p.bit (c (p.bit + 1)), eq sel p.bit (k 1)]

def Positive.split (p : Positive) (sel : Nat) : Split :=
  ⟨c sel *ₑ c (p.bit + 1), p.previous, p.bit + 2, p.bit + 3⟩

/-- `Rule::le` of a column and a constant, and `Rule::lt` as `Rule::le` of
the predecessor of the constant: the difference has its two limbs at `low`
and the next column. -/
def atMost (sel col : Nat) (bound : F) (low : Nat) : Split :=
  ⟨c sel, k bound +ₑ c col *ₑ k (-1), low, low + 1⟩

/-- `Rule::product_digit` at index zero or one under the gate of the row:
the limb of the literal at `id` with the count at `count`, in the column
`value`. `Spec::less_than` of the index and the count takes the columns
`bit` to `bit + 5`, the flag and its copy under the gate first, and the
gate of the NatDigit request is the column `bit + 6`. Without the request
the limb is zero. -/
structure Digit where
  id : Nat
  count : Nat
  second : Bool
  value : Nat
  bit : Nat
  deriving DecidableEq

def Digit.index (g : Digit) : F := if g.second then 1 else 0

def Digit.zeros (g : Digit) (sel : Nat) : List Swirl.Expr :=
  [boolPoly sel g.bit, eq sel g.bit (c (g.bit + 1)), eq sel g.bit (c (g.bit + 6)),
    (c sel *ₑ (k 1 +ₑ c (g.bit + 6) *ₑ k (-1))) *ₑ c g.value]

def Digit.request (g : Digit) (sel : Nat) : Interaction :=
  gated sel (c (g.bit + 6)) 95 [c g.id, k g.index, c g.value]

def Digit.splits (g : Digit) (sel : Nat) : List Split :=
  [⟨c sel *ₑ c (g.bit + 1), (if g.second then k (-2) else k (-1)) +ₑ c g.count,
      g.bit + 2, g.bit + 3⟩,
    ⟨c sel *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)),
      if g.second then k 1 +ₑ c g.count *ₑ k (-1) else c g.count *ₑ k (-1),
      g.bit + 4, g.bit + 5⟩]

/-- The packed value of the `n + 1` bit columns from `start`, as
`Spec::bits` and `pack` write it: the first bit, and each later bit scaled
by its power of two. -/
def pack (start : Nat) : Nat → Swirl.Expr
  | 0 => c start
  | n + 1 => pack start n +ₑ c (start + n + 1) *ₑ k (ofNat (2 ^ (n + 1)))

/-- `pack` after a term of an earlier column. -/
def packAfter (head : Swirl.Expr) (start : Nat) : Nat → Swirl.Expr
  | 0 => head +ₑ c start
  | n + 1 => packAfter head start n +ₑ c (start + n + 1) *ₑ k (ofNat (2 ^ (n + 1)))

/-- `Spec::bits`: the `last + 1` bit columns from `start` pack to the
column `value`. -/
structure Bits where
  value : Nat
  start : Nat
  last : Nat
  deriving DecidableEq

def Bits.zeros (b : Bits) (sel : Nat) : List Swirl.Expr :=
  eq sel b.value (pack b.start b.last) ::
    (List.range (b.last + 1)).map fun i => boolPoly sel (b.start + i)

/-- The `n + 1` bit columns from `start` after `head`: the bit of weight
`2 ^ i` is scaled by `unit * 2 ^ i`. -/
def scaledAfter (head : Swirl.Expr) (start : Nat) (unit : F) : Nat → Swirl.Expr
  | 0 => head +ₑ c start *ₑ k unit
  | n + 1 => scaledAfter head start unit n +ₑ c (start + n + 1) *ₑ k (unit * ofNat (2 ^ (n + 1)))

/-- `Rule::shift_count`: the 28 bit columns from `bits` of the word count
in the column `q`, the natural carry, and the bit count in the column `s`,
or zero without a column. The six limb columns after the bits range check
the carry below 24, the low word, and the low word below the base. -/
structure Count where
  q : Nat
  bits : Nat
  carry : Nat
  s : Option Nat
  deriving DecidableEq

def Count.lowHead (g : Count) : Swirl.Expr :=
  match g.s with
  | none => c g.carry *ₑ k (-16777216)
  | some s => c g.carry *ₑ k (-16777216) +ₑ c s

def Count.spareHead (g : Count) : Swirl.Expr :=
  match g.s with
  | none => k 16777215 +ₑ c g.carry *ₑ k 16777216
  | some s => k 16777215 +ₑ c g.carry *ₑ k 16777216 +ₑ c s *ₑ k (-1)

/-- The low word of `24 * q + s`: 24 times the low 24 bits of `q`, plus
`s`, minus the carry times the base. -/
def Count.low (g : Count) : Swirl.Expr := scaledAfter g.lowHead g.bits 24 23

/-- The high word of `24 * q + s`: 24 times the high four bits of `q`,
plus the carry. -/
def Count.high (g : Count) : Swirl.Expr := scaledAfter (c g.carry) (g.bits + 24) 24 3

def Count.zeros (g : Count) (sel : Nat) : List Swirl.Expr := (⟨g.q, g.bits, 27⟩ : Bits).zeros sel

def Count.splits (g : Count) (sel : Nat) : List Split :=
  [natural sel g.carry, atMost sel g.carry 23 (g.bits + 28),
    ⟨c sel, g.low, g.bits + 30, g.bits + 31⟩,
    ⟨c sel, scaledAfter g.spareHead g.bits (-24) 23, g.bits + 32, g.bits + 33⟩]

/-- `Spec::less_than`: the flag column `bit` and its copy select the range
check of `strict`, the right value minus the left value minus one, or of
`weak`, the left value minus the right value. -/
structure Less where
  bit : Nat
  strict : Swirl.Expr
  weak : Swirl.Expr

def Less.zeros (g : Less) (sel : Nat) : List Swirl.Expr :=
  [boolPoly sel g.bit, eq sel g.bit (c (g.bit + 1))]

def Less.splits (g : Less) (sel : Nat) : List Split :=
  [⟨c sel *ₑ c (g.bit + 1), g.strict, g.bit + 2, g.bit + 3⟩,
    ⟨c sel *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)), g.weak, g.bit + 4, g.bit + 5⟩]

/-- The columns of `Rule::natural_reduction`: the literals `A` and `B`, the
arguments and their reducts, the slot of the operator, the subject
`e = f b`, the result, `f = op a`, the operator, its type, the rank and
the first parameter of the operator's address. The five fields of the
level array, the rank of the ConstType premise and the four optional
reductions follow the rank and its four limbs. -/
structure Binary where
  sel : Nat
  litA : Nat
  litB : Nat
  a : Nat
  aw : Nat
  b : Nat
  bw : Nat
  slot : Nat
  e : Nat
  out : Nat
  f : Nat
  op : Nat
  ty : Nat
  rank : Nat
  pin : Nat
  deriving DecidableEq

def Binary.operator (h : Binary) : Pinned :=
  ⟨h.op, h.slot, h.rank + 5, h.pin, h.ty, h.rank + 10⟩

def Binary.redA (h : Binary) : OptionalRed := ⟨h.a, h.aw, h.rank + 13, h.rank + 16, true⟩
def Binary.redLitA (h : Binary) : OptionalRed := ⟨h.litA, h.aw, h.rank + 19, h.rank + 22, true⟩
def Binary.redB (h : Binary) : OptionalRed := ⟨h.b, h.bw, h.rank + 25, h.rank + 28, true⟩
def Binary.redLitB (h : Binary) : OptionalRed := ⟨h.litB, h.bw, h.rank + 31, h.rank + 34, true⟩

def Binary.sites (h : Binary) : List OptionalRed := [h.redA, h.redLitA, h.redB, h.redLitB]

def Binary.zeros (h : Binary) : List Swirl.Expr :=
  [eq h.sel (h.e + 1) (k 4), eq h.sel (h.e + 2) (c h.f), eq h.sel (h.e + 3) (c h.b),
    eq h.sel (h.f + 1) (k 4), eq h.sel (h.f + 2) (c h.op), eq h.sel (h.f + 3) (c h.a),
    eq h.sel (h.litA + 1) (k 9), eq h.sel (h.litB + 1) (k 9),
    on h.sel (c (h.e + 5)), on h.sel (c (h.out + 5))] ++
  h.operator.zeros h.sel ++ h.sites.flatMap (·.zeros h.sel)

def Binary.reads (h : Binary) : List Interaction :=
  [record h.sel 3 h.e 9, record h.sel 3 h.out 9, record h.sel 3 h.f 9,
    record h.sel 3 h.litA 9, record h.sel 3 h.litB 9] ++
  h.operator.reads h.sel ++ h.sites.map (·.request h.sel)

def Binary.splits (h : Binary) : List Split :=
  [natural h.sel h.rank, h.operator.split h.sel h.rank] ++ h.sites.map (·.split h.sel h.rank)

/-- A member of a group built on the binary header. -/
def Binary.member (h : Binary) (air mult : Nat) (zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split) : Member where
  air := air
  selector := h.sel
  mult := mult
  bus := 20
  message := [c h.e, c h.out, c h.rank]
  zeros := h.zeros ++ zeros
  reads := h.reads ++ reads
  splits := h.splits ++ splits

@[simp] theorem Binary.member_selector (h : Binary) (air mult : Nat) (zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split) :
    (h.member air mult zeros reads splits).selector = h.sel := rfl

/-- The fifteen fields of the two comparison members of AIR 221. -/
def bleHeader (sel : Nat) : Binary :=
  ⟨sel, 5, 14, 23, 32, 41, 50, 59, 83, 92, 101, 119, 161, 170, 976⟩

/-- The Boolean result of a comparison: the constant at the pinned address
of `Bool.true` (624) or `Bool.false` (656). -/
def bleResult (pin : Nat) : Pinned := ⟨92, 128, 207, pin, 152, 222⟩

/-- `red-nat-ble-true`. Fields A 5, B 14, a 23, a_whnf 32, b 41, b_whnf 50,
c 59, e 83, e_prime 92, f 101, gap 110, op 119, result_slot 128,
result_type 152, t 161 and rank 170. `A + gap = B` at the maximum of the
three counts. -/
def bleTrue : Member :=
  (bleHeader 0).member 221 235
    ([eq 0 111 (k 9)] ++ (bleResult 624).zeros 0 ++ (Largest.mk 7 112 16 225).zeros 0)
    ([record 0 3 110 9, need 0 96 [c 5, c 110, c 14, (Largest.mk 7 112 16 225).value, k 0]] ++
      (bleResult 624).reads 0)
    ((bleResult 624).split 0 170 :: (Largest.mk 7 112 16 225).splits 0)

/-- `red-nat-ble-false`, with the fields of `bleTrue`. The gap is not
empty and `B + gap = A` at the maximum of the three counts. -/
def bleFalse : Member :=
  (bleHeader 1).member 221 236
    ([eq 1 111 (k 9)] ++ (bleResult 656).zeros 1 ++ (Largest.mk 16 112 7 227).zeros 1)
    ([record 1 3 110 9, need 1 96 [c 14, c 110, c 5, (Largest.mk 16 112 7 227).value, k 0]] ++
      (bleResult 656).reads 1)
    ((bleResult 656).split 1 170 :: positiveCount 1 112 225 :: (Largest.mk 16 112 7 227).splits 1)

/-- The constant of `red-nat-zero`: `Nat.zero` at parameter 560. -/
def zeroHead : Pinned := ⟨38, 5, 61, 560, 47, 76⟩

/-- `red-nat-zero`. Fields c 5, e 29, e_prime 38, t 47 and rank 56. The
literal has no limbs and the result is the constant itself. -/
def zero : Member where
  air := 221
  selector := 2
  mult := 237
  bus := 20
  message := [c 29, c 38, c 56]
  zeros := [eq 2 30 (k 9), on 2 (c 31), on 2 (c 34), on 2 (c 43)] ++ zeroHead.zeros 2
  reads := record 2 3 29 9 :: zeroHead.reads 2
  splits := [natural 2 56, zeroHead.split 2 56]

/-- The head of `red-nat-succ`: `Nat.succ` at parameter 592. -/
def succHead : Pinned := ⟨47, 5, 98, 592, 74, 113⟩

def succMaximum : Maximum := .pair 67 31 88

def succPositive : Positive := ⟨92, k (-1) +ₑ c 31 +ₑ c 89⟩

/-- `red-nat-succ`. Fields c 5, e 29, e_prime 38, head 47, one 56, pred 65,
t 74 and rank 83. The literal is bounded, `pred + one` is the literal at
the maximum of their counts, and the result is `head pred`. -/
def succ : Member where
  air := 221
  selector := 3
  mult := 238
  bus := 20
  message := [c 29, c 38, c 83]
  zeros := [eq 3 30 (k 9), eq 3 39 (k 4), eq 3 40 (c 47), eq 3 41 (c 65), eq 3 66 (k 9),
    eq 3 57 (k 9), eq 3 58 (k 1), on 3 (c 34), on 3 (c 43)] ++
    succMaximum.zeros 3 ++ succPositive.zeros 3 ++ succHead.zeros 3
  reads := [record 3 3 29 9, record 3 3 38 9, record 3 3 56 9, record 3 3 65 9,
    need 3 102 [c 29], need 3 95 [c 56, k 0, k 1],
    need 3 96 [c 65, c 56, c 29, c 31 +ₑ c 89, k 0]] ++ succHead.reads 3
  splits := [natural 3 83, succMaximum.split 3, succPositive.split 3, succHead.split 3 83]

/-- The head of `red-nat-succ-lit`: `Nat.succ` at parameter 592. -/
def succLitHead : Pinned := ⟨65, 23, 152, 592, 116, 157⟩

def succLitMaximum : Maximum := .pair 109 58 142

def succLitPositive : Positive := ⟨146, k (-1) +ₑ c 58 +ₑ c 143⟩

def succLitArgument : OptionalRed := ⟨5, 14, 130, 133, true⟩
def succLitLiteral : OptionalRed := ⟨107, 14, 136, 139, false⟩

/-- `red-nat-succ-lit`. Fields a 5, a_whnf 14, c 23, e 47, e_prime 56,
head 65, nat_zero 74, one 98, pred 107, t 116 and rank 125. The subject
is `head a`, the argument and `pred` have a common reduct, and
`pred + one` is the bounded result. The row also reads the declaration of
`Nat.zero` at parameter 560 through the type field of its own slot. -/
def succLit : Member where
  air := 221
  selector := 4
  mult := 239
  bus := 20
  message := [c 47, c 56, c 125]
  zeros := [eq 4 57 (k 9), eq 4 48 (k 4), eq 4 49 (c 65), eq 4 50 (c 5), eq 4 108 (k 9),
    eq 4 99 (k 9), eq 4 100 (k 1), on 4 (c 52), on 4 (c 61)] ++
    succLitArgument.zeros 4 ++ succLitLiteral.zeros 4 ++
    succLitMaximum.zeros 4 ++ succLitPositive.zeros 4 ++ succLitHead.zeros 4
  reads := [record 4 3 47 9, record 4 3 56 9, record 4 3 98 9, record 4 3 107 9,
    need 4 102 [c 56], need 4 95 [c 98, k 0, k 1],
    need 4 96 [c 107, c 98, c 56, c 58 +ₑ c 143, k 0],
    succLitArgument.request 4, succLitLiteral.request 4,
    record 4 7 74 24, need 4 28 (c 74 :: pinned 560), need 4 24 [c 74, k 0, c 77, c 170]] ++
    succLitHead.reads 4
  splits := [natural 4 125, succLitArgument.split 4 125, succLitLiteral.split 4 125,
    succLitMaximum.split 4, succLitPositive.split 4, succLitHead.split 4 125,
    child (c 4) 125 170]

/-- The five Red providers of AIR 221. -/
def comparison : List Member := [bleTrue, bleFalse, zero, succ, succLit]

/-- The header of a member of AIR 222, whose first fields are A 12, B 21,
a 30, a_whnf 39, b 48, b_whnf 57 and c 66. -/
def differenceHeader (sel e out f op ty rank pin : Nat) : Binary :=
  ⟨sel, 12, 21, 30, 39, 48, 57, 66, e, out, f, op, ty, rank, pin⟩

/-- The members of AIR 222 with the fields e 90, e_prime 99, f 108, op 117,
t 126 and rank 135 after the shared ones. -/
def plainHeader (sel pin : Nat) : Binary := differenceHeader sel 90 99 108 117 126 135 pin

/-- `red-nat-sub`: the result is bounded and `B + e_prime = A` at the
maximum of the three counts. -/
def sub : Member :=
  (plainHeader 0 1040).member 222 262
    (eq 0 100 (k 9) :: (Largest.mk 23 101 14 172).zeros 0)
    [need 0 102 [c 99], need 0 96 [c 21, c 99, c 12, (Largest.mk 23 101 14 172).value, k 0]]
    ((Largest.mk 23 101 14 172).splits 0)

/-- `red-nat-sub-trunc`. Fields e 90, e_prime 99, f 108, gap 117, op 126,
t 135 and rank 144. The result has no limbs, the gap is not empty and
`A + gap = B` at the maximum of the three counts. -/
def subTrunc : Member :=
  (differenceHeader 1 90 99 108 126 135 144 1040).member 222 263
    ([eq 1 100 (k 9), on 1 (c 101), eq 1 118 (k 9)] ++ (Largest.mk 14 119 23 183).zeros 1)
    [record 1 3 117 9, need 1 102 [c 99],
      need 1 96 [c 12, c 117, c 21, (Largest.mk 14 119 23 183).value, k 0]]
    (positiveCount 1 119 181 :: (Largest.mk 14 119 23 183).splits 1)

/-- The Boolean result of `red-nat-beq-true`. -/
def beqTrueResult : Pinned := ⟨99, 126, 205, 624, 150, 220⟩

/-- `red-nat-beq-true`. Fields e 90, e_prime 99, f 108, op 117,
result_slot 126, result_type 150, t 159 and rank 168. The two literals
have one identifier. -/
def beqTrue : Member :=
  (differenceHeader 2 90 99 108 117 159 168 1008).member 222 264
    (eq 2 12 (c 21) :: beqTrueResult.zeros 2) (beqTrueResult.reads 2) [beqTrueResult.split 2 168]

/-- The Boolean result of `red-nat-beq-less` and `red-nat-beq-greater`. -/
def beqFalseResult : Pinned := ⟨99, 135, 214, 656, 159, 229⟩

/-- The fields of `red-nat-beq-less` and `red-nat-beq-greater`: e 90,
e_prime 99, f 108, gap 117, op 126, result_slot 135, result_type 159,
t 168 and rank 177. -/
def beqFalseHeader (sel : Nat) : Binary := differenceHeader sel 90 99 108 126 168 177 1008

/-- `red-nat-beq-less`: the gap is not empty and `A + gap = B` at the
maximum of the three counts. -/
def beqLess : Member :=
  (beqFalseHeader 3).member 222 265
    (eq 3 118 (k 9) :: beqFalseResult.zeros 3 ++ (Largest.mk 14 119 23 234).zeros 3)
    ([record 3 3 117 9, need 3 96 [c 12, c 117, c 21, (Largest.mk 14 119 23 234).value, k 0]] ++
      beqFalseResult.reads 3)
    (beqFalseResult.split 3 177 :: positiveCount 3 119 232 :: (Largest.mk 14 119 23 234).splits 3)

/-- `red-nat-beq-greater`: the gap is not empty and `B + gap = A` at the
maximum of the three counts. -/
def beqGreater : Member :=
  (beqFalseHeader 11).member 222 273
    (eq 11 118 (k 9) :: beqFalseResult.zeros 11 ++ (Largest.mk 23 119 14 234).zeros 11)
    ([record 11 3 117 9, need 11 96 [c 21, c 117, c 12, (Largest.mk 23 119 14 234).value, k 0]] ++
      beqFalseResult.reads 11)
    (beqFalseResult.split 11 177 :: positiveCount 11 119 232 ::
      (Largest.mk 23 119 14 234).splits 11)

/-- `red-nat-shift-left-zero`: the literal of the first operand and the
bounded result have no limbs. -/
def shiftLeftZero : Member :=
  (plainHeader 6 1328).member 222 268 [eq 6 100 (k 9), on 6 (c 14), on 6 (c 101)]
    [need 6 102 [c 99]] []

/-- `red-nat-land`, `red-nat-lor` and `red-nat-xor`: the NatLogic request
of the given kind covers the largest of the three counts, and the result
is bounded. -/
def logical (sel pin mult : Nat) (kind : F) : Member :=
  (plainHeader sel pin).member 222 mult
    (eq sel 100 (k 9) :: (Largest.mk 14 23 101 172).zeros sel)
    [need sel 102 [c 99], need sel 98 [c 12, c 21, c 99, k kind, (Largest.mk 14 23 101 172).value]]
    ((Largest.mk 14 23 101 172).splits sel)

def land : Member := logical 8 1232 270 0
def lor : Member := logical 9 1264 271 1
def xor : Member := logical 10 1296 272 2

/-- The shift count, the two limbs of the second operand and the bit tests
of `red-nat-shift-left`. -/
def shiftLeftCount : Count := ⟨135, 208, 90, some 138⟩
def shiftLeftLow : Digit := ⟨21, 23, false, 123, 190⟩
def shiftLeftHigh : Digit := ⟨21, 23, true, 120, 197⟩
def shiftLeftMid : Less := ⟨246, k (-8) +ₑ c 138, k 7 +ₑ c 138 *ₑ k (-1)⟩
def shiftLeftTop : Less := ⟨252, k (-16) +ₑ c 138, k 15 +ₑ c 138 *ₑ k (-1)⟩

/-- `red-nat-shift-left` (`Rule::shift_reduction`). Fields carry 90, e 93,
e_prime 102, f 111, hi 120, lo 123, op 126, q 135, s 138, t 141, words 150
and rank 153. The second operand has at most two limbs, which are the two
words of `24 * q + s` with `s` below 24. The word count of the first
operand is at most the base, `q` is below `2 ^ 26`, and the size cap bounds
the bytes of the result. The result has at most `na + q + 1` limbs, and
the NatShift request covers them. -/
def shiftLeft : Member :=
  (differenceHeader 4 93 102 111 126 141 153 1328).member 222 266
    (eq 4 103 (k 9) :: eq 4 123 shiftLeftCount.low :: eq 4 120 shiftLeftCount.high ::
      shiftLeftLow.zeros 4 ++ shiftLeftHigh.zeros 4 ++ shiftLeftCount.zeros 4 ++
      shiftLeftMid.zeros 4 ++ shiftLeftTop.zeros 4)
    [need 4 102 [c 102], need 4 101 [c 12, c 150],
      need 4 99 [c 12, c 102, c 135, c 138, k 0, k 1 +ₑ c 14 +ₑ c 135],
      shiftLeftLow.request 4, shiftLeftHigh.request 4]
    ([natural 4 135, natural 4 138, natural 4 150, atMost 4 23 2 204, atMost 4 138 23 206,
      atMost 4 150 16777216 242, atMost 4 135 67108863 244,
      ⟨c 4, k 134217727 +ₑ c 135 *ₑ k (-3) +ₑ c 150 *ₑ k (-8) +ₑ c 246 *ₑ k (-1) +ₑ
        c 252 *ₑ k (-1), 258, 259⟩,
      ⟨c 4, k 1 +ₑ c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135, 260, 261⟩] ++
      shiftLeftLow.splits 4 ++ shiftLeftHigh.splits 4 ++ shiftLeftCount.splits 4 ++
      shiftLeftMid.splits 4 ++ shiftLeftTop.splits 4)

/-- The shift count and the two limbs of the second operand of
`red-nat-shift-right`. -/
def shiftRightCount : Count := ⟨135, 205, 90, some 138⟩
def shiftRightLow : Digit := ⟨21, 23, false, 123, 187⟩
def shiftRightHigh : Digit := ⟨21, 23, true, 120, 194⟩

/-- `red-nat-shift-right` (`Rule::shift_reduction`). Fields carry 90, e 93,
e_prime 102, f 111, hi 120, lo 123, op 126, q 135, s 138, t 141 and
rank 150. The second operand has at most two limbs, which are the two
words of `24 * q + s` with `s` below 24. `q` is below the number of limbs
`na` of the first operand, the result has at most `na - q` limbs, and the
NatShift request covers them. -/
def shiftRight : Member :=
  (differenceHeader 5 93 102 111 126 141 150 1360).member 222 267
    (eq 5 103 (k 9) :: eq 5 123 shiftRightCount.low :: eq 5 120 shiftRightCount.high ::
      shiftRightLow.zeros 5 ++ shiftRightHigh.zeros 5 ++ shiftRightCount.zeros 5)
    [need 5 102 [c 102], need 5 99 [c 12, c 102, c 135, c 138, k 1, c 14 +ₑ c 135 *ₑ k (-1)],
      shiftRightLow.request 5, shiftRightHigh.request 5]
    ([natural 5 135, natural 5 138, atMost 5 23 2 201, atMost 5 138 23 203,
      ⟨c 5, k (-1) +ₑ c 14 +ₑ c 135 *ₑ k (-1), 239, 240⟩,
      ⟨c 5, c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135 *ₑ k (-1), 241, 242⟩] ++
      shiftRightLow.splits 5 ++ shiftRightHigh.splits 5 ++ shiftRightCount.splits 5)

/-- The shift count of the limbs of the first operand, the two limbs of the
second operand and the test for fewer than three limbs of
`red-nat-shift-right-zero`. -/
def shiftRightZeroCount : Count := ⟨14, 195, 90, none⟩
def shiftRightZeroLow : Digit := ⟨21, 23, false, 123, 181⟩
def shiftRightZeroHigh : Digit := ⟨21, 23, true, 120, 188⟩
def shiftRightZeroShort : Less := ⟨229, k 2 +ₑ c 23 *ₑ k (-1), k (-3) +ₑ c 23⟩

/-- The high word of the count minus the high limb of the second operand. -/
def shiftRightZeroGap : Swirl.Expr := scaledAfter (c 90 +ₑ c 120 *ₑ k (-1)) 219 24 3

/-- The high limb of the second operand is at least the high word of the
count when the second operand has fewer than three limbs. -/
def shiftRightZeroAbove : Split :=
  ⟨c 7 *ₑ c 235, scaledAfter (c 90 *ₑ k (-1) +ₑ c 120) 219 (-24) 3, 236, 237⟩

/-- The low limb of the second operand is at least the low word of the
count when the high limb is the high word. -/
def shiftRightZeroBeyond : Split :=
  ⟨c 7 *ₑ c 240, scaledAfter (c 90 *ₑ k 16777216 +ₑ c 123) 195 (-24) 23, 241, 242⟩

/-- `red-nat-shift-right-zero` (`Rule::shift_reduction`). Fields carry 90,
e 93, e_prime 102, f 111, hi 120, lo 123, op 126, t 135 and rank 144. The
result is the literal zero. The two words of 24 times the number of limbs
of the first operand are compared with the two limbs of the second operand
when it has fewer than three limbs: column 235 is that test, column 238
states that the high words agree, and column 240 is both. Columns 274 and
275 hold the products of the equality test. -/
def shiftRightZero : Member :=
  (differenceHeader 7 93 102 111 126 135 144 1360).member 222 269
    (eq 7 103 (k 9) :: on 7 (c 104) :: eq 7 229 (c 235) :: (c 7 *ₑ c 235) *ₑ c 274 ::
      (c 7 *ₑ c 235) *ₑ (c 275 -ₑ (k 1 +ₑ c 238 *ₑ k (-1))) ::
      on 7 (shiftRightZeroGap *ₑ c 238 -ₑ c 274) :: on 7 (shiftRightZeroGap *ₑ c 239 -ₑ c 275) ::
      on 7 (c 235 *ₑ c 238 -ₑ c 240) ::
      shiftRightZeroLow.zeros 7 ++ shiftRightZeroHigh.zeros 7 ++ shiftRightZeroCount.zeros 7 ++
      shiftRightZeroShort.zeros 7)
    [need 7 102 [c 102], shiftRightZeroLow.request 7, shiftRightZeroHigh.request 7]
    (shiftRightZeroAbove :: shiftRightZeroBeyond ::
      shiftRightZeroLow.splits 7 ++ shiftRightZeroHigh.splits 7 ++ shiftRightZeroCount.splits 7 ++
      shiftRightZeroShort.splits 7)

/-- The Red providers of AIR 222. -/
def difference : List Member :=
  [sub, subTrunc, beqTrue, beqLess, beqGreater, shiftLeft, shiftRight, shiftLeftZero,
    shiftRightZero, land, lor, xor]

/-- The header of a member of AIR 223, whose first fields are A 18, B 27,
a 36, a_whnf 45, b 54, b_whnf 63 and c 72. -/
def productHeader (sel e out f op ty rank pin : Nat) : Binary :=
  ⟨sel, 18, 27, 36, 45, 54, 63, 72, e, out, f, op, ty, rank, pin⟩

/-- The members of AIR 223 with the fields e 96, e_prime 105, f 114, op 123,
t 132 and rank 141 after the shared ones. -/
def shortHeader (sel pin : Nat) : Binary := productHeader sel 96 105 114 123 132 141 pin

/-- `red-nat-mul`: the result is bounded and the NatProduct request relates
the two literals to it. The row does not constrain the kind of its
result. -/
def mul : Member :=
  (shortHeader 6 1072).member 223 274 [] [need 6 102 [c 105], need 6 97 [c 18, c 27, c 105]] []

/-- `red-nat-div-zero`: the literal of the second operand and the bounded
result have no limbs. -/
def divZero : Member :=
  (shortHeader 16 1104).member 223 284 [on 16 (c 29), eq 16 106 (k 9), on 16 (c 107)]
    [need 16 102 [c 105]] []

/-- `red-nat-mod-zero`: the literal of the second operand has no limbs and
the bounded result has the identifier of the first literal. -/
def modZero : Member :=
  (shortHeader 17 1136).member 223 285 [on 17 (c 29), eq 17 105 (c 18)] [need 17 102 [c 105]] []

/-- The header of `red-nat-div` and `red-nat-mod`. Fields e 96, e_prime 105,
f 114, gap 123, op 132, product 141, q 150, rem 159, t 168 and rank 177. -/
def divisionHeader (sel pin : Nat) : Binary := productHeader sel 96 105 114 132 168 177 pin

/-- The division certificate of `red-nat-div` and `red-nat-mod`: the gap,
the product and the remainder are literals, the gap is not empty, `B * q`
is the product, `product + rem = A` and `rem + gap = B`, each sum at the
maximum of its three counts. The row does not constrain the kind of `q`. -/
def divisionZeros (sel : Nat) : List Swirl.Expr :=
  [eq sel 124 (k 9), eq sel 142 (k 9), eq sel 160 (k 9)] ++
    (Largest.mk 143 161 20 216).zeros sel ++ (Largest.mk 161 125 29 224).zeros sel

def divisionReads (sel : Nat) : List Interaction :=
  [record sel 3 123 9, record sel 3 141 9, record sel 3 159 9, need sel 97 [c 27, c 150, c 141],
    need sel 96 [c 141, c 159, c 18, (Largest.mk 143 161 20 216).value, k 0],
    need sel 96 [c 159, c 123, c 27, (Largest.mk 161 125 29 224).value, k 0]]

def divisionSplits (sel : Nat) : List Split :=
  positiveCount sel 125 214 :: (Largest.mk 143 161 20 216).splits sel ++
    (Largest.mk 161 125 29 224).splits sel

/-- `red-nat-div` and `red-nat-mod`: the bounded result has the identifier
at `result`, which is `q` or `rem`. -/
def division (sel pin mult result : Nat) : Member :=
  (divisionHeader sel pin).member 223 mult (eq sel 105 (c result) :: divisionZeros sel)
    (need sel 102 [c 105] :: divisionReads sel) (divisionSplits sel)

def div : Member := division 14 1104 282 150
def mod : Member := division 15 1136 283 159

/-- The header of `red-nat-gcd-left` and `red-nat-gcd-right`. Fields e 96,
e_prime 105, f 114, op 123, t 132, u 141, ua 150, v 159, vb 168, x 177,
y 186 and rank 195. -/
def gcdHeader (sel : Nat) : Binary := productHeader sel 96 105 114 123 132 195 1168

/-- The four NatProduct requests of a gcd row: `e_prime * x = A`,
`e_prime * y = B`, `u * A = ua` and `v * B = vb`. The row does not
constrain the kinds of `x`, `y`, `u` and `v`. -/
def gcdProducts (sel : Nat) : List Interaction :=
  [need sel 97 [c 105, c 177, c 18], need sel 97 [c 105, c 186, c 27],
    need sel 97 [c 141, c 18, c 150], need sel 97 [c 159, c 27, c 168]]

/-- `red-nat-gcd-left`: the bounded result divides both literals and
`vb + e_prime = ua` at the maximum of the three counts. -/
def gcdLeft : Member :=
  (gcdHeader 12).member 223 280
    ([eq 12 106 (k 9), eq 12 151 (k 9), eq 12 169 (k 9)] ++ (Largest.mk 170 107 152 232).zeros 12)
    ([record 12 3 150 9, record 12 3 168 9, need 12 102 [c 105],
      need 12 96 [c 168, c 105, c 150, (Largest.mk 170 107 152 232).value, k 0]] ++ gcdProducts 12)
    ((Largest.mk 170 107 152 232).splits 12)

/-- `red-nat-gcd-right`: the bounded result divides both literals and
`ua + e_prime = vb` at the maximum of the three counts. -/
def gcdRight : Member :=
  (gcdHeader 13).member 223 281
    ([eq 13 106 (k 9), eq 13 151 (k 9), eq 13 169 (k 9)] ++ (Largest.mk 152 107 170 232).zeros 13)
    ([record 13 3 150 9, record 13 3 168 9, need 13 102 [c 105],
      need 13 96 [c 150, c 105, c 168, (Largest.mk 152 107 170 232).value, k 0]] ++ gcdProducts 13)
    ((Largest.mk 152 107 170 232).splits 13)

/-- The high limb of the exponent of `red-nat-pow-base`. -/
def powBaseHigh : Digit := ⟨27, 29, true, 126, 196⟩

/-- The low limb of the base of `red-nat-pow-base`. -/
def powBaseLow : Digit := ⟨18, 20, false, 96, 207⟩

/-- `red-nat-pow-base` (`Rule::power_reduction`). Fields da 96, e 99,
e_prime 108, f 117, hi 126, lo 129, op 132, t 141 and rank 150. The
exponent has at most two limbs and its high limb is below 256. The base
has at most one limb, which is at most one. Column 218 is the zero test of
the count of the exponent: there the bounded result is the literal with
the single limb one, and otherwise it has the identifier of the base. -/
def powBase : Member :=
  (productHeader 11 99 108 117 132 141 150 1200).member 223 279
    (eq 11 109 (k 9) :: powBaseHigh.zeros 11 ++ powBaseLow.zeros 11 ++ tagTests 11 (c 29) 216 217 ++
      [eq 11 216 (c 218), (c 11 *ₑ c 218) *ₑ (c 110 -ₑ k 1),
        (c 11 *ₑ (k 1 +ₑ c 218 *ₑ k (-1))) *ₑ (c 108 -ₑ c 18)])
    [need 11 102 [c 108], powBaseHigh.request 11, powBaseLow.request 11,
      gated 11 (c 218) 95 [c 108, k 0, k 1]]
    ([atMost 11 29 2 187, atMost 11 126 255 203, atMost 11 20 1 205, atMost 11 96 1 214] ++
      powBaseHigh.splits 11 ++ powBaseLow.splits 11)

/-- The low and the high limb of the exponent of `red-nat-pow`. -/
def powLow : Digit := ⟨27, 29, false, 126, 189⟩
def powHigh : Digit := ⟨27, 29, true, 123, 196⟩

/-- The 27 bits of the word count of the base and the 24 bits of the low
limb of the exponent in `red-nat-pow`. -/
def powWordBits : Bits := ⟨147, 207, 26⟩
def powLowBits : Bits := ⟨126, 234, 23⟩

/-- The high twelve bits of the low limb of the exponent, after 4096 times
its high limb. -/
def powHighPart : Swirl.Expr := packAfter (c 123 *ₑ k 4096) 246 11

/-- The sum of the two cross products of `red-nat-pow` is at most 4096. -/
def powCross : Split := ⟨c 10, k 4096 +ₑ c 259 *ₑ k (-1) +ₑ c 260 *ₑ k (-1), 262, 263⟩

/-- The product of the word count and the exponent of `red-nat-pow` is at
most the base. -/
def powTotal : Split :=
  ⟨c 10, k 16777216 +ₑ c 258 *ₑ k (-1) +ₑ c 259 *ₑ k (-4096) +ₑ c 260 *ₑ k (-4096) +ₑ
    c 261 *ₑ k (-16777216), 266, 267⟩

/-- `red-nat-pow` (`Rule::power_reduction`). Fields e 96, e_prime 105,
f 114, hi 123, lo 126, op 129, t 138, words 147 and rank 150. The exponent
has at most two limbs `lo` and `hi`, and `hi` is at most one. The word
count of the base and `lo` split into twelve low bits and the rest, the
columns 258 to 261 hold the four products of the parts, and the size cap
bounds them. The NatPower request relates the base, the exponent and the
bounded result. The row does not constrain the kind of its result. -/
def pow : Member :=
  (productHeader 10 96 105 114 129 138 150 1200).member 223 278
    (powLow.zeros 10 ++ powHigh.zeros 10 ++ powWordBits.zeros 10 ++ powLowBits.zeros 10 ++
      [on 10 (pack 207 11 *ₑ pack 234 11 -ₑ c 258), on 10 (pack 207 11 *ₑ powHighPart -ₑ c 259),
        on 10 (pack 219 14 *ₑ pack 234 11 -ₑ c 260), on 10 (pack 219 14 *ₑ powHighPart -ₑ c 261)])
    [need 10 102 [c 105], need 10 101 [c 18, c 147], need 10 100 [c 18, c 126, c 123, c 105],
      powLow.request 10, powHigh.request 10]
    ([atMost 10 29 2 187, atMost 10 123 255 203, atMost 10 123 1 205, powCross,
      atMost 10 261 1 264, powTotal] ++ powLow.splits 10 ++ powHigh.splits 10)

/-- The Red providers of AIR 223. -/
def multiplication : List Member :=
  [mul, pow, powBase, gcdLeft, gcdRight, div, mod, divZero, modZero]

def members : List Member := comparison ++ difference ++ multiplication

/-- The AIR of every listed member has the member's provider and
multiplicity gate and the polynomials, requests and range checks that the
proofs read. -/
def checkInventory (key : OracleCircuit) : Bool :=
  members.all fun m => (key.circuit.airs[m.air]?).any m.matches

theorem matches_at {key : OracleCircuit} {m : Member} {a : Air}
    (checked : checkInventory key = true) (listed : m ∈ members)
    (airAt : key.circuit.airs[m.air]? = some a) : m.matches a = true := by
  have present := List.all_eq_true.mp checked m listed
  simpa only [airAt, Option.any_some] using present

end VLean.K.Judgment.Arithmetic
