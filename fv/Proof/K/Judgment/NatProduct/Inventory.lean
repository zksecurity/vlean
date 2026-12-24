import Proof.K.Judgment.Arithmetic.Inventory

/-! The providers of the NatProduct, NatPower, NatProductPrefix and
NatProductInner buses (97, 100, 103 and 104) of the exported K circuit.
All nine are members of AIR 223, `group-natural-product` in
`crates/vlean-circuit/src/groups.rs`: `nat-product-start` (selector 0),
`nat-product-step` (1), `nat-product-inner-start` (2),
`nat-product-inner-step` (3), `nat-product-small` (4),
`nat-product-complete` (5), `nat-power-zero` (7), `nat-power-even` (8) and
`nat-power-odd` (9). The polynomials and requests come from
`Rule::natural_product`, `Rule::multiply_limb`, `Rule::product_digit` and
`Rule::literal_length` in `crates/vlean-circuit/src/rule/product.rs`,
`Rule::natural_power` in `rule/power.rs`, and `Spec::less_than`,
`Spec::is_zero`, `Spec::and`, `Spec::lookup` and
`Spec::product_step_maximum` in `crates/vlean-circuit/src/air.rs`.

Columns 0 to 17 of the group are the member selectors and column
`268 + i` is the provider multiplicity of member `i`. A member lays its
schema fields out from column 18 in alphabetical order: an expression takes
its identifier and eight fields, and a natural its value and two limbs. The
lists below name only what the proofs read. In particular they omit the
LiteralValid requests on bus 94, for which the Lean rules have no premise,
and the expression records of `nat-power-even` and `nat-power-odd`, whose
kinds those two rows do not constrain. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatProduct
open Swirl
open LevelNorm (Member Split on eq need natural)
open Normal (record tagTests)
open Stuck (boolPoly gated)
open Arithmetic (atMost)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The grouped AIR of the natural product and power helpers. -/
def air : Nat := 223

/-- `Rule::literal_length`: the NAT record of the literal at `start`. Its
kind is the next column and its limb count the one after. -/
def literalZero (sel start : Nat) : Swirl.Expr := eq sel (start + 1) (k 9)

def literalRead (sel start : Nat) : Interaction := record sel 3 start 9

/-- `Rule::product_digit` under the gate of the row: the limb of the
literal at `id`, whose count is the column `count`, at the index `index`,
in the column `value`. `Spec::less_than` of the index and the count takes
the columns `bit` to `bit + 5`: the flag, its copy under the gate, the two
limbs of `strict`, the count minus the index minus one, and the two limbs
of `weak`, the index minus the count. The gate of the NatDigit request is
the column `bit + 6`. Without the request the limb is zero. -/
structure Limb where
  id : Nat
  count : Nat
  index : Swirl.Expr
  value : Nat
  bit : Nat
  strict : Swirl.Expr
  weak : Swirl.Expr
  deriving DecidableEq

def Limb.zeros (g : Limb) (sel : Nat) : List Swirl.Expr :=
  [boolPoly sel g.bit, eq sel g.bit (c (g.bit + 1)), eq sel g.bit (c (g.bit + 6)),
    (c sel *ₑ (k 1 +ₑ c (g.bit + 6) *ₑ k (-1))) *ₑ c g.value]

def Limb.request (g : Limb) (sel : Nat) : Interaction :=
  gated sel (c (g.bit + 6)) 95 [c g.id, g.index, c g.value]

def Limb.splits (g : Limb) (sel : Nat) : List Split :=
  [⟨c sel *ₑ c (g.bit + 1), g.strict, g.bit + 2, g.bit + 3⟩,
    ⟨c sel *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)), g.weak, g.bit + 4, g.bit + 5⟩]

/-- `Spec::product_step_maximum` of `a` and `b`: the flag at `bit`, its
copy under the gate, the two limbs of `above`, which is `a - b`, the two
limbs of `below`, which is `b - a`, and at `bit + 6` the product of the
complement of the copy with `below`. The maximum is `a` plus that
product. -/
structure StepMaximum where
  bit : Nat
  above : Swirl.Expr
  below : Swirl.Expr
  deriving DecidableEq

def StepMaximum.zeros (g : StepMaximum) (sel : Nat) : List Swirl.Expr :=
  [boolPoly sel g.bit, eq sel g.bit (c (g.bit + 1)),
    on sel ((k 1 +ₑ c (g.bit + 1) *ₑ k (-1)) *ₑ g.below -ₑ c (g.bit + 6))]

def StepMaximum.splits (g : StepMaximum) (sel : Nat) : List Split :=
  [⟨c sel *ₑ c (g.bit + 1), g.above, g.bit + 2, g.bit + 3⟩,
    ⟨c sel *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)), g.below, g.bit + 4, g.bit + 5⟩]

/-- `nat-product-start`. Fields a 18, b 27, i 36 and v 39. The three
identifiers are literals, the index is the limb count of `a`, and `v` has
no limbs. -/
def prefixStart : Member where
  air := air
  selector := 0
  mult := 268
  bus := 103
  message := [c 18, c 27, c 36, c 39]
  zeros := [literalZero 0 18, literalZero 0 27, literalZero 0 39, eq 0 36 (c 20), on 0 (c 41)]
  reads := [literalRead 0 18, literalRead 0 27, literalRead 0 39]
  splits := []

/-- The larger of `nu + 1` and `nb` in `nat-product-step`. -/
def stepFirst : StepMaximum :=
  ⟨62, k 1 +ₑ c 29 *ₑ k (-1) +ₑ c 44, k (-1) +ₑ c 29 +ₑ c 44 *ₑ k (-1)⟩

/-- The larger of that maximum and `nv` in `nat-product-step`. -/
def stepLast : StepMaximum :=
  ⟨69, k 1 +ₑ c 44 +ₑ c 53 *ₑ k (-1) +ₑ c 68,
    k (-1) +ₑ c 44 *ₑ k (-1) +ₑ c 53 +ₑ c 68 *ₑ k (-1)⟩

/-- The length of the NatProductInner request of `nat-product-step`: the
largest of `nu + 1`, `nb` and `nv`. -/
def stepEnd : Swirl.Expr := k 1 +ₑ c 44 +ₑ c 68 +ₑ c 75

/-- `nat-product-step`. Fields a 18, b 27, da 36, i 39, u 42 and v 51. The
four identifiers are literals, the index is below the limb count of `a`,
`da` is the limb of `a` at the index, `u` is the product prefix from the
next index, and the NatProductInner request adds `da * b` to the shifted
`u` over the largest of the three counts `nu + 1`, `nb` and `nv`, with no
final carry. -/
def prefixStep : Member where
  air := air
  selector := 1
  mult := 269
  bus := 103
  message := [c 18, c 27, c 39, c 51]
  zeros := [literalZero 1 18, literalZero 1 27, literalZero 1 42, literalZero 1 51] ++
    stepFirst.zeros 1 ++ stepLast.zeros 1
  reads := [literalRead 1 18, literalRead 1 27, literalRead 1 42, literalRead 1 51,
    need 1 95 [c 18, c 39, c 36], need 1 103 [c 18, c 27, k 1 +ₑ c 39, c 42],
    need 1 104 [c 27, c 42, c 51, c 36, stepEnd, k 0]]
  splits := [natural 1 39, ⟨c 1, k (-1) +ₑ c 20 +ₑ c 39 *ₑ k (-1), 60, 61⟩] ++
    stepFirst.splits 1 ++ stepLast.splits 1

/-- `nat-product-inner-start`. Fields b 18, da 27, u 30 and v 39. The three
identifiers are literals and `da` is below the base. -/
def innerStart : Member where
  air := air
  selector := 2
  mult := 270
  bus := 104
  message := [c 18, c 30, c 39, c 27, k 0, k 0]
  zeros := [literalZero 2 18, literalZero 2 30, literalZero 2 39]
  reads := [literalRead 2 18, literalRead 2 30, literalRead 2 39]
  splits := [natural 2 27, atMost 2 27 16777215 48]

/-- The limbs of `b` and of `v` at the index `j` in
`nat-product-inner-step`. -/
def innerLimbB : Limb :=
  ⟨24, 26, c 63, 54, 99, k (-1) +ₑ c 26 +ₑ c 63 *ₑ k (-1), c 26 *ₑ k (-1) +ₑ c 63⟩

def innerLimbV : Limb :=
  ⟨78, 80, c 63, 60, 106, k (-1) +ₑ c 63 *ₑ k (-1) +ₑ c 80, c 63 +ₑ c 80 *ₑ k (-1)⟩

/-- The gate of the limb of `u` in `nat-product-inner-step`: the index `j`
is not zero. Column 89 is the zero test of `j` and column 91 its copy
under the gate of the row. -/
def innerLater : Swirl.Expr := k 1 +ₑ c 91 *ₑ k (-1)

/-- The limb of `u` at the index `j - 1` in `nat-product-inner-step`
(`Rule::product_digit` under the gate `innerLater`). It is zero at the
index zero. Column 92 is the flag of `Spec::less_than` of `j - 1` and the
limb count of `u`, a bit under the gate through its square in column 286.
Column 93 is the flag under the gate, which selects the range check of
`nu - j` or of `j - 1 - nu`, and column 98 is the gate of the NatDigit
request. Without the request the limb is zero. -/
def innerLimbU : List Swirl.Expr :=
  tagTests 3 (c 63) 89 90 ++
  [eq 3 89 (c 91), (c 3 *ₑ c 91) *ₑ c 57, (c 3 *ₑ innerLater) *ₑ c 286,
    on 3 (c 92 *ₑ (k (-1) +ₑ c 92) -ₑ c 286), on 3 (innerLater *ₑ c 92 -ₑ c 93),
    on 3 (innerLater *ₑ c 92 -ₑ c 98), (c 3 *ₑ (innerLater +ₑ c 98 *ₑ k (-1))) *ₑ c 57]

def innerLimbURequest : Interaction := gated 3 (c 98) 95 [c 69, k (-1) +ₑ c 63, c 57]

def innerLimbUSplits : List Split :=
  [⟨c 3 *ₑ c 93, c 63 *ₑ k (-1) +ₑ c 71, 94, 95⟩,
    ⟨c 3 *ₑ (innerLater +ₑ c 93 *ₑ k (-1)), k (-1) +ₑ c 63 +ₑ c 71 *ₑ k (-1), 96, 97⟩]

/-- `Rule::multiply_limb` in `nat-product-inner-step`. Fields ah 18, al 21,
bh 33, bl 36, bridge 39, carry 42, cross_hi 45, cross_lo 48, da 51, db 54,
du 57, dv 60 and next 66. Columns 131 to 134 hold the four products of the
halves. -/
def innerMultiply : List Swirl.Expr :=
  [eq 3 51 (c 18 *ₑ k 4096 +ₑ c 21), eq 3 54 (c 33 *ₑ k 4096 +ₑ c 36),
    on 3 (c 21 *ₑ c 33 -ₑ c 131), on 3 (c 18 *ₑ c 36 -ₑ c 132),
    on 3 (c 131 +ₑ c 132 -ₑ (c 45 *ₑ k 4096 +ₑ c 48)),
    on 3 (c 21 *ₑ c 36 -ₑ c 133), on 3 (c 18 *ₑ c 33 -ₑ c 134),
    on 3 (c 42 +ₑ c 48 *ₑ k 4096 +ₑ c 57 +ₑ c 133 -ₑ (c 39 *ₑ k 16777216 +ₑ c 60)),
    eq 3 66 (c 39 +ₑ c 45 +ₑ c 134)]

def innerMultiplySplits : List Split :=
  [natural 3 18, natural 3 21, natural 3 33, natural 3 36, natural 3 39, natural 3 42,
    natural 3 45, natural 3 48, natural 3 66,
    atMost 3 21 4095 113, atMost 3 18 4095 115, atMost 3 36 4095 117, atMost 3 33 4095 119,
    atMost 3 48 4095 121, atMost 3 45 8191 123, atMost 3 39 3 125, atMost 3 42 16777215 127,
    atMost 3 66 16777215 129]

/-- `nat-product-inner-step`. Fields ah 18, al 21, b 24, bh 33, bl 36,
bridge 39, carry 42, cross_hi 45, cross_lo 48, da 51, db 54, du 57, dv 60,
j 63, next 66, u 69 and v 78. The three identifiers are literals, `da` is
below the base, the earlier request has the index `j` and the carry, the
limbs of `b` and `v` are read at `j` and the limb of `u` at `j - 1`, and
`Rule::multiply_limb` relates them to the next carry. -/
def innerStep : Member where
  air := air
  selector := 3
  mult := 271
  bus := 104
  message := [c 24, c 69, c 78, c 51, k 1 +ₑ c 63, c 66]
  zeros := [literalZero 3 24, literalZero 3 69, literalZero 3 78] ++ innerLimbU ++
    innerLimbB.zeros 3 ++ innerLimbV.zeros 3 ++ innerMultiply
  reads := [literalRead 3 24, literalRead 3 69, literalRead 3 78,
    need 3 104 [c 24, c 69, c 78, c 51, c 63, c 42], innerLimbURequest,
    innerLimbB.request 3, innerLimbV.request 3]
  splits := [natural 3 51, natural 3 63, atMost 3 51 16777215 87] ++ innerLimbUSplits ++
    innerLimbB.splits 3 ++ innerLimbV.splits 3 ++ innerMultiplySplits

/-- The single limbs of `a`, `b` and `v` in `nat-product-small`. -/
def smallLimbA : Limb := ⟨18, 20, k 0, 57, 77, k (-1) +ₑ c 20, c 20 *ₑ k (-1)⟩
def smallLimbB : Limb := ⟨33, 35, k 0, 60, 86, k (-1) +ₑ c 35, c 35 *ₑ k (-1)⟩
def smallLimbV : Limb := ⟨66, 68, k 0, 63, 95, k (-1) +ₑ c 68, c 68 *ₑ k (-1)⟩

/-- `Rule::multiply_limb` in `nat-product-small`, without an earlier limb
and with both carries zero. Fields ah 27, al 30, bh 42, bl 45, bridge 48,
cross_hi 51, cross_lo 54, da 57, db 60 and dv 63. Columns 120 to 123 hold
the four products of the halves. -/
def smallMultiply : List Swirl.Expr :=
  [eq 4 57 (c 27 *ₑ k 4096 +ₑ c 30), eq 4 60 (c 42 *ₑ k 4096 +ₑ c 45),
    on 4 (c 30 *ₑ c 42 -ₑ c 120), on 4 (c 27 *ₑ c 45 -ₑ c 121),
    on 4 (c 120 +ₑ c 121 -ₑ (c 51 *ₑ k 4096 +ₑ c 54)),
    on 4 (c 30 *ₑ c 45 -ₑ c 122), on 4 (c 27 *ₑ c 42 -ₑ c 123),
    on 4 (c 54 *ₑ k 4096 +ₑ c 122 -ₑ (c 48 *ₑ k 16777216 +ₑ c 63)),
    on 4 (k 0 -ₑ (c 48 +ₑ c 51 +ₑ c 123))]

def smallMultiplySplits : List Split :=
  [natural 4 27, natural 4 30, natural 4 42, natural 4 45, natural 4 48, natural 4 51,
    natural 4 54,
    atMost 4 30 4095 102, atMost 4 27 4095 104, atMost 4 45 4095 106, atMost 4 42 4095 108,
    atMost 4 54 4095 110, atMost 4 51 8191 112, atMost 4 48 3 114]

/-- `nat-product-small`. Fields a 18, ah 27, al 30, b 33, bh 42, bl 45,
bridge 48, cross_hi 51, cross_lo 54, da 57, db 60, dv 63 and v 66. The
three identifiers are literals with at most one limb, and
`Rule::multiply_limb` relates their limbs at the index zero without
carries. -/
def small : Member where
  air := air
  selector := 4
  mult := 272
  bus := 97
  message := [c 18, c 33, c 66]
  zeros := [literalZero 4 18, literalZero 4 33, literalZero 4 66] ++ smallLimbA.zeros 4 ++
    smallLimbB.zeros 4 ++ smallLimbV.zeros 4 ++ smallMultiply
  reads := [literalRead 4 18, literalRead 4 33, literalRead 4 66, smallLimbA.request 4,
    smallLimbB.request 4, smallLimbV.request 4]
  splits := [atMost 4 20 1 75, atMost 4 35 1 84, atMost 4 68 1 93] ++ smallLimbA.splits 4 ++
    smallLimbB.splits 4 ++ smallLimbV.splits 4 ++ smallMultiplySplits

/-- `nat-product-complete`. Fields a 18, b 27, swap 36 and v 39. The three
identifiers are literals, `swap` is a bit with its copy under the gate of
the row in column 48, and the NatProductPrefix request from the index zero
has the two factors in the order that the bit selects. -/
def complete : Member where
  air := air
  selector := 5
  mult := 273
  bus := 97
  message := [c 18, c 27, c 39]
  zeros := [literalZero 5 18, literalZero 5 27, literalZero 5 39, boolPoly 5 36, eq 5 36 (c 48)]
  reads := [literalRead 5 18, literalRead 5 27, literalRead 5 39,
    gated 5 (k 1 +ₑ c 48 *ₑ k (-1)) 103 [c 18, c 27, k 0, c 39],
    gated 5 (c 48) 103 [c 27, c 18, k 0, c 39]]
  splits := []

/-- `nat-power-zero`. Fields a 18 and v 27. Both identifiers are literals,
and `v` has the single limb one. -/
def powerZero : Member where
  air := air
  selector := 7
  mult := 275
  bus := 100
  message := [c 18, k 0, k 0, c 27]
  zeros := [literalZero 7 18, literalZero 7 27, eq 7 29 (k 1)]
  reads := [literalRead 7 18, literalRead 7 27, need 7 95 [c 27, k 0, k 1]]
  splits := []

/-- The halving of the exponent in `nat-power-even` and `nat-power-odd`,
whose first fields are a 18, carry 27, hi 30, lo 33, prev_hi 36 and
prev_lo 39: the carry is a bit, the low words are below the base, the high
words are below 256, and the exponent is not zero. The limbs of the four
bounds start at `low` and those of the last check at `low + 8`. -/
def halvingSplits (sel low : Nat) : List Split :=
  [natural sel 30, natural sel 33, natural sel 36, natural sel 39,
    atMost sel 33 16777215 low, atMost sel 39 16777215 (low + 2), atMost sel 30 255 (low + 4),
    atMost sel 36 255 (low + 6), ⟨c sel, k (-1) +ₑ c 30 +ₑ c 33, low + 8, low + 9⟩]

/-- `nat-power-even`. Fields a 18, carry 27, hi 30, lo 33, prev_hi 36,
prev_lo 39, u 42 and v 51. The exponent is twice the earlier one, `u` is
the earlier power and `v` its square. The row does not constrain the kinds
of `a`, `u` and `v`. -/
def powerEven : Member where
  air := air
  selector := 8
  mult := 276
  bus := 100
  message := [c 18, c 33, c 30, c 51]
  zeros := [boolPoly 8 27, on 8 (c 39 *ₑ k 2 -ₑ (c 27 *ₑ k 16777216 +ₑ c 33)),
    on 8 (c 27 +ₑ c 36 *ₑ k 2 -ₑ c 30)]
  reads := [need 8 100 [c 18, c 39, c 36, c 42], need 8 97 [c 42, c 42, c 51]]
  splits := halvingSplits 8 60

/-- `nat-power-odd`. Fields a 18, carry 27, hi 30, lo 33, prev_hi 36,
prev_lo 39, sq 42, u 51 and v 60. The exponent is twice the earlier one
plus one, `u` is the earlier power, `sq` its square and `v` the product of
`sq` and `a`. The row does not constrain the kinds of `a`, `u`, `sq` and
`v`. -/
def powerOdd : Member where
  air := air
  selector := 9
  mult := 277
  bus := 100
  message := [c 18, c 33, c 30, c 60]
  zeros := [boolPoly 9 27, on 9 (k 1 +ₑ c 39 *ₑ k 2 -ₑ (c 27 *ₑ k 16777216 +ₑ c 33)),
    on 9 (c 27 +ₑ c 36 *ₑ k 2 -ₑ c 30)]
  reads := [need 9 100 [c 18, c 39, c 36, c 51], need 9 97 [c 51, c 51, c 42],
    need 9 97 [c 42, c 18, c 60]]
  splits := halvingSplits 9 69

/-- The providers of the NatProductInner, NatProductPrefix, NatProduct and
NatPower buses. -/
def innerMembers : List Member := [innerStart, innerStep]
def prefixMembers : List Member := [prefixStart, prefixStep]
def productMembers : List Member := [small, complete]
def powerMembers : List Member := [powerZero, powerEven, powerOdd]

def checkInner (key : OracleCircuit) : Bool := Normal.checkBus key 104 innerMembers
def checkPrefix (key : OracleCircuit) : Bool := Normal.checkBus key 103 prefixMembers
def checkProduct (key : OracleCircuit) : Bool := Normal.checkBus key 97 productMembers
def checkPower (key : OracleCircuit) : Bool := Normal.checkBus key 100 powerMembers

/-- Every interaction on one of the four buses is a request with a bit
count or the provider of a listed member on AIR 223, and that AIR has the
member's multiplicity gate, polynomials, requests and range checks. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkInner key && checkPrefix key && checkProduct key && checkPower key

/- Executable check against the decoded production fixture. -/
#guard Generated.candidateCircuit.any checkInventory

end VLean.K.Judgment.NatProduct
