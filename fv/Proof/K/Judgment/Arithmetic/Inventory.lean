import Proof.K.Judgment.Stuck.Inventory
import Proof.K.Judgment.LiteralTyping.Rows

/-! The Red providers of the natural arithmetic groups of the exported K
circuit, in the order of `crates/vlean-circuit/src/groups.rs`. AIR 221 is
`group-natural-comparison`. The polynomials and requests come from
`Rule::natural_constructor`, `Rule::natural_reduction` and
`Rule::complete_nat_sum` in `crates/vlean-circuit/src/rule/natural.rs`,
with `Rule::premise`, `Rule::optional`, `Rule::implicit_pin` and
`Rule::literal_member` in `crates/vlean-circuit/src/rule.rs` and
`Spec::maximum` and `Spec::less_than` in `crates/vlean-circuit/src/air.rs`.

A member lays its schema fields out after the selectors in alphabetical
order: an expression takes its identifier and eight fields, a slot its
identifier and twenty-three fields, and the rank its value, two limbs and
the two limbs of its predecessor. The lists below name only what the
proofs read. In particular they omit the LiteralValid requests on bus 94
and the AxiomSet request of `Rule::implicit_pin` on bus 34, for which the
Lean rules have no premise. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl
open LevelNorm (Member Split on eq need natural)
open Normal (record)
open Stuck (OptionalRed child boolPoly)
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
    ([eq 0 111 (k 9)] ++ (bleResult 624).zeros 0 ++
      (Maximum.mk 225 (c 7 +ₑ c 112 *ₑ k (-1)) (c 7 *ₑ k (-1) +ₑ c 112 +ₑ c 226 *ₑ k 2)).zeros 0 ++
      (Maximum.mk 229 (c 16 *ₑ k (-1) +ₑ c 112 +ₑ c 226)
        (c 16 +ₑ c 112 *ₑ k (-1) +ₑ c 226 *ₑ k (-1) +ₑ c 230 *ₑ k 2)).zeros 0)
    ([record 0 3 110 9, need 0 96 [c 5, c 110, c 14, c 16 +ₑ c 230, k 0]] ++
      (bleResult 624).reads 0)
    [(bleResult 624).split 0 170,
      (Maximum.mk 225 (c 7 +ₑ c 112 *ₑ k (-1)) (c 7 *ₑ k (-1) +ₑ c 112 +ₑ c 226 *ₑ k 2)).split 0,
      (Maximum.mk 229 (c 16 *ₑ k (-1) +ₑ c 112 +ₑ c 226)
        (c 16 +ₑ c 112 *ₑ k (-1) +ₑ c 226 *ₑ k (-1) +ₑ c 230 *ₑ k 2)).split 0]

/-- `red-nat-ble-false`, with the fields of `bleTrue`. The gap is not
empty and `B + gap = A` at the maximum of the three counts. -/
def bleFalse : Member :=
  (bleHeader 1).member 221 236
    ([eq 1 111 (k 9)] ++ (bleResult 656).zeros 1 ++
      (Maximum.mk 227 (c 16 +ₑ c 112 *ₑ k (-1)) (c 16 *ₑ k (-1) +ₑ c 112 +ₑ c 228 *ₑ k 2)).zeros 1 ++
      (Maximum.mk 231 (c 7 *ₑ k (-1) +ₑ c 112 +ₑ c 228)
        (c 7 +ₑ c 112 *ₑ k (-1) +ₑ c 228 *ₑ k (-1) +ₑ c 232 *ₑ k 2)).zeros 1)
    ([record 1 3 110 9, need 1 96 [c 14, c 110, c 5, c 7 +ₑ c 232, k 0]] ++
      (bleResult 656).reads 1)
    [(bleResult 656).split 1 170, ⟨c 1, k (-1) +ₑ c 112, 225, 226⟩,
      (Maximum.mk 227 (c 16 +ₑ c 112 *ₑ k (-1)) (c 16 *ₑ k (-1) +ₑ c 112 +ₑ c 228 *ₑ k 2)).split 1,
      (Maximum.mk 231 (c 7 *ₑ k (-1) +ₑ c 112 +ₑ c 228)
        (c 7 +ₑ c 112 *ₑ k (-1) +ₑ c 228 *ₑ k (-1) +ₑ c 232 *ₑ k 2)).split 1]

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

def succMaximum : Maximum :=
  ⟨88, c 31 *ₑ k (-1) +ₑ c 67, c 31 +ₑ c 67 *ₑ k (-1) +ₑ c 89 *ₑ k 2⟩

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

def succLitMaximum : Maximum :=
  ⟨142, c 58 *ₑ k (-1) +ₑ c 109, c 58 +ₑ c 109 *ₑ k (-1) +ₑ c 143 *ₑ k 2⟩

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

def members : List Member := comparison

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
