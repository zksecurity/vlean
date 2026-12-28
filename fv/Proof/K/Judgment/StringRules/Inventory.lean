import Proof.K.Judgment.Stuck.Inventory
import Proof.K.Judgment.LiteralTyping.Rows

/-! Static requirements on AIR 233 (`group-string`) of the exported K circuit.

Rust: `crates/vlean-circuit/src/rule/string.rs`, `Rule::string_constant`,
`Rule::string_rule` (`list-nil`, `list-cons`, `expand`), `Rule::string_defeq`
and `Rule::string_major`, `crates/vlean-circuit/src/rule/projection.rs`,
`Rule::projection_reduction(true)`, grouped by
`crates/vlean-circuit/src/groups.rs` and `crates/vlean-circuit/src/air/group.rs`.

Columns 0 to 5 of the group are the member selectors in the order of
`groups.rs`: `string-list-nil`, `string-list-cons`, `string-expand`,
`defeq-string`, `red-proj-string` and `red-iota-string`. Column `351 + i` is
the provider multiplicity of member `i`, except that `defeq-string` has the
two multiplicities 354 and 355 and the last two members use 356 and 357.
Every member lays its schema fields out from column 6. The lists below name
only what the proofs read. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl
open LevelNorm (Member Split on eq need natural)
open Normal (record tagTests childDifference)
open Stuck (gated child complement boolPoly OptionalRed)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The grouped AIR of the string rules. -/
def groupAir : Nat := 233

/-- One `Rule::string_constant` block. The identifier of the constant's
expression record is in column `head`, and the eight stored fields of that
record start at `start`: the tag, the slot identifier and the level array.
The five fields of the level array follow, then the six fields of its only
level when the constant has one universe argument, then the 23 fields of the
slot record, ten columns of its axiom set unless the block omits that read,
and the rank of the ConstType premise with its two limbs. -/
structure Constant where
  head : Nat
  start : Nat
  pin : Nat
  unary : Bool
  axioms : Bool
  deriving DecidableEq

namespace Constant

/-- The slot identifier. -/
def slot (q : Constant) : Nat := q.start + 1

/-- The first stored field of the level array. -/
def array (q : Constant) : Nat := q.start + 8

/-- The first stored field of the level of a unary constant. -/
def level (q : Constant) : Nat := q.start + 13

/-- The first stored field of the slot record. -/
def stored (q : Constant) : Nat := q.start + (if q.unary then 19 else 13)

/-- The type field of the slot record. -/
def ty (q : Constant) : Nat := q.stored + 2

/-- The rank of the ConstType premise. -/
def rank (q : Constant) : Nat := q.stored + (if q.axioms then 33 else 23)

def arity (q : Constant) : F := if q.unary then 1 else 0

def headRecord (q : Constant) (sel : Nat) : Interaction :=
  need sel 3 (c q.head :: (List.range' q.start 8).map c)

def levels (q : Constant) (sel : Nat) : Interaction :=
  need sel 6 (c (q.start + 2) :: (List.range' q.array 5).map c)

def levelRecord (q : Constant) (sel : Nat) : Interaction :=
  need sel 4 (c (q.array + 2) :: (List.range' q.level 6).map c)

def address (q : Constant) (sel : Nat) : Interaction :=
  need sel 28 (c q.slot :: LiteralTyping.pinned q.pin)

def slotRecord (q : Constant) (sel : Nat) : Interaction :=
  need sel 7 (c q.slot :: (List.range' q.stored 23).map c)

def premise (q : Constant) (sel : Nat) : Interaction :=
  need sel 24 [c q.slot, k q.arity, c q.ty, c q.rank]

/-- The record is a constant. A unary constant has one level with tag zero,
and any other has the empty level array. -/
def zeros (q : Constant) (sel : Nat) : List Swirl.Expr :=
  eq sel q.start (k 3) ::
    (if q.unary then [eq sel (q.array + 3) (k 1), on sel (c q.level)] else [on sel (c q.array)])

def reads (q : Constant) (sel : Nat) : List Interaction :=
  [q.headRecord sel, q.levels sel] ++ (if q.unary then [q.levelRecord sel] else []) ++
    [q.address sel, q.slotRecord sel, q.premise sel]

/-- The ConstType premise is requested strictly below the row's rank. -/
def split (q : Constant) (sel parent : Nat) : Split := child (c sel) parent q.rank

end Constant

/-! ### `string-list-nil`

Fields `i` 6, `s` 9, `xs` 18 and the rank 27. `xs` is the application of
`List.nil` at one zero level to `Char`, and `i` is the scalar count of `s`. -/

def nilHead : Constant := ⟨20, 32, 816, true, true⟩
def nilChar : Constant := ⟨21, 87, 752, false, true⟩

def listNil : Member where
  air := groupAir
  selector := 0
  mult := 351
  bus := 116
  message := [c 9, c 6, c 18, c 27]
  zeros := [eq 0 10 (k 10), eq 0 19 (k 4), eq 0 6 (c 11)] ++ nilHead.zeros 0 ++ nilChar.zeros 0
  reads := [record 0 3 9 9, record 0 3 18 9] ++ nilHead.reads 0 ++ nilChar.reads 0
  splits := [natural 0 6, natural 0 27, nilHead.split 0 27, nilChar.split 0 27]

/-! ### `string-list-cons`

Fields `i` 6, `s` 9, the scalar 18, the tail 21, `xs` 30 and the rank 39.
`xs` applies `List.cons` at one zero level to `Char`, to `Char.ofNat` of the
natural literal in column 169 and to the tail. The literal has no limb when
the scalar is zero and the scalar as its only limb otherwise. -/

def consHead : Constant := ⟨56, 63, 848, true, true⟩
def consChar : Constant := ⟨57, 118, 752, false, true⟩
def consOfNat : Constant := ⟨168, 175, 784, false, true⟩

/-- The NatDigit request for the only limb of a nonzero scalar. -/
def scalarDigit : Interaction := ⟨95, [c 169, k 0, c 18], c 1 *ₑ c 234, 1⟩

def listCons : Member where
  air := groupAir
  selector := 1
  mult := 352
  bus := 116
  message := [c 9, c 6, c 30, c 39]
  zeros := [eq 1 10 (k 10), eq 1 31 (k 4), eq 1 33 (c 21), eq 1 47 (k 4), eq 1 55 (k 4),
    eq 1 167 (k 4), eq 1 226 (k 9), eq 1 227 (complement 224),
    on 1 (complement 224 -ₑ c 234)] ++ tagTests 1 (c 18) 224 225 ++
    consHead.zeros 1 ++ consChar.zeros 1 ++ consOfNat.zeros 1
  reads := [record 1 3 9 9, record 1 3 21 9, record 1 3 30 9,
    need 1 116 [c 9, k 1 +ₑ c 6, c 33, c 44],
    need 1 3 (c 32 :: (List.range' 47 8).map c), need 1 3 (c 48 :: (List.range' 55 8).map c),
    need 1 3 (c 49 :: (List.range' 167 8).map c), need 1 115 [c 9, c 6, c 18],
    need 1 3 (c 169 :: (List.range' 226 8).map c), scalarDigit] ++
    consHead.reads 1 ++ consChar.reads 1 ++ consOfNat.reads 1
  splits := [natural 1 6, natural 1 18, natural 1 39, child (c 1) 39 44,
    consHead.split 1 39, consChar.split 1 39, consOfNat.split 1 39]

/-! ### `string-expand`

Fields `T` 6, the expansion 15, the list 24, `s` 33 and the rank 42. The
expansion applies `String.ofList` to the list of the characters of `s`, and
`s` checks against `T` at the rank in column 99. -/

def expandHead : Constant := ⟨17, 50, 720, false, true⟩

def expand : Member where
  air := groupAir
  selector := 2
  mult := 353
  bus := 117
  message := [c 33, c 15, c 42]
  zeros := [eq 2 16 (k 4), eq 2 18 (c 24)] ++ expandHead.zeros 2
  reads := [record 2 3 15 9, record 2 3 33 9, need 2 116 [c 33, k 0, c 18, c 47],
    need 2 18 [c 33, c 6, c 99]] ++ expandHead.reads 2
  splits := [natural 2 42, child (c 2) 42 47, expandHead.split 2 42, child (c 2) 42 99]

/-! ### `defeq-string`

Fields `a` 6, `b` 15, the expansion 24, its reduct 33, the strict flag 42
and the rank 45. Column 50 repeats the strict flag for the two providers.
`b` applies `String.ofList` at no levels to the argument in column 18. The
expansion of `a` is requested at the rank in column 51, its optional
reduction at the rank in column 96 and the optional comparison of the reduct
with `b` at the rank in column 102, in the mode of the strict flag. -/

def defeqHead : Constant := ⟨17, 54, 720, false, false⟩
def defeqRed : OptionalRed := ⟨24, 33, 93, 96, true⟩

/-- `Spec::is_zero` on the difference of the reduct and `b`. -/
def defeqDifference : Swirl.Expr := c 15 *ₑ k (-1) +ₑ c 33

def defeqRequest : Interaction := gated 3 (c 101) 21 [c 33, c 15, c 50, c 102]

def defeqZeros : List Swirl.Expr :=
  [eq 3 16 (k 4), on 3 (c 11), on 3 (c 20), boolPoly 3 42, eq 3 42 (c 50),
    on 3 (complement 99 -ₑ c 101)] ++ tagTests 3 defeqDifference 99 100 ++
    defeqRed.zeros 3 ++ defeqHead.zeros 3

def defeqReads : List Interaction :=
  [record 3 3 6 9, record 3 3 15 9, need 3 117 [c 6, c 24, c 51], defeqRed.request 3,
    defeqRequest] ++ defeqHead.reads 3

def defeqSplits : List Split :=
  [natural 3 45, child (c 3) 45 51, defeqHead.split 3 45, defeqRed.split 3 45,
    child (c 3 *ₑ c 101) 45 102]

/-- The provider of the comparison in mode zero. -/
def defeq : Member where
  air := groupAir
  selector := 3
  mult := 354
  bus := 21
  message := [c 6, c 15, k 0, c 45]
  zeros := defeqZeros
  reads := defeqReads
  splits := defeqSplits

/-- The provider of the strict comparison, on the same row. -/
def defeqStrict : Member := { defeq with mult := 355, message := [c 6, c 15, k 1, c 45] }

/-! ### `red-proj-string`

Fields: the arguments 6, the structure slot 13, the projection `e` 37, the
result 46, the expansion 55, the constructor head 64, the index 73, the
constructor ordinal 76, the constructor slot 79, the major 103, the field
count 112, the parameter count 115, the recursive flag 118, the literal 121,
the projected term 130 and the rank 139. Columns 149 and 167 are the ranks
of the IndData and CtorData premises, both strictly below the row's rank. -/

def projLiteralRed : OptionalRed := ⟨130, 121, 152, 155, false⟩
def projMajorRed : OptionalRed := ⟨55, 103, 161, 164, true⟩

/-- `nf - i - 1`, the operand that `Spec::lt` range-checks. -/
def projIndexGap : Swirl.Expr := k (-1) +ₑ c 73 *ₑ k (-1) +ₑ c 112

def projString : Member where
  air := groupAir
  selector := 4
  mult := 356
  bus := 20
  message := [c 37, c 46, c 139]
  zeros := [eq 4 38 (k 8), eq 4 39 (c 13), eq 4 40 (c 73), eq 4 41 (c 130), eq 4 65 (k 3),
    eq 4 66 (c 79), eq 4 147 (c 15), on 4 (c 76), eq 4 10 (c 112 +ₑ c 115), on 4 (c 42),
    on 4 (c 51)] ++ projLiteralRed.zeros 4 ++ projMajorRed.zeros 4
  reads := [record 4 5 6 7, record 4 7 13 24, record 4 3 37 9, record 4 3 46 9,
    record 4 3 64 9, record 4 3 121 9,
    need 4 6 (c 67 :: (List.range' 144 5).map c),
    need 4 84 [c 13, c 115, k 0, k 1, c 118, c 149],
    projLiteralRed.request 4, need 4 117 [c 121, c 55, c 158], projMajorRed.request 4,
    need 4 85 [c 79, c 115, c 112, c 167], need 4 86 [c 79, c 13, c 76],
    need 4 15 [c 103, c 64, c 6], need 4 8 [c 6, c 73 +ₑ c 115, c 46]]
  splits := [natural 4 73, natural 4 112, natural 4 115, natural 4 139,
    child (c 4) 139 149, projLiteralRed.split 4 139, child (c 4) 139 158,
    projMajorRed.split 4 139, child (c 4) 139 167, ⟨c 4, projIndexGap, 170, 171⟩]

/-! ### `red-iota-string`

Fields: the arguments 6, the arguments before the major 13, the certificate
flag 20, the constructor arguments 23, the constructor head 30, the
constructor prefix 39, the recursor application `e` 46, the result 55, the
expansion 64, the family slot 73, the application to the fields 97, the
fields 106, the recursor head 113, the indices 122, the rule index 129, the
constructor slot 132, the major 156, its constructor form 165, the ordinal
174, the recursor prefix 177, the application to the prefix 184, the
recursor slot 193, the tail of the recursor type 217, the rule's right-hand
side 226, its level instance 235, the literal 244, the arguments after the
major 253, the arguments through the major 260, the universe arguments 267
and the rank 273.

The ranks of the premises are in columns 278 (RecData), 284 (the optional
reduction of the major to the literal), 287 (the expansion), 293 (the
optional reduction of the expansion), 296 (CtorData), 299 (ConstType of the
recursor, equal to the RecData rank) and 304 (FormerPositive when the flag
is zero, IotaCertificate when it is one). Columns 309 to 316 hold the
address of the constructor, 319 to 326 the hash of the right-hand side, and
327 to 350 the three states of the rule hash that RecItem reads. -/

def iotaLiteralRed : OptionalRed := ⟨156, 244, 281, 284, true⟩
def iotaMajorRed : OptionalRed := ⟨64, 165, 290, 293, true⟩

/-- `u - lpb`, the operand that `Spec::le` range-checks. -/
def iotaParamGap : Swirl.Expr := c 195 +ₑ c 233 *ₑ k (-1)

/-- The FormerPositive premise of a row without a certificate. -/
def iotaPositive : Interaction := gated 5 (c 302) 157 [c 73, c 304]

/-- The IotaCertificate premise of a row with a certificate. -/
def iotaCertificate : Interaction :=
  gated 5 (c 303) 160 [c 193, c 267, c 13, c 132, c 73, c 33, c 39, c 23, c 122, c 296, c 304]

/-- A compression request: the state at `state`, the block and the
difference of the state at `next`. -/
def iotaAbsorb (state : Nat) (block : List Swirl.Expr) (next : Nat) : Interaction :=
  need 5 2 ((List.range' state 8).map c ++ block ++
    (List.range 8).map fun i => c (state + i) *ₑ k (-1) +ₑ c (next + i))

/-- The first compression of the rule hash: the tag `REC_RULE` and the
field count, from the zero state. -/
def iotaRuleSeed : Interaction :=
  need 5 2 (List.replicate 8 (k 0) ++ [k 71, c 110] ++ List.replicate 6 (k 0) ++
    (List.range' 327 8).map c)

def iotaString : Member where
  air := groupAir
  selector := 5
  mult := 357
  bus := 20
  message := [c 46, c 55, c 273]
  zeros := [eq 5 114 (k 3), eq 5 115 (c 193), eq 5 116 (c 267), eq 5 194 (k 6),
    eq 5 271 (c 195), eq 5 261 (k 1), eq 5 262 (c 13), eq 5 263 (c 156),
    eq 5 31 (k 3), eq 5 32 (c 132), eq 5 133 (k 5), eq 5 299 (c 278),
    boolPoly 5 20, on 5 (complement 20 -ₑ c 302), eq 5 20 (c 303),
    on 5 (c 231), on 5 (c 232), on 5 (c 51), on 5 (c 60)] ++
    iotaLiteralRed.zeros 5 ++ iotaMajorRed.zeros 5
  reads := [record 5 5 6 7, record 5 5 13 7, record 5 5 23 7, record 5 3 30 9,
    record 5 5 39 7, record 5 3 46 9, record 5 3 55 9, record 5 5 106 7, record 5 3 113 9,
    record 5 5 122 7, record 5 7 132 24, record 5 5 177 7, record 5 7 193 24,
    record 5 3 226 9, record 5 5 253 7, record 5 5 260 7,
    need 5 6 (c 267 :: (List.range' 268 5).map c),
    need 5 15 [c 46, c 113, c 6], need 5 81 [c 193, c 181, c 126, c 278],
    need 5 60 [c 177, c 122, c 13], need 5 60 [c 260, c 253, c 6],
    iotaLiteralRed.request 5, need 5 117 [c 244, c 64, c 287], iotaMajorRed.request 5,
    need 5 127 [c 193, k 0], need 5 127 [c 132, k 0], need 5 128 [c 226, k 0],
    need 5 85 [c 132, c 43, c 110, c 296], need 5 24 [c 193, c 195, c 196, c 299],
    need 5 105 [c 196, c 264, c 217], need 5 86 [c 132, c 73, c 174],
    iotaPositive, iotaCertificate,
    need 5 28 (c 132 :: (List.range' 309 8).map c),
    need 5 15 [c 165, c 30, c 23], need 5 60 [c 39, c 106, c 23],
    need 5 29 (c 226 :: (List.range' 319 8).map c),
    iotaRuleSeed, iotaAbsorb 327 ((List.range' 309 8).map c) 335,
    iotaAbsorb 335 ((List.range' 319 8).map c) 343,
    need 5 82 (c 193 :: c 129 :: (List.range' 343 8).map c),
    need 5 109 [c 226, c 267, c 235], need 5 61 [c 235, c 177, c 184],
    need 5 61 [c 184, c 106, c 97], need 5 61 [c 97, c 253, c 55]]
  splits := [natural 5 273, natural 5 129, natural 5 174, child (c 5) 273 278,
    iotaLiteralRed.split 5 273, child (c 5) 273 287, iotaMajorRed.split 5 273,
    child (c 5) 273 296, child (c 5) 273 299, child (c 5 *ₑ c 302) 273 304,
    ⟨c 5 *ₑ c 303, childDifference 273 304, 307, 308⟩, ⟨c 5, iotaParamGap, 317, 318⟩]

/-- The helper judgments of the group with their own buses. -/
def helpers : List Member := [listNil, listCons, expand]

/-- The members whose providers are judgments. Their registers are checked
by `JudgmentRouting.checkInventory`. -/
def judgments : List Member := [defeq, defeqStrict, projString, iotaString]

def checkInventory (key : OracleCircuit) : Bool :=
  Normal.checkBus key 116 [listNil, listCons] && Normal.checkBus key 117 [expand] &&
  judgments.all fun m => (key.circuit.airs[m.air]?).any m.matches


-- The generated label of the candidate digest at the pin of `Char`, which
-- `LiteralTyping` does not read.
#guard (Generated.candidateDigests[752 / 16]?).map Prod.fst = some "reserved address Char"

end VLean.K.Judgment.StringRules
