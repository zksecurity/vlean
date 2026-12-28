import Proof.K.Family.Tele.Inventory

/-! The rule `adm-family` of docs/rules.md §9.3 in the exported key: selector
0 of AIR 212. The lists below hold the polynomials, requests and range checks
that fix the member's former and recursor type. The rows for the seal's
chains, the names, the digests and the publication are not listed. The two
`ClosePi` rules of AIR 218, which close a term over local variables, are
listed as well.

Rust: `Rule::family_admission` and `Rule::family_rec_shape` in
`crates/vlean-circuit/src/rule/family.rs`, and `Rule::construction` in
`crates/vlean-circuit/src/rule.rs`. -/

set_option autoImplicit false
namespace VLean.K.Family.Member
open Swirl
open LevelNorm (Split on eq need natural)
open Judgment.Normal (record childDifference previous checkBus)
open Nested.Apps (exprRecord arrayRecord)
open Tele (gated gatedSplit gatedEq bitPoly no optional)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ### The member, AIR 212 -/

/-- The equations between columns. The stored records are

* 29 and 233, the slots of the type and of its recursor,
* 22, 219, 226, 202 and 348, the block, the parameters, the prefix, the
  motives and the universe array that all members share,
* 101 and 92, the entry of the block and the type at the shared universes,
* 354, 341, 79, 69 and 363, the opened type, the shared parameters, the
  opened variables, their domains and the rest of the type,
* 110, 325 and 117, the indices, the result sort and the block's level,
* 166, 184 and 175, the motive, the last binder of its type and its sort,
* 127, 150, 143 and 136, the major premise, its type, the array that holds
  it alone and the indices followed by it,
* 53 and 278, the recursor's result and its closure over 136,
* 86, the K flag. -/
def memberZeros : List Swirl.Expr :=
  [eq 0 30 (k 4), eq 0 234 (k 6), bitPoly 0 124, eq 0 235 (c 31 +ₑ c 124),
    eq 0 102 (k 3), eq 0 103 (c 29), on 0 (c 380), eq 0 352 (c 31),
    eq 0 93 (k 3), eq 0 94 (c 29), eq 0 95 (c 348), eq 0 326 (k 2), eq 0 327 (c 318)] ++
    optional 0 (c 117 *ₑ k (-1) +ₑ c 318) 387 389 ++
    Judgment.Normal.tagTests 0 (c 89) 390 391 ++
    [eq 0 390 (c 392), (c 0 *ₑ c 392) *ₑ c 342, gatedEq 0 (no 392) (c 341) (c 219)] ++
    optional 0 (c 325 *ₑ k (-1) +ₑ c 363) 396 398 ++
    Judgment.Normal.tagTests 0 (k (-1) +ₑ c 26) 458 459 ++
    [on 0 (c 462 *ₑ c 458 -ₑ c 463), on 0 (c 122 *ₑ c 463 -ₑ c 464), eq 0 86 (c 464),
      eq 0 167 (k 1), eq 0 169 (c 193), eq 0 128 (k 1), eq 0 130 (c 150),
      eq 0 176 (k 2), eq 0 471 (c 124), on 0 (c 472), eq 0 185 (k 6), eq 0 186 (c 150),
      eq 0 187 (c 175), eq 0 54 (k 4), eq 0 55 (c 2), eq 0 56 (c 127), eq 0 144 (k 1),
      eq 0 146 (c 127), eq 0 147 (k 1), eq 0 261 (k 2)]

def memberReads : List Interaction :=
  [arrayRecord 0 22, record 0 7 29 24, exprRecord 0 53, arrayRecord 0 79, exprRecord 0 92,
    exprRecord 0 101, arrayRecord 0 110, record 0 4 117 7, exprRecord 0 127, arrayRecord 0 143,
    exprRecord 0 166, exprRecord 0 175, exprRecord 0 184, arrayRecord 0 219, arrayRecord 0 226,
    record 0 7 233 24, exprRecord 0 260, exprRecord 0 325, arrayRecord 0 341, record 0 6 348 6,
    need 0 8 [c 22, c 89, c 101], need 0 6 [c 104, c 377, c 378, c 379, c 380, c 381],
    need 0 8 [c 202, c 89, c 166], need 0 65 [c 22, c 29, c 372, c 76], need 0 48 [c 348, c 124],
    need 0 12 [c 32, c 348, c 354], gated 0 389 142 [c 318, c 209], gated 0 389 142 [c 117, c 209],
    need 0 60 [c 219, c 110, c 79], need 0 64 [c 79, k 0],
    need 0 76 [c 354, c 22, c 341, k 0, k 1 +ₑ c 223, c 79, c 69, c 363, c 393],
    gated 0 398 20 [c 363, c 325, c 399], need 0 64 [c 110, c 232],
    need 0 61 [c 92, c 79, c 150], need 0 4 [c 177, c 471, c 472, c 473, c 474, c 475, c 476],
    need 0 62 [c 184, c 110, c 193], need 0 61 [c 166, c 110, c 2], need 0 60 [c 110, c 143, c 136],
    need 0 62 [c 53, c 136, c 278], need 0 62 [c 278, c 226, c 236],
    need 0 18 [c 236, c 260, c 477]]

/-- The ranks 393 and 399 of the former's checks are at most `ready` (257),
and the rank 477 of the recursor's check is below the last rank (372). The
depths of the motive and of the major premise lie above the variables that
they follow. -/
def memberSplits : List Split :=
  [natural 0 89, natural 0 124, natural 0 257, natural 0 372,
    ⟨c 0, childDifference 372 393, 394, 395⟩,
    gatedSplit 0 (c 398) (childDifference 372 399) 400,
    ⟨c 0, c 257 +ₑ c 393 *ₑ k (-1), 402, 403⟩, ⟨c 0, c 257 +ₑ c 399 *ₑ k (-1), 404, 405⟩,
    ⟨c 0, c 168 +ₑ c 225 *ₑ k (-1), 465, 466⟩, ⟨c 0, c 129 +ₑ c 232 *ₑ k (-1), 467, 468⟩,
    ⟨c 0, c 85 *ₑ k (-1) +ₑ c 129, 469, 470⟩, ⟨c 0, childDifference 372 477, 478, 479⟩]

/-- The row as the provider of `FamilyTarget`. -/
def member : LevelNorm.Member where
  air := 212
  selector := 0
  mult := 780
  bus := 74
  message := [c 22, c 296, c 219, c 348, c 226, c 202, c 89, c 92, c 166, c 269, c 114]
  zeros := memberZeros
  reads := memberReads
  splits := memberSplits

/-- The same row as the provider of `FamilyContext`, which the constructor
rows of the member request. -/
def memberContext : LevelNorm.Member :=
  { member with
    mult := 779
    bus := 70
    message := [c 22, c 296, c 219, c 348, c 226, c 202, c 29, c 233, c 89, c 216, c 62, c 159,
      c 334, c 92, c 166, c 269, c 287, c 117, c 124, c 11, c 257, c 372, c 114] ++
      (List.range' 425 8).map c }

/-! ### Closing over local variables, AIR 218 -/

/-- `pi-nil`: the term 16 has no loose variable, and the array 25 is empty. -/
def closeNil : LevelNorm.Member where
  air := 218
  selector := 0
  mult := 103
  bus := 62
  message := [c 16, c 25, c 16]
  zeros := [on 0 (c 26), on 0 (c 21)]
  reads := [exprRecord 0 16, arrayRecord 0 25]
  splits := []

/-- `pi-snoc`: the array 94 extends 69 by the variable 85, of depth 41 and
type 16. The body 32 abstracts the variable in the term 44, and the product
76 over it is closed over the rest into 60. -/
def closeSnoc : LevelNorm.Member where
  air := 218
  selector := 1
  mult := 104
  bus := 62
  message := [c 44, c 94, c 60]
  zeros := [eq 1 95 (k 1), eq 1 96 (c 69), eq 1 97 (c 85), eq 1 86 (k 1), eq 1 87 (c 41),
    eq 1 88 (c 16), on 1 (c 54), eq 1 26 (k 1), eq 1 27 (c 53), eq 1 28 (c 85), eq 1 77 (k 6),
    eq 1 78 (c 16), eq 1 79 (c 32), on 1 (c 49), on 1 (c 65)]
  reads := [arrayRecord 1 25, exprRecord 1 32, exprRecord 1 44, arrayRecord 1 53, exprRecord 1 60,
    exprRecord 1 76, exprRecord 1 85, arrayRecord 1 94, need 1 11 [c 44, c 25, c 41, k 0, c 32],
    need 1 62 [c 76, c 69, c 60]]
  splits := [⟨c 1, c 38 *ₑ k (-1) +ₑ c 41, 101, 102⟩]

/-! ### Checks -/

def checkMember (key : OracleCircuit) : Bool :=
  checkBus key 74 [member] && checkBus key 70 [memberContext]

def checkClose (key : OracleCircuit) : Bool := checkBus key 62 [closeNil, closeSnoc]

/-- The buses that this development interprets. The other requests of the
row use inventories that are checked elsewhere. -/
def checkInventory (key : OracleCircuit) : Bool := checkMember key && checkClose key

end VLean.K.Family.Member
