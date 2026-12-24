import Proof.K.Family.Recursive.Inventory

/-! Layout of the two rows of AIR 212 that state a constructor of a staged
block, docs/rules.md §9.3. Column 1 selects `family-ctor`. Column 0 selects
`adm-family`, whose only part here is the context that it provides on bus 70
to the constructor rows of its member.

Rust: `crates/vlean-circuit/src/rule/family.rs`, `Rule::family_constructor`,
`Rule::family_minor` and `Rule::family_context`. The lists name what the
proofs read, in the form in which the exported AIR has it. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructor
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record tagTests childDifference previous)
open Nested.Apps (exprRecord arrayRecord)
open Nested.Occur (splitAt)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def cols (start width : Nat) : List Swirl.Expr := (List.range' start width).map c

/-- The context of a constructor row: the family key, the slots of the type
and its recursor, the member's position and first minor, the arrays of its
constructors, all minors and its right-hand sides, the applied constants, the
result universe, the elimination flag, the axiom set, the two ranks, the index
count and the root digest. -/
def contextMessage : List Swirl.Expr :=
  [c 31, c 338, c 279, c 409, c 286, c 259, c 38, c 293, c 148, c 269, c 96, c 243, c 402, c 151,
    c 250, c 320, c 329, c 199, c 206, c 20, c 317, c 424, c 266] ++ cols 431 8

/-- `family-ctor`. Slot 166 is the constructor, 169 its type, 190 the type at
the block's levels, 2 the type of that type and 415 its sort. The arrays are
fields 113, domains 103, parameter domains 272, result indices 361, hypotheses
141, calls 62 and recursive fields 345. The result is 352, the minor 209 and
the right-hand side 368. The ranks are 444, 450, 456, 453 and 465 for the
premises [0] to [4], 317 for `ready` and 424 for the row. -/
def ctorRow : Member where
  air := 212
  selector := 1
  mult := 784
  bus := 71
  message := contextMessage ++
    [k 1 +ₑ c 163, c 570, c 160 +ₑ c 478 +ₑ c 566 *ₑ k (-1), c 567, c 568] ++
    cols 514 8 ++ cols 556 8
  zeros :=
    [eq 1 167 (k 5), eq 1 168 (c 40), eq 1 88 (k 3), eq 1 89 (c 166), on 1 (c 442),
     eq 1 416 (k 2)] ++ tagTests 1 (c 2 +ₑ c 415 *ₑ k (-1)) 447 448 ++
    [on 1 (k 1 +ₑ c 447 *ₑ k (-1) -ₑ c 449), eq 1 79 (k 3), eq 1 80 (c 166), eq 1 81 (c 409),
     eq 1 276 (c 283), eq 1 210 (k 1), eq 1 212 (c 234), on 1 (c 346 *ₑ c 362 -ₑ c 459),
     eq 1 459 (c 460), on 1 (c 460 *ₑ (k (-1) +ₑ c 460)), eq 1 226 (k 4), eq 1 227 (c 11),
     eq 1 228 (c 69), on 1 (c 461 *ₑ (k (-1) +ₑ c 461)),
     on 1 (c 461 *ₑ (c 119 +ₑ c 292 *ₑ k (-1)) -ₑ c 462), on 1 (c 160 *ₑ (k (-1) +ₑ c 160))]
  reads :=
    [exprRecord 1 2, exprRecord 1 11, arrayRecord 1 31, record 1 7 38 24, arrayRecord 1 62,
     exprRecord 1 69, exprRecord 1 78, exprRecord 1 87, arrayRecord 1 96, arrayRecord 1 103,
     arrayRecord 1 113, arrayRecord 1 120, arrayRecord 1 127, arrayRecord 1 134, arrayRecord 1 141,
     exprRecord 1 151, record 1 7 166 24, exprRecord 1 190, exprRecord 1 209, arrayRecord 1 218,
     exprRecord 1 225, exprRecord 1 234, arrayRecord 1 243, exprRecord 1 250, arrayRecord 1 259,
     arrayRecord 1 272, arrayRecord 1 279, arrayRecord 1 286, exprRecord 1 329, arrayRecord 1 338,
     arrayRecord 1 345, exprRecord 1 352, arrayRecord 1 361, exprRecord 1 368, arrayRecord 1 377,
     exprRecord 1 384, exprRecord 1 393, arrayRecord 1 402, LevelNorm.array 1 409,
     exprRecord 1 415, need 1 70 contextMessage, need 1 8 [c 96, c 163, c 87],
     need 1 8 [c 402, c 163, c 368], need 1 8 [c 243, c 163 +ₑ c 269, c 209],
     need 1 18 [c 169, c 2, c 444], ⟨20, [c 2, c 415, c 450], c 1 *ₑ c 449, 1⟩,
     need 1 12 [c 169, c 409, c 190], need 1 60 [c 279, c 113, c 127], need 1 64 [c 127, k 0],
     need 1 60 [c 272, c 103, c 120],
     need 1 76 [c 190, c 31, c 279, k 1, k 0, c 127, c 120, c 352, c 453],
     need 1 58 [c 352, c 31, c 148, c 409, c 279, c 266],
     need 1 66 [c 31, c 113, c 103, c 361, c 199, c 110, c 456], need 1 64 [c 113, c 292],
     need 1 60 [c 279, c 361, c 134], need 1 61 [c 151, c 134, c 352],
     need 1 61 [c 78, c 127, c 69], ⟨164, [c 345, c 361], c 1 *ₑ c 460, 1⟩,
     need 1 61 [c 250, c 361, c 11], need 1 60 [c 113, c 141, c 218],
     need 1 62 [c 225, c 218, c 234], need 1 64 [c 141, c 292 +ₑ c 462],
     need 1 69 [c 31, c 338, c 279, c 409, c 286, c 259, c 292 +ₑ c 462, c 113, c 103, c 141, c 62,
       c 345, c 160, c 465],
     need 1 60 [c 286, c 113, c 377], need 1 61 [c 209, c 113, c 384],
     need 1 61 [c 384, c 62, c 393], need 1 63 [c 393, c 377, c 368],
     need 1 150 [c 329, c 286, c 361, c 69, c 377, c 368, c 424]]
  splits :=
    [natural 1 148, natural 1 163, natural 1 266, natural 1 269, natural 1 317, natural 1 424,
     splitAt 1 (childDifference 424 444) 445,
     ⟨c 1 *ₑ c 449, childDifference 424 450, 451, 452⟩,
     splitAt 1 (childDifference 424 453) 454, splitAt 1 (childDifference 424 456) 457,
     splitAt 1 (childDifference 424 465) 466,
     splitAt 1 (c 119 *ₑ k (-1) +ₑ c 292 +ₑ c 462 *ₑ k 2) 463,
     splitAt 1 (c 317 +ₑ c 444 *ₑ k (-1)) 468, splitAt 1 (c 317 +ₑ c 450 *ₑ k (-1)) 470,
     splitAt 1 (c 317 +ₑ c 456 *ₑ k (-1)) 472, splitAt 1 (c 317 +ₑ c 453 *ₑ k (-1)) 474,
     splitAt 1 (c 317 +ₑ c 465 *ₑ k (-1)) 476]

/-- The provider of the context: the row that also provides `FamilyTarget`. -/
def memberRow : Member :=
  { Recursive.target with
    mult := 779
    bus := 70
    message := [c 22, c 296, c 219, c 348, c 226, c 202, c 29, c 233, c 89, c 216, c 62, c 159,
      c 334,
      c 92, c 166, c 269, c 287, c 117, c 124, c 11, c 257, c 372, c 114] ++ cols 425 8 }

def checkContext (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 70 [memberRow]

/-- The key has the constructor row, and only `adm-family` provides its context. -/
def checkInventory (key : OracleCircuit) : Bool :=
  (key.circuit.airs[212]?).any ctorRow.matches && checkContext key

theorem checkInventory_context {key : OracleCircuit} (checked : checkInventory key = true) :
    checkContext key = true :=
  (Bool.and_eq_true_iff.mp checked).2

end VLean.K.Family.Constructor
