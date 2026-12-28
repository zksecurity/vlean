import Proof.K.Nested.Tele.Inventory

/-! The first thirteen `np-seal-*` providers of
`crates/vlean-circuit/src/rule/nested_public/seal.rs` in the generated
candidate circuit: the checks of a member and of a constructor, the
recursion flag, and the two loops over members and constructors
(`docs/nested-public/seal.md`). All are members of AIR 242 except
`np-seal-ctorokall-step`, which is a member of AIR 254. Each member lists
every polynomial, request and range-checked value of its rule. -/

set_option autoImplicit false
namespace VLean.K.Nested.SealMembers
open Swirl
open LevelNorm (Member eq need natural)
open Judgment.Normal (record)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

def member (air sel mult bus : Nat) (message zeros : List Swirl.Expr) (reads : List Interaction)
    (splits : List LevelNorm.Split) : Member :=
  { air, selector := sel, mult, bus, message, zeros, reads, splits }

/-- A slot record (bus 7), a level record (bus 4) and an array of levels (bus 6). -/
def slotRecord (sel start : Nat) : Interaction := record sel 7 start 24
def levelRecord (sel start : Nat) : Interaction := record sel 4 start 7
def levelArray (sel start : Nat) : Interaction := record sel 6 start 6

def naturals (sel : Nat) (cols : List Nat) : List LevelNorm.Split := cols.map (natural sel)

/-- `np-seal-member`: `t` 342, the member entry `slot` 295, `nIdx` 166, `type` 368, `typeR` 377. -/
def memberOk : Member :=
  member 242 18 568 403 [c 56, c 77, c 342]
    [eq 18 353 (k 2), eq 18 103 (k 6), eq 18 104 (c 118), eq 18 128 (k 3), eq 18 129 (c 295),
     eq 18 130 (c 289), eq 18 140 (c 172), eq 18 390 (k 2), eq 18 327 (k 2), eq 18 328 (c 319)]
    [arrayRecord 18 56, arrayRecord 18 63, levelRecord 18 70, arrayRecord 18 80, levelArray 18 87,
     exprRecord 18 102, arrayRecord 18 111, exprRecord 18 118, exprRecord 18 127, arrayRecord 18 136,
     arrayRecord 18 143, arrayRecord 18 150, exprRecord 18 190, arrayRecord 18 199, arrayRecord 18 206,
     exprRecord 18 219, slotRecord 18 234, exprRecord 18 261, levelArray 18 270, arrayRecord 18 279,
     levelArray 18 289, slotRecord 18 295, levelRecord 18 319, exprRecord 18 326, arrayRecord 18 335,
     arrayRecord 18 345, exprRecord 18 352, arrayRecord 18 361, exprRecord 18 368, exprRecord 18 377,
     exprRecord 18 389,
     need 18 222 [c 56, c 77, c 213, c 187, c 172, c 99, c 96, c 175, c 157, c 181, c 160, c 169, c 178,
       c 184, c 276, c 319, c 93, c 286],
     need 18 223 [c 56, c 77, c 199, c 80, c 361, c 206, c 63, c 87, c 289, c 270, c 70, c 150, c 279,
       c 143],
     need 18 226 [c 56, c 77, c 342, c 295, c 166, c 163, c 368, c 377],
     need 18 201 [c 368, c 166 +ₑ c 172, c 345, c 352],
     need 18 228 [c 56, c 77, c 342, c 234, c 228, c 258, c 231, c 261, c 216, c 219],
     need 18 105 [c 261, c 166 +ₑ c 276, c 102], need 18 15 [c 118, c 127, c 111],
     need 18 197 [c 111, c 172, c 136], need 18 205 [c 136, c 166 +ₑ c 276],
     need 18 253 [c 56, c 77, k 0, c 386, k 0, c 377, c 389],
     need 18 199 [c 377, c 166 +ₑ c 172, c 335, c 326], need 18 202 [c 377, c 172, k 0, c 199, c 190],
     need 18 404 [c 56, c 77, c 342, c 166]]
    (naturals 18 [77, 93, 96, 99, 157, 160, 163, 166, 169, 172, 175, 178, 181, 184, 187, 213, 216, 228,
    231, 258,
      276, 286, 342, 386])

/-- `np-seal-memidx-nil`: `t` 66. -/
def idxNil : Member :=
  member 242 19 569 404 [c 56, c 63, c 66, k 0]
    []
    [arrayRecord 19 56]
    (naturals 19 [63, 66])

/-- `np-seal-memidx-step`: `t` 181, `i` 84, the binder `fv` 66 and its type 75. -/
def idxStep : Member :=
  member 242 20 570 404 [c 56, c 63, c 181, k 1 +ₑ c 84]
    [eq 20 67 (k 1), eq 20 69 (c 75), eq 20 91 (k 2)]
    [arrayRecord 20 56, exprRecord 20 66, exprRecord 20 75, exprRecord 20 90, slotRecord 20 150,
     levelRecord 20 174, arrayRecord 20 184, exprRecord 20 191, exprRecord 20 200, exprRecord 20 209,
     need 20 222 [c 56, c 63, c 141, c 138, c 123, c 105, c 102, c 126, c 108, c 132, c 111, c 120, c 129,
       c 135, c 144, c 174, c 99, c 147],
     need 20 226 [c 56, c 63, c 181, c 150, c 117, c 114, c 200, c 209],
     need 20 404 [c 56, c 63, c 181, c 84], need 20 202 [c 209, c 117 +ₑ c 123, k 0, c 184, c 191],
     need 20 8 [c 184, c 84 +ₑ c 123, c 66],
     need 20 253 [c 56, c 63, k 1, c 87, c 84 +ₑ c 123, c 75, c 90]]
    (naturals 20 [63, 84, 87, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141,
    144, 147,
      181])

/-- `np-seal-ctor`: `t` 398, `j` 163, the constructor entry `slot` 70, `nF` 195, `type` 94,
`typeR` 103, the member entry `slot` 328, `nIdx` 198, `typeR` 417. -/
def ctorOk : Member :=
  member 242 21 571 405 [c 56, c 119, c 398, c 163]
    [eq 21 139 (k 3), eq 21 140 (c 328), eq 21 141 (c 154), eq 21 430 (k 2), eq 21 376 (k 3),
     eq 21 377 (c 328), eq 21 378 (c 322), eq 21 363 (c 198 +ₑ c 204), eq 21 230 (k 3),
     eq 21 231 (c 328), eq 21 232 (c 322), eq 21 226 (c 198 +ₑ c 204)]
    [arrayRecord 21 56, arrayRecord 21 63, slotRecord 21 70, exprRecord 21 94, exprRecord 21 103,
     levelRecord 21 112, arrayRecord 21 122, exprRecord 21 129, exprRecord 21 138, arrayRecord 21 147,
     levelArray 21 154, arrayRecord 21 172, arrayRecord 21 179, arrayRecord 21 222, exprRecord 21 229,
     arrayRecord 21 238, arrayRecord 21 245, exprRecord 21 252, exprRecord 21 261, exprRecord 21 270,
     arrayRecord 21 279, arrayRecord 21 286, arrayRecord 21 293, levelArray 21 303, arrayRecord 21 312,
     levelArray 21 322, slotRecord 21 328, levelRecord 21 352, arrayRecord 21 359, exprRecord 21 366,
     exprRecord 21 375, arrayRecord 21 384, arrayRecord 21 391, arrayRecord 21 401, exprRecord 21 408,
     exprRecord 21 417, exprRecord 21 429,
     need 21 222 [c 56, c 119, c 300, c 219, c 204, c 169, c 166, c 207, c 186, c 213, c 189, c 201,
       c 210, c 216, c 309, c 352, c 160, c 319],
     need 21 223 [c 56, c 119, c 286, c 147, c 401, c 293, c 63, c 154, c 322, c 303, c 112, c 179, c 312,
       c 172],
     need 21 226 [c 56, c 119, c 398, c 328, c 198, c 192, c 408, c 417],
     need 21 227 [c 56, c 119, c 398, c 163, c 70, c 195, c 94, c 103],
     need 21 105 [c 94, c 195 +ₑ c 204, c 129], need 21 15 [c 129, c 138, c 122],
     need 21 253 [c 56, c 119, k 1, c 426, k 0, c 103, c 429],
     need 21 199 [c 103, c 195 +ₑ c 204, c 384, c 366], need 21 15 [c 366, c 375, c 359],
     need 21 197 [c 359, c 204, c 391], need 21 205 [c 391, c 195 +ₑ c 204],
     need 21 202 [c 103, c 204, k 0, c 245, c 261], need 21 202 [c 417, c 204, k 0, c 245, c 270],
     need 21 202 [c 261, c 195, c 204, c 279, c 252], need 21 15 [c 252, c 229, c 222],
     need 21 197 [c 222, c 204, c 245], need 21 198 [c 222, c 204, c 238],
     need 21 293 [c 56, c 119, k 1, c 160, c 169, c 352, c 204, c 279, c 238, k 0]]
    (naturals 21 [119, 160, 163, 166, 169, 186, 189, 192, 195, 198, 201, 204, 207, 210, 213, 216, 219,
    300, 309,
      319, 398, 426])

/-- `np-seal-recflag-nil`: `k` 69. -/
def flagNil : Member :=
  member 242 22 572 406 [c 56, c 63, c 69, k 0, k 0]
    []
    [arrayRecord 22 56, levelRecord 22 111,
     need 22 222 [c 56, c 63, c 102, c 99, c 84, c 72, c 69, c 87, c 75, c 93, c 78, c 81, c 90, c 96,
       c 105, c 111, c 66, c 108]]
    (naturals 22 [63, 66, 69, 72, 75, 78, 81, 84, 87, 90, 93, 96, 99, 102, 105, 108])

/-- `np-seal-recflag-hit`: `t` 114, `j` 108, the constructor type 87. -/
def flagHit : Member :=
  member 242 23 573 406 [c 56, c 105, c 114, c 108, k 1]
    []
    [arrayRecord 23 56, slotRecord 23 63, exprRecord 23 87, exprRecord 23 96,
     need 23 227 [c 56, c 105, c 114, c 108, c 63, c 111, c 87, c 96], need 23 184 [c 87, c 56, k 1]]
    (naturals 23 [105, 108, 111, 114])

/-- `np-seal-recflag-miss`: `t` 117, `j` 111, `acc` 56, the constructor type 90. -/
def flagMiss : Member :=
  member 242 24 574 406 [c 59, c 108, c 117, c 111, c 56]
    []
    [arrayRecord 24 59, slotRecord 24 66, exprRecord 24 90, exprRecord 24 99,
     need 24 227 [c 59, c 108, c 117, c 111, c 66, c 114, c 90, c 99], need 24 184 [c 90, c 59, k 0],
     need 24 406 [c 59, c 108, c 117, k 1 +ₑ c 111, c 56]]
    (naturals 24 [56, 108, 111, 114, 117])

/-- `np-seal-recflag-next`: `t` 99, `nCtors` 69, `acc` 56. -/
def flagNext : Member :=
  member 242 25 575 406 [c 59, c 66, c 99, c 69, c 56]
    []
    [arrayRecord 25 59, slotRecord 25 75, exprRecord 25 102, exprRecord 25 111,
     need 25 226 [c 59, c 66, c 99, c 75, c 72, c 69, c 102, c 111],
     need 25 406 [c 59, c 66, k 1 +ₑ c 99, k 0, c 56]]
    (naturals 25 [56, 66, 69, 72, 99])

/-- `np-seal-memokall-nil`. -/
def membersNil : Member :=
  member 242 26 576 414 [c 56, c 63, k 0]
    []
    [arrayRecord 26 56]
    (naturals 26 [63])

/-- `np-seal-memokall-step`: `t` 66. -/
def membersStep : Member :=
  member 242 27 577 414 [c 56, c 63, k 1 +ₑ c 66]
    []
    [arrayRecord 27 56, need 27 414 [c 56, c 63, c 66], need 27 403 [c 56, c 63, c 66]]
    (naturals 27 [63, 66])

/-- `np-seal-ctorokall-nil`. -/
def ctorsNil : Member :=
  member 242 28 578 415 [c 56, c 63, k 0, k 0]
    []
    [arrayRecord 28 56]
    (naturals 28 [63])

/-- `np-seal-ctorokall-next`: `t` 96, `nCtors` 66. -/
def ctorsNext : Member :=
  member 242 29 579 415 [c 56, c 63, k 1 +ₑ c 96, k 0]
    []
    [arrayRecord 29 56, slotRecord 29 72, exprRecord 29 99, exprRecord 29 108,
     need 29 226 [c 56, c 63, c 96, c 72, c 69, c 66, c 99, c 108], need 29 415 [c 56, c 63, c 96, c 66]]
    (naturals 29 [63, 66, 69, 96])

/-- `np-seal-ctorokall-step`: `t` 40, `j` 37. -/
def ctorsStep : Member :=
  member 254 2 132 415 [c 27, c 34, c 40, k 1 +ₑ c 37]
    []
    [arrayRecord 2 27, need 2 415 [c 27, c 34, c 40, c 37], need 2 405 [c 27, c 34, c 40, c 37]]
    (naturals 2 [34, 37, 40])

/-! ### The buses -/

def memberMembers : List Member := [memberOk]
def idxMembers : List Member := [idxNil, idxStep]
def ctorMembers : List Member := [ctorOk]
def flagMembers : List Member := [flagNil, flagHit, flagMiss, flagNext]
def membersMembers : List Member := [membersNil, membersStep]
def ctorsMembers : List Member := [ctorsNil, ctorsStep, ctorsNext]

/-- The six buses of these rules with their complete provider lists. -/
def buses : List (Nat × List Member) :=
  [(403, memberMembers), (404, idxMembers), (405, ctorMembers), (406, flagMembers),
    (414, membersMembers), (415, ctorsMembers)]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rows) => Judgment.Normal.checkBus key bus rows

theorem checkedBus {key : OracleCircuit} (checked : checkInventory key = true)
    {bus : Nat} {rows : List Member} (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked _ listed

theorem rule_count : (buses.flatMap (·.2)).length = 13 := rfl

end VLean.K.Nested.SealMembers
