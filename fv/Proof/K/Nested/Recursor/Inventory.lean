import Proof.K.Nested.Tele.Inventory

/-! The `recursor` providers of
`crates/vlean-circuit/src/rule/nested_public/recursor.rs` in the generated
candidate circuit. All are members of AIR 247 except the step of NpResAll,
which is a member of AIR 250. Each member lists every polynomial, request and
range-checked value of its rule.

The ten rules of NpRecOk are five cases of the class (`outside`, `many`, `members`,
`prop`, `fields`), each with the generated type equal by id or compared. They
share one row, whose recursor entry is stored 27 columns later in the `fields`
case. -/

set_option autoImplicit false
namespace VLean.K.Nested.Recursor
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record tagTests)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def member (air sel mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List LevelNorm.Split) : Member :=
  { air, selector := sel, mult, bus, message, zeros, reads, splits }

/-- A level record (bus 4) and an array of levels (bus 6). -/
def levelRecord (sel start : Nat) : Interaction := record sel 4 start 7
def levelArray (sel start : Nat) : Interaction := record sel 6 start 6

def naturals (sel : Nat) (cols : List Nat) : List LevelNorm.Split := cols.map (natural sel)

/-- `value ≠ 0`: the is-zero gadget at `bit`, with the bit zero. -/
def nonzero (sel : Nat) (value : Swirl.Expr) (bit : Nat) : List Swirl.Expr :=
  tagTests sel value bit (bit + 1) ++ [on sel (c bit)]

/-! ### NpRecOk -/

/-- The five cases of a recursor's class. -/
inductive Case
  | outside | many | members | prop | fields
  deriving DecidableEq

/-- The column offset of the recursor entry. -/
def Case.shift : Case → Nat
  | .fields => 27
  | _ => 0

/-- The conditions on the class which select the case. -/
def Case.zeros (sel : Nat) : Case → List Swirl.Expr
  | .outside => [on sel (c 80), eq sel 216 (c 122)]
  | .many => nonzero sel (c 80) 230 ++ [eq sel 216 (k (-1) +ₑ c 80)] ++ nonzero sel (k (-1) +ₑ c 83) 232
  | .members => nonzero sel (c 80) 230 ++ [eq sel 216 (k (-1) +ₑ c 80), eq sel 83 (k 1)] ++
      nonzero sel (k (-1) +ₑ c 122) 232
  | .prop => nonzero sel (c 80) 230 ++
      [eq sel 216 (k (-1) +ₑ c 80), eq sel 83 (k 1), eq sel 122 (k 1), on sel (c 119)]
  | .fields => nonzero sel (c 80) 257 ++
      [eq sel 243 (k (-1) +ₑ c 80), eq sel 83 (k 1), eq sel 122 (k 1), eq sel 119 (k 1)] ++
      nonzero sel (c 183) 259

/-- The entry of the class's first constructor, read in the last case only. -/
def Case.reads (sel : Nat) : Case → List Interaction
  | .fields => [record sel 7 186 24, need sel 233 [c 27, c 95, c 92, k 0, c 186, c 183]]
  | _ => []

def Case.naturals : Case → List Nat
  | .fields => [183]
  | _ => []

/-- The requests of every NpRecOk row, with the entry's columns `o` later. -/
def recReads (sel o : Nat) : List Interaction :=
  [arrayRecord sel 27, arrayRecord sel 34, exprRecord sel 41, record sel 7 50 24, levelArray sel 74,
    exprRecord sel 101, exprRecord sel 110, levelRecord sel 164, exprRecord sel 174,
    record sel 7 (192 + o) 24, exprRecord sel (219 + o),
    need sel 228 [c 27, c 95, c (189 + o), c (192 + o), c (183 + o), c (216 + o), c (186 + o),
      c (219 + o), c 92, c 110],
    need sel 222 [c 27, c 95, c 155, c 152, c 137, c 125, c 122, c 140, c 128, c 146, c 131, c 134,
      c 143, c 149, c 158, c 164, c 119, c 161],
    need sel 232 [c 27, c 95, c 92, c 50, c 74, c 34, c 89, c 86, c 80, c 83, c 41],
    need sel 253 [c 27, c 95, k 3, c 171, k 0, c (219 + o), c 174],
    need sel 365 [c 27, c 95, c 92, c 110], need sel 194 [c 110, k 0], need sel 195 [c 110],
    need sel 190 [c 110, k 0, c 125 +ₑ c 152],
    need sel 253 [c 27, c 95, k 3, c 98, k 0, c 110, c 101],
    need sel 267 [c 27, c 95, k 3, k 0, c (219 + o), c 110],
    need sel 376 [c 27, c 95, c (189 + o), c (186 + o)], need sel 378 [c 27, c 95, c (189 + o)]]

def recZeros (sel o : Nat) : List Swirl.Expr :=
  [eq sel 175 (k 2), eq sel 102 (k 2), eq sel 158 (c 137 +ₑ c 146),
    on sel ((c 158 +ₑ c (183 + o)) -ₑ (c 86 +ₑ c 158)), eq sel (186 + o) (c 83)]

def recNaturals (o : Nat) : List Nat :=
  [80, 83, 86, 89, 92, 95, 98, 119, 122, 125, 128, 131, 134, 137, 140, 143, 146, 149, 152, 155, 158,
    161, 171, 183 + o, 186 + o, 189 + o, 216 + o]

/-- The rule of case `q`: `same` tells whether the two types have one id. -/
def recRow (sel : Nat) (q : Case) (same : Bool) : Member :=
  let o := q.shift
  member 247 sel (367 + sel) 374 [c 27, c 95, c (189 + o)]
    (recZeros sel o ++ q.zeros sel ++ if same then [eq sel (219 + o) (c 110)] else [])
    (recReads sel o ++ q.reads sel ++ if same then [] else [need sel 379 [c 27, c 95, c (189 + o)]])
    (naturals sel (recNaturals o ++ q.naturals) ++
      [⟨c sel, (k (-1) +ₑ (c 92 *ₑ k (-1))) +ₑ c 131, 228 + o, 229 + o⟩])

/-! ### The rules below a recursor -/

def shapeNil : Member :=
  member 247 10 377 376 [c 27, c 34, c 37, k 0]
    []
    [arrayRecord 10 27]
    (naturals 10 [34, 37])

def shapeStep : Member :=
  member 247 11 378 376 [c 27, c 61, c 94, (k 1 +ₑ c 82)]
    []
    [arrayRecord 11 27, record 11 7 37 24, exprRecord 11 64, exprRecord 11 73, exprRecord 11 97,
     record 11 7 106 24, exprRecord 11 133,
     need 11 229 [c 27, c 61, c 94, c 82, c 37, c 91, c 97, c 64],
     need 11 228 [c 27, c 61, c 94, c 106, c 85, c 130, c 88, c 133, c 34, c 73],
     need 11 376 [c 27, c 61, c 94, c 82], need 11 233 [c 27, c 61, c 34, c 82, c 37, c 91]]
    (naturals 11 [34, 61, 82, 85, 88, 91, 94, 130])

def keysNil : Member :=
  member 247 12 379 377 [c 27, c 34, c 40, c 37, k 0]
    []
    [arrayRecord 12 27]
    (naturals 12 [34, 37, 40])

def keysStep : Member :=
  member 247 13 380 377 [c 27, c 82, c 115, c 103, (k 1 +ₑ c 106)]
    (nonzero 13 (c 34 +ₑ (c 58 *ₑ k (-1))) 136)
    [arrayRecord 13 27, record 13 7 34 24, record 13 7 58 24, exprRecord 13 85, exprRecord 13 94,
     exprRecord 13 118, exprRecord 13 127,
     need 13 229 [c 27, c 82, c 115, c 103, c 34, c 109, c 118, c 85],
     need 13 229 [c 27, c 82, c 115, c 106, c 58, c 112, c 127, c 94],
     need 13 377 [c 27, c 82, c 115, c 103, c 106]]
    (naturals 13 [82, 103, 106, 109, 112, 115])

def nestedPlain : Member :=
  member 247 14 381 378 [c 27, c 95, c 113]
    (nonzero 14 (c 80) 152)
    [arrayRecord 14 27, arrayRecord 14 34, exprRecord 14 41, record 14 7 50 24, levelArray 14 74,
     exprRecord 14 98, record 14 7 116 24, exprRecord 14 143,
     need 14 228 [c 27, c 95, c 113, c 116, c 107, c 140, c 110, c 143, c 92, c 98],
     need 14 232 [c 27, c 95, c 92, c 50, c 74, c 34, c 89, c 86, c 80, c 83, c 41]]
    (naturals 14 [80, 83, 86, 89, 92, 95, 107, 110, 113, 140])

def nestedAux : Member :=
  member 247 15 382 378 [c 34, c 134, c 240]
    [on 15 (c 103), eq 15 42 (k 6), eq 15 43 (c 118), eq 15 199 (k 3), eq 15 201 (c 97),
     eq 15 54 (c 220)]
    [arrayRecord 15 27, arrayRecord 15 34, exprRecord 15 41, arrayRecord 15 50, arrayRecord 15 57,
     exprRecord 15 64, record 15 7 73 24, levelArray 15 97, exprRecord 15 118, arrayRecord 15 127,
     exprRecord 15 137, levelRecord 15 191, exprRecord 15 198, levelArray 15 207, arrayRecord 15 213,
     arrayRecord 15 226, arrayRecord 15 233, record 15 7 243 24, exprRecord 15 270,
     need 15 228 [c 34, c 134, c 240, c 243, c 220, c 267, c 223, c 270, c 115, c 137],
     need 15 222 [c 34, c 134, c 182, c 179, c 164, c 152, c 149, c 167, c 155, c 173, c 158,
       c 161, c 170, c 176, c 185, c 191, c 146, c 188],
     need 15 232 [c 34, c 134, c 115, c 73, c 97, c 57, c 112, c 109, c 103, c 106, c 64],
     need 15 175 [k 6, c 185, k 0, k 0, c 127, c 207, c 57, c 226],
     need 15 199 [c 270, (c 185 +ₑ c 220), c 233, c 41], need 15 15 [c 118, c 198, c 27],
     need 15 175 [k 2, c 220, k 0, k 0, c 127, c 207, c 226, c 213], need 15 205 [c 50, c 220],
     need 15 60 [c 213, c 50, c 27]]
    (naturals 15 [103, 106, 109, 112, 115, 134, 146, 149, 152, 155, 158, 161, 164, 167, 170, 173,
      176, 179, 182, 185, 188, 220, 223, 240, 267])

def recTy : Member :=
  member 247 16 383 379 [c 27, c 37, c 135]
    [eq 16 121 (k 2)]
    [arrayRecord 16 27, arrayRecord 16 40, exprRecord 16 47, exprRecord 16 56, levelRecord 16 110,
     exprRecord 16 120, arrayRecord 16 138, record 16 7 145 24, exprRecord 16 169,
     exprRecord 16 184,
     need 16 228 [c 27, c 37, c 135, c 145, c 129, c 181, c 132, c 184, c 34, c 56],
     need 16 222 [c 27, c 37, c 101, c 98, c 83, c 71, c 68, c 86, c 74, c 92, c 77, c 80, c 89,
       c 95, c 104, c 110, c 65, c 107],
     need 16 194 [c 184, k 0], need 16 195 [c 184], need 16 190 [c 184, k 0, (c 71 +ₑ c 98)],
     need 16 195 [c 56], need 16 253 [c 27, c 37, k 4, c 117, k 0, c 184, c 120],
     need 16 202 [c 184, ((k 1 +ₑ c 104) +ₑ c 129), k 0, c 138, c 169],
     need 16 202 [c 56, ((k 1 +ₑ c 104) +ₑ c 129), k 0, c 40, c 47],
     need 16 380 [c 27, c 37, c 135, ((k 1 +ₑ c 104) +ₑ c 129)],
     need 16 268 [c 27, c 37, k 4, c 178, ((k 1 +ₑ c 104) +ₑ c 129), c 169, c 47]]
    (naturals 16 [34, 37, 65, 68, 71, 74, 77, 80, 83, 86, 89, 92, 95, 98, 101, 104, 107, 117, 129,
      132, 135, 178, 181])

def domNil : Member :=
  member 247 17 384 380 [c 27, c 34, c 37, k 0]
    []
    [arrayRecord 17 27]
    (naturals 17 [34, 37])

def domStep : Member :=
  member 247 18 385 380 [c 27, c 37, c 126, (k 1 +ₑ c 117)]
    [eq 18 185 (k 1), eq 18 194 (k 1)]
    [arrayRecord 18 27, arrayRecord 18 40, exprRecord 18 47, exprRecord 18 56, levelRecord 18 110,
     arrayRecord 18 129, record 18 7 136 24, exprRecord 18 160, exprRecord 18 175,
     exprRecord 18 184, exprRecord 18 193,
     need 18 228 [c 27, c 37, c 126, c 136, c 120, c 172, c 123, c 175, c 34, c 56],
     need 18 222 [c 27, c 37, c 101, c 98, c 83, c 71, c 68, c 86, c 74, c 92, c 77, c 80, c 89,
       c 95, c 104, c 110, c 65, c 107],
     need 18 380 [c 27, c 37, c 126, c 117],
     need 18 202 [c 175, ((k 1 +ₑ c 104) +ₑ c 120), k 0, c 129, c 160],
     need 18 202 [c 56, ((k 1 +ₑ c 104) +ₑ c 120), k 0, c 40, c 47],
     need 18 8 [c 129, c 117, c 184], need 18 8 [c 40, c 117, c 193],
     need 18 268 [c 27, c 37, k 4, c 169, c 117, c 187, c 196]]
    (naturals 18 [34, 37, 65, 68, 71, 74, 77, 80, 83, 86, 89, 92, 95, 98, 101, 104, 107, 117, 120,
      123, 126, 169, 172])

def agree : Member :=
  member 247 22 389 381 [c 27, c 58, c 140, c 134]
    []
    [arrayRecord 22 27, record 22 7 34 24, exprRecord 22 61, levelRecord 22 127, exprRecord 22 143,
     exprRecord 22 152, exprRecord 22 161,
     need 22 229 [c 27, c 58, c 140, c 134, c 34, c 137, c 143, c 61],
     need 22 222 [c 27, c 58, c 118, c 115, c 100, c 88, c 85, c 103, c 91, c 109, c 94, c 97,
       c 106, c 112, c 121, c 127, c 82, c 124],
     need 22 194 [c 143, k 0], need 22 195 [c 143], need 22 190 [c 143, k 0, (c 88 +ₑ c 115)],
     need 22 195 [c 61], need 22 253 [c 27, c 58, k 4, c 70, k 0, c 143, c 161],
     need 22 253 [c 27, c 58, k 4, c 73, k 0, c 61, c 152],
     need 22 268 [c 27, c 58, k 4, c 76, k 0, c 161, c 152],
     need 22 268 [c 27, c 58, k 4, c 79, k 0, c 143, c 61]]
    (naturals 22 [58, 70, 73, 76, 79, 82, 85, 88, 91, 94, 97, 100, 103, 106, 109, 112, 115, 118,
      121, 124, 134, 137, 140])

def resNil : Member :=
  member 247 21 388 382 [c 27, c 34, c 43, c 37, c 46, c 40]
    [eq 21 50 (c 40)]
    [arrayRecord 21 27, arrayRecord 21 46]
    (naturals 21 [34, 37, 40, 43])

def resStep : Member :=
  member 250 3 74 382 [c 13, c 20, c 29, c 26, c 32, c 23]
    []
    [exprRecord 3 4, arrayRecord 3 13, arrayRecord 3 32,
     need 3 382 [c 13, c 20, c 29, c 26, c 32, (k 1 +ₑ c 23)], need 3 8 [c 32, c 23, c 4],
     need 3 399 [c 13, c 20, k 2, c 4]]
    (naturals 3 [20, 23, 26, 29])

def stepNil : Member :=
  member 247 23 390 383 [c 27, c 34, k 0, k 0]
    []
    [arrayRecord 23 27]
    (naturals 23 [34])

def stepRule : Member :=
  member 247 24 391 383 [c 27, c 34, c 40, (k 1 +ₑ c 37)]
    []
    [arrayRecord 24 27, need 24 383 [c 27, c 34, c 40, c 37], need 24 375 [c 27, c 34, c 40, c 37]]
    (naturals 24 [34, 37, 40])

def stepNext : Member :=
  member 247 25 392 383 [c 27, c 37, (k 1 +ₑ c 58), k 0]
    [eq 25 49 (c 55)]
    [arrayRecord 25 27, exprRecord 25 40, record 25 7 61 24, exprRecord 25 88,
     need 25 228 [c 27, c 37, c 58, c 61, c 52, c 85, c 55, c 88, c 34, c 40],
     need 25 383 [c 27, c 37, c 58, c 49], need 25 374 [c 27, c 37, c 58]]
    (naturals 25 [34, 37, 49, 52, 55, 58, 85])

def done : Member :=
  member 247 26 393 384 [c 27, c 34]
    []
    [arrayRecord 26 27, levelRecord 26 82,
     need 26 222 [c 27, c 34, c 73, c 70, c 55, c 43, c 40, c 58, c 46, c 64, c 49, c 52, c 61,
       c 67, c 76, c 82, c 37, c 79],
     need 26 383 [c 27, c 34, c 58, k 0]]
    (naturals 26 [34, 37, 40, 43, 46, 49, 52, 55, 58, 61, 64, 67, 70, 73, 76, 79])

/-! ### NpRuleOk -/

def ruleReads (sel : Nat) : List Interaction :=
  [arrayRecord sel 27, levelRecord sel 34, arrayRecord sel 41, levelArray sel 48, arrayRecord sel 54,
    arrayRecord sel 61, arrayRecord sel 68, arrayRecord sel 75, levelArray sel 82, arrayRecord sel 88,
    levelArray sel 95, arrayRecord sel 101, arrayRecord sel 108, record sel 7 118 24, exprRecord sel 145,
    exprRecord sel 154, exprRecord sel 163, levelRecord sel 217, exprRecord sel 227, exprRecord sel 251,
    arrayRecord sel 260, arrayRecord sel 267, exprRecord sel 274, record sel 7 283 24,
    exprRecord sel 310, record sel 7 325 24, exprRecord sel 349, exprRecord sel 358,
    need sel 229 [c 108, c 142, c 248, c 236, c 118, c 245, c 274, c 154],
    need sel 228 [c 108, c 142, c 248, c 283, c 239, c 307, c 242, c 310, c 115, c 163],
    need sel 222 [c 108, c 142, c 208, c 205, c 190, c 178, c 175, c 193, c 181, c 199, c 184, c 187,
      c 196, c 202, c 211, c 217, c 172, c 214],
    need sel 223 [c 108, c 142, c 68, c 41, c 101, c 75, c 27, c 48, c 95, c 82, c 34, c 61, c 88,
      c 54],
    need sel 234 [c 108, c 142, c 115, c 236, c 325, c 319, c 349, c 358, c 322],
    need sel 368 [c 108, c 142, c 115, c 236, c 82, c 154], need sel 194 [c 154, k 0],
    need sel 195 [c 154], need sel 190 [c 154, k 0, c 178 +ₑ c 205],
    need sel 200 [c 154, (c 190 +ₑ c 199) +ₑ c 319, c 260, c 145],
    need sel 382 [c 108, c 142, c 248, c 236, c 260, k 0],
    need sel 253 [c 108, c 142, k 4, c 224, k 0, c 154, c 227],
    need sel 200 [c 274, c 211 +ₑ c 245, c 267, c 251],
    need sel 377 [c 108, c 142, c 248, c 236, c 236]]

/-- The rule of NpRuleOk: `same` tells whether the two right-hand sides have
one id. -/
def ruleRow (sel : Nat) (same : Bool) : Member :=
  member 247 sel (367 + sel) 375 [c 108, c 142, c 248, c 236]
    (if same then [eq sel 274 (c 154)] else [])
    (ruleReads sel ++ if same then [] else [need sel 381 [c 108, c 142, c 248, c 236]])
    (naturals sel [115, 142, 172, 175, 178, 181, 184, 187, 190, 193, 196, 199, 202, 205, 208, 211,
      214, 224, 236, 239, 242, 245, 248, 307, 319, 322])

/-! ### The buses -/

def recMembers : List Member :=
  [recRow 0 .outside true, recRow 1 .outside false, recRow 2 .many true, recRow 3 .many false,
    recRow 4 .members true, recRow 5 .members false, recRow 6 .prop true, recRow 7 .prop false,
    recRow 8 .fields true, recRow 9 .fields false]
def ruleMembers : List Member := [ruleRow 19 true, ruleRow 20 false]
def shapeMembers : List Member := [shapeNil, shapeStep]
def keysMembers : List Member := [keysNil, keysStep]
def nestedMembers : List Member := [nestedPlain, nestedAux]
def recTyMembers : List Member := [recTy]
def domMembers : List Member := [domNil, domStep]
def agreeMembers : List Member := [agree]
def resMembers : List Member := [resNil, resStep]
def stepMembers : List Member := [stepNil, stepRule, stepNext]
def doneMembers : List Member := [done]

/-- The eleven buses of the family with their complete provider lists. -/
def buses : List (Nat × List Member) :=
  [(374, recMembers), (375, ruleMembers), (376, shapeMembers), (377, keysMembers),
    (378, nestedMembers), (379, recTyMembers), (380, domMembers), (381, agreeMembers),
    (382, resMembers), (383, stepMembers), (384, doneMembers)]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rows) => Judgment.Normal.checkBus key bus rows

theorem checkedBus {key : OracleCircuit} (checked : checkInventory key = true)
    {bus : Nat} {rows : List Member} (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked _ listed

theorem rule_count : (buses.flatMap (·.2)).length = 28 := rfl

end VLean.K.Nested.Recursor
