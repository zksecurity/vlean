import Proof.K.Nested.Tele.Inventory

/-! The `tables` providers of `crates/vlean-circuit/src/rule/nested_public/tables.rs`
in the generated candidate circuit. Twenty rules are members of AIR 248 and the
application and pi cases of NpRes are members of AIR 253. Each member lists every
polynomial, request and range-checked value of its rule. -/

set_option autoImplicit false
namespace VLean.K.Nested.Tables
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def member (air sel mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List LevelNorm.Split) : Member :=
  { air, selector := sel, mult, bus, message, zeros, reads, splits }

def tablesNil : Member :=
  member 248 25 454 395 [c 45, c 52, c 58, c 85]
    []
    [record 25 5 45 7, record 25 4 100 7,
      need 25 222 [c 45, c 52, c 91, c 88, c 73, c 61, c 58, c 76, c 64, c 82, c 67, c 70, c 79,
        c 85, c 94, c 100, c 55, c 97]]
    [natural 25 52, natural 25 55, natural 25 58, natural 25 61, natural 25 64, natural 25 67,
      natural 25 70, natural 25 73, natural 25 76, natural 25 79, natural 25 82, natural 25 85,
      natural 25 88, natural 25 91, natural 25 94, natural 25 97]

def tablesStruct : Member :=
  member 248 26 455 395 [c 45, c 97, c 226, c 152]
    [eq 26 155 (k 1), on 26 (c 158), eq 26 214 (c 118)]
    [record 26 5 45 7, record 26 7 55 24, record 26 3 79 9, record 26 3 88 9, record 26 4 145 7,
      record 26 7 161 24, record 26 3 185 9, record 26 3 194 9, record 26 5 203 7,
      record 26 5 210 7, record 26 3 217 9, record 26 5 229 7,
      need 26 222 [c 45, c 97, c 136, c 133, c 118, c 106, c 103, c 121, c 109, c 127, c 112,
        c 115, c 124, c 130, c 139, c 145, c 100, c 142],
      need 26 226 [c 45, c 97, c 226, c 161, c 158, c 155, c 185, c 194],
      need 26 227 [c 45, c 97, c 226, k 0, c 55, c 52, c 79, c 88],
      need 26 236 [c 45, c 97, c 152, c 226, c 55, c 52],
      need 26 199 [c 88, c 118, c 203, c 217], need 26 205 [c 210, (k 1 +ₑ c 118)],
      need 26 108 [c 210, c 229],
      need 26 396 [c 45, c 97, c 161, c 229, c 52, k 0, c 217, c 152],
      need 26 395 [c 45, c 97, (k 1 +ₑ c 226), (k 1 +ₑ c 152)]]
    [natural 26 52, natural 26 97, natural 26 100, natural 26 103, natural 26 106,
      natural 26 109, natural 26 112, natural 26 115, natural 26 118, natural 26 121,
      natural 26 124, natural 26 127, natural 26 130, natural 26 133, natural 26 136,
      natural 26 139, natural 26 142, natural 26 152, natural 26 155, natural 26 158,
      natural 26 226]

def tablesSkipIndex : Member :=
  member 248 27 456 395 [c 45, c 52, c 106, c 55]
    [eq 27 58 (k 1), on 27 (c 61 *ₑ c 109),
      on 27 ((c 61 *ₑ c 110) -ₑ (k 1 +ₑ (c 109 *ₑ k (-1)))), on 27 (c 109)]
    [record 27 5 45 7, record 27 7 64 24, record 27 3 88 9, record 27 3 97 9,
      need 27 226 [c 45, c 52, c 106, c 64, c 61, c 58, c 88, c 97],
      need 27 395 [c 45, c 52, (k 1 +ₑ c 106), c 55]]
    [natural 27 52, natural 27 55, natural 27 58, natural 27 61, natural 27 106]

def tablesSkipCtors : Member :=
  member 248 28 457 395 [c 45, c 52, c 106, c 55]
    [on 28 ((k (-1) +ₑ c 58) *ₑ c 109),
      on 28 (((k (-1) +ₑ c 58) *ₑ c 110) -ₑ (k 1 +ₑ (c 109 *ₑ k (-1)))), on 28 (c 109)]
    [record 28 5 45 7, record 28 7 64 24, record 28 3 88 9, record 28 3 97 9,
      need 28 226 [c 45, c 52, c 106, c 64, c 61, c 58, c 88, c 97],
      need 28 395 [c 45, c 52, (k 1 +ₑ c 106), c 55]]
    [natural 28 52, natural 28 55, natural 28 58, natural 28 61, natural 28 106]

def bodiesStep : Member :=
  member 248 29 458 396 [c 63, c 88, c 129, c 156, c 94, c 91, c 120, c 153]
    [eq 29 121 (k 6), eq 29 122 (c 79), eq 29 123 (c 70), on 29 (c 46), on 29 (c 47),
      eq 29 112 (k 8), eq 29 113 (c 129), eq 29 114 (c 91), eq 29 115 (c 45), on 29 (c 98),
      eq 29 105 (k 1), eq 29 106 (c 97), eq 29 107 (c 111)]
    [record 29 3 45 9, record 29 3 54 9, record 29 5 63 7, record 29 3 70 9, record 29 3 79 9,
      record 29 5 97 7, record 29 5 104 7, record 29 3 111 9, record 29 3 120 9,
      record 29 7 129 24, record 29 5 156 7, record 29 5 163 7, need 29 60 [c 104, c 156, c 163],
      need 29 396 [c 63, c 88, c 129, c 163, (k (-1) +ₑ c 94), (k 1 +ₑ c 91), c 70, c 153],
      need 29 168 [c 79, c 156, k 0, c 54], need 29 237 [c 63, c 88, c 153, c 91, c 54]]
    [natural 29 88, natural 29 91, natural 29 94, natural 29 153,
      ⟨c 29, (k (-1) +ₑ c 94), 170, 171⟩]

def bodiesNil : Member :=
  member 248 30 459 396 [c 45, c 76, c 94, c 121, k 0, c 79, c 85, c 118]
    []
    [record 30 5 45 7, record 30 7 52 24, record 30 3 85 9, record 30 7 94 24, record 30 5 121 7,
      need 30 236 [c 45, c 76, c 118, c 82, c 52, c 79]]
    [natural 30 76, natural 30 79, natural 30 82, natural 30 118]

def proj : Member :=
  member 248 31 460 397 [c 48, c 79, c 136]
    []
    [record 31 5 48 7, record 31 7 55 24, record 31 7 88 24, record 31 3 112 9,
      record 31 3 121 9, record 31 3 142 9, need 31 236 [c 48, c 79, c 136, c 130, c 55, c 133],
      need 31 226 [c 48, c 79, c 130, c 88, c 85, c 82, c 112, c 121],
      need 31 240 [c 48, c 79, c 139, c 88, c 45, c 142], need 31 398 [c 48, c 79, c 136, c 133]]
    [natural 31 45, natural 31 79, natural 31 82, natural 31 85, natural 31 130, natural 31 133,
      natural 31 136, natural 31 139, ⟨c 31, (k 2 +ₑ (c 139 *ₑ k (-1))), 151, 152⟩]

def bodyNil : Member :=
  member 248 32 461 398 [c 45, c 52, c 55, k 0]
    []
    [record 32 5 45 7]
    [natural 32 52, natural 32 55]

def bodyStep : Member :=
  member 248 33 462 398 [c 45, c 61, c 119, (k 1 +ₑ c 116)]
    []
    [record 33 5 45 7, record 33 3 52 9, record 33 4 109 7,
      need 33 222 [c 45, c 61, c 100, c 97, c 82, c 70, c 67, c 85, c 73, c 91, c 76, c 79, c 88,
        c 94, c 103, c 109, c 64, c 106],
      need 33 398 [c 45, c 61, c 119, c 116], need 33 237 [c 45, c 61, c 119, c 116, c 52],
      need 33 195 [c 52], need 33 190 [c 52, c 70, (c 70 +ₑ c 97)],
      need 33 194 [c 52, (k 1 +ₑ c 82)], need 33 399 [c 45, c 61, k 2, c 52]]
    [natural 33 61, natural 33 64, natural 33 67, natural 33 70, natural 33 73, natural 33 76,
      natural 33 79, natural 33 82, natural 33 85, natural 33 88, natural 33 91, natural 33 94,
      natural 33 97, natural 33 100, natural 33 103, natural 33 106, natural 33 116,
      natural 33 119]

def resSort : Member :=
  member 248 34 463 399 [c 45, c 61, c 64, c 52]
    [eq 34 53 (k 2)]
    [record 34 5 45 7, record 34 3 52 9]
    [natural 34 61, natural 34 64]

def resBvar : Member :=
  member 248 35 464 399 [c 45, c 61, c 64, c 52]
    [on 35 (c 53)]
    [record 35 5 45 7, record 35 3 52 9]
    [natural 35 61, natural 35 64]

def resConst : Member :=
  member 248 36 465 399 [c 48, c 64, c 67, c 55]
    [eq 36 56 (k 3)]
    [record 36 5 48 7, record 36 3 55 9, record 36 3 73 9,
      need 36 240 [c 48, c 64, c 70, c 57, c 45, c 73]]
    [natural 36 45, natural 36 64, natural 36 67, natural 36 70,
      ⟨c 36, (c 67 +ₑ (c 70 *ₑ k (-1))), 82, 83⟩]

def resLam : Member :=
  member 248 37 466 399 [c 63, c 79, c 82, c 70]
    [eq 37 71 (k 5), eq 37 72 (c 45), eq 37 73 (c 54)]
    [record 37 3 45 9, record 37 3 54 9, record 37 5 63 7, record 37 3 70 9,
      need 37 399 [c 63, c 79, c 82, c 45], need 37 399 [c 63, c 79, c 82, c 54]]
    [natural 37 79, natural 37 82]

def resLet : Member :=
  member 248 38 467 399 [c 54, c 70, c 73, c 61]
    [eq 38 62 (k 7), eq 38 63 (c 76), eq 38 64 (c 85), eq 38 65 (c 45)]
    [record 38 3 45 9, record 38 5 54 7, record 38 3 61 9, record 38 3 76 9, record 38 3 85 9,
      need 38 399 [c 54, c 70, c 73, c 76], need 38 399 [c 54, c 70, c 73, c 85],
      need 38 399 [c 54, c 70, c 73, c 45]]
    [natural 38 70, natural 38 73]

def resProj : Member :=
  member 248 39 468 399 [c 48, c 64, c 67, c 55]
    [eq 39 56 (k 8), eq 39 59 (c 82)]
    [record 39 5 48 7, record 39 3 55 9, record 39 3 73 9, record 39 3 82 9,
      need 39 240 [c 48, c 64, c 70, c 57, c 45, c 73], need 39 399 [c 48, c 64, c 67, c 82]]
    [natural 39 45, natural 39 64, natural 39 67, natural 39 70,
      ⟨c 39, (c 67 +ₑ (c 70 *ₑ k (-1))), 91, 92⟩]

def resNat : Member :=
  member 248 40 469 399 [c 45, c 61, c 64, c 52]
    [eq 40 53 (k 9)]
    [record 40 5 45 7, record 40 3 52 9, record 40 7 67 24, need 40 248 [c 45, c 61, k 0, c 67]]
    [natural 40 61, natural 40 64]

def resStr : Member :=
  member 248 41 470 399 [c 45, c 61, c 64, c 52]
    [eq 41 53 (k 10)]
    [record 41 5 45 7, record 41 3 52 9, record 41 7 67 24, need 41 248 [c 45, c 61, k 1, c 67]]
    [natural 41 61, natural 41 64]

def allNil : Member :=
  member 248 42 471 401 [c 45, c 52, k 0]
    []
    [record 42 5 45 7]
    [natural 42 52]

def allStep : Member :=
  member 248 43 472 401 [c 45, c 52, (k 1 +ₑ c 55)]
    []
    [record 43 5 45 7, need 43 401 [c 45, c 52, c 55], need 43 397 [c 45, c 52, c 55]]
    [natural 43 52, natural 43 55]

def done : Member :=
  member 248 44 473 400 [c 45, c 52]
    []
    [record 44 5 45 7, record 44 4 100 7,
      need 44 222 [c 45, c 52, c 91, c 88, c 73, c 61, c 58, c 76, c 64, c 82, c 67, c 70, c 79,
        c 85, c 94, c 100, c 55, c 97],
      need 44 395 [c 45, c 52, k 0, k 0], need 44 401 [c 45, c 52, c 85]]
    [natural 44 52, natural 44 55, natural 44 58, natural 44 61, natural 44 64, natural 44 67,
      natural 44 70, natural 44 73, natural 44 76, natural 44 79, natural 44 82, natural 44 85,
      natural 44 88, natural 44 91, natural 44 94, natural 44 97]

def resApp : Member :=
  member 253 20 203 399 [c 40, c 56, c 59, c 47]
    [eq 20 48 (k 4), eq 20 49 (c 22), eq 20 50 (c 31)]
    [record 20 3 22 9, record 20 3 31 9, record 20 5 40 7, record 20 3 47 9,
      need 20 399 [c 40, c 56, c 59, c 22], need 20 399 [c 40, c 56, c 59, c 31]]
    [natural 20 56, natural 20 59]

def resPi : Member :=
  member 253 21 204 399 [c 40, c 56, c 59, c 47]
    [eq 21 48 (k 6), eq 21 49 (c 22), eq 21 50 (c 31)]
    [record 21 3 22 9, record 21 3 31 9, record 21 5 40 7, record 21 3 47 9,
      need 21 399 [c 40, c 56, c 59, c 22], need 21 399 [c 40, c 56, c 59, c 31]]
    [natural 21 56, natural 21 59]

def tablesMembers : List Member := [tablesNil, tablesStruct, tablesSkipIndex, tablesSkipCtors]
def bodiesMembers : List Member := [bodiesStep, bodiesNil]
def projMembers : List Member := [proj]
def bodyMembers : List Member := [bodyNil, bodyStep]
def resMembers : List Member :=
  [resSort, resBvar, resConst, resApp, resPi, resLam, resLet, resProj, resNat, resStr]
def doneMembers : List Member := [done]
def allMembers : List Member := [allNil, allStep]

/-- The seven buses of the family with their complete provider lists. -/
def buses : List (Nat × List Member) :=
  [(395, tablesMembers), (396, bodiesMembers), (397, projMembers), (398, bodyMembers),
    (399, resMembers), (400, doneMembers), (401, allMembers)]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rows) => Judgment.Normal.checkBus key bus rows

theorem checkedBus {key : OracleCircuit} (checked : checkInventory key = true)
    {bus : Nat} {rows : List Member} (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked _ listed

end VLean.K.Nested.Tables
