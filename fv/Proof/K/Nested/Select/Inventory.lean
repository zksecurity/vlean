import Proof.K.Nested.Replace.Inventory

/-! Provider layouts of the 41 rules in
`crates/vlean-circuit/src/rule/nested_public/select.rs`. Thirty-three of them
share AIR 246 of the exported candidate circuit. The other eight are grouped
with rules of other families in the AIRs 251 to 254. The AIR, the selector and
the multiplicity column of each rule are stated here. -/

set_option autoImplicit false
namespace VLean.K.Nested.Select
open Swirl
open LevelNorm (Member Split on eq need natural level array)
open Apps (exprRecord arrayRecord)
open Replace (reject)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def member (air selector mult bus : Nat) (message zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split) : Member :=
  { selector, bus, message, zeros, reads, splits, air, mult }

def row := member 246 0 360 307 [c 33, c 71, c 40, c 83, c 64, c 132]
    []
    [arrayRecord 0 33, need 0 7 ((List.range' 40 24).map c), arrayRecord 0 64, array 0 83,
     level 0 125, exprRecord 0 132,
     need 0 222 [c 33, c 71, c 116, c 113, c 98, c 80, c 77, c 101, c 89, c 107, c 92, c 95,
       c 104, c 110, c 119, c 125, c 74, c 122],
     need 0 308 [c 33, c 71, c 40, c 83, c 64, c 132, c 92]]
    [natural 0 71, natural 0 74, natural 0 77, natural 0 80, natural 0 89, natural 0 92,
     natural 0 95, natural 0 98, natural 0 101, natural 0 104, natural 0 107, natural 0 110,
     natural 0 113, natural 0 116, natural 0 119, natural 0 122]

def clsApart := member 246 1 361 308 [c 36, c 77, c 46, c 80, c 70, c 86, k 1 +ₑ c 43]
    []
    [arrayRecord 1 36, need 1 7 ((List.range' 46 24).map c), arrayRecord 1 70, array 1 80,
     exprRecord 1 86, need 1 308 [c 36, c 77, c 46, c 80, c 70, c 86, c 43],
     need 1 309 [c 36, c 77, c 43, c 46, k 0, k 1, c 33],
     need 1 311 [c 36, c 77, c 43, c 80, c 70], need 1 324 [c 36, c 77, c 43, c 80, c 70]]
    [natural 1 33, natural 1 43, natural 1 77]

def keyMatch := member 246 2 362 310 [c 33, c 50, c 40, c 111, c 43]
    []
    [arrayRecord 2 33, arrayRecord 2 43, exprRecord 2 53, need 2 7 ((List.range' 62 24).map c),
     arrayRecord 2 86, array 2 93, array 2 111,
     need 2 232 [c 33, c 50, c 40, c 62, c 93, c 86, c 108, c 105, c 99, c 102, c 53],
     need 2 215 [c 93, c 111, k 0, k 2], need 2 312 [c 33, c 50, c 86, c 43, k 0]]
    [natural 2 40, natural 2 50, natural 2 99, natural 2 102, natural 2 105, natural 2 108]

def keyLevels := member 246 3 363 311 [c 33, c 50, c 40, c 114, c 43]
    [on 3 (c 111 *ₑ (k (-1) +ₑ c 111))]
    [arrayRecord 3 33, arrayRecord 3 43, exprRecord 3 53, need 3 7 ((List.range' 62 24).map c),
     arrayRecord 3 86, array 3 93, array 3 114,
     need 3 232 [c 33, c 50, c 40, c 62, c 93, c 86, c 108, c 105, c 99, c 102, c 53],
     need 3 215 [c 93, c 114, k 0, c 111]]
    [natural 3 40, natural 3 50, natural 3 99, natural 3 102, natural 3 105, natural 3 108,
     natural 3 111]

def keyPairs := member 246 4 364 311 [c 33, c 50, c 40, c 111, c 43]
    []
    [arrayRecord 4 33, arrayRecord 4 43, exprRecord 4 53, need 4 7 ((List.range' 62 24).map c),
     arrayRecord 4 86, array 4 93, array 4 111,
     need 4 232 [c 33, c 50, c 40, c 62, c 93, c 86, c 108, c 105, c 99, c 102, c 53],
     need 4 313 [c 33, c 50, c 86, c 43, k 0]]
    [natural 4 40, natural 4 50, natural 4 99, natural 4 102, natural 4 105, natural 4 108]

def pairsNil := member 246 5 365 312 [c 40, c 54, c 33, c 47, c 57]
    []
    [arrayRecord 5 33, arrayRecord 5 40, arrayRecord 5 47]
    [natural 5 54, natural 5 57, ⟨c 5, ((c 37 *ₑ k (-1)) +ₑ c 57), 60, 61⟩,
     ⟨c 5, ((c 51 *ₑ k (-1)) +ₑ c 57), 62, 63⟩]

def pairsCons := member 246 6 366 312 [c 58, c 72, c 42, c 65, c 75]
    []
    [exprRecord 6 33, arrayRecord 6 42, exprRecord 6 49, arrayRecord 6 58, arrayRecord 6 65,
     need 6 8 [c 42, c 75, c 33], need 6 8 [c 65, c 75, c 49],
     need 6 314 [c 58, c 72, c 33, c 49], need 6 312 [c 58, c 72, c 42, c 65, k 1 +ₑ c 75]]
    [natural 6 72, natural 6 75]

def pairsLength := member 246 7 367 313 [c 40, c 54, c 33, c 47, c 57]
    (reject 7 68 (c 61 +ₑ (c 65 *ₑ k (-1))) ++
    [on 7 (c 60 *ₑ (k (-1) +ₑ c 60)), on 7 ((c 60 *ₑ (c 37 +ₑ (c 57 *ₑ k (-1)))) -ₑ c 61),
     on 7 (c 64 *ₑ (k (-1) +ₑ c 64)), on 7 ((c 64 *ₑ (c 51 +ₑ (c 57 *ₑ k (-1)))) -ₑ c 65)])
    [arrayRecord 7 33, arrayRecord 7 40, arrayRecord 7 47]
    [natural 7 54, natural 7 57, ⟨c 7, (((c 37 *ₑ k (-1)) +ₑ c 57) +ₑ (c 61 *ₑ k 2)), 62, 63⟩,
     ⟨c 7, (((c 51 *ₑ k (-1)) +ₑ c 57) +ₑ (c 65 *ₑ k 2)), 66, 67⟩]

def pairsAt := member 246 8 368 313 [c 58, c 72, c 42, c 65, c 78]
    []
    [exprRecord 8 33, arrayRecord 8 42, exprRecord 8 49, arrayRecord 8 58, arrayRecord 8 65,
     need 8 8 [c 42, c 75, c 33], need 8 8 [c 65, c 75, c 49], need 8 315 [c 58, c 72, c 33, c 49]]
    [natural 8 72, natural 8 75, natural 8 78, ⟨c 8, (c 75 +ₑ (c 78 *ₑ k (-1))), 81, 82⟩]

def litEq := member 246 9 369 314 [c 51, c 90, c 33, c 42]
    [on 9 (c 38), on 9 (c 47)]
    [exprRecord 9 33, exprRecord 9 42, arrayRecord 9 51, exprRecord 9 58, exprRecord 9 67,
     arrayRecord 9 76, level 9 83, arrayRecord 9 93, array 9 100, arrayRecord 9 106,
     arrayRecord 9 113, arrayRecord 9 120, arrayRecord 9 127, array 9 134, arrayRecord 9 140,
     array 9 147, arrayRecord 9 153, exprRecord 9 160,
     need 9 223 [c 51, c 90, c 120, c 93, c 153, c 127, c 76, c 100, c 147, c 134, c 83, c 113,
       c 140, c 106],
     need 9 176 [c 33, c 120, c 58], need 9 180 [c 58, c 113, c 147, c 153, c 160],
     need 9 176 [c 42, c 120, c 67], need 9 180 [c 67, c 113, c 147, c 153, c 160]]
    [natural 9 90, ⟨c 9, ((c 39 *ₑ k (-1)) +ₑ c 124), 169, 170⟩,
     ⟨c 9, ((c 48 *ₑ k (-1)) +ₑ c 124), 171, 172⟩]

def litAlias := member 246 10 370 314 [c 51, c 114, c 33, c 42]
    [on 10 (c 38), on 10 (c 47), on 10 (c 201 *ₑ (k (-1) +ₑ c 201)),
     on 10 ((c 201 *ₑ (c 58 +ₑ (c 137 *ₑ k (-1)))) -ₑ c 233), eq 10 212 (k 3),
     eq 10 213 (c 137 +ₑ c 233), on 10 (c 234), eq 10 221 (k 3),
     eq 10 222 (c 58 +ₑ (c 233 *ₑ k (-1))), on 10 (c 239)]
    [exprRecord 10 33, exprRecord 10 42, arrayRecord 10 51, need 10 7 ((List.range' 58 24).map c),
     exprRecord 10 82, exprRecord 10 91, arrayRecord 10 100, level 10 107, arrayRecord 10 117,
     array 10 124, arrayRecord 10 130, need 10 7 ((List.range' 137 24).map c), arrayRecord 10 161,
     arrayRecord 10 168, arrayRecord 10 175, array 10 182, arrayRecord 10 188, array 10 195,
     arrayRecord 10 204, exprRecord 10 211, exprRecord 10 220,
     need 10 223 [c 51, c 114, c 168, c 117, c 204, c 175, c 100, c 124, c 195, c 182, c 107,
       c 161, c 188, c 130],
     need 10 176 [c 33, c 168, c 82], need 10 180 [c 82, c 161, c 195, c 204, c 211],
     need 10 176 [c 42, c 168, c 91], need 10 180 [c 91, c 161, c 195, c 204, c 220],
     need 10 6 [c 214, c 234, c 235, c 236, c 237, c 238],
     need 10 6 [c 223, c 239, c 240, c 241, c 242, c 243], need 10 316 [c 51, c 114, c 137, c 58]]
    [natural 10 114, natural 10 201, ⟨c 10, ((c 39 *ₑ k (-1)) +ₑ c 172), 229, 230⟩,
     ⟨c 10, ((c 48 *ₑ k (-1)) +ₑ c 172), 231, 232⟩]

def noScope := member 246 11 371 315 [c 51, c 72, c 33, c 42]
    [on 11 (c 142 *ₑ c 145), on 11 ((c 142 *ₑ c 146) -ₑ (k 1 +ₑ (c 145 *ₑ k (-1)))),
     on 11 ((k (-1) +ₑ c 142) *ₑ c 147),
     on 11 (((k (-1) +ₑ c 142) *ₑ c 148) -ₑ (k 1 +ₑ (c 147 *ₑ k (-1)))),
     on 11 ((k (-2) +ₑ c 142) *ₑ c 149),
     on 11 (((k (-2) +ₑ c 142) *ₑ c 150) -ₑ (k 1 +ₑ (c 149 *ₑ k (-1)))),
     on 11 ((k (-3) +ₑ c 142) *ₑ c 151),
     on 11 (((k (-3) +ₑ c 142) *ₑ c 152) -ₑ (k 1 +ₑ (c 151 *ₑ k (-1)))),
     on 11 ((((c 145 +ₑ c 147) +ₑ c 149) +ₑ c 151) -ₑ k 1),
     on 11 (((c 149 +ₑ c 151) *ₑ c 106) -ₑ c 153), on 11 ((c 145 *ₑ c 38) -ₑ c 154),
     on 11 ((c 147 *ₑ c 47) -ₑ c 155), on 11 ((c 149 *ₑ c 39) -ₑ c 156),
     on 11 ((c 151 *ₑ c 48) -ₑ c 157)]
    [exprRecord 11 33, exprRecord 11 42, arrayRecord 11 51, arrayRecord 11 58, level 11 65,
     arrayRecord 11 75, array 11 82, arrayRecord 11 88, arrayRecord 11 95, arrayRecord 11 102,
     arrayRecord 11 109, array 11 116, arrayRecord 11 122, array 11 129, arrayRecord 11 135,
     need 11 223 [c 51, c 72, c 102, c 75, c 135, c 109, c 58, c 82, c 129, c 116, c 65, c 95,
       c 122, c 88]]
    [natural 11 72, natural 11 142,
     ⟨c 11, (((((k (-1) +ₑ (c 153 *ₑ k (-1))) +ₑ c 154) +ₑ c 155) +ₑ c 156) +ₑ c 157), 158, 159⟩]

def noForm := member 246 12 372 315 [c 51, c 90, c 33, c 42]
    [on 12 (c 38), on 12 (c 47), on 12 ((k (-3) +ₑ c 161) *ₑ c 182),
     on 12 (((k (-3) +ₑ c 161) *ₑ c 183) -ₑ (k 1 +ₑ (c 182 *ₑ k (-1)))), eq 12 182 (c 184),
     on 12 (c 184 *ₑ (k (-1) +ₑ c 184)), ((c 12 *ₑ c 184) *ₑ c 393),
     ((c 12 *ₑ c 184) *ₑ (c 394 -ₑ (k 1 +ₑ (c 190 *ₑ k (-1))))),
     on 12 ((c 182 *ₑ c 190) -ₑ c 192), on 12 ((k (-3) +ₑ c 170) *ₑ c 193),
     on 12 (((k (-3) +ₑ c 170) *ₑ c 194) -ₑ (k 1 +ₑ (c 193 *ₑ k (-1)))), eq 12 193 (c 195),
     on 12 (c 195 *ₑ (k (-1) +ₑ c 195)), ((c 12 *ₑ c 195) *ₑ c 395),
     ((c 12 *ₑ c 195) *ₑ (c 396 -ₑ (k 1 +ₑ (c 201 *ₑ k (-1))))),
     on 12 ((c 193 *ₑ c 201) -ₑ c 203), on 12 ((c 192 *ₑ c 203) -ₑ c 204), on 12 (c 204),
     on 12 ((c 188 *ₑ c 190) -ₑ c 393), on 12 ((c 188 *ₑ c 191) -ₑ c 394),
     on 12 ((c 199 *ₑ c 201) -ₑ c 395), on 12 ((c 199 *ₑ c 202) -ₑ c 396)]
    [exprRecord 12 33, exprRecord 12 42, arrayRecord 12 51, exprRecord 12 58, exprRecord 12 67,
     arrayRecord 12 76, level 12 83, arrayRecord 12 93, array 12 100, arrayRecord 12 106,
     arrayRecord 12 113, arrayRecord 12 120, arrayRecord 12 127, array 12 134, arrayRecord 12 140,
     array 12 147, arrayRecord 12 153, exprRecord 12 160, exprRecord 12 169,
     need 12 223 [c 51, c 90, c 120, c 93, c 153, c 127, c 76, c 100, c 147, c 134, c 83,
       c 113, c 140, c 106],
     need 12 176 [c 33, c 120, c 58], need 12 180 [c 58, c 113, c 147, c 153, c 160],
     need 12 176 [c 42, c 120, c 67], need 12 180 [c 67, c 113, c 147, c 153, c 169],
     need 12 193 [c 160, c 169],
     ⟨6, [c 163, c 185, c 186, c 187, c 188, c 189], c 12 *ₑ c 184, 1⟩,
     ⟨6, [c 172, c 196, c 197, c 198, c 199, c 200], c 12 *ₑ c 195, 1⟩]
    [natural 12 90, ⟨c 12, ((c 39 *ₑ k (-1)) +ₑ c 124), 178, 179⟩,
     ⟨c 12, ((c 48 *ₑ k (-1)) +ₑ c 124), 180, 181⟩]

def noAlias := member 246 13 373 315 [c 51, c 90, c 33, c 42]
    [on 13 (c 38), on 13 (c 47), eq 13 209 (k 3), eq 13 210 (c 147), on 13 (c 230),
     eq 13 218 (k 3), eq 13 219 (c 171), on 13 (c 235)]
    [exprRecord 13 33, exprRecord 13 42, arrayRecord 13 51, exprRecord 13 58, exprRecord 13 67,
     arrayRecord 13 76, level 13 83, arrayRecord 13 93, array 13 100, arrayRecord 13 106,
     arrayRecord 13 113, arrayRecord 13 120, arrayRecord 13 127, array 13 134, arrayRecord 13 140,
     need 13 7 ((List.range' 147 24).map c), need 13 7 ((List.range' 171 24).map c), array 13 195,
     arrayRecord 13 201, exprRecord 13 208, exprRecord 13 217,
     need 13 223 [c 51, c 90, c 120, c 93, c 201, c 127, c 76, c 100, c 195, c 134, c 83,
       c 113, c 140, c 106],
     need 13 176 [c 33, c 120, c 58], need 13 180 [c 58, c 113, c 195, c 201, c 208],
     need 13 176 [c 42, c 120, c 67], need 13 180 [c 67, c 113, c 195, c 201, c 217],
     need 13 193 [c 208, c 217], need 13 6 [c 211, c 230, c 231, c 232, c 233, c 234],
     need 13 6 [c 220, c 235, c 236, c 237, c 238, c 239], need 13 317 [c 51, c 90, c 147, c 171],
     need 13 317 [c 51, c 90, c 171, c 147]]
    [natural 13 90, ⟨c 13, ((c 39 *ₑ k (-1)) +ₑ c 124), 226, 227⟩,
     ⟨c 13, ((c 48 *ₑ k (-1)) +ₑ c 124), 228, 229⟩]

def aliasHere := member 246 14 374 316 [c 40, c 93, c 96, c 47]
    (reject 14 157 ((c 47 *ₑ k (-1)) +ₑ c 96) ++
    [on 14 (c 120), eq 14 130 (k 2), eq 14 131 (c 141), eq 14 149 (k 3), eq 14 150 (c 47),
     on 14 (c 161), on 14 (c 71), eq 14 78 (k 2), eq 14 79 (c 141)])
    [arrayRecord 14 33, arrayRecord 14 40, need 14 7 ((List.range' 47 24).map c),
     exprRecord 14 77, arrayRecord 14 86, need 14 7 ((List.range' 96 24).map c),
     exprRecord 14 129, level 14 141, exprRecord 14 148,
     need 14 243 [c 40, c 93, c 126, c 96, c 120, c 129, c 148],
     need 14 6 [c 151, c 161, c 162, c 163, c 164, c 165],
     need 14 241 [c 40, c 93, c 74, c 47, c 71, c 77, c 138, c 123, c 33, c 86]]
    [natural 14 71, natural 14 74, natural 14 93, natural 14 120, natural 14 123, natural 14 126,
     natural 14 138, ⟨c 14, (k 2 +ₑ (c 126 *ₑ k (-1))), 159, 160⟩,
     ⟨c 14, (k 2 +ₑ (c 74 *ₑ k (-1))), 166, 167⟩]

def aliasSame := member 246 15 375 317 [c 33, c 40, c 43, c 43]
    []
    [arrayRecord 15 33, need 15 7 ((List.range' 43 24).map c)]
    [natural 15 40]

def notDefn := member 246 16 376 317 [c 33, c 64, c 67, c 40]
    []
    [arrayRecord 16 33, need 16 7 ((List.range' 40 24).map c),
     need 16 7 ((List.range' 67 24).map c), need 16 244 [c 33, c 64, c 67, k 3]]
    [natural 16 64]

def badValue := member 246 17 377 317 [c 36, c 67, c 73, c 43]
    [on 17 (c 115 *ₑ c 120), on 17 ((c 115 *ₑ c 121) -ₑ (k 1 +ₑ (c 120 *ₑ k (-1)))),
     on 17 ((k (-1) +ₑ c 115) *ₑ c 122),
     on 17 (((k (-1) +ₑ c 115) *ₑ c 123) -ₑ (k 1 +ₑ (c 122 *ₑ k (-1)))),
     on 17 ((k (-2) +ₑ c 115) *ₑ c 124),
     on 17 (((k (-2) +ₑ c 115) *ₑ c 125) -ₑ (k 1 +ₑ (c 124 *ₑ k (-1)))),
     on 17 (((c 120 +ₑ c 122) +ₑ c 124) -ₑ k 1), eq 17 120 (c 126), eq 17 122 (c 127),
     eq 17 124 (c 128), ((c 17 *ₑ c 126) *ₑ c 393),
     ((c 17 *ₑ c 126) *ₑ (c 394 -ₑ (k 1 +ₑ (c 129 *ₑ k (-1))))), ((c 17 *ₑ c 126) *ₑ c 129),
     ((c 17 *ₑ (c 127 +ₑ c 128)) *ₑ (c 107 -ₑ k 3)), ((c 17 *ₑ c 127) *ₑ c 395),
     ((c 17 *ₑ c 127) *ₑ (c 396 -ₑ (k 1 +ₑ (c 131 *ₑ k (-1))))), ((c 17 *ₑ c 127) *ₑ c 131),
     on 17 (c 128 *ₑ (k (-1) +ₑ c 128)), ((c 17 *ₑ c 128) *ₑ c 397),
     ((c 17 *ₑ c 128) *ₑ (c 398 -ₑ (k 1 +ₑ (c 138 *ₑ k (-1))))), ((c 17 *ₑ c 128) *ₑ c 138),
     on 17 (((k (-3) +ₑ c 107) *ₑ c 129) -ₑ c 393), on 17 (((k (-3) +ₑ c 107) *ₑ c 130) -ₑ c 394),
     on 17 ((((c 43 *ₑ k (-1)) +ₑ c 108) *ₑ c 131) -ₑ c 395),
     on 17 ((((c 43 *ₑ k (-1)) +ₑ c 108) *ₑ c 132) -ₑ c 396), on 17 ((c 136 *ₑ c 138) -ₑ c 397),
     on 17 ((c 136 *ₑ c 139) -ₑ c 398)]
    [arrayRecord 17 36, need 17 7 ((List.range' 43 24).map c),
     need 17 7 ((List.range' 73 24).map c), exprRecord 17 97, exprRecord 17 106,
     need 17 243 [c 36, c 67, c 70, c 73, c 33, c 97, c 106],
     ⟨6, [c 109, c 133, c 134, c 135, c 136, c 137], c 17 *ₑ c 128, 1⟩]
    [natural 17 33, natural 17 67, natural 17 70, natural 17 115,
     ⟨c 17, (k 2 +ₑ (c 70 *ₑ k (-1))), 118, 119⟩]

def notInd := member 246 18 378 317 [c 33, c 64, c 67, c 40]
    []
    [arrayRecord 18 33, need 18 7 ((List.range' 40 24).map c),
     need 18 7 ((List.range' 67 24).map c), need 18 244 [c 33, c 64, c 40, k 0]]
    [natural 18 64]

def arityName := member 246 19 379 317 [c 36, c 67, c 73, c 43]
    [on 19 (c 115 *ₑ (k (-1) +ₑ c 115)), eq 19 115 (c 120),
     ((c 19 *ₑ (k 1 +ₑ (c 120 *ₑ k (-1)))) *ₑ c 393),
     ((c 19 *ₑ (k 1 +ₑ (c 120 *ₑ k (-1)))) *ₑ (c 394 -ₑ (k 1 +ₑ (c 121 *ₑ k (-1))))),
     ((c 19 *ₑ (k 1 +ₑ (c 120 *ₑ k (-1)))) *ₑ c 121), ((c 19 *ₑ c 120) *ₑ c 395),
     ((c 19 *ₑ c 120) *ₑ (c 396 -ₑ (k 1 +ₑ (c 123 *ₑ k (-1))))), ((c 19 *ₑ c 120) *ₑ c 123),
     on 19 ((c 33 *ₑ c 121) -ₑ c 393), on 19 ((c 33 *ₑ c 122) -ₑ c 394),
     on 19 (((k (-2) +ₑ c 98) *ₑ c 123) -ₑ c 395), on 19 (((k (-2) +ₑ c 98) *ₑ c 124) -ₑ c 396)]
    [arrayRecord 19 36, need 19 7 ((List.range' 43 24).map c),
     need 19 7 ((List.range' 73 24).map c), exprRecord 19 97, exprRecord 19 106,
     need 19 243 [c 36, c 67, c 70, c 73, c 33, c 97, c 106]]
    [natural 19 33, natural 19 67, natural 19 70, natural 19 115,
     ⟨c 19, (k 2 +ₑ (c 70 *ₑ k (-1))), 118, 119⟩]

def arityFamily := member 246 20 380 317 [c 43, c 81, c 87, c 50]
    [on 20 (c 126 *ₑ (k (-1) +ₑ c 126)), eq 20 126 (c 131),
     ((c 20 *ₑ (k 1 +ₑ (c 131 *ₑ k (-1)))) *ₑ c 393),
     ((c 20 *ₑ (k 1 +ₑ (c 131 *ₑ k (-1)))) *ₑ (c 394 -ₑ (k 1 +ₑ (c 132 *ₑ k (-1))))),
     ((c 20 *ₑ (k 1 +ₑ (c 131 *ₑ k (-1)))) *ₑ c 132), ((c 20 *ₑ c 131) *ₑ c 395),
     ((c 20 *ₑ c 131) *ₑ (c 396 -ₑ (k 1 +ₑ (c 134 *ₑ k (-1))))), ((c 20 *ₑ c 131) *ₑ c 134),
     on 20 ((c 40 *ₑ c 132) -ₑ c 393), on 20 ((c 40 *ₑ c 133) -ₑ c 394),
     on 20 (((k (-2) +ₑ c 118) *ₑ c 134) -ₑ c 395), on 20 (((k (-2) +ₑ c 118) *ₑ c 135) -ₑ c 396)]
    [arrayRecord 20 33, arrayRecord 20 43, need 20 7 ((List.range' 50 24).map c),
     arrayRecord 20 74, need 20 7 ((List.range' 87 24).map c), exprRecord 20 117,
     need 20 241 [c 43, c 81, c 84, c 50, c 40, c 117, c 114, c 111, c 33, c 74]]
    [natural 20 40, natural 20 81, natural 20 84, natural 20 111, natural 20 114, natural 20 126,
     ⟨c 20, (k 2 +ₑ (c 84 *ₑ k (-1))), 129, 130⟩]

def sortsDiffer := member 246 21 381 317 [c 40, c 93, c 96, c 47]
    [eq 21 130 (k 2), eq 21 131 (c 141), eq 21 78 (k 2), eq 21 79 (c 148)]
    [arrayRecord 21 33, arrayRecord 21 40, need 21 7 ((List.range' 47 24).map c),
     exprRecord 21 77, arrayRecord 21 86, need 21 7 ((List.range' 96 24).map c),
     exprRecord 21 129, level 21 141, level 21 148, exprRecord 21 155,
     need 21 243 [c 40, c 93, c 126, c 96, c 120, c 129, c 155],
     need 21 241 [c 40, c 93, c 74, c 47, c 71, c 77, c 138, c 123, c 33, c 86],
     need 21 217 [c 141, c 148]]
    [natural 21 71, natural 21 74, natural 21 93, natural 21 120, natural 21 123, natural 21 126,
     natural 21 138, ⟨c 21, (k 2 +ₑ (c 126 *ₑ k (-1))), 164, 165⟩,
     ⟨c 21, (k 2 +ₑ (c 74 *ₑ k (-1))), 166, 167⟩]

def rowRef := member 246 22 382 318 [c 51, c 70, c 67, c 83, c 165]
    []
    [exprRecord 22 33, exprRecord 22 42, arrayRecord 22 51, exprRecord 22 58, arrayRecord 22 73,
     need 22 7 ((List.range' 134 24).map c), level 22 158, exprRecord 22 165, exprRecord 22 174,
     exprRecord 22 183, need 22 234 [c 51, c 70, c 67, c 83, c 134, c 98, c 174, c 183, c 131],
     need 22 233 [c 51, c 70, c 67, c 83, c 134, c 98], need 22 177 [c 183, c 33],
     need 22 177 [c 165, c 42], need 22 320 [c 51, c 70, c 67, c 83, k 0, c 33, c 42],
     need 22 222 [c 51, c 70, c 122, c 119, c 104, c 89, c 86, c 107, c 92, c 113, c 95, c 101,
       c 110, c 116, c 125, c 158, c 80, c 128],
     need 22 202 [c 165, c 98, c 86 +ₑ c 104, c 73, c 58],
     need 22 355 [c 51, c 70, c 67, c 83, c 131, c 73, k 0],
     need 22 319 [c 51, c 70, c 67, c 83, c 165, k 0]]
    [natural 22 67, natural 22 70, natural 22 80, natural 22 83, natural 22 86, natural 22 89,
     natural 22 92, natural 22 95, natural 22 98, natural 22 101, natural 22 104, natural 22 107,
     natural 22 110, natural 22 113, natural 22 116, natural 22 119, natural 22 122,
     natural 22 125, natural 22 128, natural 22 131]

def leafNil := member 246 23 383 319 [c 33, c 43, c 40, c 49, c 82, c 46]
    []
    [arrayRecord 23 33, need 23 7 ((List.range' 58 24).map c), exprRecord 23 82, exprRecord 23 91,
     exprRecord 23 100, need 23 234 [c 33, c 43, c 40, c 49, c 58, c 52, c 91, c 100, c 55]]
    [natural 23 40, natural 23 43, natural 23 46, natural 23 49, natural 23 52, natural 23 55,
     ⟨c 23, (c 46 +ₑ (c 52 *ₑ k (-1))), 109, 110⟩]

def leafRec := member 246 24 384 319 [c 42, c 73, c 56, c 104, c 327, c 92]
    [eq 24 77 (k 3), eq 24 78 (c 275), eq 24 79 (c 354)]
    [exprRecord 24 33, arrayRecord 24 42, arrayRecord 24 49, arrayRecord 24 59, level 24 66,
     exprRecord 24 76, arrayRecord 24 85, array 24 95, exprRecord 24 110, arrayRecord 24 122,
     arrayRecord 24 129, arrayRecord 24 163, arrayRecord 24 173, arrayRecord 24 180,
     arrayRecord 24 187, array 24 197, arrayRecord 24 206, array 24 219,
     need 24 7 ((List.range' 225 24).map c), level 24 249, exprRecord 24 259, arrayRecord 24 268,
     need 24 7 ((List.range' 275 24).map c), arrayRecord 24 299, array 24 306, exprRecord 24 327,
     exprRecord 24 336, exprRecord 24 345, array 24 354,
     need 24 235 [c 42, c 73, c 56, c 104, c 92, k 1, c 256, c 324],
     need 24 234 [c 42, c 73, c 56, c 104, c 225, c 142, c 336, c 345, c 216],
     need 24 222 [c 42, c 73, c 194, c 170, c 148, c 119, c 107, c 151, c 136, c 157, c 139,
       c 145, c 154, c 160, c 203, c 249, c 101, c 213],
     need 24 322 [c 107 +ₑ c 148, c 142, c 327, c 92, c 324, c 49, c 110],
     need 24 15 [c 110, c 76, c 122],
     need 24 232 [c 42, c 73, c 256, c 275, c 306, c 299, c 321, c 318, c 312, c 315, c 259],
     need 24 197 [c 122, c 321, c 187], need 24 61 [c 76, c 187, c 33],
     need 24 223 [c 42, c 73, c 173, c 85, c 268, c 180, c 59, c 95, c 219, c 197, c 66, c 163,
       c 206, c 129],
     need 24 181 [c 33, c 163, k 0, k 0, k 1],
     need 24 319 [c 42, c 73, c 56, c 104, c 327, k 1 +ₑ c 92]]
    [natural 24 56, natural 24 73, natural 24 92, natural 24 101, natural 24 104, natural 24 107,
     natural 24 119, natural 24 136, natural 24 139, natural 24 142, natural 24 145,
     natural 24 148, natural 24 151, natural 24 154, natural 24 157, natural 24 160,
     natural 24 170, natural 24 194, natural 24 203, natural 24 213, natural 24 216,
     natural 24 256, natural 24 312, natural 24 315, natural 24 318, natural 24 321,
     natural 24 324]

def teleNil := member 246 25 385 320 [c 51, c 61, c 58, c 67, c 64, c 33, c 42]
    []
    [exprRecord 25 33, exprRecord 25 42, arrayRecord 25 51, need 25 7 ((List.range' 76 24).map c),
     exprRecord 25 100, exprRecord 25 109,
     need 25 234 [c 51, c 61, c 58, c 67, c 76, c 70, c 100, c 109, c 73]]
    [natural 25 58, natural 25 61, natural 25 64, natural 25 67, natural 25 70, natural 25 73,
     ⟨c 25, (c 64 +ₑ (c 70 *ₑ k (-1))), 118, 119⟩]

def teleNone := member 246 26 386 320 [c 87, c 97, c 94, c 103, c 100, c 33, c 60]
    [eq 26 34 (k 6), eq 26 35 (c 42), eq 26 36 (c 51), eq 26 61 (k 6), eq 26 62 (c 69),
     eq 26 63 (c 78)]
    [exprRecord 26 33, exprRecord 26 42, exprRecord 26 51, exprRecord 26 60, exprRecord 26 69,
     exprRecord 26 78, arrayRecord 26 87,
     need 26 235 [c 87, c 97, c 94, c 103, c 100, k 0, c 106, c 109],
     need 26 320 [c 87, c 97, c 94, c 103, k 1 +ₑ c 100, c 51, c 78]]
    [natural 26 94, natural 26 97, natural 26 100, natural 26 103, natural 26 106, natural 26 109]

def teleSome := member 246 27 387 320 [c 87, c 97, c 94, c 103, c 100, c 33, c 60]
    [eq 27 34 (k 6), eq 27 35 (c 42), eq 27 36 (c 51), eq 27 61 (k 6), eq 27 62 (c 69),
     eq 27 63 (c 78)]
    [exprRecord 27 33, exprRecord 27 42, exprRecord 27 51, exprRecord 27 60, exprRecord 27 69,
     exprRecord 27 78, arrayRecord 27 87, exprRecord 27 109,
     need 27 7 ((List.range' 118 24).map c), arrayRecord 27 142, array 27 149,
     need 27 235 [c 87, c 97, c 94, c 103, c 100, k 1, c 106, c 167],
     need 27 232 [c 87, c 97, c 106, c 118, c 149, c 142, c 164, c 161, c 155, c 158, c 109],
     need 27 321 [c 164, c 167, c 42, c 69],
     need 27 320 [c 87, c 97, c 94, c 103, k 1 +ₑ c 100, c 51, c 78]]
    [natural 27 94, natural 27 97, natural 27 100, natural 27 103, natural 27 106, natural 27 155,
     natural 27 158, natural 27 161, natural 27 164, natural 27 167]

def fieldLeaf := member 246 28 388 321 [c 67, k 0, c 33, c 42]
    [eq 28 74 (c 81)]
    [exprRecord 28 33, exprRecord 28 42, arrayRecord 28 51, exprRecord 28 58, arrayRecord 28 70,
     arrayRecord 28 77, need 28 15 [c 33, c 58, c 70], need 28 15 [c 42, c 58, c 77],
     need 28 198 [c 70, c 67, c 51], need 28 198 [c 77, c 67, c 51]]
    [natural 28 67]

def fieldPi := member 246 29 389 321 [c 81, c 78, c 33, c 60]
    [eq 29 34 (k 6), eq 29 35 (c 42), eq 29 36 (c 51), eq 29 61 (k 6), eq 29 62 (c 42),
     eq 29 63 (c 69)]
    [exprRecord 29 33, exprRecord 29 42, exprRecord 29 51, exprRecord 29 60, exprRecord 29 69,
     need 29 321 [c 81, k (-1) +ₑ c 78, c 51, c 69]]
    [natural 29 78, natural 29 81, ⟨c 29, (k (-1) +ₑ c 78), 84, 85⟩]

def canon := member 246 30 390 322 [c 47, c 62, c 86, c 50, c 83, c 33, c 53]
    [eq 30 44 (c 62)]
    [arrayRecord 30 33, arrayRecord 30 40, exprRecord 30 53, exprRecord 30 65, exprRecord 30 74,
     exprRecord 30 86, exprRecord 30 95, arrayRecord 30 104, need 30 177 [c 86, c 74],
     need 30 206 [c 40, c 47], need 30 204 [c 40, c 74, c 104, c 65],
     need 30 8 [c 104, c 50, c 95], need 30 199 [c 95, c 83, c 33, c 53]]
    [natural 30 47, natural 30 50, natural 30 62, natural 30 83]

def matchNil := member 246 31 391 323 [c 33, c 43, c 40, c 49, c 82, c 46]
    []
    [arrayRecord 31 33, need 31 7 ((List.range' 58 24).map c), exprRecord 31 82, exprRecord 31 91,
     exprRecord 31 100, need 31 234 [c 33, c 43, c 40, c 49, c 58, c 52, c 91, c 100, c 55]]
    [natural 31 40, natural 31 43, natural 31 46, natural 31 49, natural 31 52, natural 31 55,
     ⟨c 31, (c 46 +ₑ (c 52 *ₑ k (-1))), 109, 110⟩]

def matchRec := member 246 32 392 323 [c 33, c 50, c 47, c 68, c 237, c 62]
    [eq 32 54 (k 3), eq 32 55 (c 185), eq 32 56 (c 264)]
    [arrayRecord 32 33, arrayRecord 32 40, exprRecord 32 53, exprRecord 32 74, arrayRecord 32 86,
     arrayRecord 32 123, need 32 7 ((List.range' 142 24).map c), level 32 166, exprRecord 32 176,
     need 32 7 ((List.range' 185 24).map c), arrayRecord 32 209, array 32 216, exprRecord 32 237,
     exprRecord 32 246, exprRecord 32 255, array 32 264,
     need 32 235 [c 33, c 50, c 47, c 68, c 62, k 1, c 173, c 234],
     need 32 234 [c 33, c 50, c 47, c 68, c 142, c 99, c 246, c 255, c 139],
     need 32 222 [c 33, c 50, c 130, c 120, c 105, c 83, c 71, c 108, c 93, c 114, c 96, c 102,
       c 111, c 117, c 133, c 166, c 65, c 136],
     need 32 322 [c 71 +ₑ c 105, c 99, c 237, c 62, c 234, c 40, c 74],
     need 32 15 [c 74, c 53, c 86],
     need 32 232 [c 33, c 50, c 173, c 185, c 216, c 209, c 231, c 228, c 222, c 225, c 176],
     need 32 197 [c 86, c 231, c 123], need 32 310 [c 33, c 50, c 173, c 264, c 123],
     need 32 323 [c 33, c 50, c 47, c 68, c 237, k 1 +ₑ c 62]]
    [natural 32 47, natural 32 50, natural 32 62, natural 32 65, natural 32 68, natural 32 71,
     natural 32 83, natural 32 93, natural 32 96, natural 32 99, natural 32 102, natural 32 105,
     natural 32 108, natural 32 111, natural 32 114, natural 32 117, natural 32 120,
     natural 32 130, natural 32 133, natural 32 136, natural 32 139, natural 32 173,
     natural 32 222, natural 32 225, natural 32 228, natural 32 231, natural 32 234]

def ctorMiss := member 251 6 128 309 [c 10, c 44, c 17, c 20, c 50, c 47, c 7]
    (reject 6 80 ((c 20 *ₑ k (-1)) +ₑ c 56))
    [arrayRecord 6 10, need 6 7 ((List.range' 20 24).map c), need 6 7 ((List.range' 56 24).map c),
     need 6 233 [c 10, c 44, c 17, c 50, c 56, c 53],
     need 6 309 [c 10, c 44, c 17, c 20, k 1 +ₑ c 50, c 47, c 7]]
    [natural 6 7, natural 6 17, natural 6 44, natural 6 47, natural 6 50, natural 6 53]

def clsAbsent := member 252 16 188 308 [c 17, c 58, c 27, c 61, c 51, c 67, k 1 +ₑ c 24]
    []
    [arrayRecord 16 17, need 16 7 ((List.range' 27 24).map c), arrayRecord 16 51, array 16 61,
     exprRecord 16 67, need 16 308 [c 17, c 58, c 27, c 61, c 51, c 67, c 24],
     need 16 309 [c 17, c 58, c 24, c 27, k 0, k 0, k 0]]
    [natural 16 24, natural 16 58]

def ctorNil := member 253 18 201 309 [c 22, c 56, c 29, c 32, c 92, k 0, k 0]
    []
    [arrayRecord 18 22, need 18 7 ((List.range' 32 24).map c), exprRecord 18 59,
     need 18 7 ((List.range' 68 24).map c), arrayRecord 18 95, array 18 102,
     need 18 232 [c 22, c 56, c 29, c 68, c 102, c 95, c 117, c 114, c 108, c 111, c 59]]
    [natural 18 29, natural 18 56, natural 18 92, natural 18 108, natural 18 111, natural 18 114,
     natural 18 117, ⟨c 18, (c 92 +ₑ (c 111 *ₑ k (-1))), 120, 121⟩]

def clsNil := member 254 22 152 308 [c 27, c 65, c 34, c 68, c 58, c 74, k 0]
    []
    [arrayRecord 22 27, need 22 7 ((List.range' 34 24).map c), arrayRecord 22 58, array 22 68,
     exprRecord 22 74]
    [natural 22 65]

def clsMatch := member 254 23 153 308 [c 30, c 71, c 40, c 74, c 64, c 80, k 1 +ₑ c 37]
    []
    [arrayRecord 23 30, need 23 7 ((List.range' 40 24).map c), arrayRecord 23 64, array 23 74,
     exprRecord 23 80, need 23 308 [c 30, c 71, c 40, c 74, c 64, c 80, c 37],
     need 23 309 [c 30, c 71, c 37, c 40, k 0, k 1, c 27],
     need 23 310 [c 30, c 71, c 37, c 74, c 64], need 23 318 [c 30, c 71, c 37, c 27, c 80],
     need 23 323 [c 30, c 71, c 37, c 27, c 80, k 0]]
    [natural 23 27, natural 23 37, natural 23 71]

def ctorHit := member 254 24 154 309 [c 27, c 61, c 34, c 37, c 64, k 1, c 64]
    []
    [arrayRecord 24 27, need 24 7 ((List.range' 37 24).map c),
     need 24 233 [c 27, c 61, c 34, c 64, c 37, c 67]]
    [natural 24 34, natural 24 61, natural 24 64, natural 24 67]

def leafOrd := member 254 25 155 319 [c 27, c 37, c 34, c 43, c 52, c 40]
    []
    [arrayRecord 25 27, exprRecord 25 52,
     need 25 235 [c 27, c 37, c 34, c 43, c 40, k 0, c 46, c 49],
     need 25 319 [c 27, c 37, c 34, c 43, c 52, k 1 +ₑ c 40]]
    [natural 25 34, natural 25 37, natural 25 40, natural 25 43, natural 25 46, natural 25 49]

def matchOrd := member 254 26 156 323 [c 27, c 37, c 34, c 43, c 52, c 40]
    []
    [arrayRecord 26 27, exprRecord 26 52,
     need 26 235 [c 27, c 37, c 34, c 43, c 40, k 0, c 46, c 49],
     need 26 323 [c 27, c 37, c 34, c 43, c 52, k 1 +ₑ c 40]]
    [natural 26 34, natural 26 37, natural 26 40, natural 26 43, natural 26 46, natural 26 49]

def rowMembers : List Member :=
  [row]
def clsMembers : List Member :=
  [clsApart, clsAbsent, clsNil, clsMatch]
def ctorMembers : List Member :=
  [ctorMiss, ctorNil, ctorHit]
def keyMatchMembers : List Member :=
  [keyMatch]
def keyMatchNoMembers : List Member :=
  [keyLevels, keyPairs]
def pairsMembers : List Member :=
  [pairsNil, pairsCons]
def pairsNoMembers : List Member :=
  [pairsLength, pairsAt]
def pairLitMembers : List Member :=
  [litEq, litAlias]
def pairNoMembers : List Member :=
  [noScope, noForm, noAlias]
def aliasMembers : List Member :=
  [aliasHere]
def aliasNoMembers : List Member :=
  [aliasSame, notDefn, badValue, notInd, arityName, arityFamily, sortsDiffer]
def rowRefMembers : List Member :=
  [rowRef]
def rowRefLeafMembers : List Member :=
  [leafNil, leafRec, leafOrd]
def teleRelMembers : List Member :=
  [teleNil, teleNone, teleSome]
def fieldRelMembers : List Member :=
  [fieldLeaf, fieldPi]
def canonLeafMembers : List Member :=
  [canon]
def rowMatchMembers : List Member :=
  [matchNil, matchRec, matchOrd]

def checkRow (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 307 rowMembers
def checkCls (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 308 clsMembers
def checkCtor (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 309 ctorMembers
def checkKeyMatch (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 310 keyMatchMembers
def checkKeyMatchNo (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 311 keyMatchNoMembers
def checkPairs (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 312 pairsMembers
def checkPairsNo (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 313 pairsNoMembers
def checkPairLit (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 314 pairLitMembers
def checkPairNo (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 315 pairNoMembers
def checkAlias (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 316 aliasMembers
def checkAliasNo (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 317 aliasNoMembers
def checkRowRef (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 318 rowRefMembers
def checkRowRefLeaf (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 319 rowRefLeafMembers
def checkTeleRel (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 320 teleRelMembers
def checkFieldRel (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 321 fieldRelMembers
def checkCanonLeaf (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 322 canonLeafMembers
def checkRowMatch (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 323 rowMatchMembers

/-- Every provider on the seventeen selection buses is one of the listed rules. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkRow key && checkCls key && checkCtor key && checkKeyMatch key &&
    checkKeyMatchNo key && checkPairs key && checkPairsNo key && checkPairLit key &&
    checkPairNo key && checkAlias key && checkAliasNo key && checkRowRef key &&
    checkRowRefLeaf key && checkTeleRel key && checkFieldRel key && checkCanonLeaf key &&
    checkRowMatch key

def members : List Member :=
  rowMembers ++ clsMembers ++ ctorMembers ++ keyMatchMembers ++ keyMatchNoMembers ++
    pairsMembers ++ pairsNoMembers ++ pairLitMembers ++ pairNoMembers ++ aliasMembers ++
    aliasNoMembers ++ rowRefMembers ++ rowRefLeafMembers ++ teleRelMembers ++ fieldRelMembers ++
    canonLeafMembers ++ rowMatchMembers

end VLean.K.Nested.Select
