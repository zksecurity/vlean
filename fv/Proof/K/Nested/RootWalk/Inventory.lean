import Proof.K.Nested.Replace.Inventory

/-! Provider layouts of the last 39 rules of the certificate walk in
`crates/vlean-circuit/src/rule/nested_public/walk.rs`: the container reading
(buses 284 to 286) and everything from `NpImgArr` on (buses 290 to 304).
Thirty-eight of them share AIR 244 of the exported candidate circuit. The field
step in `Type` is grouped with other families in AIR 254. The AIR, the selector
and the multiplicity column of each rule are stated here. -/

set_option autoImplicit false
namespace VLean.K.Nested.RootWalk
open Swirl
open LevelNorm (Member Split on eq need natural level array)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

private def member (air selector mult bus : Nat) (message zeros : List Swirl.Expr)
    (reads : List Interaction) (splits : List Split) : Member :=
  { selector, bus, message, zeros, reads, splits, air, mult }

def entryOk := member 244 76 545 284 [c 96, c 143, c 112, c 155, k 1, c 182, c 179]
    [eq 76 147 (k 3), eq 76 148 (c 112)]
    [arrayRecord 76 86, arrayRecord 76 96, exprRecord 76 103,
     need 76 7 ((List.range' 112 24).map c), arrayRecord 76 136, exprRecord 76 146,
     need 76 7 ((List.range' 155 24).map c), need 76 7 ((List.range' 185 24).map c),
     exprRecord 76 209, need 76 242 [c 96, c 143, k 0, c 155, c 93, c 209, c 182, c 179, c 185],
     need 76 199 [c 209, c 179 +ₑ c 182, c 136, c 103], need 76 15 [c 103, c 146, c 86]]
    [natural 76 93, natural 76 143, natural 76 179, natural 76 182]

def entryName := member 244 77 546 284 [c 96, c 143, c 112, c 155, k 0, k 0, k 0]
    [eq 77 147 (k 3), on 77 ((c 112 *ₑ k (-1) +ₑ c 148) *ₑ c 218),
     on 77 ((c 112 *ₑ k (-1) +ₑ c 148) *ₑ c 219 -ₑ (k 1 +ₑ c 218 *ₑ k (-1))), on 77 (c 218)]
    [arrayRecord 77 86, arrayRecord 77 96, exprRecord 77 103,
     need 77 7 ((List.range' 112 24).map c), arrayRecord 77 136, exprRecord 77 146,
     need 77 7 ((List.range' 155 24).map c), need 77 7 ((List.range' 185 24).map c),
     exprRecord 77 209, need 77 242 [c 96, c 143, k 0, c 155, c 93, c 209, c 182, c 179, c 185],
     need 77 199 [c 209, c 179 +ₑ c 182, c 136, c 103], need 77 15 [c 103, c 146, c 86]]
    [natural 77 93, natural 77 143, natural 77 179, natural 77 182]

def entryHead := member 244 78 547 284 [c 96, c 143, c 112, c 155, k 0, k 0, k 0]
    [on 78 ((k (-3) +ₑ c 147) *ₑ c 218),
     on 78 ((k (-3) +ₑ c 147) *ₑ c 219 -ₑ (k 1 +ₑ c 218 *ₑ k (-1))), on 78 (c 218)]
    [arrayRecord 78 86, arrayRecord 78 96, exprRecord 78 103,
     need 78 7 ((List.range' 112 24).map c), arrayRecord 78 136, exprRecord 78 146,
     need 78 7 ((List.range' 155 24).map c), need 78 7 ((List.range' 185 24).map c),
     exprRecord 78 209, need 78 242 [c 96, c 143, k 0, c 155, c 93, c 209, c 182, c 179, c 185],
     need 78 199 [c 209, c 179 +ₑ c 182, c 136, c 103], need 78 15 [c 103, c 146, c 86]]
    [natural 78 93, natural 78 143, natural 78 179, natural 78 182]

def entryShort := member 244 79 548 284 [c 89, c 127, c 96, c 130, k 0, k 0, k 0]
    []
    [arrayRecord 79 89, need 79 7 ((List.range' 96 24).map c), arrayRecord 79 120,
     need 79 7 ((List.range' 130 24).map c), need 79 7 ((List.range' 163 24).map c),
     exprRecord 79 187, exprRecord 79 196,
     need 79 242 [c 89, c 127, k 0, c 130, c 86, c 196, c 160, c 157, c 163],
     need 79 201 [c 196, c 154, c 120, c 187]]
    [natural 79 86, natural 79 127, natural 79 154, natural 79 157, natural 79 160,
     ⟨c 79, k (-1) +ₑ c 154 *ₑ k (-1) +ₑ c 157 +ₑ c 160, 205, 206⟩]

def entryKind := member 244 80 549 284 [c 86, c 117, c 93, c 120, k 0, k 0, k 0]
    []
    [arrayRecord 80 86, need 80 7 ((List.range' 93 24).map c),
     need 80 7 ((List.range' 120 24).map c), need 80 244 [c 86, c 117, c 120, k 2]]
    [natural 80 117]

def containerNil := member 244 81 550 285 [c 103, c 141, c 110, c 144, c 86, k 0]
    [eq 81 144 (c 138), on 81 (c 87)]
    [arrayRecord 81 86, arrayRecord 81 93, arrayRecord 81 103,
     need 81 7 ((List.range' 110 24).map c), arrayRecord 81 134, exprRecord 81 153,
     need 81 241 [c 103, c 141, k 0, c 110, c 100, c 153, c 150, c 147, c 93, c 134]]
    [natural 81 100, natural 81 141, natural 81 144, natural 81 147, natural 81 150]

def containerKeep := member 244 82 551 285 [c 110, c 157, c 117, c 163, c 86, c 209]
    [eq 82 232 (k 3), eq 82 233 (c 166), eq 82 149 (k 3), eq 82 150 (c 166), eq 82 151 (c 190),
     on 82 (c 191), on 82 (c 203), eq 82 216 (k 1), eq 82 217 (c 202), eq 82 218 (c 148)]
    [arrayRecord 82 86, arrayRecord 82 93, arrayRecord 82 100, arrayRecord 82 110,
     need 82 7 ((List.range' 117 24).map c), arrayRecord 82 141, exprRecord 82 148,
     need 82 7 ((List.range' 166 24).map c), array 82 190, arrayRecord 82 202, arrayRecord 82 215,
     exprRecord 82 222, exprRecord 82 231,
     need 82 241 [c 110, c 157, k 0, c 117, c 107, c 222, c 212, c 196, c 100, c 141],
     need 82 8 [c 141, c 163, c 231], need 82 284 [c 110, c 157, c 117, c 166, k 1, c 209, c 199],
     need 82 285 [c 110, c 157, c 117, k 1 +ₑ c 163, c 93, c 160], need 82 60 [c 215, c 93, c 86]]
    [natural 82 107, natural 82 157, natural 82 160, natural 82 163, natural 82 196, natural 82 199,
     natural 82 209, natural 82 212]

def containerSkip := member 244 83 552 285 [c 103, c 141, c 110, c 147, c 86, c 144]
    [eq 83 190 (k 3), eq 83 191 (c 150)]
    [arrayRecord 83 86, arrayRecord 83 93, arrayRecord 83 103,
     need 83 7 ((List.range' 110 24).map c), arrayRecord 83 134,
     need 83 7 ((List.range' 150 24).map c), exprRecord 83 180, exprRecord 83 189,
     need 83 241 [c 103, c 141, k 0, c 110, c 100, c 180, c 177, c 174, c 93, c 134],
     need 83 8 [c 134, c 147, c 189], need 83 284 [c 103, c 141, c 110, c 150, k 0, k 0, k 0],
     need 83 285 [c 103, c 141, c 110, k 1 +ₑ c 147, c 86, c 144]]
    [natural 83 100, natural 83 141, natural 83 144, natural 83 147, natural 83 174, natural 83 177]

def resEmpty := member 244 84 553 286 [c 103, c 141, c 110, c 150, c 86]
    [on 84 (c 87)]
    [arrayRecord 84 86, arrayRecord 84 93, arrayRecord 84 103,
     need 84 7 ((List.range' 110 24).map c), arrayRecord 84 134, exprRecord 84 153,
     need 84 241 [c 103, c 141, k 0, c 110, c 100, c 153, c 150, c 147, c 93, c 134],
     need 84 285 [c 103, c 141, c 110, k 0, c 86, c 144]]
    [natural 84 100, natural 84 141, natural 84 144, natural 84 147, natural 84 150]

def resSome := member 244 85 554 286 [c 103, c 141, c 110, c 144, c 86]
    [eq 85 87 (k 1)]
    [arrayRecord 85 86, arrayRecord 85 93, arrayRecord 85 103,
     need 85 7 ((List.range' 110 24).map c), arrayRecord 85 134, exprRecord 85 153,
     need 85 241 [c 103, c 141, k 0, c 110, c 100, c 153, c 150, c 147, c 93, c 134],
     need 85 285 [c 103, c 141, c 110, k 0, c 86, c 144]]
    [natural 85 100, natural 85 141, natural 85 144, natural 85 147, natural 85 150]

def imgNil := member 244 48 517 290 [c 93, c 100, c 117, c 110, c 103, k 0, c 86]
    [on 48 (c 87)]
    [arrayRecord 48 86, arrayRecord 48 93, arrayRecord 48 103, arrayRecord 48 110,
     arrayRecord 48 117]
    [natural 48 100]

def imgMember := member 244 49 518 290 [c 100, c 116, c 287, c 280, c 273, k 1 +ₑ c 242, c 93]
    [eq 49 94 (k 1), eq 49 95 (c 86), eq 49 96 (c 245), eq 49 97 (k 1 +ₑ c 242), eq 49 265 (k 3),
     eq 49 266 (c 294), eq 49 108 (k 3), eq 49 109 (c 294), eq 49 110 (c 222)]
    [arrayRecord 49 86, arrayRecord 49 93, arrayRecord 49 100, exprRecord 49 107,
     arrayRecord 49 119, level 49 126, arrayRecord 49 133, array 49 140, arrayRecord 49 155,
     arrayRecord 49 186, arrayRecord 49 193, array 49 203, arrayRecord 49 212, array 49 222,
     level 49 228, arrayRecord 49 235, exprRecord 49 245, arrayRecord 49 257, exprRecord 49 264,
     arrayRecord 49 273, arrayRecord 49 280, arrayRecord 49 287,
     need 49 7 ((List.range' 294 24).map c),
     need 49 222 [c 100, c 116, c 200, c 183, c 254, c 152, c 149, c 171, c 162, c 177, c 165,
       c 168, c 174, c 180, c 209, c 228, c 146, c 219],
     need 49 223 [c 100, c 116, c 186, c 133, c 235, c 193, c 119, c 140, c 222, c 203, c 126,
       c 257, c 212, c 155],
     need 49 290 [c 100, c 116, c 287, c 280, c 273, c 242, c 86],
     need 49 8 [c 257, c 242 +ₑ c 254 *ₑ k (-1), c 264], need 49 61 [c 107, c 186, c 245]]
    [natural 49 116, natural 49 146, natural 49 149, natural 49 152, natural 49 162, natural 49 165,
     natural 49 168, natural 49 171, natural 49 174, natural 49 177, natural 49 180, natural 49 183,
     natural 49 200, natural 49 209, natural 49 219, natural 49 242, natural 49 254,
     ⟨c 49, c 242 +ₑ c 254 *ₑ k (-1), 318, 319⟩,
     ⟨c 49, k (-1) +ₑ c 242 *ₑ k (-1) +ₑ c 254 +ₑ c 261, 320, 321⟩]

def imgFrame := member 244 50 519 290 [c 100, c 107, c 307, c 300, c 293, k 1 +ₑ c 242, c 93]
    [eq 50 94 (k 1), eq 50 95 (c 86), eq 50 96 (c 245), eq 50 97 (k 1 +ₑ c 242), on 50 (c 278)]
    [arrayRecord 50 86, arrayRecord 50 93, arrayRecord 50 100, arrayRecord 50 110,
     exprRecord 50 117, level 50 126, arrayRecord 50 133, array 50 140, arrayRecord 50 155,
     arrayRecord 50 186, arrayRecord 50 193, array 50 203, arrayRecord 50 212, array 50 222,
     level 50 228, arrayRecord 50 235, exprRecord 50 245, arrayRecord 50 254, arrayRecord 50 261,
     exprRecord 50 268, array 50 277, arrayRecord 50 286, arrayRecord 50 293, arrayRecord 50 300,
     arrayRecord 50 307,
     need 50 222 [c 100, c 107, c 200, c 183, c 283, c 152, c 149, c 171, c 162, c 177, c 165,
       c 168, c 174, c 180, c 209, c 228, c 146, c 219],
     need 50 223 [c 100, c 107, c 186, c 133, c 235, c 193, c 110, c 140, c 222, c 203, c 126,
       c 286, c 212, c 155],
     need 50 290 [c 100, c 107, c 307, c 300, c 293, c 242, c 86],
     need 50 8 [c 307, c 242 +ₑ c 283 *ₑ k (-1) +ₑ c 290 *ₑ k (-1), c 268],
     need 50 15 [c 268, c 117, c 254], need 50 175 [k 7, k 0, k 0, k 0, c 86, c 277, c 254, c 261],
     need 50 61 [c 117, c 261, c 245]]
    [natural 50 107, natural 50 146, natural 50 149, natural 50 152, natural 50 162, natural 50 165,
     natural 50 168, natural 50 171, natural 50 174, natural 50 177, natural 50 180, natural 50 183,
     natural 50 200, natural 50 209, natural 50 219, natural 50 242, natural 50 283,
     ⟨c 50, c 242 +ₑ c 283 *ₑ k (-1) +ₑ c 290 *ₑ k (-1), 314, 315⟩,
     ⟨c 50, k (-1) +ₑ c 242 *ₑ k (-1) +ₑ c 283 +ₑ c 290 +ₑ c 311, 316, 317⟩]

def imgNone := member 244 51 520 290 [c 100, c 107, c 260, c 253, c 246, k 1 +ₑ c 233, c 93]
    [eq 51 94 (k 1), eq 51 95 (c 86), eq 51 96 (c 267), eq 51 97 (k 1 +ₑ c 233), on 51 (c 268),
     on 51 (c 269)]
    [arrayRecord 51 86, arrayRecord 51 93, arrayRecord 51 100, arrayRecord 51 110, level 51 117,
     arrayRecord 51 124, array 51 131, arrayRecord 51 146, arrayRecord 51 177, arrayRecord 51 184,
     array 51 194, arrayRecord 51 203, array 51 213, level 51 219, arrayRecord 51 226,
     arrayRecord 51 239, arrayRecord 51 246, arrayRecord 51 253, arrayRecord 51 260,
     exprRecord 51 267,
     need 51 222 [c 100, c 107, c 191, c 174, c 236, c 143, c 140, c 162, c 153, c 168, c 156,
       c 159, c 165, c 171, c 200, c 219, c 137, c 210],
     need 51 223 [c 100, c 107, c 177, c 124, c 226, c 184, c 110, c 131, c 213, c 194, c 117,
       c 239, c 203, c 146],
     need 51 290 [c 100, c 107, c 260, c 253, c 246, c 233, c 86]]
    [natural 51 107, natural 51 137, natural 51 140, natural 51 143, natural 51 153, natural 51 156,
     natural 51 159, natural 51 162, natural 51 165, natural 51 168, natural 51 171, natural 51 174,
     natural 51 191, natural 51 200, natural 51 210, natural 51 233, natural 51 236,
     ⟨c 51, k (-1) +ₑ c 233 *ₑ k (-1) +ₑ c 236, 276, 277⟩]

def ctorNf := member 244 52 521 291 [c 93, c 149, c 315, c 308, c 301, c 173, c 338, c 142, c 118,
  c 294, c 109, c 322, c 329]
    [on 52 (c 279)]
    [arrayRecord 52 86, arrayRecord 52 93, exprRecord 52 100, exprRecord 52 109,
     need 52 7 ((List.range' 118 24).map c), arrayRecord 52 142, arrayRecord 52 152, level 52 159,
     arrayRecord 52 166, array 52 176, arrayRecord 52 191, arrayRecord 52 222, arrayRecord 52 229,
     array 52 239, arrayRecord 52 248, array 52 258, level 52 264, arrayRecord 52 271, array 52 278,
     arrayRecord 52 287, arrayRecord 52 294, arrayRecord 52 301, arrayRecord 52 308,
     arrayRecord 52 315, arrayRecord 52 322, exprRecord 52 329, array 52 338,
     need 52 222 [c 93, c 149, c 236, c 219, c 284, c 188, c 185, c 207, c 198, c 213, c 201,
       c 204, c 210, c 216, c 245, c 264, c 182, c 255],
     need 52 223 [c 93, c 149, c 222, c 166, c 271, c 229, c 152, c 176, c 258, c 239, c 159,
       c 287, c 248, c 191],
     need 52 290 [c 93, c 149, c 315, c 308, c 301, c 284 +ₑ c 291 +ₑ c 319, c 86],
     need 52 172 [c 294, k 0, c 173, c 109, c 100], need 52 176 [c 100, c 86, c 329],
     need 52 175 [k 7, k 0, k 0, k 0, c 86, c 278, c 142, c 322]]
    [natural 52 149, natural 52 173, natural 52 182, natural 52 185, natural 52 188, natural 52 198,
     natural 52 201, natural 52 204, natural 52 207, natural 52 210, natural 52 213, natural 52 216,
     natural 52 219, natural 52 236, natural 52 245, natural 52 255, natural 52 284]

def uniform := member 244 53 522 292 [c 86, c 144, c 120]
    []
    [arrayRecord 53 86, exprRecord 53 93, exprRecord 53 102, exprRecord 53 111,
     need 53 7 ((List.range' 120 24).map c), arrayRecord 53 147, level 53 154, arrayRecord 53 161,
     array 53 168, arrayRecord 53 183, arrayRecord 53 214, arrayRecord 53 221, array 53 231,
     arrayRecord 53 240, array 53 250, level 53 256, arrayRecord 53 263, exprRecord 53 270,
     arrayRecord 53 285,
     need 53 222 [c 86, c 144, c 228, c 211, c 282, c 180, c 177, c 199, c 190, c 205, c 193,
       c 196, c 202, c 208, c 237, c 256, c 174, c 247],
     need 53 223 [c 86, c 144, c 214, c 161, c 263, c 221, c 147, c 168, c 250, c 231, c 154,
       c 285, c 240, c 183],
     need 53 227 [c 86, c 144, c 295, c 279, c 120, c 292, c 102, c 111],
     need 53 185 [c 111, c 285, c 282, c 282 +ₑ c 289, c 282, k 0],
     need 53 203 [c 221, c 111, c 270], need 53 179 [c 270, c 285, c 250, k 0, c 282, c 93],
     need 53 181 [c 93, c 285, k 0, k 0, k 0]]
    [natural 53 144, natural 53 174, natural 53 177, natural 53 180, natural 53 190, natural 53 193,
     natural 53 196, natural 53 199, natural 53 202, natural 53 205, natural 53 208, natural 53 211,
     natural 53 228, natural 53 237, natural 53 247, natural 53 279, natural 53 282, natural 53 292,
     natural 53 295]

def fieldsNil := member 244 54 523 293 [c 89, c 96, c 86, c 113, c 119, c 125, c 122, c 99, c 106,
  c 116]
    [eq 54 116 (c 103)]
    [arrayRecord 54 89, arrayRecord 54 99, arrayRecord 54 106, level 54 125]
    [natural 54 86, natural 54 96, natural 54 113, natural 54 116, natural 54 119, natural 54 122]

def fieldsSmall := member 244 55 524 293 [c 89, c 99, c 86, c 137, c 143, c 149, c 146, c 120,
  c 130, c 140]
    [eq 55 112 (k 1), eq 55 113 (c 96), eq 55 114 (c 102), eq 55 157 (k 2), eq 55 158 (c 165),
     eq 55 137 (k 1), on 55 (c 143)]
    [arrayRecord 55 89, exprRecord 55 102, exprRecord 55 111, arrayRecord 55 120,
     arrayRecord 55 130, level 55 149, exprRecord 55 156, level 55 165,
     need 55 8 [c 120, c 140, c 111],
     need 55 253 [c 89, c 99, c 86, c 127, c 140 +ₑ c 146, c 102, c 156],
     need 55 293 [c 89, c 99, c 86, c 137, c 143, c 149, c 146, c 120, c 130, k 1 +ₑ c 140]]
    [natural 55 86, natural 55 96, natural 55 99, natural 55 127, natural 55 137, natural 55 140,
     natural 55 143, natural 55 146]

def fieldsZero := member 244 56 525 293 [c 89, c 99, c 86, c 137, c 143, c 149, c 146, c 120,
  c 130, c 140]
    [eq 56 112 (k 1), eq 56 113 (c 96), eq 56 114 (c 102), eq 56 157 (k 2), eq 56 158 (c 165),
     eq 56 137 (k 1), eq 56 143 (k 1), on 56 (c 173)]
    [arrayRecord 56 89, exprRecord 56 102, exprRecord 56 111, arrayRecord 56 120,
     arrayRecord 56 130, level 56 149, exprRecord 56 156, level 56 165, level 56 172,
     need 56 8 [c 120, c 140, c 111],
     need 56 253 [c 89, c 99, c 86, c 127, c 140 +ₑ c 146, c 102, c 156],
     need 56 214 [c 165, c 172, k 2],
     need 56 293 [c 89, c 99, c 86, c 137, c 143, c 149, c 146, c 120, c 130, k 1 +ₑ c 140]]
    [natural 56 86, natural 56 96, natural 56 99, natural 56 127, natural 56 137, natural 56 140,
     natural 56 143, natural 56 146]

def fieldsIndex := member 244 57 526 293 [c 89, c 102, c 86, c 140, c 146, c 152, c 149, c 123,
  c 133, c 143]
    [eq 57 115 (k 1), eq 57 116 (c 99), eq 57 117 (c 105), eq 57 160 (k 2), eq 57 161 (c 168),
     eq 57 140 (k 1), eq 57 146 (k 1), on 57 (c 176), on 57 ((k (-2) +ₑ c 96) *ₑ c 182),
     on 57 ((k (-2) +ₑ c 96) *ₑ c 183 -ₑ (k 1 +ₑ c 182 *ₑ k (-1))), on 57 (c 182)]
    [arrayRecord 57 89, exprRecord 57 105, exprRecord 57 114, arrayRecord 57 123,
     arrayRecord 57 133, level 57 152, exprRecord 57 159, level 57 168, level 57 175,
     need 57 8 [c 123, c 143, c 114],
     need 57 253 [c 89, c 102, c 86, c 130, c 143 +ₑ c 149, c 105, c 159],
     need 57 214 [c 168, c 175, c 96], need 57 68 [c 133, c 114, k 1],
     need 57 293 [c 89, c 102, c 86, c 140, c 146, c 152, c 149, c 123, c 133, k 1 +ₑ c 143]]
    [natural 57 86, natural 57 96, natural 57 99, natural 57 102, natural 57 130, natural 57 140,
     natural 57 143, natural 57 146, natural 57 149]

def holesNil := member 244 58 527 299 [c 86, c 93, k 0]
    []
    [arrayRecord 58 86]
    [natural 58 93]

def holesStep := member 244 59 528 299 [c 86, c 93, k 1 +ₑ c 277]
    [eq 59 229 (k 1), eq 59 230 (c 243 +ₑ c 277), eq 59 231 (c 212)]
    [arrayRecord 59 86, arrayRecord 59 96, level 59 103, arrayRecord 59 110, array 59 117,
     arrayRecord 59 132, arrayRecord 59 163, arrayRecord 59 170, array 59 180, arrayRecord 59 189,
     array 59 199, level 59 205, exprRecord 59 212, arrayRecord 59 221, exprRecord 59 228,
     arrayRecord 59 246, need 59 7 ((List.range' 253 24).map c), exprRecord 59 280,
     exprRecord 59 289,
     need 59 222 [c 86, c 93, c 177, c 160, c 243, c 129, c 126, c 148, c 139, c 154, c 142, c 145,
       c 151, c 157, c 186, c 205, c 123, c 196],
     need 59 223 [c 86, c 93, c 163, c 110, c 221, c 170, c 96, c 117, c 199, c 180, c 103, c 246,
       c 189, c 132],
     need 59 299 [c 86, c 93, c 277],
     need 59 226 [c 86, c 93, c 277, c 253, c 240, c 237, c 280, c 289],
     need 59 203 [c 163, c 289, c 212], need 59 8 [c 110, c 277, c 228]]
    [natural 59 93, natural 59 123, natural 59 126, natural 59 129, natural 59 139, natural 59 142,
     natural 59 145, natural 59 148, natural 59 151, natural 59 154, natural 59 157, natural 59 160,
     natural 59 177, natural 59 186, natural 59 196, natural 59 237, natural 59 240, natural 59 243,
     natural 59 277]

def seedFuelNil := member 244 60 529 301 [c 86, c 100, c 93, k 0, k 1024]
    []
    [arrayRecord 60 86, arrayRecord 60 93]
    [natural 60 100]

def seedFuelStep := member 244 61 530 301 [c 92, c 118, c 111, k 1 +ₑ c 121, c 89]
    [on 61 (c 124 *ₑ (k (-1) +ₑ c 124)),
     on 61 (c 124 *ₑ (k (-1024) +ₑ c 86 +ₑ c 108 *ₑ k (-1)) -ₑ c 125),
     eq 61 89 (k 1024 +ₑ c 108 +ₑ c 125)]
    [arrayRecord 61 92, exprRecord 61 99, arrayRecord 61 111,
     need 61 301 [c 92, c 118, c 111, c 121, c 86], need 61 8 [c 111, c 121, c 99],
     need 61 187 [c 99, c 108]]
    [natural 61 86, natural 61 89, natural 61 108, natural 61 118, natural 61 121,
     ⟨c 61, k 1024 +ₑ c 86 *ₑ k (-1) +ₑ c 108 +ₑ c 125 *ₑ k 2, 126, 127⟩]

def seedMapNil := member 244 62 531 304 [c 86, c 93, c 96, c 103, c 110]
    [on 62 (c 104), on 62 (c 111)]
    [arrayRecord 62 86, arrayRecord 62 96, arrayRecord 62 103, arrayRecord 62 110]
    [natural 62 93]

def seedMapCons := member 244 63 532 304 [c 86, c 93, c 163, c 273, c 296]
    [on 63 (c 244), eq 63 251 (k 1), eq 63 252 (c 243), eq 63 253 (c 264), eq 63 258 (k 1),
     eq 63 259 (c 243), eq 63 260 (c 287), on 63 (c 231)]
    [arrayRecord 63 86, arrayRecord 63 96, level 63 103, arrayRecord 63 110, array 63 117,
     arrayRecord 63 132, arrayRecord 63 163, arrayRecord 63 170, arrayRecord 63 177, array 63 187,
     arrayRecord 63 196, array 63 206, level 63 212, arrayRecord 63 219, arrayRecord 63 226,
     arrayRecord 63 236, arrayRecord 63 243, arrayRecord 63 250, arrayRecord 63 257,
     exprRecord 63 264, arrayRecord 63 273, arrayRecord 63 280, exprRecord 63 287,
     arrayRecord 63 296, arrayRecord 63 303, exprRecord 63 310,
     need 63 222 [c 86, c 93, c 184, c 160, c 233, c 129, c 126, c 148, c 139, c 154, c 142, c 145,
       c 151, c 157, c 193, c 212, c 123, c 203],
     need 63 223 [c 86, c 93, c 170, c 110, c 219, c 177, c 96, c 117, c 206, c 187, c 103, c 236,
       c 196, c 132],
     need 63 60 [c 250, c 280, c 273], need 63 60 [c 257, c 303, c 296],
     need 63 179 [c 264, c 236, c 206, k 0, c 233, c 310], need 63 60 [c 170, c 163, c 226],
     need 63 176 [c 310, c 226, c 287], need 63 304 [c 86, c 93, c 163, c 280, c 303]]
    [natural 63 93, natural 63 123, natural 63 126, natural 63 129, natural 63 139, natural 63 142,
     natural 63 145, natural 63 148, natural 63 151, natural 63 154, natural 63 157, natural 63 160,
     natural 63 184, natural 63 193, natural 63 203, natural 63 233]

def seed := member 244 64 533 302 [c 89, c 122, c 96]
    [eq 64 119 (c 328), on 64 (c 339), eq 64 135 (k 3), eq 64 136 (c 283)]
    [arrayRecord 64 89, exprRecord 64 99, arrayRecord 64 108, arrayRecord 64 115, exprRecord 64 125,
     exprRecord 64 134, arrayRecord 64 143, arrayRecord 64 150, arrayRecord 64 160, level 64 167,
     arrayRecord 64 174, array 64 181, arrayRecord 64 196, arrayRecord 64 227, arrayRecord 64 234,
     array 64 244, arrayRecord 64 253, array 64 263, level 64 269, arrayRecord 64 276,
     need 64 7 ((List.range' 283 24).map c), array 64 307, arrayRecord 64 331, arrayRecord 64 338,
     need 64 222 [c 89, c 122, c 241, c 224, c 325, c 193, c 190, c 212, c 203, c 218, c 206,
       c 209, c 215, c 221, c 250, c 269, c 187, c 260],
     need 64 223 [c 89, c 122, c 227, c 174, c 276, c 234, c 160, c 181, c 263, c 244, c 167,
       c 331, c 253, c 196],
     need 64 232 [c 89, c 122, c 96, c 283, c 307, c 108, c 328, c 322, k 0, c 316, c 125],
     need 64 304 [c 89, c 122, c 174, c 108, c 115],
     need 64 281 [c 89, c 122, c 325 +ₑ c 335, c 283, c 307, c 115, c 319, c 99],
     need 64 273 [c 89, c 122, c 157, c 313, c 338, c 338, c 338, c 338, c 307, c 115, c 143,
       c 150],
     need 64 8 [c 143, k 0, c 134], need 64 301 [c 89, c 122, c 115, c 119, c 86]]
    [natural 64 86, natural 64 96, natural 64 122, natural 64 157, natural 64 187, natural 64 190,
     natural 64 193, natural 64 203, natural 64 206, natural 64 209, natural 64 212, natural 64 215,
     natural 64 218, natural 64 221, natural 64 224, natural 64 241, natural 64 250, natural 64 260,
     natural 64 313, natural 64 316, natural 64 319, natural 64 322, natural 64 325, natural 64 328,
     ⟨c 64, c 86 +ₑ c 313 *ₑ k (-1), 345, 346⟩]

def absCtor := member 244 65 534 294 [c 86, c 117, c 93, c 250, c 263]
    [on 65 (c 244)]
    [arrayRecord 65 86, need 65 7 ((List.range' 93 24).map c), arrayRecord 65 120, level 65 127,
     arrayRecord 65 134, array 65 141, arrayRecord 65 156, arrayRecord 65 187, arrayRecord 65 194,
     array 65 204, arrayRecord 65 213, array 65 223, level 65 229, arrayRecord 65 236,
     arrayRecord 65 243, arrayRecord 65 256, exprRecord 65 263, exprRecord 65 272,
     arrayRecord 65 281,
     need 65 222 [c 86, c 117, c 201, c 184, c 253, c 153, c 150, c 172, c 163, c 178, c 166,
       c 169, c 175, c 181, c 210, c 229, c 147, c 220],
     need 65 223 [c 86, c 117, c 187, c 134, c 236, c 194, c 120, c 141, c 223, c 204, c 127,
       c 256, c 213, c 156],
     need 65 190 [c 263, c 153, c 153 +ₑ c 184],
     need 65 202 [c 263, c 250, c 253 +ₑ c 260, c 281, c 272],
     need 65 293 [c 86, c 117, k 1, c 147, k 0, c 229, c 253 +ₑ c 260, c 281, c 243, k 0]]
    [natural 65 117, natural 65 147, natural 65 150, natural 65 153, natural 65 163, natural 65 166,
     natural 65 169, natural 65 172, natural 65 175, natural 65 178, natural 65 181, natural 65 184,
     natural 65 201, natural 65 210, natural 65 220, natural 65 250, natural 65 253]

def rootTele := member 244 66 535 295 [c 86, c 138, c 331, c 267]
    [on 66 (c 301)]
    [arrayRecord 66 86, exprRecord 66 93, exprRecord 66 102, exprRecord 66 111, exprRecord 66 120,
     exprRecord 66 129, arrayRecord 66 144, level 66 151, arrayRecord 66 158, array 66 165,
     arrayRecord 66 180, arrayRecord 66 211, arrayRecord 66 218, array 66 228, arrayRecord 66 237,
     array 66 247, level 66 253, arrayRecord 66 260, arrayRecord 66 270, arrayRecord 66 283,
     arrayRecord 66 290, arrayRecord 66 300, need 66 7 ((List.range' 307 24).map c),
     need 66 222 [c 86, c 138, c 225, c 208, c 280, c 177, c 174, c 196, c 187, c 202, c 190,
       c 193, c 199, c 205, c 234, c 253, c 171, c 244],
     need 66 223 [c 86, c 138, c 211, c 158, c 260, c 218, c 144, c 165, c 247, c 228, c 151,
       c 283, c 237, c 180],
     need 66 227 [c 86, c 138, c 331, c 267, c 307, c 297, c 111, c 120],
     need 66 289 [c 86, c 138, c 283, c 247, c 211, c 158, c 120, c 102],
     need 66 271 [c 86, c 138, c 141, c 277, c 300, c 300, c 300, c 300, c 280 +ₑ c 287, c 297,
       k 0, c 102, c 270, c 290, c 129],
     need 66 172 [c 290, k 0, c 280 +ₑ c 287, c 129, c 93],
     need 66 294 [c 86, c 138, c 307, c 297, c 93]]
    [natural 66 138, natural 66 141, natural 66 171, natural 66 174, natural 66 177, natural 66 187,
     natural 66 190, natural 66 193, natural 66 196, natural 66 199, natural 66 202, natural 66 205,
     natural 66 208, natural 66 225, natural 66 234, natural 66 244, natural 66 267, natural 66 277,
     natural 66 280, natural 66 297, natural 66 331]

def rootFuelNil := member 244 67 536 296 [c 86, c 93, c 132, c 96, c 99]
    [eq 67 96 (c 102)]
    [arrayRecord 67 86, need 67 7 ((List.range' 108 24).map c), exprRecord 67 135,
     exprRecord 67 144, need 67 226 [c 86, c 93, c 132, c 108, c 105, c 102, c 135, c 144]]
    [natural 67 93, natural 67 96, natural 67 99, natural 67 102, natural 67 105, natural 67 132]

def rootFuelStep := member 244 68 537 296 [c 86, c 147, c 292, c 273, c 276]
    []
    [arrayRecord 68 86, exprRecord 68 93, need 68 7 ((List.range' 102 24).map c), exprRecord 68 126,
     exprRecord 68 135, arrayRecord 68 150, level 68 157, arrayRecord 68 164, array 68 171,
     arrayRecord 68 186, arrayRecord 68 217, arrayRecord 68 224, array 68 234, arrayRecord 68 243,
     array 68 253, level 68 259, arrayRecord 68 266, arrayRecord 68 282,
     need 68 222 [c 86, c 147, c 231, c 214, c 279, c 183, c 180, c 202, c 193, c 208, c 196,
       c 199, c 205, c 211, c 240, c 259, c 177, c 250],
     need 68 223 [c 86, c 147, c 217, c 164, c 266, c 224, c 150, c 171, c 253, c 234, c 157,
       c 282, c 243, c 186],
     need 68 227 [c 86, c 147, c 292, c 273, c 102, c 289, c 126, c 135],
     need 68 289 [c 86, c 147, c 282, c 253, c 217, c 164, c 135, c 93], need 68 187 [c 93, c 144],
     need 68 296 [c 86, c 147, c 292, k 1 +ₑ c 273, c 276]]
    [natural 68 144, natural 68 147, natural 68 177, natural 68 180, natural 68 183, natural 68 193,
     natural 68 196, natural 68 199, natural 68 202, natural 68 205, natural 68 208, natural 68 211,
     natural 68 214, natural 68 231, natural 68 240, natural 68 250, natural 68 273, natural 68 276,
     natural 68 279, natural 68 289, natural 68 292,
     ⟨c 68, k 1024 +ₑ c 144 +ₑ c 276 *ₑ k (-1), 295, 296⟩]

def rootWalk := member 244 69 538 297 [c 86, c 100, c 279]
    [on 69 (c 249)]
    [arrayRecord 69 86, arrayRecord 69 93, arrayRecord 69 106, level 69 113, arrayRecord 69 120,
     array 69 127, arrayRecord 69 142, arrayRecord 69 173, arrayRecord 69 180, array 69 190,
     arrayRecord 69 199, array 69 209, level 69 215, arrayRecord 69 222, arrayRecord 69 241,
     arrayRecord 69 248, need 69 7 ((List.range' 255 24).map c), exprRecord 69 282,
     exprRecord 69 291,
     need 69 222 [c 86, c 100, c 187, c 170, c 238, c 139, c 136, c 158, c 149, c 164, c 152,
       c 155, c 161, c 167, c 196, c 215, c 133, c 206],
     need 69 223 [c 86, c 100, c 173, c 120, c 222, c 180, c 106, c 127, c 209, c 190, c 113,
       c 241, c 199, c 142],
     need 69 226 [c 86, c 100, c 279, c 255, c 235, c 232, c 282, c 291],
     need 69 252 [c 255, c 232, c 93], need 69 296 [c 86, c 100, c 279, k 0, c 229],
     need 69 272 [c 86, c 100, c 103, c 229, c 248, c 248, c 248, c 248, c 238 +ₑ c 245, c 209,
       c 173, c 241, c 120, c 93, k 0]]
    [natural 69 100, natural 69 103, natural 69 133, natural 69 136, natural 69 139, natural 69 149,
     natural 69 152, natural 69 155, natural 69 158, natural 69 161, natural 69 164, natural 69 167,
     natural 69 170, natural 69 187, natural 69 196, natural 69 206, natural 69 229, natural 69 232,
     natural 69 235, natural 69 238, natural 69 279]

def rootWalkAllNil := member 244 70 539 303 [c 86, c 93, k 0]
    []
    [arrayRecord 70 86]
    [natural 70 93]

def rootWalkAllStep := member 244 71 540 303 [c 86, c 93, k 1 +ₑ c 96]
    []
    [arrayRecord 71 86, need 71 303 [c 86, c 93, c 96], need 71 297 [c 86, c 93, c 96]]
    [natural 71 93, natural 71 96]

def rootLoopNil := member 244 72 541 298 [c 86, c 93, k 0, k 0]
    []
    [arrayRecord 72 86]
    [natural 72 93]

def rootLoopStep := member 244 73 542 298 [c 86, c 144, c 335, k 1 +ₑ c 280]
    []
    [arrayRecord 73 86, exprRecord 73 93, need 73 7 ((List.range' 102 24).map c), exprRecord 73 126,
     exprRecord 73 135, arrayRecord 73 150, arrayRecord 73 157, level 73 164, arrayRecord 73 171,
     array 73 178, arrayRecord 73 193, arrayRecord 73 224, arrayRecord 73 231, array 73 241,
     arrayRecord 73 250, array 73 260, level 73 266, arrayRecord 73 273, arrayRecord 73 292,
     exprRecord 73 302, need 73 7 ((List.range' 311 24).map c), exprRecord 73 338,
     exprRecord 73 347,
     need 73 222 [c 86, c 144, c 238, c 221, c 289, c 190, c 187, c 209, c 200, c 215, c 203,
       c 206, c 212, c 218, c 247, c 266, c 184, c 257],
     need 73 223 [c 86, c 144, c 224, c 171, c 273, c 231, c 157, c 178, c 260, c 241, c 164,
       c 292, c 250, c 193],
     need 73 298 [c 86, c 144, c 335, c 280],
     need 73 226 [c 86, c 144, c 335, c 311, c 286, c 283, c 338, c 347],
     need 73 227 [c 86, c 144, c 335, c 280, c 102, c 299, c 126, c 135],
     need 73 289 [c 86, c 144, c 292, c 260, c 224, c 171, c 135, c 93],
     need 73 292 [c 86, c 144, c 102], need 73 295 [c 86, c 144, c 335, c 280],
     need 73 202 [c 93, c 299, c 289 +ₑ c 296, c 150, c 302],
     need 73 280 [c 86, c 144, c 150, c 147, k 0]]
    [natural 73 144, natural 73 147, natural 73 184, natural 73 187, natural 73 190, natural 73 200,
     natural 73 203, natural 73 206, natural 73 209, natural 73 212, natural 73 215, natural 73 218,
     natural 73 221, natural 73 238, natural 73 247, natural 73 257, natural 73 280, natural 73 283,
     natural 73 286, natural 73 289, natural 73 299, natural 73 335,
     ⟨c 73, k (-1) +ₑ c 280 *ₑ k (-1) +ₑ c 283, 356, 357⟩]

def rootLoopNext := member 244 74 543 298 [c 86, c 93, k 1 +ₑ c 129, k 0]
    [eq 74 96 (c 99)]
    [arrayRecord 74 86, need 74 7 ((List.range' 105 24).map c), exprRecord 74 132,
     exprRecord 74 141, need 74 298 [c 86, c 93, c 129, c 96],
     need 74 226 [c 86, c 93, c 129, c 105, c 102, c 99, c 132, c 141]]
    [natural 74 93, natural 74 96, natural 74 99, natural 74 102, natural 74 129]

def root := member 244 75 544 300 [c 86, c 102]
    [eq 75 123 (c 241)]
    [arrayRecord 75 86, exprRecord 75 93, arrayRecord 75 105, level 75 112, arrayRecord 75 119,
     array 75 126, arrayRecord 75 141, arrayRecord 75 172, arrayRecord 75 179, array 75 189,
     arrayRecord 75 198, array 75 208, level 75 214, arrayRecord 75 221, arrayRecord 75 237,
     need 75 7 ((List.range' 244 24).map c), exprRecord 75 268, exprRecord 75 277,
     need 75 222 [c 86, c 102, c 186, c 169, c 234, c 138, c 135, c 157, c 148, c 163, c 151,
       c 154, c 160, c 166, c 195, c 214, c 132, c 205],
     need 75 223 [c 86, c 102, c 172, c 119, c 221, c 179, c 105, c 126, c 208, c 189, c 112,
       c 237, c 198, c 141],
     need 75 226 [c 86, c 102, k 0, c 244, c 231, c 228, c 268, c 277],
     need 75 202 [c 277, c 234, k 0, c 172, c 93], need 75 299 [c 86, c 102, c 241],
     need 75 303 [c 86, c 102, c 241], need 75 298 [c 86, c 102, c 241, k 0]]
    [natural 75 102, natural 75 132, natural 75 135, natural 75 138, natural 75 148, natural 75 151,
     natural 75 154, natural 75 157, natural 75 160, natural 75 163, natural 75 166, natural 75 169,
     natural 75 186, natural 75 195, natural 75 205, natural 75 228, natural 75 231, natural 75 234]

def fieldsType := member 254 4 134 293 [c 30, c 40, c 27, c 78, c 84, c 90, c 87, c 61, c 71, c 81]
    [eq 4 53 (k 1), eq 4 54 (c 37), eq 4 55 (c 43), eq 4 98 (k 2), eq 4 99 (c 106), on 4 (c 78)]
    [arrayRecord 4 30, exprRecord 4 43, exprRecord 4 52, arrayRecord 4 61, arrayRecord 4 71,
     level 4 90, exprRecord 4 97, level 4 106, need 4 8 [c 61, c 81, c 52],
     need 4 253 [c 30, c 40, c 27, c 68, c 81 +ₑ c 87, c 43, c 97], need 4 213 [c 106, c 90, k 2],
     need 4 293 [c 30, c 40, c 27, c 78, c 84, c 90, c 87, c 61, c 71, k 1 +ₑ c 81]]
    [natural 4 27, natural 4 37, natural 4 40, natural 4 68, natural 4 78, natural 4 81,
     natural 4 84, natural 4 87]

def entryMembers : List Member := [entryOk, entryName, entryHead, entryShort, entryKind]
def containerMembers : List Member := [containerNil, containerKeep, containerSkip]
def resMembers : List Member := [resEmpty, resSome]
def imgMembers : List Member := [imgNil, imgMember, imgFrame, imgNone]
def ctorNfMembers : List Member := [ctorNf]
def uniformMembers : List Member := [uniform]
def fieldsMembers : List Member := [fieldsNil, fieldsSmall, fieldsZero, fieldsIndex, fieldsType]
def absCtorMembers : List Member := [absCtor]
def rootTeleMembers : List Member := [rootTele]
def rootFuelMembers : List Member := [rootFuelNil, rootFuelStep]
def rootWalkMembers : List Member := [rootWalk]
def rootLoopMembers : List Member := [rootLoopNil, rootLoopStep, rootLoopNext]
def holesMembers : List Member := [holesNil, holesStep]
def rootMembers : List Member := [root]
def seedFuelMembers : List Member := [seedFuelNil, seedFuelStep]
def seedMembers : List Member := [seed]
def rootWalkAllMembers : List Member := [rootWalkAllNil, rootWalkAllStep]
def seedMapMembers : List Member := [seedMapNil, seedMapCons]

def checkEntry (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 284 entryMembers
def checkContainer (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 285 containerMembers
def checkRes (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 286 resMembers
def checkImg (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 290 imgMembers
def checkCtorNf (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 291 ctorNfMembers
def checkUniform (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 292 uniformMembers
def checkFields (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 293 fieldsMembers
def checkAbsCtor (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 294 absCtorMembers
def checkRootTele (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 295 rootTeleMembers
def checkRootFuel (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 296 rootFuelMembers
def checkRootWalk (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 297 rootWalkMembers
def checkRootLoop (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 298 rootLoopMembers
def checkHoles (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 299 holesMembers
def checkRoot (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 300 rootMembers
def checkSeedFuel (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 301 seedFuelMembers
def checkSeed (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 302 seedMembers
def checkRootWalkAll (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 303 rootWalkAllMembers
def checkSeedMap (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 304 seedMapMembers

/-- Every provider on the eighteen buses of this family is one of the listed rules. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkEntry key && checkContainer key && checkRes key && checkImg key &&
    checkCtorNf key && checkUniform key && checkFields key && checkAbsCtor key &&
    checkRootTele key && checkRootFuel key && checkRootWalk key && checkRootLoop key &&
    checkHoles key && checkRoot key && checkSeedFuel key && checkSeed key &&
    checkRootWalkAll key && checkSeedMap key

def members : List Member :=
  entryMembers ++ containerMembers ++ resMembers ++ imgMembers ++
    ctorNfMembers ++ uniformMembers ++ fieldsMembers ++ absCtorMembers ++
    rootTeleMembers ++ rootFuelMembers ++ rootWalkMembers ++ rootLoopMembers ++
    holesMembers ++ rootMembers ++ seedFuelMembers ++ seedMembers ++
    rootWalkAllMembers ++ seedMapMembers

end VLean.K.Nested.RootWalk
