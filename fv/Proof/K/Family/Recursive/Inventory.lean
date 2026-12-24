import Proof.K.Nested.Occur.Rows
import Proof.K.Nested.HeaderRest
import Proof.K.Judgment.Binders
import Proof.K.Judgment.Quotient.Apps
import Proof.K.Spine

/-! Provider layouts of the recursive field fold (AIR 215) and of the
helper judgments that it requests: `rule/family.rs` lines 1110–1298 for the
fold, and the selectors of `groups.rs` for the helpers. The checks use the
generated circuit's own messages, constraints and requests. -/

set_option autoImplicit false
namespace VLean.K.Family.Recursive
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record tagTests childDifference previous)
open Nested.Apps (exprRecord arrayRecord)
open Nested.Occur (splitAt kind or2 or3)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-! ## The fold, bus 69 -/

def hypsNil : Member where
  air := 215
  selector := 0
  mult := 325
  bus := 69
  message := [c 4, c 63, c 49, c 77, c 56, c 42, c 39, c 25, c 18, c 32, c 11, c 70, k 0, c 83]
  zeros :=
    [on 0 (c 26), on 0 (c 19), on 0 (c 33), on 0 (c 12), on 0 (c 71)]
  reads :=
    [arrayRecord 0 4, arrayRecord 0 11, arrayRecord 0 18, arrayRecord 0 25, arrayRecord 0 32,
     arrayRecord 0 42, arrayRecord 0 49, arrayRecord 0 56, arrayRecord 0 63, arrayRecord 0 70,
     LevelNorm.array 0 77]
  splits :=
    [natural 0 39, natural 0 83, splitAt 0 (k (-1) +ₑ c 83) 86]

def hypsPlain : Member where
  air := 215
  selector := 1
  mult := 326
  bus := 69
  message := [c 4, c 96, c 65, c 110, c 72, c 51, c 48, c 34, c 27, c 41, c 11, c 103, c 93, c 132]
  zeros :=
    [eq 1 35 (k 1), eq 1 36 (c 86), eq 1 37 (c 123), eq 1 124 (k 1), eq 1 28 (k 1),
     eq 1 29 (c 79), eq 1 30 (c 18), on 1 (c 93 *ₑ (k (-1) +ₑ c 93)), on 1 (c 59),
     eq 1 117 (k 1), eq 1 118 (c 58), eq 1 119 (c 18), on 1 (c 104 *ₑ c 117 -ₑ c 137),
     eq 1 137 (c 138), on 1 (c 138 *ₑ (k (-1) +ₑ c 138))]
  reads :=
    [arrayRecord 1 4, arrayRecord 1 11, exprRecord 1 18, arrayRecord 1 27, arrayRecord 1 34,
     arrayRecord 1 41, arrayRecord 1 51, arrayRecord 1 58, arrayRecord 1 65, arrayRecord 1 72,
     arrayRecord 1 79, arrayRecord 1 86, arrayRecord 1 96, arrayRecord 1 103,
     LevelNorm.array 1 110, arrayRecord 1 116, exprRecord 1 123,
     ⟨164, [c 103, c 116], c 1 *ₑ c 138, 1⟩, need 1 47 [c 18, c 4, k 0],
     need 1 69 [c 4, c 96, c 65, c 110, c 72, c 51, c 48, c 86, c 79, c 41, c 11, c 103, c 93,
       c 139]]
  splits :=
    [natural 1 48, natural 1 93, natural 1 132, splitAt 1 (k (-1) +ₑ c 132) 135,
     splitAt 1 (k (-1) +ₑ c 132 +ₑ c 139 *ₑ k (-1)) 140]

def hypsRecursive : Member where
  air := 215
  selector := 2
  mult := 327
  bus := 69
  message := [c 27, c 240, c 170, c 270, c 177, c 153, c 132, c 75, c 68, c 116, c 43, c 256, k 1,
    c 304]
  zeros :=
    [eq 2 76 (k 1), eq 2 77 (c 198), eq 2 78 (c 295), eq 2 296 (k 1), eq 2 69 (k 1),
     eq 2 70 (c 191), eq 2 71 (c 59), on 2 (c 219 *ₑ (k (-1) +ₑ c 219)), eq 2 257 (k 1),
     eq 2 258 (c 212), eq 2 259 (c 295), on 2 (c 213 *ₑ c 21 -ₑ c 309), eq 2 309 (c 310),
     on 2 (c 310 *ₑ (k (-1) +ₑ c 310)), on 2 (c 164), eq 2 277 (k 1), eq 2 278 (c 163),
     eq 2 279 (c 286), on 2 (c 213 *ₑ c 277 -ₑ c 311), eq 2 311 (c 312),
     on 2 (c 312 *ₑ (k (-1) +ₑ c 312)), on 2 ((c 50 +ₑ c 286 *ₑ k (-1)) *ₑ c 316),
     on 2 ((c 50 +ₑ c 286 *ₑ k (-1)) *ₑ c 317 -ₑ (k 1 +ₑ c 316 *ₑ k (-1))),
     on 2 (k 1 +ₑ c 316 *ₑ k (-1) -ₑ c 318), on 2 (c 318 *ₑ (k (-1) +ₑ c 318)), eq 2 117 (k 1),
     eq 2 118 (c 205), eq 2 119 (c 89), eq 2 44 (k 1), eq 2 45 (c 184), eq 2 46 (c 247),
     eq 2 124 (k 3), eq 2 99 (k 4), eq 2 100 (c 144), eq 2 101 (c 11), eq 2 90 (k 1),
     eq 2 92 (c 107), eq 2 35 (k 4), eq 2 36 (c 231), eq 2 37 (c 11)]
  reads :=
    [arrayRecord 2 4, exprRecord 2 11, arrayRecord 2 20, arrayRecord 2 27, exprRecord 2 34,
     arrayRecord 2 43, exprRecord 2 50, exprRecord 2 59, arrayRecord 2 68, arrayRecord 2 75,
     arrayRecord 2 82, exprRecord 2 89, exprRecord 2 98, exprRecord 2 107, arrayRecord 2 116,
     exprRecord 2 123, exprRecord 2 135, exprRecord 2 144, arrayRecord 2 153, arrayRecord 2 163,
     arrayRecord 2 170, arrayRecord 2 177, arrayRecord 2 184, arrayRecord 2 191,
     arrayRecord 2 198, arrayRecord 2 205, arrayRecord 2 212, exprRecord 2 222, exprRecord 2 231,
     arrayRecord 2 240, exprRecord 2 247, arrayRecord 2 256, arrayRecord 2 263,
     LevelNorm.array 2 270, arrayRecord 2 276, exprRecord 2 286, exprRecord 2 295,
     ⟨164, [c 212, c 20], c 2 *ₑ c 310, 1⟩, ⟨164, [c 212, c 276], c 2 *ₑ c 312, 1⟩,
     need 2 47 [c 59, c 27, k 1], need 2 77 [c 59, c 27, c 170, c 270], need 2 64 [c 4, c 132],
     need 2 76 [c 59, c 27, c 163, k 0, k 0, c 4, c 20, c 50, c 313],
     ⟨20, [c 50, c 286, c 319], c 2 *ₑ c 318, 1⟩, need 2 80 [c 20, c 27, k 0],
     need 2 74 [c 27, c 240, c 170, c 270, c 177, c 153, c 283, c 123, c 135, c 222, c 160],
     need 2 60 [c 170, c 263, c 82], need 2 61 [c 123, c 82, c 286],
     need 2 58 [c 286, c 27, c 283, c 126, c 170, c 160], need 2 61 [c 295, c 4, c 11],
     need 2 61 [c 135, c 263, c 144], need 2 62 [c 98, c 4, c 107],
     need 2 61 [c 222, c 263, c 231], need 2 63 [c 34, c 4, c 247],
     need 2 69 [c 27, c 240, c 170, c 270, c 177, c 153, c 132, c 198, c 191, c 205, c 184, c 212,
       c 219, c 322]]
  splits :=
    [natural 2 132, natural 2 160, natural 2 219, natural 2 283, natural 2 304,
     splitAt 2 (k (-1) +ₑ c 304) 307, splitAt 2 (k (-1) +ₑ c 304 +ₑ c 313 *ₑ k (-1)) 314,
     ⟨c 2 *ₑ c 318, k (-1) +ₑ c 304 +ₑ c 319 *ₑ k (-1), 320, 321⟩,
     splitAt 2 (k (-1) +ₑ c 304 +ₑ c 322 *ₑ k (-1)) 323]

def hypsErased : Member where
  air := 215
  selector := 3
  mult := 328
  bus := 69
  message := [c 18, c 119, c 88, c 133, c 95, c 74, c 71, c 57, c 50, c 64, c 25, c 126, k 1, c 164]
  zeros :=
    [eq 3 58 (k 1), eq 3 59 (c 109), eq 3 60 (c 155), eq 3 156 (k 1), eq 3 51 (k 1),
     eq 3 52 (c 102), eq 3 53 (c 41), on 3 (c 116 *ₑ (k (-1) +ₑ c 116)),
     on 3 (c 127 *ₑ c 12 -ₑ c 169), eq 3 169 (c 170), on 3 (c 170 *ₑ (k (-1) +ₑ c 170)),
     on 3 (c 82), eq 3 140 (k 1), eq 3 141 (c 81), eq 3 142 (c 146),
     on 3 (c 127 *ₑ c 140 -ₑ c 171), eq 3 171 (c 172), on 3 (c 172 *ₑ (k (-1) +ₑ c 172)),
     on 3 ((c 32 +ₑ c 146 *ₑ k (-1)) *ₑ c 176),
     on 3 ((c 32 +ₑ c 146 *ₑ k (-1)) *ₑ c 177 -ₑ (k 1 +ₑ c 176 *ₑ k (-1))),
     on 3 (k 1 +ₑ c 176 *ₑ k (-1) -ₑ c 178), on 3 (c 178 *ₑ (k (-1) +ₑ c 178))]
  reads :=
    [arrayRecord 3 4, arrayRecord 3 11, arrayRecord 3 18, arrayRecord 3 25, exprRecord 3 32,
     exprRecord 3 41, arrayRecord 3 50, arrayRecord 3 57, arrayRecord 3 64, arrayRecord 3 74,
     arrayRecord 3 81, arrayRecord 3 88, arrayRecord 3 95, arrayRecord 3 102, arrayRecord 3 109,
     arrayRecord 3 119, arrayRecord 3 126, LevelNorm.array 3 133, arrayRecord 3 139,
     exprRecord 3 146, exprRecord 3 155, ⟨164, [c 126, c 11], c 3 *ₑ c 170, 1⟩,
     ⟨164, [c 126, c 139], c 3 *ₑ c 172, 1⟩, need 3 47 [c 41, c 18, k 1],
     need 3 77 [c 41, c 18, c 88, c 133], need 3 64 [c 4, c 71],
     need 3 76 [c 41, c 18, c 81, k 0, k 0, c 4, c 11, c 32, c 173],
     ⟨20, [c 32, c 146, c 179], c 3 *ₑ c 178, 1⟩, need 3 80 [c 11, c 18, k 0],
     need 3 47 [c 146, c 18, k 0],
     need 3 69 [c 18, c 119, c 88, c 133, c 95, c 74, c 71, c 109, c 102, c 64, c 25, c 126,
       c 116, c 182]]
  splits :=
    [natural 3 71, natural 3 116, natural 3 164, splitAt 3 (k (-1) +ₑ c 164) 167,
     splitAt 3 (k (-1) +ₑ c 164 +ₑ c 173 *ₑ k (-1)) 174,
     ⟨c 3 *ₑ c 178, k (-1) +ₑ c 164 +ₑ c 179 *ₑ k (-1), 180, 181⟩,
     splitAt 3 (k (-1) +ₑ c 164 +ₑ c 182 *ₑ k (-1)) 183]

/-! ## Telescopes, bus 76 (only the message and the rank are used here) -/

def telescope (sel mult : Nat) (message : List Swirl.Expr) (rank : Nat) : Member :=
  { air := 216, selector := sel, mult, bus := 76, message, zeros := [], reads := [],
    splits := [natural sel rank] }

def telescopeNil : Member :=
  telescope 0 266 [c 29, c 2, c 19, c 26, c 16, c 38, c 9, c 29, c 45] 45

def telescopeSnoc : Member :=
  telescope 1 267 [c 165, c 63, c 118, c 141, c 101, c 183, c 91, c 144, c 190] 190

/-! ## The member that a recursive field targets, bus 74 (AIR 212)

The row also provides the member's publications; only the parts about the
target message are listed. -/

def target : Member where
  air := 212
  selector := 0
  mult := 780
  bus := 74
  message := [c 22, c 296, c 219, c 348, c 226, c 202, c 89, c 92, c 166, c 269, c 114]
  zeros :=
    [eq 0 235 (c 31 +ₑ c 124), eq 0 102 (k 3), eq 0 103 (c 29), eq 0 304 (k 3), eq 0 305 (c 233),
     eq 0 93 (k 3), eq 0 94 (c 29), eq 0 95 (c 348), eq 0 288 (k 3), eq 0 289 (c 233),
     eq 0 290 (c 312), eq 0 316 (c 235), eq 0 352 (c 31), on 0 (c 124 *ₑ (k (-1) +ₑ c 124))]
  reads :=
    [record 0 7 29 24, record 0 7 233 24, arrayRecord 0 22, arrayRecord 0 296, arrayRecord 0 202,
     exprRecord 0 92, exprRecord 0 101, exprRecord 0 166, exprRecord 0 287, exprRecord 0 303,
     arrayRecord 0 110, LevelNorm.array 0 312, LevelNorm.array 0 348, need 0 8 [c 22, c 89, c 101],
     need 0 8 [c 296, c 89, c 303], need 0 8 [c 202, c 89, c 166], need 0 48 [c 312, k 0],
     need 0 48 [c 348, c 124],
     need 0 61 [c 287, c 226, c 269]]
  splits := [natural 0 89]

/-! ## Closing and order, buses 62, 63, 64 and 80 (AIR 218) -/

def closeNil (sel mult bus : Nat) : Member where
  air := 218
  selector := sel
  mult := mult
  bus
  message := [c 16, c 25, c 16]
  zeros :=
    [on sel (c 26), on sel (c 21)]
  reads :=
    [exprRecord sel 16, arrayRecord sel 25]
  splits := []

def closeSnoc (sel mult bus : Nat) (tag : F) : Member where
  air := 218
  selector := sel
  mult := mult
  bus
  message := [c 44, c 94, c 60]
  zeros :=
    [eq sel 95 (k 1), eq sel 96 (c 69), eq sel 97 (c 85), eq sel 86 (k 1), eq sel 87 (c 41),
     eq sel 88 (c 16), on sel (c 54), eq sel 26 (k 1), eq sel 27 (c 53), eq sel 28 (c 85),
       eq sel 77 (k tag),
     eq sel 78 (c 16), eq sel 79 (c 32), on sel (c 49), on sel (c 65)]
  reads :=
    [exprRecord sel 16, arrayRecord sel 25, exprRecord sel 32, exprRecord sel 44,
      arrayRecord sel 53,
     exprRecord sel 60, arrayRecord sel 69, exprRecord sel 76, exprRecord sel 85,
       arrayRecord sel 94,
     need sel 11 [c 44, c 25, c 41, k 0, c 32], need sel bus [c 76, c 69, c 60]]
  splits :=
    [natural sel 41, splitAt sel (c 38 *ₑ k (-1) +ₑ c 41) 101]

def orderNil : Member where
  air := 218
  selector := 4
  mult := 107
  bus := 64
  message := [c 19, c 16]
  zeros :=
    [on 4 (c 20)]
  reads :=
    [arrayRecord 4 19]
  splits :=
    [natural 4 16]

def orderSnoc : Member where
  air := 218
  selector := 5
  mult := 108
  bus := 64
  message := [c 35, c 16]
  zeros :=
    [eq 5 36 (k 1), eq 5 37 (c 19), eq 5 38 (c 26), eq 5 27 (k 1)]
  reads :=
    [arrayRecord 5 19, exprRecord 5 26, arrayRecord 5 35, need 5 64 [c 19, c 16]]
  splits :=
    [natural 5 16, splitAt 5 (c 25 *ₑ k (-1) +ₑ c 28) 42, splitAt 5 (c 16 *ₑ k (-1) +ₑ c 28) 44]

def clearNil : Member where
  air := 218
  selector := 10
  mult := 113
  bus := 80
  message := [c 23, c 16, k 0]
  zeros :=
    [on 10 (c 24)]
  reads :=
    [arrayRecord 10 16, arrayRecord 10 23]
  splits := []

def clearSnoc : Member where
  air := 218
  selector := 11
  mult := 114
  bus := 80
  message := [c 48, c 19, c 16]
  zeros :=
    [eq 11 49 (k 1), eq 11 50 (c 41), eq 11 51 (c 26), on 11 (c 35 *ₑ c 38 -ₑ c 55),
     on 11 (c 35 +ₑ c 38 +ₑ c 55 *ₑ k (-1) -ₑ c 16)]
  reads :=
    [arrayRecord 11 19, exprRecord 11 26, arrayRecord 11 41, arrayRecord 11 48,
     need 11 47 [c 26, c 19, c 35], need 11 80 [c 41, c 19, c 38]]
  splits :=
    [natural 11 16, natural 11 35, natural 11 38]

/-! ## Occurrence and uniformity, buses 47 and 77 (AIR 219) -/

def occursBinary (sel mult : Nat) (tag : F) : Member where
  air := 219
  selector := sel
  mult := mult
  bus := 47
  message := [c 45, c 38, c 35]
  zeros :=
    [on sel (c 54 *ₑ c 57 -ₑ c 60), eq sel 46 (k tag), eq sel 47 (c 17), eq sel 48 (c 26),
     on sel (c 54 +ₑ c 57 +ₑ c 60 *ₑ k (-1) -ₑ c 35)]
  reads :=
    [exprRecord sel 17, exprRecord sel 26, arrayRecord sel 38, exprRecord sel 45,
     need sel 47 [c 17, c 38, c 54], need sel 47 [c 26, c 38, c 57]]
  splits :=
    [natural sel 35, natural sel 54, natural sel 57]

def occursConst : Member where
  air := 219
  selector := 1
  mult := 195
  bus := 47
  message := [c 51, c 20, c 17]
  zeros :=
    [eq 1 52 (k 3), eq 1 53 (c 27)]
  reads :=
    [arrayRecord 1 20, record 1 7 27 24, exprRecord 1 51, need 1 46 [c 27, c 20, c 17]]
  splits :=
    [natural 1 17]

def occursLeaf : Member where
  air := 219
  selector := 3
  mult := 197
  bus := 47
  message := [c 24, c 17, k 0]
  zeros :=
    [on 3 (c 25 *ₑ c 33), on 3 (c 25 *ₑ c 34 -ₑ (k 1 +ₑ c 33 *ₑ k (-1))),
     on 3 ((k (-1) +ₑ c 25) *ₑ c 35), on 3 ((k (-1) +ₑ c 25) *ₑ c 36 -ₑ (k 1 +ₑ c 35 *ₑ k (-1))),
     on 3 ((k (-2) +ₑ c 25) *ₑ c 37), on 3 ((k (-2) +ₑ c 25) *ₑ c 38 -ₑ (k 1 +ₑ c 37 *ₑ k (-1))),
     on 3 ((k (-9) +ₑ c 25) *ₑ c 39), on 3 ((k (-9) +ₑ c 25) *ₑ c 40 -ₑ (k 1 +ₑ c 39 *ₑ k (-1))),
     on 3 ((k (-10) +ₑ c 25) *ₑ c 41),
     on 3 ((k (-10) +ₑ c 25) *ₑ c 42 -ₑ (k 1 +ₑ c 41 *ₑ k (-1))),
     on 3 (c 33 +ₑ c 35 +ₑ c 37 +ₑ c 39 +ₑ c 41 -ₑ k 1)]
  reads :=
    [arrayRecord 3 17, exprRecord 3 24]
  splits := []

def occursProj : Member where
  air := 219
  selector := 4
  mult := 198
  bus := 47
  message := [c 27, c 20, c 17]
  zeros :=
    [eq 4 28 (k 8), eq 4 31 (c 36)]
  reads :=
    [arrayRecord 4 20, exprRecord 4 27, exprRecord 4 36, need 4 47 [c 31, c 20, c 17]]
  splits :=
    [natural 4 17]

def occursLet : Member where
  air := 219
  selector := 5
  mult := 199
  bus := 47
  message := [c 45, c 38, c 35]
  zeros :=
    [on 5 (c 54 *ₑ c 57 -ₑ c 72), eq 5 46 (k 7), eq 5 47 (c 17), eq 5 48 (c 60), eq 5 49 (c 26),
     on 5 ((c 54 +ₑ c 57 +ₑ c 72 *ₑ k (-1)) *ₑ c 69 -ₑ c 73),
     on 5 (c 54 +ₑ c 57 +ₑ c 69 +ₑ c 72 *ₑ k (-1) +ₑ c 73 *ₑ k (-1) -ₑ c 35)]
  reads :=
    [exprRecord 5 17, exprRecord 5 26, arrayRecord 5 38, exprRecord 5 45, exprRecord 5 60,
     need 5 47 [c 17, c 38, c 54], need 5 47 [c 26, c 38, c 57], need 5 47 [c 60, c 38, c 69]]
  splits :=
    [natural 5 35, natural 5 54, natural 5 57, natural 5 69]

def uniformPlain : Member where
  air := 219
  selector := 7
  mult := 201
  bus := 77
  message := [c 24, c 17, c 39, c 33]
  zeros := []
  reads :=
    [arrayRecord 7 17, exprRecord 7 24, LevelNorm.array 7 33, arrayRecord 7 39,
     need 7 47 [c 24, c 17, k 0]]
  splits := []

def uniformTarget : Member where
  air := 219
  selector := 8
  mult := 202
  bus := 77
  message := [c 24, c 17, c 42, c 36]
  zeros := []
  reads :=
    [arrayRecord 8 17, exprRecord 8 24, LevelNorm.array 8 36, arrayRecord 8 42,
     need 8 58 [c 24, c 17, c 33, c 36, c 42, k 0]]
  splits :=
    [natural 8 33]

def uniformBinary (sel mult : Nat) (tag : F) : Member where
  air := 219
  selector := sel
  mult := mult
  bus := 77
  message := [c 42, c 35, c 57, c 51]
  zeros :=
    [eq sel 43 (k tag), eq sel 44 (c 17), eq sel 45 (c 26)]
  reads :=
    [exprRecord sel 17, exprRecord sel 26, arrayRecord sel 35, exprRecord sel 42,
      LevelNorm.array sel 51,
     arrayRecord sel 57, need sel 77 [c 17, c 35, c 57, c 51], need sel 77 [c 26, c 35, c 57, c 51]]
  splits := []

def uniformProj : Member where
  air := 219
  selector := 12
  mult := 206
  bus := 77
  message := [c 24, c 17, c 39, c 33]
  zeros :=
    [eq 12 25 (k 8), eq 12 28 (c 46)]
  reads :=
    [arrayRecord 12 17, exprRecord 12 24, LevelNorm.array 12 33, arrayRecord 12 39,
     exprRecord 12 46, need 12 77 [c 28, c 17, c 39, c 33]]
  splits := []

def uniformLet : Member where
  air := 219
  selector := 13
  mult := 207
  bus := 77
  message := [c 42, c 35, c 57, c 51]
  zeros :=
    [eq 13 43 (k 7), eq 13 44 (c 17), eq 13 45 (c 64), eq 13 46 (c 26)]
  reads :=
    [exprRecord 13 17, exprRecord 13 26, arrayRecord 13 35, exprRecord 13 42,
     LevelNorm.array 13 51, arrayRecord 13 57, exprRecord 13 64,
     need 13 77 [c 17, c 35, c 57, c 51], need 13 77 [c 64, c 35, c 57, c 51],
     need 13 77 [c 26, c 35, c 57, c 51]]
  splits := []

/-! ## The family applied at its parameters, buses 57 and 58 (AIR 220) -/

def argsNil : Member where
  air := 220
  selector := 8
  mult := 104
  bus := 57
  message := [c 19, c 19, c 12]
  zeros := []
  reads :=
    [arrayRecord 8 12, arrayRecord 8 19]
  splits := []

def argsSnoc : Member where
  air := 220
  selector := 9
  mult := 105
  bus := 57
  message := [c 12, c 33, c 19]
  zeros :=
    [eq 9 13 (k 1), eq 9 14 (c 26), eq 9 15 (c 40)]
  reads :=
    [arrayRecord 9 12, arrayRecord 9 19, arrayRecord 9 26, arrayRecord 9 33, exprRecord 9 40,
     need 9 57 [c 26, c 33, c 19], need 9 47 [c 40, c 19, k 0]]
  splits := []

def application : Member where
  air := 220
  selector := 10
  mult := 106
  bus := 58
  message := [c 50, c 19, c 68, c 71, c 89, c 86]
  zeros :=
    [eq 10 78 (k 3), eq 10 79 (c 26), eq 10 60 (k 3), eq 10 61 (c 26), eq 10 62 (c 71),
     eq 10 16 (c 86 +ₑ c 93)]
  reads :=
    [arrayRecord 10 12, arrayRecord 10 19, record 10 7 26 24, exprRecord 10 50, exprRecord 10 59,
     LevelNorm.array 10 71, exprRecord 10 77, arrayRecord 10 89, need 10 15 [c 50, c 59, c 12],
     need 10 8 [c 19, c 68, c 77], need 10 57 [c 12, c 89, c 19]]
  splits :=
    [natural 10 68, natural 10 86]

/-! ## Absence of a local, buses 162, 163 and 164 (AIR 217) -/

def localAbsent : Member where
  air := 217
  selector := 0
  mult := 42
  bus := 162
  message := [c 3, c 6]
  zeros :=
    [on 0 (c 15 *ₑ (k (-1) +ₑ c 15)), eq 0 15 (c 16), on 0 (c 16 *ₑ (k (-1) +ₑ c 16)),
     on 0 ((k 1 +ₑ c 16 *ₑ k (-1)) *ₑ (c 16 *ₑ k (-1))), eq 0 15 (c 21), c 0 *ₑ c 21 *ₑ c 45,
     c 0 *ₑ c 21 *ₑ (c 46 -ₑ (k 1 +ₑ c 22 *ₑ k (-1))), on 0 (c 21 *ₑ c 22 -ₑ c 24),
     c 0 *ₑ c 24 *ₑ c 47, c 0 *ₑ c 24 *ₑ (c 48 -ₑ (k 1 +ₑ c 25 *ₑ k (-1))), c 0 *ₑ c 24 *ₑ c 25,
     c 0 *ₑ c 21 *ₑ c 49, c 0 *ₑ c 21 *ₑ (c 50 -ₑ (k 1 +ₑ c 27 *ₑ k (-1))),
     on 0 (c 21 *ₑ c 27 -ₑ c 29), c 0 *ₑ c 21 *ₑ c 51,
     c 0 *ₑ c 21 *ₑ (c 52 -ₑ (k 1 +ₑ c 30 *ₑ k (-1))), on 0 (c 21 *ₑ c 30 -ₑ c 32),
     c 0 *ₑ c 21 *ₑ c 53, c 0 *ₑ c 21 *ₑ (c 54 -ₑ (k 1 +ₑ c 33 *ₑ k (-1))),
     on 0 (c 21 *ₑ c 33 -ₑ c 35), c 0 *ₑ c 21 *ₑ c 55,
     c 0 *ₑ c 21 *ₑ (c 56 -ₑ (k 1 +ₑ c 36 *ₑ k (-1))), on 0 (c 21 *ₑ c 36 -ₑ c 38),
     c 0 *ₑ c 21 *ₑ c 57, c 0 *ₑ c 21 *ₑ (c 58 -ₑ (k 1 +ₑ c 39 *ₑ k (-1))),
     on 0 (c 21 *ₑ c 39 -ₑ c 41),
     on 0 ((c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38) *ₑ (k (-1) +ₑ c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38)),
     on 0 ((c 38 +ₑ c 41) *ₑ (k (-1) +ₑ c 38 +ₑ c 41)), on 0 ((k (-1) +ₑ c 7) *ₑ c 22 -ₑ c 45),
     on 0 ((k (-1) +ₑ c 7) *ₑ c 23 -ₑ c 46), on 0 ((c 3 *ₑ k (-1) +ₑ c 8) *ₑ c 25 -ₑ c 47),
     on 0 ((c 3 *ₑ k (-1) +ₑ c 8) *ₑ c 26 -ₑ c 48), on 0 ((k (-4) +ₑ c 7) *ₑ c 27 -ₑ c 49),
     on 0 ((k (-4) +ₑ c 7) *ₑ c 28 -ₑ c 50), on 0 ((k (-5) +ₑ c 7) *ₑ c 30 -ₑ c 51),
     on 0 ((k (-5) +ₑ c 7) *ₑ c 31 -ₑ c 52), on 0 ((k (-6) +ₑ c 7) *ₑ c 33 -ₑ c 53),
     on 0 ((k (-6) +ₑ c 7) *ₑ c 34 -ₑ c 54), on 0 ((k (-7) +ₑ c 7) *ₑ c 36 -ₑ c 55),
     on 0 ((k (-7) +ₑ c 7) *ₑ c 37 -ₑ c 56), on 0 ((k (-8) +ₑ c 7) *ₑ c 39 -ₑ c 57),
     on 0 ((k (-8) +ₑ c 7) *ₑ c 40 -ₑ c 58)]
  reads :=
    [exprRecord 0 6, ⟨162, [c 3, c 8], c 0 *ₑ (c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38), 1⟩,
     ⟨162, [c 3, c 9], c 0 *ₑ (c 29 +ₑ c 32 +ₑ c 35 +ₑ c 38), 1⟩,
     ⟨162, [c 3, c 10], c 0 *ₑ (c 38 +ₑ c 41), 1⟩]
  splits :=
    [natural 0 3, ⟨c 0 *ₑ c 16, k (-1) +ₑ c 3 *ₑ k (-1) +ₑ c 12, 17, 18⟩,
     ⟨c 0 *ₑ (k 1 +ₑ c 16 *ₑ k (-1)), c 3 +ₑ c 12 *ₑ k (-1), 19, 20⟩]

def localArrayAbsent : Member where
  air := 217
  selector := 1
  mult := 43
  bus := 163
  message := [c 3, c 6]
  zeros :=
    [eq 1 7 (c 13), on 1 (c 13 *ₑ (k (-1) +ₑ c 13))]
  reads :=
    [arrayRecord 1 6, ⟨163, [c 3, c 8], c 1 *ₑ c 13, 1⟩, ⟨162, [c 3, c 9], c 1 *ₑ c 13, 1⟩]
  splits :=
    [natural 1 3]

def localsArrayAbsent : Member where
  air := 217
  selector := 2
  mult := 44
  bus := 164
  message := [c 3, c 10]
  zeros :=
    [eq 2 4 (c 17), on 2 (c 17 *ₑ (k (-1) +ₑ c 17)), c 2 *ₑ c 17 *ₑ (c 18 -ₑ k 1)]
  reads :=
    [arrayRecord 2 3, arrayRecord 2 10,
     ⟨3, [c 6, c 18, c 19, c 20, c 21, c 22, c 23, c 24, c 25], c 2 *ₑ c 17, 1⟩,
     ⟨164, [c 5, c 10], c 2 *ₑ c 17, 1⟩, ⟨163, [c 19, c 10], c 2 *ₑ c 17, 1⟩]
  splits := []

/-! ## Checks -/

def hypsMembers : List Member := [hypsNil, hypsPlain, hypsRecursive, hypsErased]
def telescopeMembers : List Member := [telescopeNil, telescopeSnoc]
def targetMembers : List Member := [target]
def closePiMembers : List Member := [closeNil 0 103 62, closeSnoc 1 104 62 6]
def closeLamMembers : List Member := [closeNil 2 105 63, closeSnoc 3 106 63 5]
def orderMembers : List Member := [orderNil, orderSnoc]
def clearMembers : List Member := [clearNil, clearSnoc]
def occursMembers : List Member :=
  [occursBinary 0 194 4, occursConst, occursBinary 2 196 5, occursLeaf, occursProj, occursLet,
    occursBinary 6 200 6]
def uniformMembers : List Member :=
  [uniformPlain, uniformTarget, uniformBinary 9 203 4, uniformBinary 10 204 5,
    uniformBinary 11 205 6, uniformProj, uniformLet]
def argsMembers : List Member := [argsNil, argsSnoc]
def applicationMembers : List Member := [application]

/-- The buses whose providers this directory interprets, with their rows. -/
def rules : List (Nat × List Member) :=
  [(69, hypsMembers), (76, telescopeMembers), (74, targetMembers), (62, closePiMembers),
    (63, closeLamMembers), (64, orderMembers), (80, clearMembers), (47, occursMembers),
    (77, uniformMembers), (57, argsMembers), (58, applicationMembers), (162, [localAbsent]),
    (163, [localArrayAbsent]), (164, [localsArrayAbsent])]

def checkInventory (key : OracleCircuit) : Bool :=
  rules.all fun (bus, members) => Judgment.Normal.checkBus key bus members

/-- Each listed bus is checked on its own. -/
theorem checkInventory_bus {key : OracleCircuit} (checked : checkInventory key = true) {bus : Nat}
    {members : List Member} (listed : (bus, members) ∈ rules) :
    Judgment.Normal.checkBus key bus members = true :=
  List.all_eq_true.mp checked _ listed

end VLean.K.Family.Recursive
