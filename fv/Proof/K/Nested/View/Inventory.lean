import Proof.K.Judgment.Normal.Routing

/-! The View members of production AIR 239 (group-np-replace), selectors
57–82 in certificate catalog order. The extra provider registers for source
and block entries are checked independently of their primary registers.

See `crates/vlean-circuit/src/rule/nested_public/view.rs`, `groups.rs` and
`docs/nested-public/view.md`. The two-limb constraints include the schema’s
natural fields and the individual bounds on premise differences. -/

set_option autoImplicit false
namespace VLean.K.Nested.View
open Swirl
open LevelNorm (Member Split on eq need natural)
open Judgment.Normal (record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "p" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def splitAt (sel : Nat) (value : Swirl.Expr) (lo : Nat) : Split :=
  ⟨c sel, value, lo, lo + 1⟩

def member (sel mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List Split) : Member :=
  { air := 239, selector := sel, mult, bus, message, zeros, reads, splits }

def ctorListNil : Member :=
  member 57 441 252 [c 83, k 0, c 107]
  [on 57 (c 108)]
  [record 57 7 83 24, record 57 5 107 7]
  []

def ctorListStep : Member :=
  member 58 442 252 [c 83, (k 1 +ₑ c 114), c 107]
  [on 58 (c 142), eq 58 155 (k 3), eq 58 156 (c 117), eq 58 157 (c 141), eq 58 108 (k 1),
    eq 58 109 (c 147), eq 58 110 (c 154)]
  [record 58 7 83 24, record 58 5 107 7, record 58 7 117 24, record 58 6 141 6, record 58 5 147 7,
    record 58 3 154 9, need 58 252 [c 83, c 114, c 147], need 58 86 [c 117, c 83, c 114]]
  [natural 58 114]

def blockType : Member :=
  member 59 443 249 [c 145, c 146, c 147, c 148, c 149, c 150, c 151, c 152, c 116, c 113, c 107, c 110, c 83]
  [eq 59 84 (k 4), eq 59 85 (c 116)]
  [record 59 7 83 24,
    need 59 250 [c 116, c 113, c 107, c 107, c 119, c 120, c 121, c 122, c 123, c 124, c 125, c 126],
    need 59 2 [p 272, p 274, p 276, p 278, p 280, p 282, p 284, p 286, c 119, c 120, c 121, c 122, c 123, c 124, c 125, c 126, (p 273 +ₑ c 137), (p 275 +ₑ c 138), (p 277 +ₑ c 139), (p 279 +ₑ c 140), (p 281 +ₑ c 141), (p 283 +ₑ c 142), (p 285 +ₑ c 143), (p 287 +ₑ c 144)],
    need 59 2 [c 137, c 138, c 139, c 140, c 141, c 142, c 143, c 144, c 129, c 130, c 131, c 132, c 133, c 134, c 135, c 136, ((c 137 *ₑ k (-1)) +ₑ c 145), ((c 138 *ₑ k (-1)) +ₑ c 146), ((c 139 *ₑ k (-1)) +ₑ c 147), ((c 140 *ₑ k (-1)) +ₑ c 148), ((c 141 *ₑ k (-1)) +ₑ c 149), ((c 142 *ₑ k (-1)) +ₑ c 150), ((c 143 *ₑ k (-1)) +ₑ c 151), ((c 144 *ₑ k (-1)) +ₑ c 152)],
    need 59 2 [k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 54, k 7760997, k 6385249, k 6579314, k 17048576, k 0, c 110, k 0, c 153, c 154, c 155, c 156, c 157, c 158, c 159, c 160],
    need 59 2 [c 153, c 154, c 155, c 156, c 157, c 158, c 159, c 160, c 145, c 146, c 147, c 148, c 149, c 150, c 151, c 152, ((c 153 *ₑ k (-1)) +ₑ c 161), ((c 154 *ₑ k (-1)) +ₑ c 162), ((c 155 *ₑ k (-1)) +ₑ c 163), ((c 156 *ₑ k (-1)) +ₑ c 164), ((c 157 *ₑ k (-1)) +ₑ c 165), ((c 158 *ₑ k (-1)) +ₑ c 166), ((c 159 *ₑ k (-1)) +ₑ c 167), ((c 160 *ₑ k (-1)) +ₑ c 168)],
    need 59 28 [c 83, c 161, c 162, c 163, c 164, c 165, c 166, c 167, c 168]]
  [natural 59 107, natural 59 110, natural 59 113, natural 59 116,
    splitAt 59 ((k (-1) +ₑ c 107) +ₑ (c 110 *ₑ k (-1))) 127]

def allNil : Member :=
  member 60 444 251 [c 96, c 97, c 98, c 99, c 100, c 101, c 102, c 103, c 90, c 93, k 0, c 83]
  [on 60 (c 84)]
  [record 60 5 83 7]
  [natural 60 90, natural 60 93]

def allStep : Member :=
  member 61 445 251 [c 151, c 152, c 153, c 154, c 155, c 156, c 157, c 158, c 114, c 117, (k 1 +ₑ c 120), c 83]
  [on 61 (c 124), eq 61 143 (k 3), eq 61 144 (c 90), eq 61 145 (c 123), eq 61 84 (k 1),
    eq 61 85 (c 132), eq 61 86 (c 142)]
  [record 61 5 83 7, record 61 7 90 24, record 61 6 123 6, record 61 5 132 7, record 61 3 142 9,
    need 61 251 [c 151, c 152, c 153, c 154, c 155, c 156, c 157, c 158, c 114, c 117, c 120, c 132],
    need 61 249 [c 151, c 152, c 153, c 154, c 155, c 156, c 157, c 158, c 139, c 129, c 114, c 120, c 90]]
  [natural 61 114, natural 61 117, natural 61 120, natural 61 129, natural 61 139,
    splitAt 61 ((k (-1) +ₑ (c 97 *ₑ k (-1))) +ₑ c 117) 159]

def srcThm : Member :=
  member 62 446 240 [c 83, c 114, k 0, c 90, c 126, c 117]
  [eq 62 129 (c 114), on 62 (c 122), on 62 (c 123)]
  [record 62 5 83 7, record 62 7 90 24, record 62 3 117 9, need 62 24 [c 90, c 126, c 117, c 134]]
  [natural 62 114, natural 62 126, natural 62 129, splitAt 62 (k (-1) +ₑ c 129) 132,
    splitAt 62 ((k (-1) +ₑ c 129) +ₑ (c 134 *ₑ k (-1))) 135, splitAt 62 ((c 124 *ₑ k (-1)) +ₑ c 126) 137]

def srcInd : Member :=
  member 63 447 241 [c 90, c 131, k 0, c 97, c 158, c 149, c 143, c 140, c 83, c 124]
  [eq 63 161 (c 131), on 63 (c 154), on 63 (c 155)]
  [record 63 5 83 7, record 63 5 90 7, record 63 7 97 24, record 63 5 124 7, record 63 3 149 9,
    need 63 24 [c 97, c 158, c 149, c 174], need 63 84 [c 97, c 143, c 140, c 137, c 146, c 179],
    need 63 249 [c 166, c 167, c 168, c 169, c 170, c 171, c 172, c 173, c 158, c 143, c 121, c 134, c 97],
    need 63 251 [c 166, c 167, c 168, c 169, c 170, c 171, c 172, c 173, c 121, c 131, c 121, c 83],
    need 63 252 [c 97, c 137, c 124]]
  [natural 63 121, natural 63 131, natural 63 134, natural 63 137, natural 63 140, natural 63 143,
    natural 63 146, natural 63 158, natural 63 161, splitAt 63 (k (-1) +ₑ c 161) 164,
    splitAt 63 ((k (-1) +ₑ c 161) +ₑ (c 174 *ₑ k (-1))) 175, splitAt 63 ((c 156 *ₑ k (-1)) +ₑ c 158) 177,
    splitAt 63 ((k (-1) +ₑ c 161) +ₑ (c 179 *ₑ k (-1))) 180]

def srcIndAny : Member :=
  { srcInd with bus := 240, mult := 448, message := [c 90, c 131, k 0, c 97, c 158, c 149] }

def srcCtor : Member :=
  member 64 449 242 [c 83, c 93, k 0, c 126, c 165, c 156, c 153, c 150, c 99]
  [eq 64 168 (c 93), on 64 (c 161), on 64 (c 162)]
  [record 64 5 83 7, record 64 7 99 24, record 64 7 126 24, record 64 3 156 9,
    need 64 24 [c 126, c 165, c 156, c 181],
    need 64 249 [c 173, c 174, c 175, c 176, c 177, c 178, c 179, c 180, c 165, c 153, c 90, c 96, c 99],
    need 64 86 [c 126, c 99, c 123], need 64 85 [c 126, c 153, c 150, c 188]]
  [natural 64 90, natural 64 93, natural 64 96, natural 64 123, natural 64 150, natural 64 153,
    natural 64 165, natural 64 168, splitAt 64 (k (-1) +ₑ c 168) 171,
    splitAt 64 ((k (-1) +ₑ c 168) +ₑ (c 181 *ₑ k (-1))) 182, splitAt 64 ((c 163 *ₑ k (-1)) +ₑ c 165) 184,
    splitAt 64 ((k (-1) +ₑ c 93) +ₑ (c 106 *ₑ k (-1))) 186,
    splitAt 64 ((k (-1) +ₑ c 168) +ₑ (c 188 *ₑ k (-1))) 189]

def srcCtorAny : Member :=
  { srcCtor with bus := 240, mult := 450, message := [c 83, c 93, k 0, c 126, c 165, c 156] }

def srcCtorFCtor : Member :=
  { srcCtor with bus := 245, mult := 451, message := [c 83, c 93, c 126, c 165, c 156, c 153, c 150] }

def srcAlias : Member :=
  member 65 452 243 [c 83, c 114, k 0, c 90, k 0, c 130, c 163]
  [eq 65 172 (c 114), eq 65 131 (k 2), eq 65 132 (c 123), on 65 (c 135), on 65 (c 136), eq 65 91 (k 1),
    on 65 (c 118), eq 65 164 (k 3), eq 65 165 (c 139), eq 65 166 (c 117), eq 65 182 (c 177)]
  [record 65 5 83 7, record 65 7 90 24, record 65 6 117 6, record 65 4 123 7, record 65 3 130 9,
    record 65 7 139 24, record 65 3 163 9, need 65 24 [c 90, k 0, c 130, c 177],
    need 65 147 [c 90, k 0, k 0], need 65 25 [c 90, c 163, c 182]]
  [natural 65 114, natural 65 172, splitAt 65 (k (-1) +ₑ c 172) 175,
    splitAt 65 ((k (-1) +ₑ c 172) +ₑ (c 177 *ₑ k (-1))) 178, splitAt 65 (c 137 *ₑ k (-1)) 180,
    splitAt 65 ((k (-1) +ₑ c 172) +ₑ (c 182 *ₑ k (-1))) 183]

def srcAliasAny : Member :=
  { srcAlias with bus := 240, mult := 453, message := [c 83, c 114, k 0, c 90, k 0, c 130] }

def srcDefn : Member :=
  member 66 454 243 [c 83, c 114, k 0, c 90, c 126, c 117, c 129]
  [eq 66 138 (c 114), on 66 (c 122), on 66 (c 123), on 66 (c 134), on 66 (c 135), eq 66 91 (k 1),
    eq 66 150 (c 143)]
  [record 66 5 83 7, record 66 7 90 24, record 66 3 117 9, record 66 3 129 9,
    need 66 24 [c 90, c 126, c 117, c 143], need 66 147 [c 90, k 0, k 0],
    need 66 25 [c 90, c 129, c 150]]
  [natural 66 114, natural 66 126, natural 66 138, splitAt 66 (k (-1) +ₑ c 138) 141,
    splitAt 66 ((k (-1) +ₑ c 138) +ₑ (c 143 *ₑ k (-1))) 144, splitAt 66 ((c 124 *ₑ k (-1)) +ₑ c 126) 146,
    splitAt 66 (c 126 +ₑ (c 136 *ₑ k (-1))) 148, splitAt 66 ((k (-1) +ₑ c 138) +ₑ (c 150 *ₑ k (-1))) 151]

def srcDefnAny : Member :=
  { srcDefn with bus := 240, mult := 455, message := [c 83, c 114, k 0, c 90, c 126, c 117] }

def notInd : Member :=
  member 67 456 244 [c 83, c 114, c 90, k 0]
  [eq 67 117 (c 114), on 67 ((k (-4) +ₑ c 91) *ₑ c 122),
    on 67 (((k (-4) +ₑ c 91) *ₑ c 123) -ₑ (k 1 +ₑ (c 122 *ₑ k (-1)))), on 67 (c 122)]
  [record 67 5 83 7, record 67 7 90 24]
  [natural 67 114, natural 67 117, splitAt 67 (k (-1) +ₑ c 117) 120]

def notCtor : Member :=
  member 68 457 244 [c 83, c 114, c 90, k 2]
  [eq 68 117 (c 114), on 68 ((k (-5) +ₑ c 91) *ₑ c 122),
    on 68 (((k (-5) +ₑ c 91) *ₑ c 123) -ₑ (k 1 +ₑ (c 122 *ₑ k (-1)))), on 68 (c 122)]
  [record 68 5 83 7, record 68 7 90 24]
  [natural 68 114, natural 68 117, splitAt 68 (k (-1) +ₑ c 117) 120]

def notDefnKind : Member :=
  member 69 458 244 [c 83, c 114, c 90, k 3]
  [eq 69 117 (c 114), on 69 ((k (-1) +ₑ c 91) *ₑ c 122),
    on 69 (((k (-1) +ₑ c 91) *ₑ c 123) -ₑ (k 1 +ₑ (c 122 *ₑ k (-1)))), on 69 (c 122)]
  [record 69 5 83 7, record 69 7 90 24]
  [natural 69 114, natural 69 117, splitAt 69 (k (-1) +ₑ c 117) 120]

def notDefnNatOp : Member :=
  member 70 459 244 [c 83, c 120, c 90, k 3]
  [eq 70 123 (c 120), on 70 (c 114 *ₑ c 128), on 70 ((c 114 *ₑ c 129) -ₑ (k 1 +ₑ (c 128 *ₑ k (-1)))),
    on 70 (c 128)]
  [record 70 5 83 7, record 70 7 90 24, need 70 147 [c 90, c 114, c 117]]
  [natural 70 114, natural 70 117, natural 70 120, natural 70 123, splitAt 70 (k (-1) +ₑ c 123) 126]

def notDefnElim : Member :=
  member 71 460 244 [c 83, c 117, c 90, k 3]
  [eq 71 120 (c 117)]
  [record 71 5 83 7, record 71 7 90 24, need 71 147 [c 90, c 114, k 1]]
  [natural 71 114, natural 71 117, natural 71 120, splitAt 71 (k (-1) +ₑ c 120) 123]

def notLate : Member :=
  member 72 461 244 [c 83, c 114, c 90, c 117]
  [eq 72 120 (c 114)]
  [record 72 5 83 7, record 72 7 90 24]
  [natural 72 114, natural 72 117, natural 72 120, splitAt 72 (k (-1) +ₑ c 120) 123,
    splitAt 72 (c 97 +ₑ (c 114 *ₑ k (-1))) 125]

def annRoleTwo : Member :=
  member 73 462 247 [c 83, c 114, c 90, k 2]
  [eq 73 117 (c 114), on 73 ((p 1553 +ₑ c 106) *ₑ c 124),
    on 73 (((p 1553 +ₑ c 106) *ₑ c 125) -ₑ (k 1 +ₑ (c 124 *ₑ k (-1)))), eq 73 124 (c 126),
    ((c 73 *ₑ c 126) *ₑ c 473), ((c 73 *ₑ c 126) *ₑ (c 474 -ₑ (k 1 +ₑ (c 127 *ₑ k (-1))))),
    on 73 ((c 126 *ₑ c 127) -ₑ c 129), ((c 73 *ₑ c 129) *ₑ c 475),
    ((c 73 *ₑ c 129) *ₑ (c 476 -ₑ (k 1 +ₑ (c 130 *ₑ k (-1))))), on 73 ((c 129 *ₑ c 130) -ₑ c 132),
    ((c 73 *ₑ c 132) *ₑ c 477), ((c 73 *ₑ c 132) *ₑ (c 478 -ₑ (k 1 +ₑ (c 133 *ₑ k (-1))))),
    on 73 ((c 132 *ₑ c 133) -ₑ c 135), ((c 73 *ₑ c 135) *ₑ c 479),
    ((c 73 *ₑ c 135) *ₑ (c 480 -ₑ (k 1 +ₑ (c 136 *ₑ k (-1))))), on 73 ((c 135 *ₑ c 136) -ₑ c 138),
    ((c 73 *ₑ c 138) *ₑ c 481), ((c 73 *ₑ c 138) *ₑ (c 482 -ₑ (k 1 +ₑ (c 139 *ₑ k (-1))))),
    on 73 ((c 138 *ₑ c 139) -ₑ c 141), ((c 73 *ₑ c 141) *ₑ c 483),
    ((c 73 *ₑ c 141) *ₑ (c 484 -ₑ (k 1 +ₑ (c 142 *ₑ k (-1))))), on 73 ((c 141 *ₑ c 142) -ₑ c 144),
    ((c 73 *ₑ c 144) *ₑ c 485), ((c 73 *ₑ c 144) *ₑ (c 486 -ₑ (k 1 +ₑ (c 145 *ₑ k (-1))))),
    on 73 ((c 144 *ₑ c 145) -ₑ c 147), on 73 ((p 1585 +ₑ c 106) *ₑ c 148),
    on 73 (((p 1585 +ₑ c 106) *ₑ c 149) -ₑ (k 1 +ₑ (c 148 *ₑ k (-1)))), eq 73 148 (c 150),
    ((c 73 *ₑ c 150) *ₑ c 487), ((c 73 *ₑ c 150) *ₑ (c 488 -ₑ (k 1 +ₑ (c 151 *ₑ k (-1))))),
    on 73 ((c 150 *ₑ c 151) -ₑ c 153), ((c 73 *ₑ c 153) *ₑ c 489),
    ((c 73 *ₑ c 153) *ₑ (c 490 -ₑ (k 1 +ₑ (c 154 *ₑ k (-1))))), on 73 ((c 153 *ₑ c 154) -ₑ c 156),
    ((c 73 *ₑ c 156) *ₑ c 491), ((c 73 *ₑ c 156) *ₑ (c 492 -ₑ (k 1 +ₑ (c 157 *ₑ k (-1))))),
    on 73 ((c 156 *ₑ c 157) -ₑ c 159), ((c 73 *ₑ c 159) *ₑ c 493),
    ((c 73 *ₑ c 159) *ₑ (c 494 -ₑ (k 1 +ₑ (c 160 *ₑ k (-1))))), on 73 ((c 159 *ₑ c 160) -ₑ c 162),
    ((c 73 *ₑ c 162) *ₑ c 495), ((c 73 *ₑ c 162) *ₑ (c 496 -ₑ (k 1 +ₑ (c 163 *ₑ k (-1))))),
    on 73 ((c 162 *ₑ c 163) -ₑ c 165), ((c 73 *ₑ c 165) *ₑ c 497),
    ((c 73 *ₑ c 165) *ₑ (c 498 -ₑ (k 1 +ₑ (c 166 *ₑ k (-1))))), on 73 ((c 165 *ₑ c 166) -ₑ c 168),
    ((c 73 *ₑ c 168) *ₑ c 499), ((c 73 *ₑ c 168) *ₑ (c 500 -ₑ (k 1 +ₑ (c 169 *ₑ k (-1))))),
    on 73 ((c 168 *ₑ c 169) -ₑ c 171), on 73 ((c 147 +ₑ c 171) -ₑ k 1),
    on 73 (((p 1555 +ₑ c 107) *ₑ c 127) -ₑ c 473), on 73 (((p 1555 +ₑ c 107) *ₑ c 128) -ₑ c 474),
    on 73 (((p 1557 +ₑ c 108) *ₑ c 130) -ₑ c 475), on 73 (((p 1557 +ₑ c 108) *ₑ c 131) -ₑ c 476),
    on 73 (((p 1559 +ₑ c 109) *ₑ c 133) -ₑ c 477), on 73 (((p 1559 +ₑ c 109) *ₑ c 134) -ₑ c 478),
    on 73 (((p 1561 +ₑ c 110) *ₑ c 136) -ₑ c 479), on 73 (((p 1561 +ₑ c 110) *ₑ c 137) -ₑ c 480),
    on 73 (((p 1563 +ₑ c 111) *ₑ c 139) -ₑ c 481), on 73 (((p 1563 +ₑ c 111) *ₑ c 140) -ₑ c 482),
    on 73 (((p 1565 +ₑ c 112) *ₑ c 142) -ₑ c 483), on 73 (((p 1565 +ₑ c 112) *ₑ c 143) -ₑ c 484),
    on 73 (((p 1567 +ₑ c 113) *ₑ c 145) -ₑ c 485), on 73 (((p 1567 +ₑ c 113) *ₑ c 146) -ₑ c 486),
    on 73 (((p 1587 +ₑ c 107) *ₑ c 151) -ₑ c 487), on 73 (((p 1587 +ₑ c 107) *ₑ c 152) -ₑ c 488),
    on 73 (((p 1589 +ₑ c 108) *ₑ c 154) -ₑ c 489), on 73 (((p 1589 +ₑ c 108) *ₑ c 155) -ₑ c 490),
    on 73 (((p 1591 +ₑ c 109) *ₑ c 157) -ₑ c 491), on 73 (((p 1591 +ₑ c 109) *ₑ c 158) -ₑ c 492),
    on 73 (((p 1593 +ₑ c 110) *ₑ c 160) -ₑ c 493), on 73 (((p 1593 +ₑ c 110) *ₑ c 161) -ₑ c 494),
    on 73 (((p 1595 +ₑ c 111) *ₑ c 163) -ₑ c 495), on 73 (((p 1595 +ₑ c 111) *ₑ c 164) -ₑ c 496),
    on 73 (((p 1597 +ₑ c 112) *ₑ c 166) -ₑ c 497), on 73 (((p 1597 +ₑ c 112) *ₑ c 167) -ₑ c 498),
    on 73 (((p 1599 +ₑ c 113) *ₑ c 169) -ₑ c 499), on 73 (((p 1599 +ₑ c 113) *ₑ c 170) -ₑ c 500)]
  [record 73 5 83 7, record 73 7 90 24]
  [natural 73 114, natural 73 117, splitAt 73 (k (-1) +ₑ c 117) 120,
    splitAt 73 ((k (-1) +ₑ (c 97 *ₑ k (-1))) +ₑ c 114) 122]

def annRoleOne : Member :=
  member 74 463 247 [c 83, c 114, c 90, k 1]
  [eq 74 117 (c 114), on 74 ((p 1617 +ₑ c 106) *ₑ c 124),
    on 74 (((p 1617 +ₑ c 106) *ₑ c 125) -ₑ (k 1 +ₑ (c 124 *ₑ k (-1)))), eq 74 124 (c 126),
    ((c 74 *ₑ c 126) *ₑ c 473), ((c 74 *ₑ c 126) *ₑ (c 474 -ₑ (k 1 +ₑ (c 127 *ₑ k (-1))))),
    on 74 ((c 126 *ₑ c 127) -ₑ c 129), ((c 74 *ₑ c 129) *ₑ c 475),
    ((c 74 *ₑ c 129) *ₑ (c 476 -ₑ (k 1 +ₑ (c 130 *ₑ k (-1))))), on 74 ((c 129 *ₑ c 130) -ₑ c 132),
    ((c 74 *ₑ c 132) *ₑ c 477), ((c 74 *ₑ c 132) *ₑ (c 478 -ₑ (k 1 +ₑ (c 133 *ₑ k (-1))))),
    on 74 ((c 132 *ₑ c 133) -ₑ c 135), ((c 74 *ₑ c 135) *ₑ c 479),
    ((c 74 *ₑ c 135) *ₑ (c 480 -ₑ (k 1 +ₑ (c 136 *ₑ k (-1))))), on 74 ((c 135 *ₑ c 136) -ₑ c 138),
    ((c 74 *ₑ c 138) *ₑ c 481), ((c 74 *ₑ c 138) *ₑ (c 482 -ₑ (k 1 +ₑ (c 139 *ₑ k (-1))))),
    on 74 ((c 138 *ₑ c 139) -ₑ c 141), ((c 74 *ₑ c 141) *ₑ c 483),
    ((c 74 *ₑ c 141) *ₑ (c 484 -ₑ (k 1 +ₑ (c 142 *ₑ k (-1))))), on 74 ((c 141 *ₑ c 142) -ₑ c 144),
    ((c 74 *ₑ c 144) *ₑ c 485), ((c 74 *ₑ c 144) *ₑ (c 486 -ₑ (k 1 +ₑ (c 145 *ₑ k (-1))))),
    on 74 ((c 144 *ₑ c 145) -ₑ c 147), on 74 ((p 1649 +ₑ c 106) *ₑ c 148),
    on 74 (((p 1649 +ₑ c 106) *ₑ c 149) -ₑ (k 1 +ₑ (c 148 *ₑ k (-1)))), eq 74 148 (c 150),
    ((c 74 *ₑ c 150) *ₑ c 487), ((c 74 *ₑ c 150) *ₑ (c 488 -ₑ (k 1 +ₑ (c 151 *ₑ k (-1))))),
    on 74 ((c 150 *ₑ c 151) -ₑ c 153), ((c 74 *ₑ c 153) *ₑ c 489),
    ((c 74 *ₑ c 153) *ₑ (c 490 -ₑ (k 1 +ₑ (c 154 *ₑ k (-1))))), on 74 ((c 153 *ₑ c 154) -ₑ c 156),
    ((c 74 *ₑ c 156) *ₑ c 491), ((c 74 *ₑ c 156) *ₑ (c 492 -ₑ (k 1 +ₑ (c 157 *ₑ k (-1))))),
    on 74 ((c 156 *ₑ c 157) -ₑ c 159), ((c 74 *ₑ c 159) *ₑ c 493),
    ((c 74 *ₑ c 159) *ₑ (c 494 -ₑ (k 1 +ₑ (c 160 *ₑ k (-1))))), on 74 ((c 159 *ₑ c 160) -ₑ c 162),
    ((c 74 *ₑ c 162) *ₑ c 495), ((c 74 *ₑ c 162) *ₑ (c 496 -ₑ (k 1 +ₑ (c 163 *ₑ k (-1))))),
    on 74 ((c 162 *ₑ c 163) -ₑ c 165), ((c 74 *ₑ c 165) *ₑ c 497),
    ((c 74 *ₑ c 165) *ₑ (c 498 -ₑ (k 1 +ₑ (c 166 *ₑ k (-1))))), on 74 ((c 165 *ₑ c 166) -ₑ c 168),
    ((c 74 *ₑ c 168) *ₑ c 499), ((c 74 *ₑ c 168) *ₑ (c 500 -ₑ (k 1 +ₑ (c 169 *ₑ k (-1))))),
    on 74 ((c 168 *ₑ c 169) -ₑ c 171), on 74 ((c 147 +ₑ c 171) -ₑ k 1),
    on 74 (((p 1619 +ₑ c 107) *ₑ c 127) -ₑ c 473), on 74 (((p 1619 +ₑ c 107) *ₑ c 128) -ₑ c 474),
    on 74 (((p 1621 +ₑ c 108) *ₑ c 130) -ₑ c 475), on 74 (((p 1621 +ₑ c 108) *ₑ c 131) -ₑ c 476),
    on 74 (((p 1623 +ₑ c 109) *ₑ c 133) -ₑ c 477), on 74 (((p 1623 +ₑ c 109) *ₑ c 134) -ₑ c 478),
    on 74 (((p 1625 +ₑ c 110) *ₑ c 136) -ₑ c 479), on 74 (((p 1625 +ₑ c 110) *ₑ c 137) -ₑ c 480),
    on 74 (((p 1627 +ₑ c 111) *ₑ c 139) -ₑ c 481), on 74 (((p 1627 +ₑ c 111) *ₑ c 140) -ₑ c 482),
    on 74 (((p 1629 +ₑ c 112) *ₑ c 142) -ₑ c 483), on 74 (((p 1629 +ₑ c 112) *ₑ c 143) -ₑ c 484),
    on 74 (((p 1631 +ₑ c 113) *ₑ c 145) -ₑ c 485), on 74 (((p 1631 +ₑ c 113) *ₑ c 146) -ₑ c 486),
    on 74 (((p 1651 +ₑ c 107) *ₑ c 151) -ₑ c 487), on 74 (((p 1651 +ₑ c 107) *ₑ c 152) -ₑ c 488),
    on 74 (((p 1653 +ₑ c 108) *ₑ c 154) -ₑ c 489), on 74 (((p 1653 +ₑ c 108) *ₑ c 155) -ₑ c 490),
    on 74 (((p 1655 +ₑ c 109) *ₑ c 157) -ₑ c 491), on 74 (((p 1655 +ₑ c 109) *ₑ c 158) -ₑ c 492),
    on 74 (((p 1657 +ₑ c 110) *ₑ c 160) -ₑ c 493), on 74 (((p 1657 +ₑ c 110) *ₑ c 161) -ₑ c 494),
    on 74 (((p 1659 +ₑ c 111) *ₑ c 163) -ₑ c 495), on 74 (((p 1659 +ₑ c 111) *ₑ c 164) -ₑ c 496),
    on 74 (((p 1661 +ₑ c 112) *ₑ c 166) -ₑ c 497), on 74 (((p 1661 +ₑ c 112) *ₑ c 167) -ₑ c 498),
    on 74 (((p 1663 +ₑ c 113) *ₑ c 169) -ₑ c 499), on 74 (((p 1663 +ₑ c 113) *ₑ c 170) -ₑ c 500)]
  [record 74 5 83 7, record 74 7 90 24]
  [natural 74 114, natural 74 117, splitAt 74 (k (-1) +ₑ c 117) 120,
    splitAt 74 ((k (-1) +ₑ (c 97 *ₑ k (-1))) +ₑ c 114) 122]

/-- Each implicit slot reads its own axiom set and checks its eight digest
limbs against the empty set in the setup. The lookup columns follow the
ranked type premises. -/
def pinSet (sel slot start : Nat) : Interaction :=
  need sel 34 (c (slot + 6) :: (List.range' start 10).map c)

def emptySet (sel start : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => eq sel (start + 2 + i) (p (352 + 2*i))

def litNat : Member :=
  member 75 464 248 [c 83, c 114, k 0, c 90]
  (eq 75 192 (c 114) ::
    [206, 216, 226].flatMap (emptySet 75))
  [record 75 5 83 7, record 75 7 90 24, record 75 7 117 24, record 75 7 141 24, record 75 3 165 9,
    record 75 3 174 9, record 75 3 183 9,
    need 75 28 [c 90, p 528, p 530, p 532, p 534, p 536, p 538, p 540, p 542],
    need 75 24 [c 90, k 0, c 165, c 197],
    need 75 28 [c 141, p 560, p 562, p 564, p 566, p 568, p 570, p 572, p 574],
    need 75 24 [c 141, k 0, c 183, c 200],
    need 75 28 [c 117, p 592, p 594, p 596, p 598, p 600, p 602, p 604, p 606],
    need 75 24 [c 117, k 0, c 174, c 203],
    pinSet 75 90 206, pinSet 75 141 216, pinSet 75 117 226]
  [natural 75 114, natural 75 192, splitAt 75 (k (-1) +ₑ c 192) 195,
    splitAt 75 ((k (-1) +ₑ c 192) +ₑ (c 197 *ₑ k (-1))) 198,
    splitAt 75 ((k (-1) +ₑ c 192) +ₑ (c 200 *ₑ k (-1))) 201,
    splitAt 75 ((k (-1) +ₑ c 192) +ₑ (c 203 *ₑ k (-1))) 204]

def litStr : Member :=
  member 76 465 248 [c 83, c 138, k 1, c 90]
  (eq 76 288 (c 138) ::
    [314, 324, 334, 344, 354, 364, 374].flatMap (emptySet 76))
  [record 76 5 83 7, record 76 7 90 24, record 76 7 114 24, record 76 7 141 24, record 76 7 165 24,
    record 76 7 189 24, record 76 7 213 24, record 76 7 237 24, record 76 3 261 9, record 76 3 270 9,
    record 76 3 279 9, need 76 28 [c 90, p 688, p 690, p 692, p 694, p 696, p 698, p 700, p 702],
    need 76 24 [c 90, k 0, c 261, c 293],
    need 76 28 [c 213, p 560, p 562, p 564, p 566, p 568, p 570, p 572, p 574],
    need 76 24 [c 213, k 0, c 279, c 296],
    need 76 28 [c 189, p 592, p 594, p 596, p 598, p 600, p 602, p 604, p 606],
    need 76 24 [c 189, k 0, c 270, c 299],
    need 76 28 [c 237, p 720, p 722, p 724, p 726, p 728, p 730, p 732, p 734],
    need 76 24 [c 237, k 0, c 240, c 302],
    need 76 28 [c 165, p 816, p 818, p 820, p 822, p 824, p 826, p 828, p 830],
    need 76 24 [c 165, k 1, c 168, c 305],
    need 76 28 [c 141, p 848, p 850, p 852, p 854, p 856, p 858, p 860, p 862],
    need 76 24 [c 141, k 1, c 144, c 308],
    need 76 28 [c 114, p 784, p 786, p 788, p 790, p 792, p 794, p 796, p 798],
    need 76 24 [c 114, k 0, c 117, c 311],
    pinSet 76 90 314, pinSet 76 213 324, pinSet 76 189 334, pinSet 76 237 344,
    pinSet 76 165 354, pinSet 76 141 364, pinSet 76 114 374]
  [natural 76 138, natural 76 288, splitAt 76 (k (-1) +ₑ c 288) 291,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 293 *ₑ k (-1))) 294,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 296 *ₑ k (-1))) 297,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 299 *ₑ k (-1))) 300,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 302 *ₑ k (-1))) 303,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 305 *ₑ k (-1))) 306,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 308 *ₑ k (-1))) 309,
    splitAt 76 ((k (-1) +ₑ c 288) +ₑ (c 311 *ₑ k (-1))) 312]

def blkFormer : Member :=
  member 77 466 240 [c 83, c 90, k 1, c 144, c 132, c 178]
  []
  [record 77 5 83 7, record 77 7 144 24, record 77 4 168 7, record 77 3 178 9, record 77 3 187 9,
    need 77 222 [c 83, c 90, c 135, c 132, c 117, c 99, c 96, c 120, c 102, c 126, c 105, c 114, c 123, c 129, c 138, c 168, c 93, c 141],
    need 77 226 [c 83, c 90, c 175, c 144, c 111, c 108, c 178, c 187]]
  [natural 77 90, natural 77 93, natural 77 96, natural 77 99, natural 77 102, natural 77 105,
    natural 77 108, natural 77 111, natural 77 114, natural 77 117, natural 77 120, natural 77 123,
    natural 77 126, natural 77 129, natural 77 132, natural 77 135, natural 77 138, natural 77 141,
    natural 77 175]

def blkCtor : Member :=
  member 78 467 240 [c 83, c 90, k 2, c 144, c 132, c 178]
  []
  [record 78 5 83 7, record 78 7 144 24, record 78 4 168 7, record 78 3 178 9, record 78 3 187 9,
    need 78 222 [c 83, c 90, c 135, c 132, c 117, c 102, c 99, c 120, c 105, c 126, c 108, c 114, c 123, c 129, c 138, c 168, c 93, c 141],
    need 78 227 [c 83, c 90, c 175, c 96, c 144, c 111, c 178, c 187]]
  [natural 78 90, natural 78 93, natural 78 96, natural 78 99, natural 78 102, natural 78 105,
    natural 78 108, natural 78 111, natural 78 114, natural 78 117, natural 78 120, natural 78 123,
    natural 78 126, natural 78 129, natural 78 132, natural 78 135, natural 78 138, natural 78 141,
    natural 78 175]

def blkCtorFCtor : Member :=
  { blkCtor with bus := 245, mult := 468, message := [c 83, c 90, c 144, c 132, c 178, c 117, c 111] }

def genRec : Member :=
  member 79 469 240 [c 83, c 93, k 3, c 159, (c 111 +ₑ c 144), c 96]
  []
  [record 79 5 83 7, record 79 3 96 9, record 79 7 159 24, record 79 4 183 7, record 79 3 193 9,
    need 79 222 [c 83, c 93, c 147, c 144, c 126, c 111, c 108, c 129, c 114, c 138, c 117, c 123, c 135, c 141, c 153, c 183, c 105, c 156],
    need 79 228 [c 83, c 93, c 150, c 159, c 120, c 190, c 132, c 193, c 90, c 96]]
  [natural 79 90, natural 79 93, natural 79 105, natural 79 108, natural 79 111, natural 79 114,
    natural 79 117, natural 79 120, natural 79 123, natural 79 126, natural 79 129, natural 79 132,
    natural 79 135, natural 79 138, natural 79 141, natural 79 144, natural 79 147, natural 79 150,
    natural 79 153, natural 79 156, natural 79 190]

def stageSrcFamily : Member :=
  member 80 470 246 [c 83, c 114, c 117, c 90, k 1]
  [eq 80 132 (c 114), eq 80 91 (k 4)]
  [record 80 5 83 7, record 80 7 90 24, record 80 3 120 9, need 80 24 [c 90, c 129, c 120, c 139]]
  [natural 80 114, natural 80 117, natural 80 129, natural 80 132, splitAt 80 (k (-1) +ₑ c 132) 135,
    splitAt 80 (k 3 +ₑ (c 117 *ₑ k (-1))) 137, splitAt 80 ((k (-1) +ₑ c 132) +ₑ (c 139 *ₑ k (-1))) 140]

def stageSrcStuck : Member :=
  member 81 471 246 [c 83, c 114, c 117, c 90, k 0]
  [eq 81 132 (c 114), on 81 (c 91 *ₑ c 142), on 81 ((c 91 *ₑ c 143) -ₑ (k 1 +ₑ (c 142 *ₑ k (-1)))),
    on 81 ((k (-3) +ₑ c 91) *ₑ c 144), on 81 (((k (-3) +ₑ c 91) *ₑ c 145) -ₑ (k 1 +ₑ (c 144 *ₑ k (-1)))),
    on 81 ((c 142 +ₑ c 144) -ₑ k 1)]
  [record 81 5 83 7, record 81 7 90 24, record 81 3 120 9, need 81 24 [c 90, c 129, c 120, c 139],
    need 81 147 [c 90, k 0, k 0]]
  [natural 81 114, natural 81 117, natural 81 129, natural 81 132, splitAt 81 (k (-1) +ₑ c 132) 135,
    splitAt 81 (k 3 +ₑ (c 117 *ₑ k (-1))) 137, splitAt 81 ((k (-1) +ₑ c 132) +ₑ (c 139 *ₑ k (-1))) 140]

def stageBlk : Member :=
  member 82 472 246 [c 83, c 90, c 99, c 102, k 1]
  []
  [record 82 5 83 7, record 82 7 102 24, record 82 3 129 9, record 82 3 138 9,
    need 82 226 [c 83, c 90, c 126, c 102, c 96, c 93, c 129, c 138]]
  [natural 82 90, natural 82 93, natural 82 96, natural 82 99, natural 82 126,
    splitAt 82 (k (-1) +ₑ c 99) 147, splitAt 82 (k 3 +ₑ (c 99 *ₑ k (-1))) 149]

def bus240 : List Member :=
  [srcThm, srcIndAny, srcCtorAny, srcAliasAny, srcDefnAny, blkFormer, blkCtor, genRec]
def bus241 : List Member :=
  [srcInd]
def bus242 : List Member :=
  [srcCtor]
def bus243 : List Member :=
  [srcAlias, srcDefn]
def bus244 : List Member :=
  [notInd, notCtor, notDefnKind, notDefnNatOp, notDefnElim, notLate]
def bus245 : List Member :=
  [srcCtorFCtor, blkCtorFCtor]
def bus246 : List Member :=
  [stageSrcFamily, stageSrcStuck, stageBlk]
def bus247 : List Member :=
  [annRoleTwo, annRoleOne]
def bus248 : List Member :=
  [litNat, litStr]
def bus249 : List Member :=
  [blockType]
def bus251 : List Member :=
  [allNil, allStep]
def bus252 : List Member :=
  [ctorListNil, ctorListStep]

def buses : List (Nat × List Member) :=
  [(240, bus240), (241, bus241), (242, bus242), (243, bus243), (244, bus244), (245, bus245), (246, bus246), (247, bus247), (248, bus248), (249, bus249), (251, bus251), (252, bus252)]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rows) => Judgment.Normal.checkBus key bus rows

theorem checkedBus {key : OracleCircuit} {bus : Nat} {rows : List Member}
    (checked : checkInventory key = true) (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked _ listed

end VLean.K.Nested.View
