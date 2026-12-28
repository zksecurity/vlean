import Proof.K.Nested.Tele.Inventory

/-! The `iota` providers of `crates/vlean-circuit/src/rule/nested_public/iota.rs`
in the generated candidate circuit. Twenty-five rules are members of AIR 248 and
the rule for a minor premise of another motive index is a member of AIR 253.
Each member lists every polynomial, request and range-checked value of its rule. -/

set_option autoImplicit false
namespace VLean.K.Nested.Iota
open Swirl
open LevelNorm (Member on eq need natural)
open Judgment.Normal (record)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

def member (air sel mult bus : Nat) (message : List Swirl.Expr)
    (zeros : List Swirl.Expr) (reads : List Interaction) (splits : List LevelNorm.Split) : Member :=
  { air, selector := sel, mult, bus, message, zeros, reads, splits }

/-- The columns of member `sel` which hold range-checked naturals. -/
def naturals (sel : Nat) (cols : List Nat) : List LevelNorm.Split := cols.map (natural sel)

def firePlain : Member :=
  member 248 0 429 385 [c 45, c 55, c 125, k 0, k 0, k 0]
    []
    [record 0 5 45 7, record 0 3 58 9, record 0 4 112 7, record 0 7 128 24, record 0 3 155 9,
      need 0 228 [c 45, c 55, c 125, c 128, c 119, c 152, c 122, c 155, c 52, c 58],
      need 0 222 [c 45, c 55, c 103, c 100, c 85, c 73, c 70, c 88, c 76, c 94, c 79, c 82, c 91,
        c 97, c 106, c 112, c 67, c 109]]
    (naturals 0 [52, 55, 67, 70, 73, 76, 79, 82, 85, 88, 91, 94, 97, 100, 103, 106, 109, 119, 122,
      125, 152] ++
      [⟨c 0, ((k (-1) +ₑ c 70) +ₑ (c 152 *ₑ k (-1))), 164, 165⟩])

def fireNested : Member :=
  member 248 1 430 385 [c 52, c 87, c 196, k 1, c 238, c 182]
    [eq 1 60 (k 6), eq 1 61 (c 71), eq 1 152 (k 3), eq 1 154 (c 238),
      on 1 (c 199 *ₑ (k (-1) +ₑ c 199)), on 1 ((k 1 +ₑ (c 199 *ₑ k (-1))) -ₑ c 246),
      eq 1 199 (c 247), (c 1 *ₑ c 246) *ₑ (((c 173 +ₑ c 176) -ₑ c 49)), (c 1 *ₑ c 247) *ₑ (c 173),
      on 1 (c 247 *ₑ (k (-1) +ₑ c 247))]
    [record 1 5 45 7, record 1 5 52 7, record 1 3 59 9, record 1 3 71 9, record 1 5 80 7,
      record 1 3 90 9, record 1 4 144 7, record 1 3 151 9, record 1 5 160 7, record 1 6 167 6,
      record 1 5 182 7, record 1 5 189 7, record 1 7 202 24, record 1 3 229 9, record 1 6 238 6,
      need 1 228 [c 52, c 87, c 196, c 202, c 176, c 226, c 179, c 229, c 68, c 90],
      need 1 222 [c 52, c 87, c 135, c 132, c 117, c 105, c 102, c 120, c 108, c 126, c 111, c 114,
        c 123, c 129, c 138, c 144, c 99, c 141],
      need 1 199 [c 229, (c 138 +ₑ c 176), c 189, c 59], need 1 15 [c 71, c 151, c 45],
      need 1 197 [c 45, c 173, c 160],
      need 1 175 [k 4, c 176, k 0, k 0, c 80, c 167, c 160, c 182]]
    (naturals 1 [68, 87, 99, 102, 105, 108, 111, 114, 117, 120, 123, 126, 129, 132, 135, 138, 141,
      173, 176, 179, 196, 199, 226] ++
      [⟨c 1, ((c 102 *ₑ k (-1)) +ₑ c 226), 244, 245⟩,
      ⟨(c 1 *ₑ c 247), ((k (-1) +ₑ (c 49 *ₑ k (-1))) +ₑ c 176), 248, 249⟩])

def fireShort : Member :=
  member 248 2 431 385 [c 45, c 62, c 135, k 0, k 0, k 0]
    []
    [record 2 5 45 7, record 2 5 55 7, record 2 3 65 9, record 2 4 119 7, record 2 3 138 9,
      record 2 7 147 24, record 2 3 174 9,
      need 2 228 [c 45, c 62, c 135, c 147, c 126, c 171, c 129, c 174, c 52, c 65],
      need 2 222 [c 45, c 62, c 110, c 107, c 92, c 80, c 77, c 95, c 83, c 101, c 86, c 89, c 98,
        c 104, c 113, c 119, c 74, c 116], need 2 201 [c 174, c 132, c 55, c 138]]
    (naturals 2 [52, 62, 74, 77, 80, 83, 86, 89, 92, 95, 98, 101, 104, 107, 110, 113, 116, 126,
      129, 132, 135, 171] ++
      [⟨c 2, ((c 77 *ₑ k (-1)) +ₑ c 171), 183, 184⟩,
      ⟨c 2, (((k (-1) +ₑ c 113) +ₑ c 126) +ₑ (c 132 *ₑ k (-1))), 185, 186⟩])

def fireNoPi : Member :=
  member 248 3 432 385 [c 45, c 64, c 141, k 0, k 0, k 0]
    [on 3 ((k (-6) +ₑ c 53) *ₑ c 182),
      on 3 (((k (-6) +ₑ c 53) *ₑ c 183) -ₑ (k 1 +ₑ (c 182 *ₑ k (-1)))), on 3 (c 182)]
    [record 3 5 45 7, record 3 3 52 9, record 3 3 67 9, record 3 4 121 7, record 3 5 134 7,
      record 3 7 144 24, record 3 3 171 9,
      need 3 228 [c 45, c 64, c 141, c 144, c 128, c 168, c 131, c 171, c 61, c 67],
      need 3 222 [c 45, c 64, c 112, c 109, c 94, c 82, c 79, c 97, c 85, c 103, c 88, c 91, c 100,
        c 106, c 115, c 121, c 76, c 118], need 3 199 [c 171, (c 115 +ₑ c 128), c 134, c 52]]
    (naturals 3 [61, 64, 76, 79, 82, 85, 88, 91, 94, 97, 100, 103, 106, 109, 112, 115, 118, 128,
      131, 141, 168] ++
      [⟨c 3, ((c 79 *ₑ k (-1)) +ₑ c 168), 180, 181⟩])

def fireNoHead : Member :=
  member 248 4 433 385 [c 52, c 80, c 166, k 0, k 0, k 0]
    [eq 4 60 (k 6), eq 4 61 (c 71), on 4 ((k (-3) +ₑ c 145) *ₑ c 207),
      on 4 (((k (-3) +ₑ c 145) *ₑ c 208) -ₑ (k 1 +ₑ (c 207 *ₑ k (-1)))), on 4 (c 207)]
    [record 4 5 45 7, record 4 5 52 7, record 4 3 59 9, record 4 3 71 9, record 4 3 83 9,
      record 4 4 137 7, record 4 3 144 9, record 4 5 159 7, record 4 7 169 24, record 4 3 196 9,
      need 4 228 [c 52, c 80, c 166, c 169, c 153, c 193, c 156, c 196, c 68, c 83],
      need 4 222 [c 52, c 80, c 128, c 125, c 110, c 98, c 95, c 113, c 101, c 119, c 104, c 107,
        c 116, c 122, c 131, c 137, c 92, c 134],
      need 4 199 [c 196, (c 131 +ₑ c 153), c 159, c 59], need 4 15 [c 71, c 144, c 45]]
    (naturals 4 [68, 80, 92, 95, 98, 101, 104, 107, 110, 113, 116, 119, 122, 125, 128, 131, 134,
      153, 156, 166, 193] ++
      [⟨c 4, ((c 95 *ₑ k (-1)) +ₑ c 193), 205, 206⟩])

def frame : Member :=
  member 248 5 434 386 [c 61, c 115, c 195, c 188, c 99, c 68, c 243]
    [on 5 (c 53), eq 5 54 (c 179), eq 5 107 (k 2), eq 5 108 (c 243)]
    [record 5 5 45 7, record 5 3 52 9, record 5 5 61 7, record 5 3 68 9, record 5 3 80 9,
      record 5 5 89 7, record 5 5 99 7, record 5 3 106 9, record 5 3 118 9, record 5 4 172 7,
      record 5 5 188 7, record 5 3 198 9, record 5 7 207 24, record 5 3 234 9, record 5 4 243 7,
      need 5 228 [c 61, c 115, c 195, c 207, c 182, c 231, c 185, c 234, c 77, c 118],
      need 5 222 [c 61, c 115, c 163, c 160, c 145, c 133, c 130, c 148, c 136, c 154, c 139,
        c 142, c 151, c 157, c 166, c 172, c 127, c 169], need 5 199 [c 234, c 166, c 188, c 198],
      need 5 199 [c 198, (k 1 +ₑ c 182), c 99, c 68], need 5 15 [c 68, c 52, c 45],
      need 5 8 [c 188, (((c 179 *ₑ k (-1)) +ₑ c 182) +ₑ c 192), c 80],
      need 5 201 [c 80, c 96, c 89, c 106]]
    (naturals 5 [77, 96, 115, 127, 130, 133, 136, 139, 142, 145, 148, 151, 154, 157, 160, 163, 166,
      169, 179, 182, 185, 195, 231] ++
      [⟨c 5, ((k (-1) +ₑ c 179) +ₑ (c 182 *ₑ k (-1))), 250, 251⟩,
      ⟨c 5, (((c 179 *ₑ k (-1)) +ₑ c 182) +ₑ c 192), 252, 253⟩])

def minorsNil : Member :=
  member 248 6 435 387 [c 52, c 59, c 65, c 62, k 0, c 45]
    [on 6 (c 46)]
    [record 6 5 45 7, record 6 5 52 7]
    (naturals 6 [59, 62, 65])

def minorsHit : Member :=
  member 248 7 436 387 [c 59, c 98, c 145, c 120, (k 1 +ₑ c 133), c 52]
    [on 7 (c 109), eq 7 110 (c 117), eq 7 117 (((k (-1) +ₑ (c 120 *ₑ k (-1))) +ₑ c 123) +ₑ c 133),
      on 7 (c 137), eq 7 138 (c 133), eq 7 53 (k 1), eq 7 54 (c 45), eq 7 55 (c 136)]
    [record 7 5 45 7, record 7 5 52 7, record 7 5 59 7, record 7 3 66 9, record 7 3 75 9,
      record 7 5 84 7, record 7 5 91 7, record 7 5 101 7, record 7 3 108 9, record 7 5 126 7,
      record 7 3 136 9, record 7 3 148 9, record 7 4 157 7,
      need 7 387 [c 59, c 98, c 145, c 120, c 133, c 45],
      need 7 386 [c 59, c 98, c 145, c 126, c 84, c 66, c 157], need 7 8 [c 126, c 133, c 75],
      need 7 201 [c 75, c 123, c 91, c 148], need 7 15 [c 148, c 108, c 101]]
    (naturals 7 [98, 117, 120, 123, 133, 145] ++
      [⟨c 7, ((k (-1) +ₑ (c 120 *ₑ k (-1))) +ₑ c 133), 164, 165⟩])

def minorsBefore : Member :=
  member 248 8 437 387 [c 52, c 91, c 129, c 113, (k 1 +ₑ c 126), c 45]
    [on 8 (c 102), eq 8 103 (c 110)]
    [record 8 5 45 7, record 8 5 52 7, record 8 3 59 9, record 8 3 68 9, record 8 5 77 7,
      record 8 5 84 7, record 8 5 94 7, record 8 3 101 9, record 8 5 119 7, record 8 3 132 9,
      record 8 4 141 7, need 8 387 [c 52, c 91, c 129, c 113, c 126, c 45],
      need 8 386 [c 52, c 91, c 129, c 119, c 77, c 59, c 141], need 8 8 [c 119, c 126, c 68],
      need 8 201 [c 68, c 116, c 84, c 132], need 8 15 [c 132, c 101, c 94]]
    (naturals 8 [91, 110, 113, 116, 126, 129] ++
      [⟨c 8, (c 113 +ₑ (c 126 *ₑ k (-1))), 148, 149⟩])

def minorsOther : Member :=
  member 248 9 438 387 [c 52, c 91, c 126, c 110, (k 1 +ₑ c 123), c 45]
    [on 9 (c 102 *ₑ c 145), on 9 ((c 102 *ₑ c 146) -ₑ (k 1 +ₑ (c 145 *ₑ k (-1)))), on 9 (c 145)]
    [record 9 5 45 7, record 9 5 52 7, record 9 3 59 9, record 9 3 68 9, record 9 5 77 7,
      record 9 5 84 7, record 9 5 94 7, record 9 3 101 9, record 9 5 116 7, record 9 3 129 9,
      record 9 4 138 7, need 9 387 [c 52, c 91, c 126, c 110, c 123, c 45],
      need 9 386 [c 52, c 91, c 126, c 116, c 77, c 59, c 138], need 9 8 [c 116, c 123, c 68],
      need 9 201 [c 68, c 113, c 84, c 129], need 9 15 [c 129, c 101, c 94]]
    (naturals 9 [91, 110, 113, 123, 126])

def partsOf : Member :=
  member 248 10 439 388 [c 68, c 155, c 361, c 228, c 141, c 247, c 419, c 328]
    [on 10 (c 60), eq 10 61 (c 279), on 10 (c 353), eq 10 354 (c 349), eq 10 308 (k 3),
      eq 10 310 (c 419), on 10 (c 135), on 10 (c 373 *ₑ (k (-1) +ₑ c 373)),
      on 10 ((k 1 +ₑ (c 373 *ₑ k (-1))) -ₑ c 425), eq 10 373 (c 426),
      (c 10 *ₑ c 425) *ₑ (((c 288 +ₑ c 319) -ₑ c 295)), (c 10 *ₑ c 426) *ₑ (c 288),
      on 10 (c 426 *ₑ (k (-1) +ₑ c 426))]
    [record 10 5 45 7, record 10 5 52 7, record 10 3 59 9, record 10 5 68 7, record 10 3 75 9,
      record 10 7 87 24, record 10 3 111 9, record 10 5 120 7, record 10 5 127 7,
      record 10 5 134 7, record 10 5 141 7, record 10 5 148 7, record 10 3 158 9,
      record 10 3 167 9, record 10 4 221 7, record 10 5 231 7, record 10 3 238 9,
      record 10 5 247 7, record 10 3 254 9, record 10 3 263 9, record 10 5 272 7,
      record 10 6 282 6, record 10 5 291 7, record 10 3 298 9, record 10 3 307 9,
      record 10 5 328 7, record 10 5 335 7, record 10 5 342 7, record 10 3 352 9,
      record 10 3 364 9, record 10 7 376 24, record 10 3 403 9, record 10 4 412 7,
      record 10 6 419 6, need 10 229 [c 68, c 155, c 361, c 228, c 87, c 325, c 364, c 158],
      need 10 228 [c 68, c 155, c 361, c 376, c 319, c 400, c 322, c 403, c 84, c 167],
      need 10 222 [c 68, c 155, c 212, c 209, c 194, c 182, c 179, c 197, c 185, c 203, c 188,
        c 191, c 200, c 206, c 215, c 221, c 176, c 218],
      need 10 386 [c 68, c 155, c 361, c 342, c 120, c 75, c 412], need 10 15 [c 75, c 59, c 52],
      need 10 387 [c 68, c 155, c 361, ((c 215 +ₑ (c 279 *ₑ k (-1))) +ₑ c 319), c 346, c 45],
      need 10 8 [c 45, c 228, c 352], need 10 8 [c 342, c 349, c 111],
      need 10 199 [c 111, c 325, c 148, c 263], need 10 8 [c 120, c 319, c 298],
      need 10 15 [c 298, c 307, c 291],
      need 10 175 [k 3, (c 215 +ₑ (c 349 *ₑ k (-1))), k 0, k 0, c 134, c 282, c 148, c 141],
      need 10 201 [c 263, c 316, c 127, c 238], need 10 15 [c 238, c 254, c 231],
      need 10 197 [c 231, c 319, c 272],
      need 10 175 [k 5, c 316, (c 215 +ₑ (c 349 *ₑ k (-1))), c 325, c 134, c 282, c 272, c 247],
      need 10 197 [c 291, c 288, c 335],
      need 10 175 [k 4, c 319, k 0, k 0, c 134, c 282, c 335, c 328]]
    (naturals 10 [84, 155, 176, 179, 182, 185, 188, 191, 194, 197, 200, 203, 206, 209, 212, 215,
      218, 228, 279, 288, 316, 319, 322, 325, 349, 361, 373, 400] ++
      [⟨(c 10 *ₑ c 426), ((k (-1) +ₑ (c 295 *ₑ k (-1))) +ₑ c 319), 427, 428⟩])

def partsPlain : Member :=
  member 248 11 440 389 [c 48, c 154, c 268, c 227, c 147, c 230, c 246, c 261]
    [eq 11 250 (c 45), eq 11 265 (c 86), eq 11 234 (c 252)]
    [record 11 5 48 7, record 11 5 55 7, record 11 3 62 9, record 11 3 71 9, record 11 3 89 9,
      record 11 5 98 7, record 11 3 105 9, record 11 7 114 24, record 11 3 138 9,
      record 11 5 147 7, record 11 3 157 9, record 11 3 166 9, record 11 4 220 7,
      record 11 5 230 7, record 11 3 237 9, record 11 6 246 6, record 11 5 261 7,
      record 11 5 271 7, record 11 3 278 9, record 11 7 287 24, record 11 3 314 9,
      need 11 229 [c 48, c 154, c 268, c 227, c 114, c 258, c 278, c 157],
      need 11 228 [c 48, c 154, c 268, c 287, c 252, c 311, c 255, c 314, c 80, c 166],
      need 11 222 [c 48, c 154, c 211, c 208, c 193, c 181, c 178, c 196, c 184, c 202, c 187,
        c 190, c 199, c 205, c 214, c 220, c 175, c 217],
      need 11 245 [c 48, c 154, c 114, c 45, c 138, c 86, c 83],
      need 11 385 [c 48, c 154, c 268, k 0, k 0, k 0], need 11 48 [c 246, c 181],
      need 11 205 [c 261, c 214], need 11 174 [c 138, c 246, c 105],
      need 11 199 [c 105, c 86, c 98, c 62], need 11 108 [c 261, c 271],
      need 11 168 [c 62, c 271, k 0, c 237], need 11 199 [c 237, c 258, c 147, c 89],
      need 11 15 [c 89, c 71, c 55], need 11 198 [c 55, c 86, c 230]]
    (naturals 11 [45, 80, 83, 86, 154, 175, 178, 181, 184, 187, 190, 193, 196, 199, 202, 205, 208,
      211, 214, 217, 227, 252, 255, 258, 268, 311] ++
      [⟨c 11, ((c 86 *ₑ k (-1)) +ₑ c 214), 323, 324⟩, ⟨c 11, c 252, 325, 326⟩])

def partsNested : Member :=
  member 248 12 441 389 [c 48, c 154, c 268, c 227, c 147, c 230, c 246, c 261]
    [eq 12 265 (c 86), eq 12 234 (c 252)]
    [record 12 5 48 7, record 12 5 55 7, record 12 3 62 9, record 12 3 71 9, record 12 3 89 9,
      record 12 5 98 7, record 12 3 105 9, record 12 7 114 24, record 12 3 138 9,
      record 12 5 147 7, record 12 3 157 9, record 12 3 166 9, record 12 4 220 7,
      record 12 5 230 7, record 12 3 237 9, record 12 6 246 6, record 12 5 261 7,
      record 12 5 271 7, record 12 3 278 9, record 12 7 287 24, record 12 3 314 9,
      need 12 229 [c 48, c 154, c 268, c 227, c 114, c 258, c 278, c 157],
      need 12 228 [c 48, c 154, c 268, c 287, c 252, c 311, c 255, c 314, c 80, c 166],
      need 12 222 [c 48, c 154, c 211, c 208, c 193, c 181, c 178, c 196, c 184, c 202, c 187,
        c 190, c 199, c 205, c 214, c 220, c 175, c 217],
      need 12 245 [c 48, c 154, c 114, c 45, c 138, c 86, c 83],
      need 12 385 [c 48, c 154, c 268, k 1, c 246, c 261], need 12 174 [c 138, c 246, c 105],
      need 12 199 [c 105, c 86, c 98, c 62], need 12 108 [c 261, c 271],
      need 12 168 [c 62, c 271, k 0, c 237], need 12 199 [c 237, c 258, c 147, c 89],
      need 12 15 [c 89, c 71, c 55], need 12 198 [c 55, c 86, c 230]]
    (naturals 12 [45, 80, 83, 86, 154, 175, 178, 181, 184, 187, 190, 193, 196, 199, 202, 205, 208,
      211, 214, 217, 227, 252, 255, 258, 268, 311] ++
      [⟨c 12, ((c 45 *ₑ k (-1)) +ₑ c 250), 323, 324⟩, ⟨c 12, c 252, 325, 326⟩])

def lvlNil : Member :=
  member 248 13 442 390 [c 52, c 66, c 45, c 59, c 69]
    [eq 13 49 (c 69), eq 13 63 (c 69)]
    [record 13 5 45 7, record 13 5 52 7, record 13 5 59 7]
    (naturals 13 [66, 69])

def lvlCons : Member :=
  member 248 14 443 390 [c 70, c 84, c 54, c 77, c 87]
    []
    [record 14 3 45 9, record 14 5 54 7, record 14 3 61 9, record 14 5 70 7, record 14 5 77 7,
      need 14 390 [c 70, c 84, c 54, c 77, (k 1 +ₑ c 87)], need 14 8 [c 54, c 87, c 45],
      need 14 8 [c 77, c 87, c 61], need 14 219 [c 45, c 61]]
    (naturals 14 [84, 87])

def annLevels : Member :=
  member 248 15 444 391 [c 45, c 61, c 64, c 67, c 52]
    []
    [record 15 5 45 7, record 15 3 52 9, record 15 3 67 9, need 15 219 [c 67, c 52]]
    (naturals 15 [61, 64])

def annUnary : Member :=
  member 248 16 445 391 [c 54, c 70, c 73, c 88, c 61]
    [eq 16 62 (k 4), eq 16 63 (c 79), eq 16 64 (c 45), eq 16 80 (k 3), eq 16 100 (k 1)]
    [record 16 3 45 9, record 16 5 54 7, record 16 3 61 9, record 16 3 79 9, record 16 3 88 9,
      need 16 6 [c 82, c 97, c 98, c 99, c 100, c 101], need 16 247 [c 54, c 70, c 81, k 1],
      need 16 391 [c 54, c 70, c 76, c 88, c 45]]
    (naturals 16 [70, 73, 76] ++
      [⟨c 16, ((k (-1) +ₑ c 73) +ₑ (c 76 *ₑ k (-1))), 102, 103⟩])

def annBinary : Member :=
  member 248 17 446 391 [c 54, c 79, c 82, c 97, c 61]
    [eq 17 62 (k 4), eq 17 63 (c 70), eq 17 64 (c 106), eq 17 71 (k 4), eq 17 72 (c 88),
      eq 17 73 (c 45), eq 17 89 (k 3), eq 17 118 (k 1)]
    [record 17 3 45 9, record 17 5 54 7, record 17 3 61 9, record 17 3 70 9, record 17 3 88 9,
      record 17 3 97 9, record 17 3 106 9, need 17 6 [c 91, c 115, c 116, c 117, c 118, c 119],
      need 17 247 [c 54, c 79, c 90, k 2], need 17 391 [c 54, c 79, c 85, c 97, c 45]]
    (naturals 17 [79, 82, 85] ++
      [⟨c 17, ((k (-1) +ₑ c 82) +ₑ (c 85 *ₑ k (-1))), 120, 121⟩])

def annNil : Member :=
  member 248 18 447 392 [c 52, c 66, c 45, c 59, c 69]
    [eq 18 49 (c 69), eq 18 63 (c 69)]
    [record 18 5 45 7, record 18 5 52 7, record 18 5 59 7]
    (naturals 18 [66, 69])

def annCons : Member :=
  member 248 19 448 392 [c 70, c 84, c 54, c 77, c 90]
    []
    [record 19 3 45 9, record 19 5 54 7, record 19 3 61 9, record 19 5 70 7, record 19 5 77 7,
      need 19 392 [c 70, c 84, c 54, c 77, (k 1 +ₑ c 90)], need 19 8 [c 54, c 90, c 45],
      need 19 8 [c 77, c 90, c 61], need 19 391 [c 70, c 84, c 87, c 45, c 61]]
    (naturals 19 [84, 87, 90])

def ruleLevels : Member :=
  member 248 20 449 393 [c 48, c 108, c 140, c 120]
    []
    [record 20 5 48 7, record 20 7 61 24, record 20 3 85 9, record 20 5 94 7, record 20 5 101 7,
      record 20 3 111 9, record 20 5 123 7, record 20 5 133 7, record 20 3 143 9,
      record 20 6 152 6, need 20 229 [c 48, c 108, c 140, c 120, c 61, c 130, c 143, c 111],
      need 20 388 [c 48, c 108, c 140, c 120, c 94, c 123, c 152, c 133],
      need 20 245 [c 48, c 108, c 61, c 45, c 85, c 58, c 55],
      need 20 389 [c 48, c 108, c 140, c 120, c 101, c 123, c 152, c 133],
      need 20 390 [c 48, c 108, c 94, c 101, k 0]]
    (naturals 20 [45, 55, 58, 108, 120, 130, 140])

def ruleAnn : Member :=
  member 248 21 450 393 [c 48, c 120, c 241, c 193]
    [eq 21 207 (c 45)]
    [record 21 5 48 7, record 21 3 64 9, record 21 7 73 24, record 21 3 97 9, record 21 5 106 7,
      record 21 5 113 7, record 21 3 123 9, record 21 3 132 9, record 21 4 186 7,
      record 21 5 196 7, record 21 6 203 6, record 21 5 218 7, record 21 5 225 7,
      record 21 3 232 9, record 21 5 244 7, record 21 3 251 9, record 21 3 260 9,
      record 21 7 269 24, record 21 3 296 9, record 21 6 305 6,
      need 21 229 [c 48, c 120, c 241, c 193, c 73, c 215, c 251, c 123],
      need 21 388 [c 48, c 120, c 241, c 193, c 106, c 196, c 305, c 218],
      need 21 245 [c 48, c 120, c 73, c 45, c 97, c 61, c 58],
      need 21 389 [c 48, c 120, c 241, c 193, c 113, c 196, c 305, c 218],
      need 21 228 [c 48, c 120, c 241, c 269, c 209, c 293, c 212, c 296, c 55, c 132],
      need 21 222 [c 48, c 120, c 177, c 174, c 159, c 147, c 144, c 162, c 150, c 168, c 153,
        c 156, c 165, c 171, c 180, c 186, c 141, c 183],
      need 21 385 [c 48, c 120, c 241, k 0, k 0, k 0], need 21 199 [c 296, c 61, c 244, c 260],
      need 21 48 [c 203, c 147], need 21 174 [c 97, c 203, c 64],
      need 21 199 [c 64, c 61, c 225, c 232], need 21 392 [c 48, c 120, c 244, c 225, k 0],
      need 21 392 [c 48, c 120, c 106, c 113, k 0]]
    (naturals 21 [45, 55, 58, 61, 120, 141, 144, 147, 150, 153, 156, 159, 162, 165, 168, 171, 174,
      177, 180, 183, 193, 209, 212, 215, 241, 293])

def allNil : Member :=
  member 248 22 451 394 [c 45, c 52, k 0, k 0]
    []
    [record 22 5 45 7]
    (naturals 22 [52])

def allStep : Member :=
  member 248 23 452 394 [c 45, c 52, c 58, (k 1 +ₑ c 55)]
    []
    [record 23 5 45 7, need 23 394 [c 45, c 52, c 58, c 55], need 23 393 [c 45, c 52, c 58, c 55]]
    (naturals 23 [52, 55, 58])

def allNext : Member :=
  member 248 24 453 394 [c 45, c 55, (k 1 +ₑ c 76), k 0]
    [eq 24 67 (c 73)]
    [record 24 5 45 7, record 24 3 58 9, record 24 7 79 24, record 24 3 106 9,
      need 24 228 [c 45, c 55, c 76, c 79, c 70, c 103, c 73, c 106, c 52, c 58],
      need 24 394 [c 45, c 55, c 76, c 67]]
    (naturals 24 [52, 55, 67, 70, 73, 76, 103])

def minorsIndex : Member :=
  member 253 19 202 387 [c 29, c 68, c 106, c 90, (k 1 +ₑ c 103), c 22]
    [on 19 (c 79), eq 19 80 (c 87),
      on 19 (((((k 1 +ₑ c 87) +ₑ c 90) +ₑ (c 93 *ₑ k (-1))) +ₑ (c 103 *ₑ k (-1))) *ₑ c 127),
      on 19 ((((((k 1 +ₑ c 87) +ₑ c 90) +ₑ (c 93 *ₑ k (-1))) +ₑ (c 103 *ₑ k (-1))) *ₑ c 128) -ₑ
        (k 1 +ₑ (c 127 *ₑ k (-1)))),
      on 19 (c 127)]
    [record 19 5 22 7, record 19 5 29 7, record 19 3 36 9, record 19 3 45 9, record 19 5 54 7,
      record 19 5 61 7, record 19 5 71 7, record 19 3 78 9, record 19 5 96 7, record 19 3 109 9,
      record 19 4 118 7, need 19 387 [c 29, c 68, c 106, c 90, c 103, c 22],
      need 19 386 [c 29, c 68, c 106, c 96, c 54, c 36, c 118], need 19 8 [c 96, c 103, c 45],
      need 19 201 [c 45, c 93, c 61, c 109], need 19 15 [c 109, c 78, c 71]]
    (naturals 19 [68, 87, 90, 93, 103, 106] ++
      [⟨c 19, ((k (-1) +ₑ (c 90 *ₑ k (-1))) +ₑ c 103), 125, 126⟩])

def fireMembers : List Member := [firePlain, fireNested, fireShort, fireNoPi, fireNoHead]
def frameMembers : List Member := [frame]
def minorsMembers : List Member := [minorsNil, minorsHit, minorsBefore, minorsIndex, minorsOther]
def partsOfMembers : List Member := [partsOf]
def partsAtMembers : List Member := [partsPlain, partsNested]
def lvlMembers : List Member := [lvlNil, lvlCons]
def annMembers : List Member := [annLevels, annUnary, annBinary]
def annListMembers : List Member := [annNil, annCons]
def ruleMembers : List Member := [ruleLevels, ruleAnn]
def allMembers : List Member := [allNil, allStep, allNext]

/-- The ten buses which this family provides, with their providers. -/
def buses : List (Nat × List Member) :=
  [(385, fireMembers), (386, frameMembers), (387, minorsMembers), (388, partsOfMembers),
    (389, partsAtMembers), (390, lvlMembers), (391, annMembers), (392, annListMembers),
    (393, ruleMembers), (394, allMembers)]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rows) => Judgment.Normal.checkBus key bus rows

theorem checkedBus {key : OracleCircuit} (checked : checkInventory key = true)
    {bus : Nat} {rows : List Member} (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked _ listed

/-! `NpLevelParams`, the only external bus of this family without an
interpretation elsewhere. -/

def levelParamsNil : Member :=
  member 220 2 98 48 [c 15, c 12] [on 2 (c 16)] [record 2 6 15 6] [natural 2 12]

def levelParamsSnoc : Member :=
  member 220 3 99 48 [c 28, c 18]
    [eq 3 29 (k 1), eq 3 30 (c 12), eq 3 31 (c 21), eq 3 22 (k 1),
      eq 3 23 ((k (-1) +ₑ c 18) +ₑ c 32)]
    [record 3 6 12 6, record 3 4 21 7, record 3 6 28 6, need 3 48 [c 12, c 18]]
    [natural 3 18]

def checkLevelParams (key : OracleCircuit) : Bool :=
  Judgment.Normal.checkBus key 48 [levelParamsNil, levelParamsSnoc]

end VLean.K.Nested.Iota
