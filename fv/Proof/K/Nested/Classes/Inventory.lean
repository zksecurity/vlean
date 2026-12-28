import Proof.K.Nested.Tele.Inventory

/-! The `classes` providers of `crates/vlean-circuit/src/rule/nested_public/classes.rs`
in the generated candidate circuit. Thirty-nine rules are members of AIR 245 and four
are members of AIR 254. Each member lists every polynomial, request and range-checked
value of its rule. -/

set_option autoImplicit false
namespace VLean.K.Nested.Classes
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

/-- The header request, whose sixteen values follow each other from column `h`. -/
def header (block first h : Nat) : List Swirl.Expr :=
  [c block, c first, c (h + 36), c (h + 33), c (h + 18), c (h + 6), c (h + 3), c (h + 21),
    c (h + 9), c (h + 27), c (h + 12), c (h + 15), c (h + 24), c (h + 30), c (h + 39),
    c (h + 45), c h, c (h + 42)]

/-- The request for the header's arrays, whose twelve values follow each other from column `h`. -/
def arrays (block first h : Nat) : List Swirl.Expr :=
  [c block, c first, c (h + 41), c (h + 14), c (h + 74), c (h + 48), c h, c (h + 21),
    c (h + 68), c (h + 55), c (h + 7), c (h + 34), c (h + 61), c (h + 27)]

def findnMissEnd : Member :=
  member 245 0 425 337 [c 71, c 68, c 65, c 65]
    [eq 0 75 (c 65)]
    [record 0 5 71 7]
    [natural 0 65, natural 0 68]

def findnHit : Member :=
  member 245 1 426 337 [c 80, c 68, c 65, c 65]
    [on 1 (c 72), eq 1 73 (c 68)]
    [record 1 3 71 9, record 1 5 80 7, need 1 8 [c 80, c 65, c 71]]
    [natural 1 65, natural 1 68]

def findnStep : Member :=
  member 254 5 135 337 [c 45, c 33, c 30, c 27]
    [on 5 (c 37), on 5 (((c 33 *ₑ k (-1)) +ₑ c 38) *ₑ c 52),
      on 5 ((((c 33 *ₑ k (-1)) +ₑ c 38) *ₑ c 53) -ₑ (k 1 +ₑ (c 52 *ₑ k (-1)))), on 5 (c 52)]
    [record 5 3 36 9, record 5 5 45 7, need 5 8 [c 45, c 30, c 36],
      need 5 337 [c 45, c 33, (k 1 +ₑ c 30), c 27]]
    [natural 5 27, natural 5 30, natural 5 33]

def crihNil : Member :=
  member 245 2 427 336 [c 65, c 109, c 155, c 99, c 112, c 162, c 165, c 143]
    [eq 2 116 (c 162)]
    [record 2 5 65 7, record 2 7 75 24, record 2 5 102 7, record 2 5 112 7, record 2 7 119 24,
      record 2 6 146 6, record 2 5 155 7,
      need 2 230 [c 65, c 109, c 165, c 152, c 119, c 146, c 102, c 72, c 75, c 143]]
    [natural 2 72, natural 2 99, natural 2 109, natural 2 143, natural 2 152, natural 2 162,
      natural 2 165]

def crihHit : Member :=
  member 245 3 428 336 [c 79, c 89, c 181, c 86, c 101, c 198, c 210, c 178]
    [eq 3 93 (k 1), eq 3 95 (c 216), eq 3 109 (k 1), eq 3 66 (k 1), eq 3 118 (k 1)]
    [record 3 5 65 7, record 3 5 72 7, record 3 5 79 7, record 3 3 92 9, record 3 5 101 7,
      record 3 3 108 9, record 3 3 117 9, record 3 4 171 7, record 3 5 181 7, record 3 5 188 7,
      record 3 3 201 9, record 3 3 216 9, need 3 8 [c 101, c 198, c 92],
      need 3 201 [c 216, c 195, c 188, c 201], need 3 15 [c 201, c 108, c 65],
      need 3 222 (header 79 89 126), need 3 337 [c 181, (c 110 +ₑ (c 144 *ₑ k (-1))), k 0, c 213],
      need 3 15 [c 68, c 117, c 72],
      need 3 231 [c 79, c 89, c 210, c 178, ((c 86 *ₑ k (-1)) +ₑ c 119), c 213],
      need 3 336 [c 79, c 89, c 181, c 86, c 101, (k 1 +ₑ c 198), c 210, (k 1 +ₑ c 178)]]
    [natural 3 86, natural 3 89, natural 3 126, natural 3 129, natural 3 132, natural 3 135,
      natural 3 138, natural 3 141, natural 3 144, natural 3 147, natural 3 150, natural 3 153,
      natural 3 156, natural 3 159, natural 3 162, natural 3 165, natural 3 168, natural 3 178,
      natural 3 195, natural 3 198, natural 3 210, natural 3 213,
      ⟨c 3, (c 110 +ₑ (c 144 *ₑ k (-1))), 225, 226⟩,
      ⟨c 3, ((k (-1) +ₑ c 185) +ₑ (c 213 *ₑ k (-1))), 227, 228⟩,
      ⟨c 3, ((c 86 *ₑ k (-1)) +ₑ c 119), 229, 230⟩]

def crihSkipHead : Member :=
  member 254 6 136 336 [c 34, c 44, c 75, c 41, c 56, c 92, c 104, c 72]
    [eq 6 48 (k 1), eq 6 50 (c 107), on 6 ((k (-1) +ₑ c 64) *ₑ c 116),
      on 6 (((k (-1) +ₑ c 64) *ₑ c 117) -ₑ (k 1 +ₑ (c 116 *ₑ k (-1)))), on 6 (c 116)]
    [record 6 5 27 7, record 6 5 34 7, record 6 3 47 9, record 6 5 56 7, record 6 3 63 9,
      record 6 5 75 7, record 6 5 82 7, record 6 3 95 9, record 6 3 107 9,
      need 6 8 [c 56, c 92, c 47], need 6 201 [c 107, c 89, c 82, c 95],
      need 6 15 [c 95, c 63, c 27],
      need 6 336 [c 34, c 44, c 75, c 41, c 56, (k 1 +ₑ c 92), c 104, c 72]]
    [natural 6 41, natural 6 44, natural 6 72, natural 6 89, natural 6 92, natural 6 104]

def crihSkipMotiveMiss : Member :=
  member 245 4 429 336 [c 72, c 82, c 165, c 79, c 94, c 182, c 194, c 162]
    [eq 4 86 (k 1), eq 4 88 (c 197), eq 4 102 (k 1)]
    [record 4 5 65 7, record 4 5 72 7, record 4 3 85 9, record 4 5 94 7, record 4 3 101 9,
      record 4 4 155 7, record 4 5 165 7, record 4 5 172 7, record 4 3 185 9, record 4 3 197 9,
      need 4 8 [c 94, c 182, c 85], need 4 201 [c 197, c 179, c 172, c 185],
      need 4 15 [c 185, c 101, c 65], need 4 222 (header 72 82 110),
      need 4 337 [c 165, (c 103 +ₑ (c 128 *ₑ k (-1))), k 0, c 169],
      need 4 336 [c 72, c 82, c 165, c 79, c 94, (k 1 +ₑ c 182), c 194, c 162]]
    [natural 4 79, natural 4 82, natural 4 110, natural 4 113, natural 4 116, natural 4 119,
      natural 4 122, natural 4 125, natural 4 128, natural 4 131, natural 4 134, natural 4 137,
      natural 4 140, natural 4 143, natural 4 146, natural 4 149, natural 4 152, natural 4 162,
      natural 4 179, natural 4 182, natural 4 194, ⟨c 4, (c 103 +ₑ (c 128 *ₑ k (-1))), 206, 207⟩]

def crihSkipMotiveLow : Member :=
  member 245 5 430 336 [c 72, c 82, c 165, c 79, c 94, c 182, c 194, c 162]
    [eq 5 86 (k 1), eq 5 88 (c 197), eq 5 102 (k 1)]
    [record 5 5 65 7, record 5 5 72 7, record 5 3 85 9, record 5 5 94 7, record 5 3 101 9,
      record 5 4 155 7, record 5 5 165 7, record 5 5 172 7, record 5 3 185 9, record 5 3 197 9,
      need 5 8 [c 94, c 182, c 85], need 5 201 [c 197, c 179, c 172, c 185],
      need 5 15 [c 185, c 101, c 65], need 5 222 (header 72 82 110),
      need 5 336 [c 72, c 82, c 165, c 79, c 94, (k 1 +ₑ c 182), c 194, c 162]]
    [natural 5 79, natural 5 82, natural 5 110, natural 5 113, natural 5 116, natural 5 119,
      natural 5 122, natural 5 125, natural 5 128, natural 5 131, natural 5 134, natural 5 137,
      natural 5 140, natural 5 143, natural 5 146, natural 5 149, natural 5 152, natural 5 162,
      natural 5 179, natural 5 182, natural 5 194,
      ⟨c 5, ((k (-1) +ₑ (c 103 *ₑ k (-1))) +ₑ c 128), 206, 207⟩]

def crihSkipNoargs : Member :=
  member 245 6 431 336 [c 72, c 82, c 165, c 79, c 94, c 182, c 194, c 162]
    [eq 6 86 (k 1), eq 6 88 (c 200), eq 6 102 (k 1), on 6 (c 66)]
    [record 6 5 65 7, record 6 5 72 7, record 6 3 85 9, record 6 5 94 7, record 6 3 101 9,
      record 6 4 155 7, record 6 5 165 7, record 6 5 172 7, record 6 3 185 9, record 6 3 200 9,
      need 6 8 [c 94, c 182, c 85], need 6 201 [c 200, c 179, c 172, c 185],
      need 6 15 [c 185, c 101, c 65], need 6 222 (header 72 82 110),
      need 6 337 [c 165, (c 103 +ₑ (c 128 *ₑ k (-1))), k 0, c 197],
      need 6 336 [c 72, c 82, c 165, c 79, c 94, (k 1 +ₑ c 182), c 194, c 162]]
    [natural 6 79, natural 6 82, natural 6 110, natural 6 113, natural 6 116, natural 6 119,
      natural 6 122, natural 6 125, natural 6 128, natural 6 131, natural 6 134, natural 6 137,
      natural 6 140, natural 6 143, natural 6 146, natural 6 149, natural 6 152, natural 6 162,
      natural 6 179, natural 6 182, natural 6 194, natural 6 197,
      ⟨c 6, (c 103 +ₑ (c 128 *ₑ k (-1))), 209, 210⟩,
      ⟨c 6, ((k (-1) +ₑ c 169) +ₑ (c 197 *ₑ k (-1))), 211, 212⟩]

def crihSkipLasthead : Member :=
  member 245 7 432 336 [c 79, c 89, c 181, c 86, c 101, c 198, c 210, c 178]
    [eq 7 93 (k 1), eq 7 95 (c 216), eq 7 109 (k 1), eq 7 66 (k 1),
      on 7 ((k (-1) +ₑ c 118) *ₑ c 229),
      on 7 (((k (-1) +ₑ c 118) *ₑ c 230) -ₑ (k 1 +ₑ (c 229 *ₑ k (-1)))), on 7 (c 229)]
    [record 7 5 65 7, record 7 5 72 7, record 7 5 79 7, record 7 3 92 9, record 7 5 101 7,
      record 7 3 108 9, record 7 3 117 9, record 7 4 171 7, record 7 5 181 7, record 7 5 188 7,
      record 7 3 201 9, record 7 3 216 9, need 7 8 [c 101, c 198, c 92],
      need 7 201 [c 216, c 195, c 188, c 201], need 7 15 [c 201, c 108, c 65],
      need 7 222 (header 79 89 126), need 7 337 [c 181, (c 110 +ₑ (c 144 *ₑ k (-1))), k 0, c 213],
      need 7 15 [c 68, c 117, c 72],
      need 7 336 [c 79, c 89, c 181, c 86, c 101, (k 1 +ₑ c 198), c 210, c 178]]
    [natural 7 86, natural 7 89, natural 7 126, natural 7 129, natural 7 132, natural 7 135,
      natural 7 138, natural 7 141, natural 7 144, natural 7 147, natural 7 150, natural 7 153,
      natural 7 156, natural 7 159, natural 7 162, natural 7 165, natural 7 168, natural 7 178,
      natural 7 195, natural 7 198, natural 7 210, natural 7 213,
      ⟨c 7, (c 110 +ₑ (c 144 *ₑ k (-1))), 225, 226⟩,
      ⟨c 7, ((k (-1) +ₑ c 185) +ₑ (c 213 *ₑ k (-1))), 227, 228⟩]

def crihSkipBelow : Member :=
  member 245 8 433 336 [c 79, c 89, c 181, c 86, c 101, c 198, c 210, c 178]
    [eq 8 93 (k 1), eq 8 95 (c 216), eq 8 109 (k 1), eq 8 66 (k 1), eq 8 118 (k 1)]
    [record 8 5 65 7, record 8 5 72 7, record 8 5 79 7, record 8 3 92 9, record 8 5 101 7,
      record 8 3 108 9, record 8 3 117 9, record 8 4 171 7, record 8 5 181 7, record 8 5 188 7,
      record 8 3 201 9, record 8 3 216 9, need 8 8 [c 101, c 198, c 92],
      need 8 201 [c 216, c 195, c 188, c 201], need 8 15 [c 201, c 108, c 65],
      need 8 222 (header 79 89 126), need 8 337 [c 181, (c 110 +ₑ (c 144 *ₑ k (-1))), k 0, c 213],
      need 8 15 [c 68, c 117, c 72],
      need 8 336 [c 79, c 89, c 181, c 86, c 101, (k 1 +ₑ c 198), c 210, c 178]]
    [natural 8 86, natural 8 89, natural 8 126, natural 8 129, natural 8 132, natural 8 135,
      natural 8 138, natural 8 141, natural 8 144, natural 8 147, natural 8 150, natural 8 153,
      natural 8 156, natural 8 159, natural 8 162, natural 8 165, natural 8 168, natural 8 178,
      natural 8 195, natural 8 198, natural 8 210, natural 8 213,
      ⟨c 8, (c 110 +ₑ (c 144 *ₑ k (-1))), 225, 226⟩,
      ⟨c 8, ((k (-1) +ₑ c 185) +ₑ (c 213 *ₑ k (-1))), 227, 228⟩,
      ⟨c 8, ((k (-1) +ₑ c 86) +ₑ (c 119 *ₑ k (-1))), 229, 230⟩]

def crminor : Member :=
  member 245 9 434 335 [c 79, c 117, c 227, c 98, c 101, c 256]
    [eq 9 128 (k 1), eq 9 66 (k 1), eq 9 137 (k 3)]
    [record 9 5 65 7, record 9 5 72 7, record 9 5 79 7, record 9 3 89 9, record 9 3 101 9,
      record 9 5 110 7, record 9 5 120 7, record 9 3 127 9, record 9 3 136 9, record 9 4 190 7,
      record 9 7 197 24, record 9 6 221 6, record 9 5 227 7, record 9 5 240 7, record 9 3 247 9,
      need 9 201 [c 101, c 234, c 240, c 247], need 9 202 [c 101, c 234, c 98, c 120, c 89],
      need 9 15 [c 89, c 127, c 65], need 9 222 (header 79 117 145),
      need 9 337 [c 227, (c 129 +ₑ (c 163 *ₑ k (-1))), k 0, c 86], need 9 15 [c 68, c 136, c 72],
      need 9 230 [c 79, c 117, c 256, k 0, c 197, c 221, c 110, c 86, c 138, c 237],
      need 9 336 [c 79, c 117, c 227, c 98, c 120, k 0, c 256, k 0]]
    [natural 9 86, natural 9 98, natural 9 117, natural 9 145, natural 9 148, natural 9 151,
      natural 9 154, natural 9 157, natural 9 160, natural 9 163, natural 9 166, natural 9 169,
      natural 9 172, natural 9 175, natural 9 178, natural 9 181, natural 9 184, natural 9 187,
      natural 9 234, natural 9 237, natural 9 256, ⟨c 9, (c 129 +ₑ (c 163 *ₑ k (-1))), 259, 260⟩,
      ⟨c 9, ((k (-1) +ₑ (c 86 *ₑ k (-1))) +ₑ c 231), 261, 262⟩]

def npcMember : Member :=
  member 245 10 435 341 [c 65, c 72, c 127, c 93]
    []
    [record 10 5 65 7, record 10 4 120 7, record 10 7 127 24, need 10 46 [c 127, c 65, k 1],
      need 10 222 (header 65 72 75)]
    [natural 10 72, natural 10 75, natural 10 78, natural 10 81, natural 10 84, natural 10 87,
      natural 10 90, natural 10 93, natural 10 96, natural 10 99, natural 10 102, natural 10 105,
      natural 10 108, natural 10 111, natural 10 114, natural 10 117]

def npcInd : Member :=
  member 245 11 436 341 [c 75, c 89, c 92, c 119]
    []
    [record 11 5 65 7, record 11 5 75 7, record 11 5 82 7, record 11 7 92 24, record 11 3 122 9,
      need 11 46 [c 92, c 75, k 0],
      need 11 241 [c 75, c 89, k 0, c 92, c 72, c 122, c 119, c 116, c 65, c 82]]
    [natural 11 72, natural 11 89, natural 11 116, natural 11 119]

def npcOtherKind : Member :=
  member 245 12 437 341 [c 65, c 72, c 75, k 0]
    []
    [record 12 5 65 7, record 12 7 75 24, need 12 46 [c 75, c 65, k 0],
      need 12 244 [c 65, c 72, c 75, k 0]]
    [natural 12 72]

def crslotsNil : Member :=
  member 245 13 438 334 [c 65, c 84, k 0, c 139, c 72, c 75, c 146]
    [eq 13 146 (c 114)]
    [record 13 5 65 7, record 13 3 75 9, record 13 4 132 7, record 13 5 139 7,
      need 13 222 (header 65 84 87)]
    [natural 13 72, natural 13 84, natural 13 87, natural 13 90, natural 13 93, natural 13 96,
      natural 13 99, natural 13 102, natural 13 105, natural 13 108, natural 13 111,
      natural 13 114, natural 13 117, natural 13 120, natural 13 123, natural 13 126,
      natural 13 129, natural 13 146]

def crslotsMotive : Member :=
  member 245 14 439 334 [c 72, c 156, c 246, c 232, c 128, c 147, c 264]
    [eq 14 148 (k 6), eq 14 149 (c 131), eq 14 150 (c 79), eq 14 256 (k 2), eq 14 98 (k 1),
      eq 14 169 (k 3), on 14 (c 268), eq 14 269 (c 128 +ₑ (c 195 *ₑ k (-1))), eq 14 240 (k 1),
      eq 14 241 (c 232), eq 14 242 (c 267), eq 14 160 (k 1), eq 14 161 (c 128), eq 14 162 (c 131)]
    [record 14 5 65 7, record 14 5 72 7, record 14 3 79 9, record 14 3 88 9, record 14 5 97 7,
      record 14 7 104 24, record 14 3 131 9, record 14 5 140 7, record 14 3 147 9,
      record 14 3 159 9, record 14 3 168 9, record 14 4 222 7, record 14 5 232 7,
      record 14 5 239 7, record 14 3 255 9, record 14 3 267 9,
      need 14 201 [c 131, c 229, c 97, c 255], need 14 15 [c 100, c 168, c 65],
      need 14 341 [c 72, c 156, c 170, c 252], need 14 197 [c 65, c 252, c 140],
      need 14 230 [c 72, c 156, c 264, k 1, c 170, c 171, c 140, c 236, c 104, c 249],
      need 14 222 (header 72 156 177), need 14 165 [c 79, c 159, k 0, c 88],
      need 14 334 [c 72, c 156, (k (-1) +ₑ c 246), c 239, (k 1 +ₑ c 128), c 88, (k 1 +ₑ c 264)]]
    [natural 14 128, natural 14 156, natural 14 177, natural 14 180, natural 14 183,
      natural 14 186, natural 14 189, natural 14 192, natural 14 195, natural 14 198,
      natural 14 201, natural 14 204, natural 14 207, natural 14 210, natural 14 213,
      natural 14 216, natural 14 219, natural 14 229, natural 14 246, natural 14 249,
      natural 14 252, natural 14 264, ⟨c 14, (k (-1) +ₑ c 246), 276, 277⟩,
      ⟨c 14, (c 128 +ₑ (c 195 *ₑ k (-1))), 278, 279⟩]

def crslotsMinor : Member :=
  member 245 15 440 334 [c 65, c 118, c 140, c 133, c 97, c 109, c 152]
    [eq 15 110 (k 6), eq 15 111 (c 100), eq 15 112 (c 72), on 15 ((k (-2) +ₑ c 144) *ₑ c 157),
      on 15 (((k (-2) +ₑ c 144) *ₑ c 158) -ₑ (k 1 +ₑ (c 157 *ₑ k (-1)))), on 15 (c 157),
      eq 15 122 (k 1), eq 15 123 (c 97), eq 15 124 (c 100)]
    [record 15 5 65 7, record 15 3 72 9, record 15 3 81 9, record 15 5 90 7, record 15 3 100 9,
      record 15 3 109 9, record 15 3 121 9, record 15 5 133 7, record 15 3 143 9,
      need 15 201 [c 100, c 130, c 90, c 143],
      need 15 335 [c 65, c 118, c 133, c 97, c 100, c 152], need 15 165 [c 72, c 121, k 0, c 81],
      need 15 334 [c 65, c 118, (k (-1) +ₑ c 140), c 133, (k 1 +ₑ c 97), c 81, (k 1 +ₑ c 152)]]
    [natural 15 97, natural 15 118, natural 15 130, natural 15 140, natural 15 152,
      ⟨c 15, (k (-1) +ₑ c 140), 155, 156⟩]

def crrecallNil : Member :=
  member 245 16 441 339 [c 65, c 72, c 96]
    []
    [record 16 5 65 7, record 16 4 120 7, need 16 222 (header 65 72 75)]
    [natural 16 72, natural 16 75, natural 16 78, natural 16 81, natural 16 84, natural 16 87,
      natural 16 90, natural 16 93, natural 16 96, natural 16 99, natural 16 102, natural 16 105,
      natural 16 108, natural 16 111, natural 16 114, natural 16 117]

def crrecallStep : Member :=
  member 245 17 442 339 [c 65, c 72, c 75]
    []
    [record 17 5 65 7, need 17 338 [c 65, c 72, c 75], need 17 339 [c 65, c 72, (k 1 +ₑ c 75)]]
    [natural 17 72, natural 17 75]

def cread : Member :=
  member 245 18 443 340 [c 65, c 84]
    [on 18 (c 159)]
    [record 18 5 65 7, record 18 3 72 9, record 18 5 87 7, record 18 3 94 9, record 18 4 148 7,
      record 18 5 158 7, record 18 7 168 24, record 18 3 195 9, need 18 222 (header 65 84 103),
      need 18 228 [c 65, c 84, k 0, c 168, c 165, c 192, c 155, c 195, c 81, c 94],
      need 18 202 [c 195, c 121, k 0, c 87, c 72],
      need 18 334 [c 65, c 84, ((c 121 *ₑ k (-1)) +ₑ c 142), c 158, c 121, c 72, k 0],
      need 18 339 [c 65, c 84, k 0]]
    [natural 18 81, natural 18 84, natural 18 103, natural 18 106, natural 18 109, natural 18 112,
      natural 18 115, natural 18 118, natural 18 121, natural 18 124, natural 18 127,
      natural 18 130, natural 18 133, natural 18 136, natural 18 139, natural 18 142,
      natural 18 145, natural 18 155, natural 18 165, natural 18 192,
      ⟨c 18, ((c 121 *ₑ k (-1)) +ₑ c 142), 204, 205⟩]

def memscanNil : Member :=
  member 245 19 444 347 [c 65, c 72, c 127, c 87, k 0]
    []
    [record 19 5 65 7, record 19 4 120 7, need 19 222 (header 65 72 75)]
    [natural 19 72, natural 19 75, natural 19 78, natural 19 81, natural 19 84, natural 19 87,
      natural 19 90, natural 19 93, natural 19 96, natural 19 99, natural 19 102, natural 19 105,
      natural 19 108, natural 19 111, natural 19 114, natural 19 117, natural 19 127]

def memscanHit : Member :=
  member 245 20 445 347 [c 65, c 82, c 136, c 72, (k 1 +ₑ c 94)]
    []
    [record 20 5 65 7, record 20 5 75 7, record 20 3 85 9, record 20 7 97 24, record 20 6 121 6,
      need 20 347 [c 65, c 82, c 136, (k 1 +ₑ c 72), c 94],
      need 20 232 [c 65, c 82, c 72, c 97, c 121, c 75, c 133, c 130, (k 1 +ₑ c 136), c 127, c 85]]
    [natural 20 72, natural 20 82, natural 20 94, natural 20 127, natural 20 130, natural 20 133,
      natural 20 136]

def memscanMiss : Member :=
  member 254 7 137 347 [c 27, c 44, c 101, c 34, c 56]
    [on 7 (((k (-1) +ₑ c 89) +ₑ (c 101 *ₑ k (-1))) *ₑ c 104),
      on 7 ((((k (-1) +ₑ c 89) +ₑ (c 101 *ₑ k (-1))) *ₑ c 105) -ₑ (k 1 +ₑ (c 104 *ₑ k (-1)))),
      on 7 (c 104)]
    [record 7 5 27 7, record 7 5 37 7, record 7 3 47 9, record 7 7 59 24, record 7 6 83 6,
      need 7 347 [c 27, c 44, c 101, (k 1 +ₑ c 34), c 56],
      need 7 232 [c 27, c 44, c 34, c 59, c 83, c 37, c 98, c 95, c 89, c 92, c 47]]
    [natural 7 34, natural 7 44, natural 7 56, natural 7 89, natural 7 92, natural 7 95,
      natural 7 98, natural 7 101]

def memscanallNil : Member :=
  member 245 21 446 350 [c 65, c 72, c 78]
    []
    [record 21 5 65 7, record 21 4 120 7, need 21 222 (header 65 72 75)]
    [natural 21 72, natural 21 75, natural 21 78, natural 21 81, natural 21 84, natural 21 87,
      natural 21 90, natural 21 93, natural 21 96, natural 21 99, natural 21 102, natural 21 105,
      natural 21 108, natural 21 111, natural 21 114, natural 21 117]

def memscanallStep : Member :=
  member 245 22 447 350 [c 65, c 72, c 75]
    []
    [record 22 5 65 7, need 22 347 [c 65, c 72, c 75, k 0, k 1],
      need 22 350 [c 65, c 72, (k 1 +ₑ c 75)]]
    [natural 22 72, natural 22 75]

def motposNil : Member :=
  member 245 23 448 351 [c 65, c 72, k 0, c 75]
    [on 23 (c 76)]
    [record 23 5 65 7, record 23 5 75 7]
    [natural 23 72]

def motposMotive : Member :=
  member 245 24 449 351 [c 65, c 106, (k 1 +ₑ c 156), c 146]
    [on 24 (c 160), eq 24 161 (c 156), eq 24 147 (k 1), eq 24 148 (c 139), eq 24 149 (c 159)]
    [record 24 5 65 7, record 24 7 75 24, record 24 5 99 7, record 24 7 109 24, record 24 6 133 6,
      record 24 5 139 7, record 24 5 146 7, record 24 3 159 9,
      need 24 351 [c 65, c 106, c 156, c 139],
      need 24 230 [c 65, c 106, c 156, k 1, c 109, c 133, c 99, c 72, c 75, c 153]]
    [natural 24 72, natural 24 106, natural 24 153, natural 24 156]

def motposMinor : Member :=
  member 254 8 138 351 [c 27, c 68, (k 1 +ₑ c 111), c 101]
    []
    [record 8 5 27 7, record 8 7 37 24, record 8 5 61 7, record 8 7 71 24, record 8 6 95 6,
      record 8 5 101 7, need 8 351 [c 27, c 68, c 111, c 101],
      need 8 230 [c 27, c 68, c 111, k 0, c 71, c 95, c 61, c 34, c 37, c 108]]
    [natural 8 34, natural 8 68, natural 8 108, natural 8 111]

def reccls : Member :=
  member 245 25 450 338 [c 72, c 91, c 181]
    [eq 25 163 (k 1)]
    [record 25 5 65 7, record 25 5 72 7, record 25 3 82 9, record 25 5 94 7, record 25 3 101 9,
      record 25 4 155 7, record 25 3 162 9, record 25 5 171 7, record 25 7 187 24,
      record 25 3 214 9, need 25 222 (header 72 91 110),
      need 25 228 [c 72, c 91, c 181, c 187, c 184, c 211, c 178, c 214, c 79, c 101],
      need 25 202 [c 214, ((k 1 +ₑ c 149) +ₑ c 184), k 0, c 94, c 82],
      need 25 15 [c 82, c 162, c 65], need 25 351 [c 72, c 91, c 137, c 171],
      need 25 337 [c 171, ((c 128 *ₑ k (-1)) +ₑ c 164), k 0, c 79]]
    [natural 25 79, natural 25 91, natural 25 110, natural 25 113, natural 25 116, natural 25 119,
      natural 25 122, natural 25 125, natural 25 128, natural 25 131, natural 25 134,
      natural 25 137, natural 25 140, natural 25 143, natural 25 146, natural 25 149,
      natural 25 152, natural 25 178, natural 25 181, natural 25 184, natural 25 211,
      ⟨c 25, ((c 128 *ₑ k (-1)) +ₑ c 164), 223, 224⟩,
      ⟨c 25, ((k (-1) +ₑ (c 79 *ₑ k (-1))) +ₑ c 175), 225, 226⟩]

def key : Member :=
  member 245 26 451 342 [c 65, c 113, c 72]
    [on 26 (c 274)]
    [record 26 5 65 7, record 26 7 75 24, record 26 5 99 7, record 26 5 106 7, record 26 4 161 7,
      record 26 5 168 7, record 26 4 175 7, record 26 5 182 7, record 26 6 189 6,
      record 26 5 195 7, record 26 5 202 7, record 26 5 209 7, record 26 5 216 7,
      record 26 6 223 6, record 26 5 229 7, record 26 6 236 6, record 26 5 242 7,
      record 26 7 249 24, record 26 6 273 6, record 26 6 279 6, need 26 223 (arrays 65 113 168),
      need 26 222 (header 65 113 116),
      need 26 230 [c 65, c 113, c 288, k 1, c 249, c 279, c 99, c 72, c 75, c 285],
      need 26 175 [k 7, k 0, k 0, k 0, c 209, c 273, c 99, c 106],
      need 26 196 [c 106, c 134, k 0]]
    [natural 26 72, natural 26 113, natural 26 116, natural 26 119, natural 26 122,
      natural 26 125, natural 26 128, natural 26 131, natural 26 134, natural 26 137,
      natural 26 140, natural 26 143, natural 26 146, natural 26 149, natural 26 152,
      natural 26 155, natural 26 158, natural 26 285, natural 26 288]

def majorMember : Member :=
  member 245 27 452 343 [c 65, c 113, c 72]
    [on 27 (c 283), eq 27 288 (c 245)]
    [record 27 5 65 7, record 27 7 75 24, record 27 5 99 7, record 27 5 106 7, record 27 3 116 9,
      record 27 4 170 7, record 27 5 177 7, record 27 4 184 7, record 27 5 191 7,
      record 27 6 198 6, record 27 5 204 7, record 27 5 211 7, record 27 5 218 7,
      record 27 5 225 7, record 27 6 232 6, record 27 5 238 7, record 27 6 245 6,
      record 27 5 251 7, record 27 7 258 24, record 27 6 282 6, record 27 6 288 6,
      record 27 3 300 9, record 27 3 309 9, record 27 5 321 7, record 27 5 328 7,
      need 27 223 (arrays 65 113 177), need 27 222 (header 65 113 125),
      need 27 230 [c 65, c 113, c 335, k 1, c 258, c 288, c 99, c 72, c 75, c 318],
      need 27 175 [k 7, k 0, k 0, k 0, c 218, c 282, c 99, c 106],
      need 27 197 [c 65, c 338, c 321], need 27 46 [c 258, c 321, k 0],
      need 27 226 [c 65, c 113, c 338, c 258, c 297, c 294, c 300, c 309],
      need 27 197 [c 106, c 143, c 328], need 27 197 [c 218, c 143, c 328],
      need 27 232 [c 65, c 113, c 72, c 258, c 288, c 328, c 143, c 297, (k 1 +ₑ c 338), c 294,
        c 116]]
    [natural 27 72, natural 27 113, natural 27 125, natural 27 128, natural 27 131,
      natural 27 134, natural 27 137, natural 27 140, natural 27 143, natural 27 146,
      natural 27 149, natural 27 152, natural 27 155, natural 27 158, natural 27 161,
      natural 27 164, natural 27 167, natural 27 294, natural 27 297, natural 27 318,
      natural 27 335, natural 27 338]

def majorOutside : Member :=
  member 245 28 453 343 [c 75, c 144, c 82]
    [on 28 (c 330), eq 28 141 (c 347), eq 28 364 (k 2), eq 28 321 (k 2)]
    [record 28 5 65 7, record 28 5 75 7, record 28 5 85 7, record 28 7 92 24, record 28 5 116 7,
      record 28 5 123 7, record 28 5 130 7, record 28 5 137 7, record 28 3 147 9,
      record 28 4 201 7, record 28 5 208 7, record 28 4 215 7, record 28 5 222 7,
      record 28 6 229 6, record 28 5 235 7, record 28 5 242 7, record 28 5 249 7,
      record 28 5 256 7, record 28 6 263 6, record 28 5 269 7, record 28 6 276 6,
      record 28 5 282 7, record 28 5 289 7, record 28 7 296 24, record 28 3 320 9,
      record 28 6 329 6, record 28 6 335 6, record 28 5 353 7, record 28 3 363 9,
      record 28 3 375 9, record 28 3 384 9, record 28 3 396 9, need 28 223 (arrays 75 144 208),
      need 28 222 (header 75 144 156),
      need 28 230 [c 75, c 144, c 372, k 1, c 296, c 335, c 123, c 82, c 92, c 344],
      need 28 175 [k 7, k 0, k 0, k 0, c 249, c 329, c 123, c 130], need 28 46 [c 296, c 75, k 0],
      need 28 286 [c 75, c 144, c 296, c 347, c 85], need 28 197 [c 130, c 347, c 137],
      need 28 196 [c 137, c 174, k 0], need 28 182 [c 137, c 75, k 0, k 0, k 0, k 1],
      need 28 241 [c 75, c 144, k 0, c 296, c 72, c 396, c 350, c 393, c 65, c 116],
      need 28 201 [c 396, c 360, c 353, c 363], need 28 174 [c 396, c 335, c 384],
      need 28 203 [c 137, c 384, c 375], need 28 201 [c 375, c 341, c 289, c 320],
      need 28 214 [c 322, c 201, k 2],
      need 28 232 [c 75, c 144, c 82, c 296, c 335, c 137, c 347, c 341, k 0, c 89, c 147]]
    [natural 28 72, natural 28 82, natural 28 144, natural 28 156, natural 28 159, natural 28 162,
      natural 28 165, natural 28 168, natural 28 171, natural 28 174, natural 28 177,
      natural 28 180, natural 28 183, natural 28 186, natural 28 189, natural 28 192,
      natural 28 195, natural 28 198, natural 28 341, natural 28 344, natural 28 347,
      natural 28 350, natural 28 360, natural 28 372, natural 28 393,
      ⟨c 28, ((c 72 *ₑ k (-1)) +ₑ c 339), 405, 406⟩]

def clsctorsNil : Member :=
  member 245 29 454 344 [c 65, c 82, c 72, c 127]
    []
    [record 29 5 65 7, record 29 5 75 7, record 29 3 85 9, record 29 7 94 24, record 29 6 118 6,
      need 29 232 [c 65, c 82, c 72, c 94, c 118, c 75, c 133, c 130, c 124, c 127, c 85]]
    [natural 29 72, natural 29 82, natural 29 124, natural 29 127, natural 29 130, natural 29 133]

def clsctorsMember : Member :=
  member 245 30 455 344 [c 65, c 100, c 72, c 136]
    []
    [record 30 5 65 7, record 30 3 75 9, record 30 3 84 9, record 30 5 93 7, record 30 3 103 9,
      record 30 7 112 24, record 30 6 139 6, record 30 7 157 24,
      need 30 344 [c 65, c 100, c 72, (k 1 +ₑ c 136)],
      need 30 233 [c 65, c 100, c 72, c 136, c 157, c 154],
      need 30 227 [c 65, c 100, c 181, c 136, c 157, c 154, c 75, c 84],
      need 30 232 [c 65, c 100, c 72, c 112, c 139, c 93, c 151, c 148, (k 1 +ₑ c 181), c 145,
        c 103]]
    [natural 30 72, natural 30 100, natural 30 136, natural 30 145, natural 30 148,
      natural 30 151, natural 30 154, natural 30 181]

def clsctorsOutside : Member :=
  member 245 31 456 344 [c 65, c 92, c 72, c 128]
    [eq 31 174 (k 3), eq 31 175 (c 149)]
    [record 31 5 65 7, record 31 5 75 7, record 31 5 82 7, record 31 3 95 9, record 31 7 104 24,
      record 31 6 131 6, record 31 7 149 24, record 31 3 173 9,
      need 31 344 [c 65, c 92, c 72, (k 1 +ₑ c 128)],
      need 31 233 [c 65, c 92, c 72, c 128, c 149, c 146],
      need 31 286 [c 65, c 92, c 104, c 143, c 75], need 31 8 [c 75, c 128, c 173],
      need 31 284 [c 65, c 92, c 104, c 149, k 1, c 89, c 146],
      need 31 232 [c 65, c 92, c 72, c 104, c 131, c 82, c 143, c 140, k 0, c 137, c 95]]
    [natural 31 72, natural 31 89, natural 31 92, natural 31 128, natural 31 137, natural 31 140,
      natural 31 143, natural 31 146]

def pinsMember : Member :=
  member 245 32 457 345 [c 65, c 82, c 72]
    [on 32 (c 124 *ₑ c 136), on 32 ((c 124 *ₑ c 137) -ₑ (k 1 +ₑ (c 136 *ₑ k (-1)))),
      on 32 (c 136)]
    [record 32 5 65 7, record 32 5 75 7, record 32 3 85 9, record 32 7 94 24, record 32 6 118 6,
      need 32 232 [c 65, c 82, c 72, c 94, c 118, c 75, c 133, c 130, c 124, c 127, c 85]]
    [natural 32 72, natural 32 82, natural 32 124, natural 32 127, natural 32 130, natural 32 133]

def pinsOutside : Member :=
  member 245 33 458 345 [c 75, c 99, c 82]
    [eq 33 191 (c 72), eq 33 216 (k 2)]
    [record 33 5 65 7, record 33 5 75 7, record 33 5 85 7, record 33 5 92 7, record 33 3 102 9,
      record 33 4 156 7, record 33 7 163 24, record 33 6 187 6, record 33 5 205 7,
      record 33 3 215 9, record 33 3 227 9, record 33 3 239 9,
      need 33 232 [c 75, c 99, c 82, c 163, c 187, c 92, c 199, c 196, k 0, c 193, c 102],
      need 33 222 (header 75 99 111), need 33 346 [c 75, c 99, c 82, k 0],
      need 33 241 [c 75, c 99, k 0, c 163, c 72, c 239, c 202, c 236, c 65, c 85],
      need 33 201 [c 239, c 212, c 205, c 215], need 33 174 [c 239, c 187, c 227],
      need 33 254 [c 75, c 99, k 1, c 224, c 129, c 227, c 92, k 0]]
    [natural 33 72, natural 33 82, natural 33 99, natural 33 111, natural 33 114, natural 33 117,
      natural 33 120, natural 33 123, natural 33 126, natural 33 129, natural 33 132,
      natural 33 135, natural 33 138, natural 33 141, natural 33 144, natural 33 147,
      natural 33 150, natural 33 153, natural 33 193, natural 33 196, natural 33 199,
      natural 33 202, natural 33 212, natural 33 224, natural 33 236]

def pinsdsNil : Member :=
  member 245 34 459 346 [c 65, c 82, c 72, c 118]
    [eq 34 79 (c 118)]
    [record 34 5 65 7, record 34 5 75 7, record 34 3 85 9, record 34 7 94 24, record 34 6 121 6,
      need 34 232 [c 65, c 82, c 72, c 94, c 121, c 75, c 133, c 130, k 0, c 127, c 85]]
    [natural 34 72, natural 34 82, natural 34 118, natural 34 127, natural 34 130, natural 34 133]

def pinsdsStep : Member :=
  member 245 35 460 346 [c 83, c 100, c 90, c 191]
    []
    [record 35 3 65 9, record 35 3 74 9, record 35 5 83 7, record 35 5 93 7, record 35 3 103 9,
      record 35 4 157 7, record 35 7 167 24, record 35 6 194 6,
      need 35 232 [c 83, c 100, c 90, c 167, c 194, c 93, c 206, c 203, k 0, c 200, c 103],
      need 35 222 (header 83 100 112), need 35 8 [c 93, c 191, c 65],
      need 35 253 [c 83, c 100, k 1, c 164, c 130, c 65, c 74],
      need 35 346 [c 83, c 100, c 90, (k 1 +ₑ c 191)]]
    [natural 35 90, natural 35 100, natural 35 112, natural 35 115, natural 35 118,
      natural 35 121, natural 35 124, natural 35 127, natural 35 130, natural 35 133,
      natural 35 136, natural 35 139, natural 35 142, natural 35 145, natural 35 148,
      natural 35 151, natural 35 154, natural 35 164, natural 35 191, natural 35 200,
      natural 35 203, natural 35 206]

def classesStepNil : Member :=
  member 245 36 461 348 [c 65, c 72, c 87]
    []
    [record 36 5 65 7, record 36 4 120 7, need 36 222 (header 65 72 75)]
    [natural 36 72, natural 36 75, natural 36 78, natural 36 81, natural 36 84, natural 36 87,
      natural 36 90, natural 36 93, natural 36 96, natural 36 99, natural 36 102, natural 36 105,
      natural 36 108, natural 36 111, natural 36 114, natural 36 117]

def classesStepStep : Member :=
  member 245 37 462 348 [c 65, c 75, c 72]
    []
    [record 37 5 65 7, need 37 342 [c 65, c 75, c 72], need 37 343 [c 65, c 75, c 72],
      need 37 345 [c 65, c 75, c 72], need 37 344 [c 65, c 75, c 72, k 0],
      need 37 348 [c 65, c 75, (k 1 +ₑ c 72)]]
    [natural 37 72, natural 37 75]

def classesDone : Member :=
  member 245 38 463 349 [c 65, c 72]
    [eq 38 131 (c 87)]
    [record 38 5 65 7, record 38 4 120 7, record 38 5 127 7, need 38 222 (header 65 72 75),
      need 38 340 [c 65, c 72], need 38 348 [c 65, c 72, k 0],
      need 38 351 [c 65, c 72, c 102, c 127], need 38 350 [c 65, c 72, k 0]]
    [natural 38 72, natural 38 75, natural 38 78, natural 38 81, natural 38 84, natural 38 87,
      natural 38 90, natural 38 93, natural 38 96, natural 38 99, natural 38 102, natural 38 105,
      natural 38 108, natural 38 111, natural 38 114, natural 38 117]

/-- The buses of the family with all their rules. -/
def buses : List (Nat × List Member) :=
  [(334, [crslotsNil, crslotsMotive, crslotsMinor]),
    (335, [crminor]),
    (336, [crihNil, crihHit, crihSkipHead, crihSkipMotiveMiss, crihSkipMotiveLow,
      crihSkipNoargs, crihSkipLasthead, crihSkipBelow]),
    (337, [findnMissEnd, findnHit, findnStep]),
    (338, [reccls]),
    (339, [crrecallNil, crrecallStep]),
    (340, [cread]),
    (341, [npcMember, npcInd, npcOtherKind]),
    (342, [key]),
    (343, [majorMember, majorOutside]),
    (344, [clsctorsNil, clsctorsMember, clsctorsOutside]),
    (345, [pinsMember, pinsOutside]),
    (346, [pinsdsNil, pinsdsStep]),
    (347, [memscanNil, memscanHit, memscanMiss]),
    (348, [classesStepNil, classesStepStep]),
    (349, [classesDone]),
    (350, [memscanallNil, memscanallStep]),
    (351, [motposNil, motposMotive, motposMinor])]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, rows) => Judgment.Normal.checkBus key bus rows

theorem checkedBus {key : OracleCircuit} (checked : checkInventory key = true)
    {bus : Nat} {rows : List Member} (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked _ listed

end VLean.K.Nested.Classes
