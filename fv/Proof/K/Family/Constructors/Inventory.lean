import Proof.K.Judgment.Normal.Routing

/-! The providers of the direct constructor rules
(`crates/vlean-circuit/src/rule/inductive.rs`, `direct_start`, `direct_step`,
`direct_admission`, `ctor_field` and `recursor_check`, and the two prefix
helpers of `crates/vlean-circuit/src/rule.rs`) in the generated candidate
circuit. They are members of AIRs 213 (`group-admission`), 214
(`group-direct`) and 220. Each member lists the polynomials, requests and
range-checked values of its rule, except the digest and commitment requests,
the witnesses of the public address checks and the buses that publish the
admitted declaration. -/

set_option autoImplicit false
namespace VLean.K.Family.Constructors
open Swirl
open LevelNorm (Member on eq need natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local notation "p" => Swirl.Expr.param
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The request of member `sel` for the record of `id`, with its fields from `start`. -/
def fieldsAt (bus width sel id start : Nat) : Interaction :=
  need sel bus (c id :: (List.range' start width).map c)

/-- An expression, level, array, level array or slot record. -/
abbrev node := fieldsAt 3 8
abbrev level := fieldsAt 4 6
abbrev list := fieldsAt 5 6
abbrev levels := fieldsAt 6 5
abbrev slot := fieldsAt 7 23

/-- The name at column `x` differs from the name at column `y`. The product of
the equality bits of the eight components, accumulated from column `bits + 2`,
is zero. Column `aux` holds the comparisons after the first. -/
def apart (sel x y bits aux : Nat) : List Swirl.Expr :=
  [on sel ((c x *ₑ k (-1) +ₑ c y) *ₑ c (bits+1) -ₑ (k 1 +ₑ (c bits *ₑ k (-1)))),
    eq sel bits (c (bits+2)), on sel (c (bits+23))] ++
  (List.range 7).flatMap fun i =>
    [on sel ((c (x+1+i) *ₑ k (-1) +ₑ c (y+1+i)) *ₑ c (bits+4+3*i) -ₑ c (aux+1+2*i)),
      (c sel *ₑ c (bits+2+3*i)) *ₑ (c (aux+1+2*i) -ₑ (k 1 +ₑ (c (bits+3+3*i) *ₑ k (-1)))),
      on sel (c (bits+2+3*i) *ₑ c (bits+3+3*i) -ₑ c (bits+5+3*i))]

/-- `direct-nullary`. Constructor slot 13, entry 14, rule body 15, ordinal `c 170 - 1`, minor premise 186. -/
def nullary : Member where
  air := 214
  selector := 0
  mult := 548
  bus := 51
  message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 234, c 16, c 17, c 187, c 217, c 259, c 260, c 261,
    c 262, c 263, c 264, c 265, c 266, c 301, c 302, c 303, c 304, c 305, c 306, c 307, c 308]
  zeros := [eq 0 72 (k 5), eq 0 73 (c 50), eq 0 143 (k 3), eq 0 144 (c 4), eq 0 151 (k 3), eq 0 152 (c 13),
    eq 0 153 (c 145), eq 0 159 (k 3), eq 0 160 (c 4), eq 0 161 (c 7), eq 0 167 (k 1), eq 0 168 (c 9),
    eq 0 169 (c 14), eq 0 173 (k 1), eq 0 174 (c 10), eq 0 175 (c 15),
    on 0 (k (-1) +ₑ c 170 -ₑ (k (-1) +ₑ c 176)), eq 0 185 (k 6), eq 0 193 (k 4), on 0 (c 201),
    eq 0 202 (k (-1) +ₑ c 170), eq 0 195 (c 14), on 0 (c 209), eq 0 210 (c 170 *ₑ k (-1) +ₑ c 182),
    on 0 (c 217 *ₑ (k (-1) +ₑ c 217)), eq 0 78 (c 21),
    on 0 (c 76)] ++ apart 0 56 79 95 575 ++ apart 0 33 79 119 589
  reads := [slot 0 5 26, slot 0 4 49, slot 0 13 72, node 0 12 143, node 0 14 151, node 0 74 159,
    list 0 16 167, list 0 17 173, need 0 8 [c 6, k (-1) +ₑ c 170, c 14], list 0 6 179, need 0 53 [c 4,
    k (-1) +ₑ c 170, c 13, c 79, c 80, c 81, c 82, c 83, c 84, c 85, c 86], node 0 18 185, node 0 186 193,
    node 0 194 201, need 0 49 [c 28, c 15, k 1 +ₑ c 182, c 19], node 0 19 209, need 0 51 [c 4, c 5, c 6,
    c 7, c 8, c 12, c 11, c 234, c 9, c 10, c 18, c 217, c 218, c 219, c 220, c 221, c 222, c 223, c 224,
    c 225, c 226, c 227, c 228, c 229, c 230, c 231, c 232, c 233], need 0 52 [c 4, c 5, c 6, c 7, c 8,
    c 12, c 11, c 21, c 20, c 267, c 268, c 269, c 270, c 271, c 272, c 273, c 274], need 0 151 [c 8, c 14,
    c 15, c 182, k 0, c 21]]
  splits := [natural 0 21, ⟨c 0, k (-1) +ₑ c 21, 24, 25⟩]

/-- `direct-unary`. Constructor slot 13, entry 14, rule body 15, ordinal `c 178 - 1`, minor premise 194. -/
def unary : Member where
  air := 214
  selector := 1
  mult := 557
  bus := 51
  message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 330, c 16, c 17, c 195, k 1, c 371, c 372, c 373,
    c 374, c 375, c 376, c 377, c 378, c 413, c 414, c 415, c 416, c 417, c 418, c 419, c 420]
  zeros := [eq 1 72 (k 5), eq 1 73 (c 50), eq 1 143 (k 3), eq 1 144 (c 4), eq 1 151 (k 3), eq 1 152 (c 13),
    eq 1 153 (c 145), eq 1 159 (k 6), eq 1 160 (c 161), eq 1 167 (k 3), eq 1 168 (c 4), eq 1 169 (c 7),
    eq 1 175 (k 1), eq 1 176 (c 9), eq 1 177 (c 14), eq 1 181 (k 1), eq 1 182 (c 10), eq 1 183 (c 15),
    on 1 (k (-1) +ₑ c 178 -ₑ (k (-1) +ₑ c 184)), eq 1 193 (k 6), eq 1 201 (k 6), eq 1 202 (c 12),
    eq 1 209 (k 6), eq 1 217 (k 4), on 1 (c 225), eq 1 226 (c 178), on 1 (c 233), on 1 (c 234),
    eq 1 241 (k 4), on 1 (c 249), eq 1 250 (k 1 +ₑ c 178), eq 1 257 (k 4), eq 1 258 (c 14), on 1 (c 265),
    eq 1 266 (k 1), eq 1 273 (k 5), eq 1 274 (c 12), eq 1 281 (k 4), eq 1 289 (k 4), on 1 (c 297),
    eq 1 298 (k 1 +ₑ (c 178 *ₑ k (-1)) +ₑ c 190), on 1 (c 305), on 1 (c 306),
    on 1 (c 313 *ₑ (k (-1) +ₑ c 313)), eq 1 78 (c 21),
    on 1 (c 76)] ++ apart 1 56 79 95 575 ++ apart 1 33 79 119 589
  reads := [slot 1 5 26, slot 1 4 49, slot 1 13 72, node 1 12 143, node 1 14 151, node 1 74 159,
    node 1 161 167, list 1 16 175, list 1 17 181, need 1 8 [c 6, k (-1) +ₑ c 178, c 14], list 1 6 187,
    need 1 53 [c 4, k (-1) +ₑ c 178, c 13, c 79, c 80, c 81, c 82, c 83, c 84, c 85, c 86], node 1 18 193,
    node 1 194 201, node 1 203 209, node 1 210 217, node 1 218 225, node 1 219 233, node 1 211 241,
    node 1 242 249, node 1 243 257, node 1 259 265, need 1 49 [c 28, c 15, k 1 +ₑ c 190, c 19],
    node 1 19 273, node 1 275 281, need 1 50 [c 283, c 8, k 0, k 2 +ₑ c 190], node 1 282 289,
    node 1 290 297, node 1 291 305, need 1 51 [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 330, c 9, c 10, c 18,
    c 313, c 314, c 315, c 316, c 317, c 318, c 319, c 320, c 321, c 322, c 323, c 324, c 325, c 326,
    c 327, c 328, c 329], need 1 52 [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 21, c 20, c 379, c 380, c 381,
    c 382, c 383, c 384, c 385, c 386], need 1 151 [c 8, c 14, c 15, c 190, k 1, c 21]]
  splits := [natural 1 21, ⟨c 1, k (-1) +ₑ c 21, 24, 25⟩]

/-- `direct-field`. Constructor slot 13, entry 14, rule body 15, field type 161 and its shift 21, ordinal
`c 184 - 1`, minor premise 200. -/
def field : Member where
  air := 214
  selector := 2
  mult := 566
  bus := 51
  message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c 296, c 16, c 17, c 201, c 279, c 345, c 346, c 347,
    c 348, c 349, c 350, c 351, c 352, c 387, c 388, c 389, c 390, c 391, c 392, c 393, c 394]
  zeros := [eq 2 73 (k 5), eq 2 74 (c 51), eq 2 144 (k 3), eq 2 145 (c 4), eq 2 152 (k 3), eq 2 153 (c 13),
    eq 2 154 (c 146), eq 2 160 (k 6), eq 2 168 (k 3), eq 2 169 (c 4), eq 2 170 (c 7), eq 2 181 (k 1),
    eq 2 182 (c 9), eq 2 183 (c 14), eq 2 187 (k 1), eq 2 188 (c 10), eq 2 189 (c 15),
    on 2 (k (-1) +ₑ c 184 -ₑ (k (-1) +ₑ c 190)), eq 2 199 (k 6), eq 2 207 (k 6), eq 2 208 (c 21),
    eq 2 215 (k 4), on 2 (c 223), eq 2 224 (c 184), eq 2 231 (k 4), eq 2 232 (c 14), on 2 (c 239),
    on 2 (c 240), eq 2 247 (k 5), eq 2 248 (c 21), eq 2 255 (k 4), on 2 (c 263),
    eq 2 264 (k 1 +ₑ (c 184 *ₑ k (-1)) +ₑ c 196), on 2 (c 271), on 2 (c 272),
    on 2 (c 279 *ₑ (k (-1) +ₑ c 279)), on 2 (c 11), eq 2 79 (c 22),
    on 2 (c 77)] ++ apart 2 57 80 96 575 ++ apart 2 34 80 120 589
  reads := [slot 2 5 27, slot 2 4 50, slot 2 13 73, node 2 12 144, node 2 14 152, node 2 75 160,
    node 2 162 168, need 2 54 [c 4, c 13, c 161, c 176], need 2 12 [c 161, c 146, c 21], list 2 16 181,
    list 2 17 187, need 2 8 [c 6, k (-1) +ₑ c 184, c 14], list 2 6 193, need 2 53 [c 4, k (-1) +ₑ c 184,
    c 13, c 80, c 81, c 82, c 83, c 84, c 85, c 86, c 87], node 2 18 199, node 2 200 207, node 2 209 215,
    node 2 216 223, node 2 217 231, node 2 233 239, need 2 49 [c 29, c 15, k 1 +ₑ c 196, c 19],
    node 2 19 247, node 2 249 255, node 2 256 263, node 2 257 271, need 2 51 [c 4, c 5, c 6, c 7, c 8,
    c 12, c 11, c 296, c 9, c 10, c 18, c 279, c 280, c 281, c 282, c 283, c 284, c 285, c 286, c 287,
    c 288, c 289, c 290, c 291, c 292, c 293, c 294, c 295], need 2 52 [c 4, c 5, c 6, c 7, c 8, c 12,
    c 11, c 22, c 20, c 353, c 354, c 355, c 356, c 357, c 358, c 359, c 360], need 2 151 [c 8, c 14, c 15,
    c 196, k 1, c 22]]
  splits := [natural 2 22, ⟨c 2, k (-1) +ₑ c 22, 25, 26⟩, ⟨c 2, k (-1) +ₑ c 22 +ₑ (c 176 *ₑ k (-1)), 177,
    178⟩, ⟨c 2, k (-1) +ₑ c 20 +ₑ (c 176 *ₑ k (-1)), 179, 180⟩]

/-- `direct-start`. The empty prefix. The cursor 76 is the recursor type after its motive. -/
def start : Member where
  air := 213
  selector := 5
  mult := 481
  bus := 51
  message := [c 8, c 9, c 10, c 11, c 12, c 83, c 15, c 104, c 13, c 14, c 76, k 0, c 121, c 122, c 123,
    c 124, c 125, c 126, c 127, c 128, c 153, c 154, c 155, c 156, c 157, c 158, c 159, c 160]
  zeros := [on 5 (c 16), on 5 (c 22), eq 5 74 (k 6), eq 5 82 (k 6)]
  reads := [list 5 13 16, list 5 14 22, slot 5 8 28, slot 5 9 51, node 5 53 74, node 5 75 82,
    list 5 10 98]
  splits := []

/-- The compression that appends `rec` to the name at column 16. Its header is
at parameter 192 and its result at column `out`. The message carries the
result with the first operand subtracted, from the negated copies of the
header at parameter 193. -/
def appendRec (sel out : Nat) : Interaction :=
  need sel 2 ((List.range 8).map (fun i => .param (192+2*i)) ++ (List.range' 16 8).map c ++
    (List.range 8).map (fun i => .param (193+2*i) +ₑ c (out+i)))

/-- The name of the recursor, at column 56, is the result at column `out`. -/
def recName (sel out : Nat) : List Swirl.Expr :=
  (List.range 8).map fun i => eq sel (56+i) (c (out+i))

/-- `adm-direct`. The header of a direct block with a `Type` valued former. -/
def admDirect : Member where
  air := 213
  selector := 1
  mult := 459
  bus := 52
  message := [c 8, c 48, c 32, c 42, c 72, c 121, k 0, c 97, c 39, c 238, c 239, c 240, c 241, c 242,
    c 243, c 244, c 245]
  zeros := [eq 1 36 (c 94), eq 1 9 (k 4), eq 1 49 (k 6), eq 1 50 (k 1 +ₑ c 10), eq 1 104 (k 2),
    eq 1 112 (k 6), eq 1 120 (k 6), eq 1 128 (k 3), eq 1 129 (c 8), eq 1 139 (c 10), eq 1 141 (k 2),
    eq 1 149 (k 1), on 1 (c 150), eq 1 82 (k 2), eq 1 46 (c 10), eq 1 73 (k 3), eq 1 74 (c 48),
    eq 1 169 (c 50), eq 1 172 (k 6), eq 1 173 (c 121), eq 1 180 (k 4), on 1 (c 188),
    eq 1 189 (k 1 +ₑ c 36), on 1 (c 196), on 1 (c 197), on 1 (c 204 *ₑ (k (-1) +ₑ c 204)), eq 1 15 (c 97),
    on 1 (c 13), eq 1 55 (c 97), on 1 (c 53)] ++ recName 1 155
  reads := [appendRec 1 155, slot 1 8 9, list 1 32 33, levels 1 42 43, slot 1 48 49, node 1 72 73, node 1 81 82,
    list 1 90 91, need 1 59 [k 1, c 32, c 39, c 97], node 1 11 104, node 1 51 112, node 1 113 120,
    node 1 121 128, levels 1 130 136, need 1 48 [c 130, k 1], node 1 122 141, level 1 142 149,
    need 1 18 [c 51, c 81, c 163], need 1 17 [c 105], need 1 48 [c 42, k 0], levels 1 75 166,
    need 1 48 [c 75, k 0], node 1 171 172, node 1 174 180, node 1 181 188, node 1 182 196, need 1 51 [c 8,
    c 48, c 32, c 42, c 72, c 121, k 0, k 0, c 32, c 90, c 171, c 204, c 205, c 206, c 207, c 208, c 209,
    c 210, c 211, c 212, c 213, c 214, c 215, c 216, c 217, c 218, c 219, c 220]]
  splits := [natural 1 39, natural 1 97, ⟨c 1, k (-1) +ₑ c 97, 100, 101⟩, ⟨c 1, k (-1) +ₑ c 36, 102, 103⟩,
    ⟨c 1, k (-1) +ₑ c 97 +ₑ (c 163 *ₑ k (-1)), 164, 165⟩]

/-- `adm-direct-prop`. The header of a direct block with a `Prop` valued former. -/
def admProp : Member where
  air := 213
  selector := 2
  mult := 475
  bus := 52
  message := [c 8, c 48, c 32, c 42, c 72, c 123, k 1, c 97, c 39, c 241, c 242, c 243, c 244, c 245,
    c 246, c 247, c 248]
  zeros := [eq 2 36 (c 94), on 2 ((k (-1) +ₑ c 36) *ₑ c 104),
    on 2 ((k (-1) +ₑ c 36) *ₑ c 105 -ₑ (k 1 +ₑ (c 104 *ₑ k (-1)))), eq 2 9 (k 4), eq 2 49 (k 6),
    eq 2 50 (c 10 +ₑ c 104), eq 2 106 (k 2), eq 2 114 (k 6), eq 2 122 (k 6), eq 2 130 (k 3),
    eq 2 131 (c 8), eq 2 141 (c 10), eq 2 143 (k 2), eq 2 151 (c 104), on 2 (c 152), eq 2 82 (k 2),
    eq 2 46 (c 10), eq 2 73 (k 3), eq 2 74 (c 48), eq 2 171 (c 50), eq 2 174 (k 6), eq 2 175 (c 123),
    eq 2 182 (k 4), on 2 (c 190), eq 2 191 (k 1 +ₑ c 36), on 2 (c 198), on 2 (c 199),
    on 2 (c 206 *ₑ (k (-1) +ₑ c 206)), on 2 (c 104 *ₑ (k 1 +ₑ (c 206 *ₑ k (-1))) -ₑ c 207), eq 2 15 (c 97),
    on 2 (c 13), eq 2 55 (c 97), on 2 (c 53)] ++ recName 2 157
  reads := [appendRec 2 157, slot 2 8 9, list 2 32 33, levels 2 42 43, slot 2 48 49, node 2 72 73, node 2 81 82,
    list 2 90 91, need 2 59 [k 1, c 32, c 39, c 97], node 2 11 106, node 2 51 114, node 2 115 122,
    node 2 123 130, levels 2 132 138, need 2 48 [c 132, c 104], node 2 124 143, level 2 144 151,
    need 2 18 [c 51, c 81, c 165], need 2 16 [c 107], need 2 48 [c 42, k 0], levels 2 75 168,
    need 2 48 [c 75, k 0], node 2 173 174, node 2 176 182, node 2 183 190, node 2 184 198, need 2 51 [c 8,
    c 48, c 32, c 42, c 72, c 123, k 1, c 207, c 32, c 90, c 173, c 206, c 208, c 209, c 210, c 211, c 212,
    c 213, c 214, c 215, c 216, c 217, c 218, c 219, c 220, c 221, c 222, c 223]]
  splits := [natural 2 39, natural 2 97, ⟨c 2, k (-1) +ₑ c 97, 100, 101⟩, ⟨c 2, k (-1) +ₑ c 36, 102, 103⟩,
    ⟨c 2, k (-1) +ₑ c 97 +ₑ (c 165 *ₑ k (-1)), 166, 167⟩]

/-- `ctor-field`. Field type 4, its type 13, sort 77 and rank 109. The rule compares 13 with `Sort 77`
and asks for a reduction only when they differ. -/
def ctorField : Member where
  air := 214
  selector := 3
  mult := 574
  bus := 54
  message := [c 29, c 53, c 4, c 109]
  zeros := [eq 3 30 (k 4), eq 3 114 (k 2), eq 3 115 (c 84), on 3 (c 9), on 3 (c 10), eq 3 126 (p 352),
    eq 3 127 (p 354), eq 3 128 (p 356), eq 3 129 (p 358), eq 3 130 (p 360), eq 3 131 (p 362),
    eq 3 132 (p 364), eq 3 133 (p 366), eq 3 92 (k 3), eq 3 93 (c 29), eq 3 23 (k 1), eq 3 25 (c 91),
    eq 3 26 (k 1), eq 3 101 (k 2), eq 3 102 (c 77), on 3 ((c 13 +ₑ (c 100 *ₑ k (-1))) *ₑ c 137),
    on 3 ((c 13 +ₑ (c 100 *ₑ k (-1))) *ₑ c 138 -ₑ (k 1 +ₑ (c 137 *ₑ k (-1)))),
    on 3 (k 1 +ₑ (c 137 *ₑ k (-1)) -ₑ c 139),
    on 3 (c 139 *ₑ (k (-1) +ₑ c 139))]
  reads := [node 3 4 5, node 3 13 14, list 3 22 23, slot 3 29 30, slot 3 53 54, level 3 77 78,
    level 3 84 85, node 3 91 92, node 3 100 101, node 3 32 114, need 3 17 [c 84], need 3 47 [c 4, c 22,
    k 0], need 3 18 [c 4, c 13, c 134], ⟨20, [c 13, c 100, c 140], c 3 *ₑ c 139, 1⟩, need 3 22 [c 77, k 0,
    c 84, k 0, c 143], need 3 79 [c 4, c 4]]
  splits := [natural 3 109, ⟨c 3, k (-1) +ₑ c 109, 112, 113⟩, ⟨c 3, c 11 *ₑ k (-1) +ₑ c 31, 122, 123⟩,
    ⟨c 3, k (-1) +ₑ c 109 +ₑ (c 134 *ₑ k (-1)), 135, 136⟩, ⟨c 3, k (-1) +ₑ c 109 +ₑ (c 143 *ₑ k (-1)), 144, 145⟩,
    ⟨c 3 *ₑ c 139, k (-1) +ₑ c 109 +ₑ (c 140 *ₑ k (-1)), 141, 142⟩]

/-- `recursor-rule`. The two inferences and the comparison of a recursor equation. -/
def ruleCheck : Member where
  air := 213
  selector := 6
  mult := 482
  bus := 150
  message := [c 74, c 67, c 42, c 58, c 26, c 108, c 135]
  zeros := [eq 6 75 (k 3), eq 6 50 (k 4), eq 6 51 (c 17), eq 6 52 (c 58),
    on 6 ((c 8 +ₑ (c 33 *ₑ k (-1))) *ₑ c 146),
    on 6 ((c 8 +ₑ (c 33 *ₑ k (-1))) *ₑ c 147 -ₑ (k 1 +ₑ (c 146 *ₑ k (-1)))),
    on 6 (k 1 +ₑ (c 146 *ₑ k (-1)) -ₑ c 148),
    on 6 (c 148 *ₑ (k (-1) +ₑ c 148))]
  reads := [node 6 8 9, node 6 17 18, list 6 26 27, node 6 33 34, list 6 42 43, node 6 49 50, node 6 58 59,
    list 6 67 68, node 6 74 75, node 6 83 84, node 6 92 93, list 6 101 102, node 6 108 109, node 6 117 118,
    node 6 126 127, need 6 61 [c 74, c 67, c 83], need 6 61 [c 83, c 42, c 17], need 6 109 [c 108, c 77,
    c 117], need 6 106 [c 117, c 30, c 126], need 6 108 [c 26, c 101], need 6 10 [c 126, c 101, k 0, c 92],
    need 6 19 [c 49, c 33, c 140], need 6 19 [c 92, c 8, c 143], ⟨21, [c 8, c 33, k 0, c 149],
    c 6 *ₑ c 148, 1⟩]
  splits := [natural 6 135, ⟨c 6, k (-1) +ₑ c 135, 138, 139⟩, ⟨c 6, k (-1) +ₑ c 135 +ₑ (c 140 *ₑ k (-1)),
    141, 142⟩, ⟨c 6, k (-1) +ₑ c 135 +ₑ (c 143 *ₑ k (-1)), 144, 145⟩,
    ⟨c 6 *ₑ c 148, k (-1) +ₑ c 135 +ₑ (c 149 *ₑ k (-1)), 150, 151⟩]

/-- `recursor-direct-rule`. The opened prefix 53 and fields 27 of one equation. -/
def directRule : Member where
  air := 213
  selector := 7
  mult := 483
  bus := 151
  message := [c 60, c 18, c 69, c 15, c 50, c 87]
  zeros := [on 7 (c 35), eq 7 57 (k 1 +ₑ c 15), eq 7 31 (c 50)]
  reads := [list 7 8 9, node 7 18 19, list 7 27 28, list 7 34 35, node 7 41 42, list 7 53 54, node 7 60 61,
    node 7 69 70, node 7 78 79, need 7 60 [c 53, c 27, c 8], need 7 64 [c 8, k 0], need 7 63 [c 78, c 8,
    c 69], need 7 61 [c 18, c 27, c 41], need 7 150 [c 60, c 53, c 34, c 41, c 8, c 69, c 87]]
  splits := [natural 7 15, natural 7 50, natural 7 87, ⟨c 7, k (-1) +ₑ c 87, 90, 91⟩]

/-- `lam-prefix-nil`. -/
def prefixNil : Member where
  air := 220
  selector := 4
  mult := 100
  bus := 49
  message := [c 21, c 12, k 0, c 12]
  zeros := []
  reads := [node 4 12 13, node 4 21 22]
  splits := []

/-- `lam-prefix-step`. -/
def prefixStep : Member where
  air := 220
  selector := 5
  mult := 101
  bus := 49
  message := [c 33, c 12, c 30, c 51]
  zeros := [eq 5 34 (k 6), eq 5 36 (c 42), eq 5 13 (k 5), eq 5 14 (c 35), eq 5 15 (c 21)]
  reads := [node 5 12 13, node 5 21 22, node 5 33 34, node 5 42 43, node 5 51 52, need 5 49 [c 42, c 21,
    k (-1) +ₑ c 30, c 51]]
  splits := [natural 5 30, ⟨c 5, k (-1) +ₑ c 30, 60, 61⟩]

/-- `bvar-app-nil`. -/
def bvarNil : Member where
  air := 220
  selector := 6
  mult := 102
  bus := 50
  message := [c 12, c 12, c 21, k 0]
  zeros := []
  reads := [node 6 12 13]
  splits := [natural 6 21]

/-- `bvar-app-snoc`. -/
def bvarSnoc : Member where
  air := 220
  selector := 7
  mult := 103
  bus := 50
  message := [c 12, c 30, c 39, c 42]
  zeros := [eq 7 13 (k 4), eq 7 14 (c 21), on 7 (c 45), eq 7 46 (c 39)]
  reads := [node 7 12 13, node 7 21 22, node 7 30 31, node 7 15 45, need 7 50 [c 21, c 30, k 1 +ₑ c 39,
    k (-1) +ₑ c 42]]
  splits := [natural 7 39, natural 7 42, ⟨c 7, k (-1) +ₑ c 42, 53, 54⟩]

/-- The providers of the buses `LamPrefix`, `BvarApp`, `DirectPrefix`, `DirectBlock`,
`CtorField`, `RecursorRuleCheck` and `DirectRuleCheck`. -/
def prefixMembers : List Member := [prefixNil, prefixStep]
def bvarMembers : List Member := [bvarNil, bvarSnoc]
def loopMembers : List Member := [nullary, unary, field, start]
def blockMembers : List Member := [admDirect, admProp]

def buses : List (Nat × List Member) :=
  [(49, prefixMembers), (50, bvarMembers), (51, loopMembers), (52, blockMembers), (54, [ctorField]),
    (150, [ruleCheck]), (151, [directRule])]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun (bus, members) => Judgment.Normal.checkBus key bus members

theorem bus_of_inventory {key : OracleCircuit} (checked : checkInventory key = true) {bus : Nat}
    {members : List Member} (listed : (bus, members) ∈ buses) :
    Judgment.Normal.checkBus key bus members = true :=
  List.all_eq_true.mp checked _ listed

end VLean.K.Family.Constructors
