import Proof.K.Nested.Tables

/-! Provider layouts of `rule/nested_public/generator.rs`, 42 rules on the 22
buses 352 to 373. The selectors and columns are those of the checked candidate
circuit: a rule's fields lie in alphabetical order, an expression record on
nine columns, an expression array on seven, a slot on 24, a natural and its
limbs on three, a level on seven and a level array on six, and the difference
witnesses follow. A member lists the store records whose fields the rule
constrains. `checkInventory` compares every provider with the decoded circuit
and requires that each bus has no other provider. -/

set_option autoImplicit false
namespace VLean.K.Nested.Generator
open Swirl
open LevelNorm (Member Split on eq need natural)
open Apps (exprRecord arrayRecord)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- `np-generator-scan-nil`: block 27, c 34, ctor 37, first 61. -/
def scanNil : Member where
  air := 254
  selector := 9
  mult := 139
  bus := 352
  message := [c 27, c 61, c 34, c 37, k 0, k 0, k 0]
  zeros := []
  reads := []
  splits := [natural 9 34, natural 9 61]

/-- `np-generator-scan-hit`: at 27, block 30, c 37, ctor 40, ds 64, first 71, hits 74, ind 77,
  lvls 101, n_ihs 107, s 110. -/
def scanHit : Member where
  air := 254
  selector := 10
  mult := 140
  bus := 352
  message := [c 30, c 71, c 37, c 40, k 1 +ₑ c 110, k 1 +ₑ c 74, c 110]
  zeros := []
  reads := [need 10 352 [c 30, c 71, c 37, c 40, c 110, c 74, c 27], need 10 230 [c 30, c 71, c 110, k 0,
    c 77, c 101, c 64, c 37, c 40, c 107]]
  splits := [natural 10 27, natural 10 37, natural 10 71, natural 10 74, natural 10 107, natural 10 110]

/-- `np-generator-scan-miss-cls`: at 7, block 10, c 17, cls 20, ctor 23, ds 47, first 54, hits
  57, ind 60, lvls 84, n_ihs 90, s 93, sctor 96. -/
def scanMissCls : Member where
  air := 251
  selector := 5
  mult := 127
  bus := 352
  message := [c 10, c 54, c 17, c 23, k 1 +ₑ c 93, c 57, c 7]
  zeros := [on 5 ((c 17 *ₑ k (-1) +ₑ c 20) *ₑ c 120),
    on 5 ((c 17 *ₑ k (-1) +ₑ c 20) *ₑ c 121 -ₑ (k 1 +ₑ c 120 *ₑ k (-1))), on 5 (c 120)]
  reads := [need 5 352 [c 10, c 54, c 17, c 23, c 93, c 57, c 7], need 5 230 [c 10, c 54, c 93, k 0,
    c 60, c 84, c 47, c 20, c 96, c 90]]
  splits := [natural 5 7, natural 5 17, natural 5 20, natural 5 54, natural 5 57, natural 5 90,
    natural 5 93]

/-- `np-generator-scan-miss-ctor`: at 22, block 25, c 32, ctor 35, ds 59, first 66, hits 69, ind
  72, lvls 96, n_ihs 102, s 105, sctor 108. -/
def scanMissCtor : Member where
  air := 253
  selector := 17
  mult := 200
  bus := 352
  message := [c 25, c 66, c 32, c 35, k 1 +ₑ c 105, c 69, c 22]
  zeros := [on 17 ((c 35 *ₑ k (-1) +ₑ c 108) *ₑ c 132),
    on 17 ((c 35 *ₑ k (-1) +ₑ c 108) *ₑ c 133 -ₑ (k 1 +ₑ c 132 *ₑ k (-1))), on 17 (c 132)]
  reads := [need 17 352 [c 25, c 66, c 32, c 35, c 105, c 69, c 22], need 17 230 [c 25, c 66, c 105, k 0,
    c 72, c 96, c 59, c 32, c 108, c 102]]
  splits := [natural 17 22, natural 17 32, natural 17 66, natural 17 69, natural 17 102, natural 17 105]

/-- `np-generator-scan-motive`: at 17, block 20, c 27, cls 30, ctor 33, ds 57, first 64, hits
  67, ind 70, lvls 94, n_ihs 100, s 103, sctor 106. -/
def scanMotive : Member where
  air := 252
  selector := 15
  mult := 187
  bus := 352
  message := [c 20, c 64, c 27, c 33, k 1 +ₑ c 103, c 67, c 17]
  zeros := []
  reads := [need 15 352 [c 20, c 64, c 27, c 33, c 103, c 67, c 17], need 15 230 [c 20, c 64, c 103, k 1,
    c 70, c 94, c 57, c 30, c 106, c 100]]
  splits := [natural 15 17, natural 15 27, natural 15 30, natural 15 64, natural 15 67, natural 15 100,
    natural 15 103]

/-- `np-generator-minorslot`: block 65, c 72, ctor 75, first 99, s 154. -/
def minorslot : Member where
  air := 245
  selector := 39
  mult := 464
  bus := 353
  message := [c 65, c 99, c 72, c 75, c 154]
  zeros := []
  reads := [need 39 222 [c 65, c 99, c 138, c 135, c 120, c 108, c 105, c 123, c 111, c 129, c 114,
    c 117, c 126, c 132, c 141, c 147, c 102, c 144], need 39 352 [c 65, c 99, c 72, c 75, c 129,
    k 1, c 154]]
  splits := [natural 39 72, natural 39 99, natural 39 154]

/-- `np-generator-ihscan-nil`: block 27, cls 34, ds 37, first 44, i 47, ind 50, lvls 74, n_ihs
  80, s 83, sctor 86. -/
def ihscanNil : Member where
  air := 254
  selector := 11
  mult := 141
  bus := 354
  message := [c 27, c 44, c 83, c 47, c 80, k 0, k 0]
  zeros := []
  reads := [need 11 230 [c 27, c 44, c 83, k 0, c 50, c 74, c 37, c 34, c 86, c 80]]
  splits := [natural 11 34, natural 11 44, natural 11 47, natural 11 80, natural 11 83]

/-- `np-generator-ihscan-hit`: block 65, cls 72, field 75, first 78, hits 81, i 84, l 87, s 90,
  t 93. -/
def ihscanHit : Member where
  air := 245
  selector := 40
  mult := 465
  bus := 354
  message := [c 65, c 78, c 90, c 84, c 87, k 1 +ₑ c 81, c 72]
  zeros := [eq 40 75 (c 84)]
  reads := [need 40 231 [c 65, c 78, c 90, c 87, c 75, c 72], need 40 354 [c 65, c 78, c 90, c 84,
    k 1 +ₑ c 87, c 81, c 93]]
  splits := [natural 40 72, natural 40 75, natural 40 78, natural 40 81, natural 40 84, natural 40 87,
    natural 40 90, natural 40 93]

/-- `np-generator-ihscan-miss`: block 27, cls 34, field 37, first 40, hits 43, i 46, l 49, s 52,
  t 55. -/
def ihscanMiss : Member where
  air := 254
  selector := 12
  mult := 142
  bus := 354
  message := [c 27, c 40, c 52, c 46, c 49, c 43, c 55]
  zeros := [on 12 ((c 37 +ₑ c 46 *ₑ k (-1)) *ₑ c 58),
    on 12 ((c 37 +ₑ c 46 *ₑ k (-1)) *ₑ c 59 -ₑ (k 1 +ₑ c 58 *ₑ k (-1))), on 12 (c 58)]
  reads := [need 12 231 [c 27, c 40, c 52, c 49, c 37, c 34], need 12 354 [c 27, c 40, c 52, c 46,
    k 1 +ₑ c 49, c 43, c 55]]
  splits := [natural 12 34, natural 12 37, natural 12 40, natural 12 43, natural 12 46, natural 12 49,
    natural 12 52, natural 12 55]

/-- `np-generator-fields-nil`: block 65, c 72, first 75, fvs 78, gs 85, gslot 88, gty_d 112,
  gty_n 121, i 130, j 133, n_f 136, s 139. -/
def fieldsNil : Member where
  air := 245
  selector := 41
  mult := 466
  bus := 355
  message := [c 65, c 75, c 72, c 133, c 139, c 78, c 130]
  zeros := []
  reads := [arrayRecord 41 78, need 41 234 [c 65, c 75, c 72, c 133, c 88, c 136, c 112, c 121, c 85]]
  splits := [natural 41 72, natural 41 75, natural 41 85, natural 41 130, natural 41 133, natural 41 136,
    natural 41 139, ⟨c 41, c 82 *ₑ k (-1) +ₑ c 130, 142, 143⟩, ⟨c 41, c 130 +ₑ c 136 *ₑ k (-1),
    144, 145⟩]

/-- `np-generator-fields-ord`: block 65, c 72, f 75, fidx 84, first 87, fvs 90, i 97, j 100, kt
  103, ktele 106, s 109, w 112. -/
def fieldsOrd : Member where
  air := 245
  selector := 42
  mult := 467
  bus := 355
  message := [c 65, c 87, c 72, c 100, c 109, c 90, c 97]
  zeros := [eq 42 76 (k 1), eq 42 77 (c 84), eq 42 78 (c 112)]
  reads := [exprRecord 42 75, need 42 8 [c 90, c 97, c 75], need 42 181 [c 112, c 65, k 0, k 0, k 0],
    need 42 354 [c 65, c 87, c 109, c 97, k 0, k 0, k 0], need 42 235 [c 65, c 87, c 72, c 100,
    c 97, k 0, c 103, c 106], need 42 355 [c 65, c 87, c 72, c 100, c 109, c 90, k 1 +ₑ c 97]]
  splits := [natural 42 72, natural 42 84, natural 42 87, natural 42 97, natural 42 100, natural 42 103,
    natural 42 106, natural 42 109]

/-- `np-generator-fields-rec`: block 65, c 72, f 75, fidx 84, first 87, fvs 90, i 97, j 100, pds
  103, pres 110, s 119, t 122, tele 125, w 128. -/
def fieldsRec : Member where
  air := 245
  selector := 43
  mult := 468
  bus := 355
  message := [c 65, c 87, c 72, c 100, c 119, c 90, c 97]
  zeros := [eq 43 76 (k 1), eq 43 77 (c 84), eq 43 78 (c 128)]
  reads := [exprRecord 43 75, need 43 8 [c 90, c 97, c 75], need 43 181 [c 128, c 65, k 0, k 0, k 1],
    need 43 354 [c 65, c 87, c 119, c 97, k 0, k 1, c 122], need 43 201 [c 128, c 125, c 103,
    c 110], need 43 235 [c 65, c 87, c 72, c 100, c 97, k 1, c 122, c 125], need 43 355 [c 65,
    c 87, c 72, c 100, c 119, c 90, k 1 +ₑ c 97]]
  splits := [natural 43 72, natural 43 84, natural 43 87, natural 43 97, natural 43 100, natural 43 119,
    natural 43 122, natural 43 125]

/-- `np-generator-ctor-member`: block 65, body 72, c 81, ce_type 84, ce_type_r 93, ds 102, first
  109, former_ty 112, fvs 121, ind 180, j 204, lvls 207, n_ctors 213, n_f 216, n_idx 219, n_pc
  222, s 225, slot 228, t 252, ty_d 255, ty_n 264. -/
def ctorMember : Member where
  air := 245
  selector := 46
  mult := 471
  bus := 356
  message := [c 65, c 109, c 81, c 204]
  zeros := []
  reads := [need 46 232 [c 65, c 109, c 81, c 180, c 207, c 102, c 222, c 219, k 1 +ₑ c 252, c 213,
    c 112], need 46 234 [c 65, c 109, c 81, c 204, c 228, c 216, c 255, c 264, c 225],
    need 46 227 [c 65, c 109, c 252, c 204, c 228, c 216, c 84, c 93], need 46 203 [c 102, c 93,
    c 255], need 46 353 [c 65, c 109, c 81, c 228, c 225], need 46 222 [c 65, c 109, c 164, c 161,
    c 146, c 134, c 131, c 149, c 137, c 155, c 140, c 143, c 152, c 158, c 167, c 173, c 128,
    c 170], need 46 202 [c 264, c 216, c 131 +ₑ c 146, c 121, c 72], need 46 355 [c 65, c 109,
    c 81, c 204, c 225, c 121, k 0]]
  splits := [natural 46 81, natural 46 109, natural 46 131, natural 46 146, natural 46 204,
    natural 46 213, natural 46 216, natural 46 219, natural 46 222, natural 46 225,
    natural 46 252]

/-- `np-generator-ctor-outside`: arity 65, at 68, block 77, body 84, c 93, ds 96, first 103,
  former_ty 106, fvs 115, ind 174, j 198, lvls 201, n_ctors 207, n_f 210, n_idx 213, n_pc 216,
  parent 219, s 243, slot 246, ty_d 270, ty_n 279, v_nf 288, v_np 291, vtype 294. -/
def ctorOutside : Member where
  air := 245
  selector := 47
  mult := 472
  bus := 356
  message := [c 77, c 103, c 93, c 198]
  zeros := []
  reads := [LevelNorm.array 47 201, need 47 232 [c 77, c 103, c 93, c 174, c 201, c 96, c 216, c 213,
    k 0, c 207, c 106], need 47 234 [c 77, c 103, c 93, c 198, c 246, c 210, c 270, c 279, c 243],
    need 47 242 [c 77, c 103, k 0, c 246, c 65, c 294, c 291, c 288, c 219], need 47 174 [c 294,
    c 201, c 68], need 47 203 [c 96, c 68, c 270], need 47 353 [c 77, c 103, c 93, c 246, c 243],
    need 47 222 [c 77, c 103, c 158, c 155, c 140, c 128, c 125, c 143, c 131, c 149, c 134,
    c 137, c 146, c 152, c 161, c 167, c 122, c 164], need 47 202 [c 279, c 210, c 125 +ₑ c 140,
    c 115, c 84], need 47 355 [c 77, c 103, c 93, c 198, c 243, c 115, k 0]]
  splits := [natural 47 65, natural 47 93, natural 47 103, natural 47 125, natural 47 140, natural 47 198,
    natural 47 207, natural 47 210, natural 47 213, natural 47 216, natural 47 243,
    natural 47 288, natural 47 291, ⟨c 47, c 65 *ₑ k (-1) +ₑ c 205, 303, 304⟩]

/-- `np-generator-formerty-member`: block 65, c 72, ds 75, first 82, former_ty 85, ind 94, lvls
  118, m_n_ctors 124, m_n_idx 127, mslot 130, mtype 154, n_ctors 163, n_idx 166, n_pc 169, t 172.
  -/
def formertyMember : Member where
  air := 245
  selector := 44
  mult := 469
  bus := 357
  message := [c 65, c 82, c 72]
  zeros := []
  reads := [need 44 232 [c 65, c 82, c 72, c 94, c 118, c 75, c 169, c 166, k 1 +ₑ c 172, c 163, c 85],
    need 44 226 [c 65, c 82, c 172, c 130, c 127, c 124, c 154, c 85]]
  splits := [natural 44 72, natural 44 82, natural 44 124, natural 44 127, natural 44 163, natural 44 166,
    natural 44 169, natural 44 172]

/-- `np-generator-formerty-outside`: all 65, arity 72, block 75, c 82, ctors 85, ds 92, first
  99, former_ty 102, ind 111, lvls 135, n_ctors 141, n_idx 144, n_pc 147, nparams 150, pds 153, pn
  160, pres 163, v_n_idx 172, vtype 175. -/
def formertyOutside : Member where
  air := 245
  selector := 45
  mult := 470
  bus := 357
  message := [c 75, c 99, c 82]
  zeros := [eq 45 164 (k 2)]
  reads := [LevelNorm.array 45 135, exprRecord 45 163, need 45 232 [c 75, c 99, c 82, c 111, c 135, c 92,
    c 147, c 144, k 0, c 141, c 102], need 45 241 [c 75, c 99, k 0, c 111, c 72, c 175, c 150,
    c 172, c 65, c 85], need 45 201 [c 175, c 160, c 153, c 163], need 45 174 [c 175, c 135,
    c 102]]
  splits := [natural 45 72, natural 45 82, natural 45 99, natural 45 141, natural 45 144, natural 45 147,
    natural 45 150, natural 45 160, natural 45 172, ⟨c 45, c 72 *ₑ k (-1) +ₑ c 139, 184, 185⟩]

/-- `np-generator-major`: args 65, block 72, body 79, c 88, d 91, ds 94, first 101, former_ty
  104, head 113, ifs 122, ind 129, lvls 153, maj 159, member 168, n_ctors 171, n_idx 174, n_pc
  177, ty 180. -/
def major : Member where
  air := 245
  selector := 49
  mult := 474
  bus := 358
  message := [c 72, c 101, c 88, c 91, c 122, c 159]
  zeros := [eq 49 114 (k 3), eq 49 115 (c 129), eq 49 116 (c 153)]
  reads := [exprRecord 49 113, need 49 232 [c 72, c 101, c 88, c 129, c 153, c 94, c 177, c 174, c 168,
    c 171, c 104], need 49 203 [c 94, c 104, c 180], need 49 202 [c 180, c 174, c 91, c 122,
    c 79], need 49 60 [c 94, c 122, c 65], need 49 61 [c 113, c 65, c 159]]
  splits := [natural 49 88, natural 49 91, natural 49 101, natural 49 168, natural 49 171, natural 49 174,
    natural 49 177]

/-- `np-generator-motivety`: block 65, body 72, c 81, d 84, doms 87, enil 94, first 101, ifs
  185, lnil 192, maj 198, out 207, srt 216. -/
def motivety : Member where
  air := 245
  selector := 50
  mult := 475
  bus := 359
  message := [c 65, c 101, c 81, c 84, c 207]
  zeros := [eq 50 73 (k 6), eq 50 74 (c 198), eq 50 75 (c 216), eq 50 217 (k 2), eq 50 218 (c 111)]
  reads := [exprRecord 50 72, exprRecord 50 216, need 50 223 [c 65, c 101, c 145, c 118, c 178, c 152,
    c 104, c 125, c 172, c 159, c 111, c 138, c 165, c 131], need 50 358 [c 65, c 101, c 81, c 84,
    c 185, c 198], need 50 175 [k 9, k 0, k 0, k 0, c 94, c 192, c 185, c 87], need 50 172 [c 87,
    k 0, c 84, c 72, c 207]]
  splits := [natural 50 81, natural 50 84, natural 50 101]

/-- `np-generator-ihparts`: args 65, block 72, d 79, ds 82, first 89, former_ty 92, head 101,
  idx 110, ind 117, leaf 141, lvls 150, member 156, n_ctors 159, n_idx 162, n_pc 165, t 168, tele
  171, w 174, xs 183. -/
def ihparts : Member where
  air := 245
  selector := 51
  mult := 476
  bus := 360
  message := [c 72, c 89, c 168, c 171, c 174, c 79, c 183, c 110]
  zeros := []
  reads := [need 51 202 [c 174, c 171, c 79, c 183, c 141], need 51 15 [c 141, c 101, c 65],
    need 51 232 [c 72, c 89, c 168, c 117, c 150, c 82, c 165, c 162, c 156, c 159, c 92],
    need 51 198 [c 65, c 165, c 110]]
  splits := [natural 51 79, natural 51 89, natural 51 156, natural 51 159, natural 51 162, natural 51 165,
    natural 51 168, natural 51 171]

/-- `np-generator-minorty`: acc 65, block 72, c 79, capp 82, cargs 91, chead 98, concl 107, d
  116, doms 119, ds 126, enil 133, fdoms 140, first 147, former_ty 150, fvs 159, ind 218, j 242,
  lnil 245, lvls 251, margs 257, member 264, mme 267, mmp 276, mmv 283, ms 292, msz 295, mz 304,
  n_ctors 311, n_f 314, n_idx 317, n_pc 320, out 323, rargs 332, res 339, rest 348, rh 357, ridx
  366, s 373, slot 376, ty_d 400, ty_n 409, ws 418. -/
def minorty : Member where
  air := 245
  selector := 52
  mult := 477
  bus := 361
  message := [c 72, c 147, c 79, c 242, c 116, c 323]
  zeros := [eq 52 99 (k 3), eq 52 100 (c 376), eq 52 101 (c 251), eq 52 258 (k 1), eq 52 259 (c 366),
    eq 52 260 (c 82), on 52 (c 268), eq 52 269 (c 292), eq 52 284 (k 1),
    eq 52 285 (c 184 +ₑ c 292), eq 52 286 (c 295), eq 52 296 (k 2), eq 52 297 (c 304),
    on 52 (c 305)]
  reads := [exprRecord 52 98, arrayRecord 52 257, exprRecord 52 267, exprRecord 52 283,
    exprRecord 52 295, LevelNorm.level 52 304, need 52 232 [c 72, c 147, c 79, c 218, c 251,
    c 126, c 320, c 317, c 264, c 311, c 150], need 52 234 [c 72, c 147, c 79, c 242, c 376,
    c 314, c 400, c 409, c 373], need 52 202 [c 400, c 314, c 116, c 159, c 339],
    need 52 204 [c 159, c 409, c 418, c 348], need 52 362 [c 72, c 147, c 79, c 242, c 116, c 159,
    c 418, c 314, c 65], need 52 15 [c 339, c 357, c 332], need 52 198 [c 332, c 320, c 366],
    need 52 60 [c 126, c 159, c 91], need 52 61 [c 98, c 91, c 82], need 52 222 [c 72, c 147,
    c 202, c 199, c 184, c 172, c 169, c 187, c 175, c 193, c 178, c 181, c 190, c 196, c 205,
    c 211, c 166, c 208], need 52 351 [c 72, c 147, c 193, c 276], need 52 8 [c 276, c 79, c 267],
    need 52 61 [c 283, c 257, c 107], need 52 175 [k 9, k 0, k 0, k 0, c 133, c 245, c 159,
    c 140], need 52 60 [c 140, c 65, c 119], need 52 172 [c 119, k 0, c 116, c 107, c 323]]
  splits := [natural 52 79, natural 52 116, natural 52 147, natural 52 184, natural 52 242,
    natural 52 264, natural 52 292, natural 52 311, natural 52 314, natural 52 317,
    natural 52 320, natural 52 373]

/-- `np-generator-minorihs-nil`: acc 27, block 34, c 41, d 44, first 47, fvs 50, j 57, ws 60. -/
def minorihsNil : Member where
  air := 254
  selector := 14
  mult := 144
  bus := 362
  message := [c 34, c 47, c 41, c 57, c 44, c 50, c 60, k 0, c 27]
  zeros := [on 14 (c 28)]
  reads := [arrayRecord 14 27]
  splits := [natural 14 41, natural 14 44, natural 14 47, natural 14 57]

/-- `np-generator-minorihs-ord`: acc 27, block 34, c 41, d 44, first 47, fvs 50, i 57, j 60, kt
  63, ktele 66, ws 69. -/
def minorihsOrd : Member where
  air := 254
  selector := 15
  mult := 145
  bus := 362
  message := [c 34, c 47, c 41, c 60, c 44, c 50, c 69, k 1 +ₑ c 57, c 27]
  zeros := []
  reads := [need 15 362 [c 34, c 47, c 41, c 60, c 44, c 50, c 69, c 57, c 27], need 15 235 [c 34, c 47,
    c 41, c 60, c 57, k 0, c 63, c 66]]
  splits := [natural 15 41, natural 15 44, natural 15 47, natural 15 57, natural 15 60, natural 15 63,
    natural 15 66]

/-- `np-generator-minorihs-rec`: acc 65, acc2 72, block 79, body 86, c 95, d 98, enil 101, f
  108, first 117, fvs 120, fx 127, i 188, idx 191, ih 198, j 207, lnil 210, margs 216, mme 223,
  mmp 232, mmv 239, ms 248, msz 251, mz 260, n_f 267, s 270, slot 273, t 297, tele 300, ty_d 303,
  ty_n 312, w 321, ws 330, xdoms 337, xs 344. -/
def minorihsRec : Member where
  air := 245
  selector := 53
  mult := 478
  bus := 362
  message := [c 79, c 117, c 95, c 207, c 98, c 120, c 330, k 1 +ₑ c 188, c 72]
  zeros := [eq 53 217 (k 1), eq 53 218 (c 191), eq 53 219 (c 127), on 53 (c 224), eq 53 225 (c 248),
    eq 53 240 (k 1), eq 53 241 (c 154 +ₑ c 248), eq 53 242 (c 251), eq 53 252 (k 2),
    eq 53 253 (c 260), on 53 (c 261), eq 53 73 (k 1), eq 53 74 (c 65), eq 53 75 (c 198)]
  reads := [arrayRecord 53 65, arrayRecord 53 72, arrayRecord 53 216, exprRecord 53 223,
    exprRecord 53 239, exprRecord 53 251, LevelNorm.level 53 260, need 53 362 [c 79, c 117, c 95,
    c 207, c 98, c 120, c 330, c 188, c 65], need 53 235 [c 79, c 117, c 95, c 207, c 188, k 1,
    c 297, c 300], need 53 234 [c 79, c 117, c 95, c 207, c 273, c 267, c 303, c 312, c 270],
    need 53 8 [c 330, c 188, c 321], need 53 8 [c 120, c 188, c 108], need 53 360 [c 79, c 117,
    c 297, c 300, c 321, c 69 +ₑ c 98 +ₑ c 267, c 344, c 191], need 53 175 [k 9, k 0, k 0, k 0,
    c 101, c 210, c 344, c 337], need 53 61 [c 108, c 344, c 127], need 53 222 [c 79, c 117,
    c 172, c 169, c 154, c 142, c 139, c 157, c 145, c 163, c 148, c 151, c 160, c 166, c 175,
    c 181, c 136, c 178], need 53 351 [c 79, c 117, c 163, c 232], need 53 8 [c 232, c 297,
    c 223], need 53 61 [c 239, c 216, c 86], need 53 172 [c 337, k 0, c 69 +ₑ c 98 +ₑ c 267, c 86,
    c 198]]
  splits := [natural 53 95, natural 53 98, natural 53 117, natural 53 154, natural 53 188, natural 53 207,
    natural 53 248, natural 53 267, natural 53 270, natural 53 297, natural 53 300]

/-- `np-generator-pre-motive`: block 65, cls 72, ds 75, first 82, ind 137, lvls 161, mp 167,
  n_ihs 174, out 177, pre 186, pvars 193, s 200, sb 203, sctor 210. -/
def preMotive : Member where
  air := 245
  selector := 54
  mult := 479
  bus := 363
  message := [c 65, c 82, c 200]
  zeros := []
  reads := [arrayRecord 54 167, need 54 224 [c 65, c 82, c 186, c 193], need 54 222 [c 65, c 82, c 121,
    c 118, c 103, c 91, c 88, c 106, c 94, c 112, c 97, c 100, c 109, c 115, c 124, c 130, c 85,
    c 127], need 54 198 [c 186, c 103, c 203], need 54 230 [c 65, c 82, c 200, k 1, c 137, c 161,
    c 75, c 72, c 210, c 174], need 54 351 [c 65, c 82, c 200, c 167], need 54 359 [c 65, c 82,
    c 171, c 103 +ₑ c 200, c 177], need 54 8 [c 203, c 200, c 177]]
  splits := [natural 54 72, natural 54 82, natural 54 103, natural 54 174, natural 54 200]

/-- `np-generator-pre-minor`: block 65, cls 72, ds 75, first 82, ind 137, lvls 161, n_ihs 167,
  out 170, pre 179, pvars 186, s 193, sb 196, sctor 203, x 227. -/
def preMinor : Member where
  air := 245
  selector := 55
  mult := 480
  bus := 363
  message := [c 65, c 82, c 193]
  zeros := []
  reads := [need 55 224 [c 65, c 82, c 179, c 186], need 55 222 [c 65, c 82, c 121, c 118, c 103, c 91,
    c 88, c 106, c 94, c 112, c 97, c 100, c 109, c 115, c 124, c 130, c 85, c 127],
    need 55 198 [c 179, c 103, c 196], need 55 230 [c 65, c 82, c 193, k 0, c 137, c 161, c 75,
    c 72, c 203, c 167], need 55 364 [c 65, c 82, c 72, c 203, k 0, c 227], need 55 361 [c 65,
    c 82, c 72, c 227, c 103 +ₑ c 193, c 170], need 55 8 [c 196, c 193, c 170]]
  splits := [natural 55 72, natural 55 82, natural 55 103, natural 55 167, natural 55 193, natural 55 227]

/-- `np-generator-prefind-hit`: block 27, c 34, ctor 37, first 61, j 64, n_f 67, s 70, ty_d 73,
  ty_n 82. -/
def prefindHit : Member where
  air := 254
  selector := 16
  mult := 146
  bus := 364
  message := [c 27, c 61, c 34, c 37, c 64, c 64]
  zeros := []
  reads := [need 16 234 [c 27, c 61, c 34, c 64, c 37, c 67, c 73, c 82, c 70]]
  splits := [natural 16 34, natural 16 61, natural 16 64, natural 16 67, natural 16 70]

/-- `np-generator-prefind-miss`: block 27, c 34, ctor 37, first 61, j 64, n_f 67, s 70, slot 73,
  ty_d 97, ty_n 106, x 115. -/
def prefindMiss : Member where
  air := 254
  selector := 17
  mult := 147
  bus := 364
  message := [c 27, c 61, c 34, c 37, c 64, c 115]
  zeros := [on 17 ((c 37 *ₑ k (-1) +ₑ c 73) *ₑ c 118),
    on 17 ((c 37 *ₑ k (-1) +ₑ c 73) *ₑ c 119 -ₑ (k 1 +ₑ c 118 *ₑ k (-1))), on 17 (c 118)]
  reads := [need 17 234 [c 27, c 61, c 34, c 64, c 73, c 67, c 97, c 106, c 70], need 17 364 [c 27, c 61,
    c 34, c 37, k 1 +ₑ c 64, c 115]]
  splits := [natural 17 34, natural 17 61, natural 17 64, natural 17 67, natural 17 70, natural 17 115]

/-- `np-generator-rectype`: block 65, body 72, c 81, doms 84, enil 91, first 98, idoms 153, ifs
  160, lnil 167, maj 173, margs 182, mme 189, mmp 198, mmv 205, ms 214, msz 217, mz 226, out 233,
  pdoms 242, pre 249, pvars 256, t 263. -/
def rectype : Member where
  air := 245
  selector := 57
  mult := 482
  bus := 365
  message := [c 65, c 98, c 81, c 233]
  zeros := [eq 57 264 (k 1), eq 57 265 (c 164 +ₑ c 253), eq 57 266 (c 173), eq 57 85 (k 1),
    eq 57 86 (c 242), eq 57 87 (c 173), eq 57 183 (k 1), eq 57 184 (c 160), eq 57 185 (c 263),
    on 57 (c 190), eq 57 191 (c 214), eq 57 206 (k 1), eq 57 207 (c 119 +ₑ c 214),
    eq 57 208 (c 217), eq 57 218 (k 2), eq 57 219 (c 226), on 57 (c 227)]
  reads := [arrayRecord 57 84, arrayRecord 57 160, arrayRecord 57 182, exprRecord 57 189,
    exprRecord 57 205, exprRecord 57 217, LevelNorm.level 57 226, arrayRecord 57 249,
    exprRecord 57 263, need 57 224 [c 65, c 98, c 249, c 256], need 57 358 [c 65, c 98, c 81,
    c 253, c 160, c 173], need 57 175 [k 9, k 0, k 0, k 0, c 91, c 167, c 160, c 153],
    need 57 60 [c 249, c 153, c 242], need 57 222 [c 65, c 98, c 137, c 134, c 119, c 107, c 104,
    c 122, c 110, c 128, c 113, c 116, c 125, c 131, c 140, c 146, c 101, c 143],
    need 57 351 [c 65, c 98, c 128, c 198], need 57 8 [c 198, c 81, c 189], need 57 61 [c 205,
    c 182, c 72], need 57 172 [c 84, k 0, k 0, c 72, c 233]]
  splits := [natural 57 81, natural 57 98, natural 57 119, natural 57 214]

/-- `np-generator-recofscan-nil`: block 65, first 72, t 75. -/
def recofscanNil : Member where
  air := 245
  selector := 58
  mult := 483
  bus := 366
  message := [c 65, c 72, c 75, k 0]
  zeros := []
  reads := []
  splits := [natural 58 72, natural 58 75]

/-- `np-generator-recofscan-miss`: block 27, cls 34, first 37, gty 40, n_idx 49, n_rules 52, r
  55, rty 58, slot 67, t 91, tgt 94. -/
def recofscanMiss : Member where
  air := 254
  selector := 19
  mult := 149
  bus := 366
  message := [c 27, c 37, c 91, k 1 +ₑ c 55]
  zeros := [on 19 ((c 34 +ₑ c 91 *ₑ k (-1)) *ₑ c 97),
    on 19 ((c 34 +ₑ c 91 *ₑ k (-1)) *ₑ c 98 -ₑ (k 1 +ₑ c 97 *ₑ k (-1))), on 19 (c 97)]
  reads := [need 19 366 [c 27, c 37, c 91, c 55], need 19 228 [c 27, c 37, c 55, c 67, c 49, c 94, c 52,
    c 58, c 34, c 40]]
  splits := [natural 19 34, natural 19 37, natural 19 49, natural 19 52, natural 19 55, natural 19 91,
    natural 19 94]

/-- `np-generator-recof`: block 65, first 72, gty 75, n_idx 84, n_rules 87, r 90, rty 93, slot
  102, t 126, tgt 129. -/
def recof : Member where
  air := 245
  selector := 59
  mult := 484
  bus := 367
  message := [c 65, c 72, c 126, c 102]
  zeros := []
  reads := [need 59 366 [c 65, c 72, c 126, c 90], need 59 228 [c 65, c 72, c 90, c 102, c 84, c 129,
    c 87, c 93, c 126, c 75]]
  splits := [natural 59 72, natural 59 84, natural 59 87, natural 59 90, natural 59 126, natural 59 129]

/-- `np-generator-rule`: acc 65, args 72, block 79, body 86, c 95, doms 98, ds 105, enil 112,
  fdoms 119, first 126, fvs 129, ind 188, j 212, lnil 215, lvls 221, n_f 227, n_ihs 230, obody
  233, out 242, pre 251, pvars 258, rest 265, rlvls 274, rs 280, s 283, slot 286, sv 310, sz 319,
  ty_d 328, ty_n 337, ws 346, z 353. -/
def rule : Member where
  air := 245
  selector := 60
  mult := 485
  bus := 368
  message := [c 79, c 126, c 95, c 212, c 274, c 242]
  zeros := [eq 60 311 (k 1), eq 60 312 (c 154 +ₑ c 280), eq 60 313 (c 319), eq 60 320 (k 2),
    eq 60 321 (c 353), on 60 (c 354)]
  reads := [arrayRecord 60 251, exprRecord 60 310, exprRecord 60 319, LevelNorm.level 60 353,
    need 60 234 [c 79, c 126, c 95, c 212, c 286, c 227, c 328, c 337, c 283], need 60 224 [c 79,
    c 126, c 251, c 258], need 60 352 [c 79, c 126, c 95, c 286, c 280, k 0, k 0],
    need 60 230 [c 79, c 126, c 280, k 0, c 188, c 221, c 105, c 95, c 286, c 230],
    need 60 202 [c 328, c 227, c 255, c 129, c 233], need 60 204 [c 129, c 337, c 346, c 265],
    need 60 369 [c 79, c 126, c 95, c 212, c 274, c 129, c 346, c 258, c 227, c 65],
    need 60 175 [k 9, k 0, k 0, k 0, c 112, c 215, c 129, c 119], need 60 60 [c 251, c 119, c 98],
    need 60 222 [c 79, c 126, c 172, c 169, c 154, c 142, c 139, c 157, c 145, c 163, c 148,
    c 151, c 160, c 166, c 175, c 181, c 136, c 178], need 60 60 [c 129, c 65, c 72],
    need 60 61 [c 310, c 72, c 86], need 60 173 [c 98, k 0, k 0, c 86, c 242]]
  splits := [natural 60 95, natural 60 126, natural 60 154, natural 60 212, natural 60 227,
    natural 60 230, natural 60 280, natural 60 283]

/-- `np-generator-ruleihs-nil`: acc 27, block 34, c 41, first 44, fvs 47, j 54, pvars 57, rlvls
  64, ws 70. -/
def ruleihsNil : Member where
  air := 254
  selector := 20
  mult := 150
  bus := 369
  message := [c 34, c 44, c 41, c 54, c 64, c 47, c 70, c 57, k 0, c 27]
  zeros := [on 20 (c 28)]
  reads := [arrayRecord 20 27]
  splits := [natural 20 41, natural 20 44, natural 20 54]

/-- `np-generator-ruleihs-ord`: acc 27, block 34, c 41, first 44, fvs 47, i 54, j 57, kt 60,
  ktele 63, pvars 66, rlvls 73, ws 79. -/
def ruleihsOrd : Member where
  air := 254
  selector := 21
  mult := 151
  bus := 369
  message := [c 34, c 44, c 41, c 57, c 73, c 47, c 79, c 66, k 1 +ₑ c 54, c 27]
  zeros := []
  reads := [need 21 369 [c 34, c 44, c 41, c 57, c 73, c 47, c 79, c 66, c 54, c 27], need 21 235 [c 34,
    c 44, c 41, c 57, c 54, k 0, c 60, c 63]]
  splits := [natural 21 41, natural 21 44, natural 21 54, natural 21 57, natural 21 60, natural 21 63]

/-- `np-generator-ruleihs-rec`: acc 65, acc2 72, block 79, body 86, c 95, cargs 98, enil 105, f
  112, first 121, fvs 124, fx 131, head 140, hpvars 149, i 156, idx 159, ih 166, j 175, lnil 178,
  n_f 184, pargs 187, pre 194, pvars 201, rlvls 208, rslot 214, s 238, slot 241, t 265, tele 268,
  ty_d 271, ty_n 280, w 289, ws 298, xdoms 305, xs 312. -/
def ruleihsRec : Member where
  air := 245
  selector := 61
  mult := 486
  bus := 369
  message := [c 79, c 121, c 95, c 175, c 208, c 124, c 298, c 201, k 1 +ₑ c 156, c 72]
  zeros := [eq 61 99 (k 1), eq 61 100 (c 187), eq 61 101 (c 131), eq 61 141 (k 3), eq 61 142 (c 214),
    eq 61 143 (c 208), eq 61 73 (k 1), eq 61 74 (c 65), eq 61 75 (c 166)]
  reads := [arrayRecord 61 72, arrayRecord 61 98, exprRecord 61 140, arrayRecord 61 194,
    need 61 369 [c 79, c 121, c 95, c 175, c 208, c 124, c 298, c 201, c 156, c 65],
    need 61 235 [c 79, c 121, c 95, c 175, c 156, k 1, c 265, c 268], need 61 234 [c 79, c 121,
    c 95, c 175, c 241, c 184, c 271, c 280, c 238], need 61 224 [c 79, c 121, c 194, c 149],
    need 61 8 [c 124, c 156, c 112], need 61 8 [c 298, c 156, c 289], need 61 360 [c 79, c 121,
    c 265, c 268, c 289, c 184 +ₑ c 198, c 312, c 159], need 61 367 [c 79, c 121, c 265, c 214],
    need 61 175 [k 9, k 0, k 0, k 0, c 105, c 178, c 312, c 305], need 61 61 [c 112, c 312,
    c 131], need 61 60 [c 201, c 159, c 187], need 61 61 [c 140, c 98, c 86], need 61 173 [c 305,
    k 0, c 184 +ₑ c 198, c 86, c 166]]
  splits := [natural 61 95, natural 61 121, natural 61 156, natural 61 175, natural 61 184,
    natural 61 238, natural 61 265, natural 61 268]

/-- `np-generator-genstep-nil`: block 65, first 72. -/
def genstepNil : Member where
  air := 245
  selector := 62
  mult := 487
  bus := 370
  message := [c 65, c 72, c 87]
  zeros := []
  reads := [need 62 222 [c 65, c 72, c 111, c 108, c 93, c 81, c 78, c 96, c 84, c 102, c 87, c 90, c 99,
    c 105, c 114, c 120, c 75, c 117]]
  splits := [natural 62 72]

/-- `np-generator-genstep-step`: block 65, c 72, first 75. -/
def genstepStep : Member where
  air := 245
  selector := 63
  mult := 488
  bus := 370
  message := [c 65, c 75, c 72]
  zeros := []
  reads := [need 63 373 [c 65, c 75, c 72, k 0], need 63 357 [c 65, c 75, c 72], need 63 370 [c 65, c 75,
    k 1 +ₑ c 72]]
  splits := [natural 63 72, natural 63 75]

/-- `np-generator-gen`: block 65, enil 72, first 79, lnil 215, pmap 221, pre 228, pvars 235, sb
  242. -/
def gen : Member where
  air := 245
  selector := 64
  mult := 489
  bus := 371
  message := [c 65, c 79]
  zeros := [eq 64 246 (c 109)]
  reads := [arrayRecord 64 242, need 64 222 [c 65, c 79, c 118, c 115, c 100, c 88, c 85, c 103, c 91,
    c 109, c 94, c 97, c 106, c 112, c 121, c 127, c 82, c 124], need 64 349 [c 65, c 79],
    need 64 370 [c 65, c 79, k 0], need 64 224 [c 65, c 79, c 228, c 235], need 64 223 [c 65,
    c 79, c 175, c 148, c 208, c 182, c 134, c 155, c 202, c 189, c 141, c 168, c 195, c 161],
    need 64 175 [k 9, k 0, k 0, k 0, c 72, c 215, c 175, c 221], need 64 198 [c 228, c 100,
    c 242], need 64 60 [c 221, c 242, c 228], need 64 372 [c 65, c 79, c 109]]
  splits := [natural 64 79]

/-- `np-generator-preall-nil`: block 65, first 72. -/
def preallNil : Member where
  air := 245
  selector := 56
  mult := 481
  bus := 372
  message := [c 65, c 72, k 0]
  zeros := []
  reads := []
  splits := [natural 56 72]

/-- `np-generator-preall-step`: block 27, first 34, i 37. -/
def preallStep : Member where
  air := 254
  selector := 18
  mult := 148
  bus := 372
  message := [c 27, c 34, k 1 +ₑ c 37]
  zeros := []
  reads := [need 18 372 [c 27, c 34, c 37], need 18 363 [c 27, c 34, c 37]]
  splits := [natural 18 34, natural 18 37]

/-- `np-generator-ctorgenall-nil`: block 65, c 72, ds 75, first 82, former_ty 85, ind 94, lvls
  118, member 124, n_ctors 127, n_idx 130, n_pc 133. -/
def ctorgenallNil : Member where
  air := 245
  selector := 48
  mult := 473
  bus := 373
  message := [c 65, c 82, c 72, c 127]
  zeros := []
  reads := [need 48 232 [c 65, c 82, c 72, c 94, c 118, c 75, c 133, c 130, c 124, c 127, c 85]]
  splits := [natural 48 72, natural 48 82, natural 48 124, natural 48 127, natural 48 130, natural 48 133]

/-- `np-generator-ctorgenall-cons`: block 27, c 34, first 37, j 40. -/
def ctorgenallCons : Member where
  air := 254
  selector := 13
  mult := 143
  bus := 373
  message := [c 27, c 37, c 34, c 40]
  zeros := []
  reads := [need 13 356 [c 27, c 37, c 34, c 40], need 13 373 [c 27, c 37, c 34, k 1 +ₑ c 40]]
  splits := [natural 13 34, natural 13 37, natural 13 40]

/-- The providers of each bus. -/
def buses : List (Nat × List Member) :=
  [(352, [scanNil, scanHit, scanMissCls, scanMissCtor, scanMotive]),
    (353, [minorslot]),
    (354, [ihscanNil, ihscanHit, ihscanMiss]),
    (355, [fieldsNil, fieldsOrd, fieldsRec]),
    (356, [ctorMember, ctorOutside]),
    (357, [formertyMember, formertyOutside]),
    (358, [major]),
    (359, [motivety]),
    (360, [ihparts]),
    (361, [minorty]),
    (362, [minorihsNil, minorihsOrd, minorihsRec]),
    (363, [preMotive, preMinor]),
    (364, [prefindHit, prefindMiss]),
    (365, [rectype]),
    (366, [recofscanNil, recofscanMiss]),
    (367, [recof]),
    (368, [rule]),
    (369, [ruleihsNil, ruleihsOrd, ruleihsRec]),
    (370, [genstepNil, genstepStep]),
    (371, [gen]),
    (372, [preallNil, preallStep]),
    (373, [ctorgenallNil, ctorgenallCons])]

def checkInventory (key : OracleCircuit) : Bool :=
  buses.all fun x => Judgment.Normal.checkBus key x.1 x.2

theorem bus_checked {key : OracleCircuit} (checked : checkInventory key = true) {bus : Nat}
    {rows : List Member} (listed : (bus, rows) ∈ buses) :
    Judgment.Normal.checkBus key bus rows = true :=
  List.all_eq_true.mp checked (bus, rows) listed

end VLean.K.Nested.Generator
