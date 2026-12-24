import Proof.K.Nested.Replace.Inventory

/-! Provider layouts of the first 49 rules in
`crates/vlean-circuit/src/rule/nested_public/walk.rs`, from `np-walk-const` to
`np-walk-crest`. Forty-eight of them are the members 0 to 47 of AIR 244 of the
exported candidate circuit, and `np-walk-u4-ord` is in AIR 254. The
comment on each layout gives the first column of each schema field. -/

set_option autoImplicit false
namespace VLean.K.Nested.Walk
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

/-- `np-walk-const`. act 86, bit_e 93, block 96, dep 103, e 106, first 115, h 118, hchs 121, helim
128, hholes 135, hidlv 142, hisprop 148, hk 151, hlarge 154, hmapps 157, hn 164, hnaux 167, hncls
170, hnminors 173, hnrecs 176, hnrules 179, hnslots 182, hntbls 185, hnu 188, hparams 191, hphs
198, hq 205, hreclv 208, hrecpre 214, hrecs 217, hrecursive 224, hshlv 227, hsort 233, hth 240, kb
247, n 250, n_p 253, names 256, nf 263, p_b 272, p_h 279, p_k 286, w 293. -/
def const := member 244 0 469 270 [c 96, c 115, c 118, c 250, c 86, c 286, c 279, c 272, c 103, c 247, c 106, k 0, c 263]
    [on 0 (c 93 *ₑ (c 106 *ₑ k (-1) +ₑ c 293) -ₑ c 304), eq 0 263 (c 106 +ₑ c 304)]
    [arrayRecord 0 86, arrayRecord 0 96, exprRecord 0 106, arrayRecord 0 121, level 0 128,
     arrayRecord 0 135, array 0 142, arrayRecord 0 157, arrayRecord 0 191, arrayRecord 0 198,
     array 0 208, arrayRecord 0 217, array 0 227, level 0 233, arrayRecord 0 240, arrayRecord 0
     256, exprRecord 0 263, arrayRecord 0 272, arrayRecord 0 279, arrayRecord 0 286, exprRecord
     0 293, need 0 222 [c 96, c 115, c 205, c 188, c 253, c 154, c 151, c 176, c 167, c 182, c
     170, c 173, c 179, c 185, c 214, c 233, c 148, c 224], need 0 223 [c 96, c 115, c 191, c
     135, c 240, c 198, c 121, c 142, c 227, c 208, c 128, c 256, c 217, c 157], need 0 260 [c
     96, c 115, k 1, c 164, c 106, c 293], need 0 181 [c 293, c 256, c 253, (c 253 +ₑ c 260) +ₑ
     c 290, k 0], need 0 181 [c 106, c 256, c 253, (c 253 +ₑ c 260) +ₑ c 290, c 93]]
    [natural 0 93, natural 0 103, natural 0 115, natural 0 118, natural 0 148, natural 0 151,
     natural 0 154, natural 0 164, natural 0 167, natural 0 170, natural 0 173, natural 0 176,
     natural 0 179, natural 0 182, natural 0 185, natural 0 188, natural 0 205, natural 0 214,
     natural 0 224, natural 0 247, natural 0 250, natural 0 253, ⟨c 0, k (-1) +ₑ c 250, 302,
     303⟩]

/-- `np-walk-pi`. a 86, abs 95, act 104, b 111, b_prime 120, block 129, code 136, dep 139, e 142,
first 151, fv 154, h 163, h_prime 166, hchs 169, helim 176, hh 183, hholes 186, hidlv 193, hisprop
199, hk 202, hlarge 205, hmapps 208, hnaux 215, hncls 218, hnminors 221, hnrecs 224, hnrules 227,
hnslots 230, hntbls 233, hnu 236, hparams 239, hphs 246, hq 253, hreclv 256, hrecpre 262, hrecs
265, hrecursive 272, hshlv 275, hsort 281, hth 288, kb 295, m 298, n 301, n_p 304, names 307, nb
314, nf 323, p_b 332, p_h 339, p_k 346. -/
def pi := member 244 1 470 270 [c 129, c 151, c 163, c 301, c 104, c 346, c 339, c 332, c 139, c 295, c 142, c 136, c 323]
    [eq 1 143 (k 6), eq 1 144 (c 86), eq 1 145 (c 111), eq 1 155 (k 1), eq 1 156 (c 139), eq 1
     157 (c 86), eq 1 324 (k 6), eq 1 325 (c 86), eq 1 326 (c 95)]
    [exprRecord 1 86, exprRecord 1 95, arrayRecord 1 104, exprRecord 1 111, exprRecord 1 120,
     arrayRecord 1 129, exprRecord 1 142, exprRecord 1 154, arrayRecord 1 169, level 1 176,
     arrayRecord 1 186, array 1 193, arrayRecord 1 208, arrayRecord 1 239, arrayRecord 1 246,
     array 1 256, arrayRecord 1 265, array 1 275, level 1 281, arrayRecord 1 288, arrayRecord 1
     307, exprRecord 1 314, exprRecord 1 323, arrayRecord 1 332, arrayRecord 1 339, arrayRecord
     1 346, need 1 222 [c 129, c 151, c 253, c 236, c 304, c 205, c 202, c 224, c 215, c 230, c
     218, c 221, c 227, c 233, c 262, c 281, c 199, c 272], need 1 223 [c 129, c 151, c 239, c
     186, c 288, c 246, c 169, c 193, c 275, c 256, c 176, c 307, c 265, c 208], need 1 257 [c
     129, c 151, k 1, k 0, c 183, c 142, c 142], need 1 181 [c 142, c 307, c 304, (c 304 +ₑ c
     311) +ₑ c 350, k 1], need 1 181 [c 86, c 307, c 304, (c 304 +ₑ c 311) +ₑ c 350, k 0], need
     1 165 [c 111, c 154, k 0, c 120], need 1 270 [c 129, c 151, c 166, c 298, c 104, c 346, c
     339, c 332, k 1 +ₑ c 139, k 1 +ₑ c 295, c 120, c 136, c 314], need 1 170 [c 314, c 139, k
     0, c 95]]
    [natural 1 136, natural 1 139, natural 1 151, natural 1 163, natural 1 166, natural 1 183,
     natural 1 199, natural 1 202, natural 1 205, natural 1 215, natural 1 218, natural 1 221,
     natural 1 224, natural 1 227, natural 1 230, natural 1 233, natural 1 236, natural 1 253,
     natural 1 262, natural 1 272, natural 1 295, natural 1 298, natural 1 301, natural 1 304,
     ⟨c 1, (k (-1) +ₑ c 298 *ₑ k (-1)) +ₑ c 301, 353, 354⟩, ⟨c 1, (k (-1) +ₑ c 163) +ₑ c 166 *ₑ
     k (-1), 355, 356⟩]

/-- `np-walk-hole`. act 86, args 93, block 100, dep 107, e 110, first 119, h 122, hchs 125, head
132, helim 141, hh 148, hholes 151, hidlv 158, hisprop 164, hk 167, hlarge 170, hmapps 173, hnaux
180, hncls 183, hnminors 186, hnrecs 189, hnrules 192, hnslots 195, hntbls 198, hnu 201, hparams
204, hphs 211, hq 218, hreclv 221, hrecpre 227, hrecs 230, hrecursive 237, hshlv 240, hsort 246,
hth 253, i 260, kb 263, mem_n_ctors 266, mem_n_idx 269, mem_slot 272, mem_ty 296, mem_ty_r 305, n
314, n_p 317, names 320, p_b 327, p_h 334, p_k 341, ty 348, w 357. -/
def hole := member 244 2 471 270 [c 100, c 119, c 122, c 314, c 86, c 341, c 334, c 327, c 107, c 263, c 110, ((k 2 +ₑ c 260 *ₑ k 8) +ₑ c 317 *ₑ k (-8)) +ₑ c 374 *ₑ k (-1), c 357]
    [eq 2 133 (k 1), eq 2 134 (c 260), eq 2 135 (c 348), eq 2 97 (c 269), on 2 (c 263 *ₑ c 374),
     on 2 (c 263 *ₑ c 375 -ₑ (k 1 +ₑ c 374 *ₑ k (-1)))]
    [arrayRecord 2 86, arrayRecord 2 93, arrayRecord 2 100, exprRecord 2 110, arrayRecord 2 125,
     exprRecord 2 132, level 2 141, arrayRecord 2 151, array 2 158, arrayRecord 2 173,
     arrayRecord 2 204, arrayRecord 2 211, array 2 221, arrayRecord 2 230, array 2 240, level 2
     246, arrayRecord 2 253, need 2 7 ((List.range' 272 24).map c), exprRecord 2 296, exprRecord
     2 305, arrayRecord 2 320, arrayRecord 2 327, arrayRecord 2 334, arrayRecord 2 341,
     exprRecord 2 348, exprRecord 2 357, need 2 222 [c 100, c 119, c 218, c 201, c 317, c 170, c
     167, c 189, c 180, c 195, c 183, c 186, c 192, c 198, c 227, c 246, c 164, c 237], need 2
     223 [c 100, c 119, c 204, c 151, c 253, c 211, c 125, c 158, c 240, c 221, c 141, c 320, c
     230, c 173], need 2 257 [c 100, c 119, k 1, k 0, c 148, c 110, c 357], need 2 181 [c 357, c
     320, c 317, (c 317 +ₑ c 324) +ₑ c 345, k 1], need 2 15 [c 357, c 132, c 93], need 2 226 [c
     100, c 119, c 260 +ₑ c 317 *ₑ k (-1), c 272, c 269, c 266, c 296, c 305], need 2 182 [c 93,
     c 320, c 317, (c 317 +ₑ c 324) +ₑ c 345, k 0, k 0]]
    [natural 2 107, natural 2 119, natural 2 122, natural 2 148, natural 2 164, natural 2 167,
     natural 2 170, natural 2 180, natural 2 183, natural 2 186, natural 2 189, natural 2 192,
     natural 2 195, natural 2 198, natural 2 201, natural 2 218, natural 2 227, natural 2 237,
     natural 2 260, natural 2 263, natural 2 266, natural 2 269, natural 2 314, natural 2 317,
     ⟨c 2, k (-1) +ₑ c 314, 366, 367⟩, ⟨c 2, c 260 +ₑ c 317 *ₑ k (-1), 368, 369⟩, ⟨c 2, ((k (-1)
     +ₑ c 260 *ₑ k (-1)) +ₑ c 317) +ₑ c 324, 370, 371⟩, ⟨c 2, (k 33554431 +ₑ c 260 *ₑ k (-1)) +ₑ
     c 317, 372, 373⟩]

/-- `np-walk-frame-hole`. act 86, args 93, block 100, dep 107, e 110, first 119, h 122, hchs 125,
head 132, helim 141, hh 148, hholes 151, hidlv 158, hidx 164, hisprop 167, hk 170, hlarge 173,
hmapps 176, hnaux 183, hncls 186, hnminors 189, hnrecs 192, hnrules 195, hnslots 198, hntbls 201,
hnu 204, hparams 207, hphs 214, hq 221, hreclv 224, hrecpre 230, hrecs 233, hrecursive 240, hshlv
243, hsort 249, hth 256, hty 263, hv 272, i 281, kb 284, n 287, n_p 290, names 293, p_b 300, p_h
307, p_k 314, pds 321, pn 328, pres 331, ty 340, w 349. -/
def frameHole := member 244 3 472 270 [c 100, c 119, c 122, c 287, c 86, c 314, c 307, c 300, c 107, c 284, c 110, k 3, c 349]
    [eq 3 133 (k 1), eq 3 134 (c 281), eq 3 135 (c 340), eq 3 273 (k 1), eq 3 274 (c 164), eq 3
     275 (c 263), eq 3 97 (c 328)]
    [arrayRecord 3 86, arrayRecord 3 93, arrayRecord 3 100, exprRecord 3 110, arrayRecord 3 125,
     exprRecord 3 132, level 3 141, arrayRecord 3 151, array 3 158, arrayRecord 3 176,
     arrayRecord 3 207, arrayRecord 3 214, array 3 224, arrayRecord 3 233, array 3 243, level 3
     249, arrayRecord 3 256, exprRecord 3 263, exprRecord 3 272, arrayRecord 3 293, arrayRecord
     3 300, arrayRecord 3 307, arrayRecord 3 314, arrayRecord 3 321, exprRecord 3 331,
     exprRecord 3 340, exprRecord 3 349, need 3 222 [c 100, c 119, c 221, c 204, c 290, c 173, c
     170, c 192, c 183, c 198, c 186, c 189, c 195, c 201, c 230, c 249, c 167, c 240], need 3
     223 [c 100, c 119, c 207, c 151, c 256, c 214, c 125, c 158, c 243, c 224, c 141, c 293, c
     233, c 176], need 3 257 [c 100, c 119, k 1, k 0, c 148, c 110, c 349], need 3 181 [c 349, c
     293, c 290, (c 290 +ₑ c 297) +ₑ c 318, k 1], need 3 15 [c 349, c 132, c 93], need 3 8 [c
     307, (c 281 +ₑ c 290 *ₑ k (-1)) +ₑ c 297 *ₑ k (-1), c 272], need 3 201 [c 263, c 328, c
     321, c 331], need 3 182 [c 93, c 293, c 290, (c 290 +ₑ c 297) +ₑ c 318, k 0, k 0]]
    [natural 3 107, natural 3 119, natural 3 122, natural 3 148, natural 3 164, natural 3 167,
     natural 3 170, natural 3 173, natural 3 183, natural 3 186, natural 3 189, natural 3 192,
     natural 3 195, natural 3 198, natural 3 201, natural 3 204, natural 3 221, natural 3 230,
     natural 3 240, natural 3 281, natural 3 284, natural 3 287, natural 3 290, natural 3 328,
     ⟨c 3, k (-1) +ₑ c 287, 358, 359⟩, ⟨c 3, (c 281 +ₑ c 290 *ₑ k (-1)) +ₑ c 297 *ₑ k (-1), 360,
     361⟩, ⟨c 3, (((k (-1) +ₑ c 281 *ₑ k (-1)) +ₑ c 290) +ₑ c 297) +ₑ c 318, 362, 363⟩]

/-- `np-walk-cont-app-flat`. act 86, args 93, block 100, c 107, cs 131, cty 138, dep 147, ds 150,
e 157, first 166, g0 169, g_n 178, g_t 185, h 192, h_prime 195, hchs 198, hd 205, head 214, helim
223, hh 230, hholes 233, hidlv 240, hisprop 246, hk 249, hlarge 252, hmapps 255, hnaux 262, hncls
265, hnminors 268, hnrecs 271, hnrules 274, hnslots 277, hntbls 280, hnu 283, hparams 286, hphs
293, hq 300, hreclv 303, hrecpre 309, hrecs 312, hrecursive 319, hshlv 322, hsort 328, hth 335,
idx 342, kb 349, keyt 352, m 361, n 364, n_i 367, n_p 370, n_pc 373, names 376, nil 383, p_b 390,
p_h 397, p_k 404, us 411, w 417, xargs 426. -/
def contAppFlat := member 244 4 473 270 [c 100, c 166, c 192, c 364, c 86, c 404, c 397, c 390, c 147, c 349, c 157, k 5 +ₑ c 437 *ₑ k (-1), c 417]
    [eq 4 206 (k 3), eq 4 207 (c 107), eq 4 208 (c 411), eq 4 215 (k 3), eq 4 216 (c 107), eq 4
     217 (c 411), eq 4 97 (c 367 +ₑ c 373), eq 4 170 (k 3), eq 4 171 (c 107), on 4 (c 384), on 4
     (c 349 *ₑ c 437), on 4 (c 349 *ₑ c 438 -ₑ (k 1 +ₑ c 437 *ₑ k (-1)))]
    [arrayRecord 4 86, arrayRecord 4 93, arrayRecord 4 100, need 4 7 ((List.range' 107 24).map
     c), arrayRecord 4 131, exprRecord 4 138, arrayRecord 4 150, exprRecord 4 157, exprRecord 4
     169, arrayRecord 4 178, arrayRecord 4 185, arrayRecord 4 198, exprRecord 4 205, exprRecord
     4 214, level 4 223, arrayRecord 4 233, array 4 240, arrayRecord 4 255, arrayRecord 4 286,
     arrayRecord 4 293, array 4 303, arrayRecord 4 312, array 4 322, level 4 328, arrayRecord 4
     335, arrayRecord 4 342, exprRecord 4 352, arrayRecord 4 376, arrayRecord 4 383, arrayRecord
     4 390, arrayRecord 4 397, arrayRecord 4 404, array 4 411, exprRecord 4 417, arrayRecord 4
     426, need 4 222 [c 100, c 166, c 300, c 283, c 370, c 252, c 249, c 271, c 262, c 277, c
     265, c 268, c 274, c 280, c 309, c 328, c 246, c 319], need 4 223 [c 100, c 166, c 286, c
     233, c 335, c 293, c 198, c 240, c 322, c 303, c 223, c 376, c 312, c 255], need 4 15 [c
     157, c 205, c 426], need 4 257 [c 100, c 166, k 1, k 0, c 230, c 157, c 417], need 4 181 [c
     417, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 408, k 1], need 4 15 [c 417, c 214, c 93], need 4
     46 [c 107, c 376, k 0], need 4 286 [c 100, c 166, c 107, c 373, c 131], need 4 198 [c 93, c
     373, c 342], need 4 182 [c 342, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 408, k 0, k 0], need 4
     197 [c 93, c 373, c 150], need 4 196 [c 150, (c 370 +ₑ c 380) +ₑ c 408, k 0], need 4 189 [c
     150, (c 370 +ₑ c 380) +ₑ c 408, k 0], need 4 275 [c 100, c 166, c 404, (c 370 +ₑ c 380) +ₑ
     c 408, k 0], need 4 281 [c 100, c 166, (c 370 +ₑ c 380) +ₑ c 408, c 107, c 411, c 150, c
     367, c 138], need 4 61 [c 214, c 150, c 352], need 4 274 [c 100, c 166, c 86, c 352, k 0],
     need 4 8 [c 178, k 0, c 169], need 4 305 [c 150, c 370 +ₑ c 380, k 0, k 1], need 4 273 [c
     100, c 166, c 195, c 361, c 86, c 383, c 383, c 383, c 411, c 150, c 178, c 185]]
    [natural 4 147, natural 4 166, natural 4 192, natural 4 195, natural 4 230, natural 4 246,
     natural 4 249, natural 4 252, natural 4 262, natural 4 265, natural 4 268, natural 4 271,
     natural 4 274, natural 4 277, natural 4 280, natural 4 283, natural 4 300, natural 4 309,
     natural 4 319, natural 4 349, natural 4 361, natural 4 364, natural 4 367, natural 4 370,
     natural 4 373, ⟨c 4, (k (-1) +ₑ c 361 *ₑ k (-1)) +ₑ c 364, 433, 434⟩, ⟨c 4, (k (-1) +ₑ c
     192) +ₑ c 195 *ₑ k (-1), 435, 436⟩]

/-- `np-walk-cont-app-stack`. act 86, args 93, block 100, c 107, cs 131, cty 138, dep 147, ds 150,
e 157, first 166, g0 169, g_n 178, g_t 185, h 192, h_prime 195, hchs 198, hd 205, head 214, helim
223, hh 230, hholes 233, hidlv 240, hisprop 246, hk 249, hlarge 252, hmapps 255, hnaux 262, hncls
265, hnminors 268, hnrecs 271, hnrules 274, hnslots 277, hntbls 280, hnu 283, hparams 286, hphs
293, hq 300, hreclv 303, hrecpre 309, hrecs 312, hrecursive 319, hshlv 322, hsort 328, hth 335,
idx 342, kb 349, keyt 352, m 361, n 364, n_i 367, n_p 370, n_pc 373, names 376, p_b 383, p_h 390,
p_k 397, us 404, w 410, xargs 419. -/
def contAppStack := member 244 5 474 270 [c 100, c 166, c 192, c 364, c 86, c 397, c 390, c 383, c 147, c 349, c 157, k 5 +ₑ c 430 *ₑ k (-1), c 410]
    [eq 5 206 (k 3), eq 5 207 (c 107), eq 5 208 (c 404), eq 5 215 (k 3), eq 5 216 (c 107), eq 5
     217 (c 404), eq 5 97 (c 367 +ₑ c 373), eq 5 170 (k 3), eq 5 171 (c 107), on 5 (c 349 *ₑ c
     430), on 5 (c 349 *ₑ c 431 -ₑ (k 1 +ₑ c 430 *ₑ k (-1)))]
    [arrayRecord 5 86, arrayRecord 5 93, arrayRecord 5 100, need 5 7 ((List.range' 107 24).map
     c), arrayRecord 5 131, exprRecord 5 138, arrayRecord 5 150, exprRecord 5 157, exprRecord 5
     169, arrayRecord 5 178, arrayRecord 5 185, arrayRecord 5 198, exprRecord 5 205, exprRecord
     5 214, level 5 223, arrayRecord 5 233, array 5 240, arrayRecord 5 255, arrayRecord 5 286,
     arrayRecord 5 293, array 5 303, arrayRecord 5 312, array 5 322, level 5 328, arrayRecord 5
     335, arrayRecord 5 342, exprRecord 5 352, arrayRecord 5 376, arrayRecord 5 383, arrayRecord
     5 390, arrayRecord 5 397, array 5 404, exprRecord 5 410, arrayRecord 5 419, need 5 222 [c
     100, c 166, c 300, c 283, c 370, c 252, c 249, c 271, c 262, c 277, c 265, c 268, c 274, c
     280, c 309, c 328, c 246, c 319], need 5 223 [c 100, c 166, c 286, c 233, c 335, c 293, c
     198, c 240, c 322, c 303, c 223, c 376, c 312, c 255], need 5 15 [c 157, c 205, c 419],
     need 5 257 [c 100, c 166, k 1, k 0, c 230, c 157, c 410], need 5 181 [c 410, c 376, c 370,
     (c 370 +ₑ c 380) +ₑ c 401, k 1], need 5 15 [c 410, c 214, c 93], need 5 46 [c 107, c 376, k
     0], need 5 286 [c 100, c 166, c 107, c 373, c 131], need 5 198 [c 93, c 373, c 342], need 5
     182 [c 342, c 376, c 370, (c 370 +ₑ c 380) +ₑ c 401, k 0, k 0], need 5 197 [c 93, c 373, c
     150], need 5 196 [c 150, (c 370 +ₑ c 380) +ₑ c 401, k 0], need 5 189 [c 150, (c 370 +ₑ c
     380) +ₑ c 401, k 0], need 5 275 [c 100, c 166, c 397, (c 370 +ₑ c 380) +ₑ c 401, k 0], need
     5 281 [c 100, c 166, (c 370 +ₑ c 380) +ₑ c 401, c 107, c 404, c 150, c 367, c 138], need 5
     61 [c 214, c 150, c 352], need 5 274 [c 100, c 166, c 86, c 352, k 0], need 5 8 [c 178, k
     0, c 169], need 5 305 [c 150, c 370 +ₑ c 380, k 0, k 0], need 5 273 [c 100, c 166, c 195, c
     361, c 86, c 397, c 390, c 383, c 404, c 150, c 178, c 185]]
    [natural 5 147, natural 5 166, natural 5 192, natural 5 195, natural 5 230, natural 5 246,
     natural 5 249, natural 5 252, natural 5 262, natural 5 265, natural 5 268, natural 5 271,
     natural 5 274, natural 5 277, natural 5 280, natural 5 283, natural 5 300, natural 5 309,
     natural 5 319, natural 5 349, natural 5 361, natural 5 364, natural 5 367, natural 5 370,
     natural 5 373, ⟨c 5, (k (-1) +ₑ c 361 *ₑ k (-1)) +ₑ c 364, 426, 427⟩, ⟨c 5, (k (-1) +ₑ c
     192) +ₑ c 195 *ₑ k (-1), 428, 429⟩]

/-- `np-walk-cont-let-flat`. act 86, args 93, block 100, bz 107, c 116, cs 140, cty 147, dep 156,
ds 159, e 166, first 175, g0 178, g_n 187, g_t 194, h 201, h_prime 204, hchs 207, hd 214, head
223, helim 232, hh 239, hholes 242, hidlv 249, hisprop 255, hk 258, hlarge 261, hmapps 264, hnaux
271, hncls 274, hnminors 277, hnrecs 280, hnrules 283, hnslots 286, hntbls 289, hnu 292, hparams
295, hphs 302, hq 309, hreclv 312, hrecpre 318, hrecs 321, hrecursive 328, hshlv 331, hsort 337,
hth 344, idx 351, kb 358, keyt 361, lty 370, m 379, n 382, n_i 385, n_p 388, n_pc 391, names 394,
nil 401, p_b 408, p_h 415, p_k 422, us 429, v 435, w 444, xargs 453. -/
def contLetFlat := member 244 6 475 270 [c 100, c 175, c 201, c 382, c 86, c 422, c 415, c 408, c 156, c 358, c 166, k 5 +ₑ c 464 *ₑ k (-1), c 444]
    [on 6 (c 87), eq 6 167 (k 7), eq 6 168 (c 370), eq 6 169 (c 435), eq 6 170 (c 107), on 6 (c
     108), on 6 (c 109), eq 6 215 (k 3), eq 6 216 (c 116), eq 6 217 (c 429), eq 6 224 (k 3), eq
     6 225 (c 116), eq 6 226 (c 429), eq 6 97 (c 385 +ₑ c 391), eq 6 179 (k 3), eq 6 180 (c
     116), on 6 (c 402), on 6 (c 358 *ₑ c 464), on 6 (c 358 *ₑ c 465 -ₑ (k 1 +ₑ c 464 *ₑ k
     (-1)))]
    [arrayRecord 6 86, arrayRecord 6 93, arrayRecord 6 100, exprRecord 6 107, need 6 7
     ((List.range' 116 24).map c), arrayRecord 6 140, exprRecord 6 147, arrayRecord 6 159,
     exprRecord 6 166, exprRecord 6 178, arrayRecord 6 187, arrayRecord 6 194, arrayRecord 6
     207, exprRecord 6 214, exprRecord 6 223, level 6 232, arrayRecord 6 242, array 6 249,
     arrayRecord 6 264, arrayRecord 6 295, arrayRecord 6 302, array 6 312, arrayRecord 6 321,
     array 6 331, level 6 337, arrayRecord 6 344, arrayRecord 6 351, exprRecord 6 361,
     exprRecord 6 370, arrayRecord 6 394, arrayRecord 6 401, arrayRecord 6 408, arrayRecord 6
     415, arrayRecord 6 422, array 6 429, exprRecord 6 435, exprRecord 6 444, arrayRecord 6 453,
     need 6 222 [c 100, c 175, c 309, c 292, c 388, c 261, c 258, c 280, c 271, c 286, c 274, c
     277, c 283, c 289, c 318, c 337, c 255, c 328], need 6 223 [c 100, c 175, c 295, c 242, c
     344, c 302, c 207, c 249, c 331, c 312, c 232, c 394, c 321, c 264], need 6 15 [c 435, c
     214, c 453], need 6 257 [c 100, c 175, k 1, k 0, c 239, c 166, c 444], need 6 181 [c 444, c
     394, c 388, (c 388 +ₑ c 398) +ₑ c 426, k 1], need 6 15 [c 444, c 223, c 93], need 6 46 [c
     116, c 394, k 0], need 6 286 [c 100, c 175, c 116, c 391, c 140], need 6 198 [c 93, c 391,
     c 351], need 6 182 [c 351, c 394, c 388, (c 388 +ₑ c 398) +ₑ c 426, k 0, k 0], need 6 197
     [c 93, c 391, c 159], need 6 196 [c 159, (c 388 +ₑ c 398) +ₑ c 426, k 0], need 6 189 [c
     159, (c 388 +ₑ c 398) +ₑ c 426, k 0], need 6 275 [c 100, c 175, c 422, (c 388 +ₑ c 398) +ₑ
     c 426, k 0], need 6 281 [c 100, c 175, (c 388 +ₑ c 398) +ₑ c 426, c 116, c 429, c 159, c
     385, c 147], need 6 61 [c 223, c 159, c 361], need 6 274 [c 100, c 175, c 86, c 361, k 0],
     need 6 8 [c 187, k 0, c 178], need 6 305 [c 159, c 388 +ₑ c 398, k 0, k 1], need 6 273 [c
     100, c 175, c 204, c 379, c 86, c 401, c 401, c 401, c 429, c 159, c 187, c 194]]
    [natural 6 156, natural 6 175, natural 6 201, natural 6 204, natural 6 239, natural 6 255,
     natural 6 258, natural 6 261, natural 6 271, natural 6 274, natural 6 277, natural 6 280,
     natural 6 283, natural 6 286, natural 6 289, natural 6 292, natural 6 309, natural 6 318,
     natural 6 328, natural 6 358, natural 6 379, natural 6 382, natural 6 385, natural 6 388,
     natural 6 391, ⟨c 6, (k (-1) +ₑ c 379 *ₑ k (-1)) +ₑ c 382, 460, 461⟩, ⟨c 6, (k (-1) +ₑ c
     201) +ₑ c 204 *ₑ k (-1), 462, 463⟩]

/-- `np-walk-cont-let-stack`. act 86, args 93, block 100, bz 107, c 116, cs 140, cty 147, dep 156,
ds 159, e 166, first 175, g0 178, g_n 187, g_t 194, h 201, h_prime 204, hchs 207, hd 214, head
223, helim 232, hh 239, hholes 242, hidlv 249, hisprop 255, hk 258, hlarge 261, hmapps 264, hnaux
271, hncls 274, hnminors 277, hnrecs 280, hnrules 283, hnslots 286, hntbls 289, hnu 292, hparams
295, hphs 302, hq 309, hreclv 312, hrecpre 318, hrecs 321, hrecursive 328, hshlv 331, hsort 337,
hth 344, idx 351, kb 358, keyt 361, lty 370, m 379, n 382, n_i 385, n_p 388, n_pc 391, names 394,
p_b 401, p_h 408, p_k 415, us 422, v 428, w 437, xargs 446. -/
def contLetStack := member 244 7 476 270 [c 100, c 175, c 201, c 382, c 86, c 415, c 408, c 401, c 156, c 358, c 166, k 5 +ₑ c 457 *ₑ k (-1), c 437]
    [on 7 (c 87), eq 7 167 (k 7), eq 7 168 (c 370), eq 7 169 (c 428), eq 7 170 (c 107), on 7 (c
     108), on 7 (c 109), eq 7 215 (k 3), eq 7 216 (c 116), eq 7 217 (c 422), eq 7 224 (k 3), eq
     7 225 (c 116), eq 7 226 (c 422), eq 7 97 (c 385 +ₑ c 391), eq 7 179 (k 3), eq 7 180 (c
     116), on 7 (c 358 *ₑ c 457), on 7 (c 358 *ₑ c 458 -ₑ (k 1 +ₑ c 457 *ₑ k (-1)))]
    [arrayRecord 7 86, arrayRecord 7 93, arrayRecord 7 100, exprRecord 7 107, need 7 7
     ((List.range' 116 24).map c), arrayRecord 7 140, exprRecord 7 147, arrayRecord 7 159,
     exprRecord 7 166, exprRecord 7 178, arrayRecord 7 187, arrayRecord 7 194, arrayRecord 7
     207, exprRecord 7 214, exprRecord 7 223, level 7 232, arrayRecord 7 242, array 7 249,
     arrayRecord 7 264, arrayRecord 7 295, arrayRecord 7 302, array 7 312, arrayRecord 7 321,
     array 7 331, level 7 337, arrayRecord 7 344, arrayRecord 7 351, exprRecord 7 361,
     exprRecord 7 370, arrayRecord 7 394, arrayRecord 7 401, arrayRecord 7 408, arrayRecord 7
     415, array 7 422, exprRecord 7 428, exprRecord 7 437, arrayRecord 7 446, need 7 222 [c 100,
     c 175, c 309, c 292, c 388, c 261, c 258, c 280, c 271, c 286, c 274, c 277, c 283, c 289,
     c 318, c 337, c 255, c 328], need 7 223 [c 100, c 175, c 295, c 242, c 344, c 302, c 207, c
     249, c 331, c 312, c 232, c 394, c 321, c 264], need 7 15 [c 428, c 214, c 446], need 7 257
     [c 100, c 175, k 1, k 0, c 239, c 166, c 437], need 7 181 [c 437, c 394, c 388, (c 388 +ₑ c
     398) +ₑ c 419, k 1], need 7 15 [c 437, c 223, c 93], need 7 46 [c 116, c 394, k 0], need 7
     286 [c 100, c 175, c 116, c 391, c 140], need 7 198 [c 93, c 391, c 351], need 7 182 [c
     351, c 394, c 388, (c 388 +ₑ c 398) +ₑ c 419, k 0, k 0], need 7 197 [c 93, c 391, c 159],
     need 7 196 [c 159, (c 388 +ₑ c 398) +ₑ c 419, k 0], need 7 189 [c 159, (c 388 +ₑ c 398) +ₑ
     c 419, k 0], need 7 275 [c 100, c 175, c 415, (c 388 +ₑ c 398) +ₑ c 419, k 0], need 7 281
     [c 100, c 175, (c 388 +ₑ c 398) +ₑ c 419, c 116, c 422, c 159, c 385, c 147], need 7 61 [c
     223, c 159, c 361], need 7 274 [c 100, c 175, c 86, c 361, k 0], need 7 8 [c 187, k 0, c
     178], need 7 305 [c 159, c 388 +ₑ c 398, k 0, k 0], need 7 273 [c 100, c 175, c 204, c 379,
     c 86, c 415, c 408, c 401, c 422, c 159, c 187, c 194]]
    [natural 7 156, natural 7 175, natural 7 201, natural 7 204, natural 7 239, natural 7 255,
     natural 7 258, natural 7 261, natural 7 271, natural 7 274, natural 7 277, natural 7 280,
     natural 7 283, natural 7 286, natural 7 289, natural 7 292, natural 7 309, natural 7 318,
     natural 7 328, natural 7 358, natural 7 379, natural 7 382, natural 7 385, natural 7 388,
     natural 7 391, ⟨c 7, (k (-1) +ₑ c 379 *ₑ k (-1)) +ₑ c 382, 453, 454⟩, ⟨c 7, (k (-1) +ₑ c
     201) +ₑ c 204 *ₑ k (-1), 455, 456⟩]

/-- `np-walk-fvball-nil`. d 86, j 89, res 92, xs 95. -/
def fvbNil := member 244 8 477 305 [c 95, c 86, c 89, c 92]
    [eq 8 89 (c 99), eq 8 92 (k 1)]
    [arrayRecord 8 95]
    [natural 8 86, natural 8 89, natural 8 92]

/-- `np-walk-fvball-cons`. a 86, d 95, j 98, res 101, res_prime 104, xs 107. -/
def fvbCons := member 244 9 478 305 [c 107, c 95, c 98, c 101]
    [on 9 (c 114 *ₑ (k (-1) +ₑ c 114)), eq 9 114 (c 115), on 9 (c 115 *ₑ (k (-1) +ₑ c 115)), on
     9 ((k 1 +ₑ c 115 *ₑ k (-1)) *ₑ (c 115 *ₑ k (-1))), on 9 ((k 1 +ₑ c 114 *ₑ k (-1)) *ₑ c 104
     -ₑ c 120), eq 9 101 (c 120)]
    [exprRecord 9 86, arrayRecord 9 107, need 9 8 [c 107, c 98, c 86], need 9 305 [c 107, c 95,
     k 1 +ₑ c 98, c 104]]
    [natural 9 95, natural 9 98, natural 9 101, natural 9 104, ⟨c 9 *ₑ c 115, (k (-1) +ₑ c 92)
     +ₑ c 95 *ₑ k (-1), 116, 117⟩, ⟨c 9 *ₑ (k 1 +ₑ c 115 *ₑ k (-1)), c 92 *ₑ k (-1) +ₑ c 95,
     118, 119⟩]

/-- `np-walk-frame`. act 86, act_prime 93, all 100, bases 107, block 114, bs 121, cs 128, cs0 135,
ds 142, ed 149, first 156, g0 159, g_n 168, g_t 175, h 182, h_prime 185, hc 188, hchs 212, helim
219, hholes 226, hidlv 233, hisprop 239, hk 242, hlarge 245, hmapps 248, hnaux 255, hncls 258,
hnminors 261, hnrecs 264, hnrules 267, hnslots 270, hntbls 273, hnu 276, holes 279, hparams 286,
hphs 293, hq 300, hreclv 303, hrecpre 309, hrecs 312, hrecursive 319, hshlv 322, hsort 328, hth
335, keys 342, lnil 349, m 355, mates 358, n 365, n_p 368, names 371, nil 378, p_b 385, p_b_prime
392, p_h 399, p_h_prime 406, p_k 413, p_k_prime 420, single 427, us 434, v_arity 440, v_ctors 443,
v_n_idx 450, v_nparams 453, v_ty 456. -/
def frame := member 244 10 479 273 [c 114, c 156, c 182, c 365, c 86, c 413, c 399, c 385, c 434, c 142, c 168, c 175]
    [eq 10 172 (c 179), eq 10 169 (k 1), eq 10 160 (k 3), eq 10 161 (c 188), on 10 (c 379), eq
     10 428 (k 1), eq 10 429 (c 378), eq 10 430 (c 159), on 10 (c 350)]
    [arrayRecord 10 86, arrayRecord 10 93, arrayRecord 10 100, arrayRecord 10 107, arrayRecord
     10 114, arrayRecord 10 121, arrayRecord 10 128, arrayRecord 10 135, arrayRecord 10 142,
     arrayRecord 10 149, exprRecord 10 159, arrayRecord 10 168, arrayRecord 10 175, need 10 7
     ((List.range' 188 24).map c), arrayRecord 10 212, level 10 219, arrayRecord 10 226, array
     10 233, arrayRecord 10 248, arrayRecord 10 279, arrayRecord 10 286, arrayRecord 10 293,
     array 10 303, arrayRecord 10 312, array 10 322, level 10 328, arrayRecord 10 335,
     arrayRecord 10 342, array 10 349, arrayRecord 10 358, arrayRecord 10 371, arrayRecord 10
     378, arrayRecord 10 385, arrayRecord 10 392, arrayRecord 10 399, arrayRecord 10 406,
     arrayRecord 10 413, arrayRecord 10 420, arrayRecord 10 427, array 10 434, arrayRecord 10
     443, exprRecord 10 456, need 10 222 [c 114, c 156, c 300, c 276, c 368, c 245, c 242, c
     264, c 255, c 270, c 258, c 261, c 267, c 273, c 309, c 328, c 239, c 319], need 10 223 [c
     114, c 156, c 286, c 226, c 335, c 293, c 212, c 233, c 322, c 303, c 219, c 371, c 312, c
     248], need 10 8 [c 168, k 0, c 159], need 10 46 [c 188, c 371, k 0], need 10 286 [c 114, c
     156, c 188, c 146, c 135], need 10 276 [c 114, c 156, (c 368 +ₑ c 375) +ₑ c 417, c 434, c
     142, c 168, c 175, k 0], need 10 241 [c 114, c 156, k 0, c 188, c 440, c 456, c 453, c 450,
     c 100, c 443], need 10 288 [c 114, c 156, c 188, c 100, c 104, c 121], need 10 108 [c 121,
     c 149], need 10 306 [c 149, c 188, k 0, c 358], need 10 60 [c 427, c 358, c 168], need 10
     287 [c 114, c 156, c 146, c 168, k 0, c 128], need 10 277 [c 114, c 156, (c 368 +ₑ c 375)
     +ₑ c 417, c 434, c 142, c 168, c 175, k 0, c 342, c 279, c 107], need 10 175 [k 12, (c 368
     +ₑ c 375) +ₑ c 417, k 0, k 0, c 378, c 349, c 175, c 279], need 10 60 [c 342, c 86, c 93],
     need 10 60 [c 413, c 342, c 420], need 10 60 [c 399, c 279, c 406], need 10 60 [c 385, c
     107, c 392], need 10 272 [c 114, c 156, c 185, c 355, c 93, c 420, c 406, c 392, ((c 172 +ₑ
     c 368) +ₑ c 375) +ₑ c 417, c 434, c 142, c 168, c 279, c 128, k 0]]
    [natural 10 156, natural 10 182, natural 10 185, natural 10 239, natural 10 242, natural 10
     245, natural 10 255, natural 10 258, natural 10 261, natural 10 264, natural 10 267,
     natural 10 270, natural 10 273, natural 10 276, natural 10 300, natural 10 309, natural 10
     319, natural 10 355, natural 10 365, natural 10 368, natural 10 440, natural 10 450,
     natural 10 453, ⟨c 10, c 355 *ₑ k (-1) +ₑ c 365, 465, 466⟩, ⟨c 10, (k (-1) +ₑ c 182) +ₑ c
     185 *ₑ k (-1), 467, 468⟩]

/-- `np-walk-ctors-nil`. act 86, block 93, cnames 100, cs 107, ds 114, first 121, from 124, h 127,
hi 130, holes 133, n 140, p_b 143, p_h 150, p_k 157, us 164. -/
def ctorsNil := member 244 11 480 272 [c 93, c 121, c 127, c 140, c 86, c 157, c 150, c 143, c 130, c 164, c 114, c 100, c 133, c 107, c 124]
    [eq 11 124 (c 111)]
    [arrayRecord 11 86, arrayRecord 11 93, arrayRecord 11 100, arrayRecord 11 107, arrayRecord
     11 114, arrayRecord 11 133, arrayRecord 11 143, arrayRecord 11 150, arrayRecord 11 157,
     array 11 164]
    [natural 11 121, natural 11 124, natural 11 127, natural 11 130, natural 11 140]

/-- `np-walk-ctors-cons`. act 86, block 93, cnames 100, crest 107, cs 116, cur 123, ds 132,
f_arity 139, f_np 142, f_ty 145, first 154, from 157, h 160, h1 163, h2 166, hchs 169, helim 176,
hholes 183, hi 190, hidlv 193, hinf 199, hisprop 202, hk 205, hlarge 208, hmapps 211, hnaux 218,
hncls 221, hnminors 224, hnrecs 227, hnrules 230, hnslots 233, hntbls 236, hnu 239, holes 242,
hparams 249, hphs 256, hq 263, hreclv 266, hrecpre 272, hrecs 275, hrecursive 282, hshlv 285,
hsort 291, hth 298, k 305, ks 329, m1 336, m2 339, n 342, n_p 345, names 348, nds 355, nf 362, p_b
365, p_h 372, p_k 379, rargs 386, rds 393, rhead 400, rty 409, ssv 418, sv 427, ti 434, us 443, x
449. -/
def ctorsCons := member 244 12 481 272 [c 93, c 154, c 160, c 342, c 86, c 379, c 372, c 365, c 190, c 443, c 132, c 100, c 242, c 116, c 157]
    [eq 12 450 (k 3), eq 12 451 (c 305), eq 12 419 (k 2), eq 12 420 (c 427), eq 12 401 (k 1)]
    [arrayRecord 12 86, arrayRecord 12 93, arrayRecord 12 100, exprRecord 12 107, arrayRecord 12
     116, exprRecord 12 123, arrayRecord 12 132, exprRecord 12 145, arrayRecord 12 169, level 12
     176, arrayRecord 12 183, array 12 193, arrayRecord 12 211, arrayRecord 12 242, arrayRecord
     12 249, arrayRecord 12 256, array 12 266, arrayRecord 12 275, array 12 285, level 12 291,
     arrayRecord 12 298, need 12 7 ((List.range' 305 24).map c), arrayRecord 12 329, arrayRecord
     12 348, arrayRecord 12 355, arrayRecord 12 365, arrayRecord 12 372, arrayRecord 12 379,
     arrayRecord 12 386, arrayRecord 12 393, exprRecord 12 400, exprRecord 12 409, exprRecord 12
     418, level 12 427, exprRecord 12 434, array 12 443, exprRecord 12 449, need 12 222 [c 93, c
     154, c 263, c 239, c 345, c 208, c 205, c 227, c 218, c 233, c 221, c 224, c 230, c 236, c
     272, c 291, c 202, c 282], need 12 223 [c 93, c 154, c 249, c 183, c 298, c 256, c 169, c
     193, c 285, c 266, c 176, c 348, c 275, c 211], need 12 8 [c 116, c 157, c 449], need 12
     245 [c 93, c 154, c 305, c 139, c 145, c 142, c 362], need 12 174 [c 145, c 443, c 434],
     need 12 289 [c 93, c 154, c 100, c 443, c 132, c 242, c 434, c 107], need 12 253 [c 93, c
     154, k 1, c 199, c 190, c 107, c 418], need 12 291 [c 93, c 154, c 379, c 372, c 365, c
     190, c 443, c 132, c 305, c 355, c 123, c 393, c 409], need 12 307 [c 93, c 154, c 305, c
     443, c 393, c 409], need 12 271 [c 93, c 154, c 163, c 336, c 86, c 379, c 372, c 365, c
     190, c 362, k 0, c 107, c 329, c 355, c 123], need 12 278 [c 93, c 154, c 190, c 329, c
     355, c 123, k 0], need 12 15 [c 123, c 400, c 386], need 12 182 [c 386, c 348, c 345, c
     190, k 0, k 0], need 12 272 [c 93, c 154, c 166, c 339, c 86, c 379, c 372, c 365, c 190, c
     443, c 132, c 100, c 242, c 116, k 1 +ₑ c 157]]
    [natural 12 139, natural 12 142, natural 12 154, natural 12 157, natural 12 160, natural 12
     163, natural 12 166, natural 12 190, natural 12 199, natural 12 202, natural 12 205,
     natural 12 208, natural 12 218, natural 12 221, natural 12 224, natural 12 227, natural 12
     230, natural 12 233, natural 12 236, natural 12 239, natural 12 263, natural 12 272,
     natural 12 282, natural 12 336, natural 12 339, natural 12 342, natural 12 345, natural 12
     362, ⟨c 12, c 139 *ₑ k (-1) +ₑ c 447, 458, 459⟩, ⟨c 12, c 336 *ₑ k (-1) +ₑ c 342, 460,
     461⟩, ⟨c 12, (k (-1) +ₑ c 160) +ₑ c 163 *ₑ k (-1), 462, 463⟩, ⟨c 12, c 339 *ₑ k (-1) +ₑ c
     342, 464, 465⟩, ⟨c 12, (k (-1) +ₑ c 160) +ₑ c 166 *ₑ k (-1), 466, 467⟩]

/-- `np-walk-tele-nil`. act 86, base 93, block 96, cur 103, first 112, h 115, j 118, ks 121, n
128, n_f 131, nds 134, p_b 141, p_h 148, p_k 155. -/
def teleNil := member 244 13 482 271 [c 96, c 112, c 115, c 128, c 86, c 155, c 148, c 141, c 93, k 0, c 118, c 103, c 121, c 134, c 103]
    [on 13 (c 131), on 13 (c 122), on 13 (c 135)]
    [arrayRecord 13 86, arrayRecord 13 96, exprRecord 13 103, arrayRecord 13 121, arrayRecord 13
     134, arrayRecord 13 141, arrayRecord 13 148, arrayRecord 13 155]
    [natural 13 93, natural 13 112, natural 13 115, natural 13 118, natural 13 128, natural 13
     131]

/-- `np-walk-tele-cons`. a 86, act 95, b 102, b_prime 111, base 120, block 123, code 130, cur 133,
first 142, fv 145, h 154, h1 157, h3 160, j 163, kc 166, ks 175, ks_rest 182, m1 189, m3 192, n
195, n_rest 198, nd 201, nds 210, nds_rest 217, nil 224, p_b 231, p_h 238, p_k 245, res 252, sk
261, sn 268. -/
def teleCons := member 244 14 483 271 [c 123, c 142, c 154, c 195, c 95, c 245, c 238, c 231, c 120, k 1 +ₑ c 198, c 163, c 133, c 175, c 210, c 252]
    [eq 14 134 (k 6), eq 14 135 (c 86), eq 14 136 (c 102), eq 14 146 (k 1), eq 14 147 (c 120 +ₑ
     c 163), eq 14 148 (c 86), on 14 (c 225), on 14 (c 167), eq 14 168 (c 130), eq 14 262 (k 1),
     eq 14 263 (c 224), eq 14 264 (c 166), eq 14 269 (k 1), eq 14 270 (c 224), eq 14 271 (c
     201)]
    [exprRecord 14 86, arrayRecord 14 95, exprRecord 14 102, exprRecord 14 111, arrayRecord 14
     123, exprRecord 14 133, exprRecord 14 145, exprRecord 14 166, arrayRecord 14 175,
     arrayRecord 14 182, exprRecord 14 201, arrayRecord 14 210, arrayRecord 14 217, arrayRecord
     14 224, arrayRecord 14 231, arrayRecord 14 238, arrayRecord 14 245, exprRecord 14 252,
     arrayRecord 14 261, arrayRecord 14 268, need 14 270 [c 123, c 142, c 157, c 189, c 95, c
     245, c 238, c 231, c 120 +ₑ c 163, k 0, c 86, c 130, c 201], need 14 165 [c 102, c 145, k
     0, c 111], need 14 271 [c 123, c 142, c 160, c 192, c 95, c 245, c 238, c 231, c 120, c
     198, k 1 +ₑ c 163, c 111, c 182, c 217, c 252], need 14 60 [c 261, c 182, c 175], need 14
     60 [c 268, c 217, c 210]]
    [natural 14 120, natural 14 130, natural 14 142, natural 14 154, natural 14 157, natural 14
     160, natural 14 163, natural 14 189, natural 14 192, natural 14 195, natural 14 198, ⟨c 14,
     c 189 *ₑ k (-1) +ₑ c 195, 275, 276⟩, ⟨c 14, (k (-1) +ₑ c 154) +ₑ c 157 *ₑ k (-1), 277,
     278⟩, ⟨c 14, c 192 *ₑ k (-1) +ₑ c 195, 279, 280⟩, ⟨c 14, (k (-1) +ₑ c 154) +ₑ c 160 *ₑ k
     (-1), 281, 282⟩]

/-- `np-walk-notin-nil`. act 86, block 93, first 100, j 103, key 106. -/
def notinNil := member 244 15 484 274 [c 93, c 100, c 86, c 106, c 103]
    [eq 15 103 (c 90)]
    [arrayRecord 15 86, arrayRecord 15 93, exprRecord 15 106]
    [natural 15 100, natural 15 103]

/-- `np-walk-notin-cons`. act 86, block 93, first 100, j 103, key 106, x 115. -/
def notinCons := member 244 16 485 274 [c 93, c 100, c 86, c 106, c 103]
    []
    [arrayRecord 16 86, arrayRecord 16 93, exprRecord 16 106, exprRecord 16 115, need 16 8 [c
     86, c 103, c 115], need 16 193 [c 106, c 115], need 16 274 [c 93, c 100, c 86, c 106, k 1
     +ₑ c 103]]
    [natural 16 100, natural 16 103]

/-- `np-walk-progscoped-nil`. block 86, d 93, first 96, j 99, p_k 102. -/
def progNil := member 244 17 486 275 [c 86, c 96, c 102, c 93, c 99]
    [eq 17 99 (c 106)]
    [arrayRecord 17 86, arrayRecord 17 102]
    [natural 17 93, natural 17 96, natural 17 99]

/-- `np-walk-progscoped-cons`. args 86, block 93, d 100, first 103, head 106, j 115, kt 118, p_k
127. -/
def progCons := member 244 18 487 275 [c 93, c 103, c 127, c 100, c 115]
    []
    [arrayRecord 18 86, arrayRecord 18 93, exprRecord 18 106, exprRecord 18 118, arrayRecord 18
     127, need 18 8 [c 127, c 115, c 118], need 18 15 [c 118, c 106, c 86], need 18 189 [c 86, c
     100, k 0], need 18 275 [c 93, c 103, c 127, c 100, k 1 +ₑ c 115]]
    [natural 18 100, natural 18 103, natural 18 115]

/-- `np-walk-grpcheck-nil`. block 86, ds 93, first 100, g_n 103, g_t 110, hi_p 117, j 120, us 123.
-/
def grpNil := member 244 19 488 276 [c 86, c 100, c 117, c 123, c 93, c 103, c 110, c 120]
    [eq 19 120 (c 107)]
    [arrayRecord 19 86, arrayRecord 19 93, arrayRecord 19 103, arrayRecord 19 110, array 19 123]
    [natural 19 100, natural 19 117, natural 19 120]

/-- `np-walk-grpcheck-step-head`. block 86, cj 93, ds 117, first 124, g_n 127, g_t 134, gj 141,
hi_p 150, j 153, n_i 156, tj 159, tl 168, us 175. -/
def grpHead := member 244 20 489 276 [c 86, c 124, c 150, c 175, c 117, c 127, c 134, c 153]
    [eq 20 142 (k 3), eq 20 143 (c 93), on 20 (c 153)]
    [arrayRecord 20 86, need 20 7 ((List.range' 93 24).map c), arrayRecord 20 117, arrayRecord
     20 127, arrayRecord 20 134, exprRecord 20 141, exprRecord 20 159, arrayRecord 20 168, array
     20 175, need 20 8 [c 127, c 153, c 141], need 20 8 [c 134, c 153, c 159], need 20 198 [c
     127, k 1 +ₑ c 153, c 168], need 20 46 [c 93, c 168, k 0], need 20 281 [c 86, c 124, c 150,
     c 93, c 175, c 117, c 156, c 159], need 20 283 [c 86, c 124, c 150, c 93, c 175, c 117],
     need 20 276 [c 86, c 124, c 150, c 175, c 117, c 127, c 134, k 1 +ₑ c 153]]
    [natural 20 124, natural 20 150, natural 20 153, natural 20 156]

/-- `np-walk-grpcheck-step-tail`. all 86, block 93, cj 100, ds 124, first 131, g0 134, g_n 143,
g_t 150, gj 157, hc 166, hi_p 190, j 193, n_i 196, tj 199, tl 208, us 215, v_arity 221, v_ctors
224, v_n_idx 231, v_nparams 234, v_ty 237. -/
def grpTail := member 244 21 490 276 [c 93, c 131, c 190, c 215, c 124, c 143, c 150, c 193]
    [eq 21 158 (k 3), eq 21 159 (c 100), eq 21 135 (k 3), eq 21 136 (c 166)]
    [arrayRecord 21 86, arrayRecord 21 93, need 21 7 ((List.range' 100 24).map c), arrayRecord
     21 124, exprRecord 21 134, arrayRecord 21 143, arrayRecord 21 150, exprRecord 21 157, need
     21 7 ((List.range' 166 24).map c), exprRecord 21 199, arrayRecord 21 208, array 21 215,
     arrayRecord 21 224, exprRecord 21 237, need 21 8 [c 143, c 193, c 157], need 21 8 [c 150, c
     193, c 199], need 21 198 [c 143, k 1 +ₑ c 193, c 208], need 21 46 [c 100, c 208, k 0], need
     21 8 [c 143, k 0, c 134], need 21 241 [c 93, c 131, k 0, c 166, c 221, c 237, c 234, c 231,
     c 86, c 224], need 21 46 [c 100, c 86, k 1], need 21 281 [c 93, c 131, c 190, c 100, c 215,
     c 124, c 196, c 199], need 21 283 [c 93, c 131, c 190, c 100, c 215, c 124], need 21 276 [c
     93, c 131, c 190, c 215, c 124, c 143, c 150, k 1 +ₑ c 193]]
    [natural 21 131, natural 21 190, natural 21 193, natural 21 196, natural 21 221, natural 21
     231, natural 21 234, ⟨c 21, k (-1) +ₑ c 193, 246, 247⟩]

/-- `np-walk-grpnews-nil`. bases 86, block 93, ds 100, first 107, g_n 110, g_t 117, hi_p 124,
holes 127, j 134, keys 137, us 144. -/
def newsNil := member 244 22 491 277 [c 93, c 107, c 124, c 144, c 100, c 110, c 117, c 134, c 137, c 127, c 86]
    [eq 22 134 (c 114), on 22 (c 138), on 22 (c 87)]
    [arrayRecord 22 86, arrayRecord 22 93, arrayRecord 22 100, arrayRecord 22 110, arrayRecord
     22 117, arrayRecord 22 127, arrayRecord 22 137, array 22 144]
    [natural 22 107, natural 22 124, natural 22 134]

/-- `np-walk-grpnews-cons`. base 86, bases 95, bases_prime 102, block 109, cj 116, cu 140, ds 149,
first 156, g_n 159, g_t 166, gj 173, hi_p 182, holes 185, j 192, keys 195, keys_prime 202, kt 209,
nil 218, sb 225, sk 232, us 239. -/
def newsCons := member 244 23 492 277 [c 109, c 156, c 182, c 239, c 149, c 159, c 166, c 192, c 195, c 185, c 95]
    [eq 23 174 (k 3), eq 23 175 (c 116), eq 23 141 (k 3), eq 23 142 (c 116), eq 23 143 (c 239),
     on 23 (c 87), eq 23 88 (c 182), on 23 (c 219), eq 23 233 (k 1), eq 23 234 (c 218), eq 23
     235 (c 209), eq 23 226 (k 1), eq 23 227 (c 218), eq 23 228 (c 86)]
    [exprRecord 23 86, arrayRecord 23 95, arrayRecord 23 102, arrayRecord 23 109, need 23 7
     ((List.range' 116 24).map c), exprRecord 23 140, arrayRecord 23 149, arrayRecord 23 159,
     arrayRecord 23 166, exprRecord 23 173, arrayRecord 23 185, arrayRecord 23 195, arrayRecord
     23 202, exprRecord 23 209, arrayRecord 23 218, arrayRecord 23 225, arrayRecord 23 232,
     array 23 239, need 23 8 [c 159, c 192, c 173], need 23 61 [c 140, c 149, c 209], need 23 60
     [c 232, c 202, c 195], need 23 60 [c 225, c 102, c 95], need 23 277 [c 109, c 156, c 182, c
     239, c 149, c 159, c 166, k 1 +ₑ c 192, c 202, c 185, c 102]]
    [natural 23 156, natural 23 182, natural 23 192]

/-- `np-walk-u4-nil`. block 86, cur 93, first 102, hi 105, i 108, ks 111, nds 118. -/
def u4Nil := member 244 24 493 278 [c 86, c 102, c 105, c 111, c 118, c 93, c 108]
    [eq 24 108 (c 115)]
    [arrayRecord 24 86, exprRecord 24 93, arrayRecord 24 111, arrayRecord 24 118]
    [natural 24 102, natural 24 105, natural 24 108]

/-- `np-walk-u4-rec`. block 86, code 93, ct 96, cur 105, first 114, hi 117, i 120, kc 123, ks 132,
nds 139, sbody 146, sds 155. -/
def u4Rec := member 244 25 494 278 [c 86, c 114, c 117, c 132, c 139, c 105, c 120]
    [on 25 (c 124), eq 25 125 (c 93), on 25 (c 93 *ₑ c 162), on 25 (c 93 *ₑ c 163 -ₑ (k 1 +ₑ c
     162 *ₑ k (-1))), on 25 (c 162)]
    [arrayRecord 25 86, exprRecord 25 96, exprRecord 25 105, exprRecord 25 123, arrayRecord 25
     132, arrayRecord 25 139, exprRecord 25 146, arrayRecord 25 155, need 25 8 [c 132, c 120, c
     123], need 25 172 [c 139, k 0, c 117, c 105, c 96], need 25 199 [c 96, k 1 +ₑ c 120, c 155,
     c 146], need 25 186 [c 146, k 0, k 0], need 25 278 [c 86, c 114, c 117, c 132, c 139, c
     105, k 1 +ₑ c 120]]
    [natural 25 93, natural 25 114, natural 25 117, natural 25 120]

/-- `np-walk-u4-rec-short`. block 86, code 93, ct 96, cur 105, first 114, hi 117, i 120, kc 123,
ks 132, nds 139, pds 146, pn 153, pres 156. -/
def u4RecShort := member 244 26 495 278 [c 86, c 114, c 117, c 132, c 139, c 105, c 120]
    [on 26 (c 124), eq 26 125 (c 93), on 26 (c 93 *ₑ c 165), on 26 (c 93 *ₑ c 166 -ₑ (k 1 +ₑ c
     165 *ₑ k (-1))), on 26 (c 165)]
    [arrayRecord 26 86, exprRecord 26 96, exprRecord 26 105, exprRecord 26 123, arrayRecord 26
     132, arrayRecord 26 139, arrayRecord 26 146, exprRecord 26 156, need 26 8 [c 132, c 120, c
     123], need 26 172 [c 139, k 0, c 117, c 105, c 96], need 26 201 [c 96, c 153, c 146, c
     156], need 26 278 [c 86, c 114, c 117, c 132, c 139, c 105, k 1 +ₑ c 120]]
    [natural 26 93, natural 26 114, natural 26 117, natural 26 120, natural 26 153, ⟨c 26, c 120
     +ₑ c 153 *ₑ k (-1), 167, 168⟩]

/-- `np-walk-site-none`. block 86, depth 93, e 96, first 105, fuel 108, hchs 111, helim 118,
hholes 125, hidlv 132, hisprop 138, hk 141, hlarge 144, hmapps 147, hnaux 154, hncls 157, hnminors
160, hnrecs 163, hnrules 166, hnslots 169, hntbls 172, hnu 175, hparams 178, hphs 185, hq 192,
hreclv 195, hrecpre 201, hrecs 204, hrecursive 211, hshlv 214, hsort 220, hth 227, n_p 234, names
237. -/
def siteNone := member 244 27 496 279 [c 86, c 105, c 108, c 93, c 96]
    []
    [arrayRecord 27 86, exprRecord 27 96, arrayRecord 27 111, level 27 118, arrayRecord 27 125,
     array 27 132, arrayRecord 27 147, arrayRecord 27 178, arrayRecord 27 185, array 27 195,
     arrayRecord 27 204, array 27 214, level 27 220, arrayRecord 27 227, arrayRecord 27 237,
     need 27 222 [c 86, c 105, c 192, c 175, c 234, c 144, c 141, c 163, c 154, c 169, c 157, c
     160, c 166, c 172, c 201, c 220, c 138, c 211], need 27 223 [c 86, c 105, c 178, c 125, c
     227, c 185, c 111, c 132, c 214, c 195, c 118, c 237, c 204, c 147], need 27 181 [c 96, c
     237, c 234, c 234 +ₑ c 241, k 0]]
    [natural 27 93, natural 27 105, natural 27 108, natural 27 138, natural 27 141, natural 27
     144, natural 27 154, natural 27 157, natural 27 160, natural 27 163, natural 27 166,
     natural 27 169, natural 27 172, natural 27 175, natural 27 192, natural 27 201, natural 27
     211, natural 27 234, ⟨c 27, k (-1) +ₑ c 108, 244, 245⟩]

/-- `np-walk-site-pi`. b_prime 86, block 95, body 102, depth 111, dom 114, e 123, first 132, fuel
135, fv 138, hchs 147, helim 154, hholes 161, hidlv 168, hisprop 174, hk 177, hlarge 180, hmapps
183, hnaux 190, hncls 193, hnminors 196, hnrecs 199, hnrules 202, hnslots 205, hntbls 208, hnu
211, hparams 214, hphs 221, hq 228, hreclv 231, hrecpre 237, hrecs 240, hrecursive 247, hshlv 250,
hsort 256, hth 263, n_p 270, names 273. -/
def sitePi := member 244 28 497 279 [c 95, c 132, c 135, c 111, c 123]
    [eq 28 124 (k 6), eq 28 125 (c 114), eq 28 126 (c 102), eq 28 139 (k 1), eq 28 140 (c 111),
     eq 28 141 (c 114)]
    [exprRecord 28 86, arrayRecord 28 95, exprRecord 28 102, exprRecord 28 114, exprRecord 28
     123, exprRecord 28 138, arrayRecord 28 147, level 28 154, arrayRecord 28 161, array 28 168,
     arrayRecord 28 183, arrayRecord 28 214, arrayRecord 28 221, array 28 231, arrayRecord 28
     240, array 28 250, level 28 256, arrayRecord 28 263, arrayRecord 28 273, need 28 222 [c 95,
     c 132, c 228, c 211, c 270, c 180, c 177, c 199, c 190, c 205, c 193, c 196, c 202, c 208,
     c 237, c 256, c 174, c 247], need 28 223 [c 95, c 132, c 214, c 161, c 263, c 221, c 147, c
     168, c 250, c 231, c 154, c 273, c 240, c 183], need 28 181 [c 123, c 273, c 270, c 270 +ₑ
     c 277, k 1], need 28 181 [c 114, c 273, c 270, c 270 +ₑ c 277, k 0], need 28 165 [c 102, c
     138, k 0, c 86], need 28 279 [c 95, c 132, k (-1) +ₑ c 135, k 1 +ₑ c 111, c 86]]
    [natural 28 111, natural 28 132, natural 28 135, natural 28 174, natural 28 177, natural 28
     180, natural 28 190, natural 28 193, natural 28 196, natural 28 199, natural 28 202,
     natural 28 205, natural 28 208, natural 28 211, natural 28 228, natural 28 237, natural 28
     247, natural 28 270, ⟨c 28, k (-1) +ₑ c 135, 280, 281⟩]

/-- `np-walk-site-let`. all 86, arity 93, block 96, bz 103, clv 112, cn 118, ctors 142, depth 149,
e 152, first 161, fuel 164, hchs 167, hd 174, helim 183, hholes 190, hidlv 197, hisprop 203, hk
206, hlarge 209, hmapps 212, hnaux 219, hncls 222, hnminors 225, hnrecs 228, hnrules 231, hnslots
234, hntbls 237, hnu 240, hparams 243, hphs 250, hq 257, hreclv 260, hrecpre 266, hrecs 269,
hrecursive 276, hshlv 279, hsort 285, hth 292, lty 299, n_idx 308, n_p 311, names 314, nparams
321, ty 324, v 333, xargs 342. -/
def siteLet := member 244 29 498 279 [c 96, c 161, c 164, c 149, c 152]
    [eq 29 153 (k 7), eq 29 154 (c 299), eq 29 155 (c 333), eq 29 156 (c 103), on 29 (c 104), on
     29 (c 105), eq 29 175 (k 3), eq 29 176 (c 118), eq 29 177 (c 112)]
    [arrayRecord 29 86, arrayRecord 29 96, exprRecord 29 103, array 29 112, need 29 7
     ((List.range' 118 24).map c), arrayRecord 29 142, exprRecord 29 152, arrayRecord 29 167,
     exprRecord 29 174, level 29 183, arrayRecord 29 190, array 29 197, arrayRecord 29 212,
     arrayRecord 29 243, arrayRecord 29 250, array 29 260, arrayRecord 29 269, array 29 279,
     level 29 285, arrayRecord 29 292, exprRecord 29 299, arrayRecord 29 314, exprRecord 29 324,
     exprRecord 29 333, arrayRecord 29 342, need 29 222 [c 96, c 161, c 257, c 240, c 311, c
     209, c 206, c 228, c 219, c 234, c 222, c 225, c 231, c 237, c 266, c 285, c 203, c 276],
     need 29 223 [c 96, c 161, c 243, c 190, c 292, c 250, c 167, c 197, c 279, c 260, c 183, c
     314, c 269, c 212], need 29 181 [c 152, c 314, c 311, c 311 +ₑ c 318, k 1], need 29 15 [c
     333, c 174, c 342], need 29 241 [c 96, c 161, k 0, c 118, c 93, c 324, c 321, c 308, c 86,
     c 142]]
    [natural 29 93, natural 29 149, natural 29 161, natural 29 164, natural 29 203, natural 29
     206, natural 29 209, natural 29 219, natural 29 222, natural 29 225, natural 29 228,
     natural 29 231, natural 29 234, natural 29 237, natural 29 240, natural 29 257, natural 29
     266, natural 29 276, natural 29 308, natural 29 311, natural 29 321, ⟨c 29, k (-1) +ₑ c
     164, 349, 350⟩]

/-- `np-walk-site-fvar`. block 86, bz 93, depth 102, e 105, first 114, fuel 117, hchs 120, hd 127,
helim 136, hholes 143, hi 150, hidlv 153, hisprop 159, hk 162, hlarge 165, hmapps 168, hnaux 175,
hncls 178, hnminors 181, hnrecs 184, hnrules 187, hnslots 190, hntbls 193, hnu 196, hparams 199,
hphs 206, hq 213, hreclv 216, hrecpre 222, hrecs 225, hrecursive 232, hshlv 235, hsort 241, hth
248, hty 255, n_p 264, names 267, xargs 274. -/
def siteFvar := member 244 30 499 279 [c 86, c 114, c 117, c 102, c 105]
    [on 30 ((k (-6) +ₑ c 106) *ₑ c 283), on 30 ((k (-6) +ₑ c 106) *ₑ c 284 -ₑ (k 1 +ₑ c 283 *ₑ k
     (-1))), on 30 (c 283), on 30 ((k (-7) +ₑ c 106) *ₑ c 285), on 30 ((k (-7) +ₑ c 106) *ₑ c
     286 -ₑ (k 1 +ₑ c 285 *ₑ k (-1))), eq 30 285 (c 287), (c 30 *ₑ c 287) *ₑ (c 109 -ₑ c 93), on
     30 (c 287 *ₑ (k (-1) +ₑ c 287)), (c 30 *ₑ c 287) *ₑ c 555, (c 30 *ₑ c 287) *ₑ (c 556 -ₑ (k
     1 +ₑ c 296 *ₑ k (-1))), (c 30 *ₑ c 287) *ₑ c 557, (c 30 *ₑ c 287) *ₑ (c 558 -ₑ (k 1 +ₑ c
     298 *ₑ k (-1))), on 30 (c 296 *ₑ c 298 -ₑ c 300), (c 30 *ₑ c 287) *ₑ c 300, eq 30 128 (k
     1), eq 30 129 (c 150), eq 30 130 (c 255), on 30 (c 288 *ₑ c 296 -ₑ c 555), on 30 (c 288 *ₑ
     c 297 -ₑ c 556), on 30 (c 289 *ₑ c 298 -ₑ c 557), on 30 (c 289 *ₑ c 299 -ₑ c 558)]
    [arrayRecord 30 86, exprRecord 30 93, exprRecord 30 105, arrayRecord 30 120, exprRecord 30
     127, level 30 136, arrayRecord 30 143, array 30 153, arrayRecord 30 168, arrayRecord 30
     199, arrayRecord 30 206, array 30 216, arrayRecord 30 225, array 30 235, level 30 241,
     arrayRecord 30 248, exprRecord 30 255, arrayRecord 30 267, arrayRecord 30 274, need 30 222
     [c 86, c 114, c 213, c 196, c 264, c 165, c 162, c 184, c 175, c 190, c 178, c 181, c 187,
     c 193, c 222, c 241, c 159, c 232], need 30 223 [c 86, c 114, c 199, c 143, c 248, c 206, c
     120, c 153, c 235, c 216, c 136, c 267, c 225, c 168], need 30 181 [c 105, c 267, c 264, c
     264 +ₑ c 271, k 1], ⟨3, [c 93, c 288, c 289, c 290, c 291, c 292, c 293, c 294, c 295], c
     30 *ₑ c 287, 1⟩, need 30 15 [c 105, c 127, c 274]]
    [natural 30 102, natural 30 114, natural 30 117, natural 30 150, natural 30 159, natural 30
     162, natural 30 165, natural 30 175, natural 30 178, natural 30 181, natural 30 184,
     natural 30 187, natural 30 190, natural 30 193, natural 30 196, natural 30 213, natural 30
     222, natural 30 232, natural 30 264, ⟨c 30, k (-1) +ₑ c 117, 281, 282⟩]

/-- `np-walk-site-ind`. all 86, arity 93, block 96, bz 103, clv 112, cn 118, ctors 142, depth 149,
e 152, first 161, fuel 164, hchs 167, hd 174, helim 183, hholes 190, hidlv 197, hisprop 203, hk
206, hlarge 209, hmapps 212, hnaux 219, hncls 222, hnminors 225, hnrecs 228, hnrules 231, hnslots
234, hntbls 237, hnu 240, hparams 243, hphs 250, hq 257, hreclv 260, hrecpre 266, hrecs 269,
hrecursive 276, hshlv 279, hsort 285, hth 292, n_idx 299, n_p 302, names 305, nparams 312, ty 315,
xargs 324. -/
def siteInd := member 244 31 500 279 [c 96, c 161, c 164, c 149, c 152]
    [on 31 ((k (-6) +ₑ c 153) *ₑ c 333), on 31 ((k (-6) +ₑ c 153) *ₑ c 334 -ₑ (k 1 +ₑ c 333 *ₑ k
     (-1))), on 31 (c 333), on 31 ((k (-7) +ₑ c 153) *ₑ c 335), on 31 ((k (-7) +ₑ c 153) *ₑ c
     336 -ₑ (k 1 +ₑ c 335 *ₑ k (-1))), eq 31 335 (c 337), (c 31 *ₑ c 337) *ₑ (c 156 -ₑ c 103),
     on 31 (c 337 *ₑ (k (-1) +ₑ c 337)), (c 31 *ₑ c 337) *ₑ c 555, (c 31 *ₑ c 337) *ₑ (c 556 -ₑ
     (k 1 +ₑ c 346 *ₑ k (-1))), (c 31 *ₑ c 337) *ₑ c 557, (c 31 *ₑ c 337) *ₑ (c 558 -ₑ (k 1 +ₑ c
     348 *ₑ k (-1))), on 31 (c 346 *ₑ c 348 -ₑ c 350), (c 31 *ₑ c 337) *ₑ c 350, eq 31 175 (k
     3), eq 31 176 (c 118), eq 31 177 (c 112), on 31 (c 338 *ₑ c 346 -ₑ c 555), on 31 (c 338 *ₑ
     c 347 -ₑ c 556), on 31 (c 339 *ₑ c 348 -ₑ c 557), on 31 (c 339 *ₑ c 349 -ₑ c 558)]
    [arrayRecord 31 86, arrayRecord 31 96, exprRecord 31 103, array 31 112, need 31 7
     ((List.range' 118 24).map c), arrayRecord 31 142, exprRecord 31 152, arrayRecord 31 167,
     exprRecord 31 174, level 31 183, arrayRecord 31 190, array 31 197, arrayRecord 31 212,
     arrayRecord 31 243, arrayRecord 31 250, array 31 260, arrayRecord 31 269, array 31 279,
     level 31 285, arrayRecord 31 292, arrayRecord 31 305, exprRecord 31 315, arrayRecord 31
     324, need 31 222 [c 96, c 161, c 257, c 240, c 302, c 209, c 206, c 228, c 219, c 234, c
     222, c 225, c 231, c 237, c 266, c 285, c 203, c 276], need 31 223 [c 96, c 161, c 243, c
     190, c 292, c 250, c 167, c 197, c 279, c 260, c 183, c 305, c 269, c 212], need 31 181 [c
     152, c 305, c 302, c 302 +ₑ c 309, k 1], ⟨3, [c 103, c 338, c 339, c 340, c 341, c 342, c
     343, c 344, c 345], c 31 *ₑ c 337, 1⟩, need 31 15 [c 152, c 174, c 324], need 31 241 [c 96,
     c 161, k 0, c 118, c 93, c 315, c 312, c 299, c 86, c 142]]
    [natural 31 93, natural 31 149, natural 31 161, natural 31 164, natural 31 203, natural 31
     206, natural 31 209, natural 31 219, natural 31 222, natural 31 225, natural 31 228,
     natural 31 231, natural 31 234, natural 31 237, natural 31 240, natural 31 257, natural 31
     266, natural 31 276, natural 31 299, natural 31 302, natural 31 312, ⟨c 31, k (-1) +ₑ c
     164, 331, 332⟩]

/-- `np-walk-sites-nil`. block 86, first 93, fuel 96, fvs 99, i 106. -/
def sitesNil := member 244 32 501 280 [c 86, c 93, c 99, c 96, c 106]
    [eq 32 106 (c 103)]
    [arrayRecord 32 86, arrayRecord 32 99]
    [natural 32 93, natural 32 96, natural 32 106]

/-- `np-walk-sites-step`. block 86, first 93, fty 96, fuel 105, fv 108, fvs 117, hchs 124, helim
131, hholes 138, hidlv 145, hisprop 151, hk 154, hlarge 157, hmapps 160, hnaux 167, hncls 170,
hnminors 173, hnrecs 176, hnrules 179, hnslots 182, hntbls 185, hnu 188, hparams 191, hphs 198, hq
205, hreclv 208, hrecpre 214, hrecs 217, hrecursive 224, hshlv 227, hsort 233, hth 240, i 247, n_p
250, names 253. -/
def sitesStep := member 244 33 502 280 [c 86, c 93, c 117, c 105, c 247]
    [eq 33 109 (k 1), eq 33 111 (c 96)]
    [arrayRecord 33 86, exprRecord 33 96, exprRecord 33 108, arrayRecord 33 117, arrayRecord 33
     124, level 33 131, arrayRecord 33 138, array 33 145, arrayRecord 33 160, arrayRecord 33
     191, arrayRecord 33 198, array 33 208, arrayRecord 33 217, array 33 227, level 33 233,
     arrayRecord 33 240, arrayRecord 33 253, need 33 222 [c 86, c 93, c 205, c 188, c 250, c
     157, c 154, c 176, c 167, c 182, c 170, c 173, c 179, c 185, c 214, c 233, c 151, c 224],
     need 33 223 [c 86, c 93, c 191, c 138, c 240, c 198, c 124, c 145, c 227, c 208, c 131, c
     253, c 217, c 160], need 33 8 [c 117, c 247, c 108], need 33 279 [c 86, c 93, c 105, (c 247
     +ₑ c 250) +ₑ c 257, c 96], need 33 280 [c 86, c 93, c 117, c 105, k 1 +ₑ c 247]]
    [natural 33 93, natural 33 105, natural 33 151, natural 33 154, natural 33 157, natural 33
     167, natural 33 170, natural 33 173, natural 33 176, natural 33 179, natural 33 182,
     natural 33 185, natural 33 188, natural 33 205, natural 33 214, natural 33 224, natural 33
     247, natural 33 250]

/-- `np-walk-instlit`. all 86, arity 93, block 96, bs 103, c 110, cres 134, ctors 143, cty 150, ds
159, first 166, fpds 169, fpn 176, fres 179, fs 188, hchs 195, helim 202, hholes 209, hi 216,
hidlv 219, hisprop 225, hk 228, hlarge 231, hmapps 234, hnaux 241, hncls 244, hnminors 247, hnrecs
250, hnrules 253, hnslots 256, hntbls 259, hnu 262, hparams 265, hphs 272, hq 279, hreclv 282,
hrecpre 288, hrecs 291, hrecursive 298, hshlv 301, hsort 307, hth 314, n_i 321, n_idx 324, n_p
327, names 330, nparams 337, s 340, sbody 347, sds 356, ti 363, ty 372, us 381. -/
def instLit := member 244 34 503 281 [c 96, c 166, c 216, c 110, c 381, c 159, c 321, c 150]
    [eq 34 385 (c 93), eq 34 180 (k 2), eq 34 181 (c 188), eq 34 135 (k 2), eq 34 136 (c 340)]
    [arrayRecord 34 86, arrayRecord 34 96, arrayRecord 34 103, need 34 7 ((List.range' 110
     24).map c), exprRecord 34 134, arrayRecord 34 143, exprRecord 34 150, arrayRecord 34 159,
     arrayRecord 34 169, exprRecord 34 179, level 34 188, arrayRecord 34 195, level 34 202,
     arrayRecord 34 209, array 34 219, arrayRecord 34 234, arrayRecord 34 265, arrayRecord 34
     272, array 34 282, arrayRecord 34 291, array 34 301, level 34 307, arrayRecord 34 314,
     arrayRecord 34 330, level 34 340, exprRecord 34 347, arrayRecord 34 356, exprRecord 34 363,
     exprRecord 34 372, array 34 381, need 34 222 [c 96, c 166, c 279, c 262, c 327, c 231, c
     228, c 250, c 241, c 256, c 244, c 247, c 253, c 259, c 288, c 307, c 225, c 298], need 34
     223 [c 96, c 166, c 265, c 209, c 314, c 272, c 195, c 219, c 301, c 282, c 202, c 330, c
     291, c 234], need 34 241 [c 96, c 166, k 0, c 110, c 93, c 372, c 337, c 324, c 86, c 143],
     need 34 201 [c 372, c 176, c 169, c 179], need 34 199 [c 372, c 163, c 356, c 347], need 34
     174 [c 372, c 381, c 363], need 34 203 [c 159, c 363, c 150], need 34 201 [c 150, c 321, c
     103, c 134], need 34 282 [c 96, c 166, c 216, c 103, k 0], need 34 214 [c 340, c 307, k 2]]
    [natural 34 93, natural 34 166, natural 34 176, natural 34 216, natural 34 225, natural 34
     228, natural 34 231, natural 34 241, natural 34 244, natural 34 247, natural 34 250,
     natural 34 253, natural 34 256, natural 34 259, natural 34 262, natural 34 279, natural 34
     288, natural 34 298, natural 34 321, natural 34 324, natural 34 327, natural 34 337]

/-- `np-walk-instbind-nil`. block 86, bs 93, first 100, hi 103, i 106. -/
def bindNil := member 244 35 504 282 [c 86, c 100, c 103, c 93, c 106]
    [eq 35 106 (c 97)]
    [arrayRecord 35 86, arrayRecord 35 93]
    [natural 35 100, natural 35 103, natural 35 106]

/-- `np-walk-instbind-step`. block 86, bs 93, first 100, hchs 103, helim 110, hholes 117, hi 124,
hidlv 127, hisprop 133, hk 136, hlarge 139, hmapps 142, hnaux 149, hncls 152, hnminors 155, hnrecs
158, hnrules 161, hnslots 164, hntbls 167, hnu 170, hparams 173, hphs 180, hq 187, hreclv 190,
hrecpre 196, hrecs 199, hrecursive 206, hshlv 209, hsort 215, hth 222, i 229, n_p 232, names 235,
x 242. -/
def bindStep := member 244 36 505 282 [c 86, c 100, c 124, c 93, c 229]
    []
    [arrayRecord 36 86, arrayRecord 36 93, arrayRecord 36 103, level 36 110, arrayRecord 36 117,
     array 36 127, arrayRecord 36 142, arrayRecord 36 173, arrayRecord 36 180, array 36 190,
     arrayRecord 36 199, array 36 209, level 36 215, arrayRecord 36 222, arrayRecord 36 235,
     exprRecord 36 242, need 36 222 [c 86, c 100, c 187, c 170, c 232, c 139, c 136, c 158, c
     149, c 164, c 152, c 155, c 161, c 167, c 196, c 215, c 133, c 206], need 36 223 [c 86, c
     100, c 173, c 117, c 222, c 180, c 103, c 127, c 209, c 190, c 110, c 235, c 199, c 142],
     need 36 8 [c 93, c 229, c 242], need 36 181 [c 242, c 235, c 232, c 124, k 0], need 36 282
     [c 86, c 100, c 124, c 93, k 1 +ₑ c 229]]
    [natural 36 100, natural 36 124, natural 36 133, natural 36 136, natural 36 139, natural 36
     149, natural 36 152, natural 36 155, natural 36 158, natural 36 161, natural 36 164,
     natural 36 167, natural 36 170, natural 36 187, natural 36 196, natural 36 206, natural 36
     229, natural 36 232]

/-- `np-walk-keyat`. all 86, arity 93, block 96, c 103, ctors 127, d 134, ds 137, first 144, fpds
147, fpn 154, fres 157, fs 166, hs 173, n_idx 176, nparams 179, ti 182, ty 191, us 200. -/
def keyAt := member 244 37 506 283 [c 96, c 144, c 134, c 103, c 200, c 137]
    [eq 37 204 (c 93), eq 37 158 (k 2), eq 37 159 (c 166)]
    [arrayRecord 37 86, arrayRecord 37 96, need 37 7 ((List.range' 103 24).map c), arrayRecord
     37 127, arrayRecord 37 137, arrayRecord 37 147, exprRecord 37 157, level 37 166, exprRecord
     37 182, exprRecord 37 191, array 37 200, need 37 241 [c 96, c 144, k 0, c 103, c 93, c 191,
     c 179, c 176, c 86, c 127], need 37 201 [c 191, c 154, c 147, c 157], need 37 174 [c 191, c
     200, c 182], need 37 254 [c 96, c 144, k 1, c 173, c 134, c 182, c 137, k 0]]
    [natural 37 93, natural 37 134, natural 37 144, natural 37 154, natural 37 173, natural 37
     176, natural 37 179]

/-- `np-walk-groupctors-nil`. acc 86, block 93, first 100, i 103, n_pc 106, names 109. -/
def groupNil := member 244 38 507 287 [c 93, c 100, c 106, c 109, c 103, c 86]
    [eq 38 103 (c 113), on 38 (c 87)]
    [arrayRecord 38 86, arrayRecord 38 93, arrayRecord 38 109]
    [natural 38 100, natural 38 103, natural 38 106]

/-- `np-walk-groupctors-cons-eq`. acc 86, block 93, c 100, first 124, i 127, l 130, n_pc 137,
n_pc_c 140, names 143, rest 150, x 157. -/
def groupEq := member 244 39 508 287 [c 93, c 124, c 137, c 143, c 127, c 86]
    [eq 39 158 (k 3), eq 39 159 (c 100), eq 39 140 (c 137)]
    [arrayRecord 39 86, arrayRecord 39 93, need 39 7 ((List.range' 100 24).map c), arrayRecord
     39 130, arrayRecord 39 143, arrayRecord 39 150, exprRecord 39 157, need 39 8 [c 143, c 127,
     c 157], need 39 286 [c 93, c 124, c 100, c 140, c 130], need 39 287 [c 93, c 124, c 137, c
     143, k 1 +ₑ c 127, c 150], need 39 60 [c 130, c 150, c 86]]
    [natural 39 124, natural 39 127, natural 39 137, natural 39 140]

/-- `np-walk-groupctors-cons-empty`. acc 86, block 93, c 100, first 124, i 127, l 130, n_pc 137,
n_pc_c 140, names 143, rest 150, x 157. -/
def groupEmpty := member 244 40 509 287 [c 93, c 124, c 137, c 143, c 127, c 86]
    [eq 40 158 (k 3), eq 40 159 (c 100), on 40 ((c 137 *ₑ k (-1) +ₑ c 140) *ₑ c 166), on 40 ((c
     137 *ₑ k (-1) +ₑ c 140) *ₑ c 167 -ₑ (k 1 +ₑ c 166 *ₑ k (-1))), on 40 (c 166), on 40 (c
     131)]
    [arrayRecord 40 86, arrayRecord 40 93, need 40 7 ((List.range' 100 24).map c), arrayRecord
     40 130, arrayRecord 40 143, arrayRecord 40 150, exprRecord 40 157, need 40 8 [c 143, c 127,
     c 157], need 40 286 [c 93, c 124, c 100, c 140, c 130], need 40 287 [c 93, c 124, c 137, c
     143, k 1 +ₑ c 127, c 150], need 40 60 [c 130, c 150, c 86]]
    [natural 40 124, natural 40 127, natural 40 137, natural 40 140]

/-- `np-walk-mates-start`. acc 86, all 93, block 100, container 107, first 131. -/
def matesStart := member 244 41 510 288 [c 100, c 131, c 107, c 93, k 0, c 86]
    [on 41 (c 87)]
    [arrayRecord 41 86, arrayRecord 41 93, arrayRecord 41 100, need 41 7 ((List.range' 107
     24).map c)]
    [natural 41 131]

/-- `np-walk-mates-keep`. acc 86, acc_prime 93, all 100, block 107, container 114, first 138, i
141, nil 144, s 151, sx 175, x 182. -/
def matesKeep := member 244 42 511 288 [c 107, c 138, c 114, c 100, k 1 +ₑ c 141, c 93]
    [eq 42 183 (k 3), eq 42 184 (c 151), on 42 (c 145), eq 42 176 (k 1), eq 42 177 (c 144), eq
     42 178 (c 182)]
    [arrayRecord 42 86, arrayRecord 42 93, arrayRecord 42 100, arrayRecord 42 107, need 42 7
     ((List.range' 114 24).map c), arrayRecord 42 144, need 42 7 ((List.range' 151 24).map c),
     arrayRecord 42 175, exprRecord 42 182, need 42 288 [c 107, c 138, c 114, c 100, c 141, c
     86], need 42 8 [c 100, c 141, c 182], need 42 46 [c 151, c 86, k 0], need 42 60 [c 175, c
     86, c 93]]
    [natural 42 138, natural 42 141]

/-- `np-walk-mates-dup`. acc 86, all 93, block 100, container 107, first 131, i 134, s 137, x 161.
-/
def matesDup := member 244 43 512 288 [c 100, c 131, c 107, c 93, k 1 +ₑ c 134, c 86]
    [eq 43 162 (k 3), eq 43 163 (c 137)]
    [arrayRecord 43 86, arrayRecord 43 93, arrayRecord 43 100, need 43 7 ((List.range' 107
     24).map c), need 43 7 ((List.range' 137 24).map c), exprRecord 43 161, need 43 288 [c 100,
     c 131, c 107, c 93, c 134, c 86], need 43 8 [c 93, c 134, c 161], need 43 46 [c 137, c 86,
     k 1]]
    [natural 43 131, natural 43 134]

/-- `np-walk-filterne-nil`. container 86, j 110, out 113, xs 120. -/
def filterNil := member 244 44 513 306 [c 120, c 86, c 110, c 113]
    [eq 44 110 (c 124), on 44 (c 114)]
    [need 44 7 ((List.range' 86 24).map c), arrayRecord 44 113, arrayRecord 44 120]
    [natural 44 110]

/-- `np-walk-filterne-keep`. container 86, j 110, nil 113, out 120, rest 127, s 134, sx 158, x
165, xs 174. -/
def filterKeep := member 244 45 514 306 [c 174, c 86, c 110, c 120]
    [eq 45 166 (k 3), eq 45 167 (c 134), on 45 ((c 86 *ₑ k (-1) +ₑ c 134) *ₑ c 181), on 45 ((c
     86 *ₑ k (-1) +ₑ c 134) *ₑ c 182 -ₑ (k 1 +ₑ c 181 *ₑ k (-1))), on 45 (c 181), on 45 (c 114),
     eq 45 159 (k 1), eq 45 160 (c 113), eq 45 161 (c 165)]
    [need 45 7 ((List.range' 86 24).map c), arrayRecord 45 113, arrayRecord 45 120, arrayRecord
     45 127, need 45 7 ((List.range' 134 24).map c), arrayRecord 45 158, exprRecord 45 165,
     arrayRecord 45 174, need 45 8 [c 174, c 110, c 165], need 45 306 [c 174, c 86, k 1 +ₑ c
     110, c 127], need 45 60 [c 158, c 127, c 120]]
    [natural 45 110]

/-- `np-walk-filterne-drop`. container 86, j 110, out 113, rest 120, s 127, x 151, xs 160. -/
def filterDrop := member 244 46 515 306 [c 160, c 86, c 110, c 113]
    [eq 46 152 (k 3), eq 46 153 (c 127), eq 46 127 (c 86), eq 46 113 (c 120)]
    [need 46 7 ((List.range' 86 24).map c), arrayRecord 46 113, arrayRecord 46 120, need 46 7
     ((List.range' 127 24).map c), exprRecord 46 151, arrayRecord 46 160, need 46 8 [c 160, c
     110, c 151], need 46 306 [c 160, c 86, k 1 +ₑ c 110, c 120]]
    [natural 46 110]

/-- `np-walk-crest`. block 86, cty 93, ds 102, f 109, first 116, holes 119, i1 126, i2 135, names
144, out 151, ph 160, us 167. -/
def crest := member 244 47 516 289 [c 86, c 116, c 144, c 167, c 102, c 119, c 93, c 151]
    [on 47 (c 107), eq 47 164 (c 106)]
    [arrayRecord 47 86, exprRecord 47 93, arrayRecord 47 102, arrayRecord 47 109, arrayRecord 47
     119, exprRecord 47 126, exprRecord 47 135, arrayRecord 47 144, exprRecord 47 151,
     arrayRecord 47 160, array 47 167, need 47 206 [c 160, k 0], need 47 203 [c 160, c 93, c
     126], need 47 179 [c 126, c 144, c 167, k 0, c 106, c 135], need 47 60 [c 102, c 119, c
     109], need 47 176 [c 135, c 109, c 151]]
    [natural 47 116]

/-- `np-walk-u4-ord`. block 27, cur 34, first 43, hi 46, i 49, kc 52, ks 61, nds 68. -/
def u4Ord := member 254 3 133 278 [c 27, c 43, c 46, c 61, c 68, c 34, c 49]
    [on 3 (c 53), on 3 (c 54)]
    [arrayRecord 3 27, exprRecord 3 34, exprRecord 3 52, arrayRecord 3 61, arrayRecord 3 68,
     need 3 8 [c 61, c 49, c 52], need 3 278 [c 27, c 43, c 46, c 61, c 68, c 34, k 1 +ₑ c 49]]
    [natural 3 43, natural 3 46, natural 3 49]

def fieldMembers : List Member := [const, pi, hole, frameHole, contAppFlat, contAppStack, contLetFlat, contLetStack]
def teleMembers : List Member := [teleNil, teleCons]
def ctorsMembers : List Member := [ctorsNil, ctorsCons]
def frameMembers : List Member := [frame]
def notInMembers : List Member := [notinNil, notinCons]
def progScopedMembers : List Member := [progNil, progCons]
def grpCheckMembers : List Member := [grpNil, grpHead, grpTail]
def grpNewsMembers : List Member := [newsNil, newsCons]
def u4Members : List Member := [u4Nil, u4Ord, u4Rec, u4RecShort]
def siteMembers : List Member := [siteNone, sitePi, siteLet, siteFvar, siteInd]
def sitesMembers : List Member := [sitesNil, sitesStep]
def instLitMembers : List Member := [instLit]
def instBindMembers : List Member := [bindNil, bindStep]
def keyAtMembers : List Member := [keyAt]
def groupCtorsMembers : List Member := [groupNil, groupEq, groupEmpty]
def matesMembers : List Member := [matesStart, matesKeep, matesDup]
def crestMembers : List Member := [crest]
def fvbAllMembers : List Member := [fvbNil, fvbCons]
def filterNeMembers : List Member := [filterNil, filterKeep, filterDrop]

def members : List Member :=
  fieldMembers ++ teleMembers ++ ctorsMembers ++ frameMembers ++ notInMembers ++
    progScopedMembers ++ grpCheckMembers ++ grpNewsMembers ++ u4Members ++ siteMembers ++
    sitesMembers ++ instLitMembers ++ instBindMembers ++ keyAtMembers ++ groupCtorsMembers ++
    matesMembers ++ crestMembers ++ fvbAllMembers ++ filterNeMembers

def checkField (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 270 fieldMembers
def checkTele (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 271 teleMembers
def checkCtors (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 272 ctorsMembers
def checkFrame (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 273 frameMembers
def checkNotIn (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 274 notInMembers
def checkProgScoped (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 275 progScopedMembers
def checkGrpCheck (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 276 grpCheckMembers
def checkGrpNews (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 277 grpNewsMembers
def checkU4 (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 278 u4Members
def checkSite (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 279 siteMembers
def checkSites (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 280 sitesMembers
def checkInstLit (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 281 instLitMembers
def checkInstBind (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 282 instBindMembers
def checkKeyAt (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 283 keyAtMembers
def checkGroupCtors (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 287 groupCtorsMembers
def checkMates (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 288 matesMembers
def checkCrest (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 289 crestMembers
def checkFvbAll (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 305 fvbAllMembers
def checkFilterNe (key : OracleCircuit) : Bool := Judgment.Normal.checkBus key 306 filterNeMembers

/-- The routing of the nineteen buses and the layouts of all 49 providers. -/
def checkInventory (key : OracleCircuit) : Bool :=
  checkField key && checkTele key && checkCtors key && checkFrame key && checkNotIn key &&
    checkProgScoped key && checkGrpCheck key && checkGrpNews key && checkU4 key && checkSite key
    && checkSites key && checkInstLit key && checkInstBind key && checkKeyAt key &&
    checkGroupCtors key && checkMates key && checkCrest key && checkFvbAll key && checkFilterNe
    key

end VLean.K.Nested.Walk
