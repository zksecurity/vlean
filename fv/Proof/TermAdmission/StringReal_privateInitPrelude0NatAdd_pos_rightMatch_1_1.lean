import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.StringCertificate.Data
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatWitnessMul
import Proof.TermAdmission.NatWitnessHMul
import Proof.TermAdmission.NatWitnessPow
import Proof.TermAdmission.NatWitnessHPow
import Proof.TermAdmission.NatWitnessNatPow
import Proof.TermAdmission.NatWitnessMod
import Proof.TermAdmission.NatWitnessHMod

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatAdd_pos_rightMatch_1_1
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open CoreSoundness
variable {G : Context}

local syntax "lv" : tactic
local macro_rules | `(tactic| lv) => `(tactic|
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_last [] _ _ rfl
  | exact .lget_last [_] _ _ rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_,_] _ _ rfl
  | exact .lget_prev [_,_] _ _ 0 (by decide) (.lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl))
  | exact .lget_prev [_,_] _ _ 1 (by decide) (.lget_last [_] _ _ rfl)
  | exact .lmax_same _
  | exact .lmax_zero_r _
  | exact .linstls_skip _ _ rfl
  | apply LInstS.linsts_lam <;> try rfl
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_proj <;> try rfl
  | apply LInstS.linsts_let <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstLS.linstls_param
  | apply LInstLS.linstls_succ
  | apply LInstLS.linstls_max <;> first | rfl | decide | skip
  | apply LInstS.linsts_const <;> try rfl
  | refine LInstAS.linstas_snoc [_,_] [_,_] _ _ _ ?_ ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | exact .linstas_nil _
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_)

local macro "exactAbs" : tactic => `(tactic|
  exact bindCorrect _ _ _ _ (by simp [agrees, Expr.fvb]))

private theorem relax {a b : Expr} (h : Core.DefEq G.1 G.2 a b true)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.DefEq G.1 G.2 a b false :=
  baseFull (.defeq_symm a b true false (baseFull (.defeq_symm b a true true h ⟨lb,la,.inr rfl⟩))
    ⟨la,lb,.inl rfl⟩)


private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e31 : Expr := (Expr.pi e1 e1)
private abbrev e44 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e45 : Expr := (Expr.app e44 e7)
private abbrev e46 : Expr := (Expr.app e45 e5)
private abbrev e47 : Expr := (Expr.pi e46 e8)
private abbrev e48 : Expr := (Expr.pi e1 e47)
private abbrev e49 : Expr := (Expr.pi e2 e48)
private abbrev e58 : Expr := (Expr.const 28 [Level.zero])
private abbrev e59 : Expr := (Expr.app e58 e1)
private abbrev e60 : Expr := (Expr.app e59 e5)
private abbrev e61 : Expr := (Expr.pi e1 e60)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e622 : Expr := (Expr.app e7 e612)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e623 : Expr := (Expr.pi e622 e617)
private abbrev e624 : Expr := (Expr.pi e1 e623)
private abbrev e625 : Expr := (Expr.pi e621 e624)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e6124 : Expr := (Expr.pi e28 e624)
private abbrev e645 : Expr := (Expr.const 11 [Level.zero])
private abbrev e6602 : Expr := (Expr.fvar 2 e1)
private abbrev e6792 : Expr := (Expr.fvar 3 e1)
private abbrev e6837 : Expr := (Expr.fvar 6 e1)
private abbrev e6838 : Expr := (Expr.app e32 e6837)
private abbrev e8782 : Expr := (Expr.app e75 e4522)
private abbrev e10741 : Expr := (Expr.fvar 3 e8782)
private abbrev e14492 : Expr := (Expr.pi e4940 e9)
private abbrev e14462 : Expr := (Expr.fvar 1 e4940)
private abbrev e14493 : Expr := (Expr.pi e1 e14492)
private abbrev e2532 : Expr := (Expr.app e75 e612)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2381 : Expr := (Expr.pi e333 e9)
private abbrev e2382 : Expr := (Expr.pi e1 e2381)
private abbrev e2588 : Expr := (Expr.pi e1 e2382)
private abbrev e15268 : Expr := (Expr.fvar 0 e2588)
private abbrev e15102 : Expr := (Expr.pi e2532 e9)
private abbrev e15308 : Expr := (Expr.pi e1 e15102)
private abbrev e15269 : Expr := (Expr.app e15268 e612)
private abbrev e15303 : Expr := (Expr.app e15269 e4522)
private abbrev e15306 : Expr := (Expr.fvar 2 e2532)
private abbrev e15307 : Expr := (Expr.app e15303 e15306)
private abbrev e15304 : Expr := (Expr.app e15303 e5)
private abbrev e15305 : Expr := (Expr.pi e2532 e15304)
private abbrev e15270 : Expr := (Expr.app e15269 e7)
private abbrev e15271 : Expr := (Expr.app e15270 e5)
private abbrev e15272 : Expr := (Expr.pi e2532 e15271)
private abbrev e15273 : Expr := (Expr.pi e1 e15272)
private abbrev e15310 : Expr := (Expr.app e75 e6099)
private abbrev e15321 : Expr := (Expr.pi e15310 e9)
private abbrev e15322 : Expr := (Expr.pi e1 e15321)
private abbrev e15311 : Expr := (Expr.app e15268 e6099)
private abbrev e15316 : Expr := (Expr.app e15311 e6602)
private abbrev e15319 : Expr := (Expr.fvar 3 e15310)
private abbrev e15320 : Expr := (Expr.app e15316 e15319)
private abbrev e15317 : Expr := (Expr.app e15316 e5)
private abbrev e15318 : Expr := (Expr.pi e15310 e15317)
private abbrev e15312 : Expr := (Expr.app e15311 e7)
private abbrev e15313 : Expr := (Expr.app e15312 e5)
private abbrev e15314 : Expr := (Expr.pi e15310 e15313)
private abbrev e15315 : Expr := (Expr.pi e1 e15314)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e2540 : Expr := (Expr.app e75 e33)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e15274 : Expr := (Expr.app e15268 e100)
private abbrev e15275 : Expr := (Expr.app e15274 e7)
private abbrev e15276 : Expr := (Expr.app e15275 e5)
private abbrev e15277 : Expr := (Expr.pi e2540 e15276)
private abbrev e15278 : Expr := (Expr.pi e1 e15277)
private abbrev e15279 : Expr := (Expr.pi e1 e15278)
private abbrev e13267 : Expr := (Expr.pi e8782 e9)
private abbrev e15324 : Expr := (Expr.pi e1 e13267)
private abbrev e15288 : Expr := (Expr.app e15268 e4522)
private abbrev e15295 : Expr := (Expr.app e15288 e6602)
private abbrev e15300 : Expr := (Expr.app e15295 e10741)
private abbrev e15301 : Expr := (Expr.pi e15279 e15300)
private abbrev e15323 : Expr := (Expr.fvar 4 e15279)
private abbrev e15302 : Expr := (Expr.pi e15273 e15301)
private abbrev e15309 : Expr := (Expr.fvar 4 e15273)
private abbrev e15296 : Expr := (Expr.app e15295 e8)
private abbrev e15297 : Expr := (Expr.pi e15279 e15296)
private abbrev e15298 : Expr := (Expr.pi e15273 e15297)
private abbrev e15299 : Expr := (Expr.pi e8782 e15298)
private abbrev e15289 : Expr := (Expr.app e15288 e127)
private abbrev e15290 : Expr := (Expr.app e15289 e8)
private abbrev e15291 : Expr := (Expr.pi e15279 e15290)
private abbrev e15292 : Expr := (Expr.pi e15273 e15291)
private abbrev e15293 : Expr := (Expr.pi e8782 e15292)
private abbrev e15294 : Expr := (Expr.pi e1 e15293)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e15280 : Expr := (Expr.app e15268 e132)
private abbrev e15281 : Expr := (Expr.app e15280 e127)
private abbrev e15282 : Expr := (Expr.app e15281 e8)
private abbrev e15283 : Expr := (Expr.pi e15279 e15282)
private abbrev e15284 : Expr := (Expr.pi e15273 e15283)
private abbrev e15285 : Expr := (Expr.pi e333 e15284)
private abbrev e15286 : Expr := (Expr.pi e1 e15285)
private abbrev e15287 : Expr := (Expr.pi e1 e15286)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e2589 : Expr := (Expr.app e169 e612)
private abbrev e2590 : Expr := (Expr.app e2589 e7)
private abbrev e2591 : Expr := (Expr.app e2590 e5)
private abbrev e2592 : Expr := (Expr.pi e2532 e2591)
private abbrev e2593 : Expr := (Expr.pi e1 e2592)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e2284 : Expr := (Expr.app e291 e100)
private abbrev e2285 : Expr := (Expr.app e2284 e7)
private abbrev e2286 : Expr := (Expr.app e2285 e5)
private abbrev e2594 : Expr := (Expr.pi e2540 e2286)
private abbrev e2595 : Expr := (Expr.pi e1 e2594)
private abbrev e2596 : Expr := (Expr.pi e1 e2595)
private abbrev e1265 : Expr := (Expr.app e169 e132)
private abbrev e1735 : Expr := (Expr.app e1265 e127)
private abbrev e2290 : Expr := (Expr.app e1735 e8)
private abbrev e2597 : Expr := (Expr.pi e2596 e2290)
private abbrev e2598 : Expr := (Expr.pi e2593 e2597)
private abbrev e2599 : Expr := (Expr.pi e333 e2598)
private abbrev e2600 : Expr := (Expr.pi e1 e2599)
private abbrev e2601 : Expr := (Expr.pi e1 e2600)
private abbrev e2602 : Expr := (Expr.pi e2588 e2601)
private abbrev e15385 : Expr := (Expr.app e75 e6792)
private abbrev e15392 : Expr := (Expr.pi e15385 e9)
private abbrev e15393 : Expr := (Expr.pi e1 e15392)
private abbrev e15386 : Expr := (Expr.app e15268 e6792)
private abbrev e15387 : Expr := (Expr.app e15386 e6602)
private abbrev e15390 : Expr := (Expr.fvar 4 e15385)
private abbrev e15391 : Expr := (Expr.app e15387 e15390)
private abbrev e15388 : Expr := (Expr.app e15387 e5)
private abbrev e15389 : Expr := (Expr.pi e15385 e15388)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e15325 : Expr := (Expr.app e15268 e7)
private abbrev e15348 : Expr := (Expr.app e15325 e6602)
private abbrev e15349 : Expr := (Expr.app e15348 e5)
private abbrev e15350 : Expr := (Expr.pi e330 e15349)
private abbrev e15351 : Expr := (Expr.lam e1 e15350)
private abbrev e15394 : Expr := (Expr.app e15351 e612)
private abbrev e15395 : Expr := (Expr.app e15351 e76)
private abbrev e15396 : Expr := (Expr.pi e1 e15395)
private abbrev e15397 : Expr := (Expr.app e15351 e8)
private abbrev e15398 : Expr := (Expr.pi e15396 e15397)
private abbrev e15399 : Expr := (Expr.pi e15394 e15398)
private abbrev e15400 : Expr := (Expr.pi e1 e15399)
private abbrev e15352 : Expr := (Expr.app e645 e15351)
private abbrev e15401 : Expr := (Expr.app e15351 e4522)
private abbrev e15402 : Expr := (Expr.pi e15396 e15401)
private abbrev e15403 : Expr := (Expr.pi e15394 e15402)
private abbrev e15353 : Expr := (Expr.app e15352 e4522)
private abbrev e15406 : Expr := (Expr.app e15269 e6602)
private abbrev e15407 : Expr := (Expr.app e15406 e5)
private abbrev e15408 : Expr := (Expr.pi e2532 e15407)
private abbrev e15370 : Expr := (Expr.app e15309 e6602)
private abbrev e15404 : Expr := (Expr.fvar 5 e2532)
private abbrev e15409 : Expr := (Expr.app e15406 e15404)
private abbrev e15405 : Expr := (Expr.app e15370 e15404)
private abbrev e15371 : Expr := (Expr.app e15370 e5)
private abbrev e15372 : Expr := (Expr.lam e2532 e15371)
private abbrev e15373 : Expr := (Expr.app e15353 e15372)
private abbrev e15410 : Expr := (Expr.app e75 e6838)
private abbrev e15377 : Expr := (Expr.fvar 5 e15279)
private abbrev e15417 : Expr := (Expr.app e15268 e6838)
private abbrev e15418 : Expr := (Expr.app e15417 e7)
private abbrev e15419 : Expr := (Expr.app e15418 e5)
private abbrev e15420 : Expr := (Expr.pi e15410 e15419)
private abbrev e15421 : Expr := (Expr.pi e1 e15420)
private abbrev e15411 : Expr := (Expr.app e15377 e6837)
private abbrev e15422 : Expr := (Expr.app e15417 e6602)
private abbrev e15423 : Expr := (Expr.app e15422 e5)
private abbrev e15424 : Expr := (Expr.pi e15410 e15423)
private abbrev e15412 : Expr := (Expr.app e15411 e6602)
private abbrev e15415 : Expr := (Expr.fvar 7 e15410)
private abbrev e15425 : Expr := (Expr.app e15422 e15415)
private abbrev e15416 : Expr := (Expr.app e15412 e15415)
private abbrev e15413 : Expr := (Expr.app e15412 e5)
private abbrev e15414 : Expr := (Expr.lam e15410 e15413)
private abbrev e77 : Expr := (Expr.app e75 e76)
private abbrev e15426 : Expr := (Expr.app e15268 e33)
private abbrev e15427 : Expr := (Expr.app e15426 e6602)
private abbrev e15428 : Expr := (Expr.app e15427 e5)
private abbrev e15429 : Expr := (Expr.pi e77 e15428)
private abbrev e15430 : Expr := (Expr.pi e1 e15429)
private abbrev e15378 : Expr := (Expr.app e15377 e7)
private abbrev e15379 : Expr := (Expr.app e15378 e6602)
private abbrev e15380 : Expr := (Expr.app e15379 e5)
private abbrev e15381 : Expr := (Expr.lam e77 e15380)
private abbrev e15382 : Expr := (Expr.lam e1 e15381)
private abbrev e6932 : Expr := (Expr.app e32 e6792)
private abbrev e15431 : Expr := (Expr.app e75 e6932)
private abbrev e15432 : Expr := (Expr.app e15268 e6932)
private abbrev e15433 : Expr := (Expr.app e15432 e6602)
private abbrev e15434 : Expr := (Expr.app e15433 e5)
private abbrev e15435 : Expr := (Expr.pi e15431 e15434)
private abbrev e15436 : Expr := (Expr.app e15351 e6932)
private abbrev e15383 : Expr := (Expr.app e15373 e15382)
private abbrev e15437 : Expr := (Expr.app e15295 e5)
private abbrev e15438 : Expr := (Expr.pi e8782 e15437)
private abbrev e15384 : Expr := (Expr.app e15383 e10741)
private abbrev e216 : Expr := (Expr.app e8 e7)
private abbrev e15358 : Expr := (Expr.app e216 e6602)
private abbrev e15359 : Expr := (Expr.app e15358 e5)
private abbrev e15360 : Expr := (Expr.lam e77 e15359)
private abbrev e15361 : Expr := (Expr.lam e1 e15360)
private abbrev e15374 : Expr := (Expr.app e15373 e15361)
private abbrev e15375 : Expr := (Expr.app e15374 e10741)
private abbrev e15376 : Expr := (Expr.lam e15279 e15375)
private abbrev e15354 : Expr := (Expr.app e8 e6602)
private abbrev e15355 : Expr := (Expr.app e15354 e5)
private abbrev e15356 : Expr := (Expr.lam e2532 e15355)
private abbrev e15357 : Expr := (Expr.app e15353 e15356)
private abbrev e15362 : Expr := (Expr.app e15357 e15361)
private abbrev e15367 : Expr := (Expr.app e15362 e10741)
private abbrev e15368 : Expr := (Expr.lam e15279 e15367)
private abbrev e15369 : Expr := (Expr.lam e15273 e15368)
private abbrev e15363 : Expr := (Expr.app e15362 e8)
private abbrev e15364 : Expr := (Expr.lam e15279 e15363)
private abbrev e15365 : Expr := (Expr.lam e15273 e15364)
private abbrev e15366 : Expr := (Expr.lam e8782 e15365)
private abbrev e15326 : Expr := (Expr.app e15325 e169)
private abbrev e15327 : Expr := (Expr.app e15326 e5)
private abbrev e15328 : Expr := (Expr.pi e330 e15327)
private abbrev e15329 : Expr := (Expr.lam e1 e15328)
private abbrev e15330 : Expr := (Expr.app e645 e15329)
private abbrev e15340 : Expr := (Expr.app e15330 e4522)
private abbrev e2610 : Expr := (Expr.app e8 e132)
private abbrev e2611 : Expr := (Expr.app e2610 e5)
private abbrev e2612 : Expr := (Expr.lam e2532 e2611)
private abbrev e15341 : Expr := (Expr.app e15340 e2612)
private abbrev e2614 : Expr := (Expr.app e216 e169)
private abbrev e2615 : Expr := (Expr.app e2614 e5)
private abbrev e2616 : Expr := (Expr.lam e77 e2615)
private abbrev e2617 : Expr := (Expr.lam e1 e2616)
private abbrev e15342 : Expr := (Expr.app e15341 e2617)
private abbrev e15343 : Expr := (Expr.app e15342 e8)
private abbrev e15344 : Expr := (Expr.lam e15279 e15343)
private abbrev e15345 : Expr := (Expr.lam e15273 e15344)
private abbrev e15346 : Expr := (Expr.lam e8782 e15345)
private abbrev e15347 : Expr := (Expr.lam e1 e15346)
private abbrev e15331 : Expr := (Expr.app e15330 e132)
private abbrev e15332 : Expr := (Expr.app e15331 e2612)
private abbrev e15333 : Expr := (Expr.app e15332 e2617)
private abbrev e15334 : Expr := (Expr.app e15333 e8)
private abbrev e15335 : Expr := (Expr.lam e15279 e15334)
private abbrev e15336 : Expr := (Expr.lam e15273 e15335)
private abbrev e15337 : Expr := (Expr.lam e333 e15336)
private abbrev e15338 : Expr := (Expr.lam e1 e15337)
private abbrev e15339 : Expr := (Expr.lam e1 e15338)
private abbrev e2603 : Expr := (Expr.app e291 e7)
private abbrev e2604 : Expr := (Expr.app e2603 e169)
private abbrev e2605 : Expr := (Expr.app e2604 e5)
private abbrev e2606 : Expr := (Expr.pi e330 e2605)
private abbrev e2607 : Expr := (Expr.lam e1 e2606)
private abbrev e2608 : Expr := (Expr.app e645 e2607)
private abbrev e2609 : Expr := (Expr.app e2608 e132)
private abbrev e2613 : Expr := (Expr.app e2609 e2612)
private abbrev e2618 : Expr := (Expr.app e2613 e2617)
private abbrev e2619 : Expr := (Expr.app e2618 e8)
private abbrev e2620 : Expr := (Expr.lam e2596 e2619)
private abbrev e2621 : Expr := (Expr.lam e2593 e2620)
private abbrev e2622 : Expr := (Expr.lam e333 e2621)
private abbrev e2623 : Expr := (Expr.lam e1 e2622)
private abbrev e2624 : Expr := (Expr.lam e1 e2623)
private abbrev e2625 : Expr := (Expr.lam e2588 e2624)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h20 (s : Reads G) : Core.Check G.1 G.2 e17 e4357 :=
  baseFull (.check_const 79 1 0 [Level.zero] e13 e4357 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h31 (s : Reads G) : Core.Check G.1 G.2 e18 e4358 :=
  baseFull (.check_app e17 e1 e4357 e0 e4356 e0 e4358 (h20 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33 (s : Reads G) : Core.Check G.1 G.2 e40 e20 :=
  baseFull (.check_const 80 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h35 (s : Reads G) : Core.Check G.1 G.2 e41 e29 :=
  baseFull (.check_app e18 e40 e4358 e20 e29 e20 e29 (h31 s) (.inl rfl) (h33 s) (fun h => (h rfl).elim) (by exact plugCorrect [e40] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h45 (s : Reads G) : Core.Check G.1 G.2 e54 e4363 :=
  baseFull (.check_const 31 1 0 [Level.zero] e49 e4363 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e55 e4365 :=
  baseFull (.check_app e54 e1 e4363 e0 e4362 e0 e4365 (h45 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54 (s : Reads G) : Core.Check G.1 G.2 e56 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e57 e4367 :=
  baseFull (.check_app e55 e56 e4365 e1 e4364 e1 e4367 (h53 s) (.inl rfl) (h54 s) (fun h => (h rfl).elim) (by exact plugCorrect [e56] rfl e4364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h63 (s : Reads G) : Core.Check G.1 G.2 e72 e61 :=
  baseFull (.check_const 32 0 0 [] e61 e61 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e73 e4366 :=
  baseFull (.check_app e72 e56 e61 e1 e60 e1 e4366 (h63 s) (.inl rfl) (h54 s) (fun h => (h rfl).elim) (by exact plugCorrect [e56] rfl e60 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h66 (s : Reads G) : Core.Check G.1 G.2 e74 e1 :=
  baseFull (.check_app e57 e73 e4367 e4366 e1 e4366 e1 (h61 s) (.inl rfl) (h64 s) (fun h => (h rfl).elim) (by exact plugCorrect [e73] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h68 (s : Reads G) : Core.Check G.1 G.2 e75 e28 :=
  baseFull (.check_app e41 e74 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5123 (s : Reads G) : Core.Check G.1 G.2 e645 e6124 :=
  baseFull (.check_const 11 1 0 [Level.zero] e625 e6124 rfl s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h6604 (s : Reads G) : Core.Check G.1 G.2 e6602 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h7014 (s : Reads G) : Core.Check G.1 G.2 e6792 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h7144 (s : Reads G) : Core.Check G.1 G.2 e6837 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h7146 (s : Reads G) : Core.Check G.1 G.2 e6838 e1 :=
  baseFull (.check_app e32 e6837 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12419 (s : Reads G) : Core.Check G.1 G.2 e8782 e9 :=
  baseFull (.check_app e75 e4522 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19270 (s : Reads G) : Core.Check G.1 G.2 e10741 e8782 :=
  baseFull (.check_fvar 3 e8782 ⟨by decide, by decide⟩)

private theorem h26223 (s : Reads G) : Core.Check G.1 G.2 e14492 e0 :=
  baseFull (.check_pi e4940 e9 e9 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14462] rfl e9 0 (by decide)) (h1900 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26224 (s : Reads G) : Core.Check G.1 G.2 e14493 e0 :=
  baseFull (.check_pi e1 e14492 e14492 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e14492 0 (by decide)) (h1 s) (.inl rfl) (h26223 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h28529 (s : Reads G) : Core.Check G.1 G.2 e2532 e9 :=
  baseFull (.check_app e75 e612 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29045 (s : Reads G) : Core.Check G.1 G.2 e2588 e0 :=
  baseFull (.check_pi e1 e2382 e14493 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2382 0 (by decide)) (h1 s) (.inl rfl) (h26224 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29119 (s : Reads G) : Core.Check G.1 G.2 e15268 e2588 :=
  baseFull (.check_fvar 0 e2588 ⟨by decide, by decide⟩)

private theorem h29121 (s : Reads G) : Core.Check G.1 G.2 e15269 e15308 :=
  baseFull (.check_app e15268 e612 e2588 e1 e2382 e1 e15308 (h29119 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e2382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29123 (s : Reads G) : Core.Check G.1 G.2 e15303 e15102 :=
  baseFull (.check_app e15269 e4522 e15308 e1 e15102 e1 e15102 (h29121 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e15102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29124 (s : Reads G) : Core.Check G.1 G.2 e15306 e2532 :=
  baseFull (.check_fvar 2 e2532 ⟨by decide, by decide⟩)

private theorem h29126 (s : Reads G) : Core.Check G.1 G.2 e15307 e9 :=
  baseFull (.check_app e15303 e15306 e15102 e2532 e9 e2532 e9 (h29123 s) (.inl rfl) (h29124 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15306] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29127 (s : Reads G) : Core.Check G.1 G.2 e15305 e9 :=
  baseFull (.check_pi e2532 e15304 e15307 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15306] rfl e15304 0 (by decide)) (h28529 s) (.inl rfl) (h29126 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29128 (s : Reads G) : Core.Check G.1 G.2 e15273 e9 :=
  baseFull (.check_pi e1 e15272 e15305 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15272 0 (by decide)) (h1 s) (.inl rfl) (h29127 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29142 (s : Reads G) : Core.Check G.1 G.2 e15310 e9 :=
  baseFull (.check_app e75 e6099 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29151 (s : Reads G) : Core.Check G.1 G.2 e15311 e15322 :=
  baseFull (.check_app e15268 e6099 e2588 e1 e2382 e1 e15322 (h29119 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e2382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29153 (s : Reads G) : Core.Check G.1 G.2 e15316 e15321 :=
  baseFull (.check_app e15311 e6602 e15322 e1 e15321 e1 e15321 (h29151 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e15321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29154 (s : Reads G) : Core.Check G.1 G.2 e15319 e15310 :=
  baseFull (.check_fvar 3 e15310 ⟨by decide, by decide⟩)

private theorem h29156 (s : Reads G) : Core.Check G.1 G.2 e15320 e9 :=
  baseFull (.check_app e15316 e15319 e15321 e15310 e9 e15310 e9 (h29153 s) (.inl rfl) (h29154 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15319] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29157 (s : Reads G) : Core.Check G.1 G.2 e15318 e9 :=
  baseFull (.check_pi e15310 e15317 e15320 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15319] rfl e15317 0 (by decide)) (h29142 s) (.inl rfl) (h29156 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29158 (s : Reads G) : Core.Check G.1 G.2 e15315 e9 :=
  baseFull (.check_pi e1 e15314 e15318 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e15314 0 (by decide)) (h1 s) (.inl rfl) (h29157 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29159 (s : Reads G) : Core.Check G.1 G.2 e15279 e9 :=
  baseFull (.check_pi e1 e15278 e15315 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15278 0 (by decide)) (h1 s) (.inl rfl) (h29158 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29162 (s : Reads G) : Core.Check G.1 G.2 e15288 e15324 :=
  baseFull (.check_app e15268 e4522 e2588 e1 e2382 e1 e15324 (h29119 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e2382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29164 (s : Reads G) : Core.Check G.1 G.2 e15295 e13267 :=
  baseFull (.check_app e15288 e6602 e15324 e1 e13267 e1 e13267 (h29162 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e13267 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29166 (s : Reads G) : Core.Check G.1 G.2 e15300 e9 :=
  baseFull (.check_app e15295 e10741 e13267 e8782 e9 e8782 e9 (h29164 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29167 (s : Reads G) : Core.Check G.1 G.2 e15301 e9 :=
  baseFull (.check_pi e15279 e15300 e15300 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15323] rfl e15300 0 (by decide)) (h29159 s) (.inl rfl) (h29166 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29168 (s : Reads G) : Core.Check G.1 G.2 e15302 e9 :=
  baseFull (.check_pi e15273 e15301 e15301 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15309] rfl e15301 0 (by decide)) (h29128 s) (.inl rfl) (h29167 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29169 (s : Reads G) : Core.Check G.1 G.2 e15299 e9 :=
  baseFull (.check_pi e8782 e15298 e15302 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e10741] rfl e15298 0 (by decide)) (h12419 s) (.inl rfl) (h29168 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29170 (s : Reads G) : Core.Check G.1 G.2 e15294 e9 :=
  baseFull (.check_pi e1 e15293 e15299 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e15293 0 (by decide)) (h1 s) (.inl rfl) (h29169 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29171 (s : Reads G) : Core.Check G.1 G.2 e15287 e9 :=
  baseFull (.check_pi e1 e15286 e15294 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15286 0 (by decide)) (h1 s) (.inl rfl) (h29170 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29172 (s : Reads G) : Core.Check G.1 G.2 e2602 e9 :=
  baseFull (.check_pi e2588 e2601 e15287 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e15268] rfl e2601 0 (by decide)) (h29045 s) (.inl rfl) (h29171 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29276 (s : Reads G) : Core.Check G.1 G.2 e15385 e9 :=
  baseFull (.check_app e75 e6792 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29285 (s : Reads G) : Core.Check G.1 G.2 e15386 e15393 :=
  baseFull (.check_app e15268 e6792 e2588 e1 e2382 e1 e15393 (h29119 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e2382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29287 (s : Reads G) : Core.Check G.1 G.2 e15387 e15392 :=
  baseFull (.check_app e15386 e6602 e15393 e1 e15392 e1 e15392 (h29285 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e15392 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29288 (s : Reads G) : Core.Check G.1 G.2 e15390 e15385 :=
  baseFull (.check_fvar 4 e15385 ⟨by decide, by decide⟩)

private theorem h29290 (s : Reads G) : Core.Check G.1 G.2 e15391 e9 :=
  baseFull (.check_app e15387 e15390 e15392 e15385 e9 e15385 e9 (h29287 s) (.inl rfl) (h29288 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15390] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29291 (s : Reads G) : Core.Check G.1 G.2 e15389 e9 :=
  baseFull (.check_pi e15385 e15388 e15391 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e15390] rfl e15388 0 (by decide)) (h29276 s) (.inl rfl) (h29290 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29292 (s : Reads G) : Core.Check G.1 G.2 e15351 e28 :=
  baseFull (.check_lam e1 e15350 e15389 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6792] rfl e15350 0 (by decide)) (h1 s) (.inl rfl) (h29291 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29308 (s : Reads G) : Core.Check G.1 G.2 e15352 e15400 :=
  baseFull (.check_app e645 e15351 e6124 e28 e624 e28 e15400 (h5123 s) (.inl rfl) (h29292 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15351] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29315 (s : Reads G) : Core.Check G.1 G.2 e15353 e15403 :=
  baseFull (.check_app e15352 e4522 e15400 e1 e15399 e1 e15403 (h29308 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e15399 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29320 (s : Reads G) : Core.Check G.1 G.2 e15309 e15273 :=
  baseFull (.check_fvar 4 e15273 ⟨by decide, by decide⟩)

private theorem h29326 (s : Reads G) : Core.Check G.1 G.2 e15370 e15408 :=
  baseFull (.check_app e15309 e6602 e15273 e1 e15272 e1 e15408 (h29320 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e15272 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29327 (s : Reads G) : Core.Check G.1 G.2 e15404 e2532 :=
  baseFull (.check_fvar 5 e2532 ⟨by decide, by decide⟩)

private theorem h29330 (s : Reads G) : Core.Check G.1 G.2 e15405 e15409 :=
  baseFull (.check_app e15370 e15404 e15408 e2532 e15407 e2532 e15409 (h29326 s) (.inl rfl) (h29327 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15404] rfl e15407 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29334 (s : Reads G) : Core.Check G.1 G.2 e15372 e15408 :=
  baseFull (.check_lam e2532 e15371 e15405 e15409 e15407 e9 5 Level.zero (by decide) (by exact plugCorrect [e15404] rfl e15371 0 (by decide)) (h28529 s) (.inl rfl) (h29330 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29340 (s : Reads G) : Core.Red G.1 G.2 e15394 e15408 :=
  baseFull (.red_beta e1 e15350 e612 e15408 (by exact plugCorrect [e612] rfl e15350 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29343 (s : Reads G) : Core.DefEq G.1 G.2 e15394 e15408 true :=
  baseFull (.defeq_red e15394 e15408 e15408 true true false (h29340 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15408 [] (Spine.spine_head e15408 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29344 (s : Reads G) : Core.DefEq G.1 G.2 e15408 e15394 true :=
  baseFull (.defeq_symm e15408 e15394 true true (h29343 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29346 (s : Reads G) : Core.Check G.1 G.2 e15373 e15402 :=
  baseFull (.check_app e15353 e15372 e15403 e15394 e15402 e15408 e15402 (h29315 s) (.inl rfl) (h29334 s) (fun _ => h29344 s) (by exact plugCorrect [e15372] rfl e15402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29355 (s : Reads G) : Core.Check G.1 G.2 e15410 e9 :=
  baseFull (.check_app e75 e6838 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h7146 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6838] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29360 (s : Reads G) : Core.Check G.1 G.2 e15377 e15279 :=
  baseFull (.check_fvar 5 e15279 ⟨by decide, by decide⟩)

private theorem h29372 (s : Reads G) : Core.Check G.1 G.2 e15411 e15421 :=
  baseFull (.check_app e15377 e6837 e15279 e1 e15278 e1 e15421 (h29360 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e15278 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29378 (s : Reads G) : Core.Check G.1 G.2 e15412 e15424 :=
  baseFull (.check_app e15411 e6602 e15421 e1 e15420 e1 e15424 (h29372 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e15420 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29379 (s : Reads G) : Core.Check G.1 G.2 e15415 e15410 :=
  baseFull (.check_fvar 7 e15410 ⟨by decide, by decide⟩)

private theorem h29382 (s : Reads G) : Core.Check G.1 G.2 e15416 e15425 :=
  baseFull (.check_app e15412 e15415 e15424 e15410 e15423 e15410 e15425 (h29378 s) (.inl rfl) (h29379 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15415] rfl e15423 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29386 (s : Reads G) : Core.Check G.1 G.2 e15414 e15424 :=
  baseFull (.check_lam e15410 e15413 e15416 e15425 e15423 e9 7 Level.zero (by decide) (by exact plugCorrect [e15415] rfl e15413 0 (by decide)) (h29355 s) (.inl rfl) (h29382 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29395 (s : Reads G) : Core.Check G.1 G.2 e15382 e15430 :=
  baseFull (.check_lam e1 e15381 e15414 e15424 e15429 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6837] rfl e15381 0 (by decide)) (h1 s) (.inl rfl) (h29386 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29410 (s : Reads G) : Core.Red G.1 G.2 e15436 e15435 :=
  baseFull (.red_beta e1 e15350 e6932 e15435 (by exact plugCorrect [e6932] rfl e15350 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29413 (s : Reads G) : Core.DefEq G.1 G.2 e15436 e15435 true :=
  baseFull (.defeq_red e15436 e15435 e15435 true true false (h29410 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15435 [] (Spine.spine_head e15435 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29414 (s : Reads G) : Core.DefEq G.1 G.2 e15435 e15436 true :=
  baseFull (.defeq_symm e15435 e15436 true true (h29413 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29415 (s : Reads G) : Core.DefEq G.1 G.2 e15430 e15396 true :=
  baseFull (.defeq_pi e1 e1 e15429 e15395 e15435 e15436 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6792] rfl e15429 0 (by decide)) (by exact plugCorrect [e6792] rfl e15395 0 (by decide)) (fun _ => h29414 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29417 (s : Reads G) : Core.Check G.1 G.2 e15383 e15401 :=
  baseFull (.check_app e15373 e15382 e15402 e15396 e15401 e15430 e15401 (h29346 s) (.inl rfl) (h29395 s) (fun _ => h29415 s) (by exact plugCorrect [e15382] rfl e15401 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29423 (s : Reads G) : Core.Red G.1 G.2 e15401 e15438 :=
  baseFull (.red_beta e1 e15350 e4522 e15438 (by exact plugCorrect [e4522] rfl e15350 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29426 (s : Reads G) : Core.Check G.1 G.2 e15384 e15300 :=
  baseFull (.check_app e15383 e10741 e15401 e8782 e15437 e8782 e15300 (h29417 s) (.inr (h29423 s)) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15437 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29428 (s : Reads G) : Core.Check G.1 G.2 e15376 e15301 :=
  baseFull (.check_lam e15279 e15375 e15384 e15300 e15300 e9 5 Level.zero (by decide) (by exact plugCorrect [e15377] rfl e15375 0 (by decide)) (h29159 s) (.inl rfl) (h29426 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29430 (s : Reads G) : Core.Check G.1 G.2 e15369 e15302 :=
  baseFull (.check_lam e15273 e15368 e15376 e15301 e15301 e9 4 Level.zero (by decide) (by exact plugCorrect [e15309] rfl e15368 0 (by decide)) (h29128 s) (.inl rfl) (h29428 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29438 (s : Reads G) : Core.Check G.1 G.2 e15366 e15299 :=
  baseFull (.check_lam e8782 e15365 e15369 e15302 e15298 e9 3 Level.zero (by decide) (by exact plugCorrect [e10741] rfl e15365 0 (by decide)) (h12419 s) (.inl rfl) (h29430 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29448 (s : Reads G) : Core.Check G.1 G.2 e15347 e15294 :=
  baseFull (.check_lam e1 e15346 e15366 e15299 e15293 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6602] rfl e15346 0 (by decide)) (h1 s) (.inl rfl) (h29438 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29459 (s : Reads G) : Core.Check G.1 G.2 e15339 e15287 :=
  baseFull (.check_lam e1 e15338 e15347 e15294 e15286 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15338 0 (by decide)) (h1 s) (.inl rfl) (h29448 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29498 (s : Reads G) : Core.Check G.1 G.2 e2625 e2602 :=
  baseFull (.check_lam e2588 e2624 e15339 e15287 e2601 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e15268] rfl e2624 0 (by decide)) (h29045 s) (.inl rfl) (h29459 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2602
def declValue : Expr := e2625
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "add_pos_right") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h29172 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h29498 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1101).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1101)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatAdd_pos_rightMatch_1_1
