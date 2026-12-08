/- Replay of the exported definitions in the modulus cone. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatmodCorego_f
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e266 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e267 : Expr := (Expr.app e266 e8)
private abbrev e268 : Expr := (Expr.app e267 e7)
private abbrev e269 : Expr := (Expr.app e268 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e272 : Expr := (Expr.pi e269 e271)
private abbrev e273 : Expr := (Expr.pi e261 e272)
private abbrev e274 : Expr := (Expr.pi e255 e273)
private abbrev e275 : Expr := (Expr.pi e2 e274)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e257 : Expr := (Expr.pi e256 e256)
private abbrev e285 : Expr := (Expr.const 92 [(Level.param 0)])
private abbrev e286 : Expr := (Expr.app e285 e5)
private abbrev e287 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e288 : Expr := (Expr.app e287 e7)
private abbrev e289 : Expr := (Expr.app e288 e7)
private abbrev e290 : Expr := (Expr.app e289 e7)
private abbrev e291 : Expr := (Expr.pi e286 e290)
private abbrev e292 : Expr := (Expr.pi e2 e291)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e307 : Expr := (Expr.pi e7 e306)
private abbrev e308 : Expr := (Expr.pi e286 e307)
private abbrev e309 : Expr := (Expr.pi e2 e308)
private abbrev e325 : Expr := (Expr.const 92 [Level.zero])
private abbrev e326 : Expr := (Expr.app e325 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e336 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.param 0)))
private abbrev e337 : Expr := (Expr.pi e1 e336)
private abbrev e338 : Expr := (Expr.pi e335 e337)
private abbrev e359 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e377 : Expr := (Expr.app e359 e90)
private abbrev e378 : Expr := (Expr.app e370 e7)
private abbrev e379 : Expr := (Expr.app e377 e378)
private abbrev e380 : Expr := (Expr.pi e373 e379)
private abbrev e381 : Expr := (Expr.pi e1 e380)
private abbrev e382 : Expr := (Expr.pi e335 e381)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e434 : Expr := (Expr.lam e1 e36)
private abbrev e438 : Expr := (Expr.app e437 e434)
private abbrev e439 : Expr := (Expr.app e438 e5)
private abbrev e440 : Expr := (Expr.pi e439 e36)
private abbrev e441 : Expr := (Expr.pi e1 e440)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e443 : Expr := (Expr.app e345 e339)
private abbrev e444 : Expr := (Expr.pi e1 e443)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e446 : Expr := (Expr.app e123 e445)
private abbrev e447 : Expr := (Expr.pi e1 e446)
private abbrev e448 : Expr := (Expr.pi e1 e447)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e451 : Expr := (Expr.pi e448 e450)
private abbrev e452 : Expr := (Expr.pi e444 e451)
private abbrev e453 : Expr := (Expr.pi e1 e452)
private abbrev e454 : Expr := (Expr.pi e1 e453)
private abbrev e455 : Expr := (Expr.pi e442 e454)
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1869 : Expr := (Expr.app e1868 e35)
private abbrev e1870 : Expr := (Expr.pi e1 e1869)
private abbrev e1871 : Expr := (Expr.pi e1 e1870)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e1911 : Expr := (Expr.app e1910 e5)
private abbrev e1979 : Expr := (Expr.pi e1911 e256)
private abbrev e1980 : Expr := (Expr.pi e1 e1979)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e1982 : Expr := (Expr.app e1981 e5)
private abbrev e1983 : Expr := (Expr.app e1909 e50)
private abbrev e1984 : Expr := (Expr.app e1983 e445)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e407 : Expr := (Expr.app e50 e40)
private abbrev e1985 : Expr := (Expr.app e407 e5)
private abbrev e1986 : Expr := (Expr.pi e1984 e1985)
private abbrev e1987 : Expr := (Expr.pi e1 e1986)
private abbrev e80 : Expr := (Expr.app e79 e7)
private abbrev e1988 : Expr := (Expr.pi e1987 e80)
private abbrev e1989 : Expr := (Expr.pi e1982 e1988)
private abbrev e1990 : Expr := (Expr.pi e1 e1989)
private abbrev e1991 : Expr := (Expr.pi e1980 e1990)
private abbrev e1992 : Expr := (Expr.pi e1 e1991)
private abbrev e2079 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2109 : Expr := (Expr.app e2079 e8)
private abbrev e2110 : Expr := (Expr.app e2109 e7)
private abbrev e2111 : Expr := (Expr.app e2110 e5)
private abbrev e2112 : Expr := (Expr.pi e2111 e271)
private abbrev e2113 : Expr := (Expr.pi e261 e2112)
private abbrev e2114 : Expr := (Expr.pi e255 e2113)
private abbrev e2115 : Expr := (Expr.pi e2 e2114)
private abbrev e2121 : Expr := (Expr.const 102 [(Level.param 0)])
private abbrev e2138 : Expr := (Expr.app e2121 e5)
private abbrev e2144 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2145 : Expr := (Expr.app e2144 e7)
private abbrev e2146 : Expr := (Expr.app e2145 e7)
private abbrev e2147 : Expr := (Expr.app e2146 e7)
private abbrev e2148 : Expr := (Expr.pi e2138 e2147)
private abbrev e2149 : Expr := (Expr.pi e2 e2148)
private abbrev e2164 : Expr := (Expr.const 102 [Level.zero])
private abbrev e2165 : Expr := (Expr.app e2164 e1)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e3578 : Expr := (Expr.app e109 e45)
private abbrev e281 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e282 : Expr := (Expr.app e281 e1)
private abbrev e283 : Expr := (Expr.app e282 e1)
private abbrev e284 : Expr := (Expr.app e283 e1)
private abbrev e323 : Expr := (Expr.const 101 [Level.zero])
private abbrev e324 : Expr := (Expr.app e323 e1)
private abbrev e521 : Expr := (Expr.const 96 [])
private abbrev e522 : Expr := (Expr.app e324 e521)
private abbrev e523 : Expr := (Expr.app e284 e522)
private abbrev e3332 : Expr := (Expr.app e523 e8)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e540 : Expr := (Expr.app e538 e539)
private abbrev e556 : Expr := (Expr.app e555 e539)
private abbrev e557 : Expr := (Expr.app e540 e556)
private abbrev e3333 : Expr := (Expr.app e3332 e557)
private abbrev e3604 : Expr := (Expr.app e1983 e3333)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e3605 : Expr := (Expr.app e3407 e69)
private abbrev e3606 : Expr := (Expr.app e3605 e50)
private abbrev e3607 : Expr := (Expr.app e1909 e3606)
private abbrev e3608 : Expr := (Expr.app e3607 e45)
private abbrev e3609 : Expr := (Expr.pi e3604 e3608)
private abbrev e3610 : Expr := (Expr.pi e3578 e3609)
private abbrev e3611 : Expr := (Expr.pi e2843 e3610)
private abbrev e3612 : Expr := (Expr.pi e1 e3611)
private abbrev e3613 : Expr := (Expr.pi e1 e3612)
private abbrev e3614 : Expr := (Expr.pi e1 e3613)
private abbrev e3660 : Expr := (Expr.app e1868 e5)
private abbrev e3661 : Expr := (Expr.pi e7 e45)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e3662 : Expr := (Expr.pi e765 e50)
private abbrev e3663 : Expr := (Expr.pi e3662 e50)
private abbrev e3664 : Expr := (Expr.pi e3661 e3663)
private abbrev e3665 : Expr := (Expr.pi e3660 e3664)
private abbrev e3666 : Expr := (Expr.pi e9 e3665)
private abbrev e3667 : Expr := (Expr.pi e256 e3666)
private abbrev e276 : Expr := (Expr.proj 97 0 e5)
private abbrev e277 : Expr := (Expr.lam e269 e276)
private abbrev e278 : Expr := (Expr.lam e261 e277)
private abbrev e279 : Expr := (Expr.lam e255 e278)
private abbrev e280 : Expr := (Expr.lam e2 e279)
private abbrev e258 : Expr := (Expr.lam e256 e5)
private abbrev e302 : Expr := (Expr.const 98 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e303 : Expr := (Expr.app e302 e7)
private abbrev e304 : Expr := (Expr.app e303 e7)
private abbrev e305 : Expr := (Expr.app e304 e7)
private abbrev e313 : Expr := (Expr.const 95 [(Level.param 0)])
private abbrev e314 : Expr := (Expr.app e313 e45)
private abbrev e315 : Expr := (Expr.app e314 e8)
private abbrev e316 : Expr := (Expr.app e315 e7)
private abbrev e317 : Expr := (Expr.app e316 e5)
private abbrev e318 : Expr := (Expr.lam e8 e317)
private abbrev e319 : Expr := (Expr.lam e7 e318)
private abbrev e320 : Expr := (Expr.app e305 e319)
private abbrev e321 : Expr := (Expr.lam e286 e320)
private abbrev e322 : Expr := (Expr.lam e2 e321)
private abbrev e310 : Expr := (Expr.proj 92 0 e5)
private abbrev e311 : Expr := (Expr.lam e286 e310)
private abbrev e312 : Expr := (Expr.lam e2 e311)
private abbrev e332 : Expr := (Expr.const 93 [Level.zero])
private abbrev e333 : Expr := (Expr.app e332 e1)
private abbrev e519 : Expr := (Expr.const 50 [])
private abbrev e520 : Expr := (Expr.app e333 e519)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e435 : Expr := (Expr.app e433 e434)
private abbrev e436 : Expr := (Expr.app e435 e5)
private abbrev e514 : Expr := (Expr.const 49 [])
private abbrev e515 : Expr := (Expr.app e436 e514)
private abbrev e516 : Expr := (Expr.app e515 e7)
private abbrev e517 : Expr := (Expr.lam e1 e516)
private abbrev e518 : Expr := (Expr.lam e1 e517)
private abbrev e425 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e426 : Expr := (Expr.app e425 e8)
private abbrev e427 : Expr := (Expr.app e426 e7)
private abbrev e428 : Expr := (Expr.app e427 e5)
private abbrev e429 : Expr := (Expr.proj 7 0 e428)
private abbrev e430 : Expr := (Expr.lam e373 e429)
private abbrev e431 : Expr := (Expr.lam e1 e430)
private abbrev e432 : Expr := (Expr.lam e335 e431)
private abbrev e350 : Expr := (Expr.const 3 [(Level.succ (Level.max (Level.succ Level.zero) (Level.param 0)))])
private abbrev e351 : Expr := (Expr.lam e1 e336)
private abbrev e352 : Expr := (Expr.app e350 e351)
private abbrev e353 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e354 : Expr := (Expr.app e352 e353)
private abbrev e361 : Expr := (Expr.app e359 e360)
private abbrev e362 : Expr := (Expr.app e361 e5)
private abbrev e363 : Expr := (Expr.lam e336 e362)
private abbrev e364 : Expr := (Expr.lam e1 e363)
private abbrev e365 : Expr := (Expr.app e354 e364)
private abbrev e366 : Expr := (Expr.app e365 e5)
private abbrev e367 : Expr := (Expr.lam e1 e366)
private abbrev e368 : Expr := (Expr.lam e335 e367)
private abbrev e383 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e384 : Expr := (Expr.app e359 e345)
private abbrev e385 : Expr := (Expr.app e369 e45)
private abbrev e386 : Expr := (Expr.app e385 e5)
private abbrev e387 : Expr := (Expr.app e384 e386)
private abbrev e388 : Expr := (Expr.lam e1 e387)
private abbrev e389 : Expr := (Expr.app e383 e388)
private abbrev e397 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e398 : Expr := (Expr.app e8 e339)
private abbrev e399 : Expr := (Expr.app e397 e398)
private abbrev e400 : Expr := (Expr.app e399 e353)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
private abbrev e408 : Expr := (Expr.app e397 e407)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e409 : Expr := (Expr.app e359 e100)
private abbrev e410 : Expr := (Expr.app e369 e50)
private abbrev e411 : Expr := (Expr.app e410 e7)
private abbrev e412 : Expr := (Expr.app e409 e411)
private abbrev e413 : Expr := (Expr.app e408 e412)
private abbrev e414 : Expr := (Expr.app e8 e40)
private abbrev e415 : Expr := (Expr.app e414 e5)
private abbrev e416 : Expr := (Expr.app e413 e415)
private abbrev e417 : Expr := (Expr.app e416 e5)
private abbrev e418 : Expr := (Expr.lam e387 e417)
private abbrev e419 : Expr := (Expr.lam e1 e418)
private abbrev e420 : Expr := (Expr.app e406 e419)
private abbrev e421 : Expr := (Expr.app e420 e7)
private abbrev e422 : Expr := (Expr.lam e373 e421)
private abbrev e423 : Expr := (Expr.lam e1 e422)
private abbrev e424 : Expr := (Expr.lam e335 e423)
private abbrev e491 : Expr := (Expr.const 12 [(Level.succ Level.zero)])
private abbrev e492 : Expr := (Expr.pi e439 e1)
private abbrev e493 : Expr := (Expr.lam e1 e492)
private abbrev e494 : Expr := (Expr.lam e1 e493)
private abbrev e495 : Expr := (Expr.app e491 e494)
private abbrev e496 : Expr := (Expr.app e495 e5)
private abbrev e497 : Expr := (Expr.app e496 e8)
private abbrev e498 : Expr := (Expr.app e438 e339)
private abbrev e499 : Expr := (Expr.lam e498 e7)
private abbrev e500 : Expr := (Expr.lam e1 e499)
private abbrev e501 : Expr := (Expr.app e497 e500)
private abbrev e502 : Expr := (Expr.app e438 e445)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e505 : Expr := (Expr.app e37 e504)
private abbrev e506 : Expr := (Expr.lam e502 e505)
private abbrev e507 : Expr := (Expr.lam e1 e506)
private abbrev e508 : Expr := (Expr.lam e1 e507)
private abbrev e509 : Expr := (Expr.app e501 e508)
private abbrev e510 : Expr := (Expr.app e509 e7)
private abbrev e511 : Expr := (Expr.lam e1 e510)
private abbrev e512 : Expr := (Expr.lam e439 e511)
private abbrev e513 : Expr := (Expr.lam e1 e512)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e476 : Expr := (Expr.app e218 e5)
private abbrev e477 : Expr := (Expr.lam e1 e476)
private abbrev e478 : Expr := (Expr.app e475 e477)
private abbrev e479 : Expr := (Expr.app e478 e8)
private abbrev e480 : Expr := (Expr.app e7 e45)
private abbrev e481 : Expr := (Expr.app e479 e480)
private abbrev e482 : Expr := (Expr.app e7 e50)
private abbrev e483 : Expr := (Expr.app e482 e5)
private abbrev e484 : Expr := (Expr.lam e1 e483)
private abbrev e485 : Expr := (Expr.app e481 e484)
private abbrev e486 : Expr := (Expr.lam e448 e485)
private abbrev e487 : Expr := (Expr.lam e444 e486)
private abbrev e488 : Expr := (Expr.lam e1 e487)
private abbrev e489 : Expr := (Expr.lam e1 e488)
private abbrev e490 : Expr := (Expr.lam e442 e489)
private abbrev e463 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e464 : Expr := (Expr.app e463 e45)
private abbrev e465 : Expr := (Expr.app e464 e7)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e467 : Expr := (Expr.lam e466 e90)
private abbrev e468 : Expr := (Expr.lam e1 e467)
private abbrev e469 : Expr := (Expr.app e465 e468)
private abbrev e470 : Expr := (Expr.app e469 e8)
private abbrev e471 : Expr := (Expr.lam e458 e470)
private abbrev e472 : Expr := (Expr.lam e456 e471)
private abbrev e473 : Expr := (Expr.lam e1 e472)
private abbrev e474 : Expr := (Expr.lam e335 e473)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e5282 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e5283 : Expr := (Expr.app e5282 e8)
private abbrev e5284 : Expr := (Expr.app e5283 e7)
private abbrev e5285 : Expr := (Expr.app e5284 e5)
private abbrev e5332 : Expr := (Expr.lam e5285 e276)
private abbrev e5333 : Expr := (Expr.lam e5281 e5332)
private abbrev e5334 : Expr := (Expr.lam e0 e5333)
private abbrev e5335 : Expr := (Expr.lam e0 e5334)
private abbrev e5336 : Expr := (Expr.app e5335 e1)
private abbrev e5337 : Expr := (Expr.app e5336 e1)
private abbrev e5338 : Expr := (Expr.app e5337 e1)
private abbrev e5339 : Expr := (Expr.app e5338 e522)
private abbrev e5290 : Expr := (Expr.app e5282 e1)
private abbrev e5291 : Expr := (Expr.app e5290 e7)
private abbrev e5292 : Expr := (Expr.app e5291 e5)
private abbrev e5342 : Expr := (Expr.lam e5292 e276)
private abbrev e5343 : Expr := (Expr.lam e5281 e5342)
private abbrev e5344 : Expr := (Expr.lam e0 e5343)
private abbrev e5345 : Expr := (Expr.app e5344 e1)
private abbrev e5297 : Expr := (Expr.app e5290 e1)
private abbrev e5298 : Expr := (Expr.app e5297 e5)
private abbrev e5346 : Expr := (Expr.lam e5298 e276)
private abbrev e5347 : Expr := (Expr.lam e5281 e5346)
private abbrev e5348 : Expr := (Expr.app e5347 e1)
private abbrev e5306 : Expr := (Expr.app e5297 e1)
private abbrev e5349 : Expr := (Expr.lam e5306 e276)
private abbrev e5350 : Expr := (Expr.app e5349 e522)
private abbrev e5351 : Expr := (Expr.proj 97 0 e522)
private abbrev e5308 : Expr := (Expr.app e325 e5)
private abbrev e5354 : Expr := (Expr.const 98 [Level.zero,Level.zero,Level.zero])
private abbrev e5355 : Expr := (Expr.app e5354 e7)
private abbrev e5356 : Expr := (Expr.app e5355 e7)
private abbrev e5357 : Expr := (Expr.app e5356 e7)
private abbrev e5358 : Expr := (Expr.const 95 [Level.zero])
private abbrev e5359 : Expr := (Expr.app e5358 e45)
private abbrev e5360 : Expr := (Expr.app e5359 e8)
private abbrev e5361 : Expr := (Expr.app e5360 e7)
private abbrev e5362 : Expr := (Expr.app e5361 e5)
private abbrev e5363 : Expr := (Expr.lam e8 e5362)
private abbrev e5364 : Expr := (Expr.lam e7 e5363)
private abbrev e5365 : Expr := (Expr.app e5357 e5364)
private abbrev e5366 : Expr := (Expr.lam e5308 e5365)
private abbrev e5367 : Expr := (Expr.lam e0 e5366)
private abbrev e5368 : Expr := (Expr.app e5367 e1)
private abbrev e5369 : Expr := (Expr.app e5368 e521)
private abbrev e5370 : Expr := (Expr.app e5354 e1)
private abbrev e5371 : Expr := (Expr.app e5370 e1)
private abbrev e5372 : Expr := (Expr.app e5371 e1)
private abbrev e5373 : Expr := (Expr.app e5358 e1)
private abbrev e5374 : Expr := (Expr.app e5373 e8)
private abbrev e5375 : Expr := (Expr.app e5374 e7)
private abbrev e5376 : Expr := (Expr.app e5375 e5)
private abbrev e5377 : Expr := (Expr.lam e1 e5376)
private abbrev e5378 : Expr := (Expr.lam e1 e5377)
private abbrev e5379 : Expr := (Expr.app e5372 e5378)
private abbrev e5380 : Expr := (Expr.lam e326 e5379)
private abbrev e5381 : Expr := (Expr.app e5380 e521)
private abbrev e5382 : Expr := (Expr.app e5373 e521)
private abbrev e5383 : Expr := (Expr.app e5382 e7)
private abbrev e5384 : Expr := (Expr.app e5383 e5)
private abbrev e5385 : Expr := (Expr.lam e1 e5384)
private abbrev e5386 : Expr := (Expr.lam e1 e5385)
private abbrev e5387 : Expr := (Expr.app e5372 e5386)
private abbrev e5394 : Expr := (Expr.lam e5308 e310)
private abbrev e5395 : Expr := (Expr.lam e0 e5394)
private abbrev e5396 : Expr := (Expr.app e5395 e1)
private abbrev e5397 : Expr := (Expr.app e5396 e521)
private abbrev e5400 : Expr := (Expr.lam e326 e310)
private abbrev e5401 : Expr := (Expr.app e5400 e521)
private abbrev e5402 : Expr := (Expr.proj 92 0 e521)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e5420 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e5421 : Expr := (Expr.app e5420 e8)
private abbrev e5422 : Expr := (Expr.app e5421 e7)
private abbrev e5423 : Expr := (Expr.app e5422 e5)
private abbrev e5424 : Expr := (Expr.proj 7 0 e5423)
private abbrev e5425 : Expr := (Expr.lam e5419 e5424)
private abbrev e5426 : Expr := (Expr.lam e1 e5425)
private abbrev e5427 : Expr := (Expr.lam e5415 e5426)
private abbrev e5428 : Expr := (Expr.app e5427 e434)
private abbrev e5429 : Expr := (Expr.app e5428 e557)
private abbrev e5412 : Expr := (Expr.app e435 e557)
private abbrev e5430 : Expr := (Expr.app e5429 e514)
private abbrev e5413 : Expr := (Expr.app e5412 e514)
private abbrev e5432 : Expr := (Expr.app e434 e7)
private abbrev e5433 : Expr := (Expr.pi e439 e5432)
private abbrev e5434 : Expr := (Expr.pi e1 e5433)
private abbrev e5435 : Expr := (Expr.app e5420 e434)
private abbrev e5436 : Expr := (Expr.app e5435 e7)
private abbrev e5437 : Expr := (Expr.app e5436 e5)
private abbrev e5438 : Expr := (Expr.proj 7 0 e5437)
private abbrev e5439 : Expr := (Expr.lam e5434 e5438)
private abbrev e5440 : Expr := (Expr.lam e1 e5439)
private abbrev e5441 : Expr := (Expr.app e5440 e557)
private abbrev e5442 : Expr := (Expr.app e5435 e557)
private abbrev e5443 : Expr := (Expr.app e5442 e5)
private abbrev e5444 : Expr := (Expr.proj 7 0 e5443)
private abbrev e5445 : Expr := (Expr.lam e5434 e5444)
private abbrev e5446 : Expr := (Expr.app e5445 e514)
private abbrev e5447 : Expr := (Expr.app e5442 e514)
private abbrev e5448 : Expr := (Expr.proj 7 0 e5447)
private abbrev e5450 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5451 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5452 : Expr := (Expr.app e5451 e345)
private abbrev e5453 : Expr := (Expr.app e437 e45)
private abbrev e5454 : Expr := (Expr.app e5453 e5)
private abbrev e5455 : Expr := (Expr.app e5452 e5454)
private abbrev e5456 : Expr := (Expr.lam e1 e5455)
private abbrev e5457 : Expr := (Expr.app e5450 e5456)
private abbrev e5458 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5459 : Expr := (Expr.app e5458 e398)
private abbrev e5460 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e5461 : Expr := (Expr.app e5459 e5460)
private abbrev e5462 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e5463 : Expr := (Expr.app e340 e5462)
private abbrev e5464 : Expr := (Expr.app e5461 e5463)
private abbrev e5465 : Expr := (Expr.app e5464 e5462)
private abbrev e5466 : Expr := (Expr.app e5457 e5465)
private abbrev e5467 : Expr := (Expr.app e5458 e407)
private abbrev e5468 : Expr := (Expr.app e5451 e100)
private abbrev e5469 : Expr := (Expr.app e437 e50)
private abbrev e5470 : Expr := (Expr.app e5469 e7)
private abbrev e5471 : Expr := (Expr.app e5468 e5470)
private abbrev e5472 : Expr := (Expr.app e5467 e5471)
private abbrev e5473 : Expr := (Expr.app e5472 e415)
private abbrev e5474 : Expr := (Expr.app e5473 e5)
private abbrev e5475 : Expr := (Expr.lam e5455 e5474)
private abbrev e5476 : Expr := (Expr.lam e1 e5475)
private abbrev e5477 : Expr := (Expr.app e5466 e5476)
private abbrev e5478 : Expr := (Expr.app e5477 e7)
private abbrev e5479 : Expr := (Expr.lam e5419 e5478)
private abbrev e5480 : Expr := (Expr.lam e1 e5479)
private abbrev e5481 : Expr := (Expr.lam e5415 e5480)
private abbrev e5482 : Expr := (Expr.app e5481 e434)
private abbrev e5483 : Expr := (Expr.app e5482 e557)
private abbrev e5484 : Expr := (Expr.app e5483 e514)
private abbrev e5485 : Expr := (Expr.app e434 e5)
private abbrev e5486 : Expr := (Expr.app e5451 e5485)
private abbrev e5487 : Expr := (Expr.app e5486 e439)
private abbrev e5488 : Expr := (Expr.lam e1 e5487)
private abbrev e5489 : Expr := (Expr.app e5450 e5488)
private abbrev e5490 : Expr := (Expr.app e434 e339)
private abbrev e5491 : Expr := (Expr.app e5458 e5490)
private abbrev e5492 : Expr := (Expr.app e5491 e5460)
private abbrev e5493 : Expr := (Expr.app e5492 e5463)
private abbrev e5494 : Expr := (Expr.app e5493 e5462)
private abbrev e5495 : Expr := (Expr.app e5489 e5494)
private abbrev e5496 : Expr := (Expr.app e434 e40)
private abbrev e5497 : Expr := (Expr.app e5458 e5496)
private abbrev e5498 : Expr := (Expr.app e5451 e5432)
private abbrev e5499 : Expr := (Expr.app e438 e7)
private abbrev e5500 : Expr := (Expr.app e5498 e5499)
private abbrev e5501 : Expr := (Expr.app e5497 e5500)
private abbrev e5502 : Expr := (Expr.app e5501 e415)
private abbrev e5503 : Expr := (Expr.app e5502 e5)
private abbrev e5504 : Expr := (Expr.lam e5487 e5503)
private abbrev e5505 : Expr := (Expr.lam e1 e5504)
private abbrev e5506 : Expr := (Expr.app e5495 e5505)
private abbrev e5507 : Expr := (Expr.app e5506 e7)
private abbrev e5508 : Expr := (Expr.lam e5434 e5507)
private abbrev e5509 : Expr := (Expr.lam e1 e5508)
private abbrev e5510 : Expr := (Expr.app e5509 e557)
private abbrev e5511 : Expr := (Expr.app e5506 e557)
private abbrev e5512 : Expr := (Expr.lam e5434 e5511)
private abbrev e5513 : Expr := (Expr.app e5512 e514)
private abbrev e5514 : Expr := (Expr.app e514 e339)
private abbrev e5515 : Expr := (Expr.app e5514 e5462)
private abbrev e5516 : Expr := (Expr.app e5492 e5515)
private abbrev e5517 : Expr := (Expr.app e5516 e5462)
private abbrev e5518 : Expr := (Expr.app e5489 e5517)
private abbrev e5519 : Expr := (Expr.app e514 e40)
private abbrev e5520 : Expr := (Expr.app e5519 e5)
private abbrev e5521 : Expr := (Expr.app e5501 e5520)
private abbrev e5522 : Expr := (Expr.app e5521 e5)
private abbrev e5523 : Expr := (Expr.lam e5487 e5522)
private abbrev e5524 : Expr := (Expr.lam e1 e5523)
private abbrev e5525 : Expr := (Expr.app e5518 e5524)
private abbrev e5526 : Expr := (Expr.app e5525 e557)
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5531 : Expr := (Expr.app e5530 e539)
private abbrev e5532 : Expr := (Expr.app e5531 e556)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e5535 : Expr := (Expr.app e5534 e539)
private abbrev e5322 : Expr := (Expr.app e542 e539)
private abbrev e5536 : Expr := (Expr.lam e5322 e533)
private abbrev e5537 : Expr := (Expr.app e5536 e556)
private abbrev e5538 : Expr := (Expr.proj 28 0 e556)
private abbrev e5539 : Expr := (Expr.app e554 e539)
private abbrev e5540 : Expr := (Expr.app e551 e539)
private abbrev e5541 : Expr := (Expr.app e5540 e539)
private abbrev e5542 : Expr := (Expr.app e37 e683)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e5560 : Expr := (Expr.app e5559 e5488)
private abbrev e5561 : Expr := (Expr.app e5560 e5517)
private abbrev e5562 : Expr := (Expr.app e5561 e5524)
private abbrev e5563 : Expr := (Expr.app e5562 e683)
private abbrev e5564 : Expr := (Expr.app e5488 e339)
private abbrev e5565 : Expr := (Expr.app e5488 e5)
private abbrev e5566 : Expr := (Expr.app e5488 e40)
private abbrev e5567 : Expr := (Expr.pi e5565 e5566)
private abbrev e5568 : Expr := (Expr.pi e1 e5567)
private abbrev e5569 : Expr := (Expr.app e5489 e8)
private abbrev e5570 : Expr := (Expr.app e5569 e7)
private abbrev e5571 : Expr := (Expr.app e5570 e5)
private abbrev e5572 : Expr := (Expr.app e771 e5571)
private abbrev e5573 : Expr := (Expr.lam e1 e5572)
private abbrev e5574 : Expr := (Expr.lam e5568 e5573)
private abbrev e5575 : Expr := (Expr.lam e5564 e5574)
private abbrev e5576 : Expr := (Expr.app e5575 e5517)
private abbrev e5577 : Expr := (Expr.app e5518 e7)
private abbrev e5578 : Expr := (Expr.app e5577 e5)
private abbrev e5579 : Expr := (Expr.app e771 e5578)
private abbrev e5580 : Expr := (Expr.lam e1 e5579)
private abbrev e5581 : Expr := (Expr.lam e5568 e5580)
private abbrev e5582 : Expr := (Expr.app e5581 e5524)
private abbrev e5583 : Expr := (Expr.app e5524 e5)
private abbrev e5584 : Expr := (Expr.app e5525 e5)
private abbrev e5585 : Expr := (Expr.app e5583 e5584)
private abbrev e5586 : Expr := (Expr.lam e1 e5585)
private abbrev e5587 : Expr := (Expr.app e5586 e683)
private abbrev e5588 : Expr := (Expr.app e5524 e683)
private abbrev e5589 : Expr := (Expr.app e5525 e683)
private abbrev e5590 : Expr := (Expr.app e5588 e5589)
private abbrev e5591 : Expr := (Expr.app e434 e683)
private abbrev e5592 : Expr := (Expr.app e5451 e5591)
private abbrev e5593 : Expr := (Expr.app e438 e683)
private abbrev e5594 : Expr := (Expr.app e5592 e5593)
private abbrev e5595 : Expr := (Expr.app e434 e5542)
private abbrev e5596 : Expr := (Expr.app e5458 e5595)
private abbrev e5597 : Expr := (Expr.app e5596 e5594)
private abbrev e5598 : Expr := (Expr.app e514 e5542)
private abbrev e5599 : Expr := (Expr.app e5598 e5)
private abbrev e5600 : Expr := (Expr.app e5597 e5599)
private abbrev e5601 : Expr := (Expr.app e5600 e5)
private abbrev e5602 : Expr := (Expr.lam e5594 e5601)
private abbrev e5603 : Expr := (Expr.app e5602 e5589)
private abbrev e5604 : Expr := (Expr.app e5598 e5589)
private abbrev e5605 : Expr := (Expr.app e5597 e5604)
private abbrev e5606 : Expr := (Expr.app e5605 e5589)
private abbrev e5608 : Expr := (Expr.app e513 e5542)
private abbrev e5609 : Expr := (Expr.app e5608 e5589)
private abbrev e5611 : Expr := (Expr.app e438 e5542)
private abbrev e5612 : Expr := (Expr.app e496 e5542)
private abbrev e5613 : Expr := (Expr.app e5612 e500)
private abbrev e5614 : Expr := (Expr.app e5613 e508)
private abbrev e5615 : Expr := (Expr.app e5614 e7)
private abbrev e5616 : Expr := (Expr.lam e1 e5615)
private abbrev e5617 : Expr := (Expr.lam e5611 e5616)
private abbrev e5618 : Expr := (Expr.app e5617 e5589)
private abbrev e5619 : Expr := (Expr.app e5614 e5589)
private abbrev e5620 : Expr := (Expr.lam e1 e5619)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5628 : Expr := (Expr.app e1971 e477)
private abbrev e5629 : Expr := (Expr.app e5628 e8)
private abbrev e5630 : Expr := (Expr.app e5629 e480)
private abbrev e5631 : Expr := (Expr.app e5630 e484)
private abbrev e5632 : Expr := (Expr.lam e448 e5631)
private abbrev e5633 : Expr := (Expr.lam e444 e5632)
private abbrev e5634 : Expr := (Expr.lam e1 e5633)
private abbrev e5635 : Expr := (Expr.lam e1 e5634)
private abbrev e5636 : Expr := (Expr.lam e5627 e5635)
private abbrev e5637 : Expr := (Expr.app e5636 e494)
private abbrev e5643 : Expr := (Expr.app e494 e5)
private abbrev e5644 : Expr := (Expr.app e5643 e339)
private abbrev e5645 : Expr := (Expr.pi e1 e5644)
private abbrev e5646 : Expr := (Expr.app e494 e7)
private abbrev e5647 : Expr := (Expr.app e5646 e445)
private abbrev e5648 : Expr := (Expr.pi e1 e5647)
private abbrev e5649 : Expr := (Expr.pi e1 e5648)
private abbrev e5650 : Expr := (Expr.app e494 e50)
private abbrev e5651 : Expr := (Expr.app e5650 e5)
private abbrev e5652 : Expr := (Expr.lam e1 e5651)
private abbrev e5653 : Expr := (Expr.app e1971 e5652)
private abbrev e5654 : Expr := (Expr.app e5653 e8)
private abbrev e5655 : Expr := (Expr.app e5654 e480)
private abbrev e5656 : Expr := (Expr.app e5655 e484)
private abbrev e5657 : Expr := (Expr.lam e5649 e5656)
private abbrev e5658 : Expr := (Expr.lam e5645 e5657)
private abbrev e5659 : Expr := (Expr.lam e1 e5658)
private abbrev e5660 : Expr := (Expr.lam e1 e5659)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e5780 : Expr := (Expr.app e5779 e5488)
private abbrev e5781 : Expr := (Expr.app e5780 e5517)
private abbrev e5782 : Expr := (Expr.app e5781 e5524)
private abbrev e5783 : Expr := (Expr.lam e5568 e7)
private abbrev e5784 : Expr := (Expr.lam e5564 e5783)
private abbrev e5785 : Expr := (Expr.app e5784 e5517)
private abbrev e5786 : Expr := (Expr.lam e5568 e5517)
private abbrev e5787 : Expr := (Expr.app e5786 e5524)
private abbrev e5773 : Expr := (Expr.proj 7 0 e5589)
private abbrev e5789 : Expr := (Expr.app e513 e339)
private abbrev e5790 : Expr := (Expr.app e5789 e5462)
private abbrev e5792 : Expr := (Expr.app e496 e339)
private abbrev e5793 : Expr := (Expr.app e5792 e500)
private abbrev e5794 : Expr := (Expr.app e5793 e508)
private abbrev e5795 : Expr := (Expr.app e5794 e7)
private abbrev e5796 : Expr := (Expr.lam e1 e5795)
private abbrev e5797 : Expr := (Expr.lam e498 e5796)
private abbrev e5798 : Expr := (Expr.app e5797 e5462)
private abbrev e5799 : Expr := (Expr.app e5794 e5462)
private abbrev e5800 : Expr := (Expr.lam e1 e5799)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e6079 : Expr := (Expr.lam e1 e0)
private abbrev e6117 : Expr := (Expr.app e6079 e339)
private abbrev e6118 : Expr := (Expr.app e6079 e5)
private abbrev e6119 : Expr := (Expr.app e6079 e40)
private abbrev e6120 : Expr := (Expr.pi e6118 e6119)
private abbrev e6121 : Expr := (Expr.pi e1 e6120)
private abbrev e6078 : Expr := (Expr.const 3 [(Level.succ (Level.succ Level.zero))])
private abbrev e6080 : Expr := (Expr.app e6078 e6079)
private abbrev e6122 : Expr := (Expr.app e6080 e8)
private abbrev e6123 : Expr := (Expr.app e6122 e7)
private abbrev e6124 : Expr := (Expr.app e6123 e5)
private abbrev e6125 : Expr := (Expr.app e771 e6124)
private abbrev e6126 : Expr := (Expr.lam e1 e6125)
private abbrev e6127 : Expr := (Expr.lam e6121 e6126)
private abbrev e6128 : Expr := (Expr.lam e6117 e6127)
private abbrev e6103 : Expr := (Expr.pi e1 e5303)
private abbrev e6104 : Expr := (Expr.app e6078 e45)
private abbrev e6105 : Expr := (Expr.app e6104 e8)
private abbrev e6106 : Expr := (Expr.app e6105 e7)
private abbrev e6107 : Expr := (Expr.app e6106 e5)
private abbrev e6108 : Expr := (Expr.app e771 e6107)
private abbrev e6109 : Expr := (Expr.lam e1 e6108)
private abbrev e6110 : Expr := (Expr.lam e344 e6109)
private abbrev e6111 : Expr := (Expr.lam e340 e6110)
private abbrev e6112 : Expr := (Expr.lam e6103 e6111)
private abbrev e6113 : Expr := (Expr.app e6112 e6079)
private abbrev e6129 : Expr := (Expr.app e6128 e5460)
private abbrev e6114 : Expr := (Expr.app e6113 e5460)
private abbrev e6081 : Expr := (Expr.app e6080 e5460)
private abbrev e6130 : Expr := (Expr.app e6081 e7)
private abbrev e6131 : Expr := (Expr.app e6130 e5)
private abbrev e6132 : Expr := (Expr.app e771 e6131)
private abbrev e6133 : Expr := (Expr.lam e1 e6132)
private abbrev e6134 : Expr := (Expr.lam e6121 e6133)
private abbrev e8886 : Expr := (Expr.fvar 4 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1915 : Expr := (Expr.const 177 [])
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e12067 : Expr := (Expr.fvar 5 e1)
private abbrev e12068 : Expr := (Expr.app e37 e12067)
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e18998 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e18999 : Expr := (Expr.app e18998 e8)
private abbrev e19000 : Expr := (Expr.app e18999 e7)
private abbrev e19001 : Expr := (Expr.app e19000 e5)
private abbrev e19002 : Expr := (Expr.pi e19001 e271)
private abbrev e19003 : Expr := (Expr.pi e5281 e19002)
private abbrev e19004 : Expr := (Expr.pi e0 e19003)
private abbrev e19005 : Expr := (Expr.pi e0 e19004)
private abbrev e19006 : Expr := (Expr.app e18998 e1)
private abbrev e19007 : Expr := (Expr.app e19006 e7)
private abbrev e19008 : Expr := (Expr.app e19007 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e19014 : Expr := (Expr.pi e19013 e5300)
private abbrev e19015 : Expr := (Expr.pi e5281 e19014)
private abbrev e19016 : Expr := (Expr.app e19012 e1)
private abbrev e19017 : Expr := (Expr.pi e19016 e334)
private abbrev e19018 : Expr := (Expr.app e2164 e5)
private abbrev e19019 : Expr := (Expr.app e18998 e7)
private abbrev e19020 : Expr := (Expr.app e19019 e7)
private abbrev e19021 : Expr := (Expr.app e19020 e7)
private abbrev e19022 : Expr := (Expr.pi e19018 e19021)
private abbrev e19023 : Expr := (Expr.pi e0 e19022)
private abbrev e19024 : Expr := (Expr.pi e2165 e19016)
private abbrev e20883 : Expr := (Expr.pi e5415 e5415)
private abbrev e20884 : Expr := (Expr.app e1909 e4972)
private abbrev e20885 : Expr := (Expr.app e20884 e4964)
private abbrev e20886 : Expr := (Expr.pi e20885 e1)
private abbrev e20887 : Expr := (Expr.fvar 2 e20885)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e20879 : Expr := (Expr.app e3358 e4964)
private abbrev e20880 : Expr := (Expr.pi e20879 e1)
private abbrev e20881 : Expr := (Expr.pi e1 e20880)
private abbrev e3636 : Expr := (Expr.app e3358 e7)
private abbrev e3637 : Expr := (Expr.pi e3636 e1)
private abbrev e3638 : Expr := (Expr.pi e1 e3637)
private abbrev e3639 : Expr := (Expr.lam e1 e3638)
private abbrev e3640 : Expr := (Expr.app e437 e3639)
private abbrev e20878 : Expr := (Expr.app e3640 e4964)
private abbrev e20882 : Expr := (Expr.pi e20878 e20881)
private abbrev e20888 : Expr := (Expr.fvar 1 e20878)
private abbrev e3641 : Expr := (Expr.app e3640 e5)
private abbrev e3642 : Expr := (Expr.app e3358 e8)
private abbrev e3643 : Expr := (Expr.pi e3642 e1)
private abbrev e3644 : Expr := (Expr.pi e1 e3643)
private abbrev e3645 : Expr := (Expr.pi e3641 e3644)
private abbrev e3646 : Expr := (Expr.pi e1 e3645)
private abbrev e20876 : Expr := (Expr.pi e16117 e3646)
private abbrev e20877 : Expr := (Expr.fvar 1 e16117)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e3647 : Expr := (Expr.pi e2837 e3646)
private abbrev e3648 : Expr := (Expr.pi e1 e3647)
private abbrev e20936 : Expr := (Expr.app e3640 e5965)
private abbrev e20949 : Expr := (Expr.app e1909 e8886)
private abbrev e20950 : Expr := (Expr.app e20949 e5965)
private abbrev e20990 : Expr := (Expr.pi e1911 e0)
private abbrev e20991 : Expr := (Expr.pi e1 e20990)
private abbrev e20992 : Expr := (Expr.pi e20991 e1990)
private abbrev e20993 : Expr := (Expr.pi e1 e20992)
private abbrev e3649 : Expr := (Expr.const 184 [(Level.succ Level.zero)])
private abbrev e20952 : Expr := (Expr.app e20949 e5)
private abbrev e20994 : Expr := (Expr.pi e20952 e0)
private abbrev e20995 : Expr := (Expr.pi e1 e20994)
private abbrev e20958 : Expr := (Expr.app e20949 e445)
private abbrev e20996 : Expr := (Expr.pi e20958 e1985)
private abbrev e20997 : Expr := (Expr.pi e1 e20996)
private abbrev e20998 : Expr := (Expr.pi e20997 e80)
private abbrev e20999 : Expr := (Expr.pi e20952 e20998)
private abbrev e21000 : Expr := (Expr.pi e1 e20999)
private abbrev e21001 : Expr := (Expr.pi e20995 e21000)
private abbrev e20951 : Expr := (Expr.app e3649 e8886)
private abbrev e21002 : Expr := (Expr.app e20949 e12067)
private abbrev e21003 : Expr := (Expr.app e3640 e12067)
private abbrev e21004 : Expr := (Expr.pi e21003 e1)
private abbrev e21007 : Expr := (Expr.fvar 6 e21003)
private abbrev e21008 : Expr := (Expr.pi e21002 e0)
private abbrev e21005 : Expr := (Expr.lam e21002 e21004)
private abbrev e21006 : Expr := (Expr.fvar 6 e21002)
private abbrev e3651 : Expr := (Expr.app e3640 e7)
private abbrev e3652 : Expr := (Expr.pi e3651 e1)
private abbrev e20953 : Expr := (Expr.lam e20952 e3652)
private abbrev e20954 : Expr := (Expr.lam e1 e20953)
private abbrev e21009 : Expr := (Expr.app e20954 e40)
private abbrev e21010 : Expr := (Expr.app e21009 e5)
private abbrev e21011 : Expr := (Expr.pi e20958 e21010)
private abbrev e21012 : Expr := (Expr.pi e1 e21011)
private abbrev e21013 : Expr := (Expr.app e20954 e8)
private abbrev e21014 : Expr := (Expr.app e21013 e7)
private abbrev e21015 : Expr := (Expr.pi e21012 e21014)
private abbrev e21016 : Expr := (Expr.pi e20952 e21015)
private abbrev e21017 : Expr := (Expr.pi e1 e21016)
private abbrev e20955 : Expr := (Expr.app e20951 e20954)
private abbrev e21018 : Expr := (Expr.app e20954 e5965)
private abbrev e21019 : Expr := (Expr.app e21018 e7)
private abbrev e21020 : Expr := (Expr.pi e21012 e21019)
private abbrev e21021 : Expr := (Expr.pi e20950 e21020)
private abbrev e20956 : Expr := (Expr.app e20955 e5965)
private abbrev e20986 : Expr := (Expr.fvar 5 e20950)
private abbrev e21022 : Expr := (Expr.app e21018 e20986)
private abbrev e21023 : Expr := (Expr.pi e21012 e21022)
private abbrev e20987 : Expr := (Expr.app e20956 e20986)
private abbrev e21024 : Expr := (Expr.app e20949 e12068)
private abbrev e21025 : Expr := (Expr.app e3640 e12068)
private abbrev e21056 : Expr := (Expr.pi e0 e3666)
private abbrev e3698 : Expr := (Expr.const 166 [(Level.succ Level.zero)])
private abbrev e4033 : Expr := (Expr.pi e7 e1)
private abbrev e21057 : Expr := (Expr.pi e765 e1)
private abbrev e21058 : Expr := (Expr.pi e21057 e1)
private abbrev e21059 : Expr := (Expr.pi e4033 e21058)
private abbrev e21060 : Expr := (Expr.pi e3660 e21059)
private abbrev e21061 : Expr := (Expr.pi e9 e21060)
private abbrev e3699 : Expr := (Expr.app e3698 e1)
private abbrev e20959 : Expr := (Expr.app e4965 e8886)
private abbrev e21062 : Expr := (Expr.app e1868 e20959)
private abbrev e21063 : Expr := (Expr.pi e20959 e1)
private abbrev e20977 : Expr := (Expr.app e764 e20959)
private abbrev e21064 : Expr := (Expr.pi e20977 e1)
private abbrev e21065 : Expr := (Expr.pi e21064 e1)
private abbrev e21066 : Expr := (Expr.pi e21063 e21065)
private abbrev e21067 : Expr := (Expr.pi e21062 e21066)
private abbrev e20960 : Expr := (Expr.app e3699 e20959)
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e11416 : Expr := (Expr.app e1868 e4966)
private abbrev e11417 : Expr := (Expr.pi e1 e11416)
private abbrev e20890 : Expr := (Expr.app e1915 e4964)
private abbrev e20961 : Expr := (Expr.app e20890 e8886)
private abbrev e20962 : Expr := (Expr.app e20960 e20961)
private abbrev e21047 : Expr := (Expr.fvar 7 e21025)
private abbrev e21074 : Expr := (Expr.app e5451 e360)
private abbrev e21075 : Expr := (Expr.app e21074 e5)
private abbrev e21076 : Expr := (Expr.lam e0 e21075)
private abbrev e21077 : Expr := (Expr.lam e1 e21076)
private abbrev e21078 : Expr := (Expr.app e6081 e21077)
private abbrev e21079 : Expr := (Expr.app e21078 e5)
private abbrev e21080 : Expr := (Expr.lam e1 e21079)
private abbrev e21081 : Expr := (Expr.lam e5415 e21080)
private abbrev e21082 : Expr := (Expr.app e21081 e3639)
private abbrev e21083 : Expr := (Expr.app e21082 e12068)
private abbrev e21084 : Expr := (Expr.app e3639 e7)
private abbrev e21085 : Expr := (Expr.app e5451 e21084)
private abbrev e21086 : Expr := (Expr.app e21085 e5)
private abbrev e21087 : Expr := (Expr.lam e0 e21086)
private abbrev e21088 : Expr := (Expr.lam e1 e21087)
private abbrev e21089 : Expr := (Expr.app e6081 e21088)
private abbrev e21090 : Expr := (Expr.app e21089 e5)
private abbrev e21091 : Expr := (Expr.lam e1 e21090)
private abbrev e21092 : Expr := (Expr.app e21091 e12068)
private abbrev e21093 : Expr := (Expr.app e21089 e12068)
private abbrev e21094 : Expr := (Expr.app e6114 e21088)
private abbrev e21095 : Expr := (Expr.app e21094 e12067)
private abbrev e21096 : Expr := (Expr.app e6134 e21088)
private abbrev e21097 : Expr := (Expr.app e21088 e5)
private abbrev e21098 : Expr := (Expr.app e21097 e21090)
private abbrev e21099 : Expr := (Expr.lam e1 e21098)
private abbrev e21100 : Expr := (Expr.app e21099 e12067)
private abbrev e21101 : Expr := (Expr.app e21088 e12067)
private abbrev e21102 : Expr := (Expr.app e21089 e12067)
private abbrev e21103 : Expr := (Expr.app e21101 e21102)
private abbrev e21104 : Expr := (Expr.app e3639 e12067)
private abbrev e21105 : Expr := (Expr.app e5451 e21104)
private abbrev e21106 : Expr := (Expr.app e21105 e5)
private abbrev e21107 : Expr := (Expr.lam e0 e21106)
private abbrev e21108 : Expr := (Expr.app e21107 e21102)
private abbrev e21109 : Expr := (Expr.app e21105 e21102)
private abbrev e21048 : Expr := (Expr.proj 7 0 e21047)
private abbrev e21116 : Expr := (Expr.app e3358 e12067)
private abbrev e21117 : Expr := (Expr.pi e21116 e1)
private abbrev e21118 : Expr := (Expr.pi e1 e21117)
private abbrev e20963 : Expr := (Expr.app e3407 e8886)
private abbrev e20964 : Expr := (Expr.app e20963 e4964)
private abbrev e21119 : Expr := (Expr.app e1909 e20964)
private abbrev e21120 : Expr := (Expr.app e21119 e12067)
private abbrev e21121 : Expr := (Expr.pi e21120 e1)
private abbrev e21049 : Expr := (Expr.app e21048 e20964)
private abbrev e3707 : Expr := (Expr.const 189 [])
private abbrev e21122 : Expr := (Expr.app e109 e8886)
private abbrev e21123 : Expr := (Expr.app e20949 e3333)
private abbrev e21124 : Expr := (Expr.app e20963 e50)
private abbrev e21125 : Expr := (Expr.app e1909 e21124)
private abbrev e21126 : Expr := (Expr.app e21125 e45)
private abbrev e21127 : Expr := (Expr.pi e21123 e21126)
private abbrev e21128 : Expr := (Expr.pi e21122 e21127)
private abbrev e21129 : Expr := (Expr.pi e2843 e21128)
private abbrev e21130 : Expr := (Expr.pi e1 e21129)
private abbrev e21131 : Expr := (Expr.pi e1 e21130)
private abbrev e20966 : Expr := (Expr.app e3707 e8886)
private abbrev e21132 : Expr := (Expr.app e21119 e45)
private abbrev e21133 : Expr := (Expr.pi e21123 e21132)
private abbrev e21134 : Expr := (Expr.pi e20959 e21133)
private abbrev e21135 : Expr := (Expr.pi e16117 e21134)
private abbrev e21136 : Expr := (Expr.pi e1 e21135)
private abbrev e20967 : Expr := (Expr.app e20966 e4964)
private abbrev e21137 : Expr := (Expr.app e523 e12067)
private abbrev e21138 : Expr := (Expr.app e21137 e557)
private abbrev e21139 : Expr := (Expr.app e20949 e21138)
private abbrev e21140 : Expr := (Expr.pi e21139 e21120)
private abbrev e21141 : Expr := (Expr.pi e20959 e21140)
private abbrev e21142 : Expr := (Expr.pi e16117 e21141)
private abbrev e21026 : Expr := (Expr.app e20967 e12067)
private abbrev e21027 : Expr := (Expr.app e21026 e20877)
private abbrev e21068 : Expr := (Expr.fvar 8 e20959)
private abbrev e21069 : Expr := (Expr.app e21027 e21068)
private abbrev e21038 : Expr := (Expr.fvar 6 e21024)
private abbrev e21143 : Expr := (Expr.app e11459 e8886)
private abbrev e21144 : Expr := (Expr.app e21143 e12068)
private abbrev e21145 : Expr := (Expr.app e21143 e21138)
private abbrev e21146 : Expr := (Expr.app e11464 e8886)
private abbrev e21147 : Expr := (Expr.app e21146 e21138)
private abbrev e21148 : Expr := (Expr.app e21146 e12068)
private abbrev e21149 : Expr := (Expr.app e1906 e8886)
private abbrev e21150 : Expr := (Expr.app e21149 e12068)
private abbrev e21151 : Expr := (Expr.app e21149 e21138)
private abbrev e21152 : Expr := (Expr.app e5339 e12067)
private abbrev e21153 : Expr := (Expr.app e21152 e557)
private abbrev e21154 : Expr := (Expr.app e5351 e12067)
private abbrev e21155 : Expr := (Expr.app e21154 e557)
private abbrev e21156 : Expr := (Expr.app e5386 e12067)
private abbrev e21157 : Expr := (Expr.app e5382 e12067)
private abbrev e21158 : Expr := (Expr.app e21157 e5)
private abbrev e21159 : Expr := (Expr.lam e1 e21158)
private abbrev e21160 : Expr := (Expr.app e21159 e557)
private abbrev e21161 : Expr := (Expr.app e21157 e557)
private abbrev e21162 : Expr := (Expr.app e5397 e12067)
private abbrev e21163 : Expr := (Expr.app e21162 e557)
private abbrev e21164 : Expr := (Expr.app e5402 e12067)
private abbrev e21165 : Expr := (Expr.app e21164 e557)
private abbrev e21166 : Expr := (Expr.app e519 e12067)
private abbrev e21167 : Expr := (Expr.app e21166 e557)
private abbrev e21170 : Expr := (Expr.app e515 e12067)
private abbrev e21171 : Expr := (Expr.lam e1 e21170)
private abbrev e21168 : Expr := (Expr.app e518 e12067)
private abbrev e21172 : Expr := (Expr.app e21171 e557)
private abbrev e21169 : Expr := (Expr.app e21168 e557)
private abbrev e21173 : Expr := (Expr.app e5413 e12067)
private abbrev e21174 : Expr := (Expr.app e5430 e12067)
private abbrev e21175 : Expr := (Expr.app e5448 e12067)
private abbrev e21176 : Expr := (Expr.app e5604 e12067)
private abbrev e21177 : Expr := (Expr.app e5609 e12067)
private abbrev e21178 : Expr := (Expr.app e5620 e12067)
private abbrev e21179 : Expr := (Expr.app e495 e12067)
private abbrev e21180 : Expr := (Expr.app e21179 e5542)
private abbrev e21181 : Expr := (Expr.app e21180 e500)
private abbrev e21182 : Expr := (Expr.app e21181 e508)
private abbrev e21183 : Expr := (Expr.app e21182 e5589)
private abbrev e21184 : Expr := (Expr.app e5637 e12067)
private abbrev e21185 : Expr := (Expr.app e21184 e5542)
private abbrev e21186 : Expr := (Expr.app e21185 e500)
private abbrev e21187 : Expr := (Expr.app e21186 e508)
private abbrev e21188 : Expr := (Expr.app e21187 e5589)
private abbrev e21189 : Expr := (Expr.app e5660 e12067)
private abbrev e21190 : Expr := (Expr.app e494 e12067)
private abbrev e21191 : Expr := (Expr.app e21190 e5)
private abbrev e21192 : Expr := (Expr.lam e1 e21191)
private abbrev e21193 : Expr := (Expr.app e1971 e21192)
private abbrev e21194 : Expr := (Expr.app e21193 e8)
private abbrev e21195 : Expr := (Expr.app e7 e12067)
private abbrev e21196 : Expr := (Expr.app e21194 e21195)
private abbrev e21197 : Expr := (Expr.app e21195 e5)
private abbrev e21198 : Expr := (Expr.lam e1 e21197)
private abbrev e21199 : Expr := (Expr.app e21196 e21198)
private abbrev e21200 : Expr := (Expr.lam e5649 e21199)
private abbrev e21201 : Expr := (Expr.lam e5645 e21200)
private abbrev e21202 : Expr := (Expr.lam e1 e21201)
private abbrev e21203 : Expr := (Expr.app e21202 e5542)
private abbrev e21204 : Expr := (Expr.app e21193 e5542)
private abbrev e21205 : Expr := (Expr.app e21204 e21195)
private abbrev e21206 : Expr := (Expr.app e21205 e21198)
private abbrev e21207 : Expr := (Expr.lam e5649 e21206)
private abbrev e21208 : Expr := (Expr.lam e5645 e21207)
private abbrev e21209 : Expr := (Expr.app e21208 e500)
private abbrev e21210 : Expr := (Expr.app e500 e12067)
private abbrev e21211 : Expr := (Expr.app e21204 e21210)
private abbrev e21212 : Expr := (Expr.app e21211 e21198)
private abbrev e21213 : Expr := (Expr.lam e5649 e21212)
private abbrev e21214 : Expr := (Expr.app e21213 e508)
private abbrev e21215 : Expr := (Expr.app e508 e12067)
private abbrev e21216 : Expr := (Expr.app e21215 e5)
private abbrev e21217 : Expr := (Expr.lam e1 e21216)
private abbrev e21218 : Expr := (Expr.app e21211 e21217)
private abbrev e21219 : Expr := (Expr.app e21218 e5589)
private abbrev e21220 : Expr := (Expr.app e5698 e21192)
private abbrev e21221 : Expr := (Expr.app e21220 e5542)
private abbrev e21222 : Expr := (Expr.app e21221 e21210)
private abbrev e21223 : Expr := (Expr.app e21222 e21217)
private abbrev e21224 : Expr := (Expr.app e21223 e5589)
private abbrev e21225 : Expr := (Expr.app e21192 e339)
private abbrev e21226 : Expr := (Expr.app e21192 e445)
private abbrev e21227 : Expr := (Expr.pi e1 e21226)
private abbrev e21228 : Expr := (Expr.app e5450 e21192)
private abbrev e21229 : Expr := (Expr.app e21228 e7)
private abbrev e21230 : Expr := (Expr.app e21192 e5)
private abbrev e21231 : Expr := (Expr.lam e21230 e90)
private abbrev e21232 : Expr := (Expr.lam e1 e21231)
private abbrev e21233 : Expr := (Expr.app e21229 e21232)
private abbrev e21234 : Expr := (Expr.app e21233 e8)
private abbrev e21235 : Expr := (Expr.lam e21227 e21234)
private abbrev e21236 : Expr := (Expr.lam e21225 e21235)
private abbrev e21237 : Expr := (Expr.lam e1 e21236)
private abbrev e21238 : Expr := (Expr.app e21237 e5542)
private abbrev e21239 : Expr := (Expr.app e21233 e5542)
private abbrev e21240 : Expr := (Expr.lam e21227 e21239)
private abbrev e21241 : Expr := (Expr.lam e21225 e21240)
private abbrev e21242 : Expr := (Expr.app e21241 e21210)
private abbrev e21243 : Expr := (Expr.app e21228 e21210)
private abbrev e21244 : Expr := (Expr.app e21243 e21232)
private abbrev e21245 : Expr := (Expr.app e21244 e5542)
private abbrev e21246 : Expr := (Expr.lam e21227 e21245)
private abbrev e21247 : Expr := (Expr.app e21246 e21217)
private abbrev e21248 : Expr := (Expr.app e21217 e7)
private abbrev e21249 : Expr := (Expr.lam e21230 e21248)
private abbrev e21250 : Expr := (Expr.lam e1 e21249)
private abbrev e21251 : Expr := (Expr.app e21243 e21250)
private abbrev e21252 : Expr := (Expr.app e21251 e5542)
private abbrev e21253 : Expr := (Expr.app e5559 e21192)
private abbrev e21254 : Expr := (Expr.app e21253 e21210)
private abbrev e21255 : Expr := (Expr.app e21254 e21250)
private abbrev e21256 : Expr := (Expr.app e21255 e683)
private abbrev e21257 : Expr := (Expr.app e21192 e40)
private abbrev e21258 : Expr := (Expr.pi e21230 e21257)
private abbrev e21259 : Expr := (Expr.pi e1 e21258)
private abbrev e21260 : Expr := (Expr.app e21228 e8)
private abbrev e21261 : Expr := (Expr.app e21260 e7)
private abbrev e21262 : Expr := (Expr.app e21261 e5)
private abbrev e21263 : Expr := (Expr.app e771 e21262)
private abbrev e21264 : Expr := (Expr.lam e1 e21263)
private abbrev e21265 : Expr := (Expr.lam e21259 e21264)
private abbrev e21266 : Expr := (Expr.lam e21225 e21265)
private abbrev e21267 : Expr := (Expr.app e21266 e21210)
private abbrev e21268 : Expr := (Expr.app e21243 e7)
private abbrev e21269 : Expr := (Expr.app e21268 e5)
private abbrev e21270 : Expr := (Expr.app e771 e21269)
private abbrev e21271 : Expr := (Expr.lam e1 e21270)
private abbrev e21272 : Expr := (Expr.lam e21259 e21271)
private abbrev e21273 : Expr := (Expr.app e21272 e21250)
private abbrev e21274 : Expr := (Expr.app e21250 e5)
private abbrev e21275 : Expr := (Expr.app e21251 e5)
private abbrev e21276 : Expr := (Expr.app e21274 e21275)
private abbrev e21277 : Expr := (Expr.lam e1 e21276)
private abbrev e21278 : Expr := (Expr.app e21277 e683)
private abbrev e21279 : Expr := (Expr.app e21250 e683)
private abbrev e21280 : Expr := (Expr.app e21251 e683)
private abbrev e21281 : Expr := (Expr.app e21279 e21280)
private abbrev e21282 : Expr := (Expr.app e21192 e683)
private abbrev e21283 : Expr := (Expr.app e21217 e683)
private abbrev e21284 : Expr := (Expr.lam e21282 e21283)
private abbrev e21285 : Expr := (Expr.app e21284 e21280)
private abbrev e21286 : Expr := (Expr.app e21215 e683)
private abbrev e21287 : Expr := (Expr.app e503 e12067)
private abbrev e21288 : Expr := (Expr.app e37 e21287)
private abbrev e21289 : Expr := (Expr.lam e502 e21288)
private abbrev e21290 : Expr := (Expr.lam e1 e21289)
private abbrev e21291 : Expr := (Expr.app e21290 e683)
private abbrev e21292 : Expr := (Expr.lam e5611 e21288)
private abbrev e21293 : Expr := (Expr.app e21292 e5589)
private abbrev e21294 : Expr := (Expr.app e5773 e12067)
private abbrev e21295 : Expr := (Expr.app e37 e21294)
private abbrev e21296 : Expr := (Expr.app e5515 e12067)
private abbrev e21297 : Expr := (Expr.app e5790 e12067)
private abbrev e21298 : Expr := (Expr.app e5800 e12067)
private abbrev e21299 : Expr := (Expr.app e21179 e339)
private abbrev e21300 : Expr := (Expr.app e21299 e500)
private abbrev e21301 : Expr := (Expr.app e21300 e508)
private abbrev e21302 : Expr := (Expr.app e21301 e5462)
private abbrev e21303 : Expr := (Expr.app e21184 e339)
private abbrev e21304 : Expr := (Expr.app e21303 e500)
private abbrev e21305 : Expr := (Expr.app e21304 e508)
private abbrev e21306 : Expr := (Expr.app e21305 e5462)
private abbrev e21307 : Expr := (Expr.app e21202 e339)
private abbrev e21308 : Expr := (Expr.app e21193 e339)
private abbrev e21309 : Expr := (Expr.app e21308 e21195)
private abbrev e21310 : Expr := (Expr.app e21309 e21198)
private abbrev e21311 : Expr := (Expr.lam e5649 e21310)
private abbrev e21312 : Expr := (Expr.lam e5645 e21311)
private abbrev e21313 : Expr := (Expr.app e21312 e500)
private abbrev e21314 : Expr := (Expr.app e21308 e21210)
private abbrev e21315 : Expr := (Expr.app e21314 e21198)
private abbrev e21316 : Expr := (Expr.lam e5649 e21315)
private abbrev e21317 : Expr := (Expr.app e21316 e508)
private abbrev e21318 : Expr := (Expr.app e21314 e21217)
private abbrev e21319 : Expr := (Expr.app e21318 e5462)
private abbrev e21320 : Expr := (Expr.app e21220 e339)
private abbrev e21321 : Expr := (Expr.app e21320 e21210)
private abbrev e21322 : Expr := (Expr.app e21321 e21217)
private abbrev e21323 : Expr := (Expr.app e21322 e5462)
private abbrev e21324 : Expr := (Expr.app e21237 e339)
private abbrev e21325 : Expr := (Expr.app e21233 e339)
private abbrev e21326 : Expr := (Expr.lam e21227 e21325)
private abbrev e21327 : Expr := (Expr.lam e21225 e21326)
private abbrev e21328 : Expr := (Expr.app e21327 e21210)
private abbrev e21329 : Expr := (Expr.app e21244 e339)
private abbrev e21330 : Expr := (Expr.lam e21227 e21329)
private abbrev e21331 : Expr := (Expr.app e21330 e21217)
private abbrev e21332 : Expr := (Expr.app e21251 e339)
private abbrev e21333 : Expr := (Expr.app e5779 e21192)
private abbrev e21334 : Expr := (Expr.app e21333 e21210)
private abbrev e21335 : Expr := (Expr.app e21334 e21250)
private abbrev e21336 : Expr := (Expr.lam e21259 e7)
private abbrev e21337 : Expr := (Expr.lam e21225 e21336)
private abbrev e21338 : Expr := (Expr.app e21337 e21210)
private abbrev e21339 : Expr := (Expr.lam e21259 e21210)
private abbrev e21340 : Expr := (Expr.app e21339 e21250)
private abbrev e21341 : Expr := (Expr.lam e498 e12067)
private abbrev e21342 : Expr := (Expr.app e21341 e5462)
private abbrev e21070 : Expr := (Expr.app e21069 e21038)
private abbrev e21071 : Expr := (Expr.app e21049 e21070)
private abbrev e21344 : Expr := (Expr.pi e21025 e1)
private abbrev e21353 : Expr := (Expr.lam e21024 e21344)
private abbrev e21349 : Expr := (Expr.app e20954 e12068)
private abbrev e21354 : Expr := (Expr.app e21353 e21038)
private abbrev e21352 : Expr := (Expr.app e21349 e21038)
private abbrev e21350 : Expr := (Expr.app e21349 e5)
private abbrev e21351 : Expr := (Expr.pi e21024 e21350)
private abbrev e21345 : Expr := (Expr.pi e21024 e21344)
private abbrev e3659 : Expr := (Expr.app e3640 e40)
private abbrev e21346 : Expr := (Expr.pi e3659 e1)
private abbrev e21347 : Expr := (Expr.pi e20958 e21346)
private abbrev e21348 : Expr := (Expr.pi e1 e21347)
private abbrev e21355 : Expr := (Expr.pi e20936 e1)
private abbrev e21356 : Expr := (Expr.lam e20950 e21355)
private abbrev e21357 : Expr := (Expr.app e21356 e20986)
private abbrev e20945 : Expr := (Expr.fvar 3 e20936)
private abbrev e21028 : Expr := (Expr.app e21027 e5)
private abbrev e21039 : Expr := (Expr.app e21028 e21038)
private abbrev e21050 : Expr := (Expr.app e21049 e21039)
private abbrev e21812 : Expr := (Expr.lam e20959 e21050)
private abbrev e21813 : Expr := (Expr.app e20962 e21812)
private abbrev e21793 : Expr := (Expr.lam e20977 e8886)
private abbrev e21343 : Expr := (Expr.fvar 5 e20977)
private abbrev e21814 : Expr := (Expr.app e21813 e21793)
private abbrev e3343 : Expr := (Expr.proj 7 0 e7)
private abbrev e20965 : Expr := (Expr.app e3343 e20964)
private abbrev e21040 : Expr := (Expr.app e20965 e21039)
private abbrev e21808 : Expr := (Expr.lam e20959 e21040)
private abbrev e21809 : Expr := (Expr.app e20962 e21808)
private abbrev e21810 : Expr := (Expr.app e21809 e21793)
private abbrev e21811 : Expr := (Expr.lam e21025 e21810)
private abbrev e21029 : Expr := (Expr.app e21028 e8)
private abbrev e21030 : Expr := (Expr.app e20965 e21029)
private abbrev e21803 : Expr := (Expr.lam e20959 e21030)
private abbrev e21804 : Expr := (Expr.app e20962 e21803)
private abbrev e21805 : Expr := (Expr.app e21804 e21793)
private abbrev e21806 : Expr := (Expr.lam e21025 e21805)
private abbrev e21807 : Expr := (Expr.lam e21024 e21806)
private abbrev e20968 : Expr := (Expr.app e20967 e45)
private abbrev e20969 : Expr := (Expr.app e20968 e20877)
private abbrev e20970 : Expr := (Expr.app e20969 e5)
private abbrev e20971 : Expr := (Expr.app e20970 e8)
private abbrev e20972 : Expr := (Expr.app e20965 e20971)
private abbrev e21791 : Expr := (Expr.lam e20959 e20972)
private abbrev e21792 : Expr := (Expr.app e20962 e21791)
private abbrev e21794 : Expr := (Expr.app e21792 e21793)
private abbrev e21795 : Expr := (Expr.lam e3659 e21794)
private abbrev e21796 : Expr := (Expr.lam e20958 e21795)
private abbrev e21797 : Expr := (Expr.lam e1 e21796)
private abbrev e21801 : Expr := (Expr.app e20987 e21797)
private abbrev e21802 : Expr := (Expr.app e21801 e20945)
private abbrev e21358 : Expr := (Expr.pi e20950 e1)
private abbrev e20957 : Expr := (Expr.app e20956 e5)
private abbrev e21798 : Expr := (Expr.app e20957 e21797)
private abbrev e21799 : Expr := (Expr.app e21798 e20945)
private abbrev e21800 : Expr := (Expr.lam e20950 e21799)
private abbrev e20937 : Expr := (Expr.app e3358 e5965)
private abbrev e21359 : Expr := (Expr.pi e20937 e1)
private abbrev e21360 : Expr := (Expr.pi e1 e21359)
private abbrev e3650 : Expr := (Expr.app e3649 e7)
private abbrev e3653 : Expr := (Expr.lam e1982 e3652)
private abbrev e3654 : Expr := (Expr.lam e1 e3653)
private abbrev e3655 : Expr := (Expr.app e3650 e3654)
private abbrev e20938 : Expr := (Expr.app e3655 e5965)
private abbrev e20939 : Expr := (Expr.app e20938 e5)
private abbrev e3658 : Expr := (Expr.app e1981 e445)
private abbrev e7141 : Expr := (Expr.app e4965 e50)
private abbrev e20889 : Expr := (Expr.app e3699 e7141)
private abbrev e20891 : Expr := (Expr.app e20890 e50)
private abbrev e20892 : Expr := (Expr.app e20889 e20891)
private abbrev e20893 : Expr := (Expr.app e3605 e4964)
private abbrev e20894 : Expr := (Expr.app e3343 e20893)
private abbrev e3708 : Expr := (Expr.app e3707 e69)
private abbrev e20895 : Expr := (Expr.app e3708 e4964)
private abbrev e20896 : Expr := (Expr.app e20895 e45)
private abbrev e20918 : Expr := (Expr.app e20896 e20877)
private abbrev e20919 : Expr := (Expr.app e20918 e5)
private abbrev e20920 : Expr := (Expr.app e20919 e8)
private abbrev e20921 : Expr := (Expr.app e20894 e20920)
private abbrev e21771 : Expr := (Expr.lam e7141 e20921)
private abbrev e21772 : Expr := (Expr.app e20892 e21771)
private abbrev e20905 : Expr := (Expr.app e764 e7141)
private abbrev e21759 : Expr := (Expr.lam e20905 e69)
private abbrev e21773 : Expr := (Expr.app e21772 e21759)
private abbrev e21774 : Expr := (Expr.lam e3659 e21773)
private abbrev e21775 : Expr := (Expr.lam e3658 e21774)
private abbrev e21776 : Expr := (Expr.lam e1 e21775)
private abbrev e21783 : Expr := (Expr.app e20939 e21776)
private abbrev e21788 : Expr := (Expr.app e21783 e20945)
private abbrev e21789 : Expr := (Expr.lam e20937 e21788)
private abbrev e21790 : Expr := (Expr.lam e1 e21789)
private abbrev e21361 : Expr := (Expr.pi e20936 e21360)
private abbrev e21784 : Expr := (Expr.app e21783 e8)
private abbrev e21785 : Expr := (Expr.lam e20937 e21784)
private abbrev e21786 : Expr := (Expr.lam e1 e21785)
private abbrev e21787 : Expr := (Expr.lam e20936 e21786)
private abbrev e3656 : Expr := (Expr.app e3655 e45)
private abbrev e3657 : Expr := (Expr.app e3656 e5)
private abbrev e21777 : Expr := (Expr.app e3657 e21776)
private abbrev e21778 : Expr := (Expr.app e21777 e8)
private abbrev e21779 : Expr := (Expr.lam e3642 e21778)
private abbrev e21780 : Expr := (Expr.lam e1 e21779)
private abbrev e21781 : Expr := (Expr.lam e3641 e21780)
private abbrev e21782 : Expr := (Expr.lam e1 e21781)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e20897 : Expr := (Expr.app e20896 e159)
private abbrev e20898 : Expr := (Expr.app e20897 e5)
private abbrev e20899 : Expr := (Expr.app e20898 e8)
private abbrev e20900 : Expr := (Expr.app e20894 e20899)
private abbrev e21757 : Expr := (Expr.lam e7141 e20900)
private abbrev e21758 : Expr := (Expr.app e20892 e21757)
private abbrev e21760 : Expr := (Expr.app e21758 e21759)
private abbrev e21761 : Expr := (Expr.lam e3659 e21760)
private abbrev e21762 : Expr := (Expr.lam e3658 e21761)
private abbrev e21763 : Expr := (Expr.lam e1 e21762)
private abbrev e21764 : Expr := (Expr.app e3657 e21763)
private abbrev e21765 : Expr := (Expr.app e21764 e8)
private abbrev e21766 : Expr := (Expr.lam e3642 e21765)
private abbrev e21767 : Expr := (Expr.lam e1 e21766)
private abbrev e21768 : Expr := (Expr.lam e3641 e21767)
private abbrev e21769 : Expr := (Expr.lam e1 e21768)
private abbrev e21770 : Expr := (Expr.lam e16117 e21769)
private abbrev e820 : Expr := (Expr.app e33 e159)
private abbrev e3700 : Expr := (Expr.app e820 e50)
private abbrev e3701 : Expr := (Expr.app e3699 e3700)
private abbrev e3702 : Expr := (Expr.app e1915 e159)
private abbrev e3703 : Expr := (Expr.app e3702 e50)
private abbrev e3704 : Expr := (Expr.app e3701 e3703)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e3705 : Expr := (Expr.app e3605 e161)
private abbrev e3706 : Expr := (Expr.app e3343 e3705)
private abbrev e3709 : Expr := (Expr.app e3708 e161)
private abbrev e3710 : Expr := (Expr.app e3709 e45)
private abbrev e3711 : Expr := (Expr.app e3710 e159)
private abbrev e3712 : Expr := (Expr.app e3711 e5)
private abbrev e3713 : Expr := (Expr.app e3712 e8)
private abbrev e3714 : Expr := (Expr.app e3706 e3713)
private abbrev e3861 : Expr := (Expr.lam e3700 e3714)
private abbrev e3862 : Expr := (Expr.app e3704 e3861)
private abbrev e3719 : Expr := (Expr.app e764 e3700)
private abbrev e3863 : Expr := (Expr.lam e3719 e69)
private abbrev e3864 : Expr := (Expr.app e3862 e3863)
private abbrev e3865 : Expr := (Expr.lam e3659 e3864)
private abbrev e3866 : Expr := (Expr.lam e3658 e3865)
private abbrev e3867 : Expr := (Expr.lam e1 e3866)
private abbrev e3868 : Expr := (Expr.app e3657 e3867)
private abbrev e3869 : Expr := (Expr.app e3868 e8)
private abbrev e3870 : Expr := (Expr.lam e3642 e3869)
private abbrev e3871 : Expr := (Expr.lam e1 e3870)
private abbrev e3872 : Expr := (Expr.lam e3641 e3871)
private abbrev e3873 : Expr := (Expr.lam e1 e3872)
private abbrev e3874 : Expr := (Expr.lam e2837 e3873)
private abbrev e3875 : Expr := (Expr.lam e1 e3874)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c16 : G.1.constType 100 3 e275 0
  c17 : G.1.constType 81 1 e257 0
  c19 : G.1.constType 101 1 e292 0
  c22 : G.1.constType 95 1 e309 0
  c23 : G.1.constType 96 0 e326 0
  c25 : G.1.constType 50 0 e334 0
  c26 : G.1.constType 14 1 e376 0
  c27 : G.1.constType 10 1 e338 0
  c32 : G.1.constType 13 1 e382 0
  c35 : G.1.constType 49 0 e441 0
  c36 : G.1.constType 12 1 e455 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c54 : G.1.constType 155 0 e760 0
  c92 : G.1.constType 177 0 e1871 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c104 : G.1.constType 184 1 e1992 0
  c108 : G.1.constType 110 3 e2115 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c150 : G.1.constType 189 0 e3614 0
  c152 : G.1.constType 166 1 e3667 0
  v16 : G.1.constValue 100 e280 0
  v17 : G.1.constValue 81 e258 0
  v19 : G.1.constValue 101 e322 0
  v22 : G.1.constValue 95 e312 0
  v23 : G.1.constValue 96 e520 0
  v25 : G.1.constValue 50 e518 0
  v26 : G.1.constValue 14 e432 0
  v27 : G.1.constValue 10 e368 0
  v32 : G.1.constValue 13 e424 0
  v35 : G.1.constValue 49 e513 0
  v36 : G.1.constValue 12 e490 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  plain16 : G.1.natOpClass 100 = 0
  elim16 : G.1.eliminator 100 = false
  plain17 : G.1.natOpClass 81 = 0
  elim17 : G.1.eliminator 81 = false
  plain19 : G.1.natOpClass 101 = 0
  elim19 : G.1.eliminator 101 = false
  plain22 : G.1.natOpClass 95 = 0
  elim22 : G.1.eliminator 95 = false
  plain23 : G.1.natOpClass 96 = 0
  elim23 : G.1.eliminator 96 = false
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain27 : G.1.natOpClass 10 = 0
  elim27 : G.1.eliminator 10 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain35 : G.1.natOpClass 49 = 0
  elim35 : G.1.eliminator 49 = false
  plain36 : G.1.natOpClass 12 = 0
  elim36 : G.1.eliminator 12 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 2 = 15
  class25 : G.1.natOpClass 50 = 1
  class100 : G.1.natOpClass 70 = 0
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e5280 e5304 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e258 e257 e5304 rfl s.plain17 s.elim17 s.v17 s.c17 (by lv) ⟨by decide, by decide⟩)

private theorem h925 (s : Reads G) : Core.Red G.1 G.2 e5281 e5305 :=
  baseFull (.red_app e5280 e5304 e0 (h924 s) ⟨by decide, by decide⟩)

private theorem h928 (s : Reads G) : Core.Red G.1 G.2 e5305 e0 :=
  baseFull (.red_beta e5303 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h931 (s : Reads G) : Core.DefEq G.1 G.2 e5305 e0 true :=
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h932 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e0 true :=
  baseFull (.defeq_red e5281 e5305 e0 true true true (h925 s) (fun _ => h931 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h933 (s : Reads G) : Core.DefEq G.1 G.2 e0 e5281 true :=
  baseFull (.defeq_symm e0 e5281 true true (h932 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1025 (s : Reads G) : Core.Red G.1 G.2 e281 e5335 :=
  baseFull (.red_delta 100 3 0 [Level.zero,Level.zero,Level.zero] e280 e275 e5335 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h1026 (s : Reads G) : Core.Red G.1 G.2 e282 e5336 :=
  baseFull (.red_app e281 e5335 e1 (h1025 s) ⟨by decide, by decide⟩)

private theorem h1027 (s : Reads G) : Core.Red G.1 G.2 e283 e5337 :=
  baseFull (.red_app e282 e5336 e1 (h1026 s) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Red G.1 G.2 e284 e5338 :=
  baseFull (.red_app e283 e5337 e1 (h1027 s) ⟨by decide, by decide⟩)

private theorem h1029 (s : Reads G) : Core.Red G.1 G.2 e523 e5339 :=
  baseFull (.red_app e284 e5338 e522 (h1028 s) ⟨by decide, by decide⟩)

private theorem h1036 (s : Reads G) : Core.Red G.1 G.2 e5336 e5344 :=
  baseFull (.red_beta e0 e5334 e1 e5344 (by exact plugCorrect [e1] rfl e5334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1037 (s : Reads G) : Core.Red G.1 G.2 e5337 e5345 :=
  baseFull (.red_app e5336 e5344 e1 (h1036 s) ⟨by decide, by decide⟩)

private theorem h1041 (s : Reads G) : Core.Red G.1 G.2 e5345 e5347 :=
  baseFull (.red_beta e0 e5343 e1 e5347 (by exact plugCorrect [e1] rfl e5343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1042 (s : Reads G) : Core.Red G.1 G.2 e5337 e5347 :=
  baseFull (.red_trans e5337 e5345 e5347 (h1037 s) (h1041 s) ⟨by decide, by decide⟩)

private theorem h1043 (s : Reads G) : Core.Red G.1 G.2 e5338 e5348 :=
  baseFull (.red_app e5337 e5347 e1 (h1042 s) ⟨by decide, by decide⟩)

private theorem h1046 (s : Reads G) : Core.Red G.1 G.2 e5348 e5349 :=
  baseFull (.red_beta e5281 e5346 e1 e5349 (by exact plugCorrect [e1] rfl e5346 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1047 (s : Reads G) : Core.Red G.1 G.2 e5338 e5349 :=
  baseFull (.red_trans e5338 e5348 e5349 (h1043 s) (h1046 s) ⟨by decide, by decide⟩)

private theorem h1048 (s : Reads G) : Core.Red G.1 G.2 e5339 e5350 :=
  baseFull (.red_app e5338 e5349 e522 (h1047 s) ⟨by decide, by decide⟩)

private theorem h1052 (s : Reads G) : Core.Red G.1 G.2 e5350 e5351 :=
  baseFull (.red_beta e5306 e276 e522 e5351 (by exact plugCorrect [e522] rfl e276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1053 (s : Reads G) : Core.Red G.1 G.2 e5339 e5351 :=
  baseFull (.red_trans e5339 e5350 e5351 (h1048 s) (h1052 s) ⟨by decide, by decide⟩)

private theorem h1071 (s : Reads G) : Core.Red G.1 G.2 e323 e5367 :=
  baseFull (.red_delta 101 1 0 [Level.zero] e322 e292 e5367 rfl s.plain19 s.elim19 s.v19 s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h1072 (s : Reads G) : Core.Red G.1 G.2 e324 e5368 :=
  baseFull (.red_app e323 e5367 e1 (h1071 s) ⟨by decide, by decide⟩)

private theorem h1073 (s : Reads G) : Core.Red G.1 G.2 e522 e5369 :=
  baseFull (.red_app e324 e5368 e521 (h1072 s) ⟨by decide, by decide⟩)

private theorem h1090 (s : Reads G) : Core.Red G.1 G.2 e5368 e5380 :=
  baseFull (.red_beta e0 e5366 e1 e5380 (by exact plugCorrect [e1] rfl e5366 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1091 (s : Reads G) : Core.Red G.1 G.2 e5369 e5381 :=
  baseFull (.red_app e5368 e5380 e521 (h1090 s) ⟨by decide, by decide⟩)

private theorem h1106 (s : Reads G) : Core.Red G.1 G.2 e5381 e5387 :=
  baseFull (.red_beta e326 e5379 e521 e5387 (by exact plugCorrect [e521] rfl e5379 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1107 (s : Reads G) : Core.Red G.1 G.2 e5369 e5387 :=
  baseFull (.red_trans e5369 e5381 e5387 (h1091 s) (h1106 s) ⟨by decide, by decide⟩)

private theorem h1108 (s : Reads G) : Core.Red G.1 G.2 e522 e5387 :=
  baseFull (.red_trans e522 e5369 e5387 (h1073 s) (h1107 s) ⟨by decide, by decide⟩)

private theorem h1116 (s : Reads G) : Core.Red G.1 G.2 e5351 e5386 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 97 0 e522 e5387 e5386 (.inr (h1108 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨98,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e5386],s.hadd.fields,by decide,s.hadd.parent,IotaWitness.spine 98 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e5386],getOfLookup rfl,⟨rfl,⟨0,s.hadd.data⟩,rfl,s.hadd.universes.symm⟩⟩

private theorem h1134 (s : Reads G) : Core.Red G.1 G.2 e5358 e5395 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e312 e309 e5395 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h1135 (s : Reads G) : Core.Red G.1 G.2 e5373 e5396 :=
  baseFull (.red_app e5358 e5395 e1 (h1134 s) ⟨by decide, by decide⟩)

private theorem h1136 (s : Reads G) : Core.Red G.1 G.2 e5382 e5397 :=
  baseFull (.red_app e5373 e5396 e521 (h1135 s) ⟨by decide, by decide⟩)

private theorem h1141 (s : Reads G) : Core.Red G.1 G.2 e5396 e5400 :=
  baseFull (.red_beta e0 e5394 e1 e5400 (by exact plugCorrect [e1] rfl e5394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1142 (s : Reads G) : Core.Red G.1 G.2 e5397 e5401 :=
  baseFull (.red_app e5396 e5400 e521 (h1141 s) ⟨by decide, by decide⟩)

private theorem h1145 (s : Reads G) : Core.Red G.1 G.2 e5401 e5402 :=
  baseFull (.red_beta e326 e310 e521 e5402 (by exact plugCorrect [e521] rfl e310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1146 (s : Reads G) : Core.Red G.1 G.2 e5397 e5402 :=
  baseFull (.red_trans e5397 e5401 e5402 (h1142 s) (h1145 s) ⟨by decide, by decide⟩)

private theorem h1150 (s : Reads G) : Core.Red G.1 G.2 e521 e520 :=
  baseFull (.red_delta 96 0 0 [] e520 e326 e520 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h1156 (s : Reads G) : Core.Red G.1 G.2 e5402 e519 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e521 e520 e519 (.inr (h1150 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e519],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e519],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1204 (s : Reads G) : Core.Red G.1 G.2 e435 e5428 :=
  baseFull (.red_app e433 e5427 e434 (h1203 s) ⟨by decide, by decide⟩)

private theorem h1205 (s : Reads G) : Core.Red G.1 G.2 e5412 e5429 :=
  baseFull (.red_app e435 e5428 e557 (h1204 s) ⟨by decide, by decide⟩)

private theorem h1206 (s : Reads G) : Core.Red G.1 G.2 e5413 e5430 :=
  baseFull (.red_app e5412 e5429 e514 (h1205 s) ⟨by decide, by decide⟩)

private theorem h1229 (s : Reads G) : Core.Red G.1 G.2 e5428 e5440 :=
  baseFull (.red_beta e5415 e5426 e434 e5440 (by exact plugCorrect [e434] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1230 (s : Reads G) : Core.Red G.1 G.2 e5429 e5441 :=
  baseFull (.red_app e5428 e5440 e557 (h1229 s) ⟨by decide, by decide⟩)

private theorem h1239 (s : Reads G) : Core.Red G.1 G.2 e5441 e5445 :=
  baseFull (.red_beta e1 e5439 e557 e5445 (by exact plugCorrect [e557] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1240 (s : Reads G) : Core.Red G.1 G.2 e5429 e5445 :=
  baseFull (.red_trans e5429 e5441 e5445 (h1230 s) (h1239 s) ⟨by decide, by decide⟩)

private theorem h1241 (s : Reads G) : Core.Red G.1 G.2 e5430 e5446 :=
  baseFull (.red_app e5429 e5445 e514 (h1240 s) ⟨by decide, by decide⟩)

private theorem h1247 (s : Reads G) : Core.Red G.1 G.2 e5446 e5448 :=
  baseFull (.red_beta e5434 e5444 e514 e5448 (by exact plugCorrect [e514] rfl e5444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1248 (s : Reads G) : Core.Red G.1 G.2 e5430 e5448 :=
  baseFull (.red_trans e5430 e5446 e5448 (h1241 s) (h1247 s) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1295 (s : Reads G) : Core.Red G.1 G.2 e5435 e5482 :=
  baseFull (.red_app e5420 e5481 e434 (h1294 s) ⟨by decide, by decide⟩)

private theorem h1296 (s : Reads G) : Core.Red G.1 G.2 e5442 e5483 :=
  baseFull (.red_app e5435 e5482 e557 (h1295 s) ⟨by decide, by decide⟩)

private theorem h1297 (s : Reads G) : Core.Red G.1 G.2 e5447 e5484 :=
  baseFull (.red_app e5442 e5483 e514 (h1296 s) ⟨by decide, by decide⟩)

private theorem h1345 (s : Reads G) : Core.Red G.1 G.2 e5482 e5509 :=
  baseFull (.red_beta e5415 e5480 e434 e5509 (by exact plugCorrect [e434] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1346 (s : Reads G) : Core.Red G.1 G.2 e5483 e5510 :=
  baseFull (.red_app e5482 e5509 e557 (h1345 s) ⟨by decide, by decide⟩)

private theorem h1350 (s : Reads G) : Core.Red G.1 G.2 e5510 e5512 :=
  baseFull (.red_beta e1 e5508 e557 e5512 (by exact plugCorrect [e557] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1351 (s : Reads G) : Core.Red G.1 G.2 e5483 e5512 :=
  baseFull (.red_trans e5483 e5510 e5512 (h1346 s) (h1350 s) ⟨by decide, by decide⟩)

private theorem h1352 (s : Reads G) : Core.Red G.1 G.2 e5484 e5513 :=
  baseFull (.red_app e5483 e5512 e514 (h1351 s) ⟨by decide, by decide⟩)

private theorem h1377 (s : Reads G) : Core.Red G.1 G.2 e5513 e5526 :=
  baseFull (.red_beta e5434 e5511 e514 e5526 (by exact plugCorrect [e514] rfl e5511 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1384 (s : Reads G) : Core.Red G.1 G.2 e540 e5531 :=
  baseFull (.red_app e538 e5530 e539 (h1383 s) ⟨by decide, by decide⟩)

private theorem h1385 (s : Reads G) : Core.Red G.1 G.2 e557 e5532 :=
  baseFull (.red_app e540 e5531 e556 (h1384 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1390 (s : Reads G) : Core.Red G.1 G.2 e5531 e5535 :=
  baseFull (.red_app e5530 e5534 e539 (h1389 s) ⟨by decide, by decide⟩)

private theorem h1393 (s : Reads G) : Core.Red G.1 G.2 e5535 e5536 :=
  baseFull (.red_beta e1 e5533 e539 e5536 (by exact plugCorrect [e539] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1394 (s : Reads G) : Core.Red G.1 G.2 e5531 e5536 :=
  baseFull (.red_trans e5531 e5535 e5536 (h1390 s) (h1393 s) ⟨by decide, by decide⟩)

private theorem h1395 (s : Reads G) : Core.Red G.1 G.2 e5532 e5537 :=
  baseFull (.red_app e5531 e5536 e556 (h1394 s) ⟨by decide, by decide⟩)

private theorem h1399 (s : Reads G) : Core.Red G.1 G.2 e5537 e5538 :=
  baseFull (.red_beta e5322 e533 e556 e5538 (by exact plugCorrect [e556] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1402 (s : Reads G) : Core.Red G.1 G.2 e556 e5539 :=
  baseFull (.red_app e555 e554 e539 (h1401 s) ⟨by decide, by decide⟩)

private theorem h1406 (s : Reads G) : Core.Red G.1 G.2 e5539 e5541 :=
  baseFull (.red_beta e1 e553 e539 e5541 (by exact plugCorrect [e539] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1407 (s : Reads G) : Core.Red G.1 G.2 e556 e5541 :=
  baseFull (.red_trans e556 e5539 e5541 (h1402 s) (h1406 s) ⟨by decide, by decide⟩)

private theorem h1414 (s : Reads G) : Core.Red G.1 G.2 e5538 e539 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e556 e5541 e539 (.inr (h1407 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e539,e539],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e539,e539],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h1415 (s : Reads G) : Core.Red G.1 G.2 e5537 e539 :=
  baseFull (.red_trans e5537 e5538 e539 (h1399 s) (h1414 s) ⟨by decide, by decide⟩)

private theorem h1416 (s : Reads G) : Core.Red G.1 G.2 e5532 e539 :=
  baseFull (.red_trans e5532 e5537 e539 (h1395 s) (h1415 s) ⟨by decide, by decide⟩)

private theorem h1417 (s : Reads G) : Core.Red G.1 G.2 e557 e539 :=
  baseFull (.red_trans e557 e5532 e539 (h1385 s) (h1416 s) ⟨by decide, by decide⟩)

private theorem h1420 (s : Reads G) : Core.Red G.1 G.2 e539 e5542 :=
  NaturalLiteral.succLawOne s.literals

private theorem h1421 (s : Reads G) : Core.Red G.1 G.2 e557 e5542 :=
  baseFull (.red_trans e557 e539 e5542 (h1417 s) (h1420 s) ⟨by decide, by decide⟩)

private theorem h1452 (s : Reads G) : Core.Red G.1 G.2 e5542 e539 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e36 e683 e683 NaturalLiteral.boundedOne false (fun h => nomatch h) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h1453 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5542 e539 :=
  baseFull (.nat_safe_red e5542 e539 (h1452 s) ⟨by decide, by decide⟩)

private theorem h1463 (s : Reads G) : Core.Red G.1 G.2 e5526 e5563 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e557) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1421 s)) (h1453 s)

private theorem h1491 (s : Reads G) : Core.Red G.1 G.2 e5560 e5575 :=
  baseFull (.red_beta e5415 e5557 e5488 e5575 (by exact plugCorrect [e5488] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1492 (s : Reads G) : Core.Red G.1 G.2 e5561 e5576 :=
  baseFull (.red_app e5560 e5575 e5517 (h1491 s) ⟨by decide, by decide⟩)

private theorem h1507 (s : Reads G) : Core.Red G.1 G.2 e5576 e5581 :=
  baseFull (.red_beta e5564 e5574 e5517 e5581 (by exact plugCorrect [e5517] rfl e5574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1508 (s : Reads G) : Core.Red G.1 G.2 e5561 e5581 :=
  baseFull (.red_trans e5561 e5576 e5581 (h1492 s) (h1507 s) ⟨by decide, by decide⟩)

private theorem h1509 (s : Reads G) : Core.Red G.1 G.2 e5562 e5582 :=
  baseFull (.red_app e5561 e5581 e5524 (h1508 s) ⟨by decide, by decide⟩)

private theorem h1520 (s : Reads G) : Core.Red G.1 G.2 e5582 e5586 :=
  baseFull (.red_beta e5568 e5580 e5524 e5586 (by exact plugCorrect [e5524] rfl e5580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1521 (s : Reads G) : Core.Red G.1 G.2 e5562 e5586 :=
  baseFull (.red_trans e5562 e5582 e5586 (h1509 s) (h1520 s) ⟨by decide, by decide⟩)

private theorem h1522 (s : Reads G) : Core.Red G.1 G.2 e5563 e5587 :=
  baseFull (.red_app e5562 e5586 e683 (h1521 s) ⟨by decide, by decide⟩)

private theorem h1530 (s : Reads G) : Core.Red G.1 G.2 e5587 e5590 :=
  baseFull (.red_beta e1 e5585 e683 e5590 (by exact plugCorrect [e683] rfl e5585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1559 (s : Reads G) : Core.Red G.1 G.2 e5588 e5602 :=
  baseFull (.red_beta e1 e5523 e683 e5602 (by exact plugCorrect [e683] rfl e5523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1560 (s : Reads G) : Core.Red G.1 G.2 e5590 e5603 :=
  baseFull (.red_app e5588 e5602 e5589 (h1559 s) ⟨by decide, by decide⟩)

private theorem h1568 (s : Reads G) : Core.Red G.1 G.2 e5603 e5606 :=
  baseFull (.red_beta e5594 e5601 e5589 e5606 (by exact plugCorrect [e5589] rfl e5601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1569 (s : Reads G) : Core.Red G.1 G.2 e5590 e5606 :=
  baseFull (.red_trans e5590 e5603 e5606 (h1560 s) (h1568 s) ⟨by decide, by decide⟩)

private theorem h1570 (s : Reads G) : Core.Red G.1 G.2 e5587 e5606 :=
  baseFull (.red_trans e5587 e5590 e5606 (h1530 s) (h1569 s) ⟨by decide, by decide⟩)

private theorem h1571 (s : Reads G) : Core.Red G.1 G.2 e5563 e5606 :=
  baseFull (.red_trans e5563 e5587 e5606 (h1522 s) (h1570 s) ⟨by decide, by decide⟩)

private theorem h1572 (s : Reads G) : Core.Red G.1 G.2 e5526 e5606 :=
  baseFull (.red_trans e5526 e5563 e5606 (h1463 s) (h1571 s) ⟨by decide, by decide⟩)

private theorem h1573 (s : Reads G) : Core.Red G.1 G.2 e5513 e5606 :=
  baseFull (.red_trans e5513 e5526 e5606 (h1377 s) (h1572 s) ⟨by decide, by decide⟩)

private theorem h1574 (s : Reads G) : Core.Red G.1 G.2 e5484 e5606 :=
  baseFull (.red_trans e5484 e5513 e5606 (h1352 s) (h1573 s) ⟨by decide, by decide⟩)

private theorem h1575 (s : Reads G) : Core.Red G.1 G.2 e5447 e5606 :=
  baseFull (.red_trans e5447 e5484 e5606 (h1297 s) (h1574 s) ⟨by decide, by decide⟩)

private theorem h1584 (s : Reads G) : Core.Red G.1 G.2 e5448 e5604 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5447 e5606 e5604 (.inr (h1575 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5595,e5594,e5604,e5589],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5595,e5594,e5604,e5589],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1587 (s : Reads G) : Core.Red G.1 G.2 e514 e513 :=
  baseFull (.red_delta 49 0 0 [] e513 e441 e513 rfl s.plain35 s.elim35 s.v35 s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h1588 (s : Reads G) : Core.Red G.1 G.2 e5598 e5608 :=
  baseFull (.red_app e514 e513 e5542 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1589 (s : Reads G) : Core.Red G.1 G.2 e5604 e5609 :=
  baseFull (.red_app e5598 e5608 e5589 (h1588 s) ⟨by decide, by decide⟩)

private theorem h1607 (s : Reads G) : Core.Red G.1 G.2 e5608 e5617 :=
  baseFull (.red_beta e1 e512 e5542 e5617 (by exact plugCorrect [e5542] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1608 (s : Reads G) : Core.Red G.1 G.2 e5609 e5618 :=
  baseFull (.red_app e5608 e5617 e5589 (h1607 s) ⟨by decide, by decide⟩)

private theorem h1614 (s : Reads G) : Core.Red G.1 G.2 e5618 e5620 :=
  baseFull (.red_beta e5611 e5616 e5589 e5620 (by exact plugCorrect [e5589] rfl e5616 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1615 (s : Reads G) : Core.Red G.1 G.2 e5609 e5620 :=
  baseFull (.red_trans e5609 e5618 e5620 (h1608 s) (h1614 s) ⟨by decide, by decide⟩)

private theorem h1645 (s : Reads G) : Core.Red G.1 G.2 e491 e5636 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e490 e455 e5636 rfl s.plain36 s.elim36 s.v36 s.c36 (by lv) ⟨by decide, by decide⟩)

private theorem h1646 (s : Reads G) : Core.Red G.1 G.2 e495 e5637 :=
  baseFull (.red_app e491 e5636 e494 (h1645 s) ⟨by decide, by decide⟩)

private theorem h1688 (s : Reads G) : Core.Red G.1 G.2 e5637 e5660 :=
  baseFull (.red_beta e5627 e5635 e494 e5660 (by exact plugCorrect [e494] rfl e5635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h1960 (s : Reads G) : Core.Red G.1 G.2 e5589 e5782 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e683) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1948 s))

private theorem h1964 (s : Reads G) : Core.Red G.1 G.2 e5780 e5784 :=
  baseFull (.red_beta e5415 e5777 e5488 e5784 (by exact plugCorrect [e5488] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1965 (s : Reads G) : Core.Red G.1 G.2 e5781 e5785 :=
  baseFull (.red_app e5780 e5784 e5517 (h1964 s) ⟨by decide, by decide⟩)

private theorem h1968 (s : Reads G) : Core.Red G.1 G.2 e5785 e5786 :=
  baseFull (.red_beta e5564 e5783 e5517 e5786 (by exact plugCorrect [e5517] rfl e5783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1969 (s : Reads G) : Core.Red G.1 G.2 e5781 e5786 :=
  baseFull (.red_trans e5781 e5785 e5786 (h1965 s) (h1968 s) ⟨by decide, by decide⟩)

private theorem h1970 (s : Reads G) : Core.Red G.1 G.2 e5782 e5787 :=
  baseFull (.red_app e5781 e5786 e5524 (h1969 s) ⟨by decide, by decide⟩)

private theorem h1972 (s : Reads G) : Core.Red G.1 G.2 e5787 e5517 :=
  baseFull (.red_beta e5568 e5517 e5524 e5517 (by exact plugCorrect [e5524] rfl e5517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1973 (s : Reads G) : Core.Red G.1 G.2 e5782 e5517 :=
  baseFull (.red_trans e5782 e5787 e5517 (h1970 s) (h1972 s) ⟨by decide, by decide⟩)

private theorem h1974 (s : Reads G) : Core.Red G.1 G.2 e5589 e5517 :=
  baseFull (.red_trans e5589 e5782 e5517 (h1960 s) (h1973 s) ⟨by decide, by decide⟩)

private theorem h1981 (s : Reads G) : Core.Red G.1 G.2 e5773 e5515 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5589 e5517 e5515 (.inr (h1974 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e5515,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e5515,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1983 (s : Reads G) : Core.Red G.1 G.2 e5514 e5789 :=
  baseFull (.red_app e514 e513 e339 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1984 (s : Reads G) : Core.Red G.1 G.2 e5515 e5790 :=
  baseFull (.red_app e5514 e5789 e5462 (h1983 s) ⟨by decide, by decide⟩)

private theorem h2002 (s : Reads G) : Core.Red G.1 G.2 e5789 e5797 :=
  baseFull (.red_beta e1 e512 e339 e5797 (by exact plugCorrect [e339] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2003 (s : Reads G) : Core.Red G.1 G.2 e5790 e5798 :=
  baseFull (.red_app e5789 e5797 e5462 (h2002 s) ⟨by decide, by decide⟩)

private theorem h2010 (s : Reads G) : Core.Red G.1 G.2 e5798 e5800 :=
  baseFull (.red_beta e498 e5796 e5462 e5800 (by exact plugCorrect [e5462] rfl e5796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2011 (s : Reads G) : Core.Red G.1 G.2 e5790 e5800 :=
  baseFull (.red_trans e5790 e5798 e5800 (h2003 s) (h2010 s) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2944 (s : Reads G) : Core.Red G.1 G.2 e6113 e6128 :=
  baseFull (.red_beta e6103 e6111 e6079 e6128 (by exact plugCorrect [e6079] rfl e6111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2945 (s : Reads G) : Core.Red G.1 G.2 e6114 e6129 :=
  baseFull (.red_app e6113 e6128 e5460 (h2944 s) ⟨by decide, by decide⟩)

private theorem h2960 (s : Reads G) : Core.Red G.1 G.2 e6129 e6134 :=
  baseFull (.red_beta e6117 e6127 e5460 e6134 (by exact plugCorrect [e5460] rfl e6127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2961 (s : Reads G) : Core.Red G.1 G.2 e6114 e6134 :=
  baseFull (.red_trans e6114 e6129 e6134 (h2945 s) (h2960 s) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h9990 (s : Reads G) : Core.Check G.1 G.2 e8886 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16718 (s : Reads G) : Core.Check G.1 G.2 e1915 e1871 :=
  baseFull (.check_const 177 0 0 [] e1871 e1871 rfl s.c92 (by lv) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h18410 (s : Reads G) : Core.Check G.1 G.2 e12067 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h18412 (s : Reads G) : Core.Check G.1 G.2 e12068 e1 :=
  baseFull (.check_app e37 e12067 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Check G.1 G.2 e16117 e9 :=
  baseFull (.check_app e2836 e4964 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37261 (s : Reads G) : Core.Check G.1 G.2 e3399 e19005 :=
  baseFull (.check_const 110 3 0 [Level.zero,Level.zero,Level.zero] e2115 e19005 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h37269 (s : Reads G) : Core.Check G.1 G.2 e3400 e19011 :=
  baseFull (.check_app e3399 e1 e19005 e0 e19004 e0 e19011 (h37261 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37275 (s : Reads G) : Core.Check G.1 G.2 e3401 e19015 :=
  baseFull (.check_app e3400 e1 e19011 e0 e19010 e0 e19015 (h37269 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19010 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37279 (s : Reads G) : Core.Check G.1 G.2 e3402 e19017 :=
  baseFull (.check_app e3401 e1 e19015 e5281 e19014 e0 e19017 (h37275 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e19014 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37287 (s : Reads G) : Core.Check G.1 G.2 e3403 e19023 :=
  baseFull (.check_const 111 1 0 [Level.zero] e2149 e19023 rfl s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h37295 (s : Reads G) : Core.Check G.1 G.2 e3404 e19024 :=
  baseFull (.check_app e3403 e1 e19023 e0 e19022 e0 e19024 (h37287 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37297 (s : Reads G) : Core.Check G.1 G.2 e3405 e2165 :=
  baseFull (.check_const 106 0 0 [] e2165 e2165 rfl s.c114 (by lv) ⟨by decide, by decide⟩)

private theorem h37299 (s : Reads G) : Core.Check G.1 G.2 e3406 e19016 :=
  baseFull (.check_app e3404 e3405 e19024 e2165 e19016 e2165 e19016 (h37295 s) (.inl rfl) (h37297 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3405] rfl e19016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37301 (s : Reads G) : Core.Check G.1 G.2 e3407 e334 :=
  baseFull (.check_app e3402 e3406 e19017 e19016 e334 e19016 e334 (h37279 s) (.inl rfl) (h37299 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3406] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41910 (s : Reads G) : Core.Check G.1 G.2 e437 e20883 :=
  baseFull (.check_const 10 1 0 [(Level.succ Level.zero)] e338 e20883 rfl s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h41919 (s : Reads G) : Core.Check G.1 G.2 e20884 e28 :=
  baseFull (.check_app e1909 e4972 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41920 (s : Reads G) : Core.Check G.1 G.2 e20885 e9 :=
  baseFull (.check_app e20884 e4964 e28 e1 e9 e1 e9 (h41919 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41922 (s : Reads G) : Core.Check G.1 G.2 e20886 e0 :=
  baseFull (.check_pi e20885 e1 e1 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20887] rfl e1 0 (by decide)) (h41920 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41923 (s : Reads G) : Core.Check G.1 G.2 e20881 e0 :=
  baseFull (.check_pi e1 e20880 e20886 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20880 0 (by decide)) (h1 s) (.inl rfl) (h41922 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41924 (s : Reads G) : Core.Check G.1 G.2 e3639 e5415 :=
  baseFull (.check_lam e1 e3638 e20881 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) (h1 s) (.inl rfl) (h41923 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41926 (s : Reads G) : Core.Check G.1 G.2 e3640 e5415 :=
  baseFull (.check_app e437 e3639 e20883 e5415 e5415 e5415 e5415 (h41910 s) (.inl rfl) (h41924 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3639] rfl e5415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41927 (s : Reads G) : Core.Check G.1 G.2 e20878 e0 :=
  baseFull (.check_app e3640 e4964 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41929 (s : Reads G) : Core.Check G.1 G.2 e20882 e0 :=
  baseFull (.check_pi e20878 e20881 e20881 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20888] rfl e20881 0 (by decide)) (h41927 s) (.inl rfl) (h41923 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41930 (s : Reads G) : Core.Check G.1 G.2 e3646 e0 :=
  baseFull (.check_pi e1 e3645 e20882 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3645 0 (by decide)) (h1 s) (.inl rfl) (h41929 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41931 (s : Reads G) : Core.Check G.1 G.2 e20876 e0 :=
  baseFull (.check_pi e16117 e3646 e3646 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20877] rfl e3646 0 (by decide)) (h29867 s) (.inl rfl) (h41930 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41932 (s : Reads G) : Core.Check G.1 G.2 e3648 e0 :=
  baseFull (.check_pi e1 e3647 e20876 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3647 0 (by decide)) (h1 s) (.inl rfl) (h41931 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h42030 (s : Reads G) : Core.Check G.1 G.2 e20936 e0 :=
  baseFull (.check_app e3640 e5965 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42100 (s : Reads G) : Core.Check G.1 G.2 e20949 e28 :=
  baseFull (.check_app e1909 e8886 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42101 (s : Reads G) : Core.Check G.1 G.2 e20950 e9 :=
  baseFull (.check_app e20949 e5965 e28 e1 e9 e1 e9 (h42100 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42116 (s : Reads G) : Core.Check G.1 G.2 e3649 e20993 :=
  baseFull (.check_const 184 1 0 [(Level.succ Level.zero)] e1992 e20993 rfl s.c104 (by lv) ⟨by decide, by decide⟩)

private theorem h42136 (s : Reads G) : Core.Check G.1 G.2 e20951 e21001 :=
  baseFull (.check_app e3649 e8886 e20993 e1 e20992 e1 e21001 (h42116 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e20992 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42144 (s : Reads G) : Core.Check G.1 G.2 e21002 e9 :=
  baseFull (.check_app e20949 e12067 e28 e1 e9 e1 e9 (h42100 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42147 (s : Reads G) : Core.Check G.1 G.2 e21003 e0 :=
  baseFull (.check_app e3640 e12067 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42149 (s : Reads G) : Core.Check G.1 G.2 e21004 e0 :=
  baseFull (.check_pi e21003 e1 e1 e0 e0 6 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e21007] rfl e1 0 (by decide)) (h42147 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h42151 (s : Reads G) : Core.Check G.1 G.2 e21005 e21008 :=
  baseFull (.check_lam e21002 e21004 e21004 e0 e0 e9 6 Level.zero (by decide) (by exact plugCorrect [e21006] rfl e21004 0 (by decide)) (h42144 s) (.inl rfl) (h42149 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42156 (s : Reads G) : Core.Check G.1 G.2 e20954 e20995 :=
  baseFull (.check_lam e1 e20953 e21005 e21008 e20994 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e20953 0 (by decide)) (h1 s) (.inl rfl) (h42151 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42177 (s : Reads G) : Core.Check G.1 G.2 e20955 e21017 :=
  baseFull (.check_app e20951 e20954 e21001 e20995 e21000 e20995 e21017 (h42136 s) (.inl rfl) (h42156 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20954] rfl e21000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42186 (s : Reads G) : Core.Check G.1 G.2 e20956 e21021 :=
  baseFull (.check_app e20955 e5965 e21017 e1 e21016 e1 e21021 (h42177 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e21016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42187 (s : Reads G) : Core.Check G.1 G.2 e20986 e20950 :=
  baseFull (.check_fvar 5 e20950 ⟨by decide, by decide⟩)

private theorem h42193 (s : Reads G) : Core.Check G.1 G.2 e20987 e21023 :=
  baseFull (.check_app e20956 e20986 e21021 e20950 e21020 e20950 e21023 (h42186 s) (.inl rfl) (h42187 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20986] rfl e21020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42216 (s : Reads G) : Core.Check G.1 G.2 e21024 e9 :=
  baseFull (.check_app e20949 e12068 e28 e1 e9 e1 e9 (h42100 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42236 (s : Reads G) : Core.Check G.1 G.2 e21025 e0 :=
  baseFull (.check_app e3640 e12068 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42256 (s : Reads G) : Core.Check G.1 G.2 e3698 e21056 :=
  baseFull (.check_const 166 1 0 [(Level.succ Level.zero)] e3667 e21056 rfl s.c152 (by lv) ⟨by decide, by decide⟩)

private theorem h42266 (s : Reads G) : Core.Check G.1 G.2 e3699 e21061 :=
  baseFull (.check_app e3698 e1 e21056 e0 e3666 e0 e21061 (h42256 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e3666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42267 (s : Reads G) : Core.Check G.1 G.2 e20959 e9 :=
  baseFull (.check_app e4965 e8886 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42283 (s : Reads G) : Core.Check G.1 G.2 e20960 e21067 :=
  baseFull (.check_app e3699 e20959 e21061 e9 e21060 e9 e21067 (h42266 s) (.inl rfl) (h42267 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20959] rfl e21060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42284 (s : Reads G) : Core.Check G.1 G.2 e20890 e11417 :=
  baseFull (.check_app e1915 e4964 e1871 e1 e1870 e1 e11417 (h16718 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42289 (s : Reads G) : Core.Check G.1 G.2 e20961 e21062 :=
  baseFull (.check_app e20890 e8886 e11417 e1 e11416 e1 e21062 (h42284 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e11416 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42291 (s : Reads G) : Core.Check G.1 G.2 e20962 e21066 :=
  baseFull (.check_app e20960 e20961 e21067 e21062 e21066 e21062 e21066 (h42283 s) (.inl rfl) (h42289 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20961] rfl e21066 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42304 (s : Reads G) : Core.Check G.1 G.2 e21047 e21025 :=
  baseFull (.check_fvar 7 e21025 ⟨by decide, by decide⟩)

private theorem h42319 (s : Reads G) : Core.Red G.1 G.2 e437 e21081 :=
  baseFull (.red_delta 10 1 0 [(Level.succ Level.zero)] e368 e338 e21081 rfl s.plain27 s.elim27 s.v27 s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h42320 (s : Reads G) : Core.Red G.1 G.2 e3640 e21082 :=
  baseFull (.red_app e437 e21081 e3639 (h42319 s) ⟨by decide, by decide⟩)

private theorem h42321 (s : Reads G) : Core.Red G.1 G.2 e21025 e21083 :=
  baseFull (.red_app e3640 e21082 e12068 (h42320 s) ⟨by decide, by decide⟩)

private theorem h42340 (s : Reads G) : Core.Red G.1 G.2 e21082 e21091 :=
  baseFull (.red_beta e5415 e21080 e3639 e21091 (by exact plugCorrect [e3639] rfl e21080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42341 (s : Reads G) : Core.Red G.1 G.2 e21083 e21092 :=
  baseFull (.red_app e21082 e21091 e12068 (h42340 s) ⟨by decide, by decide⟩)

private theorem h42344 (s : Reads G) : Core.Red G.1 G.2 e21092 e21093 :=
  baseFull (.red_beta e1 e21090 e12068 e21093 (by exact plugCorrect [e12068] rfl e21090 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42356 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12067 true :=
  baseFull (.stuck_fvar e12067 e1 5 [] (by decide) (Spine.spine_head e12067 (fun _ _ h => nomatch h)))

private theorem h42357 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12068 false :=
  baseFull (.stuck_succ 2 e12067 e12067 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h42356 s))

private theorem h42358 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e12068 e12067 :=
  baseFull (.nat_safe_stuck e37 e12067 (h42357 s) ⟨by decide, by decide⟩)

private theorem h42359 (s : Reads G) : Core.Red G.1 G.2 e21093 e21095 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e6079) (z := e5460) (s := e21088) (mj := e12068) (ts := []) (x := e12067) (safe := e12067) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h42358 s)

private theorem h42360 (s : Reads G) : Core.Red G.1 G.2 e21094 e21096 :=
  baseFull (.red_app e6114 e6134 e21088 (h2961 s) ⟨by decide, by decide⟩)

private theorem h42371 (s : Reads G) : Core.Red G.1 G.2 e21096 e21099 :=
  baseFull (.red_beta e6121 e6133 e21088 e21099 (by exact plugCorrect [e21088] rfl e6133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42372 (s : Reads G) : Core.Red G.1 G.2 e21094 e21099 :=
  baseFull (.red_trans e21094 e21096 e21099 (h42360 s) (h42371 s) ⟨by decide, by decide⟩)

private theorem h42373 (s : Reads G) : Core.Red G.1 G.2 e21095 e21100 :=
  baseFull (.red_app e21094 e21099 e12067 (h42372 s) ⟨by decide, by decide⟩)

private theorem h42379 (s : Reads G) : Core.Red G.1 G.2 e21100 e21103 :=
  baseFull (.red_beta e1 e21098 e12067 e21103 (by exact plugCorrect [e12067] rfl e21098 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42386 (s : Reads G) : Core.Red G.1 G.2 e21101 e21107 :=
  baseFull (.red_beta e1 e21087 e12067 e21107 (by exact plugCorrect [e12067] rfl e21087 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42387 (s : Reads G) : Core.Red G.1 G.2 e21103 e21108 :=
  baseFull (.red_app e21101 e21107 e21102 (h42386 s) ⟨by decide, by decide⟩)

private theorem h42392 (s : Reads G) : Core.Red G.1 G.2 e21108 e21109 :=
  baseFull (.red_beta e0 e21106 e21102 e21109 (by exact plugCorrect [e21102] rfl e21106 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42393 (s : Reads G) : Core.Red G.1 G.2 e21103 e21109 :=
  baseFull (.red_trans e21103 e21108 e21109 (h42387 s) (h42392 s) ⟨by decide, by decide⟩)

private theorem h42394 (s : Reads G) : Core.Red G.1 G.2 e21100 e21109 :=
  baseFull (.red_trans e21100 e21103 e21109 (h42379 s) (h42393 s) ⟨by decide, by decide⟩)

private theorem h42395 (s : Reads G) : Core.Red G.1 G.2 e21095 e21109 :=
  baseFull (.red_trans e21095 e21100 e21109 (h42373 s) (h42394 s) ⟨by decide, by decide⟩)

private theorem h42396 (s : Reads G) : Core.Red G.1 G.2 e21093 e21109 :=
  baseFull (.red_trans e21093 e21095 e21109 (h42359 s) (h42395 s) ⟨by decide, by decide⟩)

private theorem h42397 (s : Reads G) : Core.Red G.1 G.2 e21092 e21109 :=
  baseFull (.red_trans e21092 e21093 e21109 (h42344 s) (h42396 s) ⟨by decide, by decide⟩)

private theorem h42398 (s : Reads G) : Core.Red G.1 G.2 e21083 e21109 :=
  baseFull (.red_trans e21083 e21092 e21109 (h42341 s) (h42397 s) ⟨by decide, by decide⟩)

private theorem h42399 (s : Reads G) : Core.Red G.1 G.2 e21025 e21109 :=
  baseFull (.red_trans e21025 e21083 e21109 (h42321 s) (h42398 s) ⟨by decide, by decide⟩)

private theorem h42430 (s : Reads G) : Core.Check G.1 G.2 e21048 e21104 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e21104) (b := e21102) (h42304 s) (.inr (h42399 s)) rfl rfl rfl

private theorem h42435 (s : Reads G) : Core.Red G.1 G.2 e21104 e21118 :=
  baseFull (.red_beta e1 e3638 e12067 e21118 (by exact plugCorrect [e12067] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42437 (s : Reads G) : Core.Check G.1 G.2 e20963 e36 :=
  baseFull (.check_app e3407 e8886 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42438 (s : Reads G) : Core.Check G.1 G.2 e20964 e1 :=
  baseFull (.check_app e20963 e4964 e36 e1 e1 e1 e1 (h42437 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42447 (s : Reads G) : Core.Check G.1 G.2 e21049 e21121 :=
  baseFull (.check_app e21048 e20964 e21104 e1 e21117 e1 e21121 (h42430 s) (.inr (h42435 s)) (h42438 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20964] rfl e21117 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42449 (s : Reads G) : Core.Check G.1 G.2 e3707 e3614 :=
  baseFull (.check_const 189 0 0 [] e3614 e3614 rfl s.c150 (by lv) ⟨by decide, by decide⟩)

private theorem h42464 (s : Reads G) : Core.Check G.1 G.2 e20966 e21131 :=
  baseFull (.check_app e3707 e8886 e3614 e1 e3613 e1 e21131 (h42449 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e3613 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42476 (s : Reads G) : Core.Check G.1 G.2 e20967 e21136 :=
  baseFull (.check_app e20966 e4964 e21131 e1 e21130 e1 e21136 (h42464 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e21130 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42490 (s : Reads G) : Core.Check G.1 G.2 e21026 e21142 :=
  baseFull (.check_app e20967 e12067 e21136 e1 e21135 e1 e21142 (h42476 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e21135 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42491 (s : Reads G) : Core.Check G.1 G.2 e20877 e16117 :=
  baseFull (.check_fvar 1 e16117 ⟨by decide, by decide⟩)

private theorem h42493 (s : Reads G) : Core.Check G.1 G.2 e21027 e21141 :=
  baseFull (.check_app e21026 e20877 e21142 e16117 e21141 e16117 e21141 (h42490 s) (.inl rfl) (h42491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20877] rfl e21141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42494 (s : Reads G) : Core.Check G.1 G.2 e21068 e20959 :=
  baseFull (.check_fvar 8 e20959 ⟨by decide, by decide⟩)

private theorem h42496 (s : Reads G) : Core.Check G.1 G.2 e21069 e21140 :=
  baseFull (.check_app e21027 e21068 e21141 e20959 e21140 e20959 e21140 (h42493 s) (.inl rfl) (h42494 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21068] rfl e21140 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42497 (s : Reads G) : Core.Check G.1 G.2 e21038 e21024 :=
  baseFull (.check_fvar 6 e21024 ⟨by decide, by decide⟩)

private theorem h42498 (s : Reads G) : Core.Red G.1 G.2 e20949 e21143 :=
  baseFull (.red_app e1909 e11459 e8886 (h16749 s) ⟨by decide, by decide⟩)

private theorem h42499 (s : Reads G) : Core.Red G.1 G.2 e21024 e21144 :=
  baseFull (.red_app e20949 e21143 e12068 (h42498 s) ⟨by decide, by decide⟩)

private theorem h42500 (s : Reads G) : Core.Red G.1 G.2 e21139 e21145 :=
  baseFull (.red_app e20949 e21143 e21138 (h42498 s) ⟨by decide, by decide⟩)

private theorem h42501 (s : Reads G) : Core.Red G.1 G.2 e21143 e21146 :=
  baseFull (.red_app e11459 e11464 e8886 (h16760 s) ⟨by decide, by decide⟩)

private theorem h42502 (s : Reads G) : Core.Red G.1 G.2 e21145 e21147 :=
  baseFull (.red_app e21143 e21146 e21138 (h42501 s) ⟨by decide, by decide⟩)

private theorem h42503 (s : Reads G) : Core.Red G.1 G.2 e21144 e21148 :=
  baseFull (.red_app e21143 e21146 e12068 (h42501 s) ⟨by decide, by decide⟩)

private theorem h42504 (s : Reads G) : Core.Red G.1 G.2 e21146 e21149 :=
  baseFull (.red_app e11464 e1906 e8886 (h16772 s) ⟨by decide, by decide⟩)

private theorem h42505 (s : Reads G) : Core.Red G.1 G.2 e21148 e21150 :=
  baseFull (.red_app e21146 e21149 e12068 (h42504 s) ⟨by decide, by decide⟩)

private theorem h42506 (s : Reads G) : Core.Red G.1 G.2 e21147 e21151 :=
  baseFull (.red_app e21146 e21149 e21138 (h42504 s) ⟨by decide, by decide⟩)

private theorem h42507 (s : Reads G) : Core.Red G.1 G.2 e21137 e21152 :=
  baseFull (.red_app e523 e5339 e12067 (h1029 s) ⟨by decide, by decide⟩)

private theorem h42508 (s : Reads G) : Core.Red G.1 G.2 e21138 e21153 :=
  baseFull (.red_app e21137 e21152 e557 (h42507 s) ⟨by decide, by decide⟩)

private theorem h42509 (s : Reads G) : Core.Red G.1 G.2 e21152 e21154 :=
  baseFull (.red_app e5339 e5351 e12067 (h1053 s) ⟨by decide, by decide⟩)

private theorem h42510 (s : Reads G) : Core.Red G.1 G.2 e21153 e21155 :=
  baseFull (.red_app e21152 e21154 e557 (h42509 s) ⟨by decide, by decide⟩)

private theorem h42511 (s : Reads G) : Core.Red G.1 G.2 e21154 e21156 :=
  baseFull (.red_app e5351 e5386 e12067 (h1116 s) ⟨by decide, by decide⟩)

private theorem h42516 (s : Reads G) : Core.Red G.1 G.2 e21156 e21159 :=
  baseFull (.red_beta e1 e5385 e12067 e21159 (by exact plugCorrect [e12067] rfl e5385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42517 (s : Reads G) : Core.Red G.1 G.2 e21154 e21159 :=
  baseFull (.red_trans e21154 e21156 e21159 (h42511 s) (h42516 s) ⟨by decide, by decide⟩)

private theorem h42518 (s : Reads G) : Core.Red G.1 G.2 e21155 e21160 :=
  baseFull (.red_app e21154 e21159 e557 (h42517 s) ⟨by decide, by decide⟩)

private theorem h42521 (s : Reads G) : Core.Red G.1 G.2 e21160 e21161 :=
  baseFull (.red_beta e1 e21158 e557 e21161 (by exact plugCorrect [e557] rfl e21158 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42522 (s : Reads G) : Core.Red G.1 G.2 e21155 e21161 :=
  baseFull (.red_trans e21155 e21160 e21161 (h42518 s) (h42521 s) ⟨by decide, by decide⟩)

private theorem h42523 (s : Reads G) : Core.Red G.1 G.2 e21157 e21162 :=
  baseFull (.red_app e5382 e5397 e12067 (h1136 s) ⟨by decide, by decide⟩)

private theorem h42524 (s : Reads G) : Core.Red G.1 G.2 e21161 e21163 :=
  baseFull (.red_app e21157 e21162 e557 (h42523 s) ⟨by decide, by decide⟩)

private theorem h42525 (s : Reads G) : Core.Red G.1 G.2 e21162 e21164 :=
  baseFull (.red_app e5397 e5402 e12067 (h1146 s) ⟨by decide, by decide⟩)

private theorem h42526 (s : Reads G) : Core.Red G.1 G.2 e21163 e21165 :=
  baseFull (.red_app e21162 e21164 e557 (h42525 s) ⟨by decide, by decide⟩)

private theorem h42527 (s : Reads G) : Core.Red G.1 G.2 e21164 e21166 :=
  baseFull (.red_app e5402 e519 e12067 (h1156 s) ⟨by decide, by decide⟩)

private theorem h42528 (s : Reads G) : Core.Red G.1 G.2 e21165 e21167 :=
  baseFull (.red_app e21164 e21166 e557 (h42527 s) ⟨by decide, by decide⟩)

private theorem h42536 (s : Reads G) : Core.Red G.1 G.2 e21168 e21171 :=
  baseFull (.red_beta e1 e517 e12067 e21171 (by exact plugCorrect [e12067] rfl e517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42537 (s : Reads G) : Core.Red G.1 G.2 e21169 e21172 :=
  baseFull (.red_app e21168 e21171 e557 (h42536 s) ⟨by decide, by decide⟩)

private theorem h42540 (s : Reads G) : Core.Red G.1 G.2 e21172 e21173 :=
  baseFull (.red_beta e1 e21170 e557 e21173 (by exact plugCorrect [e557] rfl e21170 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42541 (s : Reads G) : Core.Red G.1 G.2 e21169 e21173 :=
  baseFull (.red_trans e21169 e21172 e21173 (h42537 s) (h42540 s) ⟨by decide, by decide⟩)

private theorem h42542 (s : Reads G) : Core.Red G.1 G.2 e21173 e21174 :=
  baseFull (.red_app e5413 e5430 e12067 (h1206 s) ⟨by decide, by decide⟩)

private theorem h42543 (s : Reads G) : Core.Red G.1 G.2 e21174 e21175 :=
  baseFull (.red_app e5430 e5448 e12067 (h1248 s) ⟨by decide, by decide⟩)

private theorem h42544 (s : Reads G) : Core.Red G.1 G.2 e21175 e21176 :=
  baseFull (.red_app e5448 e5604 e12067 (h1584 s) ⟨by decide, by decide⟩)

private theorem h42545 (s : Reads G) : Core.Red G.1 G.2 e21176 e21177 :=
  baseFull (.red_app e5604 e5609 e12067 (h1589 s) ⟨by decide, by decide⟩)

private theorem h42546 (s : Reads G) : Core.Red G.1 G.2 e21177 e21178 :=
  baseFull (.red_app e5609 e5620 e12067 (h1615 s) ⟨by decide, by decide⟩)

private theorem h42557 (s : Reads G) : Core.Red G.1 G.2 e21178 e21183 :=
  baseFull (.red_beta e1 e5619 e12067 e21183 (by exact plugCorrect [e12067] rfl e5619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42558 (s : Reads G) : Core.Red G.1 G.2 e21177 e21183 :=
  baseFull (.red_trans e21177 e21178 e21183 (h42546 s) (h42557 s) ⟨by decide, by decide⟩)

private theorem h42559 (s : Reads G) : Core.Red G.1 G.2 e21179 e21184 :=
  baseFull (.red_app e495 e5637 e12067 (h1646 s) ⟨by decide, by decide⟩)

private theorem h42560 (s : Reads G) : Core.Red G.1 G.2 e21180 e21185 :=
  baseFull (.red_app e21179 e21184 e5542 (h42559 s) ⟨by decide, by decide⟩)

private theorem h42561 (s : Reads G) : Core.Red G.1 G.2 e21181 e21186 :=
  baseFull (.red_app e21180 e21185 e500 (h42560 s) ⟨by decide, by decide⟩)

private theorem h42562 (s : Reads G) : Core.Red G.1 G.2 e21182 e21187 :=
  baseFull (.red_app e21181 e21186 e508 (h42561 s) ⟨by decide, by decide⟩)

private theorem h42563 (s : Reads G) : Core.Red G.1 G.2 e21183 e21188 :=
  baseFull (.red_app e21182 e21187 e5589 (h42562 s) ⟨by decide, by decide⟩)

private theorem h42564 (s : Reads G) : Core.Red G.1 G.2 e21184 e21189 :=
  baseFull (.red_app e5637 e5660 e12067 (h1688 s) ⟨by decide, by decide⟩)

private theorem h42587 (s : Reads G) : Core.Red G.1 G.2 e21189 e21202 :=
  baseFull (.red_beta e1 e5659 e12067 e21202 (by exact plugCorrect [e12067] rfl e5659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42588 (s : Reads G) : Core.Red G.1 G.2 e21184 e21202 :=
  baseFull (.red_trans e21184 e21189 e21202 (h42564 s) (h42587 s) ⟨by decide, by decide⟩)

private theorem h42589 (s : Reads G) : Core.Red G.1 G.2 e21185 e21203 :=
  baseFull (.red_app e21184 e21202 e5542 (h42588 s) ⟨by decide, by decide⟩)

private theorem h42598 (s : Reads G) : Core.Red G.1 G.2 e21203 e21208 :=
  baseFull (.red_beta e1 e21201 e5542 e21208 (by exact plugCorrect [e5542] rfl e21201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42599 (s : Reads G) : Core.Red G.1 G.2 e21185 e21208 :=
  baseFull (.red_trans e21185 e21203 e21208 (h42589 s) (h42598 s) ⟨by decide, by decide⟩)

private theorem h42600 (s : Reads G) : Core.Red G.1 G.2 e21186 e21209 :=
  baseFull (.red_app e21185 e21208 e500 (h42599 s) ⟨by decide, by decide⟩)

private theorem h42608 (s : Reads G) : Core.Red G.1 G.2 e21209 e21213 :=
  baseFull (.red_beta e5645 e21207 e500 e21213 (by exact plugCorrect [e500] rfl e21207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42609 (s : Reads G) : Core.Red G.1 G.2 e21186 e21213 :=
  baseFull (.red_trans e21186 e21209 e21213 (h42600 s) (h42608 s) ⟨by decide, by decide⟩)

private theorem h42610 (s : Reads G) : Core.Red G.1 G.2 e21187 e21214 :=
  baseFull (.red_app e21186 e21213 e508 (h42609 s) ⟨by decide, by decide⟩)

private theorem h42617 (s : Reads G) : Core.Red G.1 G.2 e21214 e21218 :=
  baseFull (.red_beta e5649 e21212 e508 e21218 (by exact plugCorrect [e508] rfl e21212 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42618 (s : Reads G) : Core.Red G.1 G.2 e21187 e21218 :=
  baseFull (.red_trans e21187 e21214 e21218 (h42610 s) (h42617 s) ⟨by decide, by decide⟩)

private theorem h42619 (s : Reads G) : Core.Red G.1 G.2 e21188 e21219 :=
  baseFull (.red_app e21187 e21218 e5589 (h42618 s) ⟨by decide, by decide⟩)

private theorem h42620 (s : Reads G) : Core.Red G.1 G.2 e21193 e21220 :=
  baseFull (.red_app e1971 e5698 e21192 (h1765 s) ⟨by decide, by decide⟩)

private theorem h42621 (s : Reads G) : Core.Red G.1 G.2 e21204 e21221 :=
  baseFull (.red_app e21193 e21220 e5542 (h42620 s) ⟨by decide, by decide⟩)

private theorem h42622 (s : Reads G) : Core.Red G.1 G.2 e21211 e21222 :=
  baseFull (.red_app e21204 e21221 e21210 (h42621 s) ⟨by decide, by decide⟩)

private theorem h42623 (s : Reads G) : Core.Red G.1 G.2 e21218 e21223 :=
  baseFull (.red_app e21211 e21222 e21217 (h42622 s) ⟨by decide, by decide⟩)

private theorem h42624 (s : Reads G) : Core.Red G.1 G.2 e21219 e21224 :=
  baseFull (.red_app e21218 e21223 e5589 (h42623 s) ⟨by decide, by decide⟩)

private theorem h42652 (s : Reads G) : Core.Red G.1 G.2 e21220 e21237 :=
  baseFull (.red_beta e5415 e5697 e21192 e21237 (by exact plugCorrect [e21192] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42653 (s : Reads G) : Core.Red G.1 G.2 e21221 e21238 :=
  baseFull (.red_app e21220 e21237 e5542 (h42652 s) ⟨by decide, by decide⟩)

private theorem h42660 (s : Reads G) : Core.Red G.1 G.2 e21238 e21241 :=
  baseFull (.red_beta e1 e21236 e5542 e21241 (by exact plugCorrect [e5542] rfl e21236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42661 (s : Reads G) : Core.Red G.1 G.2 e21221 e21241 :=
  baseFull (.red_trans e21221 e21238 e21241 (h42653 s) (h42660 s) ⟨by decide, by decide⟩)

private theorem h42662 (s : Reads G) : Core.Red G.1 G.2 e21222 e21242 :=
  baseFull (.red_app e21221 e21241 e21210 (h42661 s) ⟨by decide, by decide⟩)

private theorem h42673 (s : Reads G) : Core.Red G.1 G.2 e21242 e21246 :=
  baseFull (.red_beta e21225 e21240 e21210 e21246 (by exact plugCorrect [e21210] rfl e21240 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42674 (s : Reads G) : Core.Red G.1 G.2 e21222 e21246 :=
  baseFull (.red_trans e21222 e21242 e21246 (h42662 s) (h42673 s) ⟨by decide, by decide⟩)

private theorem h42675 (s : Reads G) : Core.Red G.1 G.2 e21223 e21247 :=
  baseFull (.red_app e21222 e21246 e21217 (h42674 s) ⟨by decide, by decide⟩)

private theorem h42688 (s : Reads G) : Core.Red G.1 G.2 e21247 e21252 :=
  baseFull (.red_beta e21227 e21245 e21217 e21252 (by exact plugCorrect [e21217] rfl e21245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42701 (s : Reads G) : Core.Red G.1 G.2 e21252 e21256 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e21192) (z := e21210) (s := e21250) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h42722 (s : Reads G) : Core.Red G.1 G.2 e21253 e21266 :=
  baseFull (.red_beta e5415 e5557 e21192 e21266 (by exact plugCorrect [e21192] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42723 (s : Reads G) : Core.Red G.1 G.2 e21254 e21267 :=
  baseFull (.red_app e21253 e21266 e21210 (h42722 s) ⟨by decide, by decide⟩)

private theorem h42737 (s : Reads G) : Core.Red G.1 G.2 e21267 e21272 :=
  baseFull (.red_beta e21225 e21265 e21210 e21272 (by exact plugCorrect [e21210] rfl e21265 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42738 (s : Reads G) : Core.Red G.1 G.2 e21254 e21272 :=
  baseFull (.red_trans e21254 e21267 e21272 (h42723 s) (h42737 s) ⟨by decide, by decide⟩)

private theorem h42739 (s : Reads G) : Core.Red G.1 G.2 e21255 e21273 :=
  baseFull (.red_app e21254 e21272 e21250 (h42738 s) ⟨by decide, by decide⟩)

private theorem h42750 (s : Reads G) : Core.Red G.1 G.2 e21273 e21277 :=
  baseFull (.red_beta e21259 e21271 e21250 e21277 (by exact plugCorrect [e21250] rfl e21271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42751 (s : Reads G) : Core.Red G.1 G.2 e21255 e21277 :=
  baseFull (.red_trans e21255 e21273 e21277 (h42739 s) (h42750 s) ⟨by decide, by decide⟩)

private theorem h42752 (s : Reads G) : Core.Red G.1 G.2 e21256 e21278 :=
  baseFull (.red_app e21255 e21277 e683 (h42751 s) ⟨by decide, by decide⟩)

private theorem h42758 (s : Reads G) : Core.Red G.1 G.2 e21278 e21281 :=
  baseFull (.red_beta e1 e21276 e683 e21281 (by exact plugCorrect [e683] rfl e21276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42764 (s : Reads G) : Core.Red G.1 G.2 e21279 e21284 :=
  baseFull (.red_beta e1 e21249 e683 e21284 (by exact plugCorrect [e683] rfl e21249 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42765 (s : Reads G) : Core.Red G.1 G.2 e21281 e21285 :=
  baseFull (.red_app e21279 e21284 e21280 (h42764 s) ⟨by decide, by decide⟩)

private theorem h42767 (s : Reads G) : Core.Red G.1 G.2 e21285 e21283 :=
  baseFull (.red_beta e21282 e21283 e21280 e21283 (by exact plugCorrect [e21280] rfl e21283 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42770 (s : Reads G) : Core.Red G.1 G.2 e21283 e21286 :=
  baseFull (.red_beta e1 e21216 e683 e21286 (by exact plugCorrect [e683] rfl e21216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42778 (s : Reads G) : Core.Red G.1 G.2 e21215 e21290 :=
  baseFull (.red_beta e1 e507 e12067 e21290 (by exact plugCorrect [e12067] rfl e507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42779 (s : Reads G) : Core.Red G.1 G.2 e21286 e21291 :=
  baseFull (.red_app e21215 e21290 e683 (h42778 s) ⟨by decide, by decide⟩)

private theorem h42782 (s : Reads G) : Core.Red G.1 G.2 e21291 e21292 :=
  baseFull (.red_beta e1 e21289 e683 e21292 (by exact plugCorrect [e683] rfl e21289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42783 (s : Reads G) : Core.Red G.1 G.2 e21286 e21292 :=
  baseFull (.red_trans e21286 e21291 e21292 (h42779 s) (h42782 s) ⟨by decide, by decide⟩)

private theorem h42784 (s : Reads G) : Core.Red G.1 G.2 e21283 e21292 :=
  baseFull (.red_trans e21283 e21286 e21292 (h42770 s) (h42783 s) ⟨by decide, by decide⟩)

private theorem h42785 (s : Reads G) : Core.Red G.1 G.2 e21285 e21292 :=
  baseFull (.red_trans e21285 e21283 e21292 (h42767 s) (h42784 s) ⟨by decide, by decide⟩)

private theorem h42786 (s : Reads G) : Core.Red G.1 G.2 e21281 e21292 :=
  baseFull (.red_trans e21281 e21285 e21292 (h42765 s) (h42785 s) ⟨by decide, by decide⟩)

private theorem h42787 (s : Reads G) : Core.Red G.1 G.2 e21278 e21292 :=
  baseFull (.red_trans e21278 e21281 e21292 (h42758 s) (h42786 s) ⟨by decide, by decide⟩)

private theorem h42788 (s : Reads G) : Core.Red G.1 G.2 e21256 e21292 :=
  baseFull (.red_trans e21256 e21278 e21292 (h42752 s) (h42787 s) ⟨by decide, by decide⟩)

private theorem h42789 (s : Reads G) : Core.Red G.1 G.2 e21252 e21292 :=
  baseFull (.red_trans e21252 e21256 e21292 (h42701 s) (h42788 s) ⟨by decide, by decide⟩)

private theorem h42790 (s : Reads G) : Core.Red G.1 G.2 e21247 e21292 :=
  baseFull (.red_trans e21247 e21252 e21292 (h42688 s) (h42789 s) ⟨by decide, by decide⟩)

private theorem h42791 (s : Reads G) : Core.Red G.1 G.2 e21223 e21292 :=
  baseFull (.red_trans e21223 e21247 e21292 (h42675 s) (h42790 s) ⟨by decide, by decide⟩)

private theorem h42792 (s : Reads G) : Core.Red G.1 G.2 e21224 e21293 :=
  baseFull (.red_app e21223 e21292 e5589 (h42791 s) ⟨by decide, by decide⟩)

private theorem h42796 (s : Reads G) : Core.Red G.1 G.2 e21293 e21295 :=
  baseFull (.red_beta e5611 e21288 e5589 e21295 (by exact plugCorrect [e5589] rfl e21288 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42797 (s : Reads G) : Core.Red G.1 G.2 e21224 e21295 :=
  baseFull (.red_trans e21224 e21293 e21295 (h42792 s) (h42796 s) ⟨by decide, by decide⟩)

private theorem h42798 (s : Reads G) : Core.Red G.1 G.2 e21294 e21296 :=
  baseFull (.red_app e5773 e5515 e12067 (h1981 s) ⟨by decide, by decide⟩)

private theorem h42799 (s : Reads G) : Core.Red G.1 G.2 e21296 e21297 :=
  baseFull (.red_app e5515 e5790 e12067 (h1984 s) ⟨by decide, by decide⟩)

private theorem h42800 (s : Reads G) : Core.Red G.1 G.2 e21297 e21298 :=
  baseFull (.red_app e5790 e5800 e12067 (h2011 s) ⟨by decide, by decide⟩)

private theorem h42807 (s : Reads G) : Core.Red G.1 G.2 e21298 e21302 :=
  baseFull (.red_beta e1 e5799 e12067 e21302 (by exact plugCorrect [e12067] rfl e5799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42808 (s : Reads G) : Core.Red G.1 G.2 e21297 e21302 :=
  baseFull (.red_trans e21297 e21298 e21302 (h42800 s) (h42807 s) ⟨by decide, by decide⟩)

private theorem h42809 (s : Reads G) : Core.Red G.1 G.2 e21299 e21303 :=
  baseFull (.red_app e21179 e21184 e339 (h42559 s) ⟨by decide, by decide⟩)

private theorem h42810 (s : Reads G) : Core.Red G.1 G.2 e21300 e21304 :=
  baseFull (.red_app e21299 e21303 e500 (h42809 s) ⟨by decide, by decide⟩)

private theorem h42811 (s : Reads G) : Core.Red G.1 G.2 e21301 e21305 :=
  baseFull (.red_app e21300 e21304 e508 (h42810 s) ⟨by decide, by decide⟩)

private theorem h42812 (s : Reads G) : Core.Red G.1 G.2 e21302 e21306 :=
  baseFull (.red_app e21301 e21305 e5462 (h42811 s) ⟨by decide, by decide⟩)

private theorem h42813 (s : Reads G) : Core.Red G.1 G.2 e21303 e21307 :=
  baseFull (.red_app e21184 e21202 e339 (h42588 s) ⟨by decide, by decide⟩)

private theorem h42822 (s : Reads G) : Core.Red G.1 G.2 e21307 e21312 :=
  baseFull (.red_beta e1 e21201 e339 e21312 (by exact plugCorrect [e339] rfl e21201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42823 (s : Reads G) : Core.Red G.1 G.2 e21303 e21312 :=
  baseFull (.red_trans e21303 e21307 e21312 (h42813 s) (h42822 s) ⟨by decide, by decide⟩)

private theorem h42824 (s : Reads G) : Core.Red G.1 G.2 e21304 e21313 :=
  baseFull (.red_app e21303 e21312 e500 (h42823 s) ⟨by decide, by decide⟩)

private theorem h42829 (s : Reads G) : Core.Red G.1 G.2 e21313 e21316 :=
  baseFull (.red_beta e5645 e21311 e500 e21316 (by exact plugCorrect [e500] rfl e21311 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42830 (s : Reads G) : Core.Red G.1 G.2 e21304 e21316 :=
  baseFull (.red_trans e21304 e21313 e21316 (h42824 s) (h42829 s) ⟨by decide, by decide⟩)

private theorem h42831 (s : Reads G) : Core.Red G.1 G.2 e21305 e21317 :=
  baseFull (.red_app e21304 e21316 e508 (h42830 s) ⟨by decide, by decide⟩)

private theorem h42834 (s : Reads G) : Core.Red G.1 G.2 e21317 e21318 :=
  baseFull (.red_beta e5649 e21315 e508 e21318 (by exact plugCorrect [e508] rfl e21315 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42835 (s : Reads G) : Core.Red G.1 G.2 e21305 e21318 :=
  baseFull (.red_trans e21305 e21317 e21318 (h42831 s) (h42834 s) ⟨by decide, by decide⟩)

private theorem h42836 (s : Reads G) : Core.Red G.1 G.2 e21306 e21319 :=
  baseFull (.red_app e21305 e21318 e5462 (h42835 s) ⟨by decide, by decide⟩)

private theorem h42837 (s : Reads G) : Core.Red G.1 G.2 e21308 e21320 :=
  baseFull (.red_app e21193 e21220 e339 (h42620 s) ⟨by decide, by decide⟩)

private theorem h42838 (s : Reads G) : Core.Red G.1 G.2 e21314 e21321 :=
  baseFull (.red_app e21308 e21320 e21210 (h42837 s) ⟨by decide, by decide⟩)

private theorem h42839 (s : Reads G) : Core.Red G.1 G.2 e21318 e21322 :=
  baseFull (.red_app e21314 e21321 e21217 (h42838 s) ⟨by decide, by decide⟩)

private theorem h42840 (s : Reads G) : Core.Red G.1 G.2 e21319 e21323 :=
  baseFull (.red_app e21318 e21322 e5462 (h42839 s) ⟨by decide, by decide⟩)

private theorem h42841 (s : Reads G) : Core.Red G.1 G.2 e21320 e21324 :=
  baseFull (.red_app e21220 e21237 e339 (h42652 s) ⟨by decide, by decide⟩)

private theorem h42848 (s : Reads G) : Core.Red G.1 G.2 e21324 e21327 :=
  baseFull (.red_beta e1 e21236 e339 e21327 (by exact plugCorrect [e339] rfl e21236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42849 (s : Reads G) : Core.Red G.1 G.2 e21320 e21327 :=
  baseFull (.red_trans e21320 e21324 e21327 (h42841 s) (h42848 s) ⟨by decide, by decide⟩)

private theorem h42850 (s : Reads G) : Core.Red G.1 G.2 e21321 e21328 :=
  baseFull (.red_app e21320 e21327 e21210 (h42849 s) ⟨by decide, by decide⟩)

private theorem h42854 (s : Reads G) : Core.Red G.1 G.2 e21328 e21330 :=
  baseFull (.red_beta e21225 e21326 e21210 e21330 (by exact plugCorrect [e21210] rfl e21326 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42855 (s : Reads G) : Core.Red G.1 G.2 e21321 e21330 :=
  baseFull (.red_trans e21321 e21328 e21330 (h42850 s) (h42854 s) ⟨by decide, by decide⟩)

private theorem h42856 (s : Reads G) : Core.Red G.1 G.2 e21322 e21331 :=
  baseFull (.red_app e21321 e21330 e21217 (h42855 s) ⟨by decide, by decide⟩)

private theorem h42859 (s : Reads G) : Core.Red G.1 G.2 e21331 e21332 :=
  baseFull (.red_beta e21227 e21329 e21217 e21332 (by exact plugCorrect [e21217] rfl e21329 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42866 (s : Reads G) : Core.Red G.1 G.2 e21332 e21335 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e21192) (z := e21210) (s := e21250) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h42870 (s : Reads G) : Core.Red G.1 G.2 e21333 e21337 :=
  baseFull (.red_beta e5415 e5777 e21192 e21337 (by exact plugCorrect [e21192] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42871 (s : Reads G) : Core.Red G.1 G.2 e21334 e21338 :=
  baseFull (.red_app e21333 e21337 e21210 (h42870 s) ⟨by decide, by decide⟩)

private theorem h42873 (s : Reads G) : Core.Red G.1 G.2 e21338 e21339 :=
  baseFull (.red_beta e21225 e21336 e21210 e21339 (by exact plugCorrect [e21210] rfl e21336 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42874 (s : Reads G) : Core.Red G.1 G.2 e21334 e21339 :=
  baseFull (.red_trans e21334 e21338 e21339 (h42871 s) (h42873 s) ⟨by decide, by decide⟩)

private theorem h42875 (s : Reads G) : Core.Red G.1 G.2 e21335 e21340 :=
  baseFull (.red_app e21334 e21339 e21250 (h42874 s) ⟨by decide, by decide⟩)

private theorem h42877 (s : Reads G) : Core.Red G.1 G.2 e21340 e21210 :=
  baseFull (.red_beta e21259 e21210 e21250 e21210 (by exact plugCorrect [e21250] rfl e21210 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42880 (s : Reads G) : Core.Red G.1 G.2 e21210 e21341 :=
  baseFull (.red_beta e1 e499 e12067 e21341 (by exact plugCorrect [e12067] rfl e499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42881 (s : Reads G) : Core.Red G.1 G.2 e21340 e21341 :=
  baseFull (.red_trans e21340 e21210 e21341 (h42877 s) (h42880 s) ⟨by decide, by decide⟩)

private theorem h42882 (s : Reads G) : Core.Red G.1 G.2 e21335 e21341 :=
  baseFull (.red_trans e21335 e21340 e21341 (h42875 s) (h42881 s) ⟨by decide, by decide⟩)

private theorem h42883 (s : Reads G) : Core.Red G.1 G.2 e21332 e21341 :=
  baseFull (.red_trans e21332 e21335 e21341 (h42866 s) (h42882 s) ⟨by decide, by decide⟩)

private theorem h42884 (s : Reads G) : Core.Red G.1 G.2 e21331 e21341 :=
  baseFull (.red_trans e21331 e21332 e21341 (h42859 s) (h42883 s) ⟨by decide, by decide⟩)

private theorem h42885 (s : Reads G) : Core.Red G.1 G.2 e21322 e21341 :=
  baseFull (.red_trans e21322 e21331 e21341 (h42856 s) (h42884 s) ⟨by decide, by decide⟩)

private theorem h42886 (s : Reads G) : Core.Red G.1 G.2 e21323 e21342 :=
  baseFull (.red_app e21322 e21341 e5462 (h42885 s) ⟨by decide, by decide⟩)

private theorem h42888 (s : Reads G) : Core.Red G.1 G.2 e21342 e12067 :=
  baseFull (.red_beta e498 e12067 e5462 e12067 (by exact plugCorrect [e5462] rfl e12067 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42889 (s : Reads G) : Core.Red G.1 G.2 e21323 e12067 :=
  baseFull (.red_trans e21323 e21342 e12067 (h42886 s) (h42888 s) ⟨by decide, by decide⟩)

private theorem h42891 (s : Reads G) : Core.DefEq G.1 G.2 e21323 e12067 true :=
  baseFull (.defeq_red e21323 e12067 e12067 true true false (h42889 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12067 [] (Spine.spine_head e12067 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42892 (s : Reads G) : Core.DefEq G.1 G.2 e21319 e12067 true :=
  baseFull (.defeq_red e21319 e21323 e12067 true true true (h42840 s) (fun _ => h42891 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42893 (s : Reads G) : Core.DefEq G.1 G.2 e21306 e12067 true :=
  baseFull (.defeq_red e21306 e21319 e12067 true true true (h42836 s) (fun _ => h42892 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42894 (s : Reads G) : Core.DefEq G.1 G.2 e21302 e12067 true :=
  baseFull (.defeq_red e21302 e21306 e12067 true true true (h42812 s) (fun _ => h42893 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42895 (s : Reads G) : Core.DefEq G.1 G.2 e21297 e12067 true :=
  baseFull (.defeq_red e21297 e21302 e12067 true true true (h42808 s) (fun _ => h42894 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42896 (s : Reads G) : Core.DefEq G.1 G.2 e21296 e12067 true :=
  baseFull (.defeq_red e21296 e21297 e12067 true true true (h42799 s) (fun _ => h42895 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42897 (s : Reads G) : Core.DefEq G.1 G.2 e21294 e12067 true :=
  baseFull (.defeq_red e21294 e21296 e12067 true true true (h42798 s) (fun _ => h42896 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42898 (s : Reads G) : Core.DefEq G.1 G.2 e21295 e12068 true :=
  baseFull (.defeq_app_ev e37 e21294 e37 e12067 e21295 e12068 true true (fun h => (h rfl).elim) (fun _ => h42897 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class100,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class100,Expr.fvb]⟩, (by simp [primitiveClass,s.class7, s.class25, s.class100]), (by simp [primitiveClass,s.class7, s.class25, s.class100])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h42899 (s : Reads G) : Core.DefEq G.1 G.2 e21224 e12068 true :=
  baseFull (.defeq_red e21224 e21295 e12068 true true true (h42797 s) (fun _ => h42898 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42900 (s : Reads G) : Core.DefEq G.1 G.2 e21219 e12068 true :=
  baseFull (.defeq_red e21219 e21224 e12068 true true true (h42624 s) (fun _ => h42899 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42901 (s : Reads G) : Core.DefEq G.1 G.2 e21188 e12068 true :=
  baseFull (.defeq_red e21188 e21219 e12068 true true true (h42619 s) (fun _ => h42900 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42902 (s : Reads G) : Core.DefEq G.1 G.2 e21183 e12068 true :=
  baseFull (.defeq_red e21183 e21188 e12068 true true true (h42563 s) (fun _ => h42901 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42903 (s : Reads G) : Core.DefEq G.1 G.2 e21177 e12068 true :=
  baseFull (.defeq_red e21177 e21183 e12068 true true true (h42558 s) (fun _ => h42902 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42904 (s : Reads G) : Core.DefEq G.1 G.2 e21176 e12068 true :=
  baseFull (.defeq_red e21176 e21177 e12068 true true true (h42545 s) (fun _ => h42903 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42905 (s : Reads G) : Core.DefEq G.1 G.2 e21175 e12068 true :=
  baseFull (.defeq_red e21175 e21176 e12068 true true true (h42544 s) (fun _ => h42904 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42906 (s : Reads G) : Core.DefEq G.1 G.2 e21174 e12068 true :=
  baseFull (.defeq_red e21174 e21175 e12068 true true true (h42543 s) (fun _ => h42905 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42907 (s : Reads G) : Core.DefEq G.1 G.2 e21173 e12068 true :=
  baseFull (.defeq_red e21173 e21174 e12068 true true true (h42542 s) (fun _ => h42906 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42908 (s : Reads G) : Core.DefEq G.1 G.2 e21169 e12068 true :=
  baseFull (.defeq_red e21169 e21173 e12068 true true true (h42541 s) (fun _ => h42907 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42909 (s : Reads G) : Core.DefEq G.1 G.2 e21167 e12068 false :=
  baseFull (.defeq_delta_nat 50 0 e518 e334 e21167 e12068 e12068 e12068 [e12067,e557] false false (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) rfl (by decide) (fun _ => relax (h42908 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class100,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class25, s.class100]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h42910 (s : Reads G) : Core.DefEq G.1 G.2 e21165 e12068 false :=
  baseFull (.defeq_red e21165 e21167 e12068 false false true (h42528 s) (fun _ => h42909 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42911 (s : Reads G) : Core.DefEq G.1 G.2 e21163 e12068 false :=
  baseFull (.defeq_red e21163 e21165 e12068 false false true (h42526 s) (fun _ => h42910 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42912 (s : Reads G) : Core.DefEq G.1 G.2 e21161 e12068 false :=
  baseFull (.defeq_red e21161 e21163 e12068 false false true (h42524 s) (fun _ => h42911 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42913 (s : Reads G) : Core.DefEq G.1 G.2 e21155 e12068 false :=
  baseFull (.defeq_red e21155 e21161 e12068 false false true (h42522 s) (fun _ => h42912 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42914 (s : Reads G) : Core.DefEq G.1 G.2 e21153 e12068 false :=
  baseFull (.defeq_red e21153 e21155 e12068 false false true (h42510 s) (fun _ => h42913 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42915 (s : Reads G) : Core.DefEq G.1 G.2 e21138 e12068 false :=
  baseFull (.defeq_red e21138 e21153 e12068 false false true (h42508 s) (fun _ => h42914 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42921 (s : Reads G) : Core.DefEq G.1 G.2 e21151 e21150 false :=
  baseFull (.defeq_app e21149 e21138 e21149 e12068 false false (fun h => (h rfl).elim) (fun _ => h42915 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e8886,e21138]) s.elim100 s.plain100) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e8886,e12068]) s.elim100 s.plain100) ⟨by decide,by decide,.inl rfl⟩)

private theorem h42922 (s : Reads G) : Core.DefEq G.1 G.2 e21147 e21150 false :=
  baseFull (.defeq_red e21147 e21151 e21150 false false true (h42506 s) (fun _ => h42921 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42923 (s : Reads G) : Core.DefEq G.1 G.2 e21150 e21147 false :=
  baseFull (.defeq_symm e21150 e21147 false false (h42922 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42924 (s : Reads G) : Core.DefEq G.1 G.2 e21148 e21147 false :=
  baseFull (.defeq_red e21148 e21150 e21147 false false true (h42505 s) (fun _ => h42923 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42925 (s : Reads G) : Core.DefEq G.1 G.2 e21144 e21147 false :=
  baseFull (.defeq_red e21144 e21148 e21147 false false true (h42503 s) (fun _ => h42924 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42926 (s : Reads G) : Core.DefEq G.1 G.2 e21147 e21144 false :=
  baseFull (.defeq_symm e21147 e21144 false false (h42925 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42927 (s : Reads G) : Core.DefEq G.1 G.2 e21145 e21144 false :=
  baseFull (.defeq_red e21145 e21147 e21144 false false true (h42502 s) (fun _ => h42926 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42928 (s : Reads G) : Core.DefEq G.1 G.2 e21139 e21144 false :=
  baseFull (.defeq_red e21139 e21145 e21144 false false true (h42500 s) (fun _ => h42927 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42929 (s : Reads G) : Core.DefEq G.1 G.2 e21144 e21139 false :=
  baseFull (.defeq_symm e21144 e21139 false false (h42928 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42930 (s : Reads G) : Core.DefEq G.1 G.2 e21024 e21139 false :=
  baseFull (.defeq_red e21024 e21144 e21139 false false true (h42499 s) (fun _ => h42929 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42932 (s : Reads G) : Core.Check G.1 G.2 e21070 e21120 :=
  baseFull (.check_app_open e21069 e21038 e21140 e21139 e21120 e21024 e21120 (h42496 s) (.inl rfl) (h42497 s) (fun _ => h42930 s) trivial (by exact plugCorrect [e21038] rfl e21120 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42934 (s : Reads G) : Core.Check G.1 G.2 e21071 e1 :=
  baseFull (.check_app e21049 e21070 e21121 e21120 e1 e21120 e1 (h42447 s) (.inl rfl) (h42932 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21070] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42943 (s : Reads G) : Core.Check G.1 G.2 e20977 e9 :=
  baseFull (.check_app e764 e20959 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h42267 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20959] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42977 (s : Reads G) : Core.Red G.1 G.2 e21349 e21353 :=
  baseFull (.red_beta e1 e20953 e12068 e21353 (by exact plugCorrect [e12068] rfl e20953 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42978 (s : Reads G) : Core.Red G.1 G.2 e21352 e21354 :=
  baseFull (.red_app e21349 e21353 e21038 (h42977 s) ⟨by decide, by decide⟩)

private theorem h42979 (s : Reads G) : Core.Red G.1 G.2 e21354 e21344 :=
  baseFull (.red_beta e21024 e21344 e21038 e21344 (by exact plugCorrect [e21038] rfl e21344 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42980 (s : Reads G) : Core.Red G.1 G.2 e21352 e21344 :=
  baseFull (.red_trans e21352 e21354 e21344 (h42978 s) (h42979 s) ⟨by decide, by decide⟩)

private theorem h42983 (s : Reads G) : Core.DefEq G.1 G.2 e21352 e21344 true :=
  baseFull (.defeq_red e21352 e21344 e21344 true true false (h42980 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e21344 [] (Spine.spine_head e21344 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42984 (s : Reads G) : Core.DefEq G.1 G.2 e21344 e21352 true :=
  baseFull (.defeq_symm e21344 e21352 true true (h42983 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42985 (s : Reads G) : Core.DefEq G.1 G.2 e21345 e21351 true :=
  baseFull (.defeq_pi e21024 e21024 e21344 e21350 e21344 e21352 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e21038] rfl e21344 0 (by decide)) (by exact plugCorrect [e21038] rfl e21350 0 (by decide)) (fun _ => h42984 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h42986 (s : Reads G) : Core.DefEq G.1 G.2 e21348 e21012 true :=
  baseFull (.defeq_pi e1 e1 e21347 e21011 e21345 e21351 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12067] rfl e21347 0 (by decide)) (by exact plugCorrect [e12067] rfl e21011 0 (by decide)) (fun _ => h42985 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h42994 (s : Reads G) : Core.Red G.1 G.2 e21018 e21356 :=
  baseFull (.red_beta e1 e20953 e5965 e21356 (by exact plugCorrect [e5965] rfl e20953 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42995 (s : Reads G) : Core.Red G.1 G.2 e21022 e21357 :=
  baseFull (.red_app e21018 e21356 e20986 (h42994 s) ⟨by decide, by decide⟩)

private theorem h42997 (s : Reads G) : Core.Red G.1 G.2 e21357 e21355 :=
  baseFull (.red_beta e20950 e21355 e20986 e21355 (by exact plugCorrect [e20986] rfl e21355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42998 (s : Reads G) : Core.Red G.1 G.2 e21022 e21355 :=
  baseFull (.red_trans e21022 e21357 e21355 (h42995 s) (h42997 s) ⟨by decide, by decide⟩)

private theorem h42999 (s : Reads G) : Core.Check G.1 G.2 e20945 e20936 :=
  baseFull (.check_fvar 3 e20936 ⟨by decide, by decide⟩)

private theorem h44215 (s : Reads G) : Core.Check G.1 G.2 e21812 e21063 :=
  baseFull (.check_lam e20959 e21050 e21071 e1 e1 e9 8 Level.zero (by decide) (by exact plugCorrect [e21068] rfl e21050 0 (by decide)) (h42267 s) (.inl rfl) (h42934 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44217 (s : Reads G) : Core.Check G.1 G.2 e21813 e21065 :=
  baseFull (.check_app e20962 e21812 e21066 e21063 e21065 e21063 e21065 (h42291 s) (.inl rfl) (h44215 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21812] rfl e21065 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44219 (s : Reads G) : Core.Check G.1 G.2 e21793 e21064 :=
  baseFull (.check_lam e20977 e8886 e8886 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e21343] rfl e8886 0 (by decide)) (h42943 s) (.inl rfl) (h9990 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44221 (s : Reads G) : Core.Check G.1 G.2 e21814 e1 :=
  baseFull (.check_app e21813 e21793 e21065 e21064 e1 e21064 e1 (h44217 s) (.inl rfl) (h44219 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21793] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44222 (s : Reads G) : Core.Check G.1 G.2 e21811 e21344 :=
  baseFull (.check_lam e21025 e21810 e21814 e1 e1 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e21047] rfl e21810 0 (by decide)) (h42236 s) (.inl rfl) (h44221 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44223 (s : Reads G) : Core.Check G.1 G.2 e21807 e21345 :=
  baseFull (.check_lam e21024 e21806 e21811 e21344 e21344 e9 6 Level.zero (by decide) (by exact plugCorrect [e21038] rfl e21806 0 (by decide)) (h42216 s) (.inl rfl) (h44222 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44224 (s : Reads G) : Core.Check G.1 G.2 e21797 e21348 :=
  baseFull (.check_lam e1 e21796 e21807 e21345 e21347 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e21796 0 (by decide)) (h1 s) (.inl rfl) (h44223 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44226 (s : Reads G) : Core.Check G.1 G.2 e21801 e21022 :=
  baseFull (.check_app e20987 e21797 e21023 e21012 e21022 e21348 e21022 (h42193 s) (.inl rfl) (h44224 s) (fun _ => h42986 s) (by exact plugCorrect [e21797] rfl e21022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44227 (s : Reads G) : Core.Check G.1 G.2 e21802 e1 :=
  baseFull (.check_app e21801 e20945 e21022 e20936 e1 e20936 e1 (h44226 s) (.inr (h42998 s)) (h42999 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20945] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44228 (s : Reads G) : Core.Check G.1 G.2 e21800 e21358 :=
  baseFull (.check_lam e20950 e21799 e21802 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e20986] rfl e21799 0 (by decide)) (h42101 s) (.inl rfl) (h44227 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44229 (s : Reads G) : Core.Check G.1 G.2 e21790 e21360 :=
  baseFull (.check_lam e1 e21789 e21800 e21358 e21359 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8886] rfl e21789 0 (by decide)) (h1 s) (.inl rfl) (h44228 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44230 (s : Reads G) : Core.Check G.1 G.2 e21787 e21361 :=
  baseFull (.check_lam e20936 e21786 e21790 e21360 e21360 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20945] rfl e21786 0 (by decide)) (h42030 s) (.inl rfl) (h44229 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44231 (s : Reads G) : Core.Check G.1 G.2 e21782 e3646 :=
  baseFull (.check_lam e1 e21781 e21787 e21361 e3645 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e21781 0 (by decide)) (h1 s) (.inl rfl) (h44230 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44232 (s : Reads G) : Core.Check G.1 G.2 e21770 e20876 :=
  baseFull (.check_lam e16117 e21769 e21782 e3646 e3646 e9 1 Level.zero (by decide) (by exact plugCorrect [e20877] rfl e21769 0 (by decide)) (h29867 s) (.inl rfl) (h44231 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44233 (s : Reads G) : Core.Check G.1 G.2 e3875 e3648 :=
  baseFull (.check_lam e1 e3874 e21770 e20876 e3647 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3874 0 (by decide)) (h1 s) (.inl rfl) (h44232 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3648
def declValue : Expr := e3875
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore") "go") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h41932 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h44233 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 177 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe")
  | 184 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go") "match_1")
  | 189 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div_rec_fuel_lemma")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 134).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 134)) := by decide

end VLean.TermAdmission.NatSourceNatmodCorego_f

namespace VLean.TermAdmission.NatSourceNatmodCorego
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
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e3636 : Expr := (Expr.app e3358 e7)
private abbrev e3637 : Expr := (Expr.pi e3636 e1)
private abbrev e3638 : Expr := (Expr.pi e1 e3637)
private abbrev e3639 : Expr := (Expr.lam e1 e3638)
private abbrev e3640 : Expr := (Expr.app e437 e3639)
private abbrev e3641 : Expr := (Expr.app e3640 e5)
private abbrev e3642 : Expr := (Expr.app e3358 e8)
private abbrev e3643 : Expr := (Expr.pi e3642 e1)
private abbrev e3644 : Expr := (Expr.pi e1 e3643)
private abbrev e3645 : Expr := (Expr.pi e3641 e3644)
private abbrev e3646 : Expr := (Expr.pi e1 e3645)
private abbrev e3647 : Expr := (Expr.pi e2837 e3646)
private abbrev e3648 : Expr := (Expr.pi e1 e3647)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e20884 : Expr := (Expr.app e1909 e4972)
private abbrev e20885 : Expr := (Expr.app e20884 e4964)
private abbrev e20886 : Expr := (Expr.pi e20885 e1)
private abbrev e20887 : Expr := (Expr.fvar 2 e20885)
private abbrev e20879 : Expr := (Expr.app e3358 e4964)
private abbrev e20880 : Expr := (Expr.pi e20879 e1)
private abbrev e20881 : Expr := (Expr.pi e1 e20880)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e20877 : Expr := (Expr.fvar 1 e16117)
private abbrev e3733 : Expr := (Expr.pi e1 e3638)
private abbrev e21362 : Expr := (Expr.pi e16117 e3733)
private abbrev e3734 : Expr := (Expr.pi e2837 e3733)
private abbrev e3735 : Expr := (Expr.pi e1 e3734)
private abbrev e21385 : Expr := (Expr.app e1909 e6751)
private abbrev e21386 : Expr := (Expr.app e21385 e5965)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e21392 : Expr := (Expr.pi e5419 e90)
private abbrev e21393 : Expr := (Expr.pi e1 e21392)
private abbrev e21394 : Expr := (Expr.pi e5415 e21393)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e21084 : Expr := (Expr.app e3639 e7)
private abbrev e21395 : Expr := (Expr.pi e3641 e21084)
private abbrev e21396 : Expr := (Expr.pi e1 e21395)
private abbrev e21397 : Expr := (Expr.pi e21396 e21084)
private abbrev e21398 : Expr := (Expr.pi e1 e21397)
private abbrev e3736 : Expr := (Expr.app e433 e3639)
private abbrev e21399 : Expr := (Expr.app e3639 e5965)
private abbrev e21400 : Expr := (Expr.pi e21396 e21399)
private abbrev e21379 : Expr := (Expr.app e3736 e5965)
private abbrev e21401 : Expr := (Expr.app e3639 e4964)
private abbrev e20878 : Expr := (Expr.app e3640 e4964)
private abbrev e21402 : Expr := (Expr.pi e20878 e21401)
private abbrev e20882 : Expr := (Expr.pi e20878 e20881)
private abbrev e20888 : Expr := (Expr.fvar 1 e20878)
private abbrev e20937 : Expr := (Expr.app e3358 e5965)
private abbrev e21359 : Expr := (Expr.pi e20937 e1)
private abbrev e21360 : Expr := (Expr.pi e1 e21359)
private abbrev e21390 : Expr := (Expr.fvar 4 e21386)
private abbrev e3876 : Expr := (Expr.const 134 [])
private abbrev e20876 : Expr := (Expr.pi e16117 e3646)
private abbrev e21815 : Expr := (Expr.app e3876 e4964)
private abbrev e21824 : Expr := (Expr.app e21815 e20877)
private abbrev e21831 : Expr := (Expr.app e21379 e21824)
private abbrev e21403 : Expr := (Expr.pi e21386 e1)
private abbrev e21836 : Expr := (Expr.app e21831 e6751)
private abbrev e21839 : Expr := (Expr.app e21836 e21390)
private abbrev e21837 : Expr := (Expr.app e21836 e5)
private abbrev e21838 : Expr := (Expr.lam e21386 e21837)
private abbrev e21832 : Expr := (Expr.app e21831 e7)
private abbrev e21833 : Expr := (Expr.app e21832 e5)
private abbrev e21834 : Expr := (Expr.lam e20937 e21833)
private abbrev e21835 : Expr := (Expr.lam e1 e21834)
private abbrev e3737 : Expr := (Expr.app e3736 e8)
private abbrev e21825 : Expr := (Expr.app e3737 e21824)
private abbrev e21826 : Expr := (Expr.app e21825 e7)
private abbrev e21827 : Expr := (Expr.app e21826 e5)
private abbrev e21828 : Expr := (Expr.lam e3636 e21827)
private abbrev e21829 : Expr := (Expr.lam e1 e21828)
private abbrev e21830 : Expr := (Expr.lam e1 e21829)
private abbrev e21816 : Expr := (Expr.app e21815 e45)
private abbrev e21817 : Expr := (Expr.app e3737 e21816)
private abbrev e21818 : Expr := (Expr.app e21817 e7)
private abbrev e21819 : Expr := (Expr.app e21818 e5)
private abbrev e21820 : Expr := (Expr.lam e3636 e21819)
private abbrev e21821 : Expr := (Expr.lam e1 e21820)
private abbrev e21822 : Expr := (Expr.lam e1 e21821)
private abbrev e21823 : Expr := (Expr.lam e16117 e21822)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e3877 : Expr := (Expr.app e3876 e50)
private abbrev e3878 : Expr := (Expr.app e3877 e45)
private abbrev e3879 : Expr := (Expr.app e3737 e3878)
private abbrev e3880 : Expr := (Expr.app e3879 e7)
private abbrev e3881 : Expr := (Expr.app e3880 e5)
private abbrev e3882 : Expr := (Expr.lam e3636 e3881)
private abbrev e3883 : Expr := (Expr.lam e1 e3882)
private abbrev e3884 : Expr := (Expr.lam e1 e3883)
private abbrev e3885 : Expr := (Expr.lam e2837 e3884)
private abbrev e3886 : Expr := (Expr.lam e1 e3885)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c26 : G.1.constType 14 1 e376 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c163 : G.1.constType 134 0 e3648 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Check G.1 G.2 e16117 e9 :=
  baseFull (.check_app e2836 e4964 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41919 (s : Reads G) : Core.Check G.1 G.2 e20884 e28 :=
  baseFull (.check_app e1909 e4972 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41920 (s : Reads G) : Core.Check G.1 G.2 e20885 e9 :=
  baseFull (.check_app e20884 e4964 e28 e1 e9 e1 e9 (h41919 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41922 (s : Reads G) : Core.Check G.1 G.2 e20886 e0 :=
  baseFull (.check_pi e20885 e1 e1 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20887] rfl e1 0 (by decide)) (h41920 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41923 (s : Reads G) : Core.Check G.1 G.2 e20881 e0 :=
  baseFull (.check_pi e1 e20880 e20886 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20880 0 (by decide)) (h1 s) (.inl rfl) (h41922 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41924 (s : Reads G) : Core.Check G.1 G.2 e3639 e5415 :=
  baseFull (.check_lam e1 e3638 e20881 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) (h1 s) (.inl rfl) (h41923 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42491 (s : Reads G) : Core.Check G.1 G.2 e20877 e16117 :=
  baseFull (.check_fvar 1 e16117 ⟨by decide, by decide⟩)

private theorem h43032 (s : Reads G) : Core.Check G.1 G.2 e3733 e0 :=
  baseFull (.check_pi e1 e3638 e20881 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) (h1 s) (.inl rfl) (h41923 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43033 (s : Reads G) : Core.Check G.1 G.2 e21362 e0 :=
  baseFull (.check_pi e16117 e3733 e3733 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20877] rfl e3733 0 (by decide)) (h29867 s) (.inl rfl) (h43032 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43034 (s : Reads G) : Core.Check G.1 G.2 e3735 e0 :=
  baseFull (.check_pi e1 e3734 e21362 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3734 0 (by decide)) (h1 s) (.inl rfl) (h43033 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43078 (s : Reads G) : Core.Check G.1 G.2 e21385 e28 :=
  baseFull (.check_app e1909 e6751 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43079 (s : Reads G) : Core.Check G.1 G.2 e21386 e9 :=
  baseFull (.check_app e21385 e5965 e28 e1 e9 e1 e9 (h43078 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43088 (s : Reads G) : Core.Check G.1 G.2 e433 e21394 :=
  baseFull (.check_const 14 1 0 [(Level.succ Level.zero)] e376 e21394 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h43100 (s : Reads G) : Core.Check G.1 G.2 e3736 e21398 :=
  baseFull (.check_app e433 e3639 e21394 e5415 e21393 e5415 e21398 (h43088 s) (.inl rfl) (h41924 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3639] rfl e21393 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43105 (s : Reads G) : Core.Check G.1 G.2 e21379 e21400 :=
  baseFull (.check_app e3736 e5965 e21398 e1 e21397 e1 e21400 (h43100 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e21397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43114 (s : Reads G) : Core.Red G.1 G.2 e21401 e20881 :=
  baseFull (.red_beta e1 e3638 e4964 e20881 (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43117 (s : Reads G) : Core.DefEq G.1 G.2 e21401 e20881 true :=
  baseFull (.defeq_red e21401 e20881 e20881 true true false (h43114 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e20881 [] (Spine.spine_head e20881 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h43118 (s : Reads G) : Core.DefEq G.1 G.2 e20881 e21401 true :=
  baseFull (.defeq_symm e20881 e21401 true true (h43117 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h43119 (s : Reads G) : Core.DefEq G.1 G.2 e20882 e21402 true :=
  baseFull (.defeq_pi e20878 e20878 e20881 e21401 e20881 e21401 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e20888] rfl e20881 0 (by decide)) (by exact plugCorrect [e20888] rfl e21401 0 (by decide)) (fun _ => h43118 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h43120 (s : Reads G) : Core.DefEq G.1 G.2 e3646 e21396 true :=
  baseFull (.defeq_pi e1 e1 e3645 e21395 e20882 e21402 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e3645 0 (by decide)) (by exact plugCorrect [e4964] rfl e21395 0 (by decide)) (fun _ => h43119 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h43125 (s : Reads G) : Core.Red G.1 G.2 e21399 e21360 :=
  baseFull (.red_beta e1 e3638 e5965 e21360 (by exact plugCorrect [e5965] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43129 (s : Reads G) : Core.Check G.1 G.2 e21390 e21386 :=
  baseFull (.check_fvar 4 e21386 ⟨by decide, by decide⟩)

private theorem h44265 (s : Reads G) : Core.Check G.1 G.2 e3876 e3648 :=
  baseFull (.check_const 134 0 0 [] e3648 e3648 rfl s.c163 (by lv) ⟨by decide, by decide⟩)

private theorem h44266 (s : Reads G) : Core.Check G.1 G.2 e21815 e20876 :=
  baseFull (.check_app e3876 e4964 e3648 e1 e3647 e1 e20876 (h44265 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44267 (s : Reads G) : Core.Check G.1 G.2 e21824 e3646 :=
  baseFull (.check_app e21815 e20877 e20876 e16117 e3646 e16117 e3646 (h44266 s) (.inl rfl) (h42491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20877] rfl e3646 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44269 (s : Reads G) : Core.Check G.1 G.2 e21831 e21399 :=
  baseFull (.check_app e21379 e21824 e21400 e21396 e21399 e3646 e21399 (h43105 s) (.inl rfl) (h44267 s) (fun _ => h43120 s) (by exact plugCorrect [e21824] rfl e21399 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44270 (s : Reads G) : Core.Check G.1 G.2 e21836 e21403 :=
  baseFull (.check_app e21831 e6751 e21399 e1 e21359 e1 e21403 (h44269 s) (.inr (h43125 s)) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e21359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44271 (s : Reads G) : Core.Check G.1 G.2 e21839 e1 :=
  baseFull (.check_app e21836 e21390 e21403 e21386 e1 e21386 e1 (h44270 s) (.inl rfl) (h43129 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21390] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44272 (s : Reads G) : Core.Check G.1 G.2 e21838 e21403 :=
  baseFull (.check_lam e21386 e21837 e21839 e1 e1 e9 4 Level.zero (by decide) (by exact plugCorrect [e21390] rfl e21837 0 (by decide)) (h43079 s) (.inl rfl) (h44271 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44273 (s : Reads G) : Core.Check G.1 G.2 e21835 e21360 :=
  baseFull (.check_lam e1 e21834 e21838 e21403 e21359 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e21834 0 (by decide)) (h1 s) (.inl rfl) (h44272 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44274 (s : Reads G) : Core.Check G.1 G.2 e21830 e3733 :=
  baseFull (.check_lam e1 e21829 e21835 e21360 e3638 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e21829 0 (by decide)) (h1 s) (.inl rfl) (h44273 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44275 (s : Reads G) : Core.Check G.1 G.2 e21823 e21362 :=
  baseFull (.check_lam e16117 e21822 e21830 e3733 e3733 e9 1 Level.zero (by decide) (by exact plugCorrect [e20877] rfl e21822 0 (by decide)) (h29867 s) (.inl rfl) (h44274 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44276 (s : Reads G) : Core.Check G.1 G.2 e3886 e3735 :=
  baseFull (.check_lam e1 e3885 e21823 e21362 e3734 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3885 0 (by decide)) (h1 s) (.inl rfl) (h44275 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3735
def declValue : Expr := e3886
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore") "go"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h43034 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h44276 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 134 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore") "go") "_f")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 135).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 135)) := by decide

end VLean.TermAdmission.NatSourceNatmodCorego

namespace VLean.TermAdmission.NatSourceNatmodCore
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
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e1911 : Expr := (Expr.app e1910 e5)
private abbrev e1912 : Expr := (Expr.app e1868 e1911)
private abbrev e1913 : Expr := (Expr.pi e1 e1912)
private abbrev e1914 : Expr := (Expr.pi e1 e1913)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e3660 : Expr := (Expr.app e1868 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e3661 : Expr := (Expr.pi e7 e45)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e3662 : Expr := (Expr.pi e765 e50)
private abbrev e3663 : Expr := (Expr.pi e3662 e50)
private abbrev e3664 : Expr := (Expr.pi e3661 e3663)
private abbrev e3665 : Expr := (Expr.pi e3660 e3664)
private abbrev e3666 : Expr := (Expr.pi e9 e3665)
private abbrev e3667 : Expr := (Expr.pi e256 e3666)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e3755 : Expr := (Expr.app e3358 e445)
private abbrev e3756 : Expr := (Expr.pi e1 e3755)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e3636 : Expr := (Expr.app e3358 e7)
private abbrev e3637 : Expr := (Expr.pi e3636 e1)
private abbrev e3638 : Expr := (Expr.pi e1 e3637)
private abbrev e3733 : Expr := (Expr.pi e1 e3638)
private abbrev e3734 : Expr := (Expr.pi e2837 e3733)
private abbrev e3735 : Expr := (Expr.pi e1 e3734)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e16123 : Expr := (Expr.fvar 2 e15980)
private abbrev e21056 : Expr := (Expr.pi e0 e3666)
private abbrev e3698 : Expr := (Expr.const 166 [(Level.succ Level.zero)])
private abbrev e4033 : Expr := (Expr.pi e7 e1)
private abbrev e21057 : Expr := (Expr.pi e765 e1)
private abbrev e21058 : Expr := (Expr.pi e21057 e1)
private abbrev e21059 : Expr := (Expr.pi e4033 e21058)
private abbrev e21060 : Expr := (Expr.pi e3660 e21059)
private abbrev e21061 : Expr := (Expr.pi e9 e21060)
private abbrev e3699 : Expr := (Expr.app e3698 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e21440 : Expr := (Expr.app e1868 e15980)
private abbrev e21441 : Expr := (Expr.pi e15980 e1)
private abbrev e21437 : Expr := (Expr.app e764 e15980)
private abbrev e21442 : Expr := (Expr.pi e21437 e1)
private abbrev e21443 : Expr := (Expr.pi e21442 e1)
private abbrev e21444 : Expr := (Expr.pi e21441 e21443)
private abbrev e21445 : Expr := (Expr.pi e21440 e21444)
private abbrev e21427 : Expr := (Expr.app e3699 e15980)
private abbrev e3761 : Expr := (Expr.const 178 [])
private abbrev e21446 : Expr := (Expr.app e1868 e2837)
private abbrev e21447 : Expr := (Expr.pi e1 e21446)
private abbrev e3762 : Expr := (Expr.app e3761 e686)
private abbrev e21428 : Expr := (Expr.app e3762 e4972)
private abbrev e21429 : Expr := (Expr.app e21427 e21428)
private abbrev e3770 : Expr := (Expr.const 188 [])
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e21414 : Expr := (Expr.app e11432 e4967)
private abbrev e21421 : Expr := (Expr.app e3770 e4964)
private abbrev e3887 : Expr := (Expr.const 135 [])
private abbrev e21452 : Expr := (Expr.pi e15980 e3733)
private abbrev e21848 : Expr := (Expr.app e3887 e4972)
private abbrev e21857 : Expr := (Expr.app e21848 e16123)
private abbrev e21453 : Expr := (Expr.app e3358 e4967)
private abbrev e21454 : Expr := (Expr.pi e21453 e1)
private abbrev e21455 : Expr := (Expr.pi e1 e21454)
private abbrev e21858 : Expr := (Expr.app e21857 e4967)
private abbrev e21456 : Expr := (Expr.pi e21414 e1)
private abbrev e21859 : Expr := (Expr.app e21858 e4964)
private abbrev e21860 : Expr := (Expr.app e21859 e21421)
private abbrev e21849 : Expr := (Expr.app e21848 e5)
private abbrev e21850 : Expr := (Expr.app e21849 e4967)
private abbrev e21851 : Expr := (Expr.app e21850 e4964)
private abbrev e21852 : Expr := (Expr.app e21851 e21421)
private abbrev e21853 : Expr := (Expr.lam e15980 e21852)
private abbrev e21854 : Expr := (Expr.app e21429 e21853)
private abbrev e21855 : Expr := (Expr.lam e21437 e4964)
private abbrev e21457 : Expr := (Expr.fvar 2 e21437)
private abbrev e21856 : Expr := (Expr.app e21854 e21855)
private abbrev e3760 : Expr := (Expr.app e3699 e2837)
private abbrev e3763 : Expr := (Expr.app e3762 e5)
private abbrev e3764 : Expr := (Expr.app e3760 e3763)
private abbrev e3888 : Expr := (Expr.app e3887 e7)
private abbrev e3889 : Expr := (Expr.app e3888 e5)
private abbrev e21840 : Expr := (Expr.app e3889 e4967)
private abbrev e21841 : Expr := (Expr.app e21840 e4964)
private abbrev e21842 : Expr := (Expr.app e21841 e21421)
private abbrev e21843 : Expr := (Expr.lam e2837 e21842)
private abbrev e21844 : Expr := (Expr.app e3764 e21843)
private abbrev e3775 : Expr := (Expr.app e764 e2837)
private abbrev e21845 : Expr := (Expr.lam e3775 e4964)
private abbrev e21846 : Expr := (Expr.app e21844 e21845)
private abbrev e21847 : Expr := (Expr.lam e1 e21846)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e3890 : Expr := (Expr.app e3889 e38)
private abbrev e3891 : Expr := (Expr.app e3890 e8)
private abbrev e3771 : Expr := (Expr.app e3770 e8)
private abbrev e3892 : Expr := (Expr.app e3891 e3771)
private abbrev e3893 : Expr := (Expr.lam e2837 e3892)
private abbrev e3894 : Expr := (Expr.app e3764 e3893)
private abbrev e3895 : Expr := (Expr.lam e3775 e8)
private abbrev e3896 : Expr := (Expr.app e3894 e3895)
private abbrev e3897 : Expr := (Expr.lam e1 e3896)
private abbrev e3898 : Expr := (Expr.lam e1 e3897)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c54 : G.1.constType 155 0 e760 0
  c95 : G.1.constType 178 0 e1914 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c152 : G.1.constType 166 1 e3667 0
  c157 : G.1.constType 188 0 e3756 0
  c164 : G.1.constType 135 0 e3735 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17193 (s : Reads G) : Core.Check G.1 G.2 e36 e0 :=
  baseFull (.check_pi e1 e1 e1 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) (h1 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41155 (s : Reads G) : Core.Check G.1 G.2 e16123 e15980 :=
  baseFull (.check_fvar 2 e15980 ⟨by decide, by decide⟩)

private theorem h42256 (s : Reads G) : Core.Check G.1 G.2 e3698 e21056 :=
  baseFull (.check_const 166 1 0 [(Level.succ Level.zero)] e3667 e21056 rfl s.c152 (by lv) ⟨by decide, by decide⟩)

private theorem h42266 (s : Reads G) : Core.Check G.1 G.2 e3699 e21061 :=
  baseFull (.check_app e3698 e1 e21056 e0 e3666 e0 e21061 (h42256 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e3666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43232 (s : Reads G) : Core.Check G.1 G.2 e334 e0 :=
  baseFull (.check_pi e1 e36 e36 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) (h1 s) (.inl rfl) (h17193 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43276 (s : Reads G) : Core.Check G.1 G.2 e21427 e21445 :=
  baseFull (.check_app e3699 e15980 e21061 e9 e21060 e9 e21445 (h42266 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e21060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43278 (s : Reads G) : Core.Check G.1 G.2 e3761 e1914 :=
  baseFull (.check_const 178 0 0 [] e1914 e1914 rfl s.c95 (by lv) ⟨by decide, by decide⟩)

private theorem h43285 (s : Reads G) : Core.Check G.1 G.2 e3762 e21447 :=
  baseFull (.check_app e3761 e686 e1914 e1 e1913 e1 e21447 (h43278 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e1913 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43287 (s : Reads G) : Core.Check G.1 G.2 e21428 e21440 :=
  baseFull (.check_app e3762 e4972 e21447 e1 e21446 e1 e21440 (h43285 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e21446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43289 (s : Reads G) : Core.Check G.1 G.2 e21429 e21444 :=
  baseFull (.check_app e21427 e21428 e21445 e21440 e21444 e21440 e21444 (h43276 s) (.inl rfl) (h43287 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21428] rfl e21444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43316 (s : Reads G) : Core.Check G.1 G.2 e3770 e3756 :=
  baseFull (.check_const 188 0 0 [] e3756 e3756 rfl s.c157 (by lv) ⟨by decide, by decide⟩)

private theorem h43317 (s : Reads G) : Core.Check G.1 G.2 e21421 e21414 :=
  baseFull (.check_app e3770 e4964 e3756 e1 e3755 e1 e21414 (h43316 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3755 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43324 (s : Reads G) : Core.Check G.1 G.2 e21437 e9 :=
  baseFull (.check_app e764 e15980 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44303 (s : Reads G) : Core.Check G.1 G.2 e3887 e3735 :=
  baseFull (.check_const 135 0 0 [] e3735 e3735 rfl s.c164 (by lv) ⟨by decide, by decide⟩)

private theorem h44304 (s : Reads G) : Core.Check G.1 G.2 e21848 e21452 :=
  baseFull (.check_app e3887 e4972 e3735 e1 e3734 e1 e21452 (h44303 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e3734 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44305 (s : Reads G) : Core.Check G.1 G.2 e21857 e3733 :=
  baseFull (.check_app e21848 e16123 e21452 e15980 e3733 e15980 e3733 (h44304 s) (.inl rfl) (h41155 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16123] rfl e3733 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44306 (s : Reads G) : Core.Check G.1 G.2 e21858 e21455 :=
  baseFull (.check_app e21857 e4967 e3733 e1 e3638 e1 e21455 (h44305 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44307 (s : Reads G) : Core.Check G.1 G.2 e21859 e21456 :=
  baseFull (.check_app e21858 e4964 e21455 e1 e21454 e1 e21456 (h44306 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e21454 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44308 (s : Reads G) : Core.Check G.1 G.2 e21860 e1 :=
  baseFull (.check_app e21859 e21421 e21456 e21414 e1 e21414 e1 (h44307 s) (.inl rfl) (h43317 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21421] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44309 (s : Reads G) : Core.Check G.1 G.2 e21853 e21441 :=
  baseFull (.check_lam e15980 e21852 e21860 e1 e1 e9 2 Level.zero (by decide) (by exact plugCorrect [e16123] rfl e21852 0 (by decide)) (h29432 s) (.inl rfl) (h44308 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44311 (s : Reads G) : Core.Check G.1 G.2 e21854 e21443 :=
  baseFull (.check_app e21429 e21853 e21444 e21441 e21443 e21441 e21443 (h43289 s) (.inl rfl) (h44309 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21853] rfl e21443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44313 (s : Reads G) : Core.Check G.1 G.2 e21855 e21442 :=
  baseFull (.check_lam e21437 e4964 e4964 e1 e1 e9 2 Level.zero (by decide) (by exact plugCorrect [e21457] rfl e4964 0 (by decide)) (h43324 s) (.inl rfl) (h56 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44315 (s : Reads G) : Core.Check G.1 G.2 e21856 e1 :=
  baseFull (.check_app e21854 e21855 e21443 e21442 e1 e21442 e1 (h44311 s) (.inl rfl) (h44313 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21855] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44316 (s : Reads G) : Core.Check G.1 G.2 e21847 e36 :=
  baseFull (.check_lam e1 e21846 e21856 e1 e1 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e21846 0 (by decide)) (h1 s) (.inl rfl) (h44315 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44317 (s : Reads G) : Core.Check G.1 G.2 e3898 e334 :=
  baseFull (.check_lam e1 e3897 e21847 e36 e36 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3897 0 (by decide)) (h1 s) (.inl rfl) (h44316 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e334
def declValue : Expr := e3898
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h43232 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h44317 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 178 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLt")
  | 188 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_succ_self")
  | 135 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore") "go")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 136).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 136)) := by decide

end VLean.TermAdmission.NatSourceNatmodCore

namespace VLean.TermAdmission.NatSourceite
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


private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e1867 : Expr := (Expr.pi e9 e0)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e3660 : Expr := (Expr.app e1868 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e3661 : Expr := (Expr.pi e7 e45)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e3662 : Expr := (Expr.pi e765 e50)
private abbrev e3663 : Expr := (Expr.pi e3662 e50)
private abbrev e3664 : Expr := (Expr.pi e3661 e3663)
private abbrev e3665 : Expr := (Expr.pi e3660 e3664)
private abbrev e3666 : Expr := (Expr.pi e9 e3665)
private abbrev e3667 : Expr := (Expr.pi e256 e3666)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e10753 : Expr := (Expr.fvar 0 e256)
private abbrev e10756 : Expr := (Expr.pi e10753 e10753)
private abbrev e10792 : Expr := (Expr.fvar 1 e10753)
private abbrev e15752 : Expr := (Expr.fvar 1 e9)
private abbrev e21710 : Expr := (Expr.app e1868 e15752)
private abbrev e21707 : Expr := (Expr.pi e10753 e10756)
private abbrev e21711 : Expr := (Expr.pi e21710 e21707)
private abbrev e21712 : Expr := (Expr.fvar 2 e21710)
private abbrev e21708 : Expr := (Expr.pi e3660 e21707)
private abbrev e21709 : Expr := (Expr.pi e9 e21708)
private abbrev e6648 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e3842 : Expr := (Expr.pi e45 e50)
private abbrev e3843 : Expr := (Expr.pi e8 e3842)
private abbrev e3844 : Expr := (Expr.pi e3660 e3843)
private abbrev e3845 : Expr := (Expr.pi e9 e3844)
private abbrev e3846 : Expr := (Expr.pi e256 e3845)
private abbrev e3847 : Expr := (Expr.const 166 [(Level.param 0)])
private abbrev e21745 : Expr := (Expr.pi e7 e10753)
private abbrev e21746 : Expr := (Expr.pi e765 e10753)
private abbrev e21747 : Expr := (Expr.pi e21746 e10753)
private abbrev e21748 : Expr := (Expr.pi e21745 e21747)
private abbrev e21749 : Expr := (Expr.pi e3660 e21748)
private abbrev e21750 : Expr := (Expr.pi e9 e21749)
private abbrev e21713 : Expr := (Expr.app e3847 e10753)
private abbrev e21751 : Expr := (Expr.pi e15752 e10753)
private abbrev e21726 : Expr := (Expr.app e764 e15752)
private abbrev e21752 : Expr := (Expr.pi e21726 e10753)
private abbrev e21753 : Expr := (Expr.pi e21752 e10753)
private abbrev e21754 : Expr := (Expr.pi e21751 e21753)
private abbrev e21755 : Expr := (Expr.pi e21710 e21754)
private abbrev e21722 : Expr := (Expr.app e21713 e15752)
private abbrev e21732 : Expr := (Expr.app e21722 e21712)
private abbrev e21737 : Expr := (Expr.fvar 3 e10753)
private abbrev e21738 : Expr := (Expr.lam e15752 e21737)
private abbrev e15866 : Expr := (Expr.fvar 4 e15752)
private abbrev e21739 : Expr := (Expr.app e21732 e21738)
private abbrev e21742 : Expr := (Expr.fvar 4 e10753)
private abbrev e21743 : Expr := (Expr.lam e21726 e21742)
private abbrev e21756 : Expr := (Expr.fvar 5 e21726)
private abbrev e21744 : Expr := (Expr.app e21739 e21743)
private abbrev e21727 : Expr := (Expr.lam e21726 e7)
private abbrev e21740 : Expr := (Expr.app e21739 e21727)
private abbrev e21741 : Expr := (Expr.lam e10753 e21740)
private abbrev e21724 : Expr := (Expr.lam e15752 e8)
private abbrev e21733 : Expr := (Expr.app e21732 e21724)
private abbrev e21734 : Expr := (Expr.app e21733 e21727)
private abbrev e21735 : Expr := (Expr.lam e10753 e21734)
private abbrev e21736 : Expr := (Expr.lam e10753 e21735)
private abbrev e21723 : Expr := (Expr.app e21722 e8)
private abbrev e21725 : Expr := (Expr.app e21723 e21724)
private abbrev e21728 : Expr := (Expr.app e21725 e21727)
private abbrev e21729 : Expr := (Expr.lam e10753 e21728)
private abbrev e21730 : Expr := (Expr.lam e10753 e21729)
private abbrev e21731 : Expr := (Expr.lam e21710 e21730)
private abbrev e21714 : Expr := (Expr.app e21713 e45)
private abbrev e21715 : Expr := (Expr.app e21714 e8)
private abbrev e3851 : Expr := (Expr.lam e45 e8)
private abbrev e21716 : Expr := (Expr.app e21715 e3851)
private abbrev e3853 : Expr := (Expr.app e764 e45)
private abbrev e3854 : Expr := (Expr.lam e3853 e7)
private abbrev e21717 : Expr := (Expr.app e21716 e3854)
private abbrev e21718 : Expr := (Expr.lam e10753 e21717)
private abbrev e21719 : Expr := (Expr.lam e10753 e21718)
private abbrev e21720 : Expr := (Expr.lam e3660 e21719)
private abbrev e21721 : Expr := (Expr.lam e9 e21720)
private abbrev e3848 : Expr := (Expr.app e3847 e50)
private abbrev e3849 : Expr := (Expr.app e3848 e45)
private abbrev e3850 : Expr := (Expr.app e3849 e8)
private abbrev e3852 : Expr := (Expr.app e3850 e3851)
private abbrev e3855 : Expr := (Expr.app e3852 e3854)
private abbrev e3856 : Expr := (Expr.lam e45 e3855)
private abbrev e3857 : Expr := (Expr.lam e8 e3856)
private abbrev e3858 : Expr := (Expr.lam e3660 e3857)
private abbrev e3859 : Expr := (Expr.lam e9 e3858)
private abbrev e3860 : Expr := (Expr.lam e256 e3859)

structure Reads (G : Context) : Prop where
  c54 : G.1.constType 155 0 e760 0
  c93 : G.1.constType 162 0 e1867 0
  c152 : G.1.constType 166 1 e3667 0

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h15007 (s : Reads G) : Core.Check G.1 G.2 e10753 e256 :=
  baseFull (.check_fvar 0 e256 ⟨by decide, by decide⟩)

private theorem h15010 (s : Reads G) : Core.Check G.1 G.2 e10756 e256 :=
  baseFull (.check_pi e10753 e10753 e10753 e256 e256 1 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e10753 0 (by decide)) (h15007 s) (.inl rfl) (h15007 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16637 (s : Reads G) : Core.Check G.1 G.2 e1868 e1867 :=
  baseFull (.check_const 162 0 0 [] e1867 e1867 rfl s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h28536 (s : Reads G) : Core.Check G.1 G.2 e15752 e9 :=
  baseFull (.check_fvar 1 e9 ⟨by decide, by decide⟩)

private theorem h44032 (s : Reads G) : Core.Check G.1 G.2 e21710 e0 :=
  baseFull (.check_app e1868 e15752 e1867 e9 e0 e9 e0 (h16637 s) (.inl rfl) (h28536 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15752] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44035 (s : Reads G) : Core.Check G.1 G.2 e21707 e256 :=
  baseFull (.check_pi e10753 e10756 e10756 e256 e256 1 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e10756 0 (by decide)) (h15007 s) (.inl rfl) (h15010 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h44036 (s : Reads G) : Core.Check G.1 G.2 e21711 e256 :=
  baseFull (.check_pi e21710 e21707 e21707 e0 e256 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e21712] rfl e21707 0 (by decide)) (h44032 s) (.inl rfl) (h44035 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h44037 (s : Reads G) : Core.Check G.1 G.2 e21709 e256 :=
  baseFull (.check_pi e9 e21708 e21711 e0 e256 1 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e15752] rfl e21708 0 (by decide)) (h222 s) (.inl rfl) (h44036 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h44038 (s : Reads G) : Core.Check G.1 G.2 e3846 e6648 :=
  baseFull (.check_pi e256 e3845 e21709 e2 e256 0 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e3845 0 (by decide)) (h4270 s) (.inl rfl) (h44037 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h44097 (s : Reads G) : Core.Check G.1 G.2 e3847 e3667 :=
  baseFull (.check_const 166 1 0 [(Level.param 0)] e3667 e3667 rfl s.c152 (by lv) ⟨by decide, by decide⟩)

private theorem h44105 (s : Reads G) : Core.Check G.1 G.2 e21713 e21750 :=
  baseFull (.check_app e3847 e10753 e3667 e256 e3666 e256 e21750 (h44097 s) (.inl rfl) (h15007 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10753] rfl e3666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44114 (s : Reads G) : Core.Check G.1 G.2 e21722 e21755 :=
  baseFull (.check_app e21713 e15752 e21750 e9 e21749 e9 e21755 (h44105 s) (.inl rfl) (h28536 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15752] rfl e21749 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44115 (s : Reads G) : Core.Check G.1 G.2 e21712 e21710 :=
  baseFull (.check_fvar 2 e21710 ⟨by decide, by decide⟩)

private theorem h44117 (s : Reads G) : Core.Check G.1 G.2 e21732 e21754 :=
  baseFull (.check_app e21722 e21712 e21755 e21710 e21754 e21710 e21754 (h44114 s) (.inl rfl) (h44115 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21712] rfl e21754 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44119 (s : Reads G) : Core.Check G.1 G.2 e21737 e10753 :=
  baseFull (.check_fvar 3 e10753 ⟨by decide, by decide⟩)

private theorem h44121 (s : Reads G) : Core.Check G.1 G.2 e21738 e21751 :=
  baseFull (.check_lam e15752 e21737 e21737 e10753 e10753 e9 4 Level.zero (by decide) (by exact plugCorrect [e15866] rfl e21737 0 (by decide)) (h28536 s) (.inl rfl) (h44119 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44123 (s : Reads G) : Core.Check G.1 G.2 e21739 e21753 :=
  baseFull (.check_app e21732 e21738 e21754 e21751 e21753 e21751 e21753 (h44117 s) (.inl rfl) (h44121 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21738] rfl e21753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44124 (s : Reads G) : Core.Check G.1 G.2 e21726 e9 :=
  baseFull (.check_app e764 e15752 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h28536 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15752] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44126 (s : Reads G) : Core.Check G.1 G.2 e21742 e10753 :=
  baseFull (.check_fvar 4 e10753 ⟨by decide, by decide⟩)

private theorem h44128 (s : Reads G) : Core.Check G.1 G.2 e21743 e21752 :=
  baseFull (.check_lam e21726 e21742 e21742 e10753 e10753 e9 5 Level.zero (by decide) (by exact plugCorrect [e21756] rfl e21742 0 (by decide)) (h44124 s) (.inl rfl) (h44126 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44130 (s : Reads G) : Core.Check G.1 G.2 e21744 e10753 :=
  baseFull (.check_app e21739 e21743 e21753 e21752 e10753 e21752 e10753 (h44123 s) (.inl rfl) (h44128 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21743] rfl e10753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44132 (s : Reads G) : Core.Check G.1 G.2 e21741 e10756 :=
  baseFull (.check_lam e10753 e21740 e21744 e10753 e10753 e256 4 (Level.param 0) (by decide) (by exact plugCorrect [e21742] rfl e21740 0 (by decide)) (h15007 s) (.inl rfl) (h44130 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44134 (s : Reads G) : Core.Check G.1 G.2 e21736 e21707 :=
  baseFull (.check_lam e10753 e21735 e21741 e10756 e10756 e256 3 (Level.param 0) (by decide) (by exact plugCorrect [e21737] rfl e21735 0 (by decide)) (h15007 s) (.inl rfl) (h44132 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44136 (s : Reads G) : Core.Check G.1 G.2 e21731 e21711 :=
  baseFull (.check_lam e21710 e21730 e21736 e21707 e21707 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e21712] rfl e21730 0 (by decide)) (h44032 s) (.inl rfl) (h44134 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44141 (s : Reads G) : Core.Check G.1 G.2 e21721 e21709 :=
  baseFull (.check_lam e9 e21720 e21731 e21711 e21708 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e15752] rfl e21720 0 (by decide)) (h222 s) (.inl rfl) (h44136 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44148 (s : Reads G) : Core.Check G.1 G.2 e3860 e3846 :=
  baseFull (.check_lam e256 e3859 e21721 e21709 e3845 e2 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e3859 0 (by decide)) (h4270 s) (.inl rfl) (h44141 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3846
def declValue : Expr := e3860
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str .anonymous "ite"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.param 0))
    ⟨_,h44038 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h44148 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 132).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 132)) := by decide

end VLean.TermAdmission.NatSourceite

namespace VLean.TermAdmission.NatSourcenamedPattern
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


private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e10753 : Expr := (Expr.fvar 0 e256)
private abbrev e10792 : Expr := (Expr.fvar 1 e10753)
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e21507 : Expr := (Expr.pi e10753 e9)
private abbrev e21508 : Expr := (Expr.pi e10753 e21507)
private abbrev e21494 : Expr := (Expr.app e999 e10753)
private abbrev e21500 : Expr := (Expr.app e21494 e10792)
private abbrev e21504 : Expr := (Expr.fvar 2 e10753)
private abbrev e21505 : Expr := (Expr.app e21500 e21504)
private abbrev e21506 : Expr := (Expr.pi e21505 e10753)
private abbrev e21509 : Expr := (Expr.fvar 3 e21505)
private abbrev e21501 : Expr := (Expr.app e21500 e5)
private abbrev e21502 : Expr := (Expr.pi e21501 e10753)
private abbrev e21503 : Expr := (Expr.pi e10753 e21502)
private abbrev e21495 : Expr := (Expr.app e21494 e7)
private abbrev e21496 : Expr := (Expr.app e21495 e5)
private abbrev e21497 : Expr := (Expr.pi e21496 e10753)
private abbrev e21498 : Expr := (Expr.pi e10753 e21497)
private abbrev e21499 : Expr := (Expr.pi e10753 e21498)
private abbrev e6648 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e1000 : Expr := (Expr.app e999 e8)
private abbrev e1001 : Expr := (Expr.app e1000 e7)
private abbrev e1002 : Expr := (Expr.app e1001 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e3798 : Expr := (Expr.pi e1002 e45)
private abbrev e3799 : Expr := (Expr.pi e7 e3798)
private abbrev e3800 : Expr := (Expr.pi e5 e3799)
private abbrev e3801 : Expr := (Expr.pi e256 e3800)
private abbrev e21515 : Expr := (Expr.lam e21505 e21504)
private abbrev e21513 : Expr := (Expr.lam e21501 e7)
private abbrev e21514 : Expr := (Expr.lam e10753 e21513)
private abbrev e21510 : Expr := (Expr.lam e21496 e7)
private abbrev e21511 : Expr := (Expr.lam e10753 e21510)
private abbrev e21512 : Expr := (Expr.lam e10753 e21511)
private abbrev e3802 : Expr := (Expr.lam e1002 e7)
private abbrev e3803 : Expr := (Expr.lam e7 e3802)
private abbrev e3804 : Expr := (Expr.lam e5 e3803)
private abbrev e3805 : Expr := (Expr.lam e256 e3804)

structure Reads (G : Context) : Prop where
  c43 : G.1.constType 170 1 e575 0

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h15007 (s : Reads G) : Core.Check G.1 G.2 e10753 e256 :=
  baseFull (.check_fvar 0 e256 ⟨by decide, by decide⟩)

private theorem h15266 (s : Reads G) : Core.Check G.1 G.2 e10792 e10753 :=
  baseFull (.check_fvar 1 e10753 ⟨by decide, by decide⟩)

private theorem h43504 (s : Reads G) : Core.Check G.1 G.2 e999 e575 :=
  baseFull (.check_const 170 1 0 [(Level.param 0)] e575 e575 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h43508 (s : Reads G) : Core.Check G.1 G.2 e21494 e21508 :=
  baseFull (.check_app e999 e10753 e575 e256 e22 e256 e21508 (h43504 s) (.inl rfl) (h15007 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10753] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43510 (s : Reads G) : Core.Check G.1 G.2 e21500 e21507 :=
  baseFull (.check_app e21494 e10792 e21508 e10753 e21507 e10753 e21507 (h43508 s) (.inl rfl) (h15266 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10792] rfl e21507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43511 (s : Reads G) : Core.Check G.1 G.2 e21504 e10753 :=
  baseFull (.check_fvar 2 e10753 ⟨by decide, by decide⟩)

private theorem h43513 (s : Reads G) : Core.Check G.1 G.2 e21505 e9 :=
  baseFull (.check_app e21500 e21504 e21507 e10753 e9 e10753 e9 (h43510 s) (.inl rfl) (h43511 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21504] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43515 (s : Reads G) : Core.Check G.1 G.2 e21506 e256 :=
  baseFull (.check_pi e21505 e10753 e10753 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e21509] rfl e10753 0 (by decide)) (h43513 s) (.inl rfl) (h15007 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43516 (s : Reads G) : Core.Check G.1 G.2 e21503 e256 :=
  baseFull (.check_pi e10753 e21502 e21506 e256 e256 2 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e21504] rfl e21502 0 (by decide)) (h15007 s) (.inl rfl) (h43515 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43517 (s : Reads G) : Core.Check G.1 G.2 e21499 e256 :=
  baseFull (.check_pi e10753 e21498 e21503 e256 e256 1 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e21498 0 (by decide)) (h15007 s) (.inl rfl) (h43516 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43518 (s : Reads G) : Core.Check G.1 G.2 e3801 e6648 :=
  baseFull (.check_pi e256 e3800 e21499 e2 e256 0 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e3800 0 (by decide)) (h4270 s) (.inl rfl) (h43517 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43529 (s : Reads G) : Core.Check G.1 G.2 e21515 e21506 :=
  baseFull (.check_lam e21505 e21504 e21504 e10753 e10753 e9 3 Level.zero (by decide) (by exact plugCorrect [e21509] rfl e21504 0 (by decide)) (h43513 s) (.inl rfl) (h43511 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43535 (s : Reads G) : Core.Check G.1 G.2 e21514 e21503 :=
  baseFull (.check_lam e10753 e21513 e21515 e21506 e21502 e256 2 (Level.param 0) (by decide) (by exact plugCorrect [e21504] rfl e21513 0 (by decide)) (h15007 s) (.inl rfl) (h43529 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43544 (s : Reads G) : Core.Check G.1 G.2 e21512 e21499 :=
  baseFull (.check_lam e10753 e21511 e21514 e21503 e21498 e256 1 (Level.param 0) (by decide) (by exact plugCorrect [e10792] rfl e21511 0 (by decide)) (h15007 s) (.inl rfl) (h43535 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43558 (s : Reads G) : Core.Check G.1 G.2 e3805 e3801 :=
  baseFull (.check_lam e256 e3804 e21512 e21499 e3800 e2 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e10753] rfl e3804 0 (by decide)) (h4270 s) (.inl rfl) (h43544 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3801
def declValue : Expr := e3805
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str .anonymous "namedPattern"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.param 0))
    ⟨_,h43518 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h43558 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 133).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 133)) := by decide

end VLean.TermAdmission.NatSourcenamedPattern

namespace VLean.TermAdmission.NatSourceNatmodmatch_1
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
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1244 : Expr := (Expr.app e999 e7)
private abbrev e1245 : Expr := (Expr.app e1244 e5)
private abbrev e1246 : Expr := (Expr.app e1245 e5)
private abbrev e1247 : Expr := (Expr.pi e5 e1246)
private abbrev e1248 : Expr := (Expr.pi e256 e1247)
private abbrev e1000 : Expr := (Expr.app e999 e8)
private abbrev e1001 : Expr := (Expr.app e1000 e7)
private abbrev e1002 : Expr := (Expr.app e1001 e5)
private abbrev e3798 : Expr := (Expr.pi e1002 e45)
private abbrev e3799 : Expr := (Expr.pi e7 e3798)
private abbrev e3800 : Expr := (Expr.pi e5 e3799)
private abbrev e3801 : Expr := (Expr.pi e256 e3800)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e3802 : Expr := (Expr.lam e1002 e7)
private abbrev e3803 : Expr := (Expr.lam e7 e3802)
private abbrev e3804 : Expr := (Expr.lam e5 e3803)
private abbrev e3805 : Expr := (Expr.lam e256 e3804)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1249 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e3006 : Expr := (Expr.app e839 e5)
private abbrev e3007 : Expr := (Expr.app e3006 e5)
private abbrev e8811 : Expr := (Expr.pi e1 e3007)
private abbrev e1250 : Expr := (Expr.app e1249 e1)
private abbrev e8877 : Expr := (Expr.app e5530 e683)
private abbrev e8878 : Expr := (Expr.app e8877 e685)
private abbrev e8879 : Expr := (Expr.app e5534 e683)
private abbrev e8880 : Expr := (Expr.lam e6030 e533)
private abbrev e8881 : Expr := (Expr.app e8880 e685)
private abbrev e8882 : Expr := (Expr.proj 28 0 e685)
private abbrev e8883 : Expr := (Expr.app e554 e683)
private abbrev e8884 : Expr := (Expr.app e551 e683)
private abbrev e8885 : Expr := (Expr.app e8884 e683)
private abbrev e8886 : Expr := (Expr.fvar 4 e1)
private abbrev e9207 : Expr := (Expr.app e37 e5965)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e12067 : Expr := (Expr.fvar 5 e1)
private abbrev e12068 : Expr := (Expr.app e37 e12067)
private abbrev e10755 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))))
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e14094 : Expr := (Expr.app e839 e4972)
private abbrev e21516 : Expr := (Expr.fvar 0 e442)
private abbrev e21517 : Expr := (Expr.app e21516 e686)
private abbrev e21540 : Expr := (Expr.app e21517 e4972)
private abbrev e21518 : Expr := (Expr.app e21517 e5)
private abbrev e21519 : Expr := (Expr.pi e1 e21518)
private abbrev e21551 : Expr := (Expr.app e14094 e9207)
private abbrev e8013 : Expr := (Expr.app e576 e8)
private abbrev e8014 : Expr := (Expr.app e8013 e7)
private abbrev e8015 : Expr := (Expr.app e8014 e5)
private abbrev e21564 : Expr := (Expr.pi e8015 e45)
private abbrev e21565 : Expr := (Expr.pi e7 e21564)
private abbrev e21566 : Expr := (Expr.pi e5 e21565)
private abbrev e21567 : Expr := (Expr.pi e0 e21566)
private abbrev e3810 : Expr := (Expr.const 133 [(Level.succ Level.zero)])
private abbrev e2974 : Expr := (Expr.app e839 e7)
private abbrev e2975 : Expr := (Expr.app e2974 e5)
private abbrev e21568 : Expr := (Expr.pi e2975 e1)
private abbrev e21569 : Expr := (Expr.pi e1 e21568)
private abbrev e21570 : Expr := (Expr.pi e1 e21569)
private abbrev e3811 : Expr := (Expr.app e3810 e1)
private abbrev e14095 : Expr := (Expr.app e14094 e5)
private abbrev e21571 : Expr := (Expr.pi e14095 e1)
private abbrev e21572 : Expr := (Expr.pi e1 e21571)
private abbrev e21543 : Expr := (Expr.app e3811 e4972)
private abbrev e21573 : Expr := (Expr.pi e21551 e1)
private abbrev e21552 : Expr := (Expr.app e21543 e9207)
private abbrev e21558 : Expr := (Expr.fvar 3 e21551)
private abbrev e21559 : Expr := (Expr.app e21552 e21558)
private abbrev e21560 : Expr := (Expr.app e21516 e21559)
private abbrev e21563 : Expr := (Expr.app e21560 e8886)
private abbrev e21561 : Expr := (Expr.app e21560 e5)
private abbrev e21562 : Expr := (Expr.pi e1 e21561)
private abbrev e21553 : Expr := (Expr.app e21552 e7)
private abbrev e21554 : Expr := (Expr.app e21516 e21553)
private abbrev e21555 : Expr := (Expr.app e21554 e5)
private abbrev e21556 : Expr := (Expr.pi e1 e21555)
private abbrev e21557 : Expr := (Expr.pi e21551 e21556)
private abbrev e21542 : Expr := (Expr.app e14094 e445)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e21544 : Expr := (Expr.app e21543 e38)
private abbrev e21545 : Expr := (Expr.app e21544 e7)
private abbrev e21546 : Expr := (Expr.app e21516 e21545)
private abbrev e21547 : Expr := (Expr.app e21546 e5)
private abbrev e21548 : Expr := (Expr.pi e1 e21547)
private abbrev e21549 : Expr := (Expr.pi e21542 e21548)
private abbrev e21550 : Expr := (Expr.pi e1 e21549)
private abbrev e3809 : Expr := (Expr.app e2974 e445)
private abbrev e3812 : Expr := (Expr.app e3811 e45)
private abbrev e3813 : Expr := (Expr.app e3812 e38)
private abbrev e3814 : Expr := (Expr.app e3813 e7)
private abbrev e21520 : Expr := (Expr.app e21516 e3814)
private abbrev e21521 : Expr := (Expr.app e21520 e5)
private abbrev e21522 : Expr := (Expr.pi e1 e21521)
private abbrev e21523 : Expr := (Expr.pi e3809 e21522)
private abbrev e21524 : Expr := (Expr.pi e1 e21523)
private abbrev e21525 : Expr := (Expr.pi e1 e21524)
private abbrev e21532 : Expr := (Expr.app e21516 e4972)
private abbrev e21537 : Expr := (Expr.app e21532 e5965)
private abbrev e21538 : Expr := (Expr.pi e21525 e21537)
private abbrev e21574 : Expr := (Expr.fvar 3 e21525)
private abbrev e21539 : Expr := (Expr.pi e21519 e21538)
private abbrev e21541 : Expr := (Expr.fvar 3 e21519)
private abbrev e21533 : Expr := (Expr.app e21532 e8)
private abbrev e21534 : Expr := (Expr.pi e21525 e21533)
private abbrev e21535 : Expr := (Expr.pi e21519 e21534)
private abbrev e21536 : Expr := (Expr.pi e1 e21535)
private abbrev e21526 : Expr := (Expr.app e21516 e45)
private abbrev e21527 : Expr := (Expr.app e21526 e8)
private abbrev e21528 : Expr := (Expr.pi e21525 e21527)
private abbrev e21529 : Expr := (Expr.pi e21519 e21528)
private abbrev e21530 : Expr := (Expr.pi e1 e21529)
private abbrev e21531 : Expr := (Expr.pi e1 e21530)
private abbrev e11668 : Expr := (Expr.sort (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)))
private abbrev e3806 : Expr := (Expr.app e45 e686)
private abbrev e3807 : Expr := (Expr.app e3806 e5)
private abbrev e3808 : Expr := (Expr.pi e1 e3807)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e3815 : Expr := (Expr.app e147 e3814)
private abbrev e3816 : Expr := (Expr.app e3815 e5)
private abbrev e3817 : Expr := (Expr.pi e1 e3816)
private abbrev e3818 : Expr := (Expr.pi e3809 e3817)
private abbrev e3819 : Expr := (Expr.pi e1 e3818)
private abbrev e3820 : Expr := (Expr.pi e1 e3819)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e3821 : Expr := (Expr.pi e3820 e450)
private abbrev e3822 : Expr := (Expr.pi e3808 e3821)
private abbrev e3823 : Expr := (Expr.pi e1 e3822)
private abbrev e3824 : Expr := (Expr.pi e1 e3823)
private abbrev e3825 : Expr := (Expr.pi e442 e3824)
private abbrev e21613 : Expr := (Expr.app e21516 e6751)
private abbrev e21614 : Expr := (Expr.app e21613 e5965)
private abbrev e21575 : Expr := (Expr.app e21516 e5)
private abbrev e21592 : Expr := (Expr.app e21575 e5965)
private abbrev e21593 : Expr := (Expr.lam e1 e21592)
private abbrev e21615 : Expr := (Expr.app e21593 e339)
private abbrev e21616 : Expr := (Expr.app e21593 e445)
private abbrev e21617 : Expr := (Expr.pi e1 e21616)
private abbrev e21618 : Expr := (Expr.app e21593 e8)
private abbrev e21619 : Expr := (Expr.pi e21617 e21618)
private abbrev e21620 : Expr := (Expr.pi e21615 e21619)
private abbrev e21621 : Expr := (Expr.pi e1 e21620)
private abbrev e21594 : Expr := (Expr.app e475 e21593)
private abbrev e21622 : Expr := (Expr.app e21593 e4972)
private abbrev e21623 : Expr := (Expr.pi e21617 e21622)
private abbrev e21624 : Expr := (Expr.pi e21615 e21623)
private abbrev e21595 : Expr := (Expr.app e21594 e4972)
private abbrev e21625 : Expr := (Expr.app e21517 e5965)
private abbrev e21602 : Expr := (Expr.app e21541 e5965)
private abbrev e21626 : Expr := (Expr.app e21516 e339)
private abbrev e21627 : Expr := (Expr.app e21626 e5965)
private abbrev e21603 : Expr := (Expr.app e21595 e21602)
private abbrev e21606 : Expr := (Expr.fvar 4 e21525)
private abbrev e21633 : Expr := (Expr.app e839 e12068)
private abbrev e21634 : Expr := (Expr.app e21633 e445)
private abbrev e21635 : Expr := (Expr.app e3811 e12068)
private abbrev e21636 : Expr := (Expr.app e21635 e38)
private abbrev e21637 : Expr := (Expr.app e21636 e7)
private abbrev e21638 : Expr := (Expr.app e21516 e21637)
private abbrev e21639 : Expr := (Expr.app e21638 e5)
private abbrev e21640 : Expr := (Expr.pi e1 e21639)
private abbrev e21641 : Expr := (Expr.pi e21634 e21640)
private abbrev e21642 : Expr := (Expr.pi e1 e21641)
private abbrev e21628 : Expr := (Expr.app e21606 e12068)
private abbrev e21643 : Expr := (Expr.app e21633 e12068)
private abbrev e21644 : Expr := (Expr.app e21635 e12068)
private abbrev e21645 : Expr := (Expr.app e21644 e7)
private abbrev e21646 : Expr := (Expr.app e21516 e21645)
private abbrev e21647 : Expr := (Expr.app e21646 e5)
private abbrev e21648 : Expr := (Expr.pi e1 e21647)
private abbrev e21649 : Expr := (Expr.pi e21643 e21648)
private abbrev e21629 : Expr := (Expr.app e21628 e12067)
private abbrev e21630 : Expr := (Expr.app e1250 e12068)
private abbrev e21650 : Expr := (Expr.app e21644 e21630)
private abbrev e21651 : Expr := (Expr.app e21516 e21650)
private abbrev e21652 : Expr := (Expr.app e21651 e5)
private abbrev e21653 : Expr := (Expr.pi e1 e21652)
private abbrev e21631 : Expr := (Expr.app e21629 e21630)
private abbrev e21654 : Expr := (Expr.app e21651 e5965)
private abbrev e21632 : Expr := (Expr.app e21631 e5965)
private abbrev e21655 : Expr := (Expr.app e3811 e445)
private abbrev e21656 : Expr := (Expr.app e21655 e445)
private abbrev e3832 : Expr := (Expr.app e1250 e445)
private abbrev e21657 : Expr := (Expr.app e21656 e3832)
private abbrev e21658 : Expr := (Expr.app e21516 e21657)
private abbrev e21659 : Expr := (Expr.app e21658 e5965)
private abbrev e21660 : Expr := (Expr.pi e1 e21659)
private abbrev e21607 : Expr := (Expr.app e21606 e445)
private abbrev e21608 : Expr := (Expr.app e21607 e5)
private abbrev e21609 : Expr := (Expr.app e21608 e3832)
private abbrev e21610 : Expr := (Expr.app e21609 e5965)
private abbrev e21611 : Expr := (Expr.lam e1 e21610)
private abbrev e6794 : Expr := (Expr.app e37 e6751)
private abbrev e21668 : Expr := (Expr.app e21516 e6794)
private abbrev e21669 : Expr := (Expr.app e21668 e5965)
private abbrev e21667 : Expr := (Expr.app e21593 e6794)
private abbrev e21670 : Expr := (Expr.lam e8015 e7)
private abbrev e21671 : Expr := (Expr.lam e7 e21670)
private abbrev e21672 : Expr := (Expr.lam e5 e21671)
private abbrev e21673 : Expr := (Expr.lam e0 e21672)
private abbrev e21674 : Expr := (Expr.app e21673 e1)
private abbrev e21675 : Expr := (Expr.app e21674 e6794)
private abbrev e21661 : Expr := (Expr.app e3811 e6794)
private abbrev e21676 : Expr := (Expr.app e21675 e6794)
private abbrev e21662 : Expr := (Expr.app e21661 e6794)
private abbrev e21663 : Expr := (Expr.app e1250 e6794)
private abbrev e21677 : Expr := (Expr.app e21676 e21663)
private abbrev e21664 : Expr := (Expr.app e21662 e21663)
private abbrev e21678 : Expr := (Expr.lam e2975 e7)
private abbrev e21679 : Expr := (Expr.lam e1 e21678)
private abbrev e21680 : Expr := (Expr.lam e1 e21679)
private abbrev e21681 : Expr := (Expr.app e21680 e6794)
private abbrev e21682 : Expr := (Expr.app e839 e6794)
private abbrev e21683 : Expr := (Expr.app e21682 e5)
private abbrev e21684 : Expr := (Expr.lam e21683 e7)
private abbrev e21685 : Expr := (Expr.lam e1 e21684)
private abbrev e21686 : Expr := (Expr.app e21685 e6794)
private abbrev e21687 : Expr := (Expr.app e21682 e6794)
private abbrev e21688 : Expr := (Expr.lam e21687 e6794)
private abbrev e21689 : Expr := (Expr.app e21688 e21663)
private abbrev e21665 : Expr := (Expr.app e21516 e21664)
private abbrev e21666 : Expr := (Expr.app e21665 e5965)
private abbrev e21612 : Expr := (Expr.app e21603 e21611)
private abbrev e21690 : Expr := (Expr.pi e21525 e21622)
private abbrev e3830 : Expr := (Expr.app e7 e445)
private abbrev e3831 : Expr := (Expr.app e3830 e5)
private abbrev e3833 : Expr := (Expr.app e3831 e3832)
private abbrev e21597 : Expr := (Expr.app e3833 e5965)
private abbrev e21598 : Expr := (Expr.lam e1 e21597)
private abbrev e21604 : Expr := (Expr.app e21603 e21598)
private abbrev e21605 : Expr := (Expr.lam e21525 e21604)
private abbrev e21691 : Expr := (Expr.pi e21519 e21690)
private abbrev e20728 : Expr := (Expr.app e7 e5965)
private abbrev e21596 : Expr := (Expr.app e21595 e20728)
private abbrev e21599 : Expr := (Expr.app e21596 e21598)
private abbrev e21600 : Expr := (Expr.lam e21525 e21599)
private abbrev e21601 : Expr := (Expr.lam e21519 e21600)
private abbrev e21576 : Expr := (Expr.app e21575 e45)
private abbrev e21577 : Expr := (Expr.lam e1 e21576)
private abbrev e21692 : Expr := (Expr.app e21577 e4972)
private abbrev e21693 : Expr := (Expr.pi e21525 e21692)
private abbrev e21694 : Expr := (Expr.pi e21519 e21693)
private abbrev e21695 : Expr := (Expr.pi e1 e21694)
private abbrev e21578 : Expr := (Expr.app e475 e21577)
private abbrev e21586 : Expr := (Expr.app e21578 e4972)
private abbrev e1781 : Expr := (Expr.app e7 e8)
private abbrev e21587 : Expr := (Expr.app e21586 e1781)
private abbrev e3834 : Expr := (Expr.app e3833 e45)
private abbrev e3835 : Expr := (Expr.lam e1 e3834)
private abbrev e21588 : Expr := (Expr.app e21587 e3835)
private abbrev e21589 : Expr := (Expr.lam e21525 e21588)
private abbrev e21590 : Expr := (Expr.lam e21519 e21589)
private abbrev e21591 : Expr := (Expr.lam e1 e21590)
private abbrev e21696 : Expr := (Expr.app e21577 e45)
private abbrev e21697 : Expr := (Expr.pi e21525 e21696)
private abbrev e21698 : Expr := (Expr.pi e21519 e21697)
private abbrev e21699 : Expr := (Expr.pi e1 e21698)
private abbrev e21700 : Expr := (Expr.pi e1 e21699)
private abbrev e21579 : Expr := (Expr.app e21578 e45)
private abbrev e21580 : Expr := (Expr.app e21579 e1781)
private abbrev e21581 : Expr := (Expr.app e21580 e3835)
private abbrev e21582 : Expr := (Expr.lam e21525 e21581)
private abbrev e21583 : Expr := (Expr.lam e21519 e21582)
private abbrev e21584 : Expr := (Expr.lam e1 e21583)
private abbrev e21585 : Expr := (Expr.lam e1 e21584)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e1776 : Expr := (Expr.app e69 e5)
private abbrev e1777 : Expr := (Expr.app e1776 e45)
private abbrev e3826 : Expr := (Expr.lam e1 e1777)
private abbrev e21701 : Expr := (Expr.app e3826 e45)
private abbrev e21702 : Expr := (Expr.pi e3820 e21701)
private abbrev e21703 : Expr := (Expr.pi e3808 e21702)
private abbrev e21704 : Expr := (Expr.pi e1 e21703)
private abbrev e21705 : Expr := (Expr.pi e1 e21704)
private abbrev e21706 : Expr := (Expr.pi e442 e21705)
private abbrev e3827 : Expr := (Expr.app e475 e3826)
private abbrev e3828 : Expr := (Expr.app e3827 e45)
private abbrev e3829 : Expr := (Expr.app e3828 e1781)
private abbrev e3836 : Expr := (Expr.app e3829 e3835)
private abbrev e3837 : Expr := (Expr.lam e3820 e3836)
private abbrev e3838 : Expr := (Expr.lam e3808 e3837)
private abbrev e3839 : Expr := (Expr.lam e1 e3838)
private abbrev e3840 : Expr := (Expr.lam e1 e3839)
private abbrev e3841 : Expr := (Expr.lam e442 e3840)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c43 : G.1.constType 170 1 e575 0
  c64 : G.1.constType 171 1 e1248 0
  c160 : G.1.constType 133 1 e3801 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v160 : G.1.constValue 133 e3805 0
  plain29 : G.1.natOpClass 1 = 0
  elim29 : G.1.eliminator 1 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain160 : G.1.natOpClass 133 = 0
  elim160 : G.1.eliminator 133 = false
  ofnat : NatWitnessOfNat.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  class7 : G.1.natOpClass 2 = 15

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9461 (s : Reads G) : Core.Check G.1 G.2 e1249 e8810 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9467 (s : Reads G) : Core.Check G.1 G.2 e1250 e8811 :=
  baseFull (.check_app e1249 e1 e8810 e0 e8809 e0 e8811 (h9461 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e684 e8877 :=
  baseFull (.red_app e538 e5530 e683 (h1383 s) ⟨by decide, by decide⟩)

private theorem h9947 (s : Reads G) : Core.Red G.1 G.2 e686 e8878 :=
  baseFull (.red_app e684 e8877 e685 (h9946 s) ⟨by decide, by decide⟩)

private theorem h9948 (s : Reads G) : Core.Red G.1 G.2 e8877 e8879 :=
  baseFull (.red_app e5530 e5534 e683 (h1389 s) ⟨by decide, by decide⟩)

private theorem h9951 (s : Reads G) : Core.Red G.1 G.2 e8879 e8880 :=
  baseFull (.red_beta e1 e5533 e683 e8880 (by exact plugCorrect [e683] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9952 (s : Reads G) : Core.Red G.1 G.2 e8877 e8880 :=
  baseFull (.red_trans e8877 e8879 e8880 (h9948 s) (h9951 s) ⟨by decide, by decide⟩)

private theorem h9953 (s : Reads G) : Core.Red G.1 G.2 e8878 e8881 :=
  baseFull (.red_app e8877 e8880 e685 (h9952 s) ⟨by decide, by decide⟩)

private theorem h9957 (s : Reads G) : Core.Red G.1 G.2 e8881 e8882 :=
  baseFull (.red_beta e6030 e533 e685 e8882 (by exact plugCorrect [e685] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9958 (s : Reads G) : Core.Red G.1 G.2 e8878 e8882 :=
  baseFull (.red_trans e8878 e8881 e8882 (h9953 s) (h9957 s) ⟨by decide, by decide⟩)

private theorem h9959 (s : Reads G) : Core.Red G.1 G.2 e685 e8883 :=
  baseFull (.red_app e555 e554 e683 (h1401 s) ⟨by decide, by decide⟩)

private theorem h9963 (s : Reads G) : Core.Red G.1 G.2 e8883 e8885 :=
  baseFull (.red_beta e1 e553 e683 e8885 (by exact plugCorrect [e683] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9964 (s : Reads G) : Core.Red G.1 G.2 e685 e8885 :=
  baseFull (.red_trans e685 e8883 e8885 (h9959 s) (h9963 s) ⟨by decide, by decide⟩)

private theorem h9968 (s : Reads G) : Core.Red G.1 G.2 e8882 e683 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e685 e8885 e683 (.inr (h9964 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e683,e683],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e683,e683],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h9970 (s : Reads G) : Core.DefEq G.1 G.2 e683 e339 true :=
  baseFull (.defeq_red e683 e339 e339 true true false (h1948 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 1 [] []) s.elim29 s.plain29) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9971 (s : Reads G) : Core.DefEq G.1 G.2 e8882 e339 true :=
  baseFull (.defeq_red e8882 e683 e339 true true true (h9968 s) (fun _ => h9970 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9972 (s : Reads G) : Core.DefEq G.1 G.2 e8878 e339 true :=
  baseFull (.defeq_red e8878 e8882 e339 true true true (h9958 s) (fun _ => h9971 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9973 (s : Reads G) : Core.DefEq G.1 G.2 e686 e339 true :=
  baseFull (.defeq_red e686 e8878 e339 true true true (h9947 s) (fun _ => h9972 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9974 (s : Reads G) : Core.DefEq G.1 G.2 e339 e686 true :=
  baseFull (.defeq_symm e339 e686 true true (h9973 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9990 (s : Reads G) : Core.Check G.1 G.2 e8886 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h10880 (s : Reads G) : Core.Check G.1 G.2 e9207 e1 :=
  baseFull (.check_app e37 e5965 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17511 (s : Reads G) : Core.Check G.1 G.2 e475 e462 :=
  baseFull (.check_const 11 1 0 [(Level.param 0)] e462 e462 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h18410 (s : Reads G) : Core.Check G.1 G.2 e12067 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h18412 (s : Reads G) : Core.Check G.1 G.2 e12068 e1 :=
  baseFull (.check_app e37 e12067 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31005 (s : Reads G) : Core.Check G.1 G.2 e335 e10755 :=
  baseFull (.check_pi e1 e256 e256 e0 e2 0 (Level.succ Level.zero) (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4964] rfl e256 0 (by decide)) (h1 s) (.inl rfl) (h4270 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31006 (s : Reads G) : Core.Check G.1 G.2 e442 e10755 :=
  baseFull (.check_pi e1 e335 e335 e0 e10755 0 (Level.succ Level.zero) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4964] rfl e335 0 (by decide)) (h1 s) (.inl rfl) (h31005 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31187 (s : Reads G) : Core.Check G.1 G.2 e14094 e28 :=
  baseFull (.check_app e839 e4972 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43608 (s : Reads G) : Core.Check G.1 G.2 e21516 e442 :=
  baseFull (.check_fvar 0 e442 ⟨by decide, by decide⟩)

private theorem h43610 (s : Reads G) : Core.Check G.1 G.2 e21517 e335 :=
  baseFull (.check_app e21516 e686 e442 e1 e335 e1 e335 (h43608 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e335 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43611 (s : Reads G) : Core.Check G.1 G.2 e21540 e256 :=
  baseFull (.check_app e21517 e4972 e335 e1 e256 e1 e256 (h43610 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43612 (s : Reads G) : Core.Check G.1 G.2 e21519 e256 :=
  baseFull (.check_pi e1 e21518 e21540 e0 e256 1 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4972] rfl e21518 0 (by decide)) (h1 s) (.inl rfl) (h43611 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43633 (s : Reads G) : Core.Check G.1 G.2 e21551 e9 :=
  baseFull (.check_app e14094 e9207 e28 e1 e9 e1 e9 (h31187 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43650 (s : Reads G) : Core.Check G.1 G.2 e3810 e21567 :=
  baseFull (.check_const 133 1 0 [(Level.succ Level.zero)] e3801 e21567 rfl s.c160 (by lv) ⟨by decide, by decide⟩)

private theorem h43654 (s : Reads G) : Core.Check G.1 G.2 e3811 e21570 :=
  baseFull (.check_app e3810 e1 e21567 e0 e21566 e0 e21570 (h43650 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e21566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43657 (s : Reads G) : Core.Check G.1 G.2 e21543 e21572 :=
  baseFull (.check_app e3811 e4972 e21570 e1 e21569 e1 e21572 (h43654 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e21569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43662 (s : Reads G) : Core.Check G.1 G.2 e21552 e21573 :=
  baseFull (.check_app e21543 e9207 e21572 e1 e21571 e1 e21573 (h43657 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e21571 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43663 (s : Reads G) : Core.Check G.1 G.2 e21558 e21551 :=
  baseFull (.check_fvar 3 e21551 ⟨by decide, by decide⟩)

private theorem h43664 (s : Reads G) : Core.Check G.1 G.2 e21559 e1 :=
  baseFull (.check_app e21552 e21558 e21573 e21551 e1 e21551 e1 (h43662 s) (.inl rfl) (h43663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21558] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43666 (s : Reads G) : Core.Check G.1 G.2 e21560 e335 :=
  baseFull (.check_app e21516 e21559 e442 e1 e335 e1 e335 (h43608 s) (.inl rfl) (h43664 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21559] rfl e335 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43668 (s : Reads G) : Core.Check G.1 G.2 e21563 e256 :=
  baseFull (.check_app e21560 e8886 e335 e1 e256 e1 e256 (h43666 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43669 (s : Reads G) : Core.Check G.1 G.2 e21562 e256 :=
  baseFull (.check_pi e1 e21561 e21563 e0 e256 4 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e8886] rfl e21561 0 (by decide)) (h1 s) (.inl rfl) (h43668 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43670 (s : Reads G) : Core.Check G.1 G.2 e21557 e256 :=
  baseFull (.check_pi e21551 e21556 e21562 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e21558] rfl e21556 0 (by decide)) (h43633 s) (.inl rfl) (h43669 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43671 (s : Reads G) : Core.Check G.1 G.2 e21550 e256 :=
  baseFull (.check_pi e1 e21549 e21557 e0 e256 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e5965] rfl e21549 0 (by decide)) (h1 s) (.inl rfl) (h43670 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43672 (s : Reads G) : Core.Check G.1 G.2 e21525 e256 :=
  baseFull (.check_pi e1 e21524 e21550 e0 e256 1 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4972] rfl e21524 0 (by decide)) (h1 s) (.inl rfl) (h43671 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43674 (s : Reads G) : Core.Check G.1 G.2 e21532 e335 :=
  baseFull (.check_app e21516 e4972 e442 e1 e335 e1 e335 (h43608 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e335 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43675 (s : Reads G) : Core.Check G.1 G.2 e21537 e256 :=
  baseFull (.check_app e21532 e5965 e335 e1 e256 e1 e256 (h43674 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43676 (s : Reads G) : Core.Check G.1 G.2 e21538 e256 :=
  baseFull (.check_pi e21525 e21537 e21537 e256 e256 3 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e21574] rfl e21537 0 (by decide)) (h43672 s) (.inl rfl) (h43675 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43677 (s : Reads G) : Core.Check G.1 G.2 e21539 e256 :=
  baseFull (.check_pi e21519 e21538 e21538 e256 e256 3 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e21541] rfl e21538 0 (by decide)) (h43612 s) (.inl rfl) (h43676 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43678 (s : Reads G) : Core.Check G.1 G.2 e21536 e256 :=
  baseFull (.check_pi e1 e21535 e21539 e0 e256 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e5965] rfl e21535 0 (by decide)) (h1 s) (.inl rfl) (h43677 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43679 (s : Reads G) : Core.Check G.1 G.2 e21531 e256 :=
  baseFull (.check_pi e1 e21530 e21536 e0 e256 1 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4972] rfl e21530 0 (by decide)) (h1 s) (.inl rfl) (h43678 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43680 (s : Reads G) : Core.Check G.1 G.2 e3825 e11668 :=
  baseFull (.check_pi e442 e3824 e21531 e10755 e256 0 (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (by decide) (by exact plugCorrect [e21516] rfl e3824 0 (by decide)) (h31006 s) (.inl rfl) (h43679 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43750 (s : Reads G) : Core.Check G.1 G.2 e21613 e335 :=
  baseFull (.check_app e21516 e6751 e442 e1 e335 e1 e335 (h43608 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e335 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43751 (s : Reads G) : Core.Check G.1 G.2 e21614 e256 :=
  baseFull (.check_app e21613 e5965 e335 e1 e256 e1 e256 (h43750 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43753 (s : Reads G) : Core.Check G.1 G.2 e21593 e335 :=
  baseFull (.check_lam e1 e21592 e21614 e256 e256 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e21592 0 (by decide)) (h1 s) (.inl rfl) (h43751 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43769 (s : Reads G) : Core.Check G.1 G.2 e21594 e21621 :=
  baseFull (.check_app e475 e21593 e462 e335 e461 e335 e21621 (h17511 s) (.inl rfl) (h43753 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21593] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43776 (s : Reads G) : Core.Check G.1 G.2 e21595 e21624 :=
  baseFull (.check_app e21594 e4972 e21621 e1 e21620 e1 e21624 (h43769 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e21620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43777 (s : Reads G) : Core.Check G.1 G.2 e21541 e21519 :=
  baseFull (.check_fvar 3 e21519 ⟨by decide, by decide⟩)

private theorem h43780 (s : Reads G) : Core.Check G.1 G.2 e21602 e21625 :=
  baseFull (.check_app e21541 e5965 e21519 e1 e21518 e1 e21625 (h43777 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e21518 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43784 (s : Reads G) : Core.Red G.1 G.2 e21615 e21627 :=
  baseFull (.red_beta e1 e21592 e339 e21627 (by exact plugCorrect [e339] rfl e21592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43790 (s : Reads G) : Core.DefEq G.1 G.2 e21626 e21517 true :=
  baseFull (.defeq_app e21516 e339 e21516 e686 true true (fun h => (h rfl).elim) (fun _ => h9974 s) (.shape_other _ e21516 [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e21516 [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h43795 (s : Reads G) : Core.DefEq G.1 G.2 e21627 e21625 true :=
  baseFull (.defeq_app e21626 e5965 e21517 e5965 true true (fun _ => h43790 s) (fun h => (h rfl).elim) (.shape_other _ e21516 [e339,e5965] (Spine.spine_app _ e5965 _ [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e21516 [e686,e5965] (Spine.spine_app _ e5965 _ [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h43796 (s : Reads G) : Core.DefEq G.1 G.2 e21615 e21625 true :=
  baseFull (.defeq_red e21615 e21627 e21625 true true true (h43784 s) (fun _ => h43795 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h43797 (s : Reads G) : Core.DefEq G.1 G.2 e21625 e21615 true :=
  baseFull (.defeq_symm e21625 e21615 true true (h43796 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h43799 (s : Reads G) : Core.Check G.1 G.2 e21603 e21623 :=
  baseFull (.check_app e21595 e21602 e21624 e21615 e21623 e21625 e21623 (h43776 s) (.inl rfl) (h43780 s) (fun _ => h43797 s) (by exact plugCorrect [e21602] rfl e21623 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43808 (s : Reads G) : Core.Check G.1 G.2 e21606 e21525 :=
  baseFull (.check_fvar 4 e21525 ⟨by decide, by decide⟩)

private theorem h43828 (s : Reads G) : Core.Check G.1 G.2 e21628 e21642 :=
  baseFull (.check_app e21606 e12068 e21525 e1 e21524 e1 e21642 (h43808 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e21524 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43841 (s : Reads G) : Core.Check G.1 G.2 e21629 e21649 :=
  baseFull (.check_app e21628 e12067 e21642 e1 e21641 e1 e21649 (h43828 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e21641 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43845 (s : Reads G) : Core.Check G.1 G.2 e21630 e21643 :=
  baseFull (.check_app e1250 e12068 e8811 e1 e3007 e1 e21643 (h9467 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e3007 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43856 (s : Reads G) : Core.Check G.1 G.2 e21631 e21653 :=
  baseFull (.check_app e21629 e21630 e21649 e21643 e21648 e21643 e21653 (h43841 s) (.inl rfl) (h43845 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21630] rfl e21648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43859 (s : Reads G) : Core.Check G.1 G.2 e21632 e21654 :=
  baseFull (.check_app e21631 e5965 e21653 e1 e21652 e1 e21654 (h43856 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e21652 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43870 (s : Reads G) : Core.Check G.1 G.2 e21611 e21660 :=
  baseFull (.check_lam e1 e21610 e21632 e21654 e21659 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e21610 0 (by decide)) (h1 s) (.inl rfl) (h43859 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43884 (s : Reads G) : Core.Red G.1 G.2 e21667 e21669 :=
  baseFull (.red_beta e1 e21592 e6794 e21669 (by exact plugCorrect [e6794] rfl e21592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43889 (s : Reads G) : Core.Red G.1 G.2 e3810 e21673 :=
  baseFull (.red_delta 133 1 0 [(Level.succ Level.zero)] e3805 e3801 e21673 rfl s.plain160 s.elim160 s.v160 s.c160 (by lv) ⟨by decide, by decide⟩)

private theorem h43890 (s : Reads G) : Core.Red G.1 G.2 e3811 e21674 :=
  baseFull (.red_app e3810 e21673 e1 (h43889 s) ⟨by decide, by decide⟩)

private theorem h43891 (s : Reads G) : Core.Red G.1 G.2 e21661 e21675 :=
  baseFull (.red_app e3811 e21674 e6794 (h43890 s) ⟨by decide, by decide⟩)

private theorem h43892 (s : Reads G) : Core.Red G.1 G.2 e21662 e21676 :=
  baseFull (.red_app e21661 e21675 e6794 (h43891 s) ⟨by decide, by decide⟩)

private theorem h43893 (s : Reads G) : Core.Red G.1 G.2 e21664 e21677 :=
  baseFull (.red_app e21662 e21676 e21663 (h43892 s) ⟨by decide, by decide⟩)

private theorem h43897 (s : Reads G) : Core.Red G.1 G.2 e21674 e21680 :=
  baseFull (.red_beta e0 e21672 e1 e21680 (by exact plugCorrect [e1] rfl e21672 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43898 (s : Reads G) : Core.Red G.1 G.2 e21675 e21681 :=
  baseFull (.red_app e21674 e21680 e6794 (h43897 s) ⟨by decide, by decide⟩)

private theorem h43905 (s : Reads G) : Core.Red G.1 G.2 e21681 e21685 :=
  baseFull (.red_beta e1 e21679 e6794 e21685 (by exact plugCorrect [e6794] rfl e21679 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43906 (s : Reads G) : Core.Red G.1 G.2 e21675 e21685 :=
  baseFull (.red_trans e21675 e21681 e21685 (h43898 s) (h43905 s) ⟨by decide, by decide⟩)

private theorem h43907 (s : Reads G) : Core.Red G.1 G.2 e21676 e21686 :=
  baseFull (.red_app e21675 e21685 e6794 (h43906 s) ⟨by decide, by decide⟩)

private theorem h43911 (s : Reads G) : Core.Red G.1 G.2 e21686 e21688 :=
  baseFull (.red_beta e1 e21684 e6794 e21688 (by exact plugCorrect [e6794] rfl e21684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43912 (s : Reads G) : Core.Red G.1 G.2 e21676 e21688 :=
  baseFull (.red_trans e21676 e21686 e21688 (h43907 s) (h43911 s) ⟨by decide, by decide⟩)

private theorem h43913 (s : Reads G) : Core.Red G.1 G.2 e21677 e21689 :=
  baseFull (.red_app e21676 e21688 e21663 (h43912 s) ⟨by decide, by decide⟩)

private theorem h43915 (s : Reads G) : Core.Red G.1 G.2 e21689 e6794 :=
  baseFull (.red_beta e21687 e6794 e21663 e6794 (by exact plugCorrect [e21663] rfl e6794 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43916 (s : Reads G) : Core.Red G.1 G.2 e21677 e6794 :=
  baseFull (.red_trans e21677 e21689 e6794 (h43913 s) (h43915 s) ⟨by decide, by decide⟩)

private theorem h43917 (s : Reads G) : Core.DefEq G.1 G.2 e21677 e6794 false :=
  baseFull (.defeq_red_ev e21677 e6794 e6794 e6794 e6794 e6794 e6794 e6794 Level.zero false false false false (h43916 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class7,positiveLiteral,Expr.fvb]⟩) (by simp [primitiveClass,s.class7]) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inl rfl⟩)

private theorem h43918 (s : Reads G) : Core.DefEq G.1 G.2 e21664 e6794 false :=
  baseFull (.defeq_red e21664 e21677 e6794 false false true (h43893 s) (fun _ => h43917 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43919 (s : Reads G) : Core.DefEq G.1 G.2 e6794 e21664 false :=
  baseFull (.defeq_symm e6794 e21664 false false (h43918 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43924 (s : Reads G) : Core.DefEq G.1 G.2 e21668 e21665 false :=
  baseFull (.defeq_app e21516 e6794 e21516 e21664 false false (fun h => (h rfl).elim) (fun _ => h43919 s) (.shape_other _ e21516 [e6794] (Spine.spine_app _ e6794 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e21516 [e21664] (Spine.spine_app _ e21664 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inl rfl⟩)

private theorem h43929 (s : Reads G) : Core.DefEq G.1 G.2 e21669 e21666 false :=
  baseFull (.defeq_app e21668 e5965 e21665 e5965 false false (fun _ => h43924 s) (fun h => (h rfl).elim) (.shape_other _ e21516 [e6794,e5965] (Spine.spine_app _ e5965 _ [e6794] (Spine.spine_app _ e6794 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e21516 [e21664,e5965] (Spine.spine_app _ e5965 _ [e21664] (Spine.spine_app _ e21664 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inl rfl⟩)

private theorem h43930 (s : Reads G) : Core.DefEq G.1 G.2 e21667 e21666 false :=
  baseFull (.defeq_red e21667 e21669 e21666 false false true (h43884 s) (fun _ => h43929 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43931 (s : Reads G) : Core.DefEq G.1 G.2 e21666 e21667 false :=
  baseFull (.defeq_symm e21666 e21667 false false (h43930 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43932 (s : Reads G) : Core.DefEq G.1 G.2 e21660 e21617 false :=
  baseFull (.defeq_pi e1 e1 e21659 e21616 e21666 e21667 3 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6751] rfl e21659 0 (by decide)) (by exact plugCorrect [e6751] rfl e21616 0 (by decide)) (fun _ => h43931 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h43934 (s : Reads G) : Core.Check G.1 G.2 e21612 e21622 :=
  baseFull (.check_app_open e21603 e21611 e21623 e21617 e21622 e21660 e21622 (h43799 s) (.inl rfl) (h43870 s) (fun _ => h43932 s) trivial (by exact plugCorrect [e21611] rfl e21622 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43936 (s : Reads G) : Core.Check G.1 G.2 e21605 e21690 :=
  baseFull (.check_lam e21525 e21604 e21612 e21622 e21622 e256 4 (Level.param 0) (by decide) (by exact plugCorrect [e21606] rfl e21604 0 (by decide)) (h43672 s) (.inl rfl) (h43934 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43938 (s : Reads G) : Core.Check G.1 G.2 e21601 e21691 :=
  baseFull (.check_lam e21519 e21600 e21605 e21690 e21690 e256 3 (Level.param 0) (by decide) (by exact plugCorrect [e21541] rfl e21600 0 (by decide)) (h43612 s) (.inl rfl) (h43936 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43948 (s : Reads G) : Core.Check G.1 G.2 e21591 e21695 :=
  baseFull (.check_lam e1 e21590 e21601 e21691 e21694 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e21590 0 (by decide)) (h1 s) (.inl rfl) (h43938 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43956 (s : Reads G) : Core.Check G.1 G.2 e21585 e21700 :=
  baseFull (.check_lam e1 e21584 e21591 e21695 e21699 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e21584 0 (by decide)) (h1 s) (.inl rfl) (h43948 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43991 (s : Reads G) : Core.Check G.1 G.2 e3841 e21706 :=
  baseFull (.check_lam e442 e3840 e21585 e21700 e21705 e10755 0 (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e21516] rfl e3840 0 (by decide)) (h31006 s) (.inl rfl) (h43956 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44010 (s : Reads G) : Core.Red G.1 G.2 e21622 e21537 :=
  baseFull (.red_beta e1 e21592 e4972 e21537 (by exact plugCorrect [e4972] rfl e21592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44014 (s : Reads G) : Core.DefEq G.1 G.2 e21622 e21537 true :=
  baseFull (.defeq_red e21622 e21537 e21537 true true false (h44010 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e21516 [e4972,e5965] (Spine.spine_app _ e5965 _ [e4972] (Spine.spine_app _ e4972 _ [] (Spine.spine_head e21516 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h44015 (s : Reads G) : Core.DefEq G.1 G.2 e21690 e21538 true :=
  baseFull (.defeq_pi e21525 e21525 e21622 e21537 e21622 e21537 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e21574] rfl e21622 0 (by decide)) (by exact plugCorrect [e21574] rfl e21537 0 (by decide)) (fun _ => h44014 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44016 (s : Reads G) : Core.DefEq G.1 G.2 e21691 e21539 true :=
  baseFull (.defeq_pi e21519 e21519 e21690 e21538 e21690 e21538 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e21541] rfl e21690 0 (by decide)) (by exact plugCorrect [e21541] rfl e21538 0 (by decide)) (fun _ => h44015 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44017 (s : Reads G) : Core.DefEq G.1 G.2 e21695 e21536 true :=
  baseFull (.defeq_pi e1 e1 e21694 e21535 e21691 e21539 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e21694 0 (by decide)) (by exact plugCorrect [e5965] rfl e21535 0 (by decide)) (fun _ => h44016 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44018 (s : Reads G) : Core.DefEq G.1 G.2 e21700 e21531 true :=
  baseFull (.defeq_pi e1 e1 e21699 e21530 e21695 e21536 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e21699 0 (by decide)) (by exact plugCorrect [e4972] rfl e21530 0 (by decide)) (fun _ => h44017 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44019 (s : Reads G) : Core.DefEq G.1 G.2 e21706 e3825 true :=
  baseFull (.defeq_pi e442 e442 e21705 e3824 e21700 e21531 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e21516] rfl e21705 0 (by decide)) (by exact plugCorrect [e21516] rfl e3824 0 (by decide)) (fun _ => h44018 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3825
def declValue : Expr := e3841
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mod") "match_1"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0))
    ⟨_,h43680 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h43991 s,.inr (relax (h44019 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 133 => (ConLeche.Name.str .anonymous "namedPattern")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 137).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 137)) := by decide

end VLean.TermAdmission.NatSourceNatmodmatch_1

namespace VLean.TermAdmission.NatSourceNatmod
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1869 : Expr := (Expr.app e1868 e35)
private abbrev e1870 : Expr := (Expr.pi e1 e1869)
private abbrev e1871 : Expr := (Expr.pi e1 e1870)
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e3806 : Expr := (Expr.app e45 e686)
private abbrev e3807 : Expr := (Expr.app e3806 e5)
private abbrev e3808 : Expr := (Expr.pi e1 e3807)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e2974 : Expr := (Expr.app e839 e7)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e3809 : Expr := (Expr.app e2974 e445)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e3810 : Expr := (Expr.const 133 [(Level.succ Level.zero)])
private abbrev e3811 : Expr := (Expr.app e3810 e1)
private abbrev e3812 : Expr := (Expr.app e3811 e45)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e3813 : Expr := (Expr.app e3812 e38)
private abbrev e3814 : Expr := (Expr.app e3813 e7)
private abbrev e3815 : Expr := (Expr.app e147 e3814)
private abbrev e3816 : Expr := (Expr.app e3815 e5)
private abbrev e3817 : Expr := (Expr.pi e1 e3816)
private abbrev e3818 : Expr := (Expr.pi e3809 e3817)
private abbrev e3819 : Expr := (Expr.pi e1 e3818)
private abbrev e3820 : Expr := (Expr.pi e1 e3819)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e3821 : Expr := (Expr.pi e3820 e450)
private abbrev e3822 : Expr := (Expr.pi e3808 e3821)
private abbrev e3823 : Expr := (Expr.pi e1 e3822)
private abbrev e3824 : Expr := (Expr.pi e1 e3823)
private abbrev e3825 : Expr := (Expr.pi e442 e3824)
private abbrev e3660 : Expr := (Expr.app e1868 e5)
private abbrev e3842 : Expr := (Expr.pi e45 e50)
private abbrev e3843 : Expr := (Expr.pi e8 e3842)
private abbrev e3844 : Expr := (Expr.pi e3660 e3843)
private abbrev e3845 : Expr := (Expr.pi e9 e3844)
private abbrev e3846 : Expr := (Expr.pi e256 e3845)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e1915 : Expr := (Expr.const 177 [])
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e1972 : Expr := (Expr.lam e1 e1)
private abbrev e11624 : Expr := (Expr.app e1972 e4964)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e15982 : Expr := (Expr.app e12559 e4964)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e21869 : Expr := (Expr.pi e5627 e3824)
private abbrev e3899 : Expr := (Expr.const 137 [(Level.succ Level.zero)])
private abbrev e3900 : Expr := (Expr.lam e1 e1972)
private abbrev e21870 : Expr := (Expr.app e3900 e686)
private abbrev e21871 : Expr := (Expr.app e21870 e5)
private abbrev e21872 : Expr := (Expr.pi e1 e21871)
private abbrev e21873 : Expr := (Expr.app e3900 e3814)
private abbrev e21874 : Expr := (Expr.app e21873 e5)
private abbrev e21875 : Expr := (Expr.pi e1 e21874)
private abbrev e21876 : Expr := (Expr.pi e3809 e21875)
private abbrev e21877 : Expr := (Expr.pi e1 e21876)
private abbrev e21878 : Expr := (Expr.pi e1 e21877)
private abbrev e21879 : Expr := (Expr.app e3900 e45)
private abbrev e21880 : Expr := (Expr.app e21879 e8)
private abbrev e21881 : Expr := (Expr.pi e21878 e21880)
private abbrev e21882 : Expr := (Expr.pi e21872 e21881)
private abbrev e21883 : Expr := (Expr.pi e1 e21882)
private abbrev e21884 : Expr := (Expr.pi e1 e21883)
private abbrev e3901 : Expr := (Expr.app e3899 e3900)
private abbrev e21885 : Expr := (Expr.app e3900 e4964)
private abbrev e21886 : Expr := (Expr.app e21885 e8)
private abbrev e21887 : Expr := (Expr.pi e21878 e21886)
private abbrev e21888 : Expr := (Expr.pi e21872 e21887)
private abbrev e21889 : Expr := (Expr.pi e1 e21888)
private abbrev e21861 : Expr := (Expr.app e3901 e4964)
private abbrev e21890 : Expr := (Expr.app e21885 e4972)
private abbrev e21891 : Expr := (Expr.pi e21878 e21890)
private abbrev e21892 : Expr := (Expr.pi e21872 e21891)
private abbrev e21866 : Expr := (Expr.app e21861 e4972)
private abbrev e3904 : Expr := (Expr.lam e1 e686)
private abbrev e21893 : Expr := (Expr.app e21870 e4964)
private abbrev e21867 : Expr := (Expr.app e21866 e3904)
private abbrev e7733 : Expr := (Expr.app e839 e4964)
private abbrev e21905 : Expr := (Expr.app e7733 e4974)
private abbrev e21915 : Expr := (Expr.pi e0 e3845)
private abbrev e3906 : Expr := (Expr.const 132 [(Level.succ Level.zero)])
private abbrev e21916 : Expr := (Expr.pi e3660 e334)
private abbrev e21917 : Expr := (Expr.pi e9 e21916)
private abbrev e3907 : Expr := (Expr.app e3906 e1)
private abbrev e21918 : Expr := (Expr.app e1868 e15982)
private abbrev e21919 : Expr := (Expr.pi e21918 e334)
private abbrev e21908 : Expr := (Expr.app e3907 e15982)
private abbrev e12565 : Expr := (Expr.app e12559 e5)
private abbrev e21920 : Expr := (Expr.app e1868 e12565)
private abbrev e21921 : Expr := (Expr.pi e1 e21920)
private abbrev e21909 : Expr := (Expr.app e1915 e4972)
private abbrev e21910 : Expr := (Expr.app e21909 e4964)
private abbrev e21911 : Expr := (Expr.app e21908 e21910)
private abbrev e3913 : Expr := (Expr.const 136 [])
private abbrev e21898 : Expr := (Expr.app e3913 e4964)
private abbrev e21912 : Expr := (Expr.app e21898 e4972)
private abbrev e21913 : Expr := (Expr.app e21911 e21912)
private abbrev e21914 : Expr := (Expr.app e21913 e4964)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e15963 : Expr := (Expr.app e2839 e4964)
private abbrev e21895 : Expr := (Expr.app e3907 e15963)
private abbrev e3910 : Expr := (Expr.app e1915 e5)
private abbrev e21896 : Expr := (Expr.app e3910 e4964)
private abbrev e21897 : Expr := (Expr.app e21895 e21896)
private abbrev e21899 : Expr := (Expr.app e21898 e5)
private abbrev e21900 : Expr := (Expr.app e21897 e21899)
private abbrev e21901 : Expr := (Expr.app e21900 e4964)
private abbrev e21902 : Expr := (Expr.lam e1 e21901)
private abbrev e21922 : Expr := (Expr.pi e21905 e36)
private abbrev e21906 : Expr := (Expr.lam e21905 e21902)
private abbrev e21907 : Expr := (Expr.fvar 2 e21905)
private abbrev e21894 : Expr := (Expr.app e7733 e445)
private abbrev e21923 : Expr := (Expr.pi e21894 e36)
private abbrev e21924 : Expr := (Expr.pi e1 e21923)
private abbrev e21903 : Expr := (Expr.lam e21894 e21902)
private abbrev e21904 : Expr := (Expr.lam e1 e21903)
private abbrev e21925 : Expr := (Expr.pi e3809 e36)
private abbrev e21926 : Expr := (Expr.pi e1 e21925)
private abbrev e21927 : Expr := (Expr.pi e1 e21926)
private abbrev e3908 : Expr := (Expr.app e2839 e45)
private abbrev e3909 : Expr := (Expr.app e3907 e3908)
private abbrev e3911 : Expr := (Expr.app e3910 e45)
private abbrev e3912 : Expr := (Expr.app e3909 e3911)
private abbrev e3914 : Expr := (Expr.app e3913 e45)
private abbrev e3915 : Expr := (Expr.app e3914 e5)
private abbrev e3916 : Expr := (Expr.app e3912 e3915)
private abbrev e3917 : Expr := (Expr.app e3916 e45)
private abbrev e3918 : Expr := (Expr.lam e1 e3917)
private abbrev e3919 : Expr := (Expr.lam e3809 e3918)
private abbrev e3920 : Expr := (Expr.lam e1 e3919)
private abbrev e3921 : Expr := (Expr.lam e1 e3920)
private abbrev e21928 : Expr := (Expr.app e3811 e4964)
private abbrev e21936 : Expr := (Expr.app e21928 e4974)
private abbrev e21942 : Expr := (Expr.app e21936 e21907)
private abbrev e21943 : Expr := (Expr.app e3900 e21942)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e12031 : Expr := (Expr.app e1972 e6751)
private abbrev e21946 : Expr := (Expr.app e21943 e6751)
private abbrev e21944 : Expr := (Expr.app e21943 e5)
private abbrev e21945 : Expr := (Expr.pi e1 e21944)
private abbrev e21937 : Expr := (Expr.app e21936 e7)
private abbrev e21938 : Expr := (Expr.app e3900 e21937)
private abbrev e21939 : Expr := (Expr.app e21938 e5)
private abbrev e21940 : Expr := (Expr.pi e1 e21939)
private abbrev e21941 : Expr := (Expr.pi e21905 e21940)
private abbrev e21929 : Expr := (Expr.app e21928 e38)
private abbrev e21930 : Expr := (Expr.app e21929 e7)
private abbrev e21931 : Expr := (Expr.app e3900 e21930)
private abbrev e21932 : Expr := (Expr.app e21931 e5)
private abbrev e21933 : Expr := (Expr.pi e1 e21932)
private abbrev e21934 : Expr := (Expr.pi e21894 e21933)
private abbrev e21935 : Expr := (Expr.pi e1 e21934)
private abbrev e21868 : Expr := (Expr.app e21867 e3921)
private abbrev e21947 : Expr := (Expr.app e21885 e5)
private abbrev e21948 : Expr := (Expr.pi e1 e21947)
private abbrev e21862 : Expr := (Expr.app e21861 e5)
private abbrev e21863 : Expr := (Expr.app e21862 e3904)
private abbrev e21864 : Expr := (Expr.app e21863 e3921)
private abbrev e21865 : Expr := (Expr.lam e1 e21864)
private abbrev e21949 : Expr := (Expr.app e3900 e7)
private abbrev e21950 : Expr := (Expr.app e21949 e5)
private abbrev e21951 : Expr := (Expr.pi e1 e21950)
private abbrev e21952 : Expr := (Expr.pi e1 e21951)
private abbrev e3902 : Expr := (Expr.app e3901 e7)
private abbrev e3903 : Expr := (Expr.app e3902 e5)
private abbrev e3905 : Expr := (Expr.app e3903 e3904)
private abbrev e3922 : Expr := (Expr.app e3905 e3921)
private abbrev e3923 : Expr := (Expr.lam e1 e3922)
private abbrev e3924 : Expr := (Expr.lam e1 e3923)
private abbrev e21953 : Expr := (Expr.app e1972 e4972)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c43 : G.1.constType 170 1 e575 0
  c92 : G.1.constType 177 0 e1871 0
  c161 : G.1.constType 137 1 e3825 0
  c162 : G.1.constType 132 1 e3846 0
  c165 : G.1.constType 136 0 e334 0
  plain1 : G.1.natOpClass 0 = 0
  elim1 : G.1.eliminator 0 = false
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16718 (s : Reads G) : Core.Check G.1 G.2 e1915 e1871 :=
  baseFull (.check_const 177 0 0 [] e1871 e1871 rfl s.c92 (by lv) ⟨by decide, by decide⟩)

private theorem h17193 (s : Reads G) : Core.Check G.1 G.2 e36 e0 :=
  baseFull (.check_pi e1 e1 e1 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) (h1 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17204 (s : Reads G) : Core.Check G.1 G.2 e1972 e5415 :=
  baseFull (.check_lam e1 e1 e1 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) (h1 s) (.inl rfl) (h1 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17248 (s : Reads G) : Core.Red G.1 G.2 e11624 e1 :=
  baseFull (.red_beta e1 e1 e4964 e1 (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29435 (s : Reads G) : Core.Check G.1 G.2 e15982 e9 :=
  baseFull (.check_app e12559 e4964 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43232 (s : Reads G) : Core.Check G.1 G.2 e334 e0 :=
  baseFull (.check_pi e1 e36 e36 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) (h1 s) (.inl rfl) (h17193 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h44335 (s : Reads G) : Core.Check G.1 G.2 e3899 e21869 :=
  baseFull (.check_const 137 1 0 [(Level.succ Level.zero)] e3825 e21869 rfl s.c161 (by lv) ⟨by decide, by decide⟩)

private theorem h44337 (s : Reads G) : Core.Check G.1 G.2 e3900 e5627 :=
  baseFull (.check_lam e1 e1972 e1972 e5415 e5415 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1972 0 (by decide)) (h1 s) (.inl rfl) (h17204 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44370 (s : Reads G) : Core.Check G.1 G.2 e3901 e21884 :=
  baseFull (.check_app e3899 e3900 e21869 e5627 e3824 e5627 e21884 (h44335 s) (.inl rfl) (h44337 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3900] rfl e3824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44379 (s : Reads G) : Core.Check G.1 G.2 e21861 e21889 :=
  baseFull (.check_app e3901 e4964 e21884 e1 e21883 e1 e21889 (h44370 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e21883 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44386 (s : Reads G) : Core.Check G.1 G.2 e21866 e21892 :=
  baseFull (.check_app e21861 e4972 e21889 e1 e21888 e1 e21892 (h44379 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e21888 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44387 (s : Reads G) : Core.Check G.1 G.2 e3904 e36 :=
  baseFull (.check_lam e1 e686 e686 e1 e1 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e686 0 (by decide)) (h1 s) (.inl rfl) (h2685 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44391 (s : Reads G) : Core.Red G.1 G.2 e21870 e1972 :=
  baseFull (.red_beta e1 e1972 e686 e1972 (by exact plugCorrect [e686] rfl e1972 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44392 (s : Reads G) : Core.Red G.1 G.2 e21893 e11624 :=
  baseFull (.red_app e21870 e1972 e4964 (h44391 s) ⟨by decide, by decide⟩)

private theorem h44393 (s : Reads G) : Core.Red G.1 G.2 e21893 e1 :=
  baseFull (.red_trans e21893 e11624 e1 (h44392 s) (h17248 s) ⟨by decide, by decide⟩)

private theorem h44394 (s : Reads G) : Core.DefEq G.1 G.2 e21893 e1 true :=
  baseFull (.defeq_red e21893 e1 e1 true true false (h44393 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 0 [] []) s.elim1 s.plain1) ⟨by decide, by decide,.inr rfl⟩)

private theorem h44395 (s : Reads G) : Core.DefEq G.1 G.2 e1 e21893 true :=
  baseFull (.defeq_symm e1 e21893 true true (h44394 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h44396 (s : Reads G) : Core.DefEq G.1 G.2 e36 e21872 true :=
  baseFull (.defeq_pi e1 e1 e1 e21871 e1 e21893 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) (by exact plugCorrect [e4964] rfl e21871 0 (by decide)) (fun _ => h44395 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44398 (s : Reads G) : Core.Check G.1 G.2 e21867 e21891 :=
  baseFull (.check_app e21866 e3904 e21892 e21872 e21891 e36 e21891 (h44386 s) (.inl rfl) (h44387 s) (fun _ => h44396 s) (by exact plugCorrect [e3904] rfl e21891 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44419 (s : Reads G) : Core.Check G.1 G.2 e7733 e28 :=
  baseFull (.check_app e839 e4964 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44420 (s : Reads G) : Core.Check G.1 G.2 e21905 e9 :=
  baseFull (.check_app e7733 e4974 e28 e1 e9 e1 e9 (h44419 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44434 (s : Reads G) : Core.Check G.1 G.2 e3906 e21915 :=
  baseFull (.check_const 132 1 0 [(Level.succ Level.zero)] e3846 e21915 rfl s.c162 (by lv) ⟨by decide, by decide⟩)

private theorem h44439 (s : Reads G) : Core.Check G.1 G.2 e3907 e21917 :=
  baseFull (.check_app e3906 e1 e21915 e0 e3845 e0 e21917 (h44434 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e3845 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44444 (s : Reads G) : Core.Check G.1 G.2 e21908 e21919 :=
  baseFull (.check_app e3907 e15982 e21917 e9 e21916 e9 e21919 (h44439 s) (.inl rfl) (h29435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15982] rfl e21916 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44448 (s : Reads G) : Core.Check G.1 G.2 e21909 e21921 :=
  baseFull (.check_app e1915 e4972 e1871 e1 e1870 e1 e21921 (h16718 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44453 (s : Reads G) : Core.Check G.1 G.2 e21910 e21918 :=
  baseFull (.check_app e21909 e4964 e21921 e1 e21920 e1 e21918 (h44448 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e21920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44455 (s : Reads G) : Core.Check G.1 G.2 e21911 e334 :=
  baseFull (.check_app e21908 e21910 e21919 e21918 e334 e21918 e334 (h44444 s) (.inl rfl) (h44453 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21910] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44456 (s : Reads G) : Core.Check G.1 G.2 e3913 e334 :=
  baseFull (.check_const 136 0 0 [] e334 e334 rfl s.c165 (by lv) ⟨by decide, by decide⟩)

private theorem h44457 (s : Reads G) : Core.Check G.1 G.2 e21898 e36 :=
  baseFull (.check_app e3913 e4964 e334 e1 e36 e1 e36 (h44456 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44458 (s : Reads G) : Core.Check G.1 G.2 e21912 e1 :=
  baseFull (.check_app e21898 e4972 e36 e1 e1 e1 e1 (h44457 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44460 (s : Reads G) : Core.Check G.1 G.2 e21913 e36 :=
  baseFull (.check_app e21911 e21912 e334 e1 e36 e1 e36 (h44455 s) (.inl rfl) (h44458 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21912] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44461 (s : Reads G) : Core.Check G.1 G.2 e21914 e1 :=
  baseFull (.check_app e21913 e4964 e36 e1 e1 e1 e1 (h44460 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44462 (s : Reads G) : Core.Check G.1 G.2 e21902 e36 :=
  baseFull (.check_lam e1 e21901 e21914 e1 e1 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e21901 0 (by decide)) (h1 s) (.inl rfl) (h44461 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44464 (s : Reads G) : Core.Check G.1 G.2 e21906 e21922 :=
  baseFull (.check_lam e21905 e21902 e21902 e36 e36 e9 2 Level.zero (by decide) (by exact plugCorrect [e21907] rfl e21902 0 (by decide)) (h44420 s) (.inl rfl) (h44462 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44469 (s : Reads G) : Core.Check G.1 G.2 e21904 e21924 :=
  baseFull (.check_lam e1 e21903 e21906 e21922 e21923 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e21903 0 (by decide)) (h1 s) (.inl rfl) (h44464 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44476 (s : Reads G) : Core.Check G.1 G.2 e3921 e21927 :=
  baseFull (.check_lam e1 e3920 e21904 e21924 e21926 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3920 0 (by decide)) (h1 s) (.inl rfl) (h44469 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44513 (s : Reads G) : Core.Red G.1 G.2 e21943 e1972 :=
  baseFull (.red_beta e1 e1972 e21942 e1972 (by exact plugCorrect [e21942] rfl e1972 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44514 (s : Reads G) : Core.Red G.1 G.2 e21946 e12031 :=
  baseFull (.red_app e21943 e1972 e6751 (h44513 s) ⟨by decide, by decide⟩)

private theorem h44515 (s : Reads G) : Core.Red G.1 G.2 e12031 e1 :=
  baseFull (.red_beta e1 e1 e6751 e1 (by exact plugCorrect [e6751] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44516 (s : Reads G) : Core.Red G.1 G.2 e21946 e1 :=
  baseFull (.red_trans e21946 e12031 e1 (h44514 s) (h44515 s) ⟨by decide, by decide⟩)

private theorem h44517 (s : Reads G) : Core.DefEq G.1 G.2 e21946 e1 true :=
  baseFull (.defeq_red e21946 e1 e1 true true false (h44516 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 0 [] []) s.elim1 s.plain1) ⟨by decide, by decide,.inr rfl⟩)

private theorem h44518 (s : Reads G) : Core.DefEq G.1 G.2 e1 e21946 true :=
  baseFull (.defeq_symm e1 e21946 true true (h44517 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h44519 (s : Reads G) : Core.DefEq G.1 G.2 e36 e21945 true :=
  baseFull (.defeq_pi e1 e1 e1 e21944 e1 e21946 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6751] rfl e1 0 (by decide)) (by exact plugCorrect [e6751] rfl e21944 0 (by decide)) (fun _ => h44518 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44520 (s : Reads G) : Core.DefEq G.1 G.2 e21922 e21941 true :=
  baseFull (.defeq_pi e21905 e21905 e36 e21940 e36 e21945 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e21907] rfl e36 0 (by decide)) (by exact plugCorrect [e21907] rfl e21940 0 (by decide)) (fun _ => h44519 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44521 (s : Reads G) : Core.DefEq G.1 G.2 e21924 e21935 true :=
  baseFull (.defeq_pi e1 e1 e21923 e21934 e21922 e21941 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e21923 0 (by decide)) (by exact plugCorrect [e4972] rfl e21934 0 (by decide)) (fun _ => h44520 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44522 (s : Reads G) : Core.DefEq G.1 G.2 e21927 e21878 true :=
  baseFull (.defeq_pi e1 e1 e21926 e21877 e21924 e21935 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e21926 0 (by decide)) (by exact plugCorrect [e4964] rfl e21877 0 (by decide)) (fun _ => h44521 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44524 (s : Reads G) : Core.Check G.1 G.2 e21868 e21890 :=
  baseFull (.check_app e21867 e3921 e21891 e21878 e21890 e21927 e21890 (h44398 s) (.inl rfl) (h44476 s) (fun _ => h44522 s) (by exact plugCorrect [e3921] rfl e21890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44527 (s : Reads G) : Core.Check G.1 G.2 e21865 e21948 :=
  baseFull (.check_lam e1 e21864 e21868 e21890 e21947 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e21864 0 (by decide)) (h1 s) (.inl rfl) (h44524 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44532 (s : Reads G) : Core.Check G.1 G.2 e3924 e21952 :=
  baseFull (.check_lam e1 e3923 e21865 e21948 e21951 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3923 0 (by decide)) (h1 s) (.inl rfl) (h44527 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h44539 (s : Reads G) : Core.Red G.1 G.2 e21885 e1972 :=
  baseFull (.red_beta e1 e1972 e4964 e1972 (by exact plugCorrect [e4964] rfl e1972 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44540 (s : Reads G) : Core.Red G.1 G.2 e21890 e21953 :=
  baseFull (.red_app e21885 e1972 e4972 (h44539 s) ⟨by decide, by decide⟩)

private theorem h44541 (s : Reads G) : Core.Red G.1 G.2 e21953 e1 :=
  baseFull (.red_beta e1 e1 e4972 e1 (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h44542 (s : Reads G) : Core.Red G.1 G.2 e21890 e1 :=
  baseFull (.red_trans e21890 e21953 e1 (h44540 s) (h44541 s) ⟨by decide, by decide⟩)

private theorem h44543 (s : Reads G) : Core.DefEq G.1 G.2 e21890 e1 true :=
  baseFull (.defeq_red e21890 e1 e1 true true false (h44542 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 0 [] []) s.elim1 s.plain1) ⟨by decide, by decide,.inr rfl⟩)

private theorem h44544 (s : Reads G) : Core.DefEq G.1 G.2 e21948 e36 true :=
  baseFull (.defeq_pi e1 e1 e21947 e1 e21890 e1 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e21947 0 (by decide)) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) (fun _ => h44543 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h44545 (s : Reads G) : Core.DefEq G.1 G.2 e21952 e334 true :=
  baseFull (.defeq_pi e1 e1 e21951 e36 e21948 e36 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e21951 0 (by decide)) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) (fun _ => h44544 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e334
def declValue : Expr := e3924
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mod"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h43232 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h44532 s,.inr (relax (h44545 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 177 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe")
  | 137 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mod") "match_1")
  | 136 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 132 => (ConLeche.Name.str .anonymous "ite")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 138).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 138)) := by decide

end VLean.TermAdmission.NatSourceNatmod
