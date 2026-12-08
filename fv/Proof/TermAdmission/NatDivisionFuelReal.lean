/- The exported Nat.div_rec_fuel_lemma, with its complete theorem value.
   The row proofs replay the recorded Check, Red, and DefEq derivations.
   Only already-published slot facts are parameters, not the proposition
   being proved. The final example checks the type and value against the
   generated arithmetic prelude. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatDivRecFuelLemma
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
private abbrev e36 : Expr := (Expr.pi e1 e1)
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
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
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
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e2775 : Expr := (Expr.app e1981 e7)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e1983 : Expr := (Expr.app e1909 e50)
private abbrev e2776 : Expr := (Expr.app e1983 e8)
private abbrev e2777 : Expr := (Expr.pi e665 e2776)
private abbrev e2778 : Expr := (Expr.pi e2775 e2777)
private abbrev e2779 : Expr := (Expr.pi e1 e2778)
private abbrev e2780 : Expr := (Expr.pi e1 e2779)
private abbrev e2781 : Expr := (Expr.pi e1 e2780)
private abbrev e2790 : Expr := (Expr.const 334 [])
private abbrev e2791 : Expr := (Expr.app e2790 e45)
private abbrev e2792 : Expr := (Expr.app e2791 e8)
private abbrev e2793 : Expr := (Expr.pi e7 e2792)
private abbrev e2794 : Expr := (Expr.pi e7 e2793)
private abbrev e2795 : Expr := (Expr.pi e9 e2794)
private abbrev e2796 : Expr := (Expr.pi e9 e2795)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e2838 : Expr := (Expr.app e2790 e2837)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e2840 : Expr := (Expr.app e2839 e7)
private abbrev e2841 : Expr := (Expr.app e2838 e2840)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e3415 : Expr := (Expr.app e3407 e8)
private abbrev e3566 : Expr := (Expr.app e3415 e7)
private abbrev e3567 : Expr := (Expr.app e1909 e3566)
private abbrev e3568 : Expr := (Expr.app e3567 e8)
private abbrev e3569 : Expr := (Expr.pi e2841 e3568)
private abbrev e3570 : Expr := (Expr.pi e1 e3569)
private abbrev e3571 : Expr := (Expr.pi e1 e3570)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e3596 : Expr := (Expr.app e1910 e445)
private abbrev e3597 : Expr := (Expr.pi e3596 e665)
private abbrev e3598 : Expr := (Expr.pi e1 e3597)
private abbrev e3599 : Expr := (Expr.pi e1 e3598)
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
private abbrev e353 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e400 : Expr := (Expr.app e399 e353)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e407 : Expr := (Expr.app e50 e40)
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
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5282 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e5283 : Expr := (Expr.app e5282 e8)
private abbrev e5284 : Expr := (Expr.app e5283 e7)
private abbrev e5285 : Expr := (Expr.app e5284 e5)
private abbrev e5286 : Expr := (Expr.pi e5285 e271)
private abbrev e5287 : Expr := (Expr.pi e5281 e5286)
private abbrev e5288 : Expr := (Expr.pi e0 e5287)
private abbrev e5289 : Expr := (Expr.pi e0 e5288)
private abbrev e281 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e5290 : Expr := (Expr.app e5282 e1)
private abbrev e5291 : Expr := (Expr.app e5290 e7)
private abbrev e5292 : Expr := (Expr.app e5291 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e5294 : Expr := (Expr.pi e5292 e5293)
private abbrev e5295 : Expr := (Expr.pi e5281 e5294)
private abbrev e5296 : Expr := (Expr.pi e0 e5295)
private abbrev e282 : Expr := (Expr.app e281 e1)
private abbrev e5297 : Expr := (Expr.app e5290 e1)
private abbrev e5298 : Expr := (Expr.app e5297 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e5301 : Expr := (Expr.pi e5298 e5300)
private abbrev e5302 : Expr := (Expr.pi e5281 e5301)
private abbrev e283 : Expr := (Expr.app e282 e1)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5306 : Expr := (Expr.app e5297 e1)
private abbrev e5307 : Expr := (Expr.pi e5306 e334)
private abbrev e284 : Expr := (Expr.app e283 e1)
private abbrev e5308 : Expr := (Expr.app e325 e5)
private abbrev e5309 : Expr := (Expr.app e5282 e7)
private abbrev e5310 : Expr := (Expr.app e5309 e7)
private abbrev e5311 : Expr := (Expr.app e5310 e7)
private abbrev e5312 : Expr := (Expr.pi e5308 e5311)
private abbrev e5313 : Expr := (Expr.pi e0 e5312)
private abbrev e323 : Expr := (Expr.const 101 [Level.zero])
private abbrev e5314 : Expr := (Expr.pi e326 e5306)
private abbrev e324 : Expr := (Expr.app e323 e1)
private abbrev e521 : Expr := (Expr.const 96 [])
private abbrev e522 : Expr := (Expr.app e324 e521)
private abbrev e523 : Expr := (Expr.app e284 e522)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e5322 : Expr := (Expr.app e542 e539)
private abbrev e5323 : Expr := (Expr.pi e5322 e1)
private abbrev e540 : Expr := (Expr.app e538 e539)
private abbrev e556 : Expr := (Expr.app e555 e539)
private abbrev e557 : Expr := (Expr.app e540 e556)
private abbrev e5332 : Expr := (Expr.lam e5285 e276)
private abbrev e5333 : Expr := (Expr.lam e5281 e5332)
private abbrev e5334 : Expr := (Expr.lam e0 e5333)
private abbrev e5335 : Expr := (Expr.lam e0 e5334)
private abbrev e5336 : Expr := (Expr.app e5335 e1)
private abbrev e5337 : Expr := (Expr.app e5336 e1)
private abbrev e5338 : Expr := (Expr.app e5337 e1)
private abbrev e5339 : Expr := (Expr.app e5338 e522)
private abbrev e5342 : Expr := (Expr.lam e5292 e276)
private abbrev e5343 : Expr := (Expr.lam e5281 e5342)
private abbrev e5344 : Expr := (Expr.lam e0 e5343)
private abbrev e5345 : Expr := (Expr.app e5344 e1)
private abbrev e5346 : Expr := (Expr.lam e5298 e276)
private abbrev e5347 : Expr := (Expr.lam e5281 e5346)
private abbrev e5348 : Expr := (Expr.app e5347 e1)
private abbrev e5349 : Expr := (Expr.lam e5306 e276)
private abbrev e5350 : Expr := (Expr.app e5349 e522)
private abbrev e5351 : Expr := (Expr.proj 97 0 e522)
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
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e2800 : Expr := (Expr.const 335 [])
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e15982 : Expr := (Expr.app e12559 e4964)
private abbrev e15981 : Expr := (Expr.app e2790 e15980)
private abbrev e16014 : Expr := (Expr.app e15981 e8)
private abbrev e16015 : Expr := (Expr.pi e7 e16014)
private abbrev e16016 : Expr := (Expr.pi e15980 e16015)
private abbrev e16017 : Expr := (Expr.pi e9 e16016)
private abbrev e15985 : Expr := (Expr.app e2800 e15980)
private abbrev e15983 : Expr := (Expr.app e15981 e15982)
private abbrev e16018 : Expr := (Expr.pi e15982 e15983)
private abbrev e16019 : Expr := (Expr.pi e15980 e16018)
private abbrev e15986 : Expr := (Expr.app e15985 e15982)
private abbrev e16006 : Expr := (Expr.fvar 3 e15980)
private abbrev e16007 : Expr := (Expr.app e15986 e16006)
private abbrev e16011 : Expr := (Expr.fvar 4 e15982)
private abbrev e16012 : Expr := (Expr.app e16007 e16011)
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
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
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
private abbrev e18990 : Expr := (Expr.app e3407 e4964)
private abbrev e18995 : Expr := (Expr.app e18990 e4972)
private abbrev e20166 : Expr := (Expr.app e1909 e18995)
private abbrev e3582 : Expr := (Expr.const 980 [])
private abbrev e20607 : Expr := (Expr.app e523 e5965)
private abbrev e20608 : Expr := (Expr.app e20607 e557)
private abbrev e20609 : Expr := (Expr.app e11432 e20608)
private abbrev e20610 : Expr := (Expr.app e20166 e5965)
private abbrev e20611 : Expr := (Expr.pi e20609 e20610)
private abbrev e20614 : Expr := (Expr.fvar 3 e20609)
private abbrev e20612 : Expr := (Expr.pi e15982 e20611)
private abbrev e20555 : Expr := (Expr.fvar 3 e15982)
private abbrev e20613 : Expr := (Expr.pi e15980 e20612)
private abbrev e3332 : Expr := (Expr.app e523 e8)
private abbrev e3333 : Expr := (Expr.app e3332 e557)
private abbrev e20593 : Expr := (Expr.app e11432 e3333)
private abbrev e20602 : Expr := (Expr.app e20166 e45)
private abbrev e20603 : Expr := (Expr.pi e20593 e20602)
private abbrev e20604 : Expr := (Expr.pi e15982 e20603)
private abbrev e20605 : Expr := (Expr.pi e15980 e20604)
private abbrev e20606 : Expr := (Expr.pi e1 e20605)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e20512 : Expr := (Expr.app e109 e4964)
private abbrev e20594 : Expr := (Expr.app e18990 e50)
private abbrev e20595 : Expr := (Expr.app e1909 e20594)
private abbrev e20596 : Expr := (Expr.app e20595 e45)
private abbrev e20597 : Expr := (Expr.pi e20593 e20596)
private abbrev e20598 : Expr := (Expr.pi e20512 e20597)
private abbrev e20599 : Expr := (Expr.pi e2843 e20598)
private abbrev e20600 : Expr := (Expr.pi e1 e20599)
private abbrev e20601 : Expr := (Expr.pi e1 e20600)
private abbrev e3578 : Expr := (Expr.app e109 e45)
private abbrev e3604 : Expr := (Expr.app e1983 e3333)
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
private abbrev e20667 : Expr := (Expr.app e20166 e7)
private abbrev e20668 : Expr := (Expr.app e20166 e8)
private abbrev e20669 : Expr := (Expr.pi e665 e20668)
private abbrev e20670 : Expr := (Expr.pi e20667 e20669)
private abbrev e20671 : Expr := (Expr.pi e1 e20670)
private abbrev e20672 : Expr := (Expr.pi e1 e20671)
private abbrev e20633 : Expr := (Expr.app e3582 e18995)
private abbrev e20167 : Expr := (Expr.app e20166 e4964)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e20673 : Expr := (Expr.pi e5941 e20668)
private abbrev e20674 : Expr := (Expr.pi e20167 e20673)
private abbrev e20675 : Expr := (Expr.pi e1 e20674)
private abbrev e20634 : Expr := (Expr.app e20633 e4964)
private abbrev e6610 : Expr := (Expr.app e4965 e5965)
private abbrev e20676 : Expr := (Expr.pi e6610 e20610)
private abbrev e20677 : Expr := (Expr.pi e20167 e20676)
private abbrev e20646 : Expr := (Expr.app e20634 e5965)
private abbrev e3618 : Expr := (Expr.const 979 [])
private abbrev e15963 : Expr := (Expr.app e2839 e4964)
private abbrev e15964 : Expr := (Expr.app e2838 e15963)
private abbrev e20501 : Expr := (Expr.app e18990 e7)
private abbrev e20502 : Expr := (Expr.app e1909 e20501)
private abbrev e20503 : Expr := (Expr.app e20502 e4964)
private abbrev e20504 : Expr := (Expr.pi e15964 e20503)
private abbrev e20505 : Expr := (Expr.pi e1 e20504)
private abbrev e20618 : Expr := (Expr.app e3618 e4964)
private abbrev e20506 : Expr := (Expr.pi e15983 e20167)
private abbrev e20636 : Expr := (Expr.app e20618 e4972)
private abbrev e20660 : Expr := (Expr.app e20636 e16012)
private abbrev e20661 : Expr := (Expr.app e20646 e20660)
private abbrev e3625 : Expr := (Expr.const 1001 [])
private abbrev e11632 : Expr := (Expr.app e11432 e445)
private abbrev e20585 : Expr := (Expr.pi e11632 e5941)
private abbrev e20586 : Expr := (Expr.pi e1 e20585)
private abbrev e20624 : Expr := (Expr.app e3625 e4964)
private abbrev e9207 : Expr := (Expr.app e37 e5965)
private abbrev e11659 : Expr := (Expr.app e11432 e9207)
private abbrev e20678 : Expr := (Expr.pi e11659 e6610)
private abbrev e20648 : Expr := (Expr.app e20624 e5965)
private abbrev e20664 : Expr := (Expr.fvar 5 e20609)
private abbrev e20679 : Expr := (Expr.app e11460 e20608)
private abbrev e20680 : Expr := (Expr.app e11460 e9207)
private abbrev e20681 : Expr := (Expr.app e11465 e9207)
private abbrev e20682 : Expr := (Expr.app e11465 e20608)
private abbrev e20683 : Expr := (Expr.app e11469 e20608)
private abbrev e20684 : Expr := (Expr.app e11469 e9207)
private abbrev e20685 : Expr := (Expr.app e5339 e5965)
private abbrev e20686 : Expr := (Expr.app e20685 e557)
private abbrev e20687 : Expr := (Expr.app e5351 e5965)
private abbrev e20688 : Expr := (Expr.app e20687 e557)
private abbrev e20689 : Expr := (Expr.app e5386 e5965)
private abbrev e20690 : Expr := (Expr.app e5382 e5965)
private abbrev e20691 : Expr := (Expr.app e20690 e5)
private abbrev e20692 : Expr := (Expr.lam e1 e20691)
private abbrev e20693 : Expr := (Expr.app e20692 e557)
private abbrev e20694 : Expr := (Expr.app e20690 e557)
private abbrev e20695 : Expr := (Expr.app e5397 e5965)
private abbrev e20696 : Expr := (Expr.app e20695 e557)
private abbrev e20697 : Expr := (Expr.app e5402 e5965)
private abbrev e20698 : Expr := (Expr.app e20697 e557)
private abbrev e20699 : Expr := (Expr.app e519 e5965)
private abbrev e20700 : Expr := (Expr.app e20699 e557)
private abbrev e20703 : Expr := (Expr.app e515 e5965)
private abbrev e20704 : Expr := (Expr.lam e1 e20703)
private abbrev e20701 : Expr := (Expr.app e518 e5965)
private abbrev e20705 : Expr := (Expr.app e20704 e557)
private abbrev e20702 : Expr := (Expr.app e20701 e557)
private abbrev e20706 : Expr := (Expr.app e5413 e5965)
private abbrev e20707 : Expr := (Expr.app e5430 e5965)
private abbrev e20708 : Expr := (Expr.app e5448 e5965)
private abbrev e20709 : Expr := (Expr.app e5604 e5965)
private abbrev e20710 : Expr := (Expr.app e5609 e5965)
private abbrev e20711 : Expr := (Expr.app e5620 e5965)
private abbrev e20712 : Expr := (Expr.app e495 e5965)
private abbrev e20713 : Expr := (Expr.app e20712 e5542)
private abbrev e20714 : Expr := (Expr.app e20713 e500)
private abbrev e20715 : Expr := (Expr.app e20714 e508)
private abbrev e20716 : Expr := (Expr.app e20715 e5589)
private abbrev e20717 : Expr := (Expr.app e5637 e5965)
private abbrev e20718 : Expr := (Expr.app e20717 e5542)
private abbrev e20719 : Expr := (Expr.app e20718 e500)
private abbrev e20720 : Expr := (Expr.app e20719 e508)
private abbrev e20721 : Expr := (Expr.app e20720 e5589)
private abbrev e20722 : Expr := (Expr.app e5660 e5965)
private abbrev e20723 : Expr := (Expr.app e494 e5965)
private abbrev e20724 : Expr := (Expr.app e20723 e5)
private abbrev e20725 : Expr := (Expr.lam e1 e20724)
private abbrev e20726 : Expr := (Expr.app e1971 e20725)
private abbrev e20727 : Expr := (Expr.app e20726 e8)
private abbrev e20728 : Expr := (Expr.app e7 e5965)
private abbrev e20729 : Expr := (Expr.app e20727 e20728)
private abbrev e20730 : Expr := (Expr.app e20728 e5)
private abbrev e20731 : Expr := (Expr.lam e1 e20730)
private abbrev e20732 : Expr := (Expr.app e20729 e20731)
private abbrev e20733 : Expr := (Expr.lam e5649 e20732)
private abbrev e20734 : Expr := (Expr.lam e5645 e20733)
private abbrev e20735 : Expr := (Expr.lam e1 e20734)
private abbrev e20736 : Expr := (Expr.app e20735 e5542)
private abbrev e20737 : Expr := (Expr.app e20726 e5542)
private abbrev e20738 : Expr := (Expr.app e20737 e20728)
private abbrev e20739 : Expr := (Expr.app e20738 e20731)
private abbrev e20740 : Expr := (Expr.lam e5649 e20739)
private abbrev e20741 : Expr := (Expr.lam e5645 e20740)
private abbrev e20742 : Expr := (Expr.app e20741 e500)
private abbrev e20743 : Expr := (Expr.app e500 e5965)
private abbrev e20744 : Expr := (Expr.app e20737 e20743)
private abbrev e20745 : Expr := (Expr.app e20744 e20731)
private abbrev e20746 : Expr := (Expr.lam e5649 e20745)
private abbrev e20747 : Expr := (Expr.app e20746 e508)
private abbrev e20748 : Expr := (Expr.app e508 e5965)
private abbrev e20749 : Expr := (Expr.app e20748 e5)
private abbrev e20750 : Expr := (Expr.lam e1 e20749)
private abbrev e20751 : Expr := (Expr.app e20744 e20750)
private abbrev e20752 : Expr := (Expr.app e20751 e5589)
private abbrev e20753 : Expr := (Expr.app e5698 e20725)
private abbrev e20754 : Expr := (Expr.app e20753 e5542)
private abbrev e20755 : Expr := (Expr.app e20754 e20743)
private abbrev e20756 : Expr := (Expr.app e20755 e20750)
private abbrev e20757 : Expr := (Expr.app e20756 e5589)
private abbrev e20758 : Expr := (Expr.app e20725 e339)
private abbrev e20759 : Expr := (Expr.app e20725 e445)
private abbrev e20760 : Expr := (Expr.pi e1 e20759)
private abbrev e20761 : Expr := (Expr.app e5450 e20725)
private abbrev e20762 : Expr := (Expr.app e20761 e7)
private abbrev e20763 : Expr := (Expr.app e20725 e5)
private abbrev e20764 : Expr := (Expr.lam e20763 e90)
private abbrev e20765 : Expr := (Expr.lam e1 e20764)
private abbrev e20766 : Expr := (Expr.app e20762 e20765)
private abbrev e20767 : Expr := (Expr.app e20766 e8)
private abbrev e20768 : Expr := (Expr.lam e20760 e20767)
private abbrev e20769 : Expr := (Expr.lam e20758 e20768)
private abbrev e20770 : Expr := (Expr.lam e1 e20769)
private abbrev e20771 : Expr := (Expr.app e20770 e5542)
private abbrev e20772 : Expr := (Expr.app e20766 e5542)
private abbrev e20773 : Expr := (Expr.lam e20760 e20772)
private abbrev e20774 : Expr := (Expr.lam e20758 e20773)
private abbrev e20775 : Expr := (Expr.app e20774 e20743)
private abbrev e20776 : Expr := (Expr.app e20761 e20743)
private abbrev e20777 : Expr := (Expr.app e20776 e20765)
private abbrev e20778 : Expr := (Expr.app e20777 e5542)
private abbrev e20779 : Expr := (Expr.lam e20760 e20778)
private abbrev e20780 : Expr := (Expr.app e20779 e20750)
private abbrev e20781 : Expr := (Expr.app e20750 e7)
private abbrev e20782 : Expr := (Expr.lam e20763 e20781)
private abbrev e20783 : Expr := (Expr.lam e1 e20782)
private abbrev e20784 : Expr := (Expr.app e20776 e20783)
private abbrev e20785 : Expr := (Expr.app e20784 e5542)
private abbrev e20786 : Expr := (Expr.app e5559 e20725)
private abbrev e20787 : Expr := (Expr.app e20786 e20743)
private abbrev e20788 : Expr := (Expr.app e20787 e20783)
private abbrev e20789 : Expr := (Expr.app e20788 e683)
private abbrev e20790 : Expr := (Expr.app e20725 e40)
private abbrev e20791 : Expr := (Expr.pi e20763 e20790)
private abbrev e20792 : Expr := (Expr.pi e1 e20791)
private abbrev e20793 : Expr := (Expr.app e20761 e8)
private abbrev e20794 : Expr := (Expr.app e20793 e7)
private abbrev e20795 : Expr := (Expr.app e20794 e5)
private abbrev e20796 : Expr := (Expr.app e771 e20795)
private abbrev e20797 : Expr := (Expr.lam e1 e20796)
private abbrev e20798 : Expr := (Expr.lam e20792 e20797)
private abbrev e20799 : Expr := (Expr.lam e20758 e20798)
private abbrev e20800 : Expr := (Expr.app e20799 e20743)
private abbrev e20801 : Expr := (Expr.app e20776 e7)
private abbrev e20802 : Expr := (Expr.app e20801 e5)
private abbrev e20803 : Expr := (Expr.app e771 e20802)
private abbrev e20804 : Expr := (Expr.lam e1 e20803)
private abbrev e20805 : Expr := (Expr.lam e20792 e20804)
private abbrev e20806 : Expr := (Expr.app e20805 e20783)
private abbrev e20807 : Expr := (Expr.app e20783 e5)
private abbrev e20808 : Expr := (Expr.app e20784 e5)
private abbrev e20809 : Expr := (Expr.app e20807 e20808)
private abbrev e20810 : Expr := (Expr.lam e1 e20809)
private abbrev e20811 : Expr := (Expr.app e20810 e683)
private abbrev e20812 : Expr := (Expr.app e20783 e683)
private abbrev e20813 : Expr := (Expr.app e20784 e683)
private abbrev e20814 : Expr := (Expr.app e20812 e20813)
private abbrev e20815 : Expr := (Expr.app e20725 e683)
private abbrev e20816 : Expr := (Expr.app e20750 e683)
private abbrev e20817 : Expr := (Expr.lam e20815 e20816)
private abbrev e20818 : Expr := (Expr.app e20817 e20813)
private abbrev e20819 : Expr := (Expr.app e20748 e683)
private abbrev e20820 : Expr := (Expr.app e503 e5965)
private abbrev e20821 : Expr := (Expr.app e37 e20820)
private abbrev e20822 : Expr := (Expr.lam e502 e20821)
private abbrev e20823 : Expr := (Expr.lam e1 e20822)
private abbrev e20824 : Expr := (Expr.app e20823 e683)
private abbrev e20825 : Expr := (Expr.lam e5611 e20821)
private abbrev e20826 : Expr := (Expr.app e20825 e5589)
private abbrev e20827 : Expr := (Expr.app e5773 e5965)
private abbrev e20828 : Expr := (Expr.app e37 e20827)
private abbrev e20829 : Expr := (Expr.app e5515 e5965)
private abbrev e20830 : Expr := (Expr.app e5790 e5965)
private abbrev e20831 : Expr := (Expr.app e5800 e5965)
private abbrev e20832 : Expr := (Expr.app e20712 e339)
private abbrev e20833 : Expr := (Expr.app e20832 e500)
private abbrev e20834 : Expr := (Expr.app e20833 e508)
private abbrev e20835 : Expr := (Expr.app e20834 e5462)
private abbrev e20836 : Expr := (Expr.app e20717 e339)
private abbrev e20837 : Expr := (Expr.app e20836 e500)
private abbrev e20838 : Expr := (Expr.app e20837 e508)
private abbrev e20839 : Expr := (Expr.app e20838 e5462)
private abbrev e20840 : Expr := (Expr.app e20735 e339)
private abbrev e20841 : Expr := (Expr.app e20726 e339)
private abbrev e20842 : Expr := (Expr.app e20841 e20728)
private abbrev e20843 : Expr := (Expr.app e20842 e20731)
private abbrev e20844 : Expr := (Expr.lam e5649 e20843)
private abbrev e20845 : Expr := (Expr.lam e5645 e20844)
private abbrev e20846 : Expr := (Expr.app e20845 e500)
private abbrev e20847 : Expr := (Expr.app e20841 e20743)
private abbrev e20848 : Expr := (Expr.app e20847 e20731)
private abbrev e20849 : Expr := (Expr.lam e5649 e20848)
private abbrev e20850 : Expr := (Expr.app e20849 e508)
private abbrev e20851 : Expr := (Expr.app e20847 e20750)
private abbrev e20852 : Expr := (Expr.app e20851 e5462)
private abbrev e20853 : Expr := (Expr.app e20753 e339)
private abbrev e20854 : Expr := (Expr.app e20853 e20743)
private abbrev e20855 : Expr := (Expr.app e20854 e20750)
private abbrev e20856 : Expr := (Expr.app e20855 e5462)
private abbrev e20857 : Expr := (Expr.app e20770 e339)
private abbrev e20858 : Expr := (Expr.app e20766 e339)
private abbrev e20859 : Expr := (Expr.lam e20760 e20858)
private abbrev e20860 : Expr := (Expr.lam e20758 e20859)
private abbrev e20861 : Expr := (Expr.app e20860 e20743)
private abbrev e20862 : Expr := (Expr.app e20777 e339)
private abbrev e20863 : Expr := (Expr.lam e20760 e20862)
private abbrev e20864 : Expr := (Expr.app e20863 e20750)
private abbrev e20865 : Expr := (Expr.app e20784 e339)
private abbrev e20866 : Expr := (Expr.app e5779 e20725)
private abbrev e20867 : Expr := (Expr.app e20866 e20743)
private abbrev e20868 : Expr := (Expr.app e20867 e20783)
private abbrev e20869 : Expr := (Expr.lam e20792 e7)
private abbrev e20870 : Expr := (Expr.lam e20758 e20869)
private abbrev e20871 : Expr := (Expr.app e20870 e20743)
private abbrev e20872 : Expr := (Expr.lam e20792 e20743)
private abbrev e20873 : Expr := (Expr.app e20872 e20783)
private abbrev e20874 : Expr := (Expr.lam e498 e5965)
private abbrev e20875 : Expr := (Expr.app e20874 e5462)
private abbrev e20665 : Expr := (Expr.app e20648 e20664)
private abbrev e20666 : Expr := (Expr.app e20661 e20665)
private abbrev e20649 : Expr := (Expr.app e20648 e5)
private abbrev e20662 : Expr := (Expr.app e20661 e20649)
private abbrev e20663 : Expr := (Expr.lam e20609 e20662)
private abbrev e20654 : Expr := (Expr.app e16007 e7)
private abbrev e20655 : Expr := (Expr.app e20636 e20654)
private abbrev e20656 : Expr := (Expr.app e20646 e20655)
private abbrev e20657 : Expr := (Expr.app e20656 e20649)
private abbrev e20658 : Expr := (Expr.lam e20609 e20657)
private abbrev e20659 : Expr := (Expr.lam e15982 e20658)
private abbrev e20637 : Expr := (Expr.app e15986 e8)
private abbrev e20638 : Expr := (Expr.app e20637 e7)
private abbrev e20639 : Expr := (Expr.app e20636 e20638)
private abbrev e20647 : Expr := (Expr.app e20646 e20639)
private abbrev e20650 : Expr := (Expr.app e20647 e20649)
private abbrev e20651 : Expr := (Expr.lam e20609 e20650)
private abbrev e20652 : Expr := (Expr.lam e15982 e20651)
private abbrev e20653 : Expr := (Expr.lam e15980 e20652)
private abbrev e20635 : Expr := (Expr.app e20634 e45)
private abbrev e20640 : Expr := (Expr.app e20635 e20639)
private abbrev e20625 : Expr := (Expr.app e20624 e45)
private abbrev e20626 : Expr := (Expr.app e20625 e5)
private abbrev e20641 : Expr := (Expr.app e20640 e20626)
private abbrev e20642 : Expr := (Expr.lam e20593 e20641)
private abbrev e20643 : Expr := (Expr.lam e15982 e20642)
private abbrev e20644 : Expr := (Expr.lam e15980 e20643)
private abbrev e20645 : Expr := (Expr.lam e1 e20644)
private abbrev e20615 : Expr := (Expr.app e3582 e20594)
private abbrev e20616 : Expr := (Expr.app e20615 e4964)
private abbrev e20617 : Expr := (Expr.app e20616 e45)
private abbrev e20619 : Expr := (Expr.app e20618 e50)
private abbrev e2849 : Expr := (Expr.app e2836 e50)
private abbrev e2850 : Expr := (Expr.app e2800 e2849)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e15969 : Expr := (Expr.app e88 e4964)
private abbrev e15970 : Expr := (Expr.app e2850 e15969)
private abbrev e20620 : Expr := (Expr.app e15970 e8)
private abbrev e20621 : Expr := (Expr.app e20620 e7)
private abbrev e20622 : Expr := (Expr.app e20619 e20621)
private abbrev e20623 : Expr := (Expr.app e20617 e20622)
private abbrev e20627 : Expr := (Expr.app e20623 e20626)
private abbrev e20628 : Expr := (Expr.lam e20593 e20627)
private abbrev e20629 : Expr := (Expr.lam e20512 e20628)
private abbrev e20630 : Expr := (Expr.lam e2843 e20629)
private abbrev e20631 : Expr := (Expr.lam e1 e20630)
private abbrev e20632 : Expr := (Expr.lam e1 e20631)
private abbrev e3615 : Expr := (Expr.app e3582 e3606)
private abbrev e3616 : Expr := (Expr.app e3615 e69)
private abbrev e3617 : Expr := (Expr.app e3616 e45)
private abbrev e3619 : Expr := (Expr.app e3618 e69)
private abbrev e3620 : Expr := (Expr.app e3619 e50)
private abbrev e2851 : Expr := (Expr.app e88 e69)
private abbrev e2852 : Expr := (Expr.app e2850 e2851)
private abbrev e3621 : Expr := (Expr.app e2852 e8)
private abbrev e3622 : Expr := (Expr.app e3621 e7)
private abbrev e3623 : Expr := (Expr.app e3620 e3622)
private abbrev e3624 : Expr := (Expr.app e3617 e3623)
private abbrev e3626 : Expr := (Expr.app e3625 e69)
private abbrev e3627 : Expr := (Expr.app e3626 e45)
private abbrev e3628 : Expr := (Expr.app e3627 e5)
private abbrev e3629 : Expr := (Expr.app e3624 e3628)
private abbrev e3630 : Expr := (Expr.lam e3604 e3629)
private abbrev e3631 : Expr := (Expr.lam e3578 e3630)
private abbrev e3632 : Expr := (Expr.lam e2843 e3631)
private abbrev e3633 : Expr := (Expr.lam e1 e3632)
private abbrev e3634 : Expr := (Expr.lam e1 e3633)
private abbrev e3635 : Expr := (Expr.lam e1 e3634)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c16 : G.1.constType 100 3 e275 0
  c17 : G.1.constType 81 1 e257 0
  c19 : G.1.constType 101 1 e292 0
  c22 : G.1.constType 95 1 e309 0
  c23 : G.1.constType 96 0 e326 0
  c25 : G.1.constType 50 0 e334 0
  c26 : G.1.constType 14 1 e376 0
  c32 : G.1.constType 13 1 e382 0
  c35 : G.1.constType 49 0 e441 0
  c36 : G.1.constType 12 1 e455 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c108 : G.1.constType 110 3 e2115 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c122 : G.1.constType 980 0 e2781 0
  c124 : G.1.constType 335 0 e2796 0
  c148 : G.1.constType 979 0 e3571 0
  c149 : G.1.constType 1001 0 e3599 0
  v16 : G.1.constValue 100 e280 0
  v17 : G.1.constValue 81 e258 0
  v19 : G.1.constValue 101 e322 0
  v22 : G.1.constValue 95 e312 0
  v23 : G.1.constValue 96 e520 0
  v25 : G.1.constValue 50 e518 0
  v26 : G.1.constValue 14 e432 0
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
  class25 : G.1.natOpClass 50 = 1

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

private theorem h891 (s : Reads G) : Core.Check G.1 G.2 e281 e5289 :=
  baseFull (.check_const 100 3 0 [Level.zero,Level.zero,Level.zero] e275 e5289 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h906 (s : Reads G) : Core.Check G.1 G.2 e282 e5296 :=
  baseFull (.check_app e281 e1 e5289 e0 e5288 e0 e5296 (h891 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5288 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h918 (s : Reads G) : Core.Check G.1 G.2 e283 e5302 :=
  baseFull (.check_app e282 e1 e5296 e0 e5295 e0 e5302 (h906 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e5280 e5304 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e258 e257 e5304 rfl s.plain17 s.elim17 s.v17 s.c17 (by lv) ⟨by decide, by decide⟩)

private theorem h925 (s : Reads G) : Core.Red G.1 G.2 e5281 e5305 :=
  baseFull (.red_app e5280 e5304 e0 (h924 s) ⟨by decide, by decide⟩)

private theorem h928 (s : Reads G) : Core.Red G.1 G.2 e5305 e0 :=
  baseFull (.red_beta e5303 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h931 (s : Reads G) : Core.DefEq G.1 G.2 e5305 e0 true :=
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (by repeat' first | exact .spine_head _ (fun _ _ h => nomatch h) | apply Spine.spine_app) trivial) ⟨by decide, by decide,.inr rfl⟩)

private theorem h932 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e0 true :=
  baseFull (.defeq_red e5281 e5305 e0 true true true (h925 s) (fun _ => h931 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h933 (s : Reads G) : Core.DefEq G.1 G.2 e0 e5281 true :=
  baseFull (.defeq_symm e0 e5281 true true (h932 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h940 (s : Reads G) : Core.Check G.1 G.2 e284 e5307 :=
  baseFull (.check_app e283 e1 e5302 e5281 e5301 e0 e5307 (h918 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e5301 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h952 (s : Reads G) : Core.Check G.1 G.2 e323 e5313 :=
  baseFull (.check_const 101 1 0 [Level.zero] e292 e5313 rfl s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h960 (s : Reads G) : Core.Check G.1 G.2 e324 e5314 :=
  baseFull (.check_app e323 e1 e5313 e0 e5312 e0 e5314 (h952 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5312 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h962 (s : Reads G) : Core.Check G.1 G.2 e521 e326 :=
  baseFull (.check_const 96 0 0 [] e326 e326 rfl s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h964 (s : Reads G) : Core.Check G.1 G.2 e522 e5306 :=
  baseFull (.check_app e324 e521 e5314 e326 e5306 e326 e5306 (h960 s) (.inl rfl) (h962 s) (fun h => (h rfl).elim) (by exact plugCorrect [e521] rfl e5306 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h966 (s : Reads G) : Core.Check G.1 G.2 e523 e334 :=
  baseFull (.check_app e284 e522 e5307 e5306 e334 e5306 e334 (h940 s) (.inl rfl) (h964 s) (fun h => (h rfl).elim) (by exact plugCorrect [e522] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h985 (s : Reads G) : Core.Check G.1 G.2 e539 e1 :=
  baseFull (.check_nat 1 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h992 (s : Reads G) : Core.Check G.1 G.2 e540 e5323 :=
  baseFull (.check_app e538 e539 e5321 e1 e5320 e1 e5323 (h984 s) (.inl rfl) (h985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e539] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h995 (s : Reads G) : Core.Check G.1 G.2 e556 e5322 :=
  baseFull (.check_app e555 e539 e544 e1 e543 e1 e5322 (h994 s) (.inl rfl) (h985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e539] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h997 (s : Reads G) : Core.Check G.1 G.2 e557 e1 :=
  baseFull (.check_app e540 e556 e5323 e5322 e1 e5322 e1 (h992 s) (.inl rfl) (h995 s) (fun h => (h rfl).elim) (by exact plugCorrect [e556] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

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
  NaturalLiteral.packOne s.literals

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

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28850 (s : Reads G) : Core.Check G.1 G.2 e2800 e2796 :=
  baseFull (.check_const 335 0 0 [] e2796 e2796 rfl s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29435 (s : Reads G) : Core.Check G.1 G.2 e15982 e9 :=
  baseFull (.check_app e12559 e4964 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29489 (s : Reads G) : Core.Check G.1 G.2 e15985 e16017 :=
  baseFull (.check_app e2800 e15980 e2796 e9 e2795 e9 e16017 (h28850 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e2795 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29498 (s : Reads G) : Core.Check G.1 G.2 e15986 e16019 :=
  baseFull (.check_app e15985 e15982 e16017 e9 e16016 e9 e16019 (h29489 s) (.inl rfl) (h29435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15982] rfl e16016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29499 (s : Reads G) : Core.Check G.1 G.2 e16006 e15980 :=
  baseFull (.check_fvar 3 e15980 ⟨by decide, by decide⟩)

private theorem h29501 (s : Reads G) : Core.Check G.1 G.2 e16007 e16018 :=
  baseFull (.check_app e15986 e16006 e16019 e15980 e16018 e15980 e16018 (h29498 s) (.inl rfl) (h29499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16006] rfl e16018 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29502 (s : Reads G) : Core.Check G.1 G.2 e16011 e15982 :=
  baseFull (.check_fvar 4 e15982 ⟨by decide, by decide⟩)

private theorem h29504 (s : Reads G) : Core.Check G.1 G.2 e16012 e15983 :=
  baseFull (.check_app e16007 e16011 e16018 e15982 e15983 e15982 e15983 (h29501 s) (.inl rfl) (h29502 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16011] rfl e15983 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h37302 (s : Reads G) : Core.Check G.1 G.2 e18990 e36 :=
  baseFull (.check_app e3407 e4964 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37303 (s : Reads G) : Core.Check G.1 G.2 e18995 e1 :=
  baseFull (.check_app e18990 e4972 e36 e1 e1 e1 e1 (h37302 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40139 (s : Reads G) : Core.Check G.1 G.2 e20166 e28 :=
  baseFull (.check_app e1909 e18995 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41126 (s : Reads G) : Core.Check G.1 G.2 e3582 e2781 :=
  baseFull (.check_const 980 0 0 [] e2781 e2781 rfl s.c122 (by lv) ⟨by decide, by decide⟩)

private theorem h41283 (s : Reads G) : Core.Check G.1 G.2 e20607 e36 :=
  baseFull (.check_app e523 e5965 e334 e1 e36 e1 e36 (h966 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41284 (s : Reads G) : Core.Check G.1 G.2 e20608 e1 :=
  baseFull (.check_app e20607 e557 e36 e1 e1 e1 e1 (h41283 s) (.inl rfl) (h997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e557] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41286 (s : Reads G) : Core.Check G.1 G.2 e20609 e9 :=
  baseFull (.check_app e11432 e20608 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h41284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20608] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41288 (s : Reads G) : Core.Check G.1 G.2 e20610 e9 :=
  baseFull (.check_app e20166 e5965 e28 e1 e9 e1 e9 (h40139 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41289 (s : Reads G) : Core.Check G.1 G.2 e20611 e9 :=
  baseFull (.check_pi e20609 e20610 e20610 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e20614] rfl e20610 0 (by decide)) (h41286 s) (.inl rfl) (h41288 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41290 (s : Reads G) : Core.Check G.1 G.2 e20612 e9 :=
  baseFull (.check_pi e15982 e20611 e20611 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e20555] rfl e20611 0 (by decide)) (h29435 s) (.inl rfl) (h41289 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41291 (s : Reads G) : Core.Check G.1 G.2 e20613 e9 :=
  baseFull (.check_pi e15980 e20612 e20612 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16006] rfl e20612 0 (by decide)) (h29432 s) (.inl rfl) (h41290 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41292 (s : Reads G) : Core.Check G.1 G.2 e20606 e9 :=
  baseFull (.check_pi e1 e20605 e20613 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e20605 0 (by decide)) (h1 s) (.inl rfl) (h41291 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41293 (s : Reads G) : Core.Check G.1 G.2 e20601 e9 :=
  baseFull (.check_pi e1 e20600 e20606 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e20600 0 (by decide)) (h1 s) (.inl rfl) (h41292 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41294 (s : Reads G) : Core.Check G.1 G.2 e3614 e9 :=
  baseFull (.check_pi e1 e3613 e20601 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3613 0 (by decide)) (h1 s) (.inl rfl) (h41293 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41387 (s : Reads G) : Core.Check G.1 G.2 e20633 e20672 :=
  baseFull (.check_app e3582 e18995 e2781 e1 e2780 e1 e20672 (h41126 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e2780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41393 (s : Reads G) : Core.Check G.1 G.2 e20634 e20675 :=
  baseFull (.check_app e20633 e4964 e20672 e1 e20671 e1 e20675 (h41387 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e20671 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41401 (s : Reads G) : Core.Check G.1 G.2 e20646 e20677 :=
  baseFull (.check_app e20634 e5965 e20675 e1 e20674 e1 e20677 (h41393 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e20674 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41403 (s : Reads G) : Core.Check G.1 G.2 e3618 e3571 :=
  baseFull (.check_const 979 0 0 [] e3571 e3571 rfl s.c148 (by lv) ⟨by decide, by decide⟩)

private theorem h41404 (s : Reads G) : Core.Check G.1 G.2 e20618 e20505 :=
  baseFull (.check_app e3618 e4964 e3571 e1 e3570 e1 e20505 (h41403 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3570 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41405 (s : Reads G) : Core.Check G.1 G.2 e20636 e20506 :=
  baseFull (.check_app e20618 e4972 e20505 e1 e20504 e1 e20506 (h41404 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e20504 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41407 (s : Reads G) : Core.Check G.1 G.2 e20660 e20167 :=
  baseFull (.check_app e20636 e16012 e20506 e15983 e20167 e15983 e20167 (h41405 s) (.inl rfl) (h29504 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16012] rfl e20167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41409 (s : Reads G) : Core.Check G.1 G.2 e20661 e20676 :=
  baseFull (.check_app e20646 e20660 e20677 e20167 e20676 e20167 e20676 (h41401 s) (.inl rfl) (h41407 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20660] rfl e20676 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41411 (s : Reads G) : Core.Check G.1 G.2 e3625 e3599 :=
  baseFull (.check_const 1001 0 0 [] e3599 e3599 rfl s.c149 (by lv) ⟨by decide, by decide⟩)

private theorem h41412 (s : Reads G) : Core.Check G.1 G.2 e20624 e20586 :=
  baseFull (.check_app e3625 e4964 e3599 e1 e3598 e1 e20586 (h41411 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3598 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41414 (s : Reads G) : Core.Check G.1 G.2 e20648 e20678 :=
  baseFull (.check_app e20624 e5965 e20586 e1 e20585 e1 e20678 (h41412 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e20585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41415 (s : Reads G) : Core.Check G.1 G.2 e20664 e20609 :=
  baseFull (.check_fvar 5 e20609 ⟨by decide, by decide⟩)

private theorem h41416 (s : Reads G) : Core.Red G.1 G.2 e20609 e20679 :=
  baseFull (.red_app e11432 e11460 e20608 (h16750 s) ⟨by decide, by decide⟩)

private theorem h41417 (s : Reads G) : Core.Red G.1 G.2 e11659 e20680 :=
  baseFull (.red_app e11432 e11460 e9207 (h16750 s) ⟨by decide, by decide⟩)

private theorem h41418 (s : Reads G) : Core.Red G.1 G.2 e20680 e20681 :=
  baseFull (.red_app e11460 e11465 e9207 (h16761 s) ⟨by decide, by decide⟩)

private theorem h41419 (s : Reads G) : Core.Red G.1 G.2 e20679 e20682 :=
  baseFull (.red_app e11460 e11465 e20608 (h16761 s) ⟨by decide, by decide⟩)

private theorem h41420 (s : Reads G) : Core.Red G.1 G.2 e20682 e20683 :=
  baseFull (.red_app e11465 e11469 e20608 (h16773 s) ⟨by decide, by decide⟩)

private theorem h41421 (s : Reads G) : Core.Red G.1 G.2 e20681 e20684 :=
  baseFull (.red_app e11465 e11469 e9207 (h16773 s) ⟨by decide, by decide⟩)

private theorem h41422 (s : Reads G) : Core.Red G.1 G.2 e20607 e20685 :=
  baseFull (.red_app e523 e5339 e5965 (h1029 s) ⟨by decide, by decide⟩)

private theorem h41423 (s : Reads G) : Core.Red G.1 G.2 e20608 e20686 :=
  baseFull (.red_app e20607 e20685 e557 (h41422 s) ⟨by decide, by decide⟩)

private theorem h41424 (s : Reads G) : Core.Red G.1 G.2 e20685 e20687 :=
  baseFull (.red_app e5339 e5351 e5965 (h1053 s) ⟨by decide, by decide⟩)

private theorem h41425 (s : Reads G) : Core.Red G.1 G.2 e20686 e20688 :=
  baseFull (.red_app e20685 e20687 e557 (h41424 s) ⟨by decide, by decide⟩)

private theorem h41426 (s : Reads G) : Core.Red G.1 G.2 e20687 e20689 :=
  baseFull (.red_app e5351 e5386 e5965 (h1116 s) ⟨by decide, by decide⟩)

private theorem h41431 (s : Reads G) : Core.Red G.1 G.2 e20689 e20692 :=
  baseFull (.red_beta e1 e5385 e5965 e20692 (by exact plugCorrect [e5965] rfl e5385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41432 (s : Reads G) : Core.Red G.1 G.2 e20687 e20692 :=
  baseFull (.red_trans e20687 e20689 e20692 (h41426 s) (h41431 s) ⟨by decide, by decide⟩)

private theorem h41433 (s : Reads G) : Core.Red G.1 G.2 e20688 e20693 :=
  baseFull (.red_app e20687 e20692 e557 (h41432 s) ⟨by decide, by decide⟩)

private theorem h41436 (s : Reads G) : Core.Red G.1 G.2 e20693 e20694 :=
  baseFull (.red_beta e1 e20691 e557 e20694 (by exact plugCorrect [e557] rfl e20691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41437 (s : Reads G) : Core.Red G.1 G.2 e20688 e20694 :=
  baseFull (.red_trans e20688 e20693 e20694 (h41433 s) (h41436 s) ⟨by decide, by decide⟩)

private theorem h41438 (s : Reads G) : Core.Red G.1 G.2 e20690 e20695 :=
  baseFull (.red_app e5382 e5397 e5965 (h1136 s) ⟨by decide, by decide⟩)

private theorem h41439 (s : Reads G) : Core.Red G.1 G.2 e20694 e20696 :=
  baseFull (.red_app e20690 e20695 e557 (h41438 s) ⟨by decide, by decide⟩)

private theorem h41440 (s : Reads G) : Core.Red G.1 G.2 e20695 e20697 :=
  baseFull (.red_app e5397 e5402 e5965 (h1146 s) ⟨by decide, by decide⟩)

private theorem h41441 (s : Reads G) : Core.Red G.1 G.2 e20696 e20698 :=
  baseFull (.red_app e20695 e20697 e557 (h41440 s) ⟨by decide, by decide⟩)

private theorem h41442 (s : Reads G) : Core.Red G.1 G.2 e20697 e20699 :=
  baseFull (.red_app e5402 e519 e5965 (h1156 s) ⟨by decide, by decide⟩)

private theorem h41443 (s : Reads G) : Core.Red G.1 G.2 e20698 e20700 :=
  baseFull (.red_app e20697 e20699 e557 (h41442 s) ⟨by decide, by decide⟩)

private theorem h41451 (s : Reads G) : Core.Red G.1 G.2 e20701 e20704 :=
  baseFull (.red_beta e1 e517 e5965 e20704 (by exact plugCorrect [e5965] rfl e517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41452 (s : Reads G) : Core.Red G.1 G.2 e20702 e20705 :=
  baseFull (.red_app e20701 e20704 e557 (h41451 s) ⟨by decide, by decide⟩)

private theorem h41455 (s : Reads G) : Core.Red G.1 G.2 e20705 e20706 :=
  baseFull (.red_beta e1 e20703 e557 e20706 (by exact plugCorrect [e557] rfl e20703 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41456 (s : Reads G) : Core.Red G.1 G.2 e20702 e20706 :=
  baseFull (.red_trans e20702 e20705 e20706 (h41452 s) (h41455 s) ⟨by decide, by decide⟩)

private theorem h41457 (s : Reads G) : Core.Red G.1 G.2 e20706 e20707 :=
  baseFull (.red_app e5413 e5430 e5965 (h1206 s) ⟨by decide, by decide⟩)

private theorem h41458 (s : Reads G) : Core.Red G.1 G.2 e20707 e20708 :=
  baseFull (.red_app e5430 e5448 e5965 (h1248 s) ⟨by decide, by decide⟩)

private theorem h41459 (s : Reads G) : Core.Red G.1 G.2 e20708 e20709 :=
  baseFull (.red_app e5448 e5604 e5965 (h1584 s) ⟨by decide, by decide⟩)

private theorem h41460 (s : Reads G) : Core.Red G.1 G.2 e20709 e20710 :=
  baseFull (.red_app e5604 e5609 e5965 (h1589 s) ⟨by decide, by decide⟩)

private theorem h41461 (s : Reads G) : Core.Red G.1 G.2 e20710 e20711 :=
  baseFull (.red_app e5609 e5620 e5965 (h1615 s) ⟨by decide, by decide⟩)

private theorem h41472 (s : Reads G) : Core.Red G.1 G.2 e20711 e20716 :=
  baseFull (.red_beta e1 e5619 e5965 e20716 (by exact plugCorrect [e5965] rfl e5619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41473 (s : Reads G) : Core.Red G.1 G.2 e20710 e20716 :=
  baseFull (.red_trans e20710 e20711 e20716 (h41461 s) (h41472 s) ⟨by decide, by decide⟩)

private theorem h41474 (s : Reads G) : Core.Red G.1 G.2 e20712 e20717 :=
  baseFull (.red_app e495 e5637 e5965 (h1646 s) ⟨by decide, by decide⟩)

private theorem h41475 (s : Reads G) : Core.Red G.1 G.2 e20713 e20718 :=
  baseFull (.red_app e20712 e20717 e5542 (h41474 s) ⟨by decide, by decide⟩)

private theorem h41476 (s : Reads G) : Core.Red G.1 G.2 e20714 e20719 :=
  baseFull (.red_app e20713 e20718 e500 (h41475 s) ⟨by decide, by decide⟩)

private theorem h41477 (s : Reads G) : Core.Red G.1 G.2 e20715 e20720 :=
  baseFull (.red_app e20714 e20719 e508 (h41476 s) ⟨by decide, by decide⟩)

private theorem h41478 (s : Reads G) : Core.Red G.1 G.2 e20716 e20721 :=
  baseFull (.red_app e20715 e20720 e5589 (h41477 s) ⟨by decide, by decide⟩)

private theorem h41479 (s : Reads G) : Core.Red G.1 G.2 e20717 e20722 :=
  baseFull (.red_app e5637 e5660 e5965 (h1688 s) ⟨by decide, by decide⟩)

private theorem h41499 (s : Reads G) : Core.Red G.1 G.2 e20722 e20735 :=
  baseFull (.red_beta e1 e5659 e5965 e20735 (by exact plugCorrect [e5965] rfl e5659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41500 (s : Reads G) : Core.Red G.1 G.2 e20717 e20735 :=
  baseFull (.red_trans e20717 e20722 e20735 (h41479 s) (h41499 s) ⟨by decide, by decide⟩)

private theorem h41501 (s : Reads G) : Core.Red G.1 G.2 e20718 e20736 :=
  baseFull (.red_app e20717 e20735 e5542 (h41500 s) ⟨by decide, by decide⟩)

private theorem h41510 (s : Reads G) : Core.Red G.1 G.2 e20736 e20741 :=
  baseFull (.red_beta e1 e20734 e5542 e20741 (by exact plugCorrect [e5542] rfl e20734 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41511 (s : Reads G) : Core.Red G.1 G.2 e20718 e20741 :=
  baseFull (.red_trans e20718 e20736 e20741 (h41501 s) (h41510 s) ⟨by decide, by decide⟩)

private theorem h41512 (s : Reads G) : Core.Red G.1 G.2 e20719 e20742 :=
  baseFull (.red_app e20718 e20741 e500 (h41511 s) ⟨by decide, by decide⟩)

private theorem h41520 (s : Reads G) : Core.Red G.1 G.2 e20742 e20746 :=
  baseFull (.red_beta e5645 e20740 e500 e20746 (by exact plugCorrect [e500] rfl e20740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41521 (s : Reads G) : Core.Red G.1 G.2 e20719 e20746 :=
  baseFull (.red_trans e20719 e20742 e20746 (h41512 s) (h41520 s) ⟨by decide, by decide⟩)

private theorem h41522 (s : Reads G) : Core.Red G.1 G.2 e20720 e20747 :=
  baseFull (.red_app e20719 e20746 e508 (h41521 s) ⟨by decide, by decide⟩)

private theorem h41529 (s : Reads G) : Core.Red G.1 G.2 e20747 e20751 :=
  baseFull (.red_beta e5649 e20745 e508 e20751 (by exact plugCorrect [e508] rfl e20745 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41530 (s : Reads G) : Core.Red G.1 G.2 e20720 e20751 :=
  baseFull (.red_trans e20720 e20747 e20751 (h41522 s) (h41529 s) ⟨by decide, by decide⟩)

private theorem h41531 (s : Reads G) : Core.Red G.1 G.2 e20721 e20752 :=
  baseFull (.red_app e20720 e20751 e5589 (h41530 s) ⟨by decide, by decide⟩)

private theorem h41532 (s : Reads G) : Core.Red G.1 G.2 e20726 e20753 :=
  baseFull (.red_app e1971 e5698 e20725 (h1765 s) ⟨by decide, by decide⟩)

private theorem h41533 (s : Reads G) : Core.Red G.1 G.2 e20737 e20754 :=
  baseFull (.red_app e20726 e20753 e5542 (h41532 s) ⟨by decide, by decide⟩)

private theorem h41534 (s : Reads G) : Core.Red G.1 G.2 e20744 e20755 :=
  baseFull (.red_app e20737 e20754 e20743 (h41533 s) ⟨by decide, by decide⟩)

private theorem h41535 (s : Reads G) : Core.Red G.1 G.2 e20751 e20756 :=
  baseFull (.red_app e20744 e20755 e20750 (h41534 s) ⟨by decide, by decide⟩)

private theorem h41536 (s : Reads G) : Core.Red G.1 G.2 e20752 e20757 :=
  baseFull (.red_app e20751 e20756 e5589 (h41535 s) ⟨by decide, by decide⟩)

private theorem h41564 (s : Reads G) : Core.Red G.1 G.2 e20753 e20770 :=
  baseFull (.red_beta e5415 e5697 e20725 e20770 (by exact plugCorrect [e20725] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41565 (s : Reads G) : Core.Red G.1 G.2 e20754 e20771 :=
  baseFull (.red_app e20753 e20770 e5542 (h41564 s) ⟨by decide, by decide⟩)

private theorem h41572 (s : Reads G) : Core.Red G.1 G.2 e20771 e20774 :=
  baseFull (.red_beta e1 e20769 e5542 e20774 (by exact plugCorrect [e5542] rfl e20769 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41573 (s : Reads G) : Core.Red G.1 G.2 e20754 e20774 :=
  baseFull (.red_trans e20754 e20771 e20774 (h41565 s) (h41572 s) ⟨by decide, by decide⟩)

private theorem h41574 (s : Reads G) : Core.Red G.1 G.2 e20755 e20775 :=
  baseFull (.red_app e20754 e20774 e20743 (h41573 s) ⟨by decide, by decide⟩)

private theorem h41585 (s : Reads G) : Core.Red G.1 G.2 e20775 e20779 :=
  baseFull (.red_beta e20758 e20773 e20743 e20779 (by exact plugCorrect [e20743] rfl e20773 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41586 (s : Reads G) : Core.Red G.1 G.2 e20755 e20779 :=
  baseFull (.red_trans e20755 e20775 e20779 (h41574 s) (h41585 s) ⟨by decide, by decide⟩)

private theorem h41587 (s : Reads G) : Core.Red G.1 G.2 e20756 e20780 :=
  baseFull (.red_app e20755 e20779 e20750 (h41586 s) ⟨by decide, by decide⟩)

private theorem h41600 (s : Reads G) : Core.Red G.1 G.2 e20780 e20785 :=
  baseFull (.red_beta e20760 e20778 e20750 e20785 (by exact plugCorrect [e20750] rfl e20778 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41613 (s : Reads G) : Core.Red G.1 G.2 e20785 e20789 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e20725) (z := e20743) (s := e20783) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h41634 (s : Reads G) : Core.Red G.1 G.2 e20786 e20799 :=
  baseFull (.red_beta e5415 e5557 e20725 e20799 (by exact plugCorrect [e20725] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41635 (s : Reads G) : Core.Red G.1 G.2 e20787 e20800 :=
  baseFull (.red_app e20786 e20799 e20743 (h41634 s) ⟨by decide, by decide⟩)

private theorem h41649 (s : Reads G) : Core.Red G.1 G.2 e20800 e20805 :=
  baseFull (.red_beta e20758 e20798 e20743 e20805 (by exact plugCorrect [e20743] rfl e20798 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41650 (s : Reads G) : Core.Red G.1 G.2 e20787 e20805 :=
  baseFull (.red_trans e20787 e20800 e20805 (h41635 s) (h41649 s) ⟨by decide, by decide⟩)

private theorem h41651 (s : Reads G) : Core.Red G.1 G.2 e20788 e20806 :=
  baseFull (.red_app e20787 e20805 e20783 (h41650 s) ⟨by decide, by decide⟩)

private theorem h41662 (s : Reads G) : Core.Red G.1 G.2 e20806 e20810 :=
  baseFull (.red_beta e20792 e20804 e20783 e20810 (by exact plugCorrect [e20783] rfl e20804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41663 (s : Reads G) : Core.Red G.1 G.2 e20788 e20810 :=
  baseFull (.red_trans e20788 e20806 e20810 (h41651 s) (h41662 s) ⟨by decide, by decide⟩)

private theorem h41664 (s : Reads G) : Core.Red G.1 G.2 e20789 e20811 :=
  baseFull (.red_app e20788 e20810 e683 (h41663 s) ⟨by decide, by decide⟩)

private theorem h41670 (s : Reads G) : Core.Red G.1 G.2 e20811 e20814 :=
  baseFull (.red_beta e1 e20809 e683 e20814 (by exact plugCorrect [e683] rfl e20809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41676 (s : Reads G) : Core.Red G.1 G.2 e20812 e20817 :=
  baseFull (.red_beta e1 e20782 e683 e20817 (by exact plugCorrect [e683] rfl e20782 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41677 (s : Reads G) : Core.Red G.1 G.2 e20814 e20818 :=
  baseFull (.red_app e20812 e20817 e20813 (h41676 s) ⟨by decide, by decide⟩)

private theorem h41679 (s : Reads G) : Core.Red G.1 G.2 e20818 e20816 :=
  baseFull (.red_beta e20815 e20816 e20813 e20816 (by exact plugCorrect [e20813] rfl e20816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41682 (s : Reads G) : Core.Red G.1 G.2 e20816 e20819 :=
  baseFull (.red_beta e1 e20749 e683 e20819 (by exact plugCorrect [e683] rfl e20749 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41689 (s : Reads G) : Core.Red G.1 G.2 e20748 e20823 :=
  baseFull (.red_beta e1 e507 e5965 e20823 (by exact plugCorrect [e5965] rfl e507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41690 (s : Reads G) : Core.Red G.1 G.2 e20819 e20824 :=
  baseFull (.red_app e20748 e20823 e683 (h41689 s) ⟨by decide, by decide⟩)

private theorem h41693 (s : Reads G) : Core.Red G.1 G.2 e20824 e20825 :=
  baseFull (.red_beta e1 e20822 e683 e20825 (by exact plugCorrect [e683] rfl e20822 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41694 (s : Reads G) : Core.Red G.1 G.2 e20819 e20825 :=
  baseFull (.red_trans e20819 e20824 e20825 (h41690 s) (h41693 s) ⟨by decide, by decide⟩)

private theorem h41695 (s : Reads G) : Core.Red G.1 G.2 e20816 e20825 :=
  baseFull (.red_trans e20816 e20819 e20825 (h41682 s) (h41694 s) ⟨by decide, by decide⟩)

private theorem h41696 (s : Reads G) : Core.Red G.1 G.2 e20818 e20825 :=
  baseFull (.red_trans e20818 e20816 e20825 (h41679 s) (h41695 s) ⟨by decide, by decide⟩)

private theorem h41697 (s : Reads G) : Core.Red G.1 G.2 e20814 e20825 :=
  baseFull (.red_trans e20814 e20818 e20825 (h41677 s) (h41696 s) ⟨by decide, by decide⟩)

private theorem h41698 (s : Reads G) : Core.Red G.1 G.2 e20811 e20825 :=
  baseFull (.red_trans e20811 e20814 e20825 (h41670 s) (h41697 s) ⟨by decide, by decide⟩)

private theorem h41699 (s : Reads G) : Core.Red G.1 G.2 e20789 e20825 :=
  baseFull (.red_trans e20789 e20811 e20825 (h41664 s) (h41698 s) ⟨by decide, by decide⟩)

private theorem h41700 (s : Reads G) : Core.Red G.1 G.2 e20785 e20825 :=
  baseFull (.red_trans e20785 e20789 e20825 (h41613 s) (h41699 s) ⟨by decide, by decide⟩)

private theorem h41701 (s : Reads G) : Core.Red G.1 G.2 e20780 e20825 :=
  baseFull (.red_trans e20780 e20785 e20825 (h41600 s) (h41700 s) ⟨by decide, by decide⟩)

private theorem h41702 (s : Reads G) : Core.Red G.1 G.2 e20756 e20825 :=
  baseFull (.red_trans e20756 e20780 e20825 (h41587 s) (h41701 s) ⟨by decide, by decide⟩)

private theorem h41703 (s : Reads G) : Core.Red G.1 G.2 e20757 e20826 :=
  baseFull (.red_app e20756 e20825 e5589 (h41702 s) ⟨by decide, by decide⟩)

private theorem h41707 (s : Reads G) : Core.Red G.1 G.2 e20826 e20828 :=
  baseFull (.red_beta e5611 e20821 e5589 e20828 (by exact plugCorrect [e5589] rfl e20821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41708 (s : Reads G) : Core.Red G.1 G.2 e20757 e20828 :=
  baseFull (.red_trans e20757 e20826 e20828 (h41703 s) (h41707 s) ⟨by decide, by decide⟩)

private theorem h41709 (s : Reads G) : Core.Red G.1 G.2 e20827 e20829 :=
  baseFull (.red_app e5773 e5515 e5965 (h1981 s) ⟨by decide, by decide⟩)

private theorem h41710 (s : Reads G) : Core.Red G.1 G.2 e20829 e20830 :=
  baseFull (.red_app e5515 e5790 e5965 (h1984 s) ⟨by decide, by decide⟩)

private theorem h41711 (s : Reads G) : Core.Red G.1 G.2 e20830 e20831 :=
  baseFull (.red_app e5790 e5800 e5965 (h2011 s) ⟨by decide, by decide⟩)

private theorem h41718 (s : Reads G) : Core.Red G.1 G.2 e20831 e20835 :=
  baseFull (.red_beta e1 e5799 e5965 e20835 (by exact plugCorrect [e5965] rfl e5799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41719 (s : Reads G) : Core.Red G.1 G.2 e20830 e20835 :=
  baseFull (.red_trans e20830 e20831 e20835 (h41711 s) (h41718 s) ⟨by decide, by decide⟩)

private theorem h41720 (s : Reads G) : Core.Red G.1 G.2 e20832 e20836 :=
  baseFull (.red_app e20712 e20717 e339 (h41474 s) ⟨by decide, by decide⟩)

private theorem h41721 (s : Reads G) : Core.Red G.1 G.2 e20833 e20837 :=
  baseFull (.red_app e20832 e20836 e500 (h41720 s) ⟨by decide, by decide⟩)

private theorem h41722 (s : Reads G) : Core.Red G.1 G.2 e20834 e20838 :=
  baseFull (.red_app e20833 e20837 e508 (h41721 s) ⟨by decide, by decide⟩)

private theorem h41723 (s : Reads G) : Core.Red G.1 G.2 e20835 e20839 :=
  baseFull (.red_app e20834 e20838 e5462 (h41722 s) ⟨by decide, by decide⟩)

private theorem h41724 (s : Reads G) : Core.Red G.1 G.2 e20836 e20840 :=
  baseFull (.red_app e20717 e20735 e339 (h41500 s) ⟨by decide, by decide⟩)

private theorem h41733 (s : Reads G) : Core.Red G.1 G.2 e20840 e20845 :=
  baseFull (.red_beta e1 e20734 e339 e20845 (by exact plugCorrect [e339] rfl e20734 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41734 (s : Reads G) : Core.Red G.1 G.2 e20836 e20845 :=
  baseFull (.red_trans e20836 e20840 e20845 (h41724 s) (h41733 s) ⟨by decide, by decide⟩)

private theorem h41735 (s : Reads G) : Core.Red G.1 G.2 e20837 e20846 :=
  baseFull (.red_app e20836 e20845 e500 (h41734 s) ⟨by decide, by decide⟩)

private theorem h41740 (s : Reads G) : Core.Red G.1 G.2 e20846 e20849 :=
  baseFull (.red_beta e5645 e20844 e500 e20849 (by exact plugCorrect [e500] rfl e20844 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41741 (s : Reads G) : Core.Red G.1 G.2 e20837 e20849 :=
  baseFull (.red_trans e20837 e20846 e20849 (h41735 s) (h41740 s) ⟨by decide, by decide⟩)

private theorem h41742 (s : Reads G) : Core.Red G.1 G.2 e20838 e20850 :=
  baseFull (.red_app e20837 e20849 e508 (h41741 s) ⟨by decide, by decide⟩)

private theorem h41745 (s : Reads G) : Core.Red G.1 G.2 e20850 e20851 :=
  baseFull (.red_beta e5649 e20848 e508 e20851 (by exact plugCorrect [e508] rfl e20848 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41746 (s : Reads G) : Core.Red G.1 G.2 e20838 e20851 :=
  baseFull (.red_trans e20838 e20850 e20851 (h41742 s) (h41745 s) ⟨by decide, by decide⟩)

private theorem h41747 (s : Reads G) : Core.Red G.1 G.2 e20839 e20852 :=
  baseFull (.red_app e20838 e20851 e5462 (h41746 s) ⟨by decide, by decide⟩)

private theorem h41748 (s : Reads G) : Core.Red G.1 G.2 e20841 e20853 :=
  baseFull (.red_app e20726 e20753 e339 (h41532 s) ⟨by decide, by decide⟩)

private theorem h41749 (s : Reads G) : Core.Red G.1 G.2 e20847 e20854 :=
  baseFull (.red_app e20841 e20853 e20743 (h41748 s) ⟨by decide, by decide⟩)

private theorem h41750 (s : Reads G) : Core.Red G.1 G.2 e20851 e20855 :=
  baseFull (.red_app e20847 e20854 e20750 (h41749 s) ⟨by decide, by decide⟩)

private theorem h41751 (s : Reads G) : Core.Red G.1 G.2 e20852 e20856 :=
  baseFull (.red_app e20851 e20855 e5462 (h41750 s) ⟨by decide, by decide⟩)

private theorem h41752 (s : Reads G) : Core.Red G.1 G.2 e20853 e20857 :=
  baseFull (.red_app e20753 e20770 e339 (h41564 s) ⟨by decide, by decide⟩)

private theorem h41759 (s : Reads G) : Core.Red G.1 G.2 e20857 e20860 :=
  baseFull (.red_beta e1 e20769 e339 e20860 (by exact plugCorrect [e339] rfl e20769 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41760 (s : Reads G) : Core.Red G.1 G.2 e20853 e20860 :=
  baseFull (.red_trans e20853 e20857 e20860 (h41752 s) (h41759 s) ⟨by decide, by decide⟩)

private theorem h41761 (s : Reads G) : Core.Red G.1 G.2 e20854 e20861 :=
  baseFull (.red_app e20853 e20860 e20743 (h41760 s) ⟨by decide, by decide⟩)

private theorem h41765 (s : Reads G) : Core.Red G.1 G.2 e20861 e20863 :=
  baseFull (.red_beta e20758 e20859 e20743 e20863 (by exact plugCorrect [e20743] rfl e20859 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41766 (s : Reads G) : Core.Red G.1 G.2 e20854 e20863 :=
  baseFull (.red_trans e20854 e20861 e20863 (h41761 s) (h41765 s) ⟨by decide, by decide⟩)

private theorem h41767 (s : Reads G) : Core.Red G.1 G.2 e20855 e20864 :=
  baseFull (.red_app e20854 e20863 e20750 (h41766 s) ⟨by decide, by decide⟩)

private theorem h41770 (s : Reads G) : Core.Red G.1 G.2 e20864 e20865 :=
  baseFull (.red_beta e20760 e20862 e20750 e20865 (by exact plugCorrect [e20750] rfl e20862 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41777 (s : Reads G) : Core.Red G.1 G.2 e20865 e20868 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e20725) (z := e20743) (s := e20783) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h41781 (s : Reads G) : Core.Red G.1 G.2 e20866 e20870 :=
  baseFull (.red_beta e5415 e5777 e20725 e20870 (by exact plugCorrect [e20725] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41782 (s : Reads G) : Core.Red G.1 G.2 e20867 e20871 :=
  baseFull (.red_app e20866 e20870 e20743 (h41781 s) ⟨by decide, by decide⟩)

private theorem h41784 (s : Reads G) : Core.Red G.1 G.2 e20871 e20872 :=
  baseFull (.red_beta e20758 e20869 e20743 e20872 (by exact plugCorrect [e20743] rfl e20869 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41785 (s : Reads G) : Core.Red G.1 G.2 e20867 e20872 :=
  baseFull (.red_trans e20867 e20871 e20872 (h41782 s) (h41784 s) ⟨by decide, by decide⟩)

private theorem h41786 (s : Reads G) : Core.Red G.1 G.2 e20868 e20873 :=
  baseFull (.red_app e20867 e20872 e20783 (h41785 s) ⟨by decide, by decide⟩)

private theorem h41788 (s : Reads G) : Core.Red G.1 G.2 e20873 e20743 :=
  baseFull (.red_beta e20792 e20743 e20783 e20743 (by exact plugCorrect [e20783] rfl e20743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41791 (s : Reads G) : Core.Red G.1 G.2 e20743 e20874 :=
  baseFull (.red_beta e1 e499 e5965 e20874 (by exact plugCorrect [e5965] rfl e499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41792 (s : Reads G) : Core.Red G.1 G.2 e20873 e20874 :=
  baseFull (.red_trans e20873 e20743 e20874 (h41788 s) (h41791 s) ⟨by decide, by decide⟩)

private theorem h41793 (s : Reads G) : Core.Red G.1 G.2 e20868 e20874 :=
  baseFull (.red_trans e20868 e20873 e20874 (h41786 s) (h41792 s) ⟨by decide, by decide⟩)

private theorem h41794 (s : Reads G) : Core.Red G.1 G.2 e20865 e20874 :=
  baseFull (.red_trans e20865 e20868 e20874 (h41777 s) (h41793 s) ⟨by decide, by decide⟩)

private theorem h41795 (s : Reads G) : Core.Red G.1 G.2 e20864 e20874 :=
  baseFull (.red_trans e20864 e20865 e20874 (h41770 s) (h41794 s) ⟨by decide, by decide⟩)

private theorem h41796 (s : Reads G) : Core.Red G.1 G.2 e20855 e20874 :=
  baseFull (.red_trans e20855 e20864 e20874 (h41767 s) (h41795 s) ⟨by decide, by decide⟩)

private theorem h41797 (s : Reads G) : Core.Red G.1 G.2 e20856 e20875 :=
  baseFull (.red_app e20855 e20874 e5462 (h41796 s) ⟨by decide, by decide⟩)

private theorem h41799 (s : Reads G) : Core.Red G.1 G.2 e20875 e5965 :=
  baseFull (.red_beta e498 e5965 e5462 e5965 (by exact plugCorrect [e5462] rfl e5965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41800 (s : Reads G) : Core.Red G.1 G.2 e20856 e5965 :=
  baseFull (.red_trans e20856 e20875 e5965 (h41797 s) (h41799 s) ⟨by decide, by decide⟩)

private theorem h41803 (s : Reads G) : Core.DefEq G.1 G.2 e20856 e5965 true :=
  baseFull (.defeq_red e20856 e5965 e5965 true true false (h41800 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5965 [] (by repeat' first | exact .spine_head _ (fun _ _ h => nomatch h) | apply Spine.spine_app) trivial) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41804 (s : Reads G) : Core.DefEq G.1 G.2 e20852 e5965 true :=
  baseFull (.defeq_red e20852 e20856 e5965 true true true (h41751 s) (fun _ => h41803 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41805 (s : Reads G) : Core.DefEq G.1 G.2 e20839 e5965 true :=
  baseFull (.defeq_red e20839 e20852 e5965 true true true (h41747 s) (fun _ => h41804 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41806 (s : Reads G) : Core.DefEq G.1 G.2 e20835 e5965 true :=
  baseFull (.defeq_red e20835 e20839 e5965 true true true (h41723 s) (fun _ => h41805 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41807 (s : Reads G) : Core.DefEq G.1 G.2 e20830 e5965 true :=
  baseFull (.defeq_red e20830 e20835 e5965 true true true (h41719 s) (fun _ => h41806 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41808 (s : Reads G) : Core.DefEq G.1 G.2 e20829 e5965 true :=
  baseFull (.defeq_red e20829 e20830 e5965 true true true (h41710 s) (fun _ => h41807 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41809 (s : Reads G) : Core.DefEq G.1 G.2 e20827 e5965 true :=
  baseFull (.defeq_red e20827 e20829 e5965 true true true (h41709 s) (fun _ => h41808 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41810 (s : Reads G) : Core.DefEq G.1 G.2 e20828 e9207 true :=
  baseFull (.defeq_app_ev e37 e20827 e37 e5965 e20828 e9207 true true (fun h => (h rfl).elim) (fun _ => h41809 s) (by simp [congruenceSides,primitiveClass,s.recf.succClass,safePremise]) ⟨by decide,by decide,.inr rfl⟩)

private theorem h41811 (s : Reads G) : Core.DefEq G.1 G.2 e20757 e9207 true :=
  baseFull (.defeq_red e20757 e20828 e9207 true true true (h41708 s) (fun _ => h41810 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41812 (s : Reads G) : Core.DefEq G.1 G.2 e20752 e9207 true :=
  baseFull (.defeq_red e20752 e20757 e9207 true true true (h41536 s) (fun _ => h41811 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41813 (s : Reads G) : Core.DefEq G.1 G.2 e20721 e9207 true :=
  baseFull (.defeq_red e20721 e20752 e9207 true true true (h41531 s) (fun _ => h41812 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41814 (s : Reads G) : Core.DefEq G.1 G.2 e20716 e9207 true :=
  baseFull (.defeq_red e20716 e20721 e9207 true true true (h41478 s) (fun _ => h41813 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41815 (s : Reads G) : Core.DefEq G.1 G.2 e20710 e9207 true :=
  baseFull (.defeq_red e20710 e20716 e9207 true true true (h41473 s) (fun _ => h41814 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41816 (s : Reads G) : Core.DefEq G.1 G.2 e20709 e9207 true :=
  baseFull (.defeq_red e20709 e20710 e9207 true true true (h41460 s) (fun _ => h41815 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41817 (s : Reads G) : Core.DefEq G.1 G.2 e20708 e9207 true :=
  baseFull (.defeq_red e20708 e20709 e9207 true true true (h41459 s) (fun _ => h41816 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41818 (s : Reads G) : Core.DefEq G.1 G.2 e20707 e9207 true :=
  baseFull (.defeq_red e20707 e20708 e9207 true true true (h41458 s) (fun _ => h41817 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41819 (s : Reads G) : Core.DefEq G.1 G.2 e20706 e9207 true :=
  baseFull (.defeq_red e20706 e20707 e9207 true true true (h41457 s) (fun _ => h41818 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41820 (s : Reads G) : Core.DefEq G.1 G.2 e20702 e9207 true :=
  baseFull (.defeq_red e20702 e20706 e9207 true true true (h41456 s) (fun _ => h41819 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h41821 (s : Reads G) : Core.DefEq G.1 G.2 e20700 e9207 false :=
  baseFull (.defeq_delta_nat 50 0 e518 e334 e20700 e9207 e9207 e9207 [e5965,e557] false false (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) rfl (by decide) (fun _ => relax (h41820 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.recf.succClass,Expr.fvb,Expr.lbr]) (by simp [primitiveClass,s.recf.succClass]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h41822 (s : Reads G) : Core.DefEq G.1 G.2 e20698 e9207 false :=
  baseFull (.defeq_red e20698 e20700 e9207 false false true (h41443 s) (fun _ => h41821 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41823 (s : Reads G) : Core.DefEq G.1 G.2 e20696 e9207 false :=
  baseFull (.defeq_red e20696 e20698 e9207 false false true (h41441 s) (fun _ => h41822 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41824 (s : Reads G) : Core.DefEq G.1 G.2 e20694 e9207 false :=
  baseFull (.defeq_red e20694 e20696 e9207 false false true (h41439 s) (fun _ => h41823 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41825 (s : Reads G) : Core.DefEq G.1 G.2 e20688 e9207 false :=
  baseFull (.defeq_red e20688 e20694 e9207 false false true (h41437 s) (fun _ => h41824 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41826 (s : Reads G) : Core.DefEq G.1 G.2 e20686 e9207 false :=
  baseFull (.defeq_red e20686 e20688 e9207 false false true (h41425 s) (fun _ => h41825 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41827 (s : Reads G) : Core.DefEq G.1 G.2 e20608 e9207 false :=
  baseFull (.defeq_red e20608 e20686 e9207 false false true (h41423 s) (fun _ => h41826 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41828 (s : Reads G) : Core.DefEq G.1 G.2 e9207 e20608 false :=
  baseFull (.defeq_symm e9207 e20608 false false (h41827 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41834 (s : Reads G) : Core.DefEq G.1 G.2 e20684 e20683 false :=
  baseFull (.defeq_app e11469 e9207 e11469 e20608 false false (fun h => (h rfl).elim) (fun _ => h41828 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e4964,e9207]) s.elim100 s.plain100) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e4964,e20608]) s.elim100 s.plain100) ⟨by decide,by decide,.inl rfl⟩)

private theorem h41835 (s : Reads G) : Core.DefEq G.1 G.2 e20681 e20683 false :=
  baseFull (.defeq_red e20681 e20684 e20683 false false true (h41421 s) (fun _ => h41834 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41836 (s : Reads G) : Core.DefEq G.1 G.2 e20683 e20681 false :=
  baseFull (.defeq_symm e20683 e20681 false false (h41835 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41837 (s : Reads G) : Core.DefEq G.1 G.2 e20682 e20681 false :=
  baseFull (.defeq_red e20682 e20683 e20681 false false true (h41420 s) (fun _ => h41836 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41838 (s : Reads G) : Core.DefEq G.1 G.2 e20679 e20681 false :=
  baseFull (.defeq_red e20679 e20682 e20681 false false true (h41419 s) (fun _ => h41837 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41839 (s : Reads G) : Core.DefEq G.1 G.2 e20681 e20679 false :=
  baseFull (.defeq_symm e20681 e20679 false false (h41838 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41840 (s : Reads G) : Core.DefEq G.1 G.2 e20680 e20679 false :=
  baseFull (.defeq_red e20680 e20681 e20679 false false true (h41418 s) (fun _ => h41839 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41841 (s : Reads G) : Core.DefEq G.1 G.2 e11659 e20679 false :=
  baseFull (.defeq_red e11659 e20680 e20679 false false true (h41417 s) (fun _ => h41840 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41842 (s : Reads G) : Core.DefEq G.1 G.2 e20679 e11659 false :=
  baseFull (.defeq_symm e20679 e11659 false false (h41841 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41843 (s : Reads G) : Core.DefEq G.1 G.2 e20609 e11659 false :=
  baseFull (.defeq_red e20609 e20679 e11659 false false true (h41416 s) (fun _ => h41842 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h41845 (s : Reads G) : Core.Check G.1 G.2 e20665 e6610 :=
  baseFull (.check_app_open e20648 e20664 e20678 e11659 e6610 e20609 e6610 (h41414 s) (.inl rfl) (h41415 s) (fun _ => h41843 s) trivial (by exact plugCorrect [e20664] rfl e6610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41847 (s : Reads G) : Core.Check G.1 G.2 e20666 e20610 :=
  baseFull (.check_app e20661 e20665 e20676 e6610 e20610 e6610 e20610 (h41409 s) (.inl rfl) (h41845 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20665] rfl e20610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41849 (s : Reads G) : Core.Check G.1 G.2 e20663 e20611 :=
  baseFull (.check_lam e20609 e20662 e20666 e20610 e20610 e9 5 Level.zero (by decide) (by exact plugCorrect [e20664] rfl e20662 0 (by decide)) (h41286 s) (.inl rfl) (h41847 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41851 (s : Reads G) : Core.Check G.1 G.2 e20659 e20612 :=
  baseFull (.check_lam e15982 e20658 e20663 e20611 e20611 e9 4 Level.zero (by decide) (by exact plugCorrect [e16011] rfl e20658 0 (by decide)) (h29435 s) (.inl rfl) (h41849 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41853 (s : Reads G) : Core.Check G.1 G.2 e20653 e20613 :=
  baseFull (.check_lam e15980 e20652 e20659 e20612 e20612 e9 3 Level.zero (by decide) (by exact plugCorrect [e16006] rfl e20652 0 (by decide)) (h29432 s) (.inl rfl) (h41851 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41866 (s : Reads G) : Core.Check G.1 G.2 e20645 e20606 :=
  baseFull (.check_lam e1 e20644 e20653 e20613 e20605 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e20644 0 (by decide)) (h1 s) (.inl rfl) (h41853 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41878 (s : Reads G) : Core.Check G.1 G.2 e20632 e20601 :=
  baseFull (.check_lam e1 e20631 e20645 e20606 e20600 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20631 0 (by decide)) (h1 s) (.inl rfl) (h41866 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41894 (s : Reads G) : Core.Check G.1 G.2 e3635 e3614 :=
  baseFull (.check_lam e1 e3634 e20632 e20601 e3613 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3634 0 (by decide)) (h1 s) (.inl rfl) (h41878 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3614
def declValue : Expr := e3635
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div_rec_fuel_lemma"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h41294 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h41894 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 335 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "And") "intro")
  | 100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HAdd") "hAdd")
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 979 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div_rec_lemma")
  | 1001 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_lt_succ")
  | 980 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_of_lt_of_le")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 96 => (ConLeche.Name.str .anonymous "instAddNat")
  | 101 => (ConLeche.Name.str .anonymous "instHAdd")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 189).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 189)) := by decide

end VLean.TermAdmission.NatProofNatDivRecFuelLemma
