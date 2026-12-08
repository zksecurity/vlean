/- Subtraction and successor subtraction in the exported division proof closure.
   Each point checks the recorded rule derivation and the exact exported value. -/
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatSub_le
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
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e257 : Expr := (Expr.pi e256 e256)
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e346 : Expr := (Expr.pi e1 e345)
private abbrev e347 : Expr := (Expr.pi e344 e346)
private abbrev e348 : Expr := (Expr.pi e340 e347)
private abbrev e349 : Expr := (Expr.pi e335 e348)
private abbrev e359 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e377 : Expr := (Expr.app e359 e90)
private abbrev e378 : Expr := (Expr.app e370 e7)
private abbrev e379 : Expr := (Expr.app e377 e378)
private abbrev e380 : Expr := (Expr.pi e373 e379)
private abbrev e381 : Expr := (Expr.pi e1 e380)
private abbrev e382 : Expr := (Expr.pi e335 e381)
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e2079 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2109 : Expr := (Expr.app e2079 e8)
private abbrev e2110 : Expr := (Expr.app e2109 e7)
private abbrev e2111 : Expr := (Expr.app e2110 e5)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e2112 : Expr := (Expr.pi e2111 e271)
private abbrev e2113 : Expr := (Expr.pi e261 e2112)
private abbrev e2114 : Expr := (Expr.pi e255 e2113)
private abbrev e2115 : Expr := (Expr.pi e2 e2114)
private abbrev e2121 : Expr := (Expr.const 102 [(Level.param 0)])
private abbrev e2138 : Expr := (Expr.app e2121 e5)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e307 : Expr := (Expr.pi e7 e306)
private abbrev e2139 : Expr := (Expr.pi e2138 e307)
private abbrev e2140 : Expr := (Expr.pi e2 e2139)
private abbrev e2144 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2145 : Expr := (Expr.app e2144 e7)
private abbrev e2146 : Expr := (Expr.app e2145 e7)
private abbrev e2147 : Expr := (Expr.app e2146 e7)
private abbrev e2148 : Expr := (Expr.pi e2138 e2147)
private abbrev e2149 : Expr := (Expr.pi e2 e2148)
private abbrev e2164 : Expr := (Expr.const 102 [Level.zero])
private abbrev e2165 : Expr := (Expr.app e2164 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e434 : Expr := (Expr.lam e1 e36)
private abbrev e438 : Expr := (Expr.app e437 e434)
private abbrev e439 : Expr := (Expr.app e438 e5)
private abbrev e440 : Expr := (Expr.pi e439 e36)
private abbrev e441 : Expr := (Expr.pi e1 e440)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2168 : Expr := (Expr.app e345 e686)
private abbrev e2169 : Expr := (Expr.pi e1 e2168)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e446 : Expr := (Expr.app e123 e445)
private abbrev e447 : Expr := (Expr.pi e1 e446)
private abbrev e448 : Expr := (Expr.pi e1 e447)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e451 : Expr := (Expr.pi e448 e450)
private abbrev e2170 : Expr := (Expr.pi e2169 e451)
private abbrev e2171 : Expr := (Expr.pi e1 e2170)
private abbrev e2172 : Expr := (Expr.pi e1 e2171)
private abbrev e2173 : Expr := (Expr.pi e442 e2172)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e2690 : Expr := (Expr.app e88 e8)
private abbrev e2691 : Expr := (Expr.pi e665 e2690)
private abbrev e2692 : Expr := (Expr.pi e665 e2691)
private abbrev e2693 : Expr := (Expr.pi e1 e2692)
private abbrev e2694 : Expr := (Expr.pi e1 e2693)
private abbrev e2695 : Expr := (Expr.pi e1 e2694)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e3373 : Expr := (Expr.app e2839 e5)
private abbrev e3374 : Expr := (Expr.pi e1 e3373)
private abbrev e2203 : Expr := (Expr.const 37 [])
private abbrev e3275 : Expr := (Expr.app e2203 e5)
private abbrev e3383 : Expr := (Expr.app e33 e3275)
private abbrev e3384 : Expr := (Expr.app e3383 e5)
private abbrev e3385 : Expr := (Expr.pi e1 e3384)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e258 : Expr := (Expr.lam e256 e5)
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
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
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
private abbrev e2116 : Expr := (Expr.proj 107 0 e5)
private abbrev e2117 : Expr := (Expr.lam e2111 e2116)
private abbrev e2118 : Expr := (Expr.lam e261 e2117)
private abbrev e2119 : Expr := (Expr.lam e255 e2118)
private abbrev e2120 : Expr := (Expr.lam e2 e2119)
private abbrev e2141 : Expr := (Expr.proj 102 0 e5)
private abbrev e2142 : Expr := (Expr.lam e2138 e2141)
private abbrev e2143 : Expr := (Expr.lam e2 e2142)
private abbrev e2150 : Expr := (Expr.const 108 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2151 : Expr := (Expr.app e2150 e7)
private abbrev e2152 : Expr := (Expr.app e2151 e7)
private abbrev e2153 : Expr := (Expr.app e2152 e7)
private abbrev e2154 : Expr := (Expr.const 105 [(Level.param 0)])
private abbrev e2155 : Expr := (Expr.app e2154 e45)
private abbrev e2156 : Expr := (Expr.app e2155 e8)
private abbrev e2157 : Expr := (Expr.app e2156 e7)
private abbrev e2158 : Expr := (Expr.app e2157 e5)
private abbrev e2159 : Expr := (Expr.lam e8 e2158)
private abbrev e2160 : Expr := (Expr.lam e7 e2159)
private abbrev e2161 : Expr := (Expr.app e2153 e2160)
private abbrev e2162 : Expr := (Expr.lam e2138 e2161)
private abbrev e2163 : Expr := (Expr.lam e2 e2162)
private abbrev e2166 : Expr := (Expr.const 103 [Level.zero])
private abbrev e2167 : Expr := (Expr.app e2166 e1)
private abbrev e2218 : Expr := (Expr.const 39 [])
private abbrev e2219 : Expr := (Expr.app e2167 e2218)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e435 : Expr := (Expr.app e433 e434)
private abbrev e436 : Expr := (Expr.app e435 e5)
private abbrev e2213 : Expr := (Expr.const 38 [])
private abbrev e2214 : Expr := (Expr.app e436 e2213)
private abbrev e2215 : Expr := (Expr.app e2214 e7)
private abbrev e2216 : Expr := (Expr.lam e1 e2215)
private abbrev e2217 : Expr := (Expr.lam e1 e2216)
private abbrev e2178 : Expr := (Expr.const 40 [(Level.succ Level.zero)])
private abbrev e492 : Expr := (Expr.pi e439 e1)
private abbrev e493 : Expr := (Expr.lam e1 e492)
private abbrev e494 : Expr := (Expr.lam e1 e493)
private abbrev e2179 : Expr := (Expr.app e2178 e494)
private abbrev e2180 : Expr := (Expr.app e2179 e5)
private abbrev e2181 : Expr := (Expr.app e2180 e8)
private abbrev e2182 : Expr := (Expr.app e438 e686)
private abbrev e2183 : Expr := (Expr.lam e2182 e7)
private abbrev e2184 : Expr := (Expr.lam e1 e2183)
private abbrev e2185 : Expr := (Expr.app e2181 e2184)
private abbrev e502 : Expr := (Expr.app e438 e445)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e2204 : Expr := (Expr.app e2203 e504)
private abbrev e2205 : Expr := (Expr.lam e502 e2204)
private abbrev e2206 : Expr := (Expr.lam e1 e2205)
private abbrev e2207 : Expr := (Expr.lam e1 e2206)
private abbrev e2208 : Expr := (Expr.app e2185 e2207)
private abbrev e2209 : Expr := (Expr.app e2208 e7)
private abbrev e2210 : Expr := (Expr.lam e1 e2209)
private abbrev e2211 : Expr := (Expr.lam e439 e2210)
private abbrev e2212 : Expr := (Expr.lam e1 e2211)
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
private abbrev e2174 : Expr := (Expr.lam e2169 e486)
private abbrev e2175 : Expr := (Expr.lam e1 e2174)
private abbrev e2176 : Expr := (Expr.lam e1 e2175)
private abbrev e2177 : Expr := (Expr.lam e442 e2176)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5281 : Expr := (Expr.app e5280 e0)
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
private abbrev e5432 : Expr := (Expr.app e434 e7)
private abbrev e5433 : Expr := (Expr.pi e439 e5432)
private abbrev e5434 : Expr := (Expr.pi e1 e5433)
private abbrev e5435 : Expr := (Expr.app e5420 e434)
private abbrev e5436 : Expr := (Expr.app e5435 e7)
private abbrev e5437 : Expr := (Expr.app e5436 e5)
private abbrev e5438 : Expr := (Expr.proj 7 0 e5437)
private abbrev e5439 : Expr := (Expr.lam e5434 e5438)
private abbrev e5440 : Expr := (Expr.lam e1 e5439)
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
private abbrev e5564 : Expr := (Expr.app e5488 e339)
private abbrev e5565 : Expr := (Expr.app e5488 e5)
private abbrev e5566 : Expr := (Expr.app e5488 e40)
private abbrev e5567 : Expr := (Expr.pi e5565 e5566)
private abbrev e5568 : Expr := (Expr.pi e1 e5567)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e5569 : Expr := (Expr.app e5489 e8)
private abbrev e5570 : Expr := (Expr.app e5569 e7)
private abbrev e5571 : Expr := (Expr.app e5570 e5)
private abbrev e5572 : Expr := (Expr.app e771 e5571)
private abbrev e5573 : Expr := (Expr.lam e1 e5572)
private abbrev e5574 : Expr := (Expr.lam e5568 e5573)
private abbrev e5575 : Expr := (Expr.lam e5564 e5574)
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
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5783 : Expr := (Expr.lam e5568 e7)
private abbrev e5784 : Expr := (Expr.lam e5564 e5783)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e5780 : Expr := (Expr.app e5779 e5488)
private abbrev e2782 : Expr := (Expr.const 981 [])
private abbrev e18667 : Expr := (Expr.app e494 e4964)
private abbrev e18668 : Expr := (Expr.app e18667 e5)
private abbrev e18669 : Expr := (Expr.lam e1 e18668)
private abbrev e18697 : Expr := (Expr.app e5698 e18669)
private abbrev e18670 : Expr := (Expr.app e1971 e18669)
private abbrev e18702 : Expr := (Expr.app e18669 e339)
private abbrev e18703 : Expr := (Expr.app e18669 e445)
private abbrev e18704 : Expr := (Expr.pi e1 e18703)
private abbrev e18705 : Expr := (Expr.app e5450 e18669)
private abbrev e18706 : Expr := (Expr.app e18705 e7)
private abbrev e18707 : Expr := (Expr.app e18669 e5)
private abbrev e18708 : Expr := (Expr.lam e18707 e90)
private abbrev e18709 : Expr := (Expr.lam e1 e18708)
private abbrev e18710 : Expr := (Expr.app e18706 e18709)
private abbrev e18711 : Expr := (Expr.app e18710 e8)
private abbrev e18712 : Expr := (Expr.lam e18704 e18711)
private abbrev e18713 : Expr := (Expr.lam e18702 e18712)
private abbrev e18714 : Expr := (Expr.lam e1 e18713)
private abbrev e18734 : Expr := (Expr.app e18669 e40)
private abbrev e18735 : Expr := (Expr.pi e18707 e18734)
private abbrev e18736 : Expr := (Expr.pi e1 e18735)
private abbrev e18737 : Expr := (Expr.app e18705 e8)
private abbrev e18738 : Expr := (Expr.app e18737 e7)
private abbrev e18739 : Expr := (Expr.app e18738 e5)
private abbrev e18740 : Expr := (Expr.app e771 e18739)
private abbrev e18741 : Expr := (Expr.lam e1 e18740)
private abbrev e18742 : Expr := (Expr.lam e18736 e18741)
private abbrev e18743 : Expr := (Expr.lam e18702 e18742)
private abbrev e18730 : Expr := (Expr.app e5559 e18669)
private abbrev e18796 : Expr := (Expr.app e18697 e339)
private abbrev e18784 : Expr := (Expr.app e18670 e339)
private abbrev e18800 : Expr := (Expr.app e18714 e339)
private abbrev e18801 : Expr := (Expr.app e18710 e339)
private abbrev e18802 : Expr := (Expr.lam e18704 e18801)
private abbrev e18803 : Expr := (Expr.lam e18702 e18802)
private abbrev e18812 : Expr := (Expr.lam e18736 e7)
private abbrev e18813 : Expr := (Expr.lam e18702 e18812)
private abbrev e18809 : Expr := (Expr.app e5779 e18669)
private abbrev e18998 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e18999 : Expr := (Expr.app e18998 e8)
private abbrev e19000 : Expr := (Expr.app e18999 e7)
private abbrev e19001 : Expr := (Expr.app e19000 e5)
private abbrev e19002 : Expr := (Expr.pi e19001 e271)
private abbrev e19003 : Expr := (Expr.pi e5281 e19002)
private abbrev e19004 : Expr := (Expr.pi e0 e19003)
private abbrev e19005 : Expr := (Expr.pi e0 e19004)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e19006 : Expr := (Expr.app e18998 e1)
private abbrev e19007 : Expr := (Expr.app e19006 e7)
private abbrev e19008 : Expr := (Expr.app e19007 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e19014 : Expr := (Expr.pi e19013 e5300)
private abbrev e19015 : Expr := (Expr.pi e5281 e19014)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e19016 : Expr := (Expr.app e19012 e1)
private abbrev e19017 : Expr := (Expr.pi e19016 e334)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e19018 : Expr := (Expr.app e2164 e5)
private abbrev e19019 : Expr := (Expr.app e18998 e7)
private abbrev e19020 : Expr := (Expr.app e19019 e7)
private abbrev e19021 : Expr := (Expr.app e19020 e7)
private abbrev e19022 : Expr := (Expr.pi e19018 e19021)
private abbrev e19023 : Expr := (Expr.pi e0 e19022)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e19024 : Expr := (Expr.pi e2165 e19016)
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e18990 : Expr := (Expr.app e3407 e4964)
private abbrev e18995 : Expr := (Expr.app e18990 e4972)
private abbrev e18996 : Expr := (Expr.app e33 e18995)
private abbrev e18997 : Expr := (Expr.app e18996 e4964)
private abbrev e18991 : Expr := (Expr.app e18990 e5)
private abbrev e18992 : Expr := (Expr.app e33 e18991)
private abbrev e18993 : Expr := (Expr.app e18992 e4964)
private abbrev e18994 : Expr := (Expr.pi e1 e18993)
private abbrev e3408 : Expr := (Expr.app e3407 e7)
private abbrev e3409 : Expr := (Expr.app e3408 e5)
private abbrev e3410 : Expr := (Expr.app e33 e3409)
private abbrev e3411 : Expr := (Expr.app e3410 e7)
private abbrev e3412 : Expr := (Expr.pi e1 e3411)
private abbrev e3413 : Expr := (Expr.pi e1 e3412)
private abbrev e19045 : Expr := (Expr.pi e28 e348)
private abbrev e3414 : Expr := (Expr.const 3 [Level.zero])
private abbrev e19025 : Expr := (Expr.lam e1 e18993)
private abbrev e19046 : Expr := (Expr.app e19025 e339)
private abbrev e19047 : Expr := (Expr.app e19025 e5)
private abbrev e19048 : Expr := (Expr.app e19025 e40)
private abbrev e19049 : Expr := (Expr.pi e19047 e19048)
private abbrev e19050 : Expr := (Expr.pi e1 e19049)
private abbrev e19051 : Expr := (Expr.pi e1 e19047)
private abbrev e19052 : Expr := (Expr.pi e19050 e19051)
private abbrev e19053 : Expr := (Expr.pi e19046 e19052)
private abbrev e19026 : Expr := (Expr.app e3414 e19025)
private abbrev e3421 : Expr := (Expr.const 190 [])
private abbrev e19027 : Expr := (Expr.app e18990 e339)
private abbrev e19054 : Expr := (Expr.app e33 e19027)
private abbrev e19055 : Expr := (Expr.app e19054 e19027)
private abbrev e19028 : Expr := (Expr.app e3421 e19027)
private abbrev e19056 : Expr := (Expr.app e19054 e4964)
private abbrev e19057 : Expr := (Expr.app e5094 e19027)
private abbrev e19058 : Expr := (Expr.app e19057 e4964)
private abbrev e19059 : Expr := (Expr.app e19057 e19027)
private abbrev e19060 : Expr := (Expr.app e5099 e19027)
private abbrev e19061 : Expr := (Expr.app e19060 e19027)
private abbrev e19062 : Expr := (Expr.app e19060 e4964)
private abbrev e19063 : Expr := (Expr.app e30 e19027)
private abbrev e19064 : Expr := (Expr.app e19063 e4964)
private abbrev e19065 : Expr := (Expr.app e19063 e19027)
private abbrev e19066 : Expr := (Expr.lam e19001 e2116)
private abbrev e19067 : Expr := (Expr.lam e5281 e19066)
private abbrev e19068 : Expr := (Expr.lam e0 e19067)
private abbrev e19069 : Expr := (Expr.lam e0 e19068)
private abbrev e19070 : Expr := (Expr.app e19069 e1)
private abbrev e19071 : Expr := (Expr.app e19070 e1)
private abbrev e19072 : Expr := (Expr.app e19071 e1)
private abbrev e19073 : Expr := (Expr.app e19072 e3406)
private abbrev e19074 : Expr := (Expr.app e19073 e4964)
private abbrev e19075 : Expr := (Expr.app e19074 e339)
private abbrev e19076 : Expr := (Expr.lam e19008 e2116)
private abbrev e19077 : Expr := (Expr.lam e5281 e19076)
private abbrev e19078 : Expr := (Expr.lam e0 e19077)
private abbrev e19079 : Expr := (Expr.app e19078 e1)
private abbrev e19080 : Expr := (Expr.lam e19013 e2116)
private abbrev e19081 : Expr := (Expr.lam e5281 e19080)
private abbrev e19082 : Expr := (Expr.app e19081 e1)
private abbrev e19083 : Expr := (Expr.lam e19016 e2116)
private abbrev e19084 : Expr := (Expr.app e19083 e3406)
private abbrev e19085 : Expr := (Expr.proj 107 0 e3406)
private abbrev e19086 : Expr := (Expr.app e19085 e4964)
private abbrev e19087 : Expr := (Expr.app e19086 e339)
private abbrev e19088 : Expr := (Expr.const 108 [Level.zero,Level.zero,Level.zero])
private abbrev e19089 : Expr := (Expr.app e19088 e7)
private abbrev e19090 : Expr := (Expr.app e19089 e7)
private abbrev e19091 : Expr := (Expr.app e19090 e7)
private abbrev e19092 : Expr := (Expr.const 105 [Level.zero])
private abbrev e19093 : Expr := (Expr.app e19092 e45)
private abbrev e19094 : Expr := (Expr.app e19093 e8)
private abbrev e19095 : Expr := (Expr.app e19094 e7)
private abbrev e19096 : Expr := (Expr.app e19095 e5)
private abbrev e19097 : Expr := (Expr.lam e8 e19096)
private abbrev e19098 : Expr := (Expr.lam e7 e19097)
private abbrev e19099 : Expr := (Expr.app e19091 e19098)
private abbrev e19100 : Expr := (Expr.lam e19018 e19099)
private abbrev e19101 : Expr := (Expr.lam e0 e19100)
private abbrev e19102 : Expr := (Expr.app e19101 e1)
private abbrev e19103 : Expr := (Expr.app e19102 e3405)
private abbrev e19104 : Expr := (Expr.app e19088 e1)
private abbrev e19105 : Expr := (Expr.app e19104 e1)
private abbrev e19106 : Expr := (Expr.app e19105 e1)
private abbrev e19107 : Expr := (Expr.app e19092 e1)
private abbrev e19108 : Expr := (Expr.app e19107 e8)
private abbrev e19109 : Expr := (Expr.app e19108 e7)
private abbrev e19110 : Expr := (Expr.app e19109 e5)
private abbrev e19111 : Expr := (Expr.lam e1 e19110)
private abbrev e19112 : Expr := (Expr.lam e1 e19111)
private abbrev e19113 : Expr := (Expr.app e19106 e19112)
private abbrev e19114 : Expr := (Expr.lam e2165 e19113)
private abbrev e19115 : Expr := (Expr.app e19114 e3405)
private abbrev e19116 : Expr := (Expr.app e19107 e3405)
private abbrev e19117 : Expr := (Expr.app e19116 e7)
private abbrev e19118 : Expr := (Expr.app e19117 e5)
private abbrev e19119 : Expr := (Expr.lam e1 e19118)
private abbrev e19120 : Expr := (Expr.lam e1 e19119)
private abbrev e19121 : Expr := (Expr.app e19106 e19120)
private abbrev e19122 : Expr := (Expr.app e19120 e4964)
private abbrev e19123 : Expr := (Expr.app e19116 e4964)
private abbrev e19124 : Expr := (Expr.app e19123 e5)
private abbrev e19125 : Expr := (Expr.lam e1 e19124)
private abbrev e19126 : Expr := (Expr.app e19125 e339)
private abbrev e19127 : Expr := (Expr.app e19123 e339)
private abbrev e19128 : Expr := (Expr.lam e19018 e2141)
private abbrev e19129 : Expr := (Expr.lam e0 e19128)
private abbrev e19130 : Expr := (Expr.app e19129 e1)
private abbrev e19131 : Expr := (Expr.app e19130 e3405)
private abbrev e19132 : Expr := (Expr.app e19131 e4964)
private abbrev e19133 : Expr := (Expr.app e19132 e339)
private abbrev e19134 : Expr := (Expr.lam e2165 e2141)
private abbrev e19135 : Expr := (Expr.app e19134 e3405)
private abbrev e19136 : Expr := (Expr.proj 102 0 e3405)
private abbrev e19137 : Expr := (Expr.app e19136 e4964)
private abbrev e19138 : Expr := (Expr.app e19137 e339)
private abbrev e19032 : Expr := (Expr.app e2218 e4964)
private abbrev e19139 : Expr := (Expr.app e19032 e339)
private abbrev e19142 : Expr := (Expr.app e2214 e4964)
private abbrev e19143 : Expr := (Expr.lam e1 e19142)
private abbrev e19140 : Expr := (Expr.app e2217 e4964)
private abbrev e19144 : Expr := (Expr.app e19143 e339)
private abbrev e19141 : Expr := (Expr.app e19140 e339)
private abbrev e19145 : Expr := (Expr.app e435 e339)
private abbrev e19146 : Expr := (Expr.app e19145 e2213)
private abbrev e19147 : Expr := (Expr.app e19146 e4964)
private abbrev e19148 : Expr := (Expr.app e5428 e339)
private abbrev e19149 : Expr := (Expr.app e19148 e2213)
private abbrev e19150 : Expr := (Expr.app e19149 e4964)
private abbrev e19151 : Expr := (Expr.app e5440 e339)
private abbrev e19152 : Expr := (Expr.app e5435 e339)
private abbrev e19153 : Expr := (Expr.app e19152 e5)
private abbrev e19154 : Expr := (Expr.proj 7 0 e19153)
private abbrev e19155 : Expr := (Expr.lam e5434 e19154)
private abbrev e19156 : Expr := (Expr.app e19155 e2213)
private abbrev e19157 : Expr := (Expr.app e19152 e2213)
private abbrev e19158 : Expr := (Expr.proj 7 0 e19157)
private abbrev e19159 : Expr := (Expr.app e19158 e4964)
private abbrev e19160 : Expr := (Expr.app e5482 e339)
private abbrev e19161 : Expr := (Expr.app e19160 e2213)
private abbrev e19162 : Expr := (Expr.app e5509 e339)
private abbrev e19163 : Expr := (Expr.app e5506 e339)
private abbrev e19164 : Expr := (Expr.lam e5434 e19163)
private abbrev e19165 : Expr := (Expr.app e19164 e2213)
private abbrev e19166 : Expr := (Expr.app e2213 e339)
private abbrev e19167 : Expr := (Expr.app e19166 e5462)
private abbrev e19168 : Expr := (Expr.app e5492 e19167)
private abbrev e19169 : Expr := (Expr.app e19168 e5462)
private abbrev e19170 : Expr := (Expr.app e5489 e19169)
private abbrev e19171 : Expr := (Expr.app e2213 e40)
private abbrev e19172 : Expr := (Expr.app e19171 e5)
private abbrev e19173 : Expr := (Expr.app e5501 e19172)
private abbrev e19174 : Expr := (Expr.app e19173 e5)
private abbrev e19175 : Expr := (Expr.lam e5487 e19174)
private abbrev e19176 : Expr := (Expr.lam e1 e19175)
private abbrev e19177 : Expr := (Expr.app e19170 e19176)
private abbrev e19178 : Expr := (Expr.app e19177 e339)
private abbrev e19179 : Expr := (Expr.app e5780 e19169)
private abbrev e19180 : Expr := (Expr.app e19179 e19176)
private abbrev e19181 : Expr := (Expr.app e5784 e19169)
private abbrev e19182 : Expr := (Expr.lam e5568 e19169)
private abbrev e19183 : Expr := (Expr.app e19182 e19176)
private abbrev e19184 : Expr := (Expr.app e19167 e4964)
private abbrev e19185 : Expr := (Expr.app e2212 e339)
private abbrev e19186 : Expr := (Expr.app e19185 e5462)
private abbrev e19187 : Expr := (Expr.app e19186 e4964)
private abbrev e498 : Expr := (Expr.app e438 e339)
private abbrev e19188 : Expr := (Expr.app e2180 e339)
private abbrev e19189 : Expr := (Expr.app e19188 e2184)
private abbrev e19190 : Expr := (Expr.app e19189 e2207)
private abbrev e19191 : Expr := (Expr.app e19190 e7)
private abbrev e19192 : Expr := (Expr.lam e1 e19191)
private abbrev e19193 : Expr := (Expr.lam e498 e19192)
private abbrev e19194 : Expr := (Expr.app e19193 e5462)
private abbrev e19195 : Expr := (Expr.app e19190 e5462)
private abbrev e19196 : Expr := (Expr.lam e1 e19195)
private abbrev e19197 : Expr := (Expr.app e19196 e4964)
private abbrev e19198 : Expr := (Expr.app e2179 e4964)
private abbrev e19199 : Expr := (Expr.app e19198 e339)
private abbrev e19200 : Expr := (Expr.app e19199 e2184)
private abbrev e19201 : Expr := (Expr.app e19200 e2207)
private abbrev e19202 : Expr := (Expr.app e19201 e5462)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e5628 : Expr := (Expr.app e1971 e477)
private abbrev e5629 : Expr := (Expr.app e5628 e8)
private abbrev e5630 : Expr := (Expr.app e5629 e480)
private abbrev e5631 : Expr := (Expr.app e5630 e484)
private abbrev e5632 : Expr := (Expr.lam e448 e5631)
private abbrev e19203 : Expr := (Expr.lam e2169 e5632)
private abbrev e19204 : Expr := (Expr.lam e1 e19203)
private abbrev e19205 : Expr := (Expr.lam e1 e19204)
private abbrev e19206 : Expr := (Expr.lam e5627 e19205)
private abbrev e19207 : Expr := (Expr.app e19206 e494)
private abbrev e19208 : Expr := (Expr.app e19207 e4964)
private abbrev e19209 : Expr := (Expr.app e19208 e339)
private abbrev e19210 : Expr := (Expr.app e19209 e2184)
private abbrev e19211 : Expr := (Expr.app e19210 e2207)
private abbrev e19212 : Expr := (Expr.app e19211 e5462)
private abbrev e5643 : Expr := (Expr.app e494 e5)
private abbrev e19213 : Expr := (Expr.app e5643 e686)
private abbrev e19214 : Expr := (Expr.pi e1 e19213)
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
private abbrev e19215 : Expr := (Expr.lam e19214 e5657)
private abbrev e19216 : Expr := (Expr.lam e1 e19215)
private abbrev e19217 : Expr := (Expr.lam e1 e19216)
private abbrev e19218 : Expr := (Expr.app e19217 e4964)
private abbrev e18671 : Expr := (Expr.app e18670 e8)
private abbrev e18672 : Expr := (Expr.app e7 e4964)
private abbrev e18673 : Expr := (Expr.app e18671 e18672)
private abbrev e18674 : Expr := (Expr.app e18672 e5)
private abbrev e18675 : Expr := (Expr.lam e1 e18674)
private abbrev e18676 : Expr := (Expr.app e18673 e18675)
private abbrev e18677 : Expr := (Expr.lam e5649 e18676)
private abbrev e19219 : Expr := (Expr.lam e19214 e18677)
private abbrev e19220 : Expr := (Expr.lam e1 e19219)
private abbrev e19221 : Expr := (Expr.app e19220 e339)
private abbrev e18785 : Expr := (Expr.app e18784 e18672)
private abbrev e18786 : Expr := (Expr.app e18785 e18675)
private abbrev e18787 : Expr := (Expr.lam e5649 e18786)
private abbrev e19222 : Expr := (Expr.lam e19214 e18787)
private abbrev e19223 : Expr := (Expr.app e19222 e2184)
private abbrev e19224 : Expr := (Expr.app e2184 e4964)
private abbrev e19225 : Expr := (Expr.app e18784 e19224)
private abbrev e19226 : Expr := (Expr.app e19225 e18675)
private abbrev e19227 : Expr := (Expr.lam e5649 e19226)
private abbrev e19228 : Expr := (Expr.app e19227 e2207)
private abbrev e19229 : Expr := (Expr.app e2207 e4964)
private abbrev e19230 : Expr := (Expr.app e19229 e5)
private abbrev e19231 : Expr := (Expr.lam e1 e19230)
private abbrev e19232 : Expr := (Expr.app e19225 e19231)
private abbrev e19233 : Expr := (Expr.app e19232 e5462)
private abbrev e19234 : Expr := (Expr.app e18796 e19224)
private abbrev e19235 : Expr := (Expr.app e19234 e19231)
private abbrev e19236 : Expr := (Expr.app e19235 e5462)
private abbrev e19237 : Expr := (Expr.app e18803 e19224)
private abbrev e19238 : Expr := (Expr.app e18705 e19224)
private abbrev e19239 : Expr := (Expr.app e19238 e18709)
private abbrev e19240 : Expr := (Expr.app e19239 e339)
private abbrev e19241 : Expr := (Expr.lam e18704 e19240)
private abbrev e19242 : Expr := (Expr.app e19241 e19231)
private abbrev e19243 : Expr := (Expr.app e19231 e7)
private abbrev e19244 : Expr := (Expr.lam e18707 e19243)
private abbrev e19245 : Expr := (Expr.lam e1 e19244)
private abbrev e19246 : Expr := (Expr.app e19238 e19245)
private abbrev e19247 : Expr := (Expr.app e19246 e339)
private abbrev e19248 : Expr := (Expr.app e18809 e19224)
private abbrev e19249 : Expr := (Expr.app e19248 e19245)
private abbrev e19250 : Expr := (Expr.app e18813 e19224)
private abbrev e19251 : Expr := (Expr.lam e18736 e19224)
private abbrev e19252 : Expr := (Expr.app e19251 e19245)
private abbrev e19253 : Expr := (Expr.lam e2182 e4964)
private abbrev e19254 : Expr := (Expr.app e19253 e5462)
private abbrev e19029 : Expr := (Expr.app e19026 e19028)
private abbrev e19255 : Expr := (Expr.app e18990 e4974)
private abbrev e19266 : Expr := (Expr.app e33 e19255)
private abbrev e19267 : Expr := (Expr.app e19266 e7)
private abbrev e19268 : Expr := (Expr.app e19266 e8)
private abbrev e19269 : Expr := (Expr.pi e665 e19268)
private abbrev e19270 : Expr := (Expr.pi e19267 e19269)
private abbrev e19271 : Expr := (Expr.pi e1 e19270)
private abbrev e19272 : Expr := (Expr.pi e1 e19271)
private abbrev e19256 : Expr := (Expr.app e2782 e19255)
private abbrev e19257 : Expr := (Expr.app e19032 e4972)
private abbrev e19273 : Expr := (Expr.app e19266 e19257)
private abbrev e19274 : Expr := (Expr.app e33 e19257)
private abbrev e19275 : Expr := (Expr.app e19274 e7)
private abbrev e19276 : Expr := (Expr.pi e19275 e19268)
private abbrev e19277 : Expr := (Expr.pi e19273 e19276)
private abbrev e19278 : Expr := (Expr.pi e1 e19277)
private abbrev e19258 : Expr := (Expr.app e19256 e19257)
private abbrev e19279 : Expr := (Expr.app e19274 e4964)
private abbrev e19280 : Expr := (Expr.app e19266 e4964)
private abbrev e19281 : Expr := (Expr.pi e19279 e19280)
private abbrev e19282 : Expr := (Expr.pi e19273 e19281)
private abbrev e19259 : Expr := (Expr.app e19258 e4964)
private abbrev e3432 : Expr := (Expr.const 996 [])
private abbrev e19283 : Expr := (Expr.app e2203 e19257)
private abbrev e19284 : Expr := (Expr.app e33 e19283)
private abbrev e19285 : Expr := (Expr.app e19284 e19257)
private abbrev e19260 : Expr := (Expr.app e3432 e19257)
private abbrev e19286 : Expr := (Expr.app e5094 e19283)
private abbrev e19287 : Expr := (Expr.app e19286 e19257)
private abbrev e19288 : Expr := (Expr.app e5094 e19255)
private abbrev e19289 : Expr := (Expr.app e19288 e19257)
private abbrev e19290 : Expr := (Expr.app e5099 e19255)
private abbrev e19291 : Expr := (Expr.app e19290 e19257)
private abbrev e19292 : Expr := (Expr.app e5099 e19283)
private abbrev e19293 : Expr := (Expr.app e19292 e19257)
private abbrev e19294 : Expr := (Expr.app e30 e19283)
private abbrev e19295 : Expr := (Expr.app e19294 e19257)
private abbrev e19296 : Expr := (Expr.app e30 e19255)
private abbrev e19297 : Expr := (Expr.app e19296 e19257)
private abbrev e19298 : Expr := (Expr.app e19074 e4974)
private abbrev e19299 : Expr := (Expr.app e19086 e4974)
private abbrev e19300 : Expr := (Expr.app e19125 e4974)
private abbrev e19301 : Expr := (Expr.app e19123 e4974)
private abbrev e19302 : Expr := (Expr.app e19132 e4974)
private abbrev e19303 : Expr := (Expr.app e19137 e4974)
private abbrev e19304 : Expr := (Expr.app e19032 e4974)
private abbrev e19306 : Expr := (Expr.app e19143 e4974)
private abbrev e19305 : Expr := (Expr.app e19140 e4974)
private abbrev e19307 : Expr := (Expr.app e435 e4974)
private abbrev e19308 : Expr := (Expr.app e19307 e2213)
private abbrev e19309 : Expr := (Expr.app e19308 e4964)
private abbrev e19310 : Expr := (Expr.app e5428 e4974)
private abbrev e19311 : Expr := (Expr.app e19310 e2213)
private abbrev e19312 : Expr := (Expr.app e19311 e4964)
private abbrev e19313 : Expr := (Expr.app e5440 e4974)
private abbrev e19314 : Expr := (Expr.app e5435 e4974)
private abbrev e19315 : Expr := (Expr.app e19314 e5)
private abbrev e19316 : Expr := (Expr.proj 7 0 e19315)
private abbrev e19317 : Expr := (Expr.lam e5434 e19316)
private abbrev e19318 : Expr := (Expr.app e19317 e2213)
private abbrev e19319 : Expr := (Expr.app e19314 e2213)
private abbrev e19320 : Expr := (Expr.proj 7 0 e19319)
private abbrev e19321 : Expr := (Expr.app e19320 e4964)
private abbrev e19322 : Expr := (Expr.app e5482 e4974)
private abbrev e19323 : Expr := (Expr.app e19322 e2213)
private abbrev e19324 : Expr := (Expr.app e5509 e4974)
private abbrev e19325 : Expr := (Expr.app e5506 e4974)
private abbrev e19326 : Expr := (Expr.lam e5434 e19325)
private abbrev e19327 : Expr := (Expr.app e19326 e2213)
private abbrev e19328 : Expr := (Expr.app e19177 e4974)
private abbrev e19329 : Expr := (Expr.app e5560 e19169)
private abbrev e19330 : Expr := (Expr.app e19329 e19176)
private abbrev e19331 : Expr := (Expr.app e19330 e4972)
private abbrev e19332 : Expr := (Expr.app e5575 e19169)
private abbrev e19333 : Expr := (Expr.app e19170 e7)
private abbrev e19334 : Expr := (Expr.app e19333 e5)
private abbrev e19335 : Expr := (Expr.app e771 e19334)
private abbrev e19336 : Expr := (Expr.lam e1 e19335)
private abbrev e19337 : Expr := (Expr.lam e5568 e19336)
private abbrev e19338 : Expr := (Expr.app e19337 e19176)
private abbrev e19339 : Expr := (Expr.app e19176 e5)
private abbrev e19340 : Expr := (Expr.app e19177 e5)
private abbrev e19341 : Expr := (Expr.app e19339 e19340)
private abbrev e19342 : Expr := (Expr.lam e1 e19341)
private abbrev e19343 : Expr := (Expr.app e19342 e4972)
private abbrev e19344 : Expr := (Expr.app e19176 e4972)
private abbrev e19345 : Expr := (Expr.app e19177 e4972)
private abbrev e19346 : Expr := (Expr.app e19344 e19345)
private abbrev e19347 : Expr := (Expr.app e434 e4972)
private abbrev e19348 : Expr := (Expr.app e5451 e19347)
private abbrev e19349 : Expr := (Expr.app e438 e4972)
private abbrev e19350 : Expr := (Expr.app e19348 e19349)
private abbrev e19351 : Expr := (Expr.app e434 e4974)
private abbrev e19352 : Expr := (Expr.app e5458 e19351)
private abbrev e19353 : Expr := (Expr.app e19352 e19350)
private abbrev e19354 : Expr := (Expr.app e2213 e4974)
private abbrev e19355 : Expr := (Expr.app e19354 e5)
private abbrev e19356 : Expr := (Expr.app e19353 e19355)
private abbrev e19357 : Expr := (Expr.app e19356 e5)
private abbrev e19358 : Expr := (Expr.lam e19350 e19357)
private abbrev e19359 : Expr := (Expr.app e19358 e19345)
private abbrev e19360 : Expr := (Expr.app e19354 e19345)
private abbrev e19361 : Expr := (Expr.app e19353 e19360)
private abbrev e19362 : Expr := (Expr.app e19361 e19345)
private abbrev e19363 : Expr := (Expr.app e19360 e4964)
private abbrev e19364 : Expr := (Expr.app e2212 e4974)
private abbrev e19365 : Expr := (Expr.app e19364 e19345)
private abbrev e19366 : Expr := (Expr.app e19365 e4964)
private abbrev e19367 : Expr := (Expr.app e438 e4974)
private abbrev e19368 : Expr := (Expr.app e2180 e4974)
private abbrev e19369 : Expr := (Expr.app e19368 e2184)
private abbrev e19370 : Expr := (Expr.app e19369 e2207)
private abbrev e19371 : Expr := (Expr.app e19370 e7)
private abbrev e19372 : Expr := (Expr.lam e1 e19371)
private abbrev e19373 : Expr := (Expr.lam e19367 e19372)
private abbrev e19374 : Expr := (Expr.app e19373 e19345)
private abbrev e19375 : Expr := (Expr.app e19370 e19345)
private abbrev e19376 : Expr := (Expr.lam e1 e19375)
private abbrev e19377 : Expr := (Expr.app e19376 e4964)
private abbrev e19378 : Expr := (Expr.app e19198 e4974)
private abbrev e19379 : Expr := (Expr.app e19378 e2184)
private abbrev e19380 : Expr := (Expr.app e19379 e2207)
private abbrev e19381 : Expr := (Expr.app e19380 e19345)
private abbrev e19382 : Expr := (Expr.app e19208 e4974)
private abbrev e19383 : Expr := (Expr.app e19382 e2184)
private abbrev e19384 : Expr := (Expr.app e19383 e2207)
private abbrev e19385 : Expr := (Expr.app e19384 e19345)
private abbrev e19386 : Expr := (Expr.app e19220 e4974)
private abbrev e19387 : Expr := (Expr.app e18670 e4974)
private abbrev e19388 : Expr := (Expr.app e19387 e18672)
private abbrev e19389 : Expr := (Expr.app e19388 e18675)
private abbrev e19390 : Expr := (Expr.lam e5649 e19389)
private abbrev e19391 : Expr := (Expr.lam e19214 e19390)
private abbrev e19392 : Expr := (Expr.app e19391 e2184)
private abbrev e19393 : Expr := (Expr.app e19387 e19224)
private abbrev e19394 : Expr := (Expr.app e19393 e18675)
private abbrev e19395 : Expr := (Expr.lam e5649 e19394)
private abbrev e19396 : Expr := (Expr.app e19395 e2207)
private abbrev e19397 : Expr := (Expr.app e19393 e19231)
private abbrev e19398 : Expr := (Expr.app e19397 e19345)
private abbrev e19399 : Expr := (Expr.app e18697 e4974)
private abbrev e19400 : Expr := (Expr.app e19399 e19224)
private abbrev e19401 : Expr := (Expr.app e19400 e19231)
private abbrev e19402 : Expr := (Expr.app e19401 e19345)
private abbrev e19403 : Expr := (Expr.app e18714 e4974)
private abbrev e19404 : Expr := (Expr.app e18710 e4974)
private abbrev e19405 : Expr := (Expr.lam e18704 e19404)
private abbrev e19406 : Expr := (Expr.lam e18702 e19405)
private abbrev e19407 : Expr := (Expr.app e19406 e19224)
private abbrev e19408 : Expr := (Expr.app e19239 e4974)
private abbrev e19409 : Expr := (Expr.lam e18704 e19408)
private abbrev e19410 : Expr := (Expr.app e19409 e19231)
private abbrev e19411 : Expr := (Expr.app e19246 e4974)
private abbrev e19412 : Expr := (Expr.app e18730 e19224)
private abbrev e19413 : Expr := (Expr.app e19412 e19245)
private abbrev e19414 : Expr := (Expr.app e19413 e4972)
private abbrev e19415 : Expr := (Expr.app e18743 e19224)
private abbrev e19416 : Expr := (Expr.app e19238 e7)
private abbrev e19417 : Expr := (Expr.app e19416 e5)
private abbrev e19418 : Expr := (Expr.app e771 e19417)
private abbrev e19419 : Expr := (Expr.lam e1 e19418)
private abbrev e19420 : Expr := (Expr.lam e18736 e19419)
private abbrev e19421 : Expr := (Expr.app e19420 e19245)
private abbrev e19422 : Expr := (Expr.app e19245 e5)
private abbrev e19423 : Expr := (Expr.app e19246 e5)
private abbrev e19424 : Expr := (Expr.app e19422 e19423)
private abbrev e19425 : Expr := (Expr.lam e1 e19424)
private abbrev e19426 : Expr := (Expr.app e19425 e4972)
private abbrev e19427 : Expr := (Expr.app e19245 e4972)
private abbrev e19428 : Expr := (Expr.app e19246 e4972)
private abbrev e19429 : Expr := (Expr.app e19427 e19428)
private abbrev e19430 : Expr := (Expr.app e18669 e4972)
private abbrev e19431 : Expr := (Expr.app e19231 e4972)
private abbrev e19432 : Expr := (Expr.lam e19430 e19431)
private abbrev e19433 : Expr := (Expr.app e19432 e19428)
private abbrev e19434 : Expr := (Expr.app e19229 e4972)
private abbrev e9129 : Expr := (Expr.app e503 e4964)
private abbrev e19435 : Expr := (Expr.app e2203 e9129)
private abbrev e19436 : Expr := (Expr.lam e502 e19435)
private abbrev e19437 : Expr := (Expr.lam e1 e19436)
private abbrev e19438 : Expr := (Expr.app e19437 e4972)
private abbrev e19439 : Expr := (Expr.lam e19367 e19435)
private abbrev e19440 : Expr := (Expr.app e19439 e19345)
private abbrev e19441 : Expr := (Expr.proj 7 0 e19345)
private abbrev e19442 : Expr := (Expr.app e19441 e4964)
private abbrev e19443 : Expr := (Expr.app e2203 e19442)
private abbrev e19445 : Expr := (Expr.app e19143 e4972)
private abbrev e19444 : Expr := (Expr.app e19140 e4972)
private abbrev e19446 : Expr := (Expr.app e435 e4972)
private abbrev e19447 : Expr := (Expr.app e19446 e2213)
private abbrev e19448 : Expr := (Expr.app e19447 e4964)
private abbrev e19449 : Expr := (Expr.app e5428 e4972)
private abbrev e19450 : Expr := (Expr.app e19449 e2213)
private abbrev e19451 : Expr := (Expr.app e19450 e4964)
private abbrev e19452 : Expr := (Expr.app e5440 e4972)
private abbrev e19453 : Expr := (Expr.app e5435 e4972)
private abbrev e19454 : Expr := (Expr.app e19453 e5)
private abbrev e19455 : Expr := (Expr.proj 7 0 e19454)
private abbrev e19456 : Expr := (Expr.lam e5434 e19455)
private abbrev e19457 : Expr := (Expr.app e19456 e2213)
private abbrev e19458 : Expr := (Expr.app e19453 e2213)
private abbrev e19459 : Expr := (Expr.proj 7 0 e19458)
private abbrev e19460 : Expr := (Expr.app e19459 e4964)
private abbrev e19461 : Expr := (Expr.app e5482 e4972)
private abbrev e19462 : Expr := (Expr.app e19461 e2213)
private abbrev e19463 : Expr := (Expr.app e5509 e4972)
private abbrev e19464 : Expr := (Expr.app e5506 e4972)
private abbrev e19465 : Expr := (Expr.lam e5434 e19464)
private abbrev e19466 : Expr := (Expr.app e19465 e2213)
private abbrev e19261 : Expr := (Expr.app e19259 e19260)
private abbrev e19264 : Expr := (Expr.fvar 2 e18997)
private abbrev e19467 : Expr := (Expr.app e5094 e18995)
private abbrev e19468 : Expr := (Expr.app e19467 e4964)
private abbrev e19469 : Expr := (Expr.app e5094 e19257)
private abbrev e19470 : Expr := (Expr.app e19469 e4964)
private abbrev e19471 : Expr := (Expr.app e5099 e19257)
private abbrev e19472 : Expr := (Expr.app e19471 e4964)
private abbrev e19473 : Expr := (Expr.app e5099 e18995)
private abbrev e19474 : Expr := (Expr.app e19473 e4964)
private abbrev e19475 : Expr := (Expr.app e30 e18995)
private abbrev e19476 : Expr := (Expr.app e19475 e4964)
private abbrev e19477 : Expr := (Expr.app e30 e19257)
private abbrev e19478 : Expr := (Expr.app e19477 e4964)
private abbrev e19479 : Expr := (Expr.app e19074 e4972)
private abbrev e19480 : Expr := (Expr.app e19086 e4972)
private abbrev e19481 : Expr := (Expr.app e19125 e4972)
private abbrev e19482 : Expr := (Expr.app e19123 e4972)
private abbrev e19483 : Expr := (Expr.app e19132 e4972)
private abbrev e19484 : Expr := (Expr.app e19137 e4972)
private abbrev e19265 : Expr := (Expr.app e19261 e19264)
private abbrev e19485 : Expr := (Expr.pi e18997 e19280)
private abbrev e19262 : Expr := (Expr.app e19261 e5)
private abbrev e19263 : Expr := (Expr.lam e18997 e19262)
private abbrev e19030 : Expr := (Expr.app e18990 e40)
private abbrev e19486 : Expr := (Expr.app e33 e19030)
private abbrev e19487 : Expr := (Expr.app e19486 e4964)
private abbrev e19488 : Expr := (Expr.pi e18993 e19487)
private abbrev e19489 : Expr := (Expr.pi e1 e19488)
private abbrev e19031 : Expr := (Expr.app e2782 e19030)
private abbrev e19033 : Expr := (Expr.app e19032 e7)
private abbrev e19034 : Expr := (Expr.app e19031 e19033)
private abbrev e19035 : Expr := (Expr.app e19034 e4964)
private abbrev e19036 : Expr := (Expr.app e3432 e19033)
private abbrev e19037 : Expr := (Expr.app e19035 e19036)
private abbrev e19038 : Expr := (Expr.app e19037 e5)
private abbrev e19039 : Expr := (Expr.lam e18993 e19038)
private abbrev e19040 : Expr := (Expr.lam e1 e19039)
private abbrev e19490 : Expr := (Expr.app e19025 e4972)
private abbrev e19491 : Expr := (Expr.app e19025 e4974)
private abbrev e19492 : Expr := (Expr.pi e19490 e19491)
private abbrev e19041 : Expr := (Expr.app e19029 e19040)
private abbrev e19044 : Expr := (Expr.app e19041 e4972)
private abbrev e19042 : Expr := (Expr.app e19041 e5)
private abbrev e19043 : Expr := (Expr.lam e1 e19042)
private abbrev e3415 : Expr := (Expr.app e3407 e8)
private abbrev e3416 : Expr := (Expr.app e3415 e5)
private abbrev e3417 : Expr := (Expr.app e33 e3416)
private abbrev e3418 : Expr := (Expr.app e3417 e8)
private abbrev e3419 : Expr := (Expr.lam e1 e3418)
private abbrev e19493 : Expr := (Expr.app e3419 e5)
private abbrev e19494 : Expr := (Expr.pi e1 e19493)
private abbrev e19495 : Expr := (Expr.pi e1 e19494)
private abbrev e3420 : Expr := (Expr.app e3414 e3419)
private abbrev e3422 : Expr := (Expr.app e3408 e339)
private abbrev e3423 : Expr := (Expr.app e3421 e3422)
private abbrev e3424 : Expr := (Expr.app e3420 e3423)
private abbrev e3425 : Expr := (Expr.app e3407 e45)
private abbrev e3426 : Expr := (Expr.app e3425 e40)
private abbrev e3427 : Expr := (Expr.app e2782 e3426)
private abbrev e3428 : Expr := (Expr.app e2218 e45)
private abbrev e3429 : Expr := (Expr.app e3428 e7)
private abbrev e3430 : Expr := (Expr.app e3427 e3429)
private abbrev e3431 : Expr := (Expr.app e3430 e45)
private abbrev e3433 : Expr := (Expr.app e3432 e3429)
private abbrev e3434 : Expr := (Expr.app e3431 e3433)
private abbrev e3435 : Expr := (Expr.app e3434 e5)
private abbrev e3436 : Expr := (Expr.lam e3418 e3435)
private abbrev e3437 : Expr := (Expr.lam e1 e3436)
private abbrev e3438 : Expr := (Expr.app e3424 e3437)
private abbrev e3439 : Expr := (Expr.app e3438 e5)
private abbrev e3440 : Expr := (Expr.lam e1 e3439)
private abbrev e3441 : Expr := (Expr.lam e1 e3440)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c17 : G.1.constType 81 1 e257 0
  c26 : G.1.constType 14 1 e376 0
  c28 : G.1.constType 3 1 e349 0
  c29 : G.1.constType 1 0 e1 0
  c32 : G.1.constType 13 1 e382 0
  c37 : G.1.constType 11 1 e462 0
  c108 : G.1.constType 110 3 e2115 0
  c112 : G.1.constType 105 1 e2140 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c115 : G.1.constType 39 0 e334 0
  c116 : G.1.constType 38 0 e441 0
  c117 : G.1.constType 40 1 e2173 0
  c121 : G.1.constType 981 0 e2695 0
  c141 : G.1.constType 190 0 e3374 0
  c143 : G.1.constType 996 0 e3385 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v17 : G.1.constValue 81 e258 0
  v26 : G.1.constValue 14 e432 0
  v32 : G.1.constValue 13 e424 0
  v37 : G.1.constValue 11 e474 0
  v108 : G.1.constValue 110 e2120 0
  v112 : G.1.constValue 105 e2143 0
  v113 : G.1.constValue 111 e2163 0
  v114 : G.1.constValue 106 e2219 0
  v115 : G.1.constValue 39 e2217 0
  v116 : G.1.constValue 38 e2212 0
  v117 : G.1.constValue 40 e2177 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain17 : G.1.natOpClass 81 = 0
  elim17 : G.1.eliminator 81 = false
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain108 : G.1.natOpClass 110 = 0
  elim108 : G.1.eliminator 110 = false
  plain112 : G.1.natOpClass 105 = 0
  elim112 : G.1.eliminator 105 = false
  plain113 : G.1.natOpClass 111 = 0
  elim113 : G.1.eliminator 111 = false
  plain114 : G.1.natOpClass 106 = 0
  elim114 : G.1.eliminator 106 = false
  plain116 : G.1.natOpClass 38 = 0
  elim116 : G.1.eliminator 38 = false
  plain117 : G.1.natOpClass 40 = 0
  elim117 : G.1.eliminator 40 = false
  plain118 : G.1.natOpClass 37 = 0
  elim118 : G.1.eliminator 37 = false
  hsub : NatWitnessHSub.Slots G
  le : NatWitnessLE.Slots G
  pprod : WitnessPProd.Slots G
  sub : NatWitnessSub.Slots G
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class6 : G.1.natOpClass 65 = 0
  class7 : G.1.natOpClass 2 = 15
  class28 : G.1.natOpClass 3 = 0
  class32 : G.1.natOpClass 13 = 0
  class115 : G.1.natOpClass 39 = 2
  class118 : G.1.natOpClass 37 = 0
  recKind28 : G.1.kind 3 = .recursorSlot
  recPrivate28 : G.1.slotPrivate 3 = false
  recData28 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  elimSucc : G.1.eliminator 2 = false
  notCtor38257 : G.1.kind 13 ≠ .ctorSlot
  notCtor38260 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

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

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1204 (s : Reads G) : Core.Red G.1 G.2 e435 e5428 :=
  baseFull (.red_app e433 e5427 e434 (h1203 s) ⟨by decide, by decide⟩)

private theorem h1229 (s : Reads G) : Core.Red G.1 G.2 e5428 e5440 :=
  baseFull (.red_beta e5415 e5426 e434 e5440 (by exact plugCorrect [e434] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1295 (s : Reads G) : Core.Red G.1 G.2 e5435 e5482 :=
  baseFull (.red_app e5420 e5481 e434 (h1294 s) ⟨by decide, by decide⟩)

private theorem h1345 (s : Reads G) : Core.Red G.1 G.2 e5482 e5509 :=
  baseFull (.red_beta e5415 e5480 e434 e5509 (by exact plugCorrect [e434] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1491 (s : Reads G) : Core.Red G.1 G.2 e5560 e5575 :=
  baseFull (.red_beta e5415 e5557 e5488 e5575 (by exact plugCorrect [e5488] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1964 (s : Reads G) : Core.Red G.1 G.2 e5780 e5784 :=
  baseFull (.red_beta e5415 e5777 e5488 e5784 (by exact plugCorrect [e5488] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3827 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4972 true :=
  baseFull (.stuck_fvar e4972 e1 1 [] (by decide) (Spine.spine_head e4972 (fun _ _ h => nomatch h)))

private theorem h3828 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4974 false :=
  baseFull (.stuck_succ 2 e4972 e4972 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3827 s))

private theorem h3829 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4974 e4972 :=
  baseFull (.nat_safe_stuck e37 e4972 (h3828 s) ⟨by decide, by decide⟩)

private theorem h11162 (s : Reads G) : Core.Check G.1 G.2 e339 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h20383 (s : Reads G) : Core.Check G.1 G.2 e2218 e334 :=
  baseFull (.check_const 39 0 0 [] e334 e334 rfl s.c115 (by lv) ⟨by decide, by decide⟩)

private theorem h28404 (s : Reads G) : Core.Check G.1 G.2 e2782 e2695 :=
  baseFull (.check_const 981 0 0 [] e2695 e2695 rfl s.c121 (by lv) ⟨by decide, by decide⟩)

private theorem h36342 (s : Reads G) : Core.Red G.1 G.2 e18670 e18697 :=
  baseFull (.red_app e1971 e5698 e18669 (h1765 s) ⟨by decide, by decide⟩)

private theorem h36374 (s : Reads G) : Core.Red G.1 G.2 e18697 e18714 :=
  baseFull (.red_beta e5415 e5697 e18669 e18714 (by exact plugCorrect [e18669] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36444 (s : Reads G) : Core.Red G.1 G.2 e18730 e18743 :=
  baseFull (.red_beta e5415 e5557 e18669 e18743 (by exact plugCorrect [e18669] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36558 (s : Reads G) : Core.Red G.1 G.2 e18784 e18796 :=
  baseFull (.red_app e18670 e18697 e339 (h36342 s) ⟨by decide, by decide⟩)

private theorem h36562 (s : Reads G) : Core.Red G.1 G.2 e18796 e18800 :=
  baseFull (.red_app e18697 e18714 e339 (h36374 s) ⟨by decide, by decide⟩)

private theorem h36569 (s : Reads G) : Core.Red G.1 G.2 e18800 e18803 :=
  baseFull (.red_beta e1 e18713 e339 e18803 (by exact plugCorrect [e339] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36570 (s : Reads G) : Core.Red G.1 G.2 e18796 e18803 :=
  baseFull (.red_trans e18796 e18800 e18803 (h36562 s) (h36569 s) ⟨by decide, by decide⟩)

private theorem h36591 (s : Reads G) : Core.Red G.1 G.2 e18809 e18813 :=
  baseFull (.red_beta e5415 e5777 e18669 e18813 (by exact plugCorrect [e18669] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h37305 (s : Reads G) : Core.Check G.1 G.2 e18996 e28 :=
  baseFull (.check_app e33 e18995 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37306 (s : Reads G) : Core.Check G.1 G.2 e18997 e9 :=
  baseFull (.check_app e18996 e4964 e28 e1 e9 e1 e9 (h37305 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37307 (s : Reads G) : Core.Check G.1 G.2 e18994 e9 :=
  baseFull (.check_pi e1 e18993 e18997 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e18993 0 (by decide)) (h1 s) (.inl rfl) (h37306 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h37308 (s : Reads G) : Core.Check G.1 G.2 e3413 e9 :=
  baseFull (.check_pi e1 e3412 e18994 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3412 0 (by decide)) (h1 s) (.inl rfl) (h37307 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h37345 (s : Reads G) : Core.Check G.1 G.2 e3414 e19045 :=
  baseFull (.check_const 3 1 0 [Level.zero] e349 e19045 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h37346 (s : Reads G) : Core.Check G.1 G.2 e19025 e28 :=
  baseFull (.check_lam e1 e18993 e18997 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e18993 0 (by decide)) (h1 s) (.inl rfl) (h37306 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h37366 (s : Reads G) : Core.Check G.1 G.2 e19026 e19053 :=
  baseFull (.check_app e3414 e19025 e19045 e28 e348 e28 e19053 (h37345 s) (.inl rfl) (h37346 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19025] rfl e348 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37368 (s : Reads G) : Core.Check G.1 G.2 e3421 e3374 :=
  baseFull (.check_const 190 0 0 [] e3374 e3374 rfl s.c141 (by lv) ⟨by decide, by decide⟩)

private theorem h37369 (s : Reads G) : Core.Check G.1 G.2 e19027 e1 :=
  baseFull (.check_app e18990 e339 e36 e1 e1 e1 e1 (h37302 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37375 (s : Reads G) : Core.Check G.1 G.2 e19028 e19055 :=
  baseFull (.check_app e3421 e19027 e3374 e1 e3373 e1 e19055 (h37368 s) (.inl rfl) (h37369 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19027] rfl e3373 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37381 (s : Reads G) : Core.Red G.1 G.2 e19046 e19056 :=
  baseFull (.red_beta e1 e18993 e339 e19056 (by exact plugCorrect [e339] rfl e18993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37382 (s : Reads G) : Core.Red G.1 G.2 e19054 e19057 :=
  baseFull (.red_app e33 e5094 e19027 (h368 s) ⟨by decide, by decide⟩)

private theorem h37383 (s : Reads G) : Core.Red G.1 G.2 e19056 e19058 :=
  baseFull (.red_app e19054 e19057 e4964 (h37382 s) ⟨by decide, by decide⟩)

private theorem h37384 (s : Reads G) : Core.Red G.1 G.2 e19055 e19059 :=
  baseFull (.red_app e19054 e19057 e19027 (h37382 s) ⟨by decide, by decide⟩)

private theorem h37385 (s : Reads G) : Core.Red G.1 G.2 e19057 e19060 :=
  baseFull (.red_app e5094 e5099 e19027 (h379 s) ⟨by decide, by decide⟩)

private theorem h37386 (s : Reads G) : Core.Red G.1 G.2 e19059 e19061 :=
  baseFull (.red_app e19057 e19060 e19027 (h37385 s) ⟨by decide, by decide⟩)

private theorem h37387 (s : Reads G) : Core.Red G.1 G.2 e19058 e19062 :=
  baseFull (.red_app e19057 e19060 e4964 (h37385 s) ⟨by decide, by decide⟩)

private theorem h37388 (s : Reads G) : Core.Red G.1 G.2 e19060 e19063 :=
  baseFull (.red_app e5099 e30 e19027 (h389 s) ⟨by decide, by decide⟩)

private theorem h37389 (s : Reads G) : Core.Red G.1 G.2 e19062 e19064 :=
  baseFull (.red_app e19060 e19063 e4964 (h37388 s) ⟨by decide, by decide⟩)

private theorem h37390 (s : Reads G) : Core.Red G.1 G.2 e19061 e19065 :=
  baseFull (.red_app e19060 e19063 e19027 (h37388 s) ⟨by decide, by decide⟩)

private theorem h37396 (s : Reads G) : Core.Red G.1 G.2 e3399 e19069 :=
  baseFull (.red_delta 110 3 0 [Level.zero,Level.zero,Level.zero] e2120 e2115 e19069 rfl s.plain108 s.elim108 s.v108 s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h37397 (s : Reads G) : Core.Red G.1 G.2 e3400 e19070 :=
  baseFull (.red_app e3399 e19069 e1 (h37396 s) ⟨by decide, by decide⟩)

private theorem h37398 (s : Reads G) : Core.Red G.1 G.2 e3401 e19071 :=
  baseFull (.red_app e3400 e19070 e1 (h37397 s) ⟨by decide, by decide⟩)

private theorem h37399 (s : Reads G) : Core.Red G.1 G.2 e3402 e19072 :=
  baseFull (.red_app e3401 e19071 e1 (h37398 s) ⟨by decide, by decide⟩)

private theorem h37400 (s : Reads G) : Core.Red G.1 G.2 e3407 e19073 :=
  baseFull (.red_app e3402 e19072 e3406 (h37399 s) ⟨by decide, by decide⟩)

private theorem h37401 (s : Reads G) : Core.Red G.1 G.2 e18990 e19074 :=
  baseFull (.red_app e3407 e19073 e4964 (h37400 s) ⟨by decide, by decide⟩)

private theorem h37402 (s : Reads G) : Core.Red G.1 G.2 e19027 e19075 :=
  baseFull (.red_app e18990 e19074 e339 (h37401 s) ⟨by decide, by decide⟩)

private theorem h37407 (s : Reads G) : Core.Red G.1 G.2 e19070 e19078 :=
  baseFull (.red_beta e0 e19068 e1 e19078 (by exact plugCorrect [e1] rfl e19068 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37408 (s : Reads G) : Core.Red G.1 G.2 e19071 e19079 :=
  baseFull (.red_app e19070 e19078 e1 (h37407 s) ⟨by decide, by decide⟩)

private theorem h37412 (s : Reads G) : Core.Red G.1 G.2 e19079 e19081 :=
  baseFull (.red_beta e0 e19077 e1 e19081 (by exact plugCorrect [e1] rfl e19077 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37413 (s : Reads G) : Core.Red G.1 G.2 e19071 e19081 :=
  baseFull (.red_trans e19071 e19079 e19081 (h37408 s) (h37412 s) ⟨by decide, by decide⟩)

private theorem h37414 (s : Reads G) : Core.Red G.1 G.2 e19072 e19082 :=
  baseFull (.red_app e19071 e19081 e1 (h37413 s) ⟨by decide, by decide⟩)

private theorem h37417 (s : Reads G) : Core.Red G.1 G.2 e19082 e19083 :=
  baseFull (.red_beta e5281 e19080 e1 e19083 (by exact plugCorrect [e1] rfl e19080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37418 (s : Reads G) : Core.Red G.1 G.2 e19072 e19083 :=
  baseFull (.red_trans e19072 e19082 e19083 (h37414 s) (h37417 s) ⟨by decide, by decide⟩)

private theorem h37419 (s : Reads G) : Core.Red G.1 G.2 e19073 e19084 :=
  baseFull (.red_app e19072 e19083 e3406 (h37418 s) ⟨by decide, by decide⟩)

private theorem h37423 (s : Reads G) : Core.Red G.1 G.2 e19084 e19085 :=
  baseFull (.red_beta e19016 e2116 e3406 e19085 (by exact plugCorrect [e3406] rfl e2116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37424 (s : Reads G) : Core.Red G.1 G.2 e19073 e19085 :=
  baseFull (.red_trans e19073 e19084 e19085 (h37419 s) (h37423 s) ⟨by decide, by decide⟩)

private theorem h37425 (s : Reads G) : Core.Red G.1 G.2 e19074 e19086 :=
  baseFull (.red_app e19073 e19085 e4964 (h37424 s) ⟨by decide, by decide⟩)

private theorem h37426 (s : Reads G) : Core.Red G.1 G.2 e19075 e19087 :=
  baseFull (.red_app e19074 e19086 e339 (h37425 s) ⟨by decide, by decide⟩)

private theorem h37441 (s : Reads G) : Core.Red G.1 G.2 e3403 e19101 :=
  baseFull (.red_delta 111 1 0 [Level.zero] e2163 e2149 e19101 rfl s.plain113 s.elim113 s.v113 s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h37442 (s : Reads G) : Core.Red G.1 G.2 e3404 e19102 :=
  baseFull (.red_app e3403 e19101 e1 (h37441 s) ⟨by decide, by decide⟩)

private theorem h37443 (s : Reads G) : Core.Red G.1 G.2 e3406 e19103 :=
  baseFull (.red_app e3404 e19102 e3405 (h37442 s) ⟨by decide, by decide⟩)

private theorem h37457 (s : Reads G) : Core.Red G.1 G.2 e19102 e19114 :=
  baseFull (.red_beta e0 e19100 e1 e19114 (by exact plugCorrect [e1] rfl e19100 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37458 (s : Reads G) : Core.Red G.1 G.2 e19103 e19115 :=
  baseFull (.red_app e19102 e19114 e3405 (h37457 s) ⟨by decide, by decide⟩)

private theorem h37473 (s : Reads G) : Core.Red G.1 G.2 e19115 e19121 :=
  baseFull (.red_beta e2165 e19113 e3405 e19121 (by exact plugCorrect [e3405] rfl e19113 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37474 (s : Reads G) : Core.Red G.1 G.2 e19103 e19121 :=
  baseFull (.red_trans e19103 e19115 e19121 (h37458 s) (h37473 s) ⟨by decide, by decide⟩)

private theorem h37475 (s : Reads G) : Core.Red G.1 G.2 e3406 e19121 :=
  baseFull (.red_trans e3406 e19103 e19121 (h37443 s) (h37474 s) ⟨by decide, by decide⟩)

private theorem h37482 (s : Reads G) : Core.Red G.1 G.2 e19085 e19120 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 107 0 e3406 e19121 e19120 (.inr (h37475 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨108,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e19120],s.hsub.fields,by decide,s.hsub.parent,IotaWitness.spine 108 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e19120],getOfLookup rfl,⟨rfl,⟨0,s.hsub.data⟩,rfl,s.hsub.universes.symm⟩⟩

private theorem h37483 (s : Reads G) : Core.Red G.1 G.2 e19086 e19122 :=
  baseFull (.red_app e19085 e19120 e4964 (h37482 s) ⟨by decide, by decide⟩)

private theorem h37488 (s : Reads G) : Core.Red G.1 G.2 e19122 e19125 :=
  baseFull (.red_beta e1 e19119 e4964 e19125 (by exact plugCorrect [e4964] rfl e19119 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37489 (s : Reads G) : Core.Red G.1 G.2 e19086 e19125 :=
  baseFull (.red_trans e19086 e19122 e19125 (h37483 s) (h37488 s) ⟨by decide, by decide⟩)

private theorem h37490 (s : Reads G) : Core.Red G.1 G.2 e19087 e19126 :=
  baseFull (.red_app e19086 e19125 e339 (h37489 s) ⟨by decide, by decide⟩)

private theorem h37493 (s : Reads G) : Core.Red G.1 G.2 e19126 e19127 :=
  baseFull (.red_beta e1 e19124 e339 e19127 (by exact plugCorrect [e339] rfl e19124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37494 (s : Reads G) : Core.Red G.1 G.2 e19087 e19127 :=
  baseFull (.red_trans e19087 e19126 e19127 (h37490 s) (h37493 s) ⟨by decide, by decide⟩)

private theorem h37498 (s : Reads G) : Core.Red G.1 G.2 e19092 e19129 :=
  baseFull (.red_delta 105 1 0 [Level.zero] e2143 e2140 e19129 rfl s.plain112 s.elim112 s.v112 s.c112 (by lv) ⟨by decide, by decide⟩)

private theorem h37499 (s : Reads G) : Core.Red G.1 G.2 e19107 e19130 :=
  baseFull (.red_app e19092 e19129 e1 (h37498 s) ⟨by decide, by decide⟩)

private theorem h37500 (s : Reads G) : Core.Red G.1 G.2 e19116 e19131 :=
  baseFull (.red_app e19107 e19130 e3405 (h37499 s) ⟨by decide, by decide⟩)

private theorem h37501 (s : Reads G) : Core.Red G.1 G.2 e19123 e19132 :=
  baseFull (.red_app e19116 e19131 e4964 (h37500 s) ⟨by decide, by decide⟩)

private theorem h37502 (s : Reads G) : Core.Red G.1 G.2 e19127 e19133 :=
  baseFull (.red_app e19123 e19132 e339 (h37501 s) ⟨by decide, by decide⟩)

private theorem h37505 (s : Reads G) : Core.Red G.1 G.2 e19130 e19134 :=
  baseFull (.red_beta e0 e19128 e1 e19134 (by exact plugCorrect [e1] rfl e19128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37506 (s : Reads G) : Core.Red G.1 G.2 e19131 e19135 :=
  baseFull (.red_app e19130 e19134 e3405 (h37505 s) ⟨by decide, by decide⟩)

private theorem h37509 (s : Reads G) : Core.Red G.1 G.2 e19135 e19136 :=
  baseFull (.red_beta e2165 e2141 e3405 e19136 (by exact plugCorrect [e3405] rfl e2141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37510 (s : Reads G) : Core.Red G.1 G.2 e19131 e19136 :=
  baseFull (.red_trans e19131 e19135 e19136 (h37506 s) (h37509 s) ⟨by decide, by decide⟩)

private theorem h37511 (s : Reads G) : Core.Red G.1 G.2 e19132 e19137 :=
  baseFull (.red_app e19131 e19136 e4964 (h37510 s) ⟨by decide, by decide⟩)

private theorem h37512 (s : Reads G) : Core.Red G.1 G.2 e19133 e19138 :=
  baseFull (.red_app e19132 e19137 e339 (h37511 s) ⟨by decide, by decide⟩)

private theorem h37514 (s : Reads G) : Core.Red G.1 G.2 e3405 e2219 :=
  baseFull (.red_delta 106 0 0 [] e2219 e2165 e2219 rfl s.plain114 s.elim114 s.v114 s.c114 (by lv) ⟨by decide, by decide⟩)

private theorem h37519 (s : Reads G) : Core.Red G.1 G.2 e19136 e2218 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 102 0 e3405 e2219 e2218 (.inr (h37514 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨103,1,1,0,0,[Level.zero],[e1,e2218],s.sub.fields,by decide,s.sub.parent,IotaWitness.spine 103 [Level.zero] [e1,e2218],getOfLookup rfl,⟨rfl,⟨0,s.sub.data⟩,rfl,s.sub.universes.symm⟩⟩

private theorem h37520 (s : Reads G) : Core.Red G.1 G.2 e19137 e19032 :=
  baseFull (.red_app e19136 e2218 e4964 (h37519 s) ⟨by decide, by decide⟩)

private theorem h37521 (s : Reads G) : Core.Red G.1 G.2 e19138 e19139 :=
  baseFull (.red_app e19137 e19032 e339 (h37520 s) ⟨by decide, by decide⟩)

private theorem h37532 (s : Reads G) : Core.Red G.1 G.2 e19140 e19143 :=
  baseFull (.red_beta e1 e2216 e4964 e19143 (by exact plugCorrect [e4964] rfl e2216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37533 (s : Reads G) : Core.Red G.1 G.2 e19141 e19144 :=
  baseFull (.red_app e19140 e19143 e339 (h37532 s) ⟨by decide, by decide⟩)

private theorem h37539 (s : Reads G) : Core.Red G.1 G.2 e19144 e19147 :=
  baseFull (.red_beta e1 e19142 e339 e19147 (by exact plugCorrect [e339] rfl e19142 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37540 (s : Reads G) : Core.Red G.1 G.2 e19141 e19147 :=
  baseFull (.red_trans e19141 e19144 e19147 (h37533 s) (h37539 s) ⟨by decide, by decide⟩)

private theorem h37541 (s : Reads G) : Core.Red G.1 G.2 e19145 e19148 :=
  baseFull (.red_app e435 e5428 e339 (h1204 s) ⟨by decide, by decide⟩)

private theorem h37542 (s : Reads G) : Core.Red G.1 G.2 e19146 e19149 :=
  baseFull (.red_app e19145 e19148 e2213 (h37541 s) ⟨by decide, by decide⟩)

private theorem h37543 (s : Reads G) : Core.Red G.1 G.2 e19147 e19150 :=
  baseFull (.red_app e19146 e19149 e4964 (h37542 s) ⟨by decide, by decide⟩)

private theorem h37544 (s : Reads G) : Core.Red G.1 G.2 e19148 e19151 :=
  baseFull (.red_app e5428 e5440 e339 (h1229 s) ⟨by decide, by decide⟩)

private theorem h37551 (s : Reads G) : Core.Red G.1 G.2 e19151 e19155 :=
  baseFull (.red_beta e1 e5439 e339 e19155 (by exact plugCorrect [e339] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37552 (s : Reads G) : Core.Red G.1 G.2 e19148 e19155 :=
  baseFull (.red_trans e19148 e19151 e19155 (h37544 s) (h37551 s) ⟨by decide, by decide⟩)

private theorem h37553 (s : Reads G) : Core.Red G.1 G.2 e19149 e19156 :=
  baseFull (.red_app e19148 e19155 e2213 (h37552 s) ⟨by decide, by decide⟩)

private theorem h37559 (s : Reads G) : Core.Red G.1 G.2 e19156 e19158 :=
  baseFull (.red_beta e5434 e19154 e2213 e19158 (by exact plugCorrect [e2213] rfl e19154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37560 (s : Reads G) : Core.Red G.1 G.2 e19149 e19158 :=
  baseFull (.red_trans e19149 e19156 e19158 (h37553 s) (h37559 s) ⟨by decide, by decide⟩)

private theorem h37561 (s : Reads G) : Core.Red G.1 G.2 e19150 e19159 :=
  baseFull (.red_app e19149 e19158 e4964 (h37560 s) ⟨by decide, by decide⟩)

private theorem h37562 (s : Reads G) : Core.Red G.1 G.2 e19152 e19160 :=
  baseFull (.red_app e5435 e5482 e339 (h1295 s) ⟨by decide, by decide⟩)

private theorem h37563 (s : Reads G) : Core.Red G.1 G.2 e19157 e19161 :=
  baseFull (.red_app e19152 e19160 e2213 (h37562 s) ⟨by decide, by decide⟩)

private theorem h37564 (s : Reads G) : Core.Red G.1 G.2 e19160 e19162 :=
  baseFull (.red_app e5482 e5509 e339 (h1345 s) ⟨by decide, by decide⟩)

private theorem h37568 (s : Reads G) : Core.Red G.1 G.2 e19162 e19164 :=
  baseFull (.red_beta e1 e5508 e339 e19164 (by exact plugCorrect [e339] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37569 (s : Reads G) : Core.Red G.1 G.2 e19160 e19164 :=
  baseFull (.red_trans e19160 e19162 e19164 (h37564 s) (h37568 s) ⟨by decide, by decide⟩)

private theorem h37570 (s : Reads G) : Core.Red G.1 G.2 e19161 e19165 :=
  baseFull (.red_app e19160 e19164 e2213 (h37569 s) ⟨by decide, by decide⟩)

private theorem h37594 (s : Reads G) : Core.Red G.1 G.2 e19165 e19178 :=
  baseFull (.red_beta e5434 e19163 e2213 e19178 (by exact plugCorrect [e2213] rfl e19163 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37603 (s : Reads G) : Core.Red G.1 G.2 e19178 e19180 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h37604 (s : Reads G) : Core.Red G.1 G.2 e19179 e19181 :=
  baseFull (.red_app e5780 e5784 e19169 (h1964 s) ⟨by decide, by decide⟩)

private theorem h37609 (s : Reads G) : Core.Red G.1 G.2 e19181 e19182 :=
  baseFull (.red_beta e5564 e5783 e19169 e19182 (by exact plugCorrect [e19169] rfl e5783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37610 (s : Reads G) : Core.Red G.1 G.2 e19179 e19182 :=
  baseFull (.red_trans e19179 e19181 e19182 (h37604 s) (h37609 s) ⟨by decide, by decide⟩)

private theorem h37611 (s : Reads G) : Core.Red G.1 G.2 e19180 e19183 :=
  baseFull (.red_app e19179 e19182 e19176 (h37610 s) ⟨by decide, by decide⟩)

private theorem h37613 (s : Reads G) : Core.Red G.1 G.2 e19183 e19169 :=
  baseFull (.red_beta e5568 e19169 e19176 e19169 (by exact plugCorrect [e19176] rfl e19169 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37614 (s : Reads G) : Core.Red G.1 G.2 e19180 e19169 :=
  baseFull (.red_trans e19180 e19183 e19169 (h37611 s) (h37613 s) ⟨by decide, by decide⟩)

private theorem h37615 (s : Reads G) : Core.Red G.1 G.2 e19178 e19169 :=
  baseFull (.red_trans e19178 e19180 e19169 (h37603 s) (h37614 s) ⟨by decide, by decide⟩)

private theorem h37616 (s : Reads G) : Core.Red G.1 G.2 e19165 e19169 :=
  baseFull (.red_trans e19165 e19178 e19169 (h37594 s) (h37615 s) ⟨by decide, by decide⟩)

private theorem h37617 (s : Reads G) : Core.Red G.1 G.2 e19161 e19169 :=
  baseFull (.red_trans e19161 e19165 e19169 (h37570 s) (h37616 s) ⟨by decide, by decide⟩)

private theorem h37618 (s : Reads G) : Core.Red G.1 G.2 e19157 e19169 :=
  baseFull (.red_trans e19157 e19161 e19169 (h37563 s) (h37617 s) ⟨by decide, by decide⟩)

private theorem h37623 (s : Reads G) : Core.Red G.1 G.2 e19158 e19167 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19157 e19169 e19167 (.inr (h37618 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e19167,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e19167,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h37624 (s : Reads G) : Core.Red G.1 G.2 e19159 e19184 :=
  baseFull (.red_app e19158 e19167 e4964 (h37623 s) ⟨by decide, by decide⟩)

private theorem h37626 (s : Reads G) : Core.Red G.1 G.2 e2213 e2212 :=
  baseFull (.red_delta 38 0 0 [] e2212 e441 e2212 rfl s.plain116 s.elim116 s.v116 s.c116 (by lv) ⟨by decide, by decide⟩)

private theorem h37627 (s : Reads G) : Core.Red G.1 G.2 e19166 e19185 :=
  baseFull (.red_app e2213 e2212 e339 (h37626 s) ⟨by decide, by decide⟩)

private theorem h37628 (s : Reads G) : Core.Red G.1 G.2 e19167 e19186 :=
  baseFull (.red_app e19166 e19185 e5462 (h37627 s) ⟨by decide, by decide⟩)

private theorem h37629 (s : Reads G) : Core.Red G.1 G.2 e19184 e19187 :=
  baseFull (.red_app e19167 e19186 e4964 (h37628 s) ⟨by decide, by decide⟩)

private theorem h37639 (s : Reads G) : Core.Red G.1 G.2 e19185 e19193 :=
  baseFull (.red_beta e1 e2211 e339 e19193 (by exact plugCorrect [e339] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37640 (s : Reads G) : Core.Red G.1 G.2 e19186 e19194 :=
  baseFull (.red_app e19185 e19193 e5462 (h37639 s) ⟨by decide, by decide⟩)

private theorem h37644 (s : Reads G) : Core.Red G.1 G.2 e19194 e19196 :=
  baseFull (.red_beta e498 e19192 e5462 e19196 (by exact plugCorrect [e5462] rfl e19192 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37645 (s : Reads G) : Core.Red G.1 G.2 e19186 e19196 :=
  baseFull (.red_trans e19186 e19194 e19196 (h37640 s) (h37644 s) ⟨by decide, by decide⟩)

private theorem h37646 (s : Reads G) : Core.Red G.1 G.2 e19187 e19197 :=
  baseFull (.red_app e19186 e19196 e4964 (h37645 s) ⟨by decide, by decide⟩)

private theorem h37655 (s : Reads G) : Core.Red G.1 G.2 e19197 e19202 :=
  baseFull (.red_beta e1 e19195 e4964 e19202 (by exact plugCorrect [e4964] rfl e19195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37656 (s : Reads G) : Core.Red G.1 G.2 e19187 e19202 :=
  baseFull (.red_trans e19187 e19197 e19202 (h37646 s) (h37655 s) ⟨by decide, by decide⟩)

private theorem h37662 (s : Reads G) : Core.Red G.1 G.2 e2178 e19206 :=
  baseFull (.red_delta 40 1 0 [(Level.succ Level.zero)] e2177 e2173 e19206 rfl s.plain117 s.elim117 s.v117 s.c117 (by lv) ⟨by decide, by decide⟩)

private theorem h37663 (s : Reads G) : Core.Red G.1 G.2 e2179 e19207 :=
  baseFull (.red_app e2178 e19206 e494 (h37662 s) ⟨by decide, by decide⟩)

private theorem h37664 (s : Reads G) : Core.Red G.1 G.2 e19198 e19208 :=
  baseFull (.red_app e2179 e19207 e4964 (h37663 s) ⟨by decide, by decide⟩)

private theorem h37665 (s : Reads G) : Core.Red G.1 G.2 e19199 e19209 :=
  baseFull (.red_app e19198 e19208 e339 (h37664 s) ⟨by decide, by decide⟩)

private theorem h37666 (s : Reads G) : Core.Red G.1 G.2 e19200 e19210 :=
  baseFull (.red_app e19199 e19209 e2184 (h37665 s) ⟨by decide, by decide⟩)

private theorem h37667 (s : Reads G) : Core.Red G.1 G.2 e19201 e19211 :=
  baseFull (.red_app e19200 e19210 e2207 (h37666 s) ⟨by decide, by decide⟩)

private theorem h37668 (s : Reads G) : Core.Red G.1 G.2 e19202 e19212 :=
  baseFull (.red_app e19201 e19211 e5462 (h37667 s) ⟨by decide, by decide⟩)

private theorem h37675 (s : Reads G) : Core.Red G.1 G.2 e19207 e19217 :=
  baseFull (.red_beta e5627 e19205 e494 e19217 (by exact plugCorrect [e494] rfl e19205 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37676 (s : Reads G) : Core.Red G.1 G.2 e19208 e19218 :=
  baseFull (.red_app e19207 e19217 e4964 (h37675 s) ⟨by decide, by decide⟩)

private theorem h37680 (s : Reads G) : Core.Red G.1 G.2 e19218 e19220 :=
  baseFull (.red_beta e1 e19216 e4964 e19220 (by exact plugCorrect [e4964] rfl e19216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37681 (s : Reads G) : Core.Red G.1 G.2 e19208 e19220 :=
  baseFull (.red_trans e19208 e19218 e19220 (h37676 s) (h37680 s) ⟨by decide, by decide⟩)

private theorem h37682 (s : Reads G) : Core.Red G.1 G.2 e19209 e19221 :=
  baseFull (.red_app e19208 e19220 e339 (h37681 s) ⟨by decide, by decide⟩)

private theorem h37685 (s : Reads G) : Core.Red G.1 G.2 e19221 e19222 :=
  baseFull (.red_beta e1 e19219 e339 e19222 (by exact plugCorrect [e339] rfl e19219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37686 (s : Reads G) : Core.Red G.1 G.2 e19209 e19222 :=
  baseFull (.red_trans e19209 e19221 e19222 (h37682 s) (h37685 s) ⟨by decide, by decide⟩)

private theorem h37687 (s : Reads G) : Core.Red G.1 G.2 e19210 e19223 :=
  baseFull (.red_app e19209 e19222 e2184 (h37686 s) ⟨by decide, by decide⟩)

private theorem h37698 (s : Reads G) : Core.Red G.1 G.2 e19223 e19227 :=
  baseFull (.red_beta e19214 e18787 e2184 e19227 (by exact plugCorrect [e2184] rfl e18787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37699 (s : Reads G) : Core.Red G.1 G.2 e19210 e19227 :=
  baseFull (.red_trans e19210 e19223 e19227 (h37687 s) (h37698 s) ⟨by decide, by decide⟩)

private theorem h37700 (s : Reads G) : Core.Red G.1 G.2 e19211 e19228 :=
  baseFull (.red_app e19210 e19227 e2207 (h37699 s) ⟨by decide, by decide⟩)

private theorem h37711 (s : Reads G) : Core.Red G.1 G.2 e19228 e19232 :=
  baseFull (.red_beta e5649 e19226 e2207 e19232 (by exact plugCorrect [e2207] rfl e19226 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37712 (s : Reads G) : Core.Red G.1 G.2 e19211 e19232 :=
  baseFull (.red_trans e19211 e19228 e19232 (h37700 s) (h37711 s) ⟨by decide, by decide⟩)

private theorem h37713 (s : Reads G) : Core.Red G.1 G.2 e19212 e19233 :=
  baseFull (.red_app e19211 e19232 e5462 (h37712 s) ⟨by decide, by decide⟩)

private theorem h37714 (s : Reads G) : Core.Red G.1 G.2 e19225 e19234 :=
  baseFull (.red_app e18784 e18796 e19224 (h36558 s) ⟨by decide, by decide⟩)

private theorem h37715 (s : Reads G) : Core.Red G.1 G.2 e19232 e19235 :=
  baseFull (.red_app e19225 e19234 e19231 (h37714 s) ⟨by decide, by decide⟩)

private theorem h37716 (s : Reads G) : Core.Red G.1 G.2 e19233 e19236 :=
  baseFull (.red_app e19232 e19235 e5462 (h37715 s) ⟨by decide, by decide⟩)

private theorem h37717 (s : Reads G) : Core.Red G.1 G.2 e19234 e19237 :=
  baseFull (.red_app e18796 e18803 e19224 (h36570 s) ⟨by decide, by decide⟩)

private theorem h37728 (s : Reads G) : Core.Red G.1 G.2 e19237 e19241 :=
  baseFull (.red_beta e18702 e18802 e19224 e19241 (by exact plugCorrect [e19224] rfl e18802 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37729 (s : Reads G) : Core.Red G.1 G.2 e19234 e19241 :=
  baseFull (.red_trans e19234 e19237 e19241 (h37717 s) (h37728 s) ⟨by decide, by decide⟩)

private theorem h37730 (s : Reads G) : Core.Red G.1 G.2 e19235 e19242 :=
  baseFull (.red_app e19234 e19241 e19231 (h37729 s) ⟨by decide, by decide⟩)

private theorem h37743 (s : Reads G) : Core.Red G.1 G.2 e19242 e19247 :=
  baseFull (.red_beta e18704 e19240 e19231 e19247 (by exact plugCorrect [e19231] rfl e19240 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37752 (s : Reads G) : Core.Red G.1 G.2 e19247 e19249 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e18669) (z := e19224) (s := e19245) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h37753 (s : Reads G) : Core.Red G.1 G.2 e19248 e19250 :=
  baseFull (.red_app e18809 e18813 e19224 (h36591 s) ⟨by decide, by decide⟩)

private theorem h37756 (s : Reads G) : Core.Red G.1 G.2 e19250 e19251 :=
  baseFull (.red_beta e18702 e18812 e19224 e19251 (by exact plugCorrect [e19224] rfl e18812 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37757 (s : Reads G) : Core.Red G.1 G.2 e19248 e19251 :=
  baseFull (.red_trans e19248 e19250 e19251 (h37753 s) (h37756 s) ⟨by decide, by decide⟩)

private theorem h37758 (s : Reads G) : Core.Red G.1 G.2 e19249 e19252 :=
  baseFull (.red_app e19248 e19251 e19245 (h37757 s) ⟨by decide, by decide⟩)

private theorem h37760 (s : Reads G) : Core.Red G.1 G.2 e19252 e19224 :=
  baseFull (.red_beta e18736 e19224 e19245 e19224 (by exact plugCorrect [e19245] rfl e19224 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37763 (s : Reads G) : Core.Red G.1 G.2 e19224 e19253 :=
  baseFull (.red_beta e1 e2183 e4964 e19253 (by exact plugCorrect [e4964] rfl e2183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37764 (s : Reads G) : Core.Red G.1 G.2 e19252 e19253 :=
  baseFull (.red_trans e19252 e19224 e19253 (h37760 s) (h37763 s) ⟨by decide, by decide⟩)

private theorem h37765 (s : Reads G) : Core.Red G.1 G.2 e19249 e19253 :=
  baseFull (.red_trans e19249 e19252 e19253 (h37758 s) (h37764 s) ⟨by decide, by decide⟩)

private theorem h37766 (s : Reads G) : Core.Red G.1 G.2 e19247 e19253 :=
  baseFull (.red_trans e19247 e19249 e19253 (h37752 s) (h37765 s) ⟨by decide, by decide⟩)

private theorem h37767 (s : Reads G) : Core.Red G.1 G.2 e19242 e19253 :=
  baseFull (.red_trans e19242 e19247 e19253 (h37743 s) (h37766 s) ⟨by decide, by decide⟩)

private theorem h37768 (s : Reads G) : Core.Red G.1 G.2 e19235 e19253 :=
  baseFull (.red_trans e19235 e19242 e19253 (h37730 s) (h37767 s) ⟨by decide, by decide⟩)

private theorem h37769 (s : Reads G) : Core.Red G.1 G.2 e19236 e19254 :=
  baseFull (.red_app e19235 e19253 e5462 (h37768 s) ⟨by decide, by decide⟩)

private theorem h37770 (s : Reads G) : Core.Red G.1 G.2 e19254 e4964 :=
  baseFull (.red_beta e2182 e4964 e5462 e4964 (by exact plugCorrect [e5462] rfl e4964 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37771 (s : Reads G) : Core.Red G.1 G.2 e19236 e4964 :=
  baseFull (.red_trans e19236 e19254 e4964 (h37769 s) (h37770 s) ⟨by decide, by decide⟩)

private theorem h37772 (s : Reads G) : Core.DefEq G.1 G.2 e19236 e4964 true :=
  baseFull (.defeq_red e19236 e4964 e4964 true true false (h37771 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4964 [] (Spine.spine_head e4964 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37773 (s : Reads G) : Core.DefEq G.1 G.2 e19233 e4964 true :=
  baseFull (.defeq_red e19233 e19236 e4964 true true true (h37716 s) (fun _ => h37772 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37774 (s : Reads G) : Core.DefEq G.1 G.2 e19212 e4964 true :=
  baseFull (.defeq_red e19212 e19233 e4964 true true true (h37713 s) (fun _ => h37773 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37775 (s : Reads G) : Core.DefEq G.1 G.2 e19202 e4964 true :=
  baseFull (.defeq_red e19202 e19212 e4964 true true true (h37668 s) (fun _ => h37774 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37776 (s : Reads G) : Core.DefEq G.1 G.2 e19187 e4964 true :=
  baseFull (.defeq_red e19187 e19202 e4964 true true true (h37656 s) (fun _ => h37775 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37777 (s : Reads G) : Core.DefEq G.1 G.2 e19184 e4964 true :=
  baseFull (.defeq_red e19184 e19187 e4964 true true true (h37629 s) (fun _ => h37776 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37778 (s : Reads G) : Core.DefEq G.1 G.2 e19159 e4964 true :=
  baseFull (.defeq_red e19159 e19184 e4964 true true true (h37624 s) (fun _ => h37777 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37779 (s : Reads G) : Core.DefEq G.1 G.2 e19150 e4964 true :=
  baseFull (.defeq_red e19150 e19159 e4964 true true true (h37561 s) (fun _ => h37778 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37780 (s : Reads G) : Core.DefEq G.1 G.2 e19147 e4964 true :=
  baseFull (.defeq_red e19147 e19150 e4964 true true true (h37543 s) (fun _ => h37779 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37781 (s : Reads G) : Core.DefEq G.1 G.2 e19141 e4964 true :=
  baseFull (.defeq_red e19141 e19147 e4964 true true true (h37540 s) (fun _ => h37780 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h37782 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e4964 2 :=
  baseFull (.normal_shape e4964 2 (.inr rfl) (.shape_other _ e4964 [] (Spine.spine_head e4964 (fun _ _ h => nomatch h)) (by trivial)))

private theorem h37783 (s : Reads G) : Core.DefEq G.1 G.2 e19139 e4964 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19139 e4964 e4964 e4964 [e4964,e339] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => relax (h37781 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,Expr.fvb]) (fun _ => h37782 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h37784 (s : Reads G) : Core.DefEq G.1 G.2 e19138 e4964 false :=
  baseFull (.defeq_red e19138 e19139 e4964 false false true (h37521 s) (fun _ => h37783 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37785 (s : Reads G) : Core.DefEq G.1 G.2 e19133 e4964 false :=
  baseFull (.defeq_red e19133 e19138 e4964 false false true (h37512 s) (fun _ => h37784 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37786 (s : Reads G) : Core.DefEq G.1 G.2 e19127 e4964 false :=
  baseFull (.defeq_red e19127 e19133 e4964 false false true (h37502 s) (fun _ => h37785 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37787 (s : Reads G) : Core.DefEq G.1 G.2 e19087 e4964 false :=
  baseFull (.defeq_red e19087 e19127 e4964 false false true (h37494 s) (fun _ => h37786 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37788 (s : Reads G) : Core.DefEq G.1 G.2 e19075 e4964 false :=
  baseFull (.defeq_red e19075 e19087 e4964 false false true (h37426 s) (fun _ => h37787 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37789 (s : Reads G) : Core.DefEq G.1 G.2 e19027 e4964 false :=
  baseFull (.defeq_red e19027 e19075 e4964 false false true (h37402 s) (fun _ => h37788 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37795 (s : Reads G) : Core.DefEq G.1 G.2 e19065 e19064 false :=
  baseFull (.defeq_app e19063 e19027 e19063 e4964 false false (fun h => (h rfl).elim) (fun _ => h37789 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19027,e19027]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19027,e4964]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h37796 (s : Reads G) : Core.DefEq G.1 G.2 e19061 e19064 false :=
  baseFull (.defeq_red e19061 e19065 e19064 false false true (h37390 s) (fun _ => h37795 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37797 (s : Reads G) : Core.DefEq G.1 G.2 e19064 e19061 false :=
  baseFull (.defeq_symm e19064 e19061 false false (h37796 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37798 (s : Reads G) : Core.DefEq G.1 G.2 e19062 e19061 false :=
  baseFull (.defeq_red e19062 e19064 e19061 false false true (h37389 s) (fun _ => h37797 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37799 (s : Reads G) : Core.DefEq G.1 G.2 e19058 e19061 false :=
  baseFull (.defeq_red e19058 e19062 e19061 false false true (h37387 s) (fun _ => h37798 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37800 (s : Reads G) : Core.DefEq G.1 G.2 e19061 e19058 false :=
  baseFull (.defeq_symm e19061 e19058 false false (h37799 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37801 (s : Reads G) : Core.DefEq G.1 G.2 e19059 e19058 false :=
  baseFull (.defeq_red e19059 e19061 e19058 false false true (h37386 s) (fun _ => h37800 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37802 (s : Reads G) : Core.DefEq G.1 G.2 e19055 e19058 false :=
  baseFull (.defeq_red e19055 e19059 e19058 false false true (h37384 s) (fun _ => h37801 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37803 (s : Reads G) : Core.DefEq G.1 G.2 e19058 e19055 false :=
  baseFull (.defeq_symm e19058 e19055 false false (h37802 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37804 (s : Reads G) : Core.DefEq G.1 G.2 e19056 e19055 false :=
  baseFull (.defeq_red e19056 e19058 e19055 false false true (h37383 s) (fun _ => h37803 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37805 (s : Reads G) : Core.DefEq G.1 G.2 e19046 e19055 false :=
  baseFull (.defeq_red e19046 e19056 e19055 false false true (h37381 s) (fun _ => h37804 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37806 (s : Reads G) : Core.DefEq G.1 G.2 e19055 e19046 false :=
  baseFull (.defeq_symm e19055 e19046 false false (h37805 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37808 (s : Reads G) : Core.Check G.1 G.2 e19029 e19052 :=
  baseFull (.check_app_open e19026 e19028 e19053 e19046 e19052 e19055 e19052 (h37366 s) (.inl rfl) (h37375 s) (fun _ => h37806 s) trivial (by exact plugCorrect [e19028] rfl e19052 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37826 (s : Reads G) : Core.Check G.1 G.2 e19255 e1 :=
  baseFull (.check_app e18990 e4974 e36 e1 e1 e1 e1 (h37302 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37845 (s : Reads G) : Core.Check G.1 G.2 e19256 e19272 :=
  baseFull (.check_app e2782 e19255 e2695 e1 e2694 e1 e19272 (h28404 s) (.inl rfl) (h37826 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19255] rfl e2694 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37846 (s : Reads G) : Core.Check G.1 G.2 e19032 e36 :=
  baseFull (.check_app e2218 e4964 e334 e1 e36 e1 e36 (h20383 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37847 (s : Reads G) : Core.Check G.1 G.2 e19257 e1 :=
  baseFull (.check_app e19032 e4972 e36 e1 e1 e1 e1 (h37846 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37862 (s : Reads G) : Core.Check G.1 G.2 e19258 e19278 :=
  baseFull (.check_app e19256 e19257 e19272 e1 e19271 e1 e19278 (h37845 s) (.inl rfl) (h37847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19257] rfl e19271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37870 (s : Reads G) : Core.Check G.1 G.2 e19259 e19282 :=
  baseFull (.check_app e19258 e4964 e19278 e1 e19277 e1 e19282 (h37862 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e19277 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37872 (s : Reads G) : Core.Check G.1 G.2 e3432 e3385 :=
  baseFull (.check_const 996 0 0 [] e3385 e3385 rfl s.c143 (by lv) ⟨by decide, by decide⟩)

private theorem h37879 (s : Reads G) : Core.Check G.1 G.2 e19260 e19285 :=
  baseFull (.check_app e3432 e19257 e3385 e1 e3384 e1 e19285 (h37872 s) (.inl rfl) (h37847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19257] rfl e3384 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37880 (s : Reads G) : Core.Red G.1 G.2 e19284 e19286 :=
  baseFull (.red_app e33 e5094 e19283 (h368 s) ⟨by decide, by decide⟩)

private theorem h37881 (s : Reads G) : Core.Red G.1 G.2 e19285 e19287 :=
  baseFull (.red_app e19284 e19286 e19257 (h37880 s) ⟨by decide, by decide⟩)

private theorem h37882 (s : Reads G) : Core.Red G.1 G.2 e19266 e19288 :=
  baseFull (.red_app e33 e5094 e19255 (h368 s) ⟨by decide, by decide⟩)

private theorem h37883 (s : Reads G) : Core.Red G.1 G.2 e19273 e19289 :=
  baseFull (.red_app e19266 e19288 e19257 (h37882 s) ⟨by decide, by decide⟩)

private theorem h37884 (s : Reads G) : Core.Red G.1 G.2 e19288 e19290 :=
  baseFull (.red_app e5094 e5099 e19255 (h379 s) ⟨by decide, by decide⟩)

private theorem h37885 (s : Reads G) : Core.Red G.1 G.2 e19289 e19291 :=
  baseFull (.red_app e19288 e19290 e19257 (h37884 s) ⟨by decide, by decide⟩)

private theorem h37886 (s : Reads G) : Core.Red G.1 G.2 e19286 e19292 :=
  baseFull (.red_app e5094 e5099 e19283 (h379 s) ⟨by decide, by decide⟩)

private theorem h37887 (s : Reads G) : Core.Red G.1 G.2 e19287 e19293 :=
  baseFull (.red_app e19286 e19292 e19257 (h37886 s) ⟨by decide, by decide⟩)

private theorem h37888 (s : Reads G) : Core.Red G.1 G.2 e19292 e19294 :=
  baseFull (.red_app e5099 e30 e19283 (h389 s) ⟨by decide, by decide⟩)

private theorem h37889 (s : Reads G) : Core.Red G.1 G.2 e19293 e19295 :=
  baseFull (.red_app e19292 e19294 e19257 (h37888 s) ⟨by decide, by decide⟩)

private theorem h37890 (s : Reads G) : Core.Red G.1 G.2 e19290 e19296 :=
  baseFull (.red_app e5099 e30 e19255 (h389 s) ⟨by decide, by decide⟩)

private theorem h37891 (s : Reads G) : Core.Red G.1 G.2 e19291 e19297 :=
  baseFull (.red_app e19290 e19296 e19257 (h37890 s) ⟨by decide, by decide⟩)

private theorem h37892 (s : Reads G) : Core.Red G.1 G.2 e19255 e19298 :=
  baseFull (.red_app e18990 e19074 e4974 (h37401 s) ⟨by decide, by decide⟩)

private theorem h37893 (s : Reads G) : Core.Red G.1 G.2 e19298 e19299 :=
  baseFull (.red_app e19074 e19086 e4974 (h37425 s) ⟨by decide, by decide⟩)

private theorem h37894 (s : Reads G) : Core.Red G.1 G.2 e19299 e19300 :=
  baseFull (.red_app e19086 e19125 e4974 (h37489 s) ⟨by decide, by decide⟩)

private theorem h37897 (s : Reads G) : Core.Red G.1 G.2 e19300 e19301 :=
  baseFull (.red_beta e1 e19124 e4974 e19301 (by exact plugCorrect [e4974] rfl e19124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37898 (s : Reads G) : Core.Red G.1 G.2 e19299 e19301 :=
  baseFull (.red_trans e19299 e19300 e19301 (h37894 s) (h37897 s) ⟨by decide, by decide⟩)

private theorem h37899 (s : Reads G) : Core.Red G.1 G.2 e19301 e19302 :=
  baseFull (.red_app e19123 e19132 e4974 (h37501 s) ⟨by decide, by decide⟩)

private theorem h37900 (s : Reads G) : Core.Red G.1 G.2 e19302 e19303 :=
  baseFull (.red_app e19132 e19137 e4974 (h37511 s) ⟨by decide, by decide⟩)

private theorem h37901 (s : Reads G) : Core.Red G.1 G.2 e19303 e19304 :=
  baseFull (.red_app e19137 e19032 e4974 (h37520 s) ⟨by decide, by decide⟩)

private theorem h37904 (s : Reads G) : Core.Red G.1 G.2 e19305 e19306 :=
  baseFull (.red_app e19140 e19143 e4974 (h37532 s) ⟨by decide, by decide⟩)

private theorem h37911 (s : Reads G) : Core.Red G.1 G.2 e19306 e19309 :=
  baseFull (.red_beta e1 e19142 e4974 e19309 (by exact plugCorrect [e4974] rfl e19142 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37912 (s : Reads G) : Core.Red G.1 G.2 e19305 e19309 :=
  baseFull (.red_trans e19305 e19306 e19309 (h37904 s) (h37911 s) ⟨by decide, by decide⟩)

private theorem h37913 (s : Reads G) : Core.Red G.1 G.2 e19307 e19310 :=
  baseFull (.red_app e435 e5428 e4974 (h1204 s) ⟨by decide, by decide⟩)

private theorem h37914 (s : Reads G) : Core.Red G.1 G.2 e19308 e19311 :=
  baseFull (.red_app e19307 e19310 e2213 (h37913 s) ⟨by decide, by decide⟩)

private theorem h37915 (s : Reads G) : Core.Red G.1 G.2 e19309 e19312 :=
  baseFull (.red_app e19308 e19311 e4964 (h37914 s) ⟨by decide, by decide⟩)

private theorem h37916 (s : Reads G) : Core.Red G.1 G.2 e19310 e19313 :=
  baseFull (.red_app e5428 e5440 e4974 (h1229 s) ⟨by decide, by decide⟩)

private theorem h37923 (s : Reads G) : Core.Red G.1 G.2 e19313 e19317 :=
  baseFull (.red_beta e1 e5439 e4974 e19317 (by exact plugCorrect [e4974] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37924 (s : Reads G) : Core.Red G.1 G.2 e19310 e19317 :=
  baseFull (.red_trans e19310 e19313 e19317 (h37916 s) (h37923 s) ⟨by decide, by decide⟩)

private theorem h37925 (s : Reads G) : Core.Red G.1 G.2 e19311 e19318 :=
  baseFull (.red_app e19310 e19317 e2213 (h37924 s) ⟨by decide, by decide⟩)

private theorem h37929 (s : Reads G) : Core.Red G.1 G.2 e19318 e19320 :=
  baseFull (.red_beta e5434 e19316 e2213 e19320 (by exact plugCorrect [e2213] rfl e19316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37930 (s : Reads G) : Core.Red G.1 G.2 e19311 e19320 :=
  baseFull (.red_trans e19311 e19318 e19320 (h37925 s) (h37929 s) ⟨by decide, by decide⟩)

private theorem h37931 (s : Reads G) : Core.Red G.1 G.2 e19312 e19321 :=
  baseFull (.red_app e19311 e19320 e4964 (h37930 s) ⟨by decide, by decide⟩)

private theorem h37932 (s : Reads G) : Core.Red G.1 G.2 e19314 e19322 :=
  baseFull (.red_app e5435 e5482 e4974 (h1295 s) ⟨by decide, by decide⟩)

private theorem h37933 (s : Reads G) : Core.Red G.1 G.2 e19319 e19323 :=
  baseFull (.red_app e19314 e19322 e2213 (h37932 s) ⟨by decide, by decide⟩)

private theorem h37934 (s : Reads G) : Core.Red G.1 G.2 e19322 e19324 :=
  baseFull (.red_app e5482 e5509 e4974 (h1345 s) ⟨by decide, by decide⟩)

private theorem h37938 (s : Reads G) : Core.Red G.1 G.2 e19324 e19326 :=
  baseFull (.red_beta e1 e5508 e4974 e19326 (by exact plugCorrect [e4974] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37939 (s : Reads G) : Core.Red G.1 G.2 e19322 e19326 :=
  baseFull (.red_trans e19322 e19324 e19326 (h37934 s) (h37938 s) ⟨by decide, by decide⟩)

private theorem h37940 (s : Reads G) : Core.Red G.1 G.2 e19323 e19327 :=
  baseFull (.red_app e19322 e19326 e2213 (h37939 s) ⟨by decide, by decide⟩)

private theorem h37943 (s : Reads G) : Core.Red G.1 G.2 e19327 e19328 :=
  baseFull (.red_beta e5434 e19325 e2213 e19328 (by exact plugCorrect [e2213] rfl e19325 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37951 (s : Reads G) : Core.Red G.1 G.2 e19328 e19331 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e4974) (ts := []) (x := e4972) (safe := e4972) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h3829 s)

private theorem h37952 (s : Reads G) : Core.Red G.1 G.2 e19329 e19332 :=
  baseFull (.red_app e5560 e5575 e19169 (h1491 s) ⟨by decide, by decide⟩)

private theorem h37965 (s : Reads G) : Core.Red G.1 G.2 e19332 e19337 :=
  baseFull (.red_beta e5564 e5574 e19169 e19337 (by exact plugCorrect [e19169] rfl e5574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37966 (s : Reads G) : Core.Red G.1 G.2 e19329 e19337 :=
  baseFull (.red_trans e19329 e19332 e19337 (h37952 s) (h37965 s) ⟨by decide, by decide⟩)

private theorem h37967 (s : Reads G) : Core.Red G.1 G.2 e19330 e19338 :=
  baseFull (.red_app e19329 e19337 e19176 (h37966 s) ⟨by decide, by decide⟩)

private theorem h37978 (s : Reads G) : Core.Red G.1 G.2 e19338 e19342 :=
  baseFull (.red_beta e5568 e19336 e19176 e19342 (by exact plugCorrect [e19176] rfl e19336 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37979 (s : Reads G) : Core.Red G.1 G.2 e19330 e19342 :=
  baseFull (.red_trans e19330 e19338 e19342 (h37967 s) (h37978 s) ⟨by decide, by decide⟩)

private theorem h37980 (s : Reads G) : Core.Red G.1 G.2 e19331 e19343 :=
  baseFull (.red_app e19330 e19342 e4972 (h37979 s) ⟨by decide, by decide⟩)

private theorem h37986 (s : Reads G) : Core.Red G.1 G.2 e19343 e19346 :=
  baseFull (.red_beta e1 e19341 e4972 e19346 (by exact plugCorrect [e4972] rfl e19341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38011 (s : Reads G) : Core.Red G.1 G.2 e19344 e19358 :=
  baseFull (.red_beta e1 e19175 e4972 e19358 (by exact plugCorrect [e4972] rfl e19175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38012 (s : Reads G) : Core.Red G.1 G.2 e19346 e19359 :=
  baseFull (.red_app e19344 e19358 e19345 (h38011 s) ⟨by decide, by decide⟩)

private theorem h38020 (s : Reads G) : Core.Red G.1 G.2 e19359 e19362 :=
  baseFull (.red_beta e19350 e19357 e19345 e19362 (by exact plugCorrect [e19345] rfl e19357 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38021 (s : Reads G) : Core.Red G.1 G.2 e19346 e19362 :=
  baseFull (.red_trans e19346 e19359 e19362 (h38012 s) (h38020 s) ⟨by decide, by decide⟩)

private theorem h38022 (s : Reads G) : Core.Red G.1 G.2 e19343 e19362 :=
  baseFull (.red_trans e19343 e19346 e19362 (h37986 s) (h38021 s) ⟨by decide, by decide⟩)

private theorem h38023 (s : Reads G) : Core.Red G.1 G.2 e19331 e19362 :=
  baseFull (.red_trans e19331 e19343 e19362 (h37980 s) (h38022 s) ⟨by decide, by decide⟩)

private theorem h38024 (s : Reads G) : Core.Red G.1 G.2 e19328 e19362 :=
  baseFull (.red_trans e19328 e19331 e19362 (h37951 s) (h38023 s) ⟨by decide, by decide⟩)

private theorem h38025 (s : Reads G) : Core.Red G.1 G.2 e19327 e19362 :=
  baseFull (.red_trans e19327 e19328 e19362 (h37943 s) (h38024 s) ⟨by decide, by decide⟩)

private theorem h38026 (s : Reads G) : Core.Red G.1 G.2 e19323 e19362 :=
  baseFull (.red_trans e19323 e19327 e19362 (h37940 s) (h38025 s) ⟨by decide, by decide⟩)

private theorem h38027 (s : Reads G) : Core.Red G.1 G.2 e19319 e19362 :=
  baseFull (.red_trans e19319 e19323 e19362 (h37933 s) (h38026 s) ⟨by decide, by decide⟩)

private theorem h38034 (s : Reads G) : Core.Red G.1 G.2 e19320 e19360 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19319 e19362 e19360 (.inr (h38027 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e19351,e19350,e19360,e19345],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e19351,e19350,e19360,e19345],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h38035 (s : Reads G) : Core.Red G.1 G.2 e19321 e19363 :=
  baseFull (.red_app e19320 e19360 e4964 (h38034 s) ⟨by decide, by decide⟩)

private theorem h38036 (s : Reads G) : Core.Red G.1 G.2 e19354 e19364 :=
  baseFull (.red_app e2213 e2212 e4974 (h37626 s) ⟨by decide, by decide⟩)

private theorem h38037 (s : Reads G) : Core.Red G.1 G.2 e19360 e19365 :=
  baseFull (.red_app e19354 e19364 e19345 (h38036 s) ⟨by decide, by decide⟩)

private theorem h38038 (s : Reads G) : Core.Red G.1 G.2 e19363 e19366 :=
  baseFull (.red_app e19360 e19365 e4964 (h38037 s) ⟨by decide, by decide⟩)

private theorem h38051 (s : Reads G) : Core.Red G.1 G.2 e19364 e19373 :=
  baseFull (.red_beta e1 e2211 e4974 e19373 (by exact plugCorrect [e4974] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38052 (s : Reads G) : Core.Red G.1 G.2 e19365 e19374 :=
  baseFull (.red_app e19364 e19373 e19345 (h38051 s) ⟨by decide, by decide⟩)

private theorem h38058 (s : Reads G) : Core.Red G.1 G.2 e19374 e19376 :=
  baseFull (.red_beta e19367 e19372 e19345 e19376 (by exact plugCorrect [e19345] rfl e19372 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38059 (s : Reads G) : Core.Red G.1 G.2 e19365 e19376 :=
  baseFull (.red_trans e19365 e19374 e19376 (h38052 s) (h38058 s) ⟨by decide, by decide⟩)

private theorem h38060 (s : Reads G) : Core.Red G.1 G.2 e19366 e19377 :=
  baseFull (.red_app e19365 e19376 e4964 (h38059 s) ⟨by decide, by decide⟩)

private theorem h38066 (s : Reads G) : Core.Red G.1 G.2 e19377 e19381 :=
  baseFull (.red_beta e1 e19375 e4964 e19381 (by exact plugCorrect [e4964] rfl e19375 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38067 (s : Reads G) : Core.Red G.1 G.2 e19366 e19381 :=
  baseFull (.red_trans e19366 e19377 e19381 (h38060 s) (h38066 s) ⟨by decide, by decide⟩)

private theorem h38068 (s : Reads G) : Core.Red G.1 G.2 e19378 e19382 :=
  baseFull (.red_app e19198 e19208 e4974 (h37664 s) ⟨by decide, by decide⟩)

private theorem h38069 (s : Reads G) : Core.Red G.1 G.2 e19379 e19383 :=
  baseFull (.red_app e19378 e19382 e2184 (h38068 s) ⟨by decide, by decide⟩)

private theorem h38070 (s : Reads G) : Core.Red G.1 G.2 e19380 e19384 :=
  baseFull (.red_app e19379 e19383 e2207 (h38069 s) ⟨by decide, by decide⟩)

private theorem h38071 (s : Reads G) : Core.Red G.1 G.2 e19381 e19385 :=
  baseFull (.red_app e19380 e19384 e19345 (h38070 s) ⟨by decide, by decide⟩)

private theorem h38072 (s : Reads G) : Core.Red G.1 G.2 e19382 e19386 :=
  baseFull (.red_app e19208 e19220 e4974 (h37681 s) ⟨by decide, by decide⟩)

private theorem h38083 (s : Reads G) : Core.Red G.1 G.2 e19386 e19391 :=
  baseFull (.red_beta e1 e19219 e4974 e19391 (by exact plugCorrect [e4974] rfl e19219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38084 (s : Reads G) : Core.Red G.1 G.2 e19382 e19391 :=
  baseFull (.red_trans e19382 e19386 e19391 (h38072 s) (h38083 s) ⟨by decide, by decide⟩)

private theorem h38085 (s : Reads G) : Core.Red G.1 G.2 e19383 e19392 :=
  baseFull (.red_app e19382 e19391 e2184 (h38084 s) ⟨by decide, by decide⟩)

private theorem h38090 (s : Reads G) : Core.Red G.1 G.2 e19392 e19395 :=
  baseFull (.red_beta e19214 e19390 e2184 e19395 (by exact plugCorrect [e2184] rfl e19390 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38091 (s : Reads G) : Core.Red G.1 G.2 e19383 e19395 :=
  baseFull (.red_trans e19383 e19392 e19395 (h38085 s) (h38090 s) ⟨by decide, by decide⟩)

private theorem h38092 (s : Reads G) : Core.Red G.1 G.2 e19384 e19396 :=
  baseFull (.red_app e19383 e19395 e2207 (h38091 s) ⟨by decide, by decide⟩)

private theorem h38095 (s : Reads G) : Core.Red G.1 G.2 e19396 e19397 :=
  baseFull (.red_beta e5649 e19394 e2207 e19397 (by exact plugCorrect [e2207] rfl e19394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38096 (s : Reads G) : Core.Red G.1 G.2 e19384 e19397 :=
  baseFull (.red_trans e19384 e19396 e19397 (h38092 s) (h38095 s) ⟨by decide, by decide⟩)

private theorem h38097 (s : Reads G) : Core.Red G.1 G.2 e19385 e19398 :=
  baseFull (.red_app e19384 e19397 e19345 (h38096 s) ⟨by decide, by decide⟩)

private theorem h38098 (s : Reads G) : Core.Red G.1 G.2 e19387 e19399 :=
  baseFull (.red_app e18670 e18697 e4974 (h36342 s) ⟨by decide, by decide⟩)

private theorem h38099 (s : Reads G) : Core.Red G.1 G.2 e19393 e19400 :=
  baseFull (.red_app e19387 e19399 e19224 (h38098 s) ⟨by decide, by decide⟩)

private theorem h38100 (s : Reads G) : Core.Red G.1 G.2 e19397 e19401 :=
  baseFull (.red_app e19393 e19400 e19231 (h38099 s) ⟨by decide, by decide⟩)

private theorem h38101 (s : Reads G) : Core.Red G.1 G.2 e19398 e19402 :=
  baseFull (.red_app e19397 e19401 e19345 (h38100 s) ⟨by decide, by decide⟩)

private theorem h38102 (s : Reads G) : Core.Red G.1 G.2 e19399 e19403 :=
  baseFull (.red_app e18697 e18714 e4974 (h36374 s) ⟨by decide, by decide⟩)

private theorem h38109 (s : Reads G) : Core.Red G.1 G.2 e19403 e19406 :=
  baseFull (.red_beta e1 e18713 e4974 e19406 (by exact plugCorrect [e4974] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38110 (s : Reads G) : Core.Red G.1 G.2 e19399 e19406 :=
  baseFull (.red_trans e19399 e19403 e19406 (h38102 s) (h38109 s) ⟨by decide, by decide⟩)

private theorem h38111 (s : Reads G) : Core.Red G.1 G.2 e19400 e19407 :=
  baseFull (.red_app e19399 e19406 e19224 (h38110 s) ⟨by decide, by decide⟩)

private theorem h38115 (s : Reads G) : Core.Red G.1 G.2 e19407 e19409 :=
  baseFull (.red_beta e18702 e19405 e19224 e19409 (by exact plugCorrect [e19224] rfl e19405 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38116 (s : Reads G) : Core.Red G.1 G.2 e19400 e19409 :=
  baseFull (.red_trans e19400 e19407 e19409 (h38111 s) (h38115 s) ⟨by decide, by decide⟩)

private theorem h38117 (s : Reads G) : Core.Red G.1 G.2 e19401 e19410 :=
  baseFull (.red_app e19400 e19409 e19231 (h38116 s) ⟨by decide, by decide⟩)

private theorem h38120 (s : Reads G) : Core.Red G.1 G.2 e19410 e19411 :=
  baseFull (.red_beta e18704 e19408 e19231 e19411 (by exact plugCorrect [e19231] rfl e19408 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38128 (s : Reads G) : Core.Red G.1 G.2 e19411 e19414 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e18669) (z := e19224) (s := e19245) (mj := e4974) (ts := []) (x := e4972) (safe := e4972) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h3829 s)

private theorem h38129 (s : Reads G) : Core.Red G.1 G.2 e19412 e19415 :=
  baseFull (.red_app e18730 e18743 e19224 (h36444 s) ⟨by decide, by decide⟩)

private theorem h38142 (s : Reads G) : Core.Red G.1 G.2 e19415 e19420 :=
  baseFull (.red_beta e18702 e18742 e19224 e19420 (by exact plugCorrect [e19224] rfl e18742 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38143 (s : Reads G) : Core.Red G.1 G.2 e19412 e19420 :=
  baseFull (.red_trans e19412 e19415 e19420 (h38129 s) (h38142 s) ⟨by decide, by decide⟩)

private theorem h38144 (s : Reads G) : Core.Red G.1 G.2 e19413 e19421 :=
  baseFull (.red_app e19412 e19420 e19245 (h38143 s) ⟨by decide, by decide⟩)

private theorem h38155 (s : Reads G) : Core.Red G.1 G.2 e19421 e19425 :=
  baseFull (.red_beta e18736 e19419 e19245 e19425 (by exact plugCorrect [e19245] rfl e19419 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38156 (s : Reads G) : Core.Red G.1 G.2 e19413 e19425 :=
  baseFull (.red_trans e19413 e19421 e19425 (h38144 s) (h38155 s) ⟨by decide, by decide⟩)

private theorem h38157 (s : Reads G) : Core.Red G.1 G.2 e19414 e19426 :=
  baseFull (.red_app e19413 e19425 e4972 (h38156 s) ⟨by decide, by decide⟩)

private theorem h38163 (s : Reads G) : Core.Red G.1 G.2 e19426 e19429 :=
  baseFull (.red_beta e1 e19424 e4972 e19429 (by exact plugCorrect [e4972] rfl e19424 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38169 (s : Reads G) : Core.Red G.1 G.2 e19427 e19432 :=
  baseFull (.red_beta e1 e19244 e4972 e19432 (by exact plugCorrect [e4972] rfl e19244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38170 (s : Reads G) : Core.Red G.1 G.2 e19429 e19433 :=
  baseFull (.red_app e19427 e19432 e19428 (h38169 s) ⟨by decide, by decide⟩)

private theorem h38172 (s : Reads G) : Core.Red G.1 G.2 e19433 e19431 :=
  baseFull (.red_beta e19430 e19431 e19428 e19431 (by exact plugCorrect [e19428] rfl e19431 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38175 (s : Reads G) : Core.Red G.1 G.2 e19431 e19434 :=
  baseFull (.red_beta e1 e19230 e4972 e19434 (by exact plugCorrect [e4972] rfl e19230 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38179 (s : Reads G) : Core.Red G.1 G.2 e19229 e19437 :=
  baseFull (.red_beta e1 e2206 e4964 e19437 (by exact plugCorrect [e4964] rfl e2206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38180 (s : Reads G) : Core.Red G.1 G.2 e19434 e19438 :=
  baseFull (.red_app e19229 e19437 e4972 (h38179 s) ⟨by decide, by decide⟩)

private theorem h38184 (s : Reads G) : Core.Red G.1 G.2 e19438 e19439 :=
  baseFull (.red_beta e1 e19436 e4972 e19439 (by exact plugCorrect [e4972] rfl e19436 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38185 (s : Reads G) : Core.Red G.1 G.2 e19434 e19439 :=
  baseFull (.red_trans e19434 e19438 e19439 (h38180 s) (h38184 s) ⟨by decide, by decide⟩)

private theorem h38186 (s : Reads G) : Core.Red G.1 G.2 e19431 e19439 :=
  baseFull (.red_trans e19431 e19434 e19439 (h38175 s) (h38185 s) ⟨by decide, by decide⟩)

private theorem h38187 (s : Reads G) : Core.Red G.1 G.2 e19433 e19439 :=
  baseFull (.red_trans e19433 e19431 e19439 (h38172 s) (h38186 s) ⟨by decide, by decide⟩)

private theorem h38188 (s : Reads G) : Core.Red G.1 G.2 e19429 e19439 :=
  baseFull (.red_trans e19429 e19433 e19439 (h38170 s) (h38187 s) ⟨by decide, by decide⟩)

private theorem h38189 (s : Reads G) : Core.Red G.1 G.2 e19426 e19439 :=
  baseFull (.red_trans e19426 e19429 e19439 (h38163 s) (h38188 s) ⟨by decide, by decide⟩)

private theorem h38190 (s : Reads G) : Core.Red G.1 G.2 e19414 e19439 :=
  baseFull (.red_trans e19414 e19426 e19439 (h38157 s) (h38189 s) ⟨by decide, by decide⟩)

private theorem h38191 (s : Reads G) : Core.Red G.1 G.2 e19411 e19439 :=
  baseFull (.red_trans e19411 e19414 e19439 (h38128 s) (h38190 s) ⟨by decide, by decide⟩)

private theorem h38192 (s : Reads G) : Core.Red G.1 G.2 e19410 e19439 :=
  baseFull (.red_trans e19410 e19411 e19439 (h38120 s) (h38191 s) ⟨by decide, by decide⟩)

private theorem h38193 (s : Reads G) : Core.Red G.1 G.2 e19401 e19439 :=
  baseFull (.red_trans e19401 e19410 e19439 (h38117 s) (h38192 s) ⟨by decide, by decide⟩)

private theorem h38194 (s : Reads G) : Core.Red G.1 G.2 e19402 e19440 :=
  baseFull (.red_app e19401 e19439 e19345 (h38193 s) ⟨by decide, by decide⟩)

private theorem h38200 (s : Reads G) : Core.Red G.1 G.2 e19440 e19443 :=
  baseFull (.red_beta e19367 e19435 e19345 e19443 (by exact plugCorrect [e19345] rfl e19435 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38201 (s : Reads G) : Core.Red G.1 G.2 e19402 e19443 :=
  baseFull (.red_trans e19402 e19440 e19443 (h38194 s) (h38200 s) ⟨by decide, by decide⟩)

private theorem h38204 (s : Reads G) : Core.Red G.1 G.2 e19444 e19445 :=
  baseFull (.red_app e19140 e19143 e4972 (h37532 s) ⟨by decide, by decide⟩)

private theorem h38210 (s : Reads G) : Core.Red G.1 G.2 e19445 e19448 :=
  baseFull (.red_beta e1 e19142 e4972 e19448 (by exact plugCorrect [e4972] rfl e19142 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38211 (s : Reads G) : Core.Red G.1 G.2 e19444 e19448 :=
  baseFull (.red_trans e19444 e19445 e19448 (h38204 s) (h38210 s) ⟨by decide, by decide⟩)

private theorem h38212 (s : Reads G) : Core.Red G.1 G.2 e19446 e19449 :=
  baseFull (.red_app e435 e5428 e4972 (h1204 s) ⟨by decide, by decide⟩)

private theorem h38213 (s : Reads G) : Core.Red G.1 G.2 e19447 e19450 :=
  baseFull (.red_app e19446 e19449 e2213 (h38212 s) ⟨by decide, by decide⟩)

private theorem h38214 (s : Reads G) : Core.Red G.1 G.2 e19448 e19451 :=
  baseFull (.red_app e19447 e19450 e4964 (h38213 s) ⟨by decide, by decide⟩)

private theorem h38215 (s : Reads G) : Core.Red G.1 G.2 e19449 e19452 :=
  baseFull (.red_app e5428 e5440 e4972 (h1229 s) ⟨by decide, by decide⟩)

private theorem h38222 (s : Reads G) : Core.Red G.1 G.2 e19452 e19456 :=
  baseFull (.red_beta e1 e5439 e4972 e19456 (by exact plugCorrect [e4972] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38223 (s : Reads G) : Core.Red G.1 G.2 e19449 e19456 :=
  baseFull (.red_trans e19449 e19452 e19456 (h38215 s) (h38222 s) ⟨by decide, by decide⟩)

private theorem h38224 (s : Reads G) : Core.Red G.1 G.2 e19450 e19457 :=
  baseFull (.red_app e19449 e19456 e2213 (h38223 s) ⟨by decide, by decide⟩)

private theorem h38228 (s : Reads G) : Core.Red G.1 G.2 e19457 e19459 :=
  baseFull (.red_beta e5434 e19455 e2213 e19459 (by exact plugCorrect [e2213] rfl e19455 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38229 (s : Reads G) : Core.Red G.1 G.2 e19450 e19459 :=
  baseFull (.red_trans e19450 e19457 e19459 (h38224 s) (h38228 s) ⟨by decide, by decide⟩)

private theorem h38230 (s : Reads G) : Core.Red G.1 G.2 e19451 e19460 :=
  baseFull (.red_app e19450 e19459 e4964 (h38229 s) ⟨by decide, by decide⟩)

private theorem h38231 (s : Reads G) : Core.Red G.1 G.2 e19453 e19461 :=
  baseFull (.red_app e5435 e5482 e4972 (h1295 s) ⟨by decide, by decide⟩)

private theorem h38232 (s : Reads G) : Core.Red G.1 G.2 e19458 e19462 :=
  baseFull (.red_app e19453 e19461 e2213 (h38231 s) ⟨by decide, by decide⟩)

private theorem h38233 (s : Reads G) : Core.Red G.1 G.2 e19461 e19463 :=
  baseFull (.red_app e5482 e5509 e4972 (h1345 s) ⟨by decide, by decide⟩)

private theorem h38237 (s : Reads G) : Core.Red G.1 G.2 e19463 e19465 :=
  baseFull (.red_beta e1 e5508 e4972 e19465 (by exact plugCorrect [e4972] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38238 (s : Reads G) : Core.Red G.1 G.2 e19461 e19465 :=
  baseFull (.red_trans e19461 e19463 e19465 (h38233 s) (h38237 s) ⟨by decide, by decide⟩)

private theorem h38239 (s : Reads G) : Core.Red G.1 G.2 e19462 e19466 :=
  baseFull (.red_app e19461 e19465 e2213 (h38238 s) ⟨by decide, by decide⟩)

private theorem h38242 (s : Reads G) : Core.Red G.1 G.2 e19466 e19345 :=
  baseFull (.red_beta e5434 e19464 e2213 e19345 (by exact plugCorrect [e2213] rfl e19464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38243 (s : Reads G) : Core.Red G.1 G.2 e19462 e19345 :=
  baseFull (.red_trans e19462 e19466 e19345 (h38239 s) (h38242 s) ⟨by decide, by decide⟩)

private theorem h38244 (s : Reads G) : Core.Infer G.1 G.2 e4972 e1 :=
  baseFull (.infer_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h38247 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e19345 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e19345 e4972 e4972 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e5488,e19169,e19176,e4972],[e5488,e19169,e19176],[],[],0,(Spine.spine_app _ e4972 _ [e5488,e19169,e19176] (Spine.spine_app _ e19176 _ [e5488,e19169] (Spine.spine_app _ e19169 _ [e5488] (Spine.spine_app _ e5488 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))),s.recKind28,s.recPrivate28,s.recData28,rfl,(.inl rfl)⟩ (h3827 s) ⟨e1,[],[],(h38244 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h38248 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19345 2 :=
  baseFull (.normal_stuck e19345 2 true (.inr rfl) (h38247 s))

private theorem h38249 (s : Reads G) : Core.DefEq G.1 G.2 e19462 e19345 true :=
  baseFull (.defeq_red_ev e19462 e19345 e19345 e19345 e19345 e19345 e19345 e19345 Level.zero true true false false (h38243 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,positiveLiteral,Expr.fvb]⟩) (fun _ => h38248 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38250 (s : Reads G) : Core.DefEq G.1 G.2 e19458 e19345 true :=
  baseFull (.defeq_red e19458 e19462 e19345 true true true (h38232 s) (fun _ => h38249 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38255 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19458 1 :=
  baseFull (.normal_shape e19458 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e434,e4972,e2213]) s.elim32 s.plain32))

private theorem h38257 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19459 1 :=
  baseFull (.normal_proj e19459 e19458 e5420 7 0 [] [e434,e4972,e2213] (Spine.spine_head e19459 (fun _ _ h => nomatch h)) (h38255 s) (Spine.spine_app _ e2213 _ [e434,e4972] (Spine.spine_app _ e4972 _ [e434] (Spine.spine_app _ e434 _ [] (Spine.spine_head e5420 (fun _ _ h => nomatch h))))) s.notCtor38257)

private theorem h38258 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19345 1 :=
  baseFull (.normal_stuck e19345 1 true (.inl rfl) (h38247 s))

private theorem h38260 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19441 1 :=
  baseFull (.normal_proj e19441 e19345 e5450 7 0 [] [e5488,e19169,e19176,e4972] (Spine.spine_head e19441 (fun _ _ h => nomatch h)) (h38258 s) (Spine.spine_app _ e4972 _ [e5488,e19169,e19176] (Spine.spine_app _ e19176 _ [e5488,e19169] (Spine.spine_app _ e19169 _ [e5488] (Spine.spine_app _ e5488 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))) s.notCtor38260)

private theorem h38261 (s : Reads G) : Core.DefEq G.1 G.2 e19459 e19441 true :=
  baseFull (.defeq_proj 7 0 e19458 e19345 true true (fun _ => h38250 s) (h38257 s) (h38260 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38262 (s : Reads G) : Core.Red G.1 G.2 e19458 e19345 :=
  baseFull (.red_trans e19458 e19462 e19345 (h38232 s) (h38243 s) ⟨by decide, by decide⟩)

private theorem h38264 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e19460 true :=
  baseFull (.stuck_proj e19460 e19458 e19345 7 0 [e4964] (by decide) (Spine.spine_app _ e4964 _ [] (Spine.spine_head e19459 (fun _ _ h => nomatch h))) true (fun _ => h38262 s) (by intro h; first | rfl | cases h) (h38247 s))

private theorem h38265 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19460 2 :=
  baseFull (.normal_stuck e19460 2 true (.inr rfl) (h38264 s))

private theorem h38267 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e19442 true :=
  baseFull (.stuck_proj e19442 e19345 e19345 7 0 [e4964] (by decide) (Spine.spine_app _ e4964 _ [] (Spine.spine_head e19441 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h38247 s))

private theorem h38268 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19442 2 :=
  baseFull (.normal_stuck e19442 2 true (.inr rfl) (h38267 s))

private theorem h38269 (s : Reads G) : Core.DefEq G.1 G.2 e19460 e19442 true :=
  baseFull (.defeq_app_ev e19459 e4964 e19441 e4964 e19460 e19442 true true (fun _ => h38261 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,Expr.fvb]⟩, (fun _ => h38265 s), (fun _ => h38268 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h38270 (s : Reads G) : Core.DefEq G.1 G.2 e19451 e19442 true :=
  baseFull (.defeq_red e19451 e19460 e19442 true true true (h38230 s) (fun _ => h38269 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38271 (s : Reads G) : Core.DefEq G.1 G.2 e19448 e19442 true :=
  baseFull (.defeq_red e19448 e19451 e19442 true true true (h38214 s) (fun _ => h38270 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38272 (s : Reads G) : Core.DefEq G.1 G.2 e19444 e19442 true :=
  baseFull (.defeq_red e19444 e19448 e19442 true true true (h38211 s) (fun _ => h38271 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38273 (s : Reads G) : Core.DefEq G.1 G.2 e19257 e19442 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19257 e19442 e19442 e19442 [e4964,e4972] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => relax (h38272 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,Expr.fvb]) (fun _ => h38268 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38274 (s : Reads G) : Core.DefEq G.1 G.2 e19442 e19257 false :=
  baseFull (.defeq_symm e19442 e19257 false false (h38273 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38280 (s : Reads G) : Core.DefEq G.1 G.2 e19443 e19283 false :=
  baseFull (.defeq_app e2203 e19442 e2203 e19257 false false (fun h => (h rfl).elim) (fun _ => h38274 s) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19442]) s.elim118 s.plain118) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19257]) s.elim118 s.plain118) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38281 (s : Reads G) : Core.DefEq G.1 G.2 e19402 e19283 false :=
  baseFull (.defeq_red e19402 e19443 e19283 false false true (h38201 s) (fun _ => h38280 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38282 (s : Reads G) : Core.DefEq G.1 G.2 e19398 e19283 false :=
  baseFull (.defeq_red e19398 e19402 e19283 false false true (h38101 s) (fun _ => h38281 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38283 (s : Reads G) : Core.DefEq G.1 G.2 e19385 e19283 false :=
  baseFull (.defeq_red e19385 e19398 e19283 false false true (h38097 s) (fun _ => h38282 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38284 (s : Reads G) : Core.DefEq G.1 G.2 e19381 e19283 false :=
  baseFull (.defeq_red e19381 e19385 e19283 false false true (h38071 s) (fun _ => h38283 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38285 (s : Reads G) : Core.DefEq G.1 G.2 e19366 e19283 false :=
  baseFull (.defeq_red e19366 e19381 e19283 false false true (h38067 s) (fun _ => h38284 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38286 (s : Reads G) : Core.DefEq G.1 G.2 e19363 e19283 false :=
  baseFull (.defeq_red e19363 e19366 e19283 false false true (h38038 s) (fun _ => h38285 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38287 (s : Reads G) : Core.DefEq G.1 G.2 e19321 e19283 false :=
  baseFull (.defeq_red e19321 e19363 e19283 false false true (h38035 s) (fun _ => h38286 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38288 (s : Reads G) : Core.DefEq G.1 G.2 e19312 e19283 false :=
  baseFull (.defeq_red e19312 e19321 e19283 false false true (h37931 s) (fun _ => h38287 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38289 (s : Reads G) : Core.DefEq G.1 G.2 e19309 e19283 false :=
  baseFull (.defeq_red e19309 e19312 e19283 false false true (h37915 s) (fun _ => h38288 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38290 (s : Reads G) : Core.DefEq G.1 G.2 e19305 e19283 false :=
  baseFull (.defeq_red e19305 e19309 e19283 false false true (h37912 s) (fun _ => h38289 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38291 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19283 2 :=
  baseFull (.normal_shape e19283 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19257]) s.elim118 s.plain118))

private theorem h38292 (s : Reads G) : Core.DefEq G.1 G.2 e19304 e19283 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19304 e19283 e19283 e19283 [e4964,e4974] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => h38290 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,Expr.fvb]) (fun _ => h38291 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38293 (s : Reads G) : Core.DefEq G.1 G.2 e19303 e19283 false :=
  baseFull (.defeq_red e19303 e19304 e19283 false false true (h37901 s) (fun _ => h38292 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38294 (s : Reads G) : Core.DefEq G.1 G.2 e19302 e19283 false :=
  baseFull (.defeq_red e19302 e19303 e19283 false false true (h37900 s) (fun _ => h38293 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38295 (s : Reads G) : Core.DefEq G.1 G.2 e19301 e19283 false :=
  baseFull (.defeq_red e19301 e19302 e19283 false false true (h37899 s) (fun _ => h38294 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38296 (s : Reads G) : Core.DefEq G.1 G.2 e19299 e19283 false :=
  baseFull (.defeq_red e19299 e19301 e19283 false false true (h37898 s) (fun _ => h38295 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38297 (s : Reads G) : Core.DefEq G.1 G.2 e19298 e19283 false :=
  baseFull (.defeq_red e19298 e19299 e19283 false false true (h37893 s) (fun _ => h38296 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38298 (s : Reads G) : Core.DefEq G.1 G.2 e19255 e19283 false :=
  baseFull (.defeq_red e19255 e19298 e19283 false false true (h37892 s) (fun _ => h38297 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38303 (s : Reads G) : Core.DefEq G.1 G.2 e19296 e19294 false :=
  baseFull (.defeq_app e30 e19255 e30 e19283 false false (fun h => (h rfl).elim) (fun _ => h38298 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19255]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19283]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38308 (s : Reads G) : Core.DefEq G.1 G.2 e19297 e19295 false :=
  baseFull (.defeq_app e19296 e19257 e19294 e19257 false false (fun _ => h38303 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19255,e19257]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19283,e19257]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38309 (s : Reads G) : Core.DefEq G.1 G.2 e19291 e19295 false :=
  baseFull (.defeq_red e19291 e19297 e19295 false false true (h37891 s) (fun _ => h38308 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38310 (s : Reads G) : Core.DefEq G.1 G.2 e19295 e19291 false :=
  baseFull (.defeq_symm e19295 e19291 false false (h38309 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38311 (s : Reads G) : Core.DefEq G.1 G.2 e19293 e19291 false :=
  baseFull (.defeq_red e19293 e19295 e19291 false false true (h37889 s) (fun _ => h38310 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38312 (s : Reads G) : Core.DefEq G.1 G.2 e19287 e19291 false :=
  baseFull (.defeq_red e19287 e19293 e19291 false false true (h37887 s) (fun _ => h38311 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38313 (s : Reads G) : Core.DefEq G.1 G.2 e19291 e19287 false :=
  baseFull (.defeq_symm e19291 e19287 false false (h38312 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38314 (s : Reads G) : Core.DefEq G.1 G.2 e19289 e19287 false :=
  baseFull (.defeq_red e19289 e19291 e19287 false false true (h37885 s) (fun _ => h38313 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38315 (s : Reads G) : Core.DefEq G.1 G.2 e19273 e19287 false :=
  baseFull (.defeq_red e19273 e19289 e19287 false false true (h37883 s) (fun _ => h38314 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38316 (s : Reads G) : Core.DefEq G.1 G.2 e19287 e19273 false :=
  baseFull (.defeq_symm e19287 e19273 false false (h38315 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38317 (s : Reads G) : Core.DefEq G.1 G.2 e19285 e19273 false :=
  baseFull (.defeq_red e19285 e19287 e19273 false false true (h37881 s) (fun _ => h38316 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38319 (s : Reads G) : Core.Check G.1 G.2 e19261 e19281 :=
  baseFull (.check_app_open e19259 e19260 e19282 e19273 e19281 e19285 e19281 (h37870 s) (.inl rfl) (h37879 s) (fun _ => h38317 s) trivial (by exact plugCorrect [e19260] rfl e19281 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38320 (s : Reads G) : Core.Check G.1 G.2 e19264 e18997 :=
  baseFull (.check_fvar 2 e18997 ⟨by decide, by decide⟩)

private theorem h38321 (s : Reads G) : Core.Red G.1 G.2 e18996 e19467 :=
  baseFull (.red_app e33 e5094 e18995 (h368 s) ⟨by decide, by decide⟩)

private theorem h38322 (s : Reads G) : Core.Red G.1 G.2 e18997 e19468 :=
  baseFull (.red_app e18996 e19467 e4964 (h38321 s) ⟨by decide, by decide⟩)

private theorem h38323 (s : Reads G) : Core.Red G.1 G.2 e19274 e19469 :=
  baseFull (.red_app e33 e5094 e19257 (h368 s) ⟨by decide, by decide⟩)

private theorem h38324 (s : Reads G) : Core.Red G.1 G.2 e19279 e19470 :=
  baseFull (.red_app e19274 e19469 e4964 (h38323 s) ⟨by decide, by decide⟩)

private theorem h38325 (s : Reads G) : Core.Red G.1 G.2 e19469 e19471 :=
  baseFull (.red_app e5094 e5099 e19257 (h379 s) ⟨by decide, by decide⟩)

private theorem h38326 (s : Reads G) : Core.Red G.1 G.2 e19470 e19472 :=
  baseFull (.red_app e19469 e19471 e4964 (h38325 s) ⟨by decide, by decide⟩)

private theorem h38327 (s : Reads G) : Core.Red G.1 G.2 e19467 e19473 :=
  baseFull (.red_app e5094 e5099 e18995 (h379 s) ⟨by decide, by decide⟩)

private theorem h38328 (s : Reads G) : Core.Red G.1 G.2 e19468 e19474 :=
  baseFull (.red_app e19467 e19473 e4964 (h38327 s) ⟨by decide, by decide⟩)

private theorem h38329 (s : Reads G) : Core.Red G.1 G.2 e19473 e19475 :=
  baseFull (.red_app e5099 e30 e18995 (h389 s) ⟨by decide, by decide⟩)

private theorem h38330 (s : Reads G) : Core.Red G.1 G.2 e19474 e19476 :=
  baseFull (.red_app e19473 e19475 e4964 (h38329 s) ⟨by decide, by decide⟩)

private theorem h38331 (s : Reads G) : Core.Red G.1 G.2 e19471 e19477 :=
  baseFull (.red_app e5099 e30 e19257 (h389 s) ⟨by decide, by decide⟩)

private theorem h38332 (s : Reads G) : Core.Red G.1 G.2 e19472 e19478 :=
  baseFull (.red_app e19471 e19477 e4964 (h38331 s) ⟨by decide, by decide⟩)

private theorem h38333 (s : Reads G) : Core.Red G.1 G.2 e18995 e19479 :=
  baseFull (.red_app e18990 e19074 e4972 (h37401 s) ⟨by decide, by decide⟩)

private theorem h38334 (s : Reads G) : Core.Red G.1 G.2 e19479 e19480 :=
  baseFull (.red_app e19074 e19086 e4972 (h37425 s) ⟨by decide, by decide⟩)

private theorem h38335 (s : Reads G) : Core.Red G.1 G.2 e19480 e19481 :=
  baseFull (.red_app e19086 e19125 e4972 (h37489 s) ⟨by decide, by decide⟩)

private theorem h38338 (s : Reads G) : Core.Red G.1 G.2 e19481 e19482 :=
  baseFull (.red_beta e1 e19124 e4972 e19482 (by exact plugCorrect [e4972] rfl e19124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38339 (s : Reads G) : Core.Red G.1 G.2 e19480 e19482 :=
  baseFull (.red_trans e19480 e19481 e19482 (h38335 s) (h38338 s) ⟨by decide, by decide⟩)

private theorem h38340 (s : Reads G) : Core.Red G.1 G.2 e19482 e19483 :=
  baseFull (.red_app e19123 e19132 e4972 (h37501 s) ⟨by decide, by decide⟩)

private theorem h38341 (s : Reads G) : Core.Red G.1 G.2 e19483 e19484 :=
  baseFull (.red_app e19132 e19137 e4972 (h37511 s) ⟨by decide, by decide⟩)

private theorem h38342 (s : Reads G) : Core.Red G.1 G.2 e19484 e19257 :=
  baseFull (.red_app e19137 e19032 e4972 (h37520 s) ⟨by decide, by decide⟩)

private theorem h38343 (s : Reads G) : Core.DefEq G.1 G.2 e19484 e19257 false :=
  baseFull (.defeq_red_ev e19484 e19257 e19257 e19257 e19257 e19257 e19257 e19257 Level.zero false false false false (h38342 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7,positiveLiteral,Expr.fvb]⟩) (by simp [primitiveClass,s.class115, s.class28, s.class32, s.class118, s.class6, s.class7]) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38344 (s : Reads G) : Core.DefEq G.1 G.2 e19483 e19257 false :=
  baseFull (.defeq_red e19483 e19484 e19257 false false true (h38341 s) (fun _ => h38343 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38345 (s : Reads G) : Core.DefEq G.1 G.2 e19482 e19257 false :=
  baseFull (.defeq_red e19482 e19483 e19257 false false true (h38340 s) (fun _ => h38344 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38346 (s : Reads G) : Core.DefEq G.1 G.2 e19480 e19257 false :=
  baseFull (.defeq_red e19480 e19482 e19257 false false true (h38339 s) (fun _ => h38345 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38347 (s : Reads G) : Core.DefEq G.1 G.2 e19479 e19257 false :=
  baseFull (.defeq_red e19479 e19480 e19257 false false true (h38334 s) (fun _ => h38346 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38348 (s : Reads G) : Core.DefEq G.1 G.2 e18995 e19257 false :=
  baseFull (.defeq_red e18995 e19479 e19257 false false true (h38333 s) (fun _ => h38347 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38349 (s : Reads G) : Core.DefEq G.1 G.2 e19257 e18995 false :=
  baseFull (.defeq_symm e19257 e18995 false false (h38348 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38354 (s : Reads G) : Core.DefEq G.1 G.2 e19477 e19475 false :=
  baseFull (.defeq_app e30 e19257 e30 e18995 false false (fun h => (h rfl).elim) (fun _ => h38349 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19257]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e18995]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38359 (s : Reads G) : Core.DefEq G.1 G.2 e19478 e19476 false :=
  baseFull (.defeq_app e19477 e4964 e19475 e4964 false false (fun _ => h38354 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e19257,e4964]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e18995,e4964]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38360 (s : Reads G) : Core.DefEq G.1 G.2 e19472 e19476 false :=
  baseFull (.defeq_red e19472 e19478 e19476 false false true (h38332 s) (fun _ => h38359 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38361 (s : Reads G) : Core.DefEq G.1 G.2 e19476 e19472 false :=
  baseFull (.defeq_symm e19476 e19472 false false (h38360 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38362 (s : Reads G) : Core.DefEq G.1 G.2 e19474 e19472 false :=
  baseFull (.defeq_red e19474 e19476 e19472 false false true (h38330 s) (fun _ => h38361 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38363 (s : Reads G) : Core.DefEq G.1 G.2 e19468 e19472 false :=
  baseFull (.defeq_red e19468 e19474 e19472 false false true (h38328 s) (fun _ => h38362 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38364 (s : Reads G) : Core.DefEq G.1 G.2 e19472 e19468 false :=
  baseFull (.defeq_symm e19472 e19468 false false (h38363 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38365 (s : Reads G) : Core.DefEq G.1 G.2 e19470 e19468 false :=
  baseFull (.defeq_red e19470 e19472 e19468 false false true (h38326 s) (fun _ => h38364 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38366 (s : Reads G) : Core.DefEq G.1 G.2 e19279 e19468 false :=
  baseFull (.defeq_red e19279 e19470 e19468 false false true (h38324 s) (fun _ => h38365 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38367 (s : Reads G) : Core.DefEq G.1 G.2 e19468 e19279 false :=
  baseFull (.defeq_symm e19468 e19279 false false (h38366 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38368 (s : Reads G) : Core.DefEq G.1 G.2 e18997 e19279 false :=
  baseFull (.defeq_red e18997 e19468 e19279 false false true (h38322 s) (fun _ => h38367 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38370 (s : Reads G) : Core.Check G.1 G.2 e19265 e19280 :=
  baseFull (.check_app_open e19261 e19264 e19281 e19279 e19280 e18997 e19280 (h38319 s) (.inl rfl) (h38320 s) (fun _ => h38368 s) trivial (by exact plugCorrect [e19264] rfl e19280 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38372 (s : Reads G) : Core.Check G.1 G.2 e19263 e19485 :=
  baseFull (.check_lam e18997 e19262 e19265 e19280 e19280 e9 2 Level.zero (by decide) (by exact plugCorrect [e19264] rfl e19262 0 (by decide)) (h37306 s) (.inl rfl) (h38370 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h38382 (s : Reads G) : Core.Check G.1 G.2 e19040 e19489 :=
  baseFull (.check_lam e1 e19039 e19263 e19485 e19488 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e19039 0 (by decide)) (h1 s) (.inl rfl) (h38372 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h38391 (s : Reads G) : Core.Red G.1 G.2 e19490 e18997 :=
  baseFull (.red_beta e1 e18993 e4972 e18997 (by exact plugCorrect [e4972] rfl e18993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38395 (s : Reads G) : Core.DefEq G.1 G.2 e19490 e18997 true :=
  baseFull (.defeq_red e19490 e18997 e18997 true true false (h38391 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 74 [Level.zero] [e1,e32,e18995,e4964]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38396 (s : Reads G) : Core.DefEq G.1 G.2 e18997 e19490 true :=
  baseFull (.defeq_symm e18997 e19490 true true (h38395 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38403 (s : Reads G) : Core.Red G.1 G.2 e19491 e19280 :=
  baseFull (.red_beta e1 e18993 e4974 e19280 (by exact plugCorrect [e4974] rfl e18993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38407 (s : Reads G) : Core.DefEq G.1 G.2 e19491 e19280 true :=
  baseFull (.defeq_red e19491 e19280 e19280 true true false (h38403 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 74 [Level.zero] [e1,e32,e19255,e4964]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38408 (s : Reads G) : Core.DefEq G.1 G.2 e19280 e19491 true :=
  baseFull (.defeq_symm e19280 e19491 true true (h38407 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38409 (s : Reads G) : Core.DefEq G.1 G.2 e19485 e19492 true :=
  baseFull (.defeq_pi e18997 e19490 e19280 e19491 e19280 e19491 2 true true (fun _ => h38396 s) (by decide) (by decide) (by exact plugCorrect [e19264] rfl e19280 0 (by decide)) (by exact plugCorrect [e19264] rfl e19491 0 (by decide)) (fun _ => h38408 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38410 (s : Reads G) : Core.DefEq G.1 G.2 e19489 e19050 true :=
  baseFull (.defeq_pi e1 e1 e19488 e19049 e19485 e19492 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e19488 0 (by decide)) (by exact plugCorrect [e4972] rfl e19049 0 (by decide)) (fun _ => h38409 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38412 (s : Reads G) : Core.Check G.1 G.2 e19041 e19051 :=
  baseFull (.check_app e19029 e19040 e19052 e19050 e19051 e19489 e19051 (h37808 s) (.inl rfl) (h38382 s) (fun _ => h38410 s) (by exact plugCorrect [e19040] rfl e19051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38413 (s : Reads G) : Core.Check G.1 G.2 e19044 e19490 :=
  baseFull (.check_app e19041 e4972 e19051 e1 e19047 e1 e19490 (h38412 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e19047 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38416 (s : Reads G) : Core.Check G.1 G.2 e19043 e19051 :=
  baseFull (.check_lam e1 e19042 e19044 e19490 e19047 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e19042 0 (by decide)) (h1 s) (.inl rfl) (h38413 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h38425 (s : Reads G) : Core.Check G.1 G.2 e3441 e19495 :=
  baseFull (.check_lam e1 e3440 e19043 e19051 e19494 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3440 0 (by decide)) (h1 s) (.inl rfl) (h38416 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h38428 (s : Reads G) : Core.DefEq G.1 G.2 e19051 e18994 true :=
  baseFull (.defeq_pi e1 e1 e19047 e18993 e19490 e18997 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e19047 0 (by decide)) (by exact plugCorrect [e4972] rfl e18993 0 (by decide)) (fun _ => h38395 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38429 (s : Reads G) : Core.DefEq G.1 G.2 e19495 e3413 true :=
  baseFull (.defeq_pi e1 e1 e19494 e3412 e19051 e18994 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e19494 0 (by decide)) (by exact plugCorrect [e4964] rfl e3412 0 (by decide)) (fun _ => h38428 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3413
def declValue : Expr := e3441
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "sub_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h37308 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h38425 s,.inr (relax (h38429 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 190 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_refl")
  | 981 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_trans")
  | 996 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pred_le")
  | 3 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "rec")
  | 39 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "sub")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 995).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 995)) := by decide

end VLean.TermAdmission.NatProofNatSub_le

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatSucc_sub_succ_eq_sub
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
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e266 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e267 : Expr := (Expr.app e266 e8)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e268 : Expr := (Expr.app e267 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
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
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e346 : Expr := (Expr.pi e1 e345)
private abbrev e347 : Expr := (Expr.pi e344 e346)
private abbrev e348 : Expr := (Expr.pi e340 e347)
private abbrev e349 : Expr := (Expr.pi e335 e348)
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
private abbrev e443 : Expr := (Expr.app e345 e339)
private abbrev e444 : Expr := (Expr.pi e1 e443)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e123 : Expr := (Expr.app e69 e7)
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
private abbrev e2139 : Expr := (Expr.pi e2138 e307)
private abbrev e2140 : Expr := (Expr.pi e2 e2139)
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
private abbrev e2168 : Expr := (Expr.app e345 e686)
private abbrev e2169 : Expr := (Expr.pi e1 e2168)
private abbrev e2170 : Expr := (Expr.pi e2169 e451)
private abbrev e2171 : Expr := (Expr.pi e1 e2170)
private abbrev e2172 : Expr := (Expr.pi e1 e2171)
private abbrev e2173 : Expr := (Expr.pi e442 e2172)
private abbrev e130 : Expr := (Expr.const 22 [])
private abbrev e1279 : Expr := (Expr.app e8 e686)
private abbrev e1280 : Expr := (Expr.pi e130 e1279)
private abbrev e1281 : Expr := (Expr.pi e1280 e459)
private abbrev e1282 : Expr := (Expr.pi e1 e1281)
private abbrev e2186 : Expr := (Expr.pi e335 e1282)
private abbrev e355 : Expr := (Expr.sort (Level.param 1))
private abbrev e3458 : Expr := (Expr.app e999 e50)
private abbrev e3459 : Expr := (Expr.app e3458 e8)
private abbrev e3460 : Expr := (Expr.app e3459 e7)
private abbrev e888 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e889 : Expr := (Expr.app e888 e50)
private abbrev e480 : Expr := (Expr.app e7 e45)
private abbrev e3461 : Expr := (Expr.app e889 e480)
private abbrev e1781 : Expr := (Expr.app e7 e8)
private abbrev e3462 : Expr := (Expr.app e3461 e1781)
private abbrev e3463 : Expr := (Expr.pi e3460 e3462)
private abbrev e3464 : Expr := (Expr.pi e270 e3463)
private abbrev e3465 : Expr := (Expr.pi e8 e3464)
private abbrev e3466 : Expr := (Expr.pi e7 e3465)
private abbrev e3467 : Expr := (Expr.pi e355 e3466)
private abbrev e3468 : Expr := (Expr.pi e256 e3467)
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
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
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
private abbrev e2116 : Expr := (Expr.proj 107 0 e5)
private abbrev e2117 : Expr := (Expr.lam e2111 e2116)
private abbrev e2118 : Expr := (Expr.lam e261 e2117)
private abbrev e2119 : Expr := (Expr.lam e255 e2118)
private abbrev e2120 : Expr := (Expr.lam e2 e2119)
private abbrev e2141 : Expr := (Expr.proj 102 0 e5)
private abbrev e2142 : Expr := (Expr.lam e2138 e2141)
private abbrev e2143 : Expr := (Expr.lam e2 e2142)
private abbrev e2150 : Expr := (Expr.const 108 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2151 : Expr := (Expr.app e2150 e7)
private abbrev e2152 : Expr := (Expr.app e2151 e7)
private abbrev e2153 : Expr := (Expr.app e2152 e7)
private abbrev e2154 : Expr := (Expr.const 105 [(Level.param 0)])
private abbrev e2155 : Expr := (Expr.app e2154 e45)
private abbrev e2156 : Expr := (Expr.app e2155 e8)
private abbrev e2157 : Expr := (Expr.app e2156 e7)
private abbrev e2158 : Expr := (Expr.app e2157 e5)
private abbrev e2159 : Expr := (Expr.lam e8 e2158)
private abbrev e2160 : Expr := (Expr.lam e7 e2159)
private abbrev e2161 : Expr := (Expr.app e2153 e2160)
private abbrev e2162 : Expr := (Expr.lam e2138 e2161)
private abbrev e2163 : Expr := (Expr.lam e2 e2162)
private abbrev e2166 : Expr := (Expr.const 103 [Level.zero])
private abbrev e2167 : Expr := (Expr.app e2166 e1)
private abbrev e2218 : Expr := (Expr.const 39 [])
private abbrev e2219 : Expr := (Expr.app e2167 e2218)
private abbrev e2213 : Expr := (Expr.const 38 [])
private abbrev e2214 : Expr := (Expr.app e436 e2213)
private abbrev e2215 : Expr := (Expr.app e2214 e7)
private abbrev e2216 : Expr := (Expr.lam e1 e2215)
private abbrev e2217 : Expr := (Expr.lam e1 e2216)
private abbrev e2178 : Expr := (Expr.const 40 [(Level.succ Level.zero)])
private abbrev e2179 : Expr := (Expr.app e2178 e494)
private abbrev e2180 : Expr := (Expr.app e2179 e5)
private abbrev e2181 : Expr := (Expr.app e2180 e8)
private abbrev e2182 : Expr := (Expr.app e438 e686)
private abbrev e2183 : Expr := (Expr.lam e2182 e7)
private abbrev e2184 : Expr := (Expr.lam e1 e2183)
private abbrev e2185 : Expr := (Expr.app e2181 e2184)
private abbrev e2203 : Expr := (Expr.const 37 [])
private abbrev e2204 : Expr := (Expr.app e2203 e504)
private abbrev e2205 : Expr := (Expr.lam e502 e2204)
private abbrev e2206 : Expr := (Expr.lam e1 e2205)
private abbrev e2207 : Expr := (Expr.lam e1 e2206)
private abbrev e2208 : Expr := (Expr.app e2185 e2207)
private abbrev e2209 : Expr := (Expr.app e2208 e7)
private abbrev e2210 : Expr := (Expr.lam e1 e2209)
private abbrev e2211 : Expr := (Expr.lam e439 e2210)
private abbrev e2212 : Expr := (Expr.lam e1 e2211)
private abbrev e2174 : Expr := (Expr.lam e2169 e486)
private abbrev e2175 : Expr := (Expr.lam e1 e2174)
private abbrev e2176 : Expr := (Expr.lam e1 e2175)
private abbrev e2177 : Expr := (Expr.lam e442 e2176)
private abbrev e2195 : Expr := (Expr.const 36 [(Level.succ Level.zero)])
private abbrev e1972 : Expr := (Expr.lam e1 e1)
private abbrev e2196 : Expr := (Expr.app e2195 e1972)
private abbrev e2197 : Expr := (Expr.app e2196 e5)
private abbrev e2198 : Expr := (Expr.lam e130 e686)
private abbrev e2199 : Expr := (Expr.app e2197 e2198)
private abbrev e2200 : Expr := (Expr.lam e1 e5)
private abbrev e2201 : Expr := (Expr.app e2199 e2200)
private abbrev e2202 : Expr := (Expr.lam e1 e2201)
private abbrev e1285 : Expr := (Expr.lam e1 e466)
private abbrev e2187 : Expr := (Expr.app e475 e1285)
private abbrev e2188 : Expr := (Expr.app e2187 e8)
private abbrev e995 : Expr := (Expr.const 23 [])
private abbrev e1288 : Expr := (Expr.app e7 e995)
private abbrev e2189 : Expr := (Expr.app e2188 e1288)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e1290 : Expr := (Expr.lam e1 e771)
private abbrev e2190 : Expr := (Expr.app e2189 e1290)
private abbrev e2191 : Expr := (Expr.lam e458 e2190)
private abbrev e2192 : Expr := (Expr.lam e1280 e2191)
private abbrev e2193 : Expr := (Expr.lam e1 e2192)
private abbrev e2194 : Expr := (Expr.lam e335 e2193)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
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
private abbrev e5261 : Expr := (Expr.app e523 e4972)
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
private abbrev e5262 : Expr := (Expr.app e5261 e557)
private abbrev e5332 : Expr := (Expr.lam e5285 e276)
private abbrev e5333 : Expr := (Expr.lam e5281 e5332)
private abbrev e5334 : Expr := (Expr.lam e0 e5333)
private abbrev e5335 : Expr := (Expr.lam e0 e5334)
private abbrev e5336 : Expr := (Expr.app e5335 e1)
private abbrev e5337 : Expr := (Expr.app e5336 e1)
private abbrev e5338 : Expr := (Expr.app e5337 e1)
private abbrev e5339 : Expr := (Expr.app e5338 e522)
private abbrev e5340 : Expr := (Expr.app e5339 e4972)
private abbrev e5341 : Expr := (Expr.app e5340 e557)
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
private abbrev e5352 : Expr := (Expr.app e5351 e4972)
private abbrev e5353 : Expr := (Expr.app e5352 e557)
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
private abbrev e5388 : Expr := (Expr.app e5386 e4972)
private abbrev e5389 : Expr := (Expr.app e5382 e4972)
private abbrev e5390 : Expr := (Expr.app e5389 e5)
private abbrev e5391 : Expr := (Expr.lam e1 e5390)
private abbrev e5392 : Expr := (Expr.app e5391 e557)
private abbrev e5393 : Expr := (Expr.app e5389 e557)
private abbrev e5394 : Expr := (Expr.lam e5308 e310)
private abbrev e5395 : Expr := (Expr.lam e0 e5394)
private abbrev e5396 : Expr := (Expr.app e5395 e1)
private abbrev e5397 : Expr := (Expr.app e5396 e521)
private abbrev e5398 : Expr := (Expr.app e5397 e4972)
private abbrev e5399 : Expr := (Expr.app e5398 e557)
private abbrev e5400 : Expr := (Expr.lam e326 e310)
private abbrev e5401 : Expr := (Expr.app e5400 e521)
private abbrev e5402 : Expr := (Expr.proj 92 0 e521)
private abbrev e5403 : Expr := (Expr.app e5402 e4972)
private abbrev e5404 : Expr := (Expr.app e5403 e557)
private abbrev e5405 : Expr := (Expr.app e519 e4972)
private abbrev e5406 : Expr := (Expr.app e5405 e557)
private abbrev e5409 : Expr := (Expr.app e515 e4972)
private abbrev e5410 : Expr := (Expr.lam e1 e5409)
private abbrev e5407 : Expr := (Expr.app e518 e4972)
private abbrev e5411 : Expr := (Expr.app e5410 e557)
private abbrev e5408 : Expr := (Expr.app e5407 e557)
private abbrev e5412 : Expr := (Expr.app e435 e557)
private abbrev e5413 : Expr := (Expr.app e5412 e514)
private abbrev e5414 : Expr := (Expr.app e5413 e4972)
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
private abbrev e5430 : Expr := (Expr.app e5429 e514)
private abbrev e5431 : Expr := (Expr.app e5430 e4972)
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
private abbrev e5449 : Expr := (Expr.app e5448 e4972)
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
private abbrev e5607 : Expr := (Expr.app e5604 e4972)
private abbrev e5608 : Expr := (Expr.app e513 e5542)
private abbrev e5609 : Expr := (Expr.app e5608 e5589)
private abbrev e5610 : Expr := (Expr.app e5609 e4972)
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
private abbrev e5621 : Expr := (Expr.app e5620 e4972)
private abbrev e5622 : Expr := (Expr.app e495 e4972)
private abbrev e5623 : Expr := (Expr.app e5622 e5542)
private abbrev e5624 : Expr := (Expr.app e5623 e500)
private abbrev e5625 : Expr := (Expr.app e5624 e508)
private abbrev e5626 : Expr := (Expr.app e5625 e5589)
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
private abbrev e5638 : Expr := (Expr.app e5637 e4972)
private abbrev e5639 : Expr := (Expr.app e5638 e5542)
private abbrev e5640 : Expr := (Expr.app e5639 e500)
private abbrev e5641 : Expr := (Expr.app e5640 e508)
private abbrev e5642 : Expr := (Expr.app e5641 e5589)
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
private abbrev e5661 : Expr := (Expr.app e5660 e4972)
private abbrev e5662 : Expr := (Expr.app e494 e4972)
private abbrev e5663 : Expr := (Expr.app e5662 e5)
private abbrev e5664 : Expr := (Expr.lam e1 e5663)
private abbrev e5665 : Expr := (Expr.app e1971 e5664)
private abbrev e5666 : Expr := (Expr.app e5665 e8)
private abbrev e5667 : Expr := (Expr.app e7 e4972)
private abbrev e5668 : Expr := (Expr.app e5666 e5667)
private abbrev e5669 : Expr := (Expr.app e5667 e5)
private abbrev e5670 : Expr := (Expr.lam e1 e5669)
private abbrev e5671 : Expr := (Expr.app e5668 e5670)
private abbrev e5672 : Expr := (Expr.lam e5649 e5671)
private abbrev e5673 : Expr := (Expr.lam e5645 e5672)
private abbrev e5674 : Expr := (Expr.lam e1 e5673)
private abbrev e5675 : Expr := (Expr.app e5674 e5542)
private abbrev e5676 : Expr := (Expr.app e5665 e5542)
private abbrev e5677 : Expr := (Expr.app e5676 e5667)
private abbrev e5678 : Expr := (Expr.app e5677 e5670)
private abbrev e5679 : Expr := (Expr.lam e5649 e5678)
private abbrev e5680 : Expr := (Expr.lam e5645 e5679)
private abbrev e5681 : Expr := (Expr.app e5680 e500)
private abbrev e5682 : Expr := (Expr.app e500 e4972)
private abbrev e5683 : Expr := (Expr.app e5676 e5682)
private abbrev e5684 : Expr := (Expr.app e5683 e5670)
private abbrev e5685 : Expr := (Expr.lam e5649 e5684)
private abbrev e5686 : Expr := (Expr.app e5685 e508)
private abbrev e5687 : Expr := (Expr.app e508 e4972)
private abbrev e5688 : Expr := (Expr.app e5687 e5)
private abbrev e5689 : Expr := (Expr.lam e1 e5688)
private abbrev e5690 : Expr := (Expr.app e5683 e5689)
private abbrev e5691 : Expr := (Expr.app e5690 e5589)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e5699 : Expr := (Expr.app e5698 e5664)
private abbrev e5700 : Expr := (Expr.app e5699 e5542)
private abbrev e5701 : Expr := (Expr.app e5700 e5682)
private abbrev e5702 : Expr := (Expr.app e5701 e5689)
private abbrev e5703 : Expr := (Expr.app e5702 e5589)
private abbrev e5704 : Expr := (Expr.app e5664 e339)
private abbrev e5705 : Expr := (Expr.app e5664 e445)
private abbrev e5706 : Expr := (Expr.pi e1 e5705)
private abbrev e5707 : Expr := (Expr.app e5450 e5664)
private abbrev e5708 : Expr := (Expr.app e5707 e7)
private abbrev e5709 : Expr := (Expr.app e5664 e5)
private abbrev e5710 : Expr := (Expr.lam e5709 e90)
private abbrev e5711 : Expr := (Expr.lam e1 e5710)
private abbrev e5712 : Expr := (Expr.app e5708 e5711)
private abbrev e5713 : Expr := (Expr.app e5712 e8)
private abbrev e5714 : Expr := (Expr.lam e5706 e5713)
private abbrev e5715 : Expr := (Expr.lam e5704 e5714)
private abbrev e5716 : Expr := (Expr.lam e1 e5715)
private abbrev e5717 : Expr := (Expr.app e5716 e5542)
private abbrev e5718 : Expr := (Expr.app e5712 e5542)
private abbrev e5719 : Expr := (Expr.lam e5706 e5718)
private abbrev e5720 : Expr := (Expr.lam e5704 e5719)
private abbrev e5721 : Expr := (Expr.app e5720 e5682)
private abbrev e5722 : Expr := (Expr.app e5707 e5682)
private abbrev e5723 : Expr := (Expr.app e5722 e5711)
private abbrev e5724 : Expr := (Expr.app e5723 e5542)
private abbrev e5725 : Expr := (Expr.lam e5706 e5724)
private abbrev e5726 : Expr := (Expr.app e5725 e5689)
private abbrev e5727 : Expr := (Expr.app e5689 e7)
private abbrev e5728 : Expr := (Expr.lam e5709 e5727)
private abbrev e5729 : Expr := (Expr.lam e1 e5728)
private abbrev e5730 : Expr := (Expr.app e5722 e5729)
private abbrev e5731 : Expr := (Expr.app e5730 e5542)
private abbrev e5732 : Expr := (Expr.app e5559 e5664)
private abbrev e5733 : Expr := (Expr.app e5732 e5682)
private abbrev e5734 : Expr := (Expr.app e5733 e5729)
private abbrev e5735 : Expr := (Expr.app e5734 e683)
private abbrev e5736 : Expr := (Expr.app e5664 e40)
private abbrev e5737 : Expr := (Expr.pi e5709 e5736)
private abbrev e5738 : Expr := (Expr.pi e1 e5737)
private abbrev e5739 : Expr := (Expr.app e5707 e8)
private abbrev e5740 : Expr := (Expr.app e5739 e7)
private abbrev e5741 : Expr := (Expr.app e5740 e5)
private abbrev e5742 : Expr := (Expr.app e771 e5741)
private abbrev e5743 : Expr := (Expr.lam e1 e5742)
private abbrev e5744 : Expr := (Expr.lam e5738 e5743)
private abbrev e5745 : Expr := (Expr.lam e5704 e5744)
private abbrev e5746 : Expr := (Expr.app e5745 e5682)
private abbrev e5747 : Expr := (Expr.app e5722 e7)
private abbrev e5748 : Expr := (Expr.app e5747 e5)
private abbrev e5749 : Expr := (Expr.app e771 e5748)
private abbrev e5750 : Expr := (Expr.lam e1 e5749)
private abbrev e5751 : Expr := (Expr.lam e5738 e5750)
private abbrev e5752 : Expr := (Expr.app e5751 e5729)
private abbrev e5753 : Expr := (Expr.app e5729 e5)
private abbrev e5754 : Expr := (Expr.app e5730 e5)
private abbrev e5755 : Expr := (Expr.app e5753 e5754)
private abbrev e5756 : Expr := (Expr.lam e1 e5755)
private abbrev e5757 : Expr := (Expr.app e5756 e683)
private abbrev e5758 : Expr := (Expr.app e5729 e683)
private abbrev e5759 : Expr := (Expr.app e5730 e683)
private abbrev e5760 : Expr := (Expr.app e5758 e5759)
private abbrev e5761 : Expr := (Expr.app e5664 e683)
private abbrev e5762 : Expr := (Expr.app e5689 e683)
private abbrev e5763 : Expr := (Expr.lam e5761 e5762)
private abbrev e5764 : Expr := (Expr.app e5763 e5759)
private abbrev e5765 : Expr := (Expr.app e5687 e683)
private abbrev e5766 : Expr := (Expr.app e503 e4972)
private abbrev e5767 : Expr := (Expr.app e37 e5766)
private abbrev e5768 : Expr := (Expr.lam e502 e5767)
private abbrev e5769 : Expr := (Expr.lam e1 e5768)
private abbrev e5770 : Expr := (Expr.app e5769 e683)
private abbrev e5771 : Expr := (Expr.lam e5611 e5767)
private abbrev e5772 : Expr := (Expr.app e5771 e5589)
private abbrev e5773 : Expr := (Expr.proj 7 0 e5589)
private abbrev e5774 : Expr := (Expr.app e5773 e4972)
private abbrev e5775 : Expr := (Expr.app e37 e5774)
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
private abbrev e5788 : Expr := (Expr.app e5515 e4972)
private abbrev e5789 : Expr := (Expr.app e513 e339)
private abbrev e5790 : Expr := (Expr.app e5789 e5462)
private abbrev e5791 : Expr := (Expr.app e5790 e4972)
private abbrev e5792 : Expr := (Expr.app e496 e339)
private abbrev e5793 : Expr := (Expr.app e5792 e500)
private abbrev e5794 : Expr := (Expr.app e5793 e508)
private abbrev e5795 : Expr := (Expr.app e5794 e7)
private abbrev e5796 : Expr := (Expr.lam e1 e5795)
private abbrev e5797 : Expr := (Expr.lam e498 e5796)
private abbrev e5798 : Expr := (Expr.app e5797 e5462)
private abbrev e5799 : Expr := (Expr.app e5794 e5462)
private abbrev e5800 : Expr := (Expr.lam e1 e5799)
private abbrev e5801 : Expr := (Expr.app e5800 e4972)
private abbrev e5802 : Expr := (Expr.app e5622 e339)
private abbrev e5803 : Expr := (Expr.app e5802 e500)
private abbrev e5804 : Expr := (Expr.app e5803 e508)
private abbrev e5805 : Expr := (Expr.app e5804 e5462)
private abbrev e5806 : Expr := (Expr.app e5638 e339)
private abbrev e5807 : Expr := (Expr.app e5806 e500)
private abbrev e5808 : Expr := (Expr.app e5807 e508)
private abbrev e5809 : Expr := (Expr.app e5808 e5462)
private abbrev e5810 : Expr := (Expr.app e5674 e339)
private abbrev e5811 : Expr := (Expr.app e5665 e339)
private abbrev e5812 : Expr := (Expr.app e5811 e5667)
private abbrev e5813 : Expr := (Expr.app e5812 e5670)
private abbrev e5814 : Expr := (Expr.lam e5649 e5813)
private abbrev e5815 : Expr := (Expr.lam e5645 e5814)
private abbrev e5816 : Expr := (Expr.app e5815 e500)
private abbrev e5817 : Expr := (Expr.app e5811 e5682)
private abbrev e5818 : Expr := (Expr.app e5817 e5670)
private abbrev e5819 : Expr := (Expr.lam e5649 e5818)
private abbrev e5820 : Expr := (Expr.app e5819 e508)
private abbrev e5821 : Expr := (Expr.app e5817 e5689)
private abbrev e5822 : Expr := (Expr.app e5821 e5462)
private abbrev e5823 : Expr := (Expr.app e5699 e339)
private abbrev e5824 : Expr := (Expr.app e5823 e5682)
private abbrev e5825 : Expr := (Expr.app e5824 e5689)
private abbrev e5826 : Expr := (Expr.app e5825 e5462)
private abbrev e5827 : Expr := (Expr.app e5716 e339)
private abbrev e5828 : Expr := (Expr.app e5712 e339)
private abbrev e5829 : Expr := (Expr.lam e5706 e5828)
private abbrev e5830 : Expr := (Expr.lam e5704 e5829)
private abbrev e5831 : Expr := (Expr.app e5830 e5682)
private abbrev e5832 : Expr := (Expr.app e5723 e339)
private abbrev e5833 : Expr := (Expr.lam e5706 e5832)
private abbrev e5834 : Expr := (Expr.app e5833 e5689)
private abbrev e5835 : Expr := (Expr.app e5730 e339)
private abbrev e5836 : Expr := (Expr.app e5779 e5664)
private abbrev e5837 : Expr := (Expr.app e5836 e5682)
private abbrev e5838 : Expr := (Expr.app e5837 e5729)
private abbrev e5839 : Expr := (Expr.lam e5738 e7)
private abbrev e5840 : Expr := (Expr.lam e5704 e5839)
private abbrev e5841 : Expr := (Expr.app e5840 e5682)
private abbrev e5842 : Expr := (Expr.lam e5738 e5682)
private abbrev e5843 : Expr := (Expr.app e5842 e5729)
private abbrev e5844 : Expr := (Expr.lam e498 e4972)
private abbrev e5845 : Expr := (Expr.app e5844 e5462)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1313 : Expr := (Expr.const 397 [(Level.succ Level.zero)])
private abbrev e5887 : Expr := (Expr.app e37 e4974)
private abbrev e3006 : Expr := (Expr.app e839 e5)
private abbrev e3007 : Expr := (Expr.app e3006 e5)
private abbrev e8811 : Expr := (Expr.pi e1 e3007)
private abbrev e3063 : Expr := (Expr.app e1313 e1)
private abbrev e18264 : Expr := (Expr.app e1971 e1285)
private abbrev e18265 : Expr := (Expr.app e18264 e8)
private abbrev e18266 : Expr := (Expr.app e18265 e1288)
private abbrev e18267 : Expr := (Expr.app e18266 e1290)
private abbrev e18268 : Expr := (Expr.lam e458 e18267)
private abbrev e18269 : Expr := (Expr.lam e1280 e18268)
private abbrev e18270 : Expr := (Expr.lam e1 e18269)
private abbrev e18271 : Expr := (Expr.lam e5415 e18270)
private abbrev e18272 : Expr := (Expr.app e18271 e1972)
private abbrev e18276 : Expr := (Expr.app e1972 e686)
private abbrev e18277 : Expr := (Expr.pi e130 e18276)
private abbrev e11618 : Expr := (Expr.app e1972 e445)
private abbrev e11619 : Expr := (Expr.pi e1 e11618)
private abbrev e11628 : Expr := (Expr.app e1972 e5)
private abbrev e18278 : Expr := (Expr.lam e1 e11628)
private abbrev e18279 : Expr := (Expr.app e1971 e18278)
private abbrev e18280 : Expr := (Expr.app e18279 e8)
private abbrev e18281 : Expr := (Expr.app e18280 e1288)
private abbrev e18282 : Expr := (Expr.app e18281 e1290)
private abbrev e18283 : Expr := (Expr.lam e11619 e18282)
private abbrev e18284 : Expr := (Expr.lam e18277 e18283)
private abbrev e18285 : Expr := (Expr.lam e1 e18284)
private abbrev e18301 : Expr := (Expr.app e5698 e18278)
private abbrev e18305 : Expr := (Expr.app e18278 e339)
private abbrev e18306 : Expr := (Expr.app e18278 e445)
private abbrev e18307 : Expr := (Expr.pi e1 e18306)
private abbrev e18308 : Expr := (Expr.app e5450 e18278)
private abbrev e18309 : Expr := (Expr.app e18308 e7)
private abbrev e18310 : Expr := (Expr.app e18278 e5)
private abbrev e18311 : Expr := (Expr.lam e18310 e90)
private abbrev e18312 : Expr := (Expr.lam e1 e18311)
private abbrev e18313 : Expr := (Expr.app e18309 e18312)
private abbrev e18314 : Expr := (Expr.app e18313 e8)
private abbrev e18315 : Expr := (Expr.lam e18307 e18314)
private abbrev e18316 : Expr := (Expr.lam e18305 e18315)
private abbrev e18317 : Expr := (Expr.lam e1 e18316)
private abbrev e18336 : Expr := (Expr.app e18278 e40)
private abbrev e18337 : Expr := (Expr.pi e18310 e18336)
private abbrev e18338 : Expr := (Expr.pi e1 e18337)
private abbrev e18379 : Expr := (Expr.app e18308 e8)
private abbrev e18380 : Expr := (Expr.app e18379 e7)
private abbrev e18381 : Expr := (Expr.app e18380 e5)
private abbrev e18382 : Expr := (Expr.app e771 e18381)
private abbrev e18383 : Expr := (Expr.lam e1 e18382)
private abbrev e18384 : Expr := (Expr.lam e18338 e18383)
private abbrev e18385 : Expr := (Expr.lam e18305 e18384)
private abbrev e18375 : Expr := (Expr.app e5559 e18278)
private abbrev e18293 : Expr := (Expr.app e2198 e995)
private abbrev e18386 : Expr := (Expr.app e18385 e18293)
private abbrev e18376 : Expr := (Expr.app e18375 e18293)
private abbrev e18323 : Expr := (Expr.app e18308 e18293)
private abbrev e18387 : Expr := (Expr.app e18323 e7)
private abbrev e18388 : Expr := (Expr.app e18387 e5)
private abbrev e18389 : Expr := (Expr.app e771 e18388)
private abbrev e18390 : Expr := (Expr.lam e1 e18389)
private abbrev e18391 : Expr := (Expr.lam e18338 e18390)
private abbrev e18298 : Expr := (Expr.app e2200 e5)
private abbrev e18299 : Expr := (Expr.lam e1 e18298)
private abbrev e18328 : Expr := (Expr.app e18299 e7)
private abbrev e18329 : Expr := (Expr.lam e18310 e18328)
private abbrev e18330 : Expr := (Expr.lam e1 e18329)
private abbrev e18392 : Expr := (Expr.app e18391 e18330)
private abbrev e18377 : Expr := (Expr.app e18376 e18330)
private abbrev e18393 : Expr := (Expr.app e18330 e5)
private abbrev e18331 : Expr := (Expr.app e18323 e18330)
private abbrev e18394 : Expr := (Expr.app e18331 e5)
private abbrev e18395 : Expr := (Expr.app e18393 e18394)
private abbrev e18396 : Expr := (Expr.lam e1 e18395)
private abbrev e18397 : Expr := (Expr.app e18396 e4964)
private abbrev e18378 : Expr := (Expr.app e18377 e4964)
private abbrev e18398 : Expr := (Expr.app e18330 e4964)
private abbrev e18399 : Expr := (Expr.app e18331 e4964)
private abbrev e18400 : Expr := (Expr.app e18398 e18399)
private abbrev e18401 : Expr := (Expr.app e18278 e4964)
private abbrev e18402 : Expr := (Expr.app e18299 e4964)
private abbrev e18403 : Expr := (Expr.lam e18401 e18402)
private abbrev e18404 : Expr := (Expr.app e18403 e18399)
private abbrev e18405 : Expr := (Expr.app e2200 e4964)
private abbrev e18667 : Expr := (Expr.app e494 e4964)
private abbrev e18668 : Expr := (Expr.app e18667 e5)
private abbrev e18669 : Expr := (Expr.lam e1 e18668)
private abbrev e18697 : Expr := (Expr.app e5698 e18669)
private abbrev e18670 : Expr := (Expr.app e1971 e18669)
private abbrev e18702 : Expr := (Expr.app e18669 e339)
private abbrev e18703 : Expr := (Expr.app e18669 e445)
private abbrev e18704 : Expr := (Expr.pi e1 e18703)
private abbrev e18705 : Expr := (Expr.app e5450 e18669)
private abbrev e18706 : Expr := (Expr.app e18705 e7)
private abbrev e18707 : Expr := (Expr.app e18669 e5)
private abbrev e18708 : Expr := (Expr.lam e18707 e90)
private abbrev e18709 : Expr := (Expr.lam e1 e18708)
private abbrev e18710 : Expr := (Expr.app e18706 e18709)
private abbrev e18711 : Expr := (Expr.app e18710 e8)
private abbrev e18712 : Expr := (Expr.lam e18704 e18711)
private abbrev e18713 : Expr := (Expr.lam e18702 e18712)
private abbrev e18714 : Expr := (Expr.lam e1 e18713)
private abbrev e18734 : Expr := (Expr.app e18669 e40)
private abbrev e18735 : Expr := (Expr.pi e18707 e18734)
private abbrev e18736 : Expr := (Expr.pi e1 e18735)
private abbrev e18737 : Expr := (Expr.app e18705 e8)
private abbrev e18738 : Expr := (Expr.app e18737 e7)
private abbrev e18739 : Expr := (Expr.app e18738 e5)
private abbrev e18740 : Expr := (Expr.app e771 e18739)
private abbrev e18741 : Expr := (Expr.lam e1 e18740)
private abbrev e18742 : Expr := (Expr.lam e18736 e18741)
private abbrev e18743 : Expr := (Expr.lam e18702 e18742)
private abbrev e18730 : Expr := (Expr.app e5559 e18669)
private abbrev e18796 : Expr := (Expr.app e18697 e339)
private abbrev e18784 : Expr := (Expr.app e18670 e339)
private abbrev e18800 : Expr := (Expr.app e18714 e339)
private abbrev e18801 : Expr := (Expr.app e18710 e339)
private abbrev e18802 : Expr := (Expr.lam e18704 e18801)
private abbrev e18803 : Expr := (Expr.lam e18702 e18802)
private abbrev e18812 : Expr := (Expr.lam e18736 e7)
private abbrev e18813 : Expr := (Expr.lam e18702 e18812)
private abbrev e18809 : Expr := (Expr.app e5779 e18669)
private abbrev e18998 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e18999 : Expr := (Expr.app e18998 e8)
private abbrev e19000 : Expr := (Expr.app e18999 e7)
private abbrev e19001 : Expr := (Expr.app e19000 e5)
private abbrev e19002 : Expr := (Expr.pi e19001 e271)
private abbrev e19003 : Expr := (Expr.pi e5281 e19002)
private abbrev e19004 : Expr := (Expr.pi e0 e19003)
private abbrev e19005 : Expr := (Expr.pi e0 e19004)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e19006 : Expr := (Expr.app e18998 e1)
private abbrev e19007 : Expr := (Expr.app e19006 e7)
private abbrev e19008 : Expr := (Expr.app e19007 e5)
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
private abbrev e19014 : Expr := (Expr.pi e19013 e5300)
private abbrev e19015 : Expr := (Expr.pi e5281 e19014)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e19016 : Expr := (Expr.app e19012 e1)
private abbrev e19017 : Expr := (Expr.pi e19016 e334)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e19018 : Expr := (Expr.app e2164 e5)
private abbrev e19019 : Expr := (Expr.app e18998 e7)
private abbrev e19020 : Expr := (Expr.app e19019 e7)
private abbrev e19021 : Expr := (Expr.app e19020 e7)
private abbrev e19022 : Expr := (Expr.pi e19018 e19021)
private abbrev e19023 : Expr := (Expr.pi e0 e19022)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e19024 : Expr := (Expr.pi e2165 e19016)
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e18990 : Expr := (Expr.app e3407 e4964)
private abbrev e18995 : Expr := (Expr.app e18990 e4972)
private abbrev e19045 : Expr := (Expr.pi e28 e348)
private abbrev e3414 : Expr := (Expr.const 3 [Level.zero])
private abbrev e19066 : Expr := (Expr.lam e19001 e2116)
private abbrev e19067 : Expr := (Expr.lam e5281 e19066)
private abbrev e19068 : Expr := (Expr.lam e0 e19067)
private abbrev e19069 : Expr := (Expr.lam e0 e19068)
private abbrev e19070 : Expr := (Expr.app e19069 e1)
private abbrev e19071 : Expr := (Expr.app e19070 e1)
private abbrev e19072 : Expr := (Expr.app e19071 e1)
private abbrev e19073 : Expr := (Expr.app e19072 e3406)
private abbrev e19074 : Expr := (Expr.app e19073 e4964)
private abbrev e19075 : Expr := (Expr.app e19074 e339)
private abbrev e19027 : Expr := (Expr.app e18990 e339)
private abbrev e19076 : Expr := (Expr.lam e19008 e2116)
private abbrev e19077 : Expr := (Expr.lam e5281 e19076)
private abbrev e19078 : Expr := (Expr.lam e0 e19077)
private abbrev e19079 : Expr := (Expr.app e19078 e1)
private abbrev e19080 : Expr := (Expr.lam e19013 e2116)
private abbrev e19081 : Expr := (Expr.lam e5281 e19080)
private abbrev e19082 : Expr := (Expr.app e19081 e1)
private abbrev e19083 : Expr := (Expr.lam e19016 e2116)
private abbrev e19084 : Expr := (Expr.app e19083 e3406)
private abbrev e19085 : Expr := (Expr.proj 107 0 e3406)
private abbrev e19086 : Expr := (Expr.app e19085 e4964)
private abbrev e19087 : Expr := (Expr.app e19086 e339)
private abbrev e19088 : Expr := (Expr.const 108 [Level.zero,Level.zero,Level.zero])
private abbrev e19089 : Expr := (Expr.app e19088 e7)
private abbrev e19090 : Expr := (Expr.app e19089 e7)
private abbrev e19091 : Expr := (Expr.app e19090 e7)
private abbrev e19092 : Expr := (Expr.const 105 [Level.zero])
private abbrev e19093 : Expr := (Expr.app e19092 e45)
private abbrev e19094 : Expr := (Expr.app e19093 e8)
private abbrev e19095 : Expr := (Expr.app e19094 e7)
private abbrev e19096 : Expr := (Expr.app e19095 e5)
private abbrev e19097 : Expr := (Expr.lam e8 e19096)
private abbrev e19098 : Expr := (Expr.lam e7 e19097)
private abbrev e19099 : Expr := (Expr.app e19091 e19098)
private abbrev e19100 : Expr := (Expr.lam e19018 e19099)
private abbrev e19101 : Expr := (Expr.lam e0 e19100)
private abbrev e19102 : Expr := (Expr.app e19101 e1)
private abbrev e19103 : Expr := (Expr.app e19102 e3405)
private abbrev e19104 : Expr := (Expr.app e19088 e1)
private abbrev e19105 : Expr := (Expr.app e19104 e1)
private abbrev e19106 : Expr := (Expr.app e19105 e1)
private abbrev e19107 : Expr := (Expr.app e19092 e1)
private abbrev e19108 : Expr := (Expr.app e19107 e8)
private abbrev e19109 : Expr := (Expr.app e19108 e7)
private abbrev e19110 : Expr := (Expr.app e19109 e5)
private abbrev e19111 : Expr := (Expr.lam e1 e19110)
private abbrev e19112 : Expr := (Expr.lam e1 e19111)
private abbrev e19113 : Expr := (Expr.app e19106 e19112)
private abbrev e19114 : Expr := (Expr.lam e2165 e19113)
private abbrev e19115 : Expr := (Expr.app e19114 e3405)
private abbrev e19116 : Expr := (Expr.app e19107 e3405)
private abbrev e19117 : Expr := (Expr.app e19116 e7)
private abbrev e19118 : Expr := (Expr.app e19117 e5)
private abbrev e19119 : Expr := (Expr.lam e1 e19118)
private abbrev e19120 : Expr := (Expr.lam e1 e19119)
private abbrev e19121 : Expr := (Expr.app e19106 e19120)
private abbrev e19122 : Expr := (Expr.app e19120 e4964)
private abbrev e19123 : Expr := (Expr.app e19116 e4964)
private abbrev e19124 : Expr := (Expr.app e19123 e5)
private abbrev e19125 : Expr := (Expr.lam e1 e19124)
private abbrev e19126 : Expr := (Expr.app e19125 e339)
private abbrev e19127 : Expr := (Expr.app e19123 e339)
private abbrev e19128 : Expr := (Expr.lam e19018 e2141)
private abbrev e19129 : Expr := (Expr.lam e0 e19128)
private abbrev e19130 : Expr := (Expr.app e19129 e1)
private abbrev e19131 : Expr := (Expr.app e19130 e3405)
private abbrev e19132 : Expr := (Expr.app e19131 e4964)
private abbrev e19133 : Expr := (Expr.app e19132 e339)
private abbrev e19134 : Expr := (Expr.lam e2165 e2141)
private abbrev e19135 : Expr := (Expr.app e19134 e3405)
private abbrev e19136 : Expr := (Expr.proj 102 0 e3405)
private abbrev e19137 : Expr := (Expr.app e19136 e4964)
private abbrev e19138 : Expr := (Expr.app e19137 e339)
private abbrev e19032 : Expr := (Expr.app e2218 e4964)
private abbrev e19139 : Expr := (Expr.app e19032 e339)
private abbrev e19142 : Expr := (Expr.app e2214 e4964)
private abbrev e19143 : Expr := (Expr.lam e1 e19142)
private abbrev e19140 : Expr := (Expr.app e2217 e4964)
private abbrev e19144 : Expr := (Expr.app e19143 e339)
private abbrev e19141 : Expr := (Expr.app e19140 e339)
private abbrev e19145 : Expr := (Expr.app e435 e339)
private abbrev e19146 : Expr := (Expr.app e19145 e2213)
private abbrev e19147 : Expr := (Expr.app e19146 e4964)
private abbrev e19148 : Expr := (Expr.app e5428 e339)
private abbrev e19149 : Expr := (Expr.app e19148 e2213)
private abbrev e19150 : Expr := (Expr.app e19149 e4964)
private abbrev e19151 : Expr := (Expr.app e5440 e339)
private abbrev e19152 : Expr := (Expr.app e5435 e339)
private abbrev e19153 : Expr := (Expr.app e19152 e5)
private abbrev e19154 : Expr := (Expr.proj 7 0 e19153)
private abbrev e19155 : Expr := (Expr.lam e5434 e19154)
private abbrev e19156 : Expr := (Expr.app e19155 e2213)
private abbrev e19157 : Expr := (Expr.app e19152 e2213)
private abbrev e19158 : Expr := (Expr.proj 7 0 e19157)
private abbrev e19159 : Expr := (Expr.app e19158 e4964)
private abbrev e19160 : Expr := (Expr.app e5482 e339)
private abbrev e19161 : Expr := (Expr.app e19160 e2213)
private abbrev e19162 : Expr := (Expr.app e5509 e339)
private abbrev e19163 : Expr := (Expr.app e5506 e339)
private abbrev e19164 : Expr := (Expr.lam e5434 e19163)
private abbrev e19165 : Expr := (Expr.app e19164 e2213)
private abbrev e19166 : Expr := (Expr.app e2213 e339)
private abbrev e19167 : Expr := (Expr.app e19166 e5462)
private abbrev e19168 : Expr := (Expr.app e5492 e19167)
private abbrev e19169 : Expr := (Expr.app e19168 e5462)
private abbrev e19170 : Expr := (Expr.app e5489 e19169)
private abbrev e19171 : Expr := (Expr.app e2213 e40)
private abbrev e19172 : Expr := (Expr.app e19171 e5)
private abbrev e19173 : Expr := (Expr.app e5501 e19172)
private abbrev e19174 : Expr := (Expr.app e19173 e5)
private abbrev e19175 : Expr := (Expr.lam e5487 e19174)
private abbrev e19176 : Expr := (Expr.lam e1 e19175)
private abbrev e19177 : Expr := (Expr.app e19170 e19176)
private abbrev e19178 : Expr := (Expr.app e19177 e339)
private abbrev e19179 : Expr := (Expr.app e5780 e19169)
private abbrev e19180 : Expr := (Expr.app e19179 e19176)
private abbrev e19181 : Expr := (Expr.app e5784 e19169)
private abbrev e19182 : Expr := (Expr.lam e5568 e19169)
private abbrev e19183 : Expr := (Expr.app e19182 e19176)
private abbrev e19184 : Expr := (Expr.app e19167 e4964)
private abbrev e19185 : Expr := (Expr.app e2212 e339)
private abbrev e19186 : Expr := (Expr.app e19185 e5462)
private abbrev e19187 : Expr := (Expr.app e19186 e4964)
private abbrev e19188 : Expr := (Expr.app e2180 e339)
private abbrev e19189 : Expr := (Expr.app e19188 e2184)
private abbrev e19190 : Expr := (Expr.app e19189 e2207)
private abbrev e19191 : Expr := (Expr.app e19190 e7)
private abbrev e19192 : Expr := (Expr.lam e1 e19191)
private abbrev e19193 : Expr := (Expr.lam e498 e19192)
private abbrev e19194 : Expr := (Expr.app e19193 e5462)
private abbrev e19195 : Expr := (Expr.app e19190 e5462)
private abbrev e19196 : Expr := (Expr.lam e1 e19195)
private abbrev e19197 : Expr := (Expr.app e19196 e4964)
private abbrev e19198 : Expr := (Expr.app e2179 e4964)
private abbrev e19199 : Expr := (Expr.app e19198 e339)
private abbrev e19200 : Expr := (Expr.app e19199 e2184)
private abbrev e19201 : Expr := (Expr.app e19200 e2207)
private abbrev e19202 : Expr := (Expr.app e19201 e5462)
private abbrev e19203 : Expr := (Expr.lam e2169 e5632)
private abbrev e19204 : Expr := (Expr.lam e1 e19203)
private abbrev e19205 : Expr := (Expr.lam e1 e19204)
private abbrev e19206 : Expr := (Expr.lam e5627 e19205)
private abbrev e19207 : Expr := (Expr.app e19206 e494)
private abbrev e19208 : Expr := (Expr.app e19207 e4964)
private abbrev e19209 : Expr := (Expr.app e19208 e339)
private abbrev e19210 : Expr := (Expr.app e19209 e2184)
private abbrev e19211 : Expr := (Expr.app e19210 e2207)
private abbrev e19212 : Expr := (Expr.app e19211 e5462)
private abbrev e19213 : Expr := (Expr.app e5643 e686)
private abbrev e19214 : Expr := (Expr.pi e1 e19213)
private abbrev e19215 : Expr := (Expr.lam e19214 e5657)
private abbrev e19216 : Expr := (Expr.lam e1 e19215)
private abbrev e19217 : Expr := (Expr.lam e1 e19216)
private abbrev e19218 : Expr := (Expr.app e19217 e4964)
private abbrev e18671 : Expr := (Expr.app e18670 e8)
private abbrev e18672 : Expr := (Expr.app e7 e4964)
private abbrev e18673 : Expr := (Expr.app e18671 e18672)
private abbrev e18674 : Expr := (Expr.app e18672 e5)
private abbrev e18675 : Expr := (Expr.lam e1 e18674)
private abbrev e18676 : Expr := (Expr.app e18673 e18675)
private abbrev e18677 : Expr := (Expr.lam e5649 e18676)
private abbrev e19219 : Expr := (Expr.lam e19214 e18677)
private abbrev e19220 : Expr := (Expr.lam e1 e19219)
private abbrev e19221 : Expr := (Expr.app e19220 e339)
private abbrev e18785 : Expr := (Expr.app e18784 e18672)
private abbrev e18786 : Expr := (Expr.app e18785 e18675)
private abbrev e18787 : Expr := (Expr.lam e5649 e18786)
private abbrev e19222 : Expr := (Expr.lam e19214 e18787)
private abbrev e19223 : Expr := (Expr.app e19222 e2184)
private abbrev e19224 : Expr := (Expr.app e2184 e4964)
private abbrev e19225 : Expr := (Expr.app e18784 e19224)
private abbrev e19226 : Expr := (Expr.app e19225 e18675)
private abbrev e19227 : Expr := (Expr.lam e5649 e19226)
private abbrev e19228 : Expr := (Expr.app e19227 e2207)
private abbrev e19229 : Expr := (Expr.app e2207 e4964)
private abbrev e19230 : Expr := (Expr.app e19229 e5)
private abbrev e19231 : Expr := (Expr.lam e1 e19230)
private abbrev e19232 : Expr := (Expr.app e19225 e19231)
private abbrev e19233 : Expr := (Expr.app e19232 e5462)
private abbrev e19234 : Expr := (Expr.app e18796 e19224)
private abbrev e19235 : Expr := (Expr.app e19234 e19231)
private abbrev e19236 : Expr := (Expr.app e19235 e5462)
private abbrev e19237 : Expr := (Expr.app e18803 e19224)
private abbrev e19238 : Expr := (Expr.app e18705 e19224)
private abbrev e19239 : Expr := (Expr.app e19238 e18709)
private abbrev e19240 : Expr := (Expr.app e19239 e339)
private abbrev e19241 : Expr := (Expr.lam e18704 e19240)
private abbrev e19242 : Expr := (Expr.app e19241 e19231)
private abbrev e19243 : Expr := (Expr.app e19231 e7)
private abbrev e19244 : Expr := (Expr.lam e18707 e19243)
private abbrev e19245 : Expr := (Expr.lam e1 e19244)
private abbrev e19246 : Expr := (Expr.app e19238 e19245)
private abbrev e19247 : Expr := (Expr.app e19246 e339)
private abbrev e19248 : Expr := (Expr.app e18809 e19224)
private abbrev e19249 : Expr := (Expr.app e19248 e19245)
private abbrev e19250 : Expr := (Expr.app e18813 e19224)
private abbrev e19251 : Expr := (Expr.lam e18736 e19224)
private abbrev e19252 : Expr := (Expr.app e19251 e19245)
private abbrev e19253 : Expr := (Expr.lam e2182 e4964)
private abbrev e19254 : Expr := (Expr.app e19253 e5462)
private abbrev e19257 : Expr := (Expr.app e19032 e4972)
private abbrev e19298 : Expr := (Expr.app e19074 e4974)
private abbrev e19255 : Expr := (Expr.app e18990 e4974)
private abbrev e19299 : Expr := (Expr.app e19086 e4974)
private abbrev e19300 : Expr := (Expr.app e19125 e4974)
private abbrev e19301 : Expr := (Expr.app e19123 e4974)
private abbrev e19302 : Expr := (Expr.app e19132 e4974)
private abbrev e19303 : Expr := (Expr.app e19137 e4974)
private abbrev e19304 : Expr := (Expr.app e19032 e4974)
private abbrev e19306 : Expr := (Expr.app e19143 e4974)
private abbrev e19305 : Expr := (Expr.app e19140 e4974)
private abbrev e19307 : Expr := (Expr.app e435 e4974)
private abbrev e19308 : Expr := (Expr.app e19307 e2213)
private abbrev e19309 : Expr := (Expr.app e19308 e4964)
private abbrev e19310 : Expr := (Expr.app e5428 e4974)
private abbrev e19311 : Expr := (Expr.app e19310 e2213)
private abbrev e19312 : Expr := (Expr.app e19311 e4964)
private abbrev e19313 : Expr := (Expr.app e5440 e4974)
private abbrev e19314 : Expr := (Expr.app e5435 e4974)
private abbrev e19315 : Expr := (Expr.app e19314 e5)
private abbrev e19316 : Expr := (Expr.proj 7 0 e19315)
private abbrev e19317 : Expr := (Expr.lam e5434 e19316)
private abbrev e19318 : Expr := (Expr.app e19317 e2213)
private abbrev e19319 : Expr := (Expr.app e19314 e2213)
private abbrev e19320 : Expr := (Expr.proj 7 0 e19319)
private abbrev e19321 : Expr := (Expr.app e19320 e4964)
private abbrev e19322 : Expr := (Expr.app e5482 e4974)
private abbrev e19323 : Expr := (Expr.app e19322 e2213)
private abbrev e19324 : Expr := (Expr.app e5509 e4974)
private abbrev e19325 : Expr := (Expr.app e5506 e4974)
private abbrev e19326 : Expr := (Expr.lam e5434 e19325)
private abbrev e19327 : Expr := (Expr.app e19326 e2213)
private abbrev e19328 : Expr := (Expr.app e19177 e4974)
private abbrev e19329 : Expr := (Expr.app e5560 e19169)
private abbrev e19330 : Expr := (Expr.app e19329 e19176)
private abbrev e19331 : Expr := (Expr.app e19330 e4972)
private abbrev e19332 : Expr := (Expr.app e5575 e19169)
private abbrev e19333 : Expr := (Expr.app e19170 e7)
private abbrev e19334 : Expr := (Expr.app e19333 e5)
private abbrev e19335 : Expr := (Expr.app e771 e19334)
private abbrev e19336 : Expr := (Expr.lam e1 e19335)
private abbrev e19337 : Expr := (Expr.lam e5568 e19336)
private abbrev e19338 : Expr := (Expr.app e19337 e19176)
private abbrev e19339 : Expr := (Expr.app e19176 e5)
private abbrev e19340 : Expr := (Expr.app e19177 e5)
private abbrev e19341 : Expr := (Expr.app e19339 e19340)
private abbrev e19342 : Expr := (Expr.lam e1 e19341)
private abbrev e19343 : Expr := (Expr.app e19342 e4972)
private abbrev e19344 : Expr := (Expr.app e19176 e4972)
private abbrev e19345 : Expr := (Expr.app e19177 e4972)
private abbrev e19346 : Expr := (Expr.app e19344 e19345)
private abbrev e19347 : Expr := (Expr.app e434 e4972)
private abbrev e19348 : Expr := (Expr.app e5451 e19347)
private abbrev e19349 : Expr := (Expr.app e438 e4972)
private abbrev e19350 : Expr := (Expr.app e19348 e19349)
private abbrev e19351 : Expr := (Expr.app e434 e4974)
private abbrev e19352 : Expr := (Expr.app e5458 e19351)
private abbrev e19353 : Expr := (Expr.app e19352 e19350)
private abbrev e19354 : Expr := (Expr.app e2213 e4974)
private abbrev e19355 : Expr := (Expr.app e19354 e5)
private abbrev e19356 : Expr := (Expr.app e19353 e19355)
private abbrev e19357 : Expr := (Expr.app e19356 e5)
private abbrev e19358 : Expr := (Expr.lam e19350 e19357)
private abbrev e19359 : Expr := (Expr.app e19358 e19345)
private abbrev e19360 : Expr := (Expr.app e19354 e19345)
private abbrev e19361 : Expr := (Expr.app e19353 e19360)
private abbrev e19362 : Expr := (Expr.app e19361 e19345)
private abbrev e19363 : Expr := (Expr.app e19360 e4964)
private abbrev e19364 : Expr := (Expr.app e2212 e4974)
private abbrev e19365 : Expr := (Expr.app e19364 e19345)
private abbrev e19366 : Expr := (Expr.app e19365 e4964)
private abbrev e19367 : Expr := (Expr.app e438 e4974)
private abbrev e19368 : Expr := (Expr.app e2180 e4974)
private abbrev e19369 : Expr := (Expr.app e19368 e2184)
private abbrev e19370 : Expr := (Expr.app e19369 e2207)
private abbrev e19371 : Expr := (Expr.app e19370 e7)
private abbrev e19372 : Expr := (Expr.lam e1 e19371)
private abbrev e19373 : Expr := (Expr.lam e19367 e19372)
private abbrev e19374 : Expr := (Expr.app e19373 e19345)
private abbrev e19375 : Expr := (Expr.app e19370 e19345)
private abbrev e19376 : Expr := (Expr.lam e1 e19375)
private abbrev e19377 : Expr := (Expr.app e19376 e4964)
private abbrev e19378 : Expr := (Expr.app e19198 e4974)
private abbrev e19379 : Expr := (Expr.app e19378 e2184)
private abbrev e19380 : Expr := (Expr.app e19379 e2207)
private abbrev e19381 : Expr := (Expr.app e19380 e19345)
private abbrev e19382 : Expr := (Expr.app e19208 e4974)
private abbrev e19383 : Expr := (Expr.app e19382 e2184)
private abbrev e19384 : Expr := (Expr.app e19383 e2207)
private abbrev e19385 : Expr := (Expr.app e19384 e19345)
private abbrev e19386 : Expr := (Expr.app e19220 e4974)
private abbrev e19387 : Expr := (Expr.app e18670 e4974)
private abbrev e19388 : Expr := (Expr.app e19387 e18672)
private abbrev e19389 : Expr := (Expr.app e19388 e18675)
private abbrev e19390 : Expr := (Expr.lam e5649 e19389)
private abbrev e19391 : Expr := (Expr.lam e19214 e19390)
private abbrev e19392 : Expr := (Expr.app e19391 e2184)
private abbrev e19393 : Expr := (Expr.app e19387 e19224)
private abbrev e19394 : Expr := (Expr.app e19393 e18675)
private abbrev e19395 : Expr := (Expr.lam e5649 e19394)
private abbrev e19396 : Expr := (Expr.app e19395 e2207)
private abbrev e19397 : Expr := (Expr.app e19393 e19231)
private abbrev e19398 : Expr := (Expr.app e19397 e19345)
private abbrev e19399 : Expr := (Expr.app e18697 e4974)
private abbrev e19400 : Expr := (Expr.app e19399 e19224)
private abbrev e19401 : Expr := (Expr.app e19400 e19231)
private abbrev e19402 : Expr := (Expr.app e19401 e19345)
private abbrev e19403 : Expr := (Expr.app e18714 e4974)
private abbrev e19404 : Expr := (Expr.app e18710 e4974)
private abbrev e19405 : Expr := (Expr.lam e18704 e19404)
private abbrev e19406 : Expr := (Expr.lam e18702 e19405)
private abbrev e19407 : Expr := (Expr.app e19406 e19224)
private abbrev e19408 : Expr := (Expr.app e19239 e4974)
private abbrev e19409 : Expr := (Expr.lam e18704 e19408)
private abbrev e19410 : Expr := (Expr.app e19409 e19231)
private abbrev e19411 : Expr := (Expr.app e19246 e4974)
private abbrev e19412 : Expr := (Expr.app e18730 e19224)
private abbrev e19413 : Expr := (Expr.app e19412 e19245)
private abbrev e19414 : Expr := (Expr.app e19413 e4972)
private abbrev e19415 : Expr := (Expr.app e18743 e19224)
private abbrev e19416 : Expr := (Expr.app e19238 e7)
private abbrev e19417 : Expr := (Expr.app e19416 e5)
private abbrev e19418 : Expr := (Expr.app e771 e19417)
private abbrev e19419 : Expr := (Expr.lam e1 e19418)
private abbrev e19420 : Expr := (Expr.lam e18736 e19419)
private abbrev e19421 : Expr := (Expr.app e19420 e19245)
private abbrev e19422 : Expr := (Expr.app e19245 e5)
private abbrev e19423 : Expr := (Expr.app e19246 e5)
private abbrev e19424 : Expr := (Expr.app e19422 e19423)
private abbrev e19425 : Expr := (Expr.lam e1 e19424)
private abbrev e19426 : Expr := (Expr.app e19425 e4972)
private abbrev e19427 : Expr := (Expr.app e19245 e4972)
private abbrev e19428 : Expr := (Expr.app e19246 e4972)
private abbrev e19429 : Expr := (Expr.app e19427 e19428)
private abbrev e19430 : Expr := (Expr.app e18669 e4972)
private abbrev e19431 : Expr := (Expr.app e19231 e4972)
private abbrev e19432 : Expr := (Expr.lam e19430 e19431)
private abbrev e19433 : Expr := (Expr.app e19432 e19428)
private abbrev e19434 : Expr := (Expr.app e19229 e4972)
private abbrev e9129 : Expr := (Expr.app e503 e4964)
private abbrev e19435 : Expr := (Expr.app e2203 e9129)
private abbrev e19436 : Expr := (Expr.lam e502 e19435)
private abbrev e19437 : Expr := (Expr.lam e1 e19436)
private abbrev e19438 : Expr := (Expr.app e19437 e4972)
private abbrev e19439 : Expr := (Expr.lam e19367 e19435)
private abbrev e19440 : Expr := (Expr.app e19439 e19345)
private abbrev e19441 : Expr := (Expr.proj 7 0 e19345)
private abbrev e19442 : Expr := (Expr.app e19441 e4964)
private abbrev e19443 : Expr := (Expr.app e2203 e19442)
private abbrev e19445 : Expr := (Expr.app e19143 e4972)
private abbrev e19444 : Expr := (Expr.app e19140 e4972)
private abbrev e19446 : Expr := (Expr.app e435 e4972)
private abbrev e19447 : Expr := (Expr.app e19446 e2213)
private abbrev e19448 : Expr := (Expr.app e19447 e4964)
private abbrev e19449 : Expr := (Expr.app e5428 e4972)
private abbrev e19450 : Expr := (Expr.app e19449 e2213)
private abbrev e19451 : Expr := (Expr.app e19450 e4964)
private abbrev e19452 : Expr := (Expr.app e5440 e4972)
private abbrev e19453 : Expr := (Expr.app e5435 e4972)
private abbrev e19454 : Expr := (Expr.app e19453 e5)
private abbrev e19455 : Expr := (Expr.proj 7 0 e19454)
private abbrev e19456 : Expr := (Expr.lam e5434 e19455)
private abbrev e19457 : Expr := (Expr.app e19456 e2213)
private abbrev e19458 : Expr := (Expr.app e19453 e2213)
private abbrev e19459 : Expr := (Expr.proj 7 0 e19458)
private abbrev e19460 : Expr := (Expr.app e19459 e4964)
private abbrev e19461 : Expr := (Expr.app e5482 e4972)
private abbrev e19462 : Expr := (Expr.app e19461 e2213)
private abbrev e19463 : Expr := (Expr.app e5509 e4972)
private abbrev e19464 : Expr := (Expr.app e5506 e4972)
private abbrev e19465 : Expr := (Expr.lam e5434 e19464)
private abbrev e19466 : Expr := (Expr.app e19465 e2213)
private abbrev e19283 : Expr := (Expr.app e2203 e19257)
private abbrev e19479 : Expr := (Expr.app e19074 e4972)
private abbrev e19480 : Expr := (Expr.app e19086 e4972)
private abbrev e19481 : Expr := (Expr.app e19125 e4972)
private abbrev e19482 : Expr := (Expr.app e19123 e4972)
private abbrev e19483 : Expr := (Expr.app e19132 e4972)
private abbrev e19484 : Expr := (Expr.app e19137 e4972)
private abbrev e19496 : Expr := (Expr.app e3407 e4967)
private abbrev e19501 : Expr := (Expr.app e19496 e4974)
private abbrev e19502 : Expr := (Expr.app e839 e19501)
private abbrev e19503 : Expr := (Expr.app e19502 e18995)
private abbrev e19497 : Expr := (Expr.app e19496 e445)
private abbrev e19498 : Expr := (Expr.app e839 e19497)
private abbrev e18991 : Expr := (Expr.app e18990 e5)
private abbrev e19499 : Expr := (Expr.app e19498 e18991)
private abbrev e19500 : Expr := (Expr.pi e1 e19499)
private abbrev e3442 : Expr := (Expr.app e3407 e40)
private abbrev e3443 : Expr := (Expr.app e3442 e445)
private abbrev e3444 : Expr := (Expr.app e839 e3443)
private abbrev e3408 : Expr := (Expr.app e3407 e7)
private abbrev e3409 : Expr := (Expr.app e3408 e5)
private abbrev e3445 : Expr := (Expr.app e3444 e3409)
private abbrev e3446 : Expr := (Expr.pi e1 e3445)
private abbrev e3447 : Expr := (Expr.pi e1 e3446)
private abbrev e19504 : Expr := (Expr.lam e1 e19499)
private abbrev e19521 : Expr := (Expr.app e19504 e339)
private abbrev e19522 : Expr := (Expr.app e19504 e5)
private abbrev e19523 : Expr := (Expr.app e19504 e40)
private abbrev e19524 : Expr := (Expr.pi e19522 e19523)
private abbrev e19525 : Expr := (Expr.pi e1 e19524)
private abbrev e19526 : Expr := (Expr.pi e1 e19522)
private abbrev e19527 : Expr := (Expr.pi e19525 e19526)
private abbrev e19528 : Expr := (Expr.pi e19521 e19527)
private abbrev e19505 : Expr := (Expr.app e3414 e19504)
private abbrev e3454 : Expr := (Expr.app e37 e339)
private abbrev e19506 : Expr := (Expr.app e19496 e3454)
private abbrev e19529 : Expr := (Expr.app e839 e19506)
private abbrev e19530 : Expr := (Expr.app e19529 e19506)
private abbrev e19507 : Expr := (Expr.app e3063 e19506)
private abbrev e19531 : Expr := (Expr.app e19529 e19027)
private abbrev e19532 : Expr := (Expr.app e19073 e4967)
private abbrev e19533 : Expr := (Expr.app e19532 e3454)
private abbrev e19534 : Expr := (Expr.app e19085 e4967)
private abbrev e19535 : Expr := (Expr.app e19534 e3454)
private abbrev e19536 : Expr := (Expr.app e19120 e4967)
private abbrev e19537 : Expr := (Expr.app e19116 e4967)
private abbrev e19538 : Expr := (Expr.app e19537 e5)
private abbrev e19539 : Expr := (Expr.lam e1 e19538)
private abbrev e19540 : Expr := (Expr.app e19539 e3454)
private abbrev e19541 : Expr := (Expr.app e19537 e3454)
private abbrev e19542 : Expr := (Expr.app e19131 e4967)
private abbrev e19543 : Expr := (Expr.app e19542 e3454)
private abbrev e19544 : Expr := (Expr.app e19136 e4967)
private abbrev e19545 : Expr := (Expr.app e19544 e3454)
private abbrev e19509 : Expr := (Expr.app e2218 e4967)
private abbrev e19546 : Expr := (Expr.app e19509 e3454)
private abbrev e19549 : Expr := (Expr.app e2214 e4967)
private abbrev e19550 : Expr := (Expr.lam e1 e19549)
private abbrev e19547 : Expr := (Expr.app e2217 e4967)
private abbrev e19551 : Expr := (Expr.app e19550 e3454)
private abbrev e19548 : Expr := (Expr.app e19547 e3454)
private abbrev e19552 : Expr := (Expr.app e435 e3454)
private abbrev e19553 : Expr := (Expr.app e19552 e2213)
private abbrev e19554 : Expr := (Expr.app e19553 e4967)
private abbrev e19555 : Expr := (Expr.app e5428 e3454)
private abbrev e19556 : Expr := (Expr.app e19555 e2213)
private abbrev e19557 : Expr := (Expr.app e19556 e4967)
private abbrev e19558 : Expr := (Expr.app e5440 e3454)
private abbrev e19559 : Expr := (Expr.app e5435 e3454)
private abbrev e19560 : Expr := (Expr.app e19559 e5)
private abbrev e19561 : Expr := (Expr.proj 7 0 e19560)
private abbrev e19562 : Expr := (Expr.lam e5434 e19561)
private abbrev e19563 : Expr := (Expr.app e19562 e2213)
private abbrev e19564 : Expr := (Expr.app e19559 e2213)
private abbrev e19565 : Expr := (Expr.proj 7 0 e19564)
private abbrev e19566 : Expr := (Expr.app e19565 e4967)
private abbrev e19567 : Expr := (Expr.app e5482 e3454)
private abbrev e19568 : Expr := (Expr.app e19567 e2213)
private abbrev e19569 : Expr := (Expr.app e5509 e3454)
private abbrev e19570 : Expr := (Expr.app e5506 e3454)
private abbrev e19571 : Expr := (Expr.lam e5434 e19570)
private abbrev e19572 : Expr := (Expr.app e19571 e2213)
private abbrev e19573 : Expr := (Expr.app e19177 e3454)
private abbrev e19574 : Expr := (Expr.app e19330 e683)
private abbrev e19575 : Expr := (Expr.app e19342 e683)
private abbrev e19576 : Expr := (Expr.app e19176 e683)
private abbrev e19577 : Expr := (Expr.app e19177 e683)
private abbrev e19578 : Expr := (Expr.app e19576 e19577)
private abbrev e19579 : Expr := (Expr.app e2213 e5542)
private abbrev e19580 : Expr := (Expr.app e19579 e5)
private abbrev e19581 : Expr := (Expr.app e5597 e19580)
private abbrev e19582 : Expr := (Expr.app e19581 e5)
private abbrev e19583 : Expr := (Expr.lam e5594 e19582)
private abbrev e19584 : Expr := (Expr.app e19583 e19577)
private abbrev e19585 : Expr := (Expr.app e19579 e19577)
private abbrev e19586 : Expr := (Expr.app e5597 e19585)
private abbrev e19587 : Expr := (Expr.app e19586 e19577)
private abbrev e19588 : Expr := (Expr.app e19585 e4967)
private abbrev e19589 : Expr := (Expr.app e2212 e5542)
private abbrev e19590 : Expr := (Expr.app e19589 e19577)
private abbrev e19591 : Expr := (Expr.app e19590 e4967)
private abbrev e19592 : Expr := (Expr.app e2180 e5542)
private abbrev e19593 : Expr := (Expr.app e19592 e2184)
private abbrev e19594 : Expr := (Expr.app e19593 e2207)
private abbrev e19595 : Expr := (Expr.app e19594 e7)
private abbrev e19596 : Expr := (Expr.lam e1 e19595)
private abbrev e19597 : Expr := (Expr.lam e5611 e19596)
private abbrev e19598 : Expr := (Expr.app e19597 e19577)
private abbrev e19599 : Expr := (Expr.app e19594 e19577)
private abbrev e19600 : Expr := (Expr.lam e1 e19599)
private abbrev e19601 : Expr := (Expr.app e19600 e4967)
private abbrev e19602 : Expr := (Expr.app e2179 e4967)
private abbrev e19603 : Expr := (Expr.app e19602 e5542)
private abbrev e19604 : Expr := (Expr.app e19603 e2184)
private abbrev e19605 : Expr := (Expr.app e19604 e2207)
private abbrev e19606 : Expr := (Expr.app e19605 e19577)
private abbrev e19607 : Expr := (Expr.app e19207 e4967)
private abbrev e19608 : Expr := (Expr.app e19607 e5542)
private abbrev e19609 : Expr := (Expr.app e19608 e2184)
private abbrev e19610 : Expr := (Expr.app e19609 e2207)
private abbrev e19611 : Expr := (Expr.app e19610 e19577)
private abbrev e19612 : Expr := (Expr.app e19217 e4967)
private abbrev e19613 : Expr := (Expr.app e494 e4967)
private abbrev e19614 : Expr := (Expr.app e19613 e5)
private abbrev e19615 : Expr := (Expr.lam e1 e19614)
private abbrev e19616 : Expr := (Expr.app e1971 e19615)
private abbrev e19617 : Expr := (Expr.app e19616 e8)
private abbrev e19618 : Expr := (Expr.app e7 e4967)
private abbrev e19619 : Expr := (Expr.app e19617 e19618)
private abbrev e19620 : Expr := (Expr.app e19618 e5)
private abbrev e19621 : Expr := (Expr.lam e1 e19620)
private abbrev e19622 : Expr := (Expr.app e19619 e19621)
private abbrev e19623 : Expr := (Expr.lam e5649 e19622)
private abbrev e19624 : Expr := (Expr.lam e19214 e19623)
private abbrev e19625 : Expr := (Expr.lam e1 e19624)
private abbrev e19626 : Expr := (Expr.app e19625 e5542)
private abbrev e19627 : Expr := (Expr.app e19616 e5542)
private abbrev e19628 : Expr := (Expr.app e19627 e19618)
private abbrev e19629 : Expr := (Expr.app e19628 e19621)
private abbrev e19630 : Expr := (Expr.lam e5649 e19629)
private abbrev e19631 : Expr := (Expr.lam e19214 e19630)
private abbrev e19632 : Expr := (Expr.app e19631 e2184)
private abbrev e19633 : Expr := (Expr.app e2184 e4967)
private abbrev e19634 : Expr := (Expr.app e19627 e19633)
private abbrev e19635 : Expr := (Expr.app e19634 e19621)
private abbrev e19636 : Expr := (Expr.lam e5649 e19635)
private abbrev e19637 : Expr := (Expr.app e19636 e2207)
private abbrev e19638 : Expr := (Expr.app e2207 e4967)
private abbrev e19639 : Expr := (Expr.app e19638 e5)
private abbrev e19640 : Expr := (Expr.lam e1 e19639)
private abbrev e19641 : Expr := (Expr.app e19634 e19640)
private abbrev e19642 : Expr := (Expr.app e19641 e19577)
private abbrev e19643 : Expr := (Expr.app e5698 e19615)
private abbrev e19644 : Expr := (Expr.app e19643 e5542)
private abbrev e19645 : Expr := (Expr.app e19644 e19633)
private abbrev e19646 : Expr := (Expr.app e19645 e19640)
private abbrev e19647 : Expr := (Expr.app e19646 e19577)
private abbrev e19648 : Expr := (Expr.app e19615 e339)
private abbrev e19649 : Expr := (Expr.app e19615 e445)
private abbrev e19650 : Expr := (Expr.pi e1 e19649)
private abbrev e19651 : Expr := (Expr.app e5450 e19615)
private abbrev e19652 : Expr := (Expr.app e19651 e7)
private abbrev e19653 : Expr := (Expr.app e19615 e5)
private abbrev e19654 : Expr := (Expr.lam e19653 e90)
private abbrev e19655 : Expr := (Expr.lam e1 e19654)
private abbrev e19656 : Expr := (Expr.app e19652 e19655)
private abbrev e19657 : Expr := (Expr.app e19656 e8)
private abbrev e19658 : Expr := (Expr.lam e19650 e19657)
private abbrev e19659 : Expr := (Expr.lam e19648 e19658)
private abbrev e19660 : Expr := (Expr.lam e1 e19659)
private abbrev e19661 : Expr := (Expr.app e19660 e5542)
private abbrev e19662 : Expr := (Expr.app e19656 e5542)
private abbrev e19663 : Expr := (Expr.lam e19650 e19662)
private abbrev e19664 : Expr := (Expr.lam e19648 e19663)
private abbrev e19665 : Expr := (Expr.app e19664 e19633)
private abbrev e19666 : Expr := (Expr.app e19651 e19633)
private abbrev e19667 : Expr := (Expr.app e19666 e19655)
private abbrev e19668 : Expr := (Expr.app e19667 e5542)
private abbrev e19669 : Expr := (Expr.lam e19650 e19668)
private abbrev e19670 : Expr := (Expr.app e19669 e19640)
private abbrev e19671 : Expr := (Expr.app e19640 e7)
private abbrev e19672 : Expr := (Expr.lam e19653 e19671)
private abbrev e19673 : Expr := (Expr.lam e1 e19672)
private abbrev e19674 : Expr := (Expr.app e19666 e19673)
private abbrev e19675 : Expr := (Expr.app e19674 e5542)
private abbrev e19676 : Expr := (Expr.app e5559 e19615)
private abbrev e19677 : Expr := (Expr.app e19676 e19633)
private abbrev e19678 : Expr := (Expr.app e19677 e19673)
private abbrev e19679 : Expr := (Expr.app e19678 e683)
private abbrev e19680 : Expr := (Expr.app e19615 e40)
private abbrev e19681 : Expr := (Expr.pi e19653 e19680)
private abbrev e19682 : Expr := (Expr.pi e1 e19681)
private abbrev e19683 : Expr := (Expr.app e19651 e8)
private abbrev e19684 : Expr := (Expr.app e19683 e7)
private abbrev e19685 : Expr := (Expr.app e19684 e5)
private abbrev e19686 : Expr := (Expr.app e771 e19685)
private abbrev e19687 : Expr := (Expr.lam e1 e19686)
private abbrev e19688 : Expr := (Expr.lam e19682 e19687)
private abbrev e19689 : Expr := (Expr.lam e19648 e19688)
private abbrev e19690 : Expr := (Expr.app e19689 e19633)
private abbrev e19691 : Expr := (Expr.app e19666 e7)
private abbrev e19692 : Expr := (Expr.app e19691 e5)
private abbrev e19693 : Expr := (Expr.app e771 e19692)
private abbrev e19694 : Expr := (Expr.lam e1 e19693)
private abbrev e19695 : Expr := (Expr.lam e19682 e19694)
private abbrev e19696 : Expr := (Expr.app e19695 e19673)
private abbrev e19697 : Expr := (Expr.app e19673 e5)
private abbrev e19698 : Expr := (Expr.app e19674 e5)
private abbrev e19699 : Expr := (Expr.app e19697 e19698)
private abbrev e19700 : Expr := (Expr.lam e1 e19699)
private abbrev e19701 : Expr := (Expr.app e19700 e683)
private abbrev e19702 : Expr := (Expr.app e19673 e683)
private abbrev e19703 : Expr := (Expr.app e19674 e683)
private abbrev e19704 : Expr := (Expr.app e19702 e19703)
private abbrev e19705 : Expr := (Expr.app e19615 e683)
private abbrev e19706 : Expr := (Expr.app e19640 e683)
private abbrev e19707 : Expr := (Expr.lam e19705 e19706)
private abbrev e19708 : Expr := (Expr.app e19707 e19703)
private abbrev e19709 : Expr := (Expr.app e19638 e683)
private abbrev e19710 : Expr := (Expr.app e503 e4967)
private abbrev e19711 : Expr := (Expr.app e2203 e19710)
private abbrev e19712 : Expr := (Expr.lam e502 e19711)
private abbrev e19713 : Expr := (Expr.lam e1 e19712)
private abbrev e19714 : Expr := (Expr.app e19713 e683)
private abbrev e19715 : Expr := (Expr.lam e5611 e19711)
private abbrev e19716 : Expr := (Expr.app e19715 e19577)
private abbrev e19717 : Expr := (Expr.proj 7 0 e19577)
private abbrev e19718 : Expr := (Expr.app e19717 e4967)
private abbrev e19719 : Expr := (Expr.app e2203 e19718)
private abbrev e19720 : Expr := (Expr.app e2202 e19718)
private abbrev e19721 : Expr := (Expr.app e2196 e19718)
private abbrev e19722 : Expr := (Expr.app e19721 e2198)
private abbrev e19723 : Expr := (Expr.app e19722 e2200)
private abbrev e19724 : Expr := (Expr.app e18272 e19718)
private abbrev e19725 : Expr := (Expr.app e19724 e2198)
private abbrev e19726 : Expr := (Expr.app e19725 e2200)
private abbrev e19727 : Expr := (Expr.app e18285 e19718)
private abbrev e19728 : Expr := (Expr.app e18279 e19718)
private abbrev e19729 : Expr := (Expr.app e19728 e1288)
private abbrev e19730 : Expr := (Expr.app e19729 e1290)
private abbrev e19731 : Expr := (Expr.lam e11619 e19730)
private abbrev e19732 : Expr := (Expr.lam e18277 e19731)
private abbrev e19733 : Expr := (Expr.app e19732 e2198)
private abbrev e19734 : Expr := (Expr.app e19728 e18293)
private abbrev e19735 : Expr := (Expr.app e19734 e1290)
private abbrev e19736 : Expr := (Expr.lam e11619 e19735)
private abbrev e19737 : Expr := (Expr.app e19736 e2200)
private abbrev e19738 : Expr := (Expr.app e19734 e18299)
private abbrev e19739 : Expr := (Expr.app e18301 e19718)
private abbrev e19740 : Expr := (Expr.app e19739 e18293)
private abbrev e19741 : Expr := (Expr.app e19740 e18299)
private abbrev e19742 : Expr := (Expr.app e18317 e19718)
private abbrev e19743 : Expr := (Expr.app e18313 e19718)
private abbrev e19744 : Expr := (Expr.lam e18307 e19743)
private abbrev e19745 : Expr := (Expr.lam e18305 e19744)
private abbrev e19746 : Expr := (Expr.app e19745 e18293)
private abbrev e18324 : Expr := (Expr.app e18323 e18312)
private abbrev e19747 : Expr := (Expr.app e18324 e19718)
private abbrev e19748 : Expr := (Expr.lam e18307 e19747)
private abbrev e19749 : Expr := (Expr.app e19748 e18299)
private abbrev e19750 : Expr := (Expr.app e18331 e19718)
private abbrev e19751 : Expr := (Expr.app e19167 e4967)
private abbrev e19752 : Expr := (Expr.app e19186 e4967)
private abbrev e19753 : Expr := (Expr.app e19196 e4967)
private abbrev e19754 : Expr := (Expr.app e19602 e339)
private abbrev e19755 : Expr := (Expr.app e19754 e2184)
private abbrev e19756 : Expr := (Expr.app e19755 e2207)
private abbrev e19757 : Expr := (Expr.app e19756 e5462)
private abbrev e19758 : Expr := (Expr.app e19607 e339)
private abbrev e19759 : Expr := (Expr.app e19758 e2184)
private abbrev e19760 : Expr := (Expr.app e19759 e2207)
private abbrev e19761 : Expr := (Expr.app e19760 e5462)
private abbrev e19762 : Expr := (Expr.app e19625 e339)
private abbrev e19763 : Expr := (Expr.app e19616 e339)
private abbrev e19764 : Expr := (Expr.app e19763 e19618)
private abbrev e19765 : Expr := (Expr.app e19764 e19621)
private abbrev e19766 : Expr := (Expr.lam e5649 e19765)
private abbrev e19767 : Expr := (Expr.lam e19214 e19766)
private abbrev e19768 : Expr := (Expr.app e19767 e2184)
private abbrev e19769 : Expr := (Expr.app e19763 e19633)
private abbrev e19770 : Expr := (Expr.app e19769 e19621)
private abbrev e19771 : Expr := (Expr.lam e5649 e19770)
private abbrev e19772 : Expr := (Expr.app e19771 e2207)
private abbrev e19773 : Expr := (Expr.app e19769 e19640)
private abbrev e19774 : Expr := (Expr.app e19773 e5462)
private abbrev e19775 : Expr := (Expr.app e19643 e339)
private abbrev e19776 : Expr := (Expr.app e19775 e19633)
private abbrev e19777 : Expr := (Expr.app e19776 e19640)
private abbrev e19778 : Expr := (Expr.app e19777 e5462)
private abbrev e19779 : Expr := (Expr.app e19660 e339)
private abbrev e19780 : Expr := (Expr.app e19656 e339)
private abbrev e19781 : Expr := (Expr.lam e19650 e19780)
private abbrev e19782 : Expr := (Expr.lam e19648 e19781)
private abbrev e19783 : Expr := (Expr.app e19782 e19633)
private abbrev e19784 : Expr := (Expr.app e19667 e339)
private abbrev e19785 : Expr := (Expr.lam e19650 e19784)
private abbrev e19786 : Expr := (Expr.app e19785 e19640)
private abbrev e19787 : Expr := (Expr.app e19674 e339)
private abbrev e19788 : Expr := (Expr.app e5779 e19615)
private abbrev e19789 : Expr := (Expr.app e19788 e19633)
private abbrev e19790 : Expr := (Expr.app e19789 e19673)
private abbrev e19791 : Expr := (Expr.lam e19682 e7)
private abbrev e19792 : Expr := (Expr.lam e19648 e19791)
private abbrev e19793 : Expr := (Expr.app e19792 e19633)
private abbrev e19794 : Expr := (Expr.lam e19682 e19633)
private abbrev e19795 : Expr := (Expr.app e19794 e19673)
private abbrev e19796 : Expr := (Expr.lam e2182 e4967)
private abbrev e19797 : Expr := (Expr.app e19796 e5462)
private abbrev e19508 : Expr := (Expr.app e19505 e19507)
private abbrev e7717 : Expr := (Expr.app e576 e50)
private abbrev e19806 : Expr := (Expr.app e7717 e8)
private abbrev e19807 : Expr := (Expr.app e19806 e7)
private abbrev e19808 : Expr := (Expr.app e7717 e480)
private abbrev e19809 : Expr := (Expr.app e19808 e1781)
private abbrev e19810 : Expr := (Expr.pi e19807 e19809)
private abbrev e19811 : Expr := (Expr.pi e270 e19810)
private abbrev e19812 : Expr := (Expr.pi e8 e19811)
private abbrev e19813 : Expr := (Expr.pi e7 e19812)
private abbrev e19814 : Expr := (Expr.pi e0 e19813)
private abbrev e19815 : Expr := (Expr.pi e0 e19814)
private abbrev e3469 : Expr := (Expr.const 954 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e4625 : Expr := (Expr.app e839 e8)
private abbrev e4626 : Expr := (Expr.app e4625 e7)
private abbrev e19816 : Expr := (Expr.pi e4626 e19809)
private abbrev e19817 : Expr := (Expr.pi e5299 e19816)
private abbrev e19818 : Expr := (Expr.pi e1 e19817)
private abbrev e19819 : Expr := (Expr.pi e1 e19818)
private abbrev e19820 : Expr := (Expr.pi e0 e19819)
private abbrev e3470 : Expr := (Expr.app e3469 e1)
private abbrev e19821 : Expr := (Expr.app e839 e480)
private abbrev e19822 : Expr := (Expr.app e19821 e1781)
private abbrev e19823 : Expr := (Expr.pi e4626 e19822)
private abbrev e19824 : Expr := (Expr.pi e36 e19823)
private abbrev e19825 : Expr := (Expr.pi e1 e19824)
private abbrev e19826 : Expr := (Expr.pi e1 e19825)
private abbrev e3471 : Expr := (Expr.app e3470 e1)
private abbrev e19798 : Expr := (Expr.app e19509 e5262)
private abbrev e19827 : Expr := (Expr.app e839 e19798)
private abbrev e19828 : Expr := (Expr.app e19827 e7)
private abbrev e19829 : Expr := (Expr.app e7 e19798)
private abbrev e19830 : Expr := (Expr.app e839 e19829)
private abbrev e19831 : Expr := (Expr.app e19830 e1781)
private abbrev e19832 : Expr := (Expr.pi e19828 e19831)
private abbrev e19833 : Expr := (Expr.pi e36 e19832)
private abbrev e19834 : Expr := (Expr.pi e1 e19833)
private abbrev e19799 : Expr := (Expr.app e3471 e19798)
private abbrev e19835 : Expr := (Expr.app e19827 e19257)
private abbrev e19836 : Expr := (Expr.app e7 e19257)
private abbrev e19837 : Expr := (Expr.app e19830 e19836)
private abbrev e19838 : Expr := (Expr.pi e19835 e19837)
private abbrev e19839 : Expr := (Expr.pi e36 e19838)
private abbrev e19800 : Expr := (Expr.app e19799 e19257)
private abbrev e19840 : Expr := (Expr.app e2203 e19798)
private abbrev e19841 : Expr := (Expr.app e839 e19840)
private abbrev e19842 : Expr := (Expr.app e19841 e19283)
private abbrev e19843 : Expr := (Expr.pi e19835 e19842)
private abbrev e19801 : Expr := (Expr.app e19800 e2203)
private abbrev e19804 : Expr := (Expr.fvar 2 e19503)
private abbrev e19844 : Expr := (Expr.app e19532 e4974)
private abbrev e19845 : Expr := (Expr.app e19534 e4974)
private abbrev e19846 : Expr := (Expr.app e19539 e4974)
private abbrev e19847 : Expr := (Expr.app e19537 e4974)
private abbrev e19848 : Expr := (Expr.app e19542 e4974)
private abbrev e19849 : Expr := (Expr.app e19544 e4974)
private abbrev e19850 : Expr := (Expr.app e19509 e4974)
private abbrev e19805 : Expr := (Expr.app e19801 e19804)
private abbrev e19851 : Expr := (Expr.pi e19503 e19842)
private abbrev e19802 : Expr := (Expr.app e19801 e5)
private abbrev e19803 : Expr := (Expr.lam e19503 e19802)
private abbrev e3473 : Expr := (Expr.app e523 e7)
private abbrev e3474 : Expr := (Expr.app e3473 e557)
private abbrev e19510 : Expr := (Expr.app e19509 e3474)
private abbrev e19852 : Expr := (Expr.app e2203 e19510)
private abbrev e19853 : Expr := (Expr.app e839 e19852)
private abbrev e19033 : Expr := (Expr.app e19032 e7)
private abbrev e19854 : Expr := (Expr.app e2203 e19033)
private abbrev e19855 : Expr := (Expr.app e19853 e19854)
private abbrev e19856 : Expr := (Expr.pi e19499 e19855)
private abbrev e19857 : Expr := (Expr.pi e1 e19856)
private abbrev e19511 : Expr := (Expr.app e3471 e19510)
private abbrev e19512 : Expr := (Expr.app e19511 e19033)
private abbrev e19513 : Expr := (Expr.app e19512 e2203)
private abbrev e19514 : Expr := (Expr.app e19513 e5)
private abbrev e19515 : Expr := (Expr.lam e19499 e19514)
private abbrev e19516 : Expr := (Expr.lam e1 e19515)
private abbrev e19858 : Expr := (Expr.app e19504 e4972)
private abbrev e19861 : Expr := (Expr.app e19496 e5887)
private abbrev e19862 : Expr := (Expr.app e839 e19861)
private abbrev e19863 : Expr := (Expr.app e19862 e19255)
private abbrev e19859 : Expr := (Expr.app e19504 e4974)
private abbrev e19864 : Expr := (Expr.app e19532 e5887)
private abbrev e19865 : Expr := (Expr.app e19534 e5887)
private abbrev e19866 : Expr := (Expr.app e19539 e5887)
private abbrev e19867 : Expr := (Expr.app e19537 e5887)
private abbrev e19868 : Expr := (Expr.app e19542 e5887)
private abbrev e19869 : Expr := (Expr.app e19544 e5887)
private abbrev e19870 : Expr := (Expr.app e19509 e5887)
private abbrev e19872 : Expr := (Expr.app e19550 e5887)
private abbrev e19871 : Expr := (Expr.app e19547 e5887)
private abbrev e19873 : Expr := (Expr.app e435 e5887)
private abbrev e19874 : Expr := (Expr.app e19873 e2213)
private abbrev e19875 : Expr := (Expr.app e19874 e4967)
private abbrev e19876 : Expr := (Expr.app e5428 e5887)
private abbrev e19877 : Expr := (Expr.app e19876 e2213)
private abbrev e19878 : Expr := (Expr.app e19877 e4967)
private abbrev e19879 : Expr := (Expr.app e5440 e5887)
private abbrev e19880 : Expr := (Expr.app e5435 e5887)
private abbrev e19881 : Expr := (Expr.app e19880 e5)
private abbrev e19882 : Expr := (Expr.proj 7 0 e19881)
private abbrev e19883 : Expr := (Expr.lam e5434 e19882)
private abbrev e19884 : Expr := (Expr.app e19883 e2213)
private abbrev e19885 : Expr := (Expr.app e19880 e2213)
private abbrev e19886 : Expr := (Expr.proj 7 0 e19885)
private abbrev e19887 : Expr := (Expr.app e19886 e4967)
private abbrev e19888 : Expr := (Expr.app e5482 e5887)
private abbrev e19889 : Expr := (Expr.app e19888 e2213)
private abbrev e19890 : Expr := (Expr.app e5509 e5887)
private abbrev e19891 : Expr := (Expr.app e5506 e5887)
private abbrev e19892 : Expr := (Expr.lam e5434 e19891)
private abbrev e19893 : Expr := (Expr.app e19892 e2213)
private abbrev e19894 : Expr := (Expr.app e19177 e5887)
private abbrev e19895 : Expr := (Expr.app e19330 e4974)
private abbrev e19896 : Expr := (Expr.app e19342 e4974)
private abbrev e19897 : Expr := (Expr.app e19176 e4974)
private abbrev e19898 : Expr := (Expr.app e19897 e19328)
private abbrev e19899 : Expr := (Expr.app e5451 e19351)
private abbrev e19900 : Expr := (Expr.app e19899 e19367)
private abbrev e19901 : Expr := (Expr.app e434 e5887)
private abbrev e19902 : Expr := (Expr.app e5458 e19901)
private abbrev e19903 : Expr := (Expr.app e19902 e19900)
private abbrev e19904 : Expr := (Expr.app e2213 e5887)
private abbrev e19905 : Expr := (Expr.app e19904 e5)
private abbrev e19906 : Expr := (Expr.app e19903 e19905)
private abbrev e19907 : Expr := (Expr.app e19906 e5)
private abbrev e19908 : Expr := (Expr.lam e19900 e19907)
private abbrev e19909 : Expr := (Expr.app e19908 e19328)
private abbrev e19910 : Expr := (Expr.app e19904 e19328)
private abbrev e19911 : Expr := (Expr.app e19903 e19910)
private abbrev e19912 : Expr := (Expr.app e19911 e19328)
private abbrev e19913 : Expr := (Expr.app e19910 e4967)
private abbrev e19914 : Expr := (Expr.app e2212 e5887)
private abbrev e19915 : Expr := (Expr.app e19914 e19328)
private abbrev e19916 : Expr := (Expr.app e19915 e4967)
private abbrev e19917 : Expr := (Expr.app e438 e5887)
private abbrev e19918 : Expr := (Expr.app e2180 e5887)
private abbrev e19919 : Expr := (Expr.app e19918 e2184)
private abbrev e19920 : Expr := (Expr.app e19919 e2207)
private abbrev e19921 : Expr := (Expr.app e19920 e7)
private abbrev e19922 : Expr := (Expr.lam e1 e19921)
private abbrev e19923 : Expr := (Expr.lam e19917 e19922)
private abbrev e19924 : Expr := (Expr.app e19923 e19328)
private abbrev e19925 : Expr := (Expr.app e19920 e19328)
private abbrev e19926 : Expr := (Expr.lam e1 e19925)
private abbrev e19927 : Expr := (Expr.app e19926 e4967)
private abbrev e19928 : Expr := (Expr.app e19602 e5887)
private abbrev e19929 : Expr := (Expr.app e19928 e2184)
private abbrev e19930 : Expr := (Expr.app e19929 e2207)
private abbrev e19931 : Expr := (Expr.app e19930 e19328)
private abbrev e19932 : Expr := (Expr.app e19607 e5887)
private abbrev e19933 : Expr := (Expr.app e19932 e2184)
private abbrev e19934 : Expr := (Expr.app e19933 e2207)
private abbrev e19935 : Expr := (Expr.app e19934 e19328)
private abbrev e19936 : Expr := (Expr.app e19625 e5887)
private abbrev e19937 : Expr := (Expr.app e19616 e5887)
private abbrev e19938 : Expr := (Expr.app e19937 e19618)
private abbrev e19939 : Expr := (Expr.app e19938 e19621)
private abbrev e19940 : Expr := (Expr.lam e5649 e19939)
private abbrev e19941 : Expr := (Expr.lam e19214 e19940)
private abbrev e19942 : Expr := (Expr.app e19941 e2184)
private abbrev e19943 : Expr := (Expr.app e19937 e19633)
private abbrev e19944 : Expr := (Expr.app e19943 e19621)
private abbrev e19945 : Expr := (Expr.lam e5649 e19944)
private abbrev e19946 : Expr := (Expr.app e19945 e2207)
private abbrev e19947 : Expr := (Expr.app e19943 e19640)
private abbrev e19948 : Expr := (Expr.app e19947 e19328)
private abbrev e19949 : Expr := (Expr.app e19643 e5887)
private abbrev e19950 : Expr := (Expr.app e19949 e19633)
private abbrev e19951 : Expr := (Expr.app e19950 e19640)
private abbrev e19952 : Expr := (Expr.app e19951 e19328)
private abbrev e19953 : Expr := (Expr.app e19660 e5887)
private abbrev e19954 : Expr := (Expr.app e19656 e5887)
private abbrev e19955 : Expr := (Expr.lam e19650 e19954)
private abbrev e19956 : Expr := (Expr.lam e19648 e19955)
private abbrev e19957 : Expr := (Expr.app e19956 e19633)
private abbrev e19958 : Expr := (Expr.app e19667 e5887)
private abbrev e19959 : Expr := (Expr.lam e19650 e19958)
private abbrev e19960 : Expr := (Expr.app e19959 e19640)
private abbrev e19961 : Expr := (Expr.app e19674 e5887)
private abbrev e19962 : Expr := (Expr.app e19678 e4974)
private abbrev e19963 : Expr := (Expr.app e19700 e4974)
private abbrev e19964 : Expr := (Expr.app e19673 e4974)
private abbrev e19965 : Expr := (Expr.app e19674 e4974)
private abbrev e19966 : Expr := (Expr.app e19964 e19965)
private abbrev e19967 : Expr := (Expr.app e19615 e4974)
private abbrev e19968 : Expr := (Expr.app e19640 e4974)
private abbrev e19969 : Expr := (Expr.lam e19967 e19968)
private abbrev e19970 : Expr := (Expr.app e19969 e19965)
private abbrev e19971 : Expr := (Expr.app e19638 e4974)
private abbrev e19972 : Expr := (Expr.app e19713 e4974)
private abbrev e19973 : Expr := (Expr.lam e19917 e19711)
private abbrev e19974 : Expr := (Expr.app e19973 e19328)
private abbrev e19975 : Expr := (Expr.proj 7 0 e19328)
private abbrev e19976 : Expr := (Expr.app e19975 e4967)
private abbrev e19977 : Expr := (Expr.app e2203 e19976)
private abbrev e19978 : Expr := (Expr.app e19360 e4967)
private abbrev e19979 : Expr := (Expr.app e19365 e4967)
private abbrev e19980 : Expr := (Expr.app e19376 e4967)
private abbrev e19981 : Expr := (Expr.app e19602 e4974)
private abbrev e19982 : Expr := (Expr.app e19981 e2184)
private abbrev e19983 : Expr := (Expr.app e19982 e2207)
private abbrev e19984 : Expr := (Expr.app e19983 e19345)
private abbrev e19985 : Expr := (Expr.app e19607 e4974)
private abbrev e19986 : Expr := (Expr.app e19985 e2184)
private abbrev e19987 : Expr := (Expr.app e19986 e2207)
private abbrev e19988 : Expr := (Expr.app e19987 e19345)
private abbrev e19989 : Expr := (Expr.app e19625 e4974)
private abbrev e19990 : Expr := (Expr.app e19616 e4974)
private abbrev e19991 : Expr := (Expr.app e19990 e19618)
private abbrev e19992 : Expr := (Expr.app e19991 e19621)
private abbrev e19993 : Expr := (Expr.lam e5649 e19992)
private abbrev e19994 : Expr := (Expr.lam e19214 e19993)
private abbrev e19995 : Expr := (Expr.app e19994 e2184)
private abbrev e19996 : Expr := (Expr.app e19990 e19633)
private abbrev e19997 : Expr := (Expr.app e19996 e19621)
private abbrev e19998 : Expr := (Expr.lam e5649 e19997)
private abbrev e19999 : Expr := (Expr.app e19998 e2207)
private abbrev e20000 : Expr := (Expr.app e19996 e19640)
private abbrev e20001 : Expr := (Expr.app e20000 e19345)
private abbrev e20002 : Expr := (Expr.app e19643 e4974)
private abbrev e20003 : Expr := (Expr.app e20002 e19633)
private abbrev e20004 : Expr := (Expr.app e20003 e19640)
private abbrev e20005 : Expr := (Expr.app e20004 e19345)
private abbrev e20006 : Expr := (Expr.app e19660 e4974)
private abbrev e20007 : Expr := (Expr.app e19656 e4974)
private abbrev e20008 : Expr := (Expr.lam e19650 e20007)
private abbrev e20009 : Expr := (Expr.lam e19648 e20008)
private abbrev e20010 : Expr := (Expr.app e20009 e19633)
private abbrev e20011 : Expr := (Expr.app e19667 e4974)
private abbrev e20012 : Expr := (Expr.lam e19650 e20011)
private abbrev e20013 : Expr := (Expr.app e20012 e19640)
private abbrev e20014 : Expr := (Expr.app e19678 e4972)
private abbrev e20015 : Expr := (Expr.app e19700 e4972)
private abbrev e20016 : Expr := (Expr.app e19673 e4972)
private abbrev e20017 : Expr := (Expr.app e19674 e4972)
private abbrev e20018 : Expr := (Expr.app e20016 e20017)
private abbrev e20019 : Expr := (Expr.app e19615 e4972)
private abbrev e20020 : Expr := (Expr.app e19640 e4972)
private abbrev e20021 : Expr := (Expr.lam e20019 e20020)
private abbrev e20022 : Expr := (Expr.app e20021 e20017)
private abbrev e20023 : Expr := (Expr.app e19638 e4972)
private abbrev e20024 : Expr := (Expr.app e19713 e4972)
private abbrev e20025 : Expr := (Expr.lam e19367 e19711)
private abbrev e20026 : Expr := (Expr.app e20025 e19345)
private abbrev e20027 : Expr := (Expr.app e19441 e4967)
private abbrev e20028 : Expr := (Expr.app e2203 e20027)
private abbrev e20030 : Expr := (Expr.app e19550 e5262)
private abbrev e20029 : Expr := (Expr.app e19547 e5262)
private abbrev e20031 : Expr := (Expr.app e435 e5262)
private abbrev e20032 : Expr := (Expr.app e20031 e2213)
private abbrev e20033 : Expr := (Expr.app e20032 e4967)
private abbrev e20034 : Expr := (Expr.app e5428 e5262)
private abbrev e20035 : Expr := (Expr.app e20034 e2213)
private abbrev e20036 : Expr := (Expr.app e20035 e4967)
private abbrev e20037 : Expr := (Expr.app e5440 e5262)
private abbrev e20038 : Expr := (Expr.app e5435 e5262)
private abbrev e20039 : Expr := (Expr.app e20038 e5)
private abbrev e20040 : Expr := (Expr.proj 7 0 e20039)
private abbrev e20041 : Expr := (Expr.lam e5434 e20040)
private abbrev e20042 : Expr := (Expr.app e20041 e2213)
private abbrev e20043 : Expr := (Expr.app e20038 e2213)
private abbrev e20044 : Expr := (Expr.proj 7 0 e20043)
private abbrev e20045 : Expr := (Expr.app e20044 e4967)
private abbrev e20046 : Expr := (Expr.app e5482 e5262)
private abbrev e20047 : Expr := (Expr.app e20046 e2213)
private abbrev e20048 : Expr := (Expr.app e5509 e5262)
private abbrev e20049 : Expr := (Expr.app e5506 e5262)
private abbrev e20050 : Expr := (Expr.lam e5434 e20049)
private abbrev e20051 : Expr := (Expr.app e20050 e2213)
private abbrev e20052 : Expr := (Expr.app e19177 e5262)
private abbrev e20053 : Expr := (Expr.app e19330 e5774)
private abbrev e20054 : Expr := (Expr.app e19342 e5774)
private abbrev e20055 : Expr := (Expr.app e19176 e5774)
private abbrev e20056 : Expr := (Expr.app e19177 e5774)
private abbrev e20057 : Expr := (Expr.app e20055 e20056)
private abbrev e20058 : Expr := (Expr.app e434 e5774)
private abbrev e20059 : Expr := (Expr.app e5451 e20058)
private abbrev e20060 : Expr := (Expr.app e438 e5774)
private abbrev e20061 : Expr := (Expr.app e20059 e20060)
private abbrev e20062 : Expr := (Expr.app e434 e5775)
private abbrev e20063 : Expr := (Expr.app e5458 e20062)
private abbrev e20064 : Expr := (Expr.app e20063 e20061)
private abbrev e20065 : Expr := (Expr.app e2213 e5775)
private abbrev e20066 : Expr := (Expr.app e20065 e5)
private abbrev e20067 : Expr := (Expr.app e20064 e20066)
private abbrev e20068 : Expr := (Expr.app e20067 e5)
private abbrev e20069 : Expr := (Expr.lam e20061 e20068)
private abbrev e20070 : Expr := (Expr.app e20069 e20056)
private abbrev e20071 : Expr := (Expr.app e20065 e20056)
private abbrev e20072 : Expr := (Expr.app e20064 e20071)
private abbrev e20073 : Expr := (Expr.app e20072 e20056)
private abbrev e20074 : Expr := (Expr.app e20071 e4967)
private abbrev e20075 : Expr := (Expr.app e2212 e5775)
private abbrev e20076 : Expr := (Expr.app e20075 e20056)
private abbrev e20077 : Expr := (Expr.app e20076 e4967)
private abbrev e20078 : Expr := (Expr.app e438 e5775)
private abbrev e20079 : Expr := (Expr.app e2180 e5775)
private abbrev e20080 : Expr := (Expr.app e20079 e2184)
private abbrev e20081 : Expr := (Expr.app e20080 e2207)
private abbrev e20082 : Expr := (Expr.app e20081 e7)
private abbrev e20083 : Expr := (Expr.lam e1 e20082)
private abbrev e20084 : Expr := (Expr.lam e20078 e20083)
private abbrev e20085 : Expr := (Expr.app e20084 e20056)
private abbrev e20086 : Expr := (Expr.app e20081 e20056)
private abbrev e20087 : Expr := (Expr.lam e1 e20086)
private abbrev e20088 : Expr := (Expr.app e20087 e4967)
private abbrev e20089 : Expr := (Expr.app e19602 e5775)
private abbrev e20090 : Expr := (Expr.app e20089 e2184)
private abbrev e20091 : Expr := (Expr.app e20090 e2207)
private abbrev e20092 : Expr := (Expr.app e20091 e20056)
private abbrev e20093 : Expr := (Expr.app e19607 e5775)
private abbrev e20094 : Expr := (Expr.app e20093 e2184)
private abbrev e20095 : Expr := (Expr.app e20094 e2207)
private abbrev e20096 : Expr := (Expr.app e20095 e20056)
private abbrev e20097 : Expr := (Expr.app e19625 e5775)
private abbrev e20098 : Expr := (Expr.app e19616 e5775)
private abbrev e20099 : Expr := (Expr.app e20098 e19618)
private abbrev e20100 : Expr := (Expr.app e20099 e19621)
private abbrev e20101 : Expr := (Expr.lam e5649 e20100)
private abbrev e20102 : Expr := (Expr.lam e19214 e20101)
private abbrev e20103 : Expr := (Expr.app e20102 e2184)
private abbrev e20104 : Expr := (Expr.app e20098 e19633)
private abbrev e20105 : Expr := (Expr.app e20104 e19621)
private abbrev e20106 : Expr := (Expr.lam e5649 e20105)
private abbrev e20107 : Expr := (Expr.app e20106 e2207)
private abbrev e20108 : Expr := (Expr.app e20104 e19640)
private abbrev e20109 : Expr := (Expr.app e20108 e20056)
private abbrev e20110 : Expr := (Expr.app e19643 e5775)
private abbrev e20111 : Expr := (Expr.app e20110 e19633)
private abbrev e20112 : Expr := (Expr.app e20111 e19640)
private abbrev e20113 : Expr := (Expr.app e20112 e20056)
private abbrev e20114 : Expr := (Expr.app e19660 e5775)
private abbrev e20115 : Expr := (Expr.app e19656 e5775)
private abbrev e20116 : Expr := (Expr.lam e19650 e20115)
private abbrev e20117 : Expr := (Expr.lam e19648 e20116)
private abbrev e20118 : Expr := (Expr.app e20117 e19633)
private abbrev e20119 : Expr := (Expr.app e19667 e5775)
private abbrev e20120 : Expr := (Expr.lam e19650 e20119)
private abbrev e20121 : Expr := (Expr.app e20120 e19640)
private abbrev e20122 : Expr := (Expr.app e19674 e5775)
private abbrev e20123 : Expr := (Expr.app e19678 e5774)
private abbrev e20124 : Expr := (Expr.app e19700 e5774)
private abbrev e20125 : Expr := (Expr.app e19673 e5774)
private abbrev e20126 : Expr := (Expr.app e19674 e5774)
private abbrev e20127 : Expr := (Expr.app e20125 e20126)
private abbrev e20128 : Expr := (Expr.app e19615 e5774)
private abbrev e20129 : Expr := (Expr.app e19640 e5774)
private abbrev e20130 : Expr := (Expr.lam e20128 e20129)
private abbrev e20131 : Expr := (Expr.app e20130 e20126)
private abbrev e20132 : Expr := (Expr.app e19638 e5774)
private abbrev e20133 : Expr := (Expr.app e19713 e5774)
private abbrev e20134 : Expr := (Expr.lam e20078 e19711)
private abbrev e20135 : Expr := (Expr.app e20134 e20056)
private abbrev e20136 : Expr := (Expr.proj 7 0 e20056)
private abbrev e20137 : Expr := (Expr.app e20136 e4967)
private abbrev e20138 : Expr := (Expr.app e2203 e20137)
private abbrev e20139 : Expr := (Expr.pi e5415 e348)
private abbrev e20140 : Expr := (Expr.pi e1 e5565)
private abbrev e20141 : Expr := (Expr.pi e5568 e20140)
private abbrev e20142 : Expr := (Expr.pi e5564 e20141)
private abbrev e20143 : Expr := (Expr.app e5488 e683)
private abbrev e19860 : Expr := (Expr.pi e19858 e19859)
private abbrev e19517 : Expr := (Expr.app e19508 e19516)
private abbrev e19520 : Expr := (Expr.app e19517 e4972)
private abbrev e19518 : Expr := (Expr.app e19517 e5)
private abbrev e19519 : Expr := (Expr.lam e1 e19518)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e3448 : Expr := (Expr.app e3407 e38)
private abbrev e3449 : Expr := (Expr.app e3448 e445)
private abbrev e3450 : Expr := (Expr.app e839 e3449)
private abbrev e3415 : Expr := (Expr.app e3407 e8)
private abbrev e3416 : Expr := (Expr.app e3415 e5)
private abbrev e3451 : Expr := (Expr.app e3450 e3416)
private abbrev e3452 : Expr := (Expr.lam e1 e3451)
private abbrev e20157 : Expr := (Expr.app e3452 e5)
private abbrev e20158 : Expr := (Expr.pi e1 e20157)
private abbrev e20159 : Expr := (Expr.pi e1 e20158)
private abbrev e3453 : Expr := (Expr.app e3414 e3452)
private abbrev e3455 : Expr := (Expr.app e3442 e3454)
private abbrev e3456 : Expr := (Expr.app e3063 e3455)
private abbrev e3457 : Expr := (Expr.app e3453 e3456)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e3472 : Expr := (Expr.app e2218 e173)
private abbrev e3475 : Expr := (Expr.app e3472 e3474)
private abbrev e3476 : Expr := (Expr.app e3471 e3475)
private abbrev e3428 : Expr := (Expr.app e2218 e45)
private abbrev e3429 : Expr := (Expr.app e3428 e7)
private abbrev e3477 : Expr := (Expr.app e3476 e3429)
private abbrev e3478 : Expr := (Expr.app e3477 e2203)
private abbrev e3479 : Expr := (Expr.app e3478 e5)
private abbrev e3480 : Expr := (Expr.lam e3451 e3479)
private abbrev e3481 : Expr := (Expr.lam e1 e3480)
private abbrev e3482 : Expr := (Expr.app e3457 e3481)
private abbrev e3483 : Expr := (Expr.app e3482 e5)
private abbrev e3484 : Expr := (Expr.lam e1 e3483)
private abbrev e3485 : Expr := (Expr.lam e1 e3484)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c16 : G.1.constType 100 3 e275 0
  c17 : G.1.constType 81 1 e257 0
  c19 : G.1.constType 101 1 e292 0
  c22 : G.1.constType 95 1 e309 0
  c23 : G.1.constType 96 0 e326 0
  c25 : G.1.constType 50 0 e334 0
  c26 : G.1.constType 14 1 e376 0
  c28 : G.1.constType 3 1 e349 0
  c29 : G.1.constType 1 0 e1 0
  c32 : G.1.constType 13 1 e382 0
  c35 : G.1.constType 49 0 e441 0
  c36 : G.1.constType 12 1 e455 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c43 : G.1.constType 170 1 e575 0
  c68 : G.1.constType 397 1 e1248 0
  c108 : G.1.constType 110 3 e2115 0
  c112 : G.1.constType 105 1 e2140 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c115 : G.1.constType 39 0 e334 0
  c116 : G.1.constType 38 0 e441 0
  c117 : G.1.constType 40 1 e2173 0
  c118 : G.1.constType 37 0 e36 0
  c119 : G.1.constType 36 1 e2186 0
  c146 : G.1.constType 954 2 e3468 0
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
  v108 : G.1.constValue 110 e2120 0
  v112 : G.1.constValue 105 e2143 0
  v113 : G.1.constValue 111 e2163 0
  v114 : G.1.constValue 106 e2219 0
  v115 : G.1.constValue 39 e2217 0
  v116 : G.1.constValue 38 e2212 0
  v117 : G.1.constValue 40 e2177 0
  v118 : G.1.constValue 37 e2202 0
  v119 : G.1.constValue 36 e2194 0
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
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  plain108 : G.1.natOpClass 110 = 0
  elim108 : G.1.eliminator 110 = false
  plain112 : G.1.natOpClass 105 = 0
  elim112 : G.1.eliminator 105 = false
  plain113 : G.1.natOpClass 111 = 0
  elim113 : G.1.eliminator 111 = false
  plain114 : G.1.natOpClass 106 = 0
  elim114 : G.1.eliminator 106 = false
  plain116 : G.1.natOpClass 38 = 0
  elim116 : G.1.eliminator 38 = false
  plain117 : G.1.natOpClass 40 = 0
  elim117 : G.1.eliminator 40 = false
  plain118 : G.1.natOpClass 37 = 0
  elim118 : G.1.eliminator 37 = false
  plain119 : G.1.natOpClass 36 = 0
  elim119 : G.1.eliminator 36 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  hsub : NatWitnessHSub.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  sub : NatWitnessSub.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 2 = 15
  class25 : G.1.natOpClass 50 = 1
  class28 : G.1.natOpClass 3 = 0
  class32 : G.1.natOpClass 13 = 0
  class43 : G.1.natOpClass 170 = 0
  class115 : G.1.natOpClass 39 = 2
  class118 : G.1.natOpClass 37 = 0
  recKind28 : G.1.kind 3 = .recursorSlot
  recPrivate28 : G.1.slotPrivate 3 = false
  recData28 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false
  notCtor38257 : G.1.kind 13 ≠ .ctorSlot
  notCtor38260 : G.1.kind 3 ≠ .ctorSlot
  notCtor40029 : G.1.kind 3 ≠ .ctorSlot
  eager39131 : G.1.eagerReduce 397 = false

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

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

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
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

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

private theorem h968 (s : Reads G) : Core.Check G.1 G.2 e5261 e36 :=
  baseFull (.check_app e523 e4972 e334 e1 e36 e1 e36 (h966 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h999 (s : Reads G) : Core.Check G.1 G.2 e5262 e1 :=
  baseFull (.check_app e5261 e557 e36 e1 e1 e1 e1 (h968 s) (.inl rfl) (h997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e557] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h1030 (s : Reads G) : Core.Red G.1 G.2 e5261 e5340 :=
  baseFull (.red_app e523 e5339 e4972 (h1029 s) ⟨by decide, by decide⟩)

private theorem h1031 (s : Reads G) : Core.Red G.1 G.2 e5262 e5341 :=
  baseFull (.red_app e5261 e5340 e557 (h1030 s) ⟨by decide, by decide⟩)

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

private theorem h1054 (s : Reads G) : Core.Red G.1 G.2 e5340 e5352 :=
  baseFull (.red_app e5339 e5351 e4972 (h1053 s) ⟨by decide, by decide⟩)

private theorem h1055 (s : Reads G) : Core.Red G.1 G.2 e5341 e5353 :=
  baseFull (.red_app e5340 e5352 e557 (h1054 s) ⟨by decide, by decide⟩)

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

private theorem h1117 (s : Reads G) : Core.Red G.1 G.2 e5352 e5388 :=
  baseFull (.red_app e5351 e5386 e4972 (h1116 s) ⟨by decide, by decide⟩)

private theorem h1122 (s : Reads G) : Core.Red G.1 G.2 e5388 e5391 :=
  baseFull (.red_beta e1 e5385 e4972 e5391 (by exact plugCorrect [e4972] rfl e5385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1123 (s : Reads G) : Core.Red G.1 G.2 e5352 e5391 :=
  baseFull (.red_trans e5352 e5388 e5391 (h1117 s) (h1122 s) ⟨by decide, by decide⟩)

private theorem h1124 (s : Reads G) : Core.Red G.1 G.2 e5353 e5392 :=
  baseFull (.red_app e5352 e5391 e557 (h1123 s) ⟨by decide, by decide⟩)

private theorem h1129 (s : Reads G) : Core.Red G.1 G.2 e5392 e5393 :=
  baseFull (.red_beta e1 e5390 e557 e5393 (by exact plugCorrect [e557] rfl e5390 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1130 (s : Reads G) : Core.Red G.1 G.2 e5353 e5393 :=
  baseFull (.red_trans e5353 e5392 e5393 (h1124 s) (h1129 s) ⟨by decide, by decide⟩)

private theorem h1134 (s : Reads G) : Core.Red G.1 G.2 e5358 e5395 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e312 e309 e5395 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h1135 (s : Reads G) : Core.Red G.1 G.2 e5373 e5396 :=
  baseFull (.red_app e5358 e5395 e1 (h1134 s) ⟨by decide, by decide⟩)

private theorem h1136 (s : Reads G) : Core.Red G.1 G.2 e5382 e5397 :=
  baseFull (.red_app e5373 e5396 e521 (h1135 s) ⟨by decide, by decide⟩)

private theorem h1137 (s : Reads G) : Core.Red G.1 G.2 e5389 e5398 :=
  baseFull (.red_app e5382 e5397 e4972 (h1136 s) ⟨by decide, by decide⟩)

private theorem h1138 (s : Reads G) : Core.Red G.1 G.2 e5393 e5399 :=
  baseFull (.red_app e5389 e5398 e557 (h1137 s) ⟨by decide, by decide⟩)

private theorem h1141 (s : Reads G) : Core.Red G.1 G.2 e5396 e5400 :=
  baseFull (.red_beta e0 e5394 e1 e5400 (by exact plugCorrect [e1] rfl e5394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1142 (s : Reads G) : Core.Red G.1 G.2 e5397 e5401 :=
  baseFull (.red_app e5396 e5400 e521 (h1141 s) ⟨by decide, by decide⟩)

private theorem h1145 (s : Reads G) : Core.Red G.1 G.2 e5401 e5402 :=
  baseFull (.red_beta e326 e310 e521 e5402 (by exact plugCorrect [e521] rfl e310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1146 (s : Reads G) : Core.Red G.1 G.2 e5397 e5402 :=
  baseFull (.red_trans e5397 e5401 e5402 (h1142 s) (h1145 s) ⟨by decide, by decide⟩)

private theorem h1147 (s : Reads G) : Core.Red G.1 G.2 e5398 e5403 :=
  baseFull (.red_app e5397 e5402 e4972 (h1146 s) ⟨by decide, by decide⟩)

private theorem h1148 (s : Reads G) : Core.Red G.1 G.2 e5399 e5404 :=
  baseFull (.red_app e5398 e5403 e557 (h1147 s) ⟨by decide, by decide⟩)

private theorem h1150 (s : Reads G) : Core.Red G.1 G.2 e521 e520 :=
  baseFull (.red_delta 96 0 0 [] e520 e326 e520 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h1156 (s : Reads G) : Core.Red G.1 G.2 e5402 e519 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e521 e520 e519 (.inr (h1150 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e519],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e519],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h1157 (s : Reads G) : Core.Red G.1 G.2 e5403 e5405 :=
  baseFull (.red_app e5402 e519 e4972 (h1156 s) ⟨by decide, by decide⟩)

private theorem h1158 (s : Reads G) : Core.Red G.1 G.2 e5404 e5406 :=
  baseFull (.red_app e5403 e5405 e557 (h1157 s) ⟨by decide, by decide⟩)

private theorem h1169 (s : Reads G) : Core.Red G.1 G.2 e5407 e5410 :=
  baseFull (.red_beta e1 e517 e4972 e5410 (by exact plugCorrect [e4972] rfl e517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1170 (s : Reads G) : Core.Red G.1 G.2 e5408 e5411 :=
  baseFull (.red_app e5407 e5410 e557 (h1169 s) ⟨by decide, by decide⟩)

private theorem h1177 (s : Reads G) : Core.Red G.1 G.2 e5411 e5414 :=
  baseFull (.red_beta e1 e5409 e557 e5414 (by exact plugCorrect [e557] rfl e5409 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1178 (s : Reads G) : Core.Red G.1 G.2 e5408 e5414 :=
  baseFull (.red_trans e5408 e5411 e5414 (h1170 s) (h1177 s) ⟨by decide, by decide⟩)

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1204 (s : Reads G) : Core.Red G.1 G.2 e435 e5428 :=
  baseFull (.red_app e433 e5427 e434 (h1203 s) ⟨by decide, by decide⟩)

private theorem h1205 (s : Reads G) : Core.Red G.1 G.2 e5412 e5429 :=
  baseFull (.red_app e435 e5428 e557 (h1204 s) ⟨by decide, by decide⟩)

private theorem h1206 (s : Reads G) : Core.Red G.1 G.2 e5413 e5430 :=
  baseFull (.red_app e5412 e5429 e514 (h1205 s) ⟨by decide, by decide⟩)

private theorem h1207 (s : Reads G) : Core.Red G.1 G.2 e5414 e5431 :=
  baseFull (.red_app e5413 e5430 e4972 (h1206 s) ⟨by decide, by decide⟩)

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

private theorem h1249 (s : Reads G) : Core.Red G.1 G.2 e5431 e5449 :=
  baseFull (.red_app e5430 e5448 e4972 (h1248 s) ⟨by decide, by decide⟩)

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

private theorem h1585 (s : Reads G) : Core.Red G.1 G.2 e5449 e5607 :=
  baseFull (.red_app e5448 e5604 e4972 (h1584 s) ⟨by decide, by decide⟩)

private theorem h1587 (s : Reads G) : Core.Red G.1 G.2 e514 e513 :=
  baseFull (.red_delta 49 0 0 [] e513 e441 e513 rfl s.plain35 s.elim35 s.v35 s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h1588 (s : Reads G) : Core.Red G.1 G.2 e5598 e5608 :=
  baseFull (.red_app e514 e513 e5542 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1589 (s : Reads G) : Core.Red G.1 G.2 e5604 e5609 :=
  baseFull (.red_app e5598 e5608 e5589 (h1588 s) ⟨by decide, by decide⟩)

private theorem h1590 (s : Reads G) : Core.Red G.1 G.2 e5607 e5610 :=
  baseFull (.red_app e5604 e5609 e4972 (h1589 s) ⟨by decide, by decide⟩)

private theorem h1607 (s : Reads G) : Core.Red G.1 G.2 e5608 e5617 :=
  baseFull (.red_beta e1 e512 e5542 e5617 (by exact plugCorrect [e5542] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1608 (s : Reads G) : Core.Red G.1 G.2 e5609 e5618 :=
  baseFull (.red_app e5608 e5617 e5589 (h1607 s) ⟨by decide, by decide⟩)

private theorem h1614 (s : Reads G) : Core.Red G.1 G.2 e5618 e5620 :=
  baseFull (.red_beta e5611 e5616 e5589 e5620 (by exact plugCorrect [e5589] rfl e5616 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1615 (s : Reads G) : Core.Red G.1 G.2 e5609 e5620 :=
  baseFull (.red_trans e5609 e5618 e5620 (h1608 s) (h1614 s) ⟨by decide, by decide⟩)

private theorem h1616 (s : Reads G) : Core.Red G.1 G.2 e5610 e5621 :=
  baseFull (.red_app e5609 e5620 e4972 (h1615 s) ⟨by decide, by decide⟩)

private theorem h1627 (s : Reads G) : Core.Red G.1 G.2 e5621 e5626 :=
  baseFull (.red_beta e1 e5619 e4972 e5626 (by exact plugCorrect [e4972] rfl e5619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1628 (s : Reads G) : Core.Red G.1 G.2 e5610 e5626 :=
  baseFull (.red_trans e5610 e5621 e5626 (h1616 s) (h1627 s) ⟨by decide, by decide⟩)

private theorem h1645 (s : Reads G) : Core.Red G.1 G.2 e491 e5636 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e490 e455 e5636 rfl s.plain36 s.elim36 s.v36 s.c36 (by lv) ⟨by decide, by decide⟩)

private theorem h1646 (s : Reads G) : Core.Red G.1 G.2 e495 e5637 :=
  baseFull (.red_app e491 e5636 e494 (h1645 s) ⟨by decide, by decide⟩)

private theorem h1647 (s : Reads G) : Core.Red G.1 G.2 e5622 e5638 :=
  baseFull (.red_app e495 e5637 e4972 (h1646 s) ⟨by decide, by decide⟩)

private theorem h1648 (s : Reads G) : Core.Red G.1 G.2 e5623 e5639 :=
  baseFull (.red_app e5622 e5638 e5542 (h1647 s) ⟨by decide, by decide⟩)

private theorem h1649 (s : Reads G) : Core.Red G.1 G.2 e5624 e5640 :=
  baseFull (.red_app e5623 e5639 e500 (h1648 s) ⟨by decide, by decide⟩)

private theorem h1650 (s : Reads G) : Core.Red G.1 G.2 e5625 e5641 :=
  baseFull (.red_app e5624 e5640 e508 (h1649 s) ⟨by decide, by decide⟩)

private theorem h1651 (s : Reads G) : Core.Red G.1 G.2 e5626 e5642 :=
  baseFull (.red_app e5625 e5641 e5589 (h1650 s) ⟨by decide, by decide⟩)

private theorem h1688 (s : Reads G) : Core.Red G.1 G.2 e5637 e5660 :=
  baseFull (.red_beta e5627 e5635 e494 e5660 (by exact plugCorrect [e494] rfl e5635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1689 (s : Reads G) : Core.Red G.1 G.2 e5638 e5661 :=
  baseFull (.red_app e5637 e5660 e4972 (h1688 s) ⟨by decide, by decide⟩)

private theorem h1713 (s : Reads G) : Core.Red G.1 G.2 e5661 e5674 :=
  baseFull (.red_beta e1 e5659 e4972 e5674 (by exact plugCorrect [e4972] rfl e5659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1714 (s : Reads G) : Core.Red G.1 G.2 e5638 e5674 :=
  baseFull (.red_trans e5638 e5661 e5674 (h1689 s) (h1713 s) ⟨by decide, by decide⟩)

private theorem h1715 (s : Reads G) : Core.Red G.1 G.2 e5639 e5675 :=
  baseFull (.red_app e5638 e5674 e5542 (h1714 s) ⟨by decide, by decide⟩)

private theorem h1726 (s : Reads G) : Core.Red G.1 G.2 e5675 e5680 :=
  baseFull (.red_beta e1 e5673 e5542 e5680 (by exact plugCorrect [e5542] rfl e5673 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1727 (s : Reads G) : Core.Red G.1 G.2 e5639 e5680 :=
  baseFull (.red_trans e5639 e5675 e5680 (h1715 s) (h1726 s) ⟨by decide, by decide⟩)

private theorem h1728 (s : Reads G) : Core.Red G.1 G.2 e5640 e5681 :=
  baseFull (.red_app e5639 e5680 e500 (h1727 s) ⟨by decide, by decide⟩)

private theorem h1739 (s : Reads G) : Core.Red G.1 G.2 e5681 e5685 :=
  baseFull (.red_beta e5645 e5679 e500 e5685 (by exact plugCorrect [e500] rfl e5679 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1740 (s : Reads G) : Core.Red G.1 G.2 e5640 e5685 :=
  baseFull (.red_trans e5640 e5681 e5685 (h1728 s) (h1739 s) ⟨by decide, by decide⟩)

private theorem h1741 (s : Reads G) : Core.Red G.1 G.2 e5641 e5686 :=
  baseFull (.red_app e5640 e5685 e508 (h1740 s) ⟨by decide, by decide⟩)

private theorem h1752 (s : Reads G) : Core.Red G.1 G.2 e5686 e5690 :=
  baseFull (.red_beta e5649 e5684 e508 e5690 (by exact plugCorrect [e508] rfl e5684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1753 (s : Reads G) : Core.Red G.1 G.2 e5641 e5690 :=
  baseFull (.red_trans e5641 e5686 e5690 (h1741 s) (h1752 s) ⟨by decide, by decide⟩)

private theorem h1754 (s : Reads G) : Core.Red G.1 G.2 e5642 e5691 :=
  baseFull (.red_app e5641 e5690 e5589 (h1753 s) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1766 (s : Reads G) : Core.Red G.1 G.2 e5665 e5699 :=
  baseFull (.red_app e1971 e5698 e5664 (h1765 s) ⟨by decide, by decide⟩)

private theorem h1767 (s : Reads G) : Core.Red G.1 G.2 e5676 e5700 :=
  baseFull (.red_app e5665 e5699 e5542 (h1766 s) ⟨by decide, by decide⟩)

private theorem h1768 (s : Reads G) : Core.Red G.1 G.2 e5683 e5701 :=
  baseFull (.red_app e5676 e5700 e5682 (h1767 s) ⟨by decide, by decide⟩)

private theorem h1769 (s : Reads G) : Core.Red G.1 G.2 e5690 e5702 :=
  baseFull (.red_app e5683 e5701 e5689 (h1768 s) ⟨by decide, by decide⟩)

private theorem h1770 (s : Reads G) : Core.Red G.1 G.2 e5691 e5703 :=
  baseFull (.red_app e5690 e5702 e5589 (h1769 s) ⟨by decide, by decide⟩)

private theorem h1798 (s : Reads G) : Core.Red G.1 G.2 e5699 e5716 :=
  baseFull (.red_beta e5415 e5697 e5664 e5716 (by exact plugCorrect [e5664] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1799 (s : Reads G) : Core.Red G.1 G.2 e5700 e5717 :=
  baseFull (.red_app e5699 e5716 e5542 (h1798 s) ⟨by decide, by decide⟩)

private theorem h1806 (s : Reads G) : Core.Red G.1 G.2 e5717 e5720 :=
  baseFull (.red_beta e1 e5715 e5542 e5720 (by exact plugCorrect [e5542] rfl e5715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1807 (s : Reads G) : Core.Red G.1 G.2 e5700 e5720 :=
  baseFull (.red_trans e5700 e5717 e5720 (h1799 s) (h1806 s) ⟨by decide, by decide⟩)

private theorem h1808 (s : Reads G) : Core.Red G.1 G.2 e5701 e5721 :=
  baseFull (.red_app e5700 e5720 e5682 (h1807 s) ⟨by decide, by decide⟩)

private theorem h1819 (s : Reads G) : Core.Red G.1 G.2 e5721 e5725 :=
  baseFull (.red_beta e5704 e5719 e5682 e5725 (by exact plugCorrect [e5682] rfl e5719 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1820 (s : Reads G) : Core.Red G.1 G.2 e5701 e5725 :=
  baseFull (.red_trans e5701 e5721 e5725 (h1808 s) (h1819 s) ⟨by decide, by decide⟩)

private theorem h1821 (s : Reads G) : Core.Red G.1 G.2 e5702 e5726 :=
  baseFull (.red_app e5701 e5725 e5689 (h1820 s) ⟨by decide, by decide⟩)

private theorem h1834 (s : Reads G) : Core.Red G.1 G.2 e5726 e5731 :=
  baseFull (.red_beta e5706 e5724 e5689 e5731 (by exact plugCorrect [e5689] rfl e5724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1847 (s : Reads G) : Core.Red G.1 G.2 e5731 e5735 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5664) (z := e5682) (s := e5729) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h1868 (s : Reads G) : Core.Red G.1 G.2 e5732 e5745 :=
  baseFull (.red_beta e5415 e5557 e5664 e5745 (by exact plugCorrect [e5664] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1869 (s : Reads G) : Core.Red G.1 G.2 e5733 e5746 :=
  baseFull (.red_app e5732 e5745 e5682 (h1868 s) ⟨by decide, by decide⟩)

private theorem h1883 (s : Reads G) : Core.Red G.1 G.2 e5746 e5751 :=
  baseFull (.red_beta e5704 e5744 e5682 e5751 (by exact plugCorrect [e5682] rfl e5744 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1884 (s : Reads G) : Core.Red G.1 G.2 e5733 e5751 :=
  baseFull (.red_trans e5733 e5746 e5751 (h1869 s) (h1883 s) ⟨by decide, by decide⟩)

private theorem h1885 (s : Reads G) : Core.Red G.1 G.2 e5734 e5752 :=
  baseFull (.red_app e5733 e5751 e5729 (h1884 s) ⟨by decide, by decide⟩)

private theorem h1896 (s : Reads G) : Core.Red G.1 G.2 e5752 e5756 :=
  baseFull (.red_beta e5738 e5750 e5729 e5756 (by exact plugCorrect [e5729] rfl e5750 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1897 (s : Reads G) : Core.Red G.1 G.2 e5734 e5756 :=
  baseFull (.red_trans e5734 e5752 e5756 (h1885 s) (h1896 s) ⟨by decide, by decide⟩)

private theorem h1898 (s : Reads G) : Core.Red G.1 G.2 e5735 e5757 :=
  baseFull (.red_app e5734 e5756 e683 (h1897 s) ⟨by decide, by decide⟩)

private theorem h1904 (s : Reads G) : Core.Red G.1 G.2 e5757 e5760 :=
  baseFull (.red_beta e1 e5755 e683 e5760 (by exact plugCorrect [e683] rfl e5755 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1910 (s : Reads G) : Core.Red G.1 G.2 e5758 e5763 :=
  baseFull (.red_beta e1 e5728 e683 e5763 (by exact plugCorrect [e683] rfl e5728 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1911 (s : Reads G) : Core.Red G.1 G.2 e5760 e5764 :=
  baseFull (.red_app e5758 e5763 e5759 (h1910 s) ⟨by decide, by decide⟩)

private theorem h1913 (s : Reads G) : Core.Red G.1 G.2 e5764 e5762 :=
  baseFull (.red_beta e5761 e5762 e5759 e5762 (by exact plugCorrect [e5759] rfl e5762 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1916 (s : Reads G) : Core.Red G.1 G.2 e5762 e5765 :=
  baseFull (.red_beta e1 e5688 e683 e5765 (by exact plugCorrect [e683] rfl e5688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1923 (s : Reads G) : Core.Red G.1 G.2 e5687 e5769 :=
  baseFull (.red_beta e1 e507 e4972 e5769 (by exact plugCorrect [e4972] rfl e507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1924 (s : Reads G) : Core.Red G.1 G.2 e5765 e5770 :=
  baseFull (.red_app e5687 e5769 e683 (h1923 s) ⟨by decide, by decide⟩)

private theorem h1930 (s : Reads G) : Core.Red G.1 G.2 e5770 e5771 :=
  baseFull (.red_beta e1 e5768 e683 e5771 (by exact plugCorrect [e683] rfl e5768 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1931 (s : Reads G) : Core.Red G.1 G.2 e5765 e5771 :=
  baseFull (.red_trans e5765 e5770 e5771 (h1924 s) (h1930 s) ⟨by decide, by decide⟩)

private theorem h1932 (s : Reads G) : Core.Red G.1 G.2 e5762 e5771 :=
  baseFull (.red_trans e5762 e5765 e5771 (h1916 s) (h1931 s) ⟨by decide, by decide⟩)

private theorem h1933 (s : Reads G) : Core.Red G.1 G.2 e5764 e5771 :=
  baseFull (.red_trans e5764 e5762 e5771 (h1913 s) (h1932 s) ⟨by decide, by decide⟩)

private theorem h1934 (s : Reads G) : Core.Red G.1 G.2 e5760 e5771 :=
  baseFull (.red_trans e5760 e5764 e5771 (h1911 s) (h1933 s) ⟨by decide, by decide⟩)

private theorem h1935 (s : Reads G) : Core.Red G.1 G.2 e5757 e5771 :=
  baseFull (.red_trans e5757 e5760 e5771 (h1904 s) (h1934 s) ⟨by decide, by decide⟩)

private theorem h1936 (s : Reads G) : Core.Red G.1 G.2 e5735 e5771 :=
  baseFull (.red_trans e5735 e5757 e5771 (h1898 s) (h1935 s) ⟨by decide, by decide⟩)

private theorem h1937 (s : Reads G) : Core.Red G.1 G.2 e5731 e5771 :=
  baseFull (.red_trans e5731 e5735 e5771 (h1847 s) (h1936 s) ⟨by decide, by decide⟩)

private theorem h1938 (s : Reads G) : Core.Red G.1 G.2 e5726 e5771 :=
  baseFull (.red_trans e5726 e5731 e5771 (h1834 s) (h1937 s) ⟨by decide, by decide⟩)

private theorem h1939 (s : Reads G) : Core.Red G.1 G.2 e5702 e5771 :=
  baseFull (.red_trans e5702 e5726 e5771 (h1821 s) (h1938 s) ⟨by decide, by decide⟩)

private theorem h1940 (s : Reads G) : Core.Red G.1 G.2 e5703 e5772 :=
  baseFull (.red_app e5702 e5771 e5589 (h1939 s) ⟨by decide, by decide⟩)

private theorem h1946 (s : Reads G) : Core.Red G.1 G.2 e5772 e5775 :=
  baseFull (.red_beta e5611 e5767 e5589 e5775 (by exact plugCorrect [e5589] rfl e5767 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1947 (s : Reads G) : Core.Red G.1 G.2 e5703 e5775 :=
  baseFull (.red_trans e5703 e5772 e5775 (h1940 s) (h1946 s) ⟨by decide, by decide⟩)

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

private theorem h1982 (s : Reads G) : Core.Red G.1 G.2 e5774 e5788 :=
  baseFull (.red_app e5773 e5515 e4972 (h1981 s) ⟨by decide, by decide⟩)

private theorem h1983 (s : Reads G) : Core.Red G.1 G.2 e5514 e5789 :=
  baseFull (.red_app e514 e513 e339 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1984 (s : Reads G) : Core.Red G.1 G.2 e5515 e5790 :=
  baseFull (.red_app e5514 e5789 e5462 (h1983 s) ⟨by decide, by decide⟩)

private theorem h1985 (s : Reads G) : Core.Red G.1 G.2 e5788 e5791 :=
  baseFull (.red_app e5515 e5790 e4972 (h1984 s) ⟨by decide, by decide⟩)

private theorem h2002 (s : Reads G) : Core.Red G.1 G.2 e5789 e5797 :=
  baseFull (.red_beta e1 e512 e339 e5797 (by exact plugCorrect [e339] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2003 (s : Reads G) : Core.Red G.1 G.2 e5790 e5798 :=
  baseFull (.red_app e5789 e5797 e5462 (h2002 s) ⟨by decide, by decide⟩)

private theorem h2010 (s : Reads G) : Core.Red G.1 G.2 e5798 e5800 :=
  baseFull (.red_beta e498 e5796 e5462 e5800 (by exact plugCorrect [e5462] rfl e5796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2011 (s : Reads G) : Core.Red G.1 G.2 e5790 e5800 :=
  baseFull (.red_trans e5790 e5798 e5800 (h2003 s) (h2010 s) ⟨by decide, by decide⟩)

private theorem h2012 (s : Reads G) : Core.Red G.1 G.2 e5791 e5801 :=
  baseFull (.red_app e5790 e5800 e4972 (h2011 s) ⟨by decide, by decide⟩)

private theorem h2019 (s : Reads G) : Core.Red G.1 G.2 e5801 e5805 :=
  baseFull (.red_beta e1 e5799 e4972 e5805 (by exact plugCorrect [e4972] rfl e5799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2020 (s : Reads G) : Core.Red G.1 G.2 e5791 e5805 :=
  baseFull (.red_trans e5791 e5801 e5805 (h2012 s) (h2019 s) ⟨by decide, by decide⟩)

private theorem h2021 (s : Reads G) : Core.Red G.1 G.2 e5802 e5806 :=
  baseFull (.red_app e5622 e5638 e339 (h1647 s) ⟨by decide, by decide⟩)

private theorem h2022 (s : Reads G) : Core.Red G.1 G.2 e5803 e5807 :=
  baseFull (.red_app e5802 e5806 e500 (h2021 s) ⟨by decide, by decide⟩)

private theorem h2023 (s : Reads G) : Core.Red G.1 G.2 e5804 e5808 :=
  baseFull (.red_app e5803 e5807 e508 (h2022 s) ⟨by decide, by decide⟩)

private theorem h2024 (s : Reads G) : Core.Red G.1 G.2 e5805 e5809 :=
  baseFull (.red_app e5804 e5808 e5462 (h2023 s) ⟨by decide, by decide⟩)

private theorem h2025 (s : Reads G) : Core.Red G.1 G.2 e5806 e5810 :=
  baseFull (.red_app e5638 e5674 e339 (h1714 s) ⟨by decide, by decide⟩)

private theorem h2036 (s : Reads G) : Core.Red G.1 G.2 e5810 e5815 :=
  baseFull (.red_beta e1 e5673 e339 e5815 (by exact plugCorrect [e339] rfl e5673 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2037 (s : Reads G) : Core.Red G.1 G.2 e5806 e5815 :=
  baseFull (.red_trans e5806 e5810 e5815 (h2025 s) (h2036 s) ⟨by decide, by decide⟩)

private theorem h2038 (s : Reads G) : Core.Red G.1 G.2 e5807 e5816 :=
  baseFull (.red_app e5806 e5815 e500 (h2037 s) ⟨by decide, by decide⟩)

private theorem h2043 (s : Reads G) : Core.Red G.1 G.2 e5816 e5819 :=
  baseFull (.red_beta e5645 e5814 e500 e5819 (by exact plugCorrect [e500] rfl e5814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2044 (s : Reads G) : Core.Red G.1 G.2 e5807 e5819 :=
  baseFull (.red_trans e5807 e5816 e5819 (h2038 s) (h2043 s) ⟨by decide, by decide⟩)

private theorem h2045 (s : Reads G) : Core.Red G.1 G.2 e5808 e5820 :=
  baseFull (.red_app e5807 e5819 e508 (h2044 s) ⟨by decide, by decide⟩)

private theorem h2048 (s : Reads G) : Core.Red G.1 G.2 e5820 e5821 :=
  baseFull (.red_beta e5649 e5818 e508 e5821 (by exact plugCorrect [e508] rfl e5818 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2049 (s : Reads G) : Core.Red G.1 G.2 e5808 e5821 :=
  baseFull (.red_trans e5808 e5820 e5821 (h2045 s) (h2048 s) ⟨by decide, by decide⟩)

private theorem h2050 (s : Reads G) : Core.Red G.1 G.2 e5809 e5822 :=
  baseFull (.red_app e5808 e5821 e5462 (h2049 s) ⟨by decide, by decide⟩)

private theorem h2051 (s : Reads G) : Core.Red G.1 G.2 e5811 e5823 :=
  baseFull (.red_app e5665 e5699 e339 (h1766 s) ⟨by decide, by decide⟩)

private theorem h2052 (s : Reads G) : Core.Red G.1 G.2 e5817 e5824 :=
  baseFull (.red_app e5811 e5823 e5682 (h2051 s) ⟨by decide, by decide⟩)

private theorem h2053 (s : Reads G) : Core.Red G.1 G.2 e5821 e5825 :=
  baseFull (.red_app e5817 e5824 e5689 (h2052 s) ⟨by decide, by decide⟩)

private theorem h2054 (s : Reads G) : Core.Red G.1 G.2 e5822 e5826 :=
  baseFull (.red_app e5821 e5825 e5462 (h2053 s) ⟨by decide, by decide⟩)

private theorem h2055 (s : Reads G) : Core.Red G.1 G.2 e5823 e5827 :=
  baseFull (.red_app e5699 e5716 e339 (h1798 s) ⟨by decide, by decide⟩)

private theorem h2062 (s : Reads G) : Core.Red G.1 G.2 e5827 e5830 :=
  baseFull (.red_beta e1 e5715 e339 e5830 (by exact plugCorrect [e339] rfl e5715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2063 (s : Reads G) : Core.Red G.1 G.2 e5823 e5830 :=
  baseFull (.red_trans e5823 e5827 e5830 (h2055 s) (h2062 s) ⟨by decide, by decide⟩)

private theorem h2064 (s : Reads G) : Core.Red G.1 G.2 e5824 e5831 :=
  baseFull (.red_app e5823 e5830 e5682 (h2063 s) ⟨by decide, by decide⟩)

private theorem h2068 (s : Reads G) : Core.Red G.1 G.2 e5831 e5833 :=
  baseFull (.red_beta e5704 e5829 e5682 e5833 (by exact plugCorrect [e5682] rfl e5829 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2069 (s : Reads G) : Core.Red G.1 G.2 e5824 e5833 :=
  baseFull (.red_trans e5824 e5831 e5833 (h2064 s) (h2068 s) ⟨by decide, by decide⟩)

private theorem h2070 (s : Reads G) : Core.Red G.1 G.2 e5825 e5834 :=
  baseFull (.red_app e5824 e5833 e5689 (h2069 s) ⟨by decide, by decide⟩)

private theorem h2073 (s : Reads G) : Core.Red G.1 G.2 e5834 e5835 :=
  baseFull (.red_beta e5706 e5832 e5689 e5835 (by exact plugCorrect [e5689] rfl e5832 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2080 (s : Reads G) : Core.Red G.1 G.2 e5835 e5838 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5664) (z := e5682) (s := e5729) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h2084 (s : Reads G) : Core.Red G.1 G.2 e5836 e5840 :=
  baseFull (.red_beta e5415 e5777 e5664 e5840 (by exact plugCorrect [e5664] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2085 (s : Reads G) : Core.Red G.1 G.2 e5837 e5841 :=
  baseFull (.red_app e5836 e5840 e5682 (h2084 s) ⟨by decide, by decide⟩)

private theorem h2087 (s : Reads G) : Core.Red G.1 G.2 e5841 e5842 :=
  baseFull (.red_beta e5704 e5839 e5682 e5842 (by exact plugCorrect [e5682] rfl e5839 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2088 (s : Reads G) : Core.Red G.1 G.2 e5837 e5842 :=
  baseFull (.red_trans e5837 e5841 e5842 (h2085 s) (h2087 s) ⟨by decide, by decide⟩)

private theorem h2089 (s : Reads G) : Core.Red G.1 G.2 e5838 e5843 :=
  baseFull (.red_app e5837 e5842 e5729 (h2088 s) ⟨by decide, by decide⟩)

private theorem h2091 (s : Reads G) : Core.Red G.1 G.2 e5843 e5682 :=
  baseFull (.red_beta e5738 e5682 e5729 e5682 (by exact plugCorrect [e5729] rfl e5682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2094 (s : Reads G) : Core.Red G.1 G.2 e5682 e5844 :=
  baseFull (.red_beta e1 e499 e4972 e5844 (by exact plugCorrect [e4972] rfl e499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2095 (s : Reads G) : Core.Red G.1 G.2 e5843 e5844 :=
  baseFull (.red_trans e5843 e5682 e5844 (h2091 s) (h2094 s) ⟨by decide, by decide⟩)

private theorem h2096 (s : Reads G) : Core.Red G.1 G.2 e5838 e5844 :=
  baseFull (.red_trans e5838 e5843 e5844 (h2089 s) (h2095 s) ⟨by decide, by decide⟩)

private theorem h2097 (s : Reads G) : Core.Red G.1 G.2 e5835 e5844 :=
  baseFull (.red_trans e5835 e5838 e5844 (h2080 s) (h2096 s) ⟨by decide, by decide⟩)

private theorem h2098 (s : Reads G) : Core.Red G.1 G.2 e5834 e5844 :=
  baseFull (.red_trans e5834 e5835 e5844 (h2073 s) (h2097 s) ⟨by decide, by decide⟩)

private theorem h2099 (s : Reads G) : Core.Red G.1 G.2 e5825 e5844 :=
  baseFull (.red_trans e5825 e5834 e5844 (h2070 s) (h2098 s) ⟨by decide, by decide⟩)

private theorem h2100 (s : Reads G) : Core.Red G.1 G.2 e5826 e5845 :=
  baseFull (.red_app e5825 e5844 e5462 (h2099 s) ⟨by decide, by decide⟩)

private theorem h2102 (s : Reads G) : Core.Red G.1 G.2 e5845 e4972 :=
  baseFull (.red_beta e498 e4972 e5462 e4972 (by exact plugCorrect [e5462] rfl e4972 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2103 (s : Reads G) : Core.Red G.1 G.2 e5826 e4972 :=
  baseFull (.red_trans e5826 e5845 e4972 (h2100 s) (h2102 s) ⟨by decide, by decide⟩)

private theorem h2106 (s : Reads G) : Core.DefEq G.1 G.2 e5826 e4972 true :=
  baseFull (.defeq_red e5826 e4972 e4972 true true false (h2103 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4972 [] (Spine.spine_head e4972 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2107 (s : Reads G) : Core.DefEq G.1 G.2 e5822 e4972 true :=
  baseFull (.defeq_red e5822 e5826 e4972 true true true (h2054 s) (fun _ => h2106 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2108 (s : Reads G) : Core.DefEq G.1 G.2 e5809 e4972 true :=
  baseFull (.defeq_red e5809 e5822 e4972 true true true (h2050 s) (fun _ => h2107 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2109 (s : Reads G) : Core.DefEq G.1 G.2 e5805 e4972 true :=
  baseFull (.defeq_red e5805 e5809 e4972 true true true (h2024 s) (fun _ => h2108 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2110 (s : Reads G) : Core.DefEq G.1 G.2 e5791 e4972 true :=
  baseFull (.defeq_red e5791 e5805 e4972 true true true (h2020 s) (fun _ => h2109 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2111 (s : Reads G) : Core.DefEq G.1 G.2 e5788 e4972 true :=
  baseFull (.defeq_red e5788 e5791 e4972 true true true (h1985 s) (fun _ => h2110 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2112 (s : Reads G) : Core.DefEq G.1 G.2 e5774 e4972 true :=
  baseFull (.defeq_red e5774 e5788 e4972 true true true (h1982 s) (fun _ => h2111 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2113 (s : Reads G) : Core.DefEq G.1 G.2 e5775 e4974 true :=
  baseFull (.defeq_app_ev e37 e5774 e37 e4972 e5775 e4974 true true (fun h => (h rfl).elim) (fun _ => h2112 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43]), (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h2114 (s : Reads G) : Core.DefEq G.1 G.2 e5703 e4974 true :=
  baseFull (.defeq_red e5703 e5775 e4974 true true true (h1947 s) (fun _ => h2113 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2115 (s : Reads G) : Core.DefEq G.1 G.2 e5691 e4974 true :=
  baseFull (.defeq_red e5691 e5703 e4974 true true true (h1770 s) (fun _ => h2114 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2116 (s : Reads G) : Core.DefEq G.1 G.2 e5642 e4974 true :=
  baseFull (.defeq_red e5642 e5691 e4974 true true true (h1754 s) (fun _ => h2115 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2117 (s : Reads G) : Core.DefEq G.1 G.2 e5626 e4974 true :=
  baseFull (.defeq_red e5626 e5642 e4974 true true true (h1651 s) (fun _ => h2116 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2118 (s : Reads G) : Core.DefEq G.1 G.2 e5610 e4974 true :=
  baseFull (.defeq_red e5610 e5626 e4974 true true true (h1628 s) (fun _ => h2117 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2119 (s : Reads G) : Core.DefEq G.1 G.2 e5607 e4974 true :=
  baseFull (.defeq_red e5607 e5610 e4974 true true true (h1590 s) (fun _ => h2118 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2120 (s : Reads G) : Core.DefEq G.1 G.2 e5449 e4974 true :=
  baseFull (.defeq_red e5449 e5607 e4974 true true true (h1585 s) (fun _ => h2119 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2121 (s : Reads G) : Core.DefEq G.1 G.2 e5431 e4974 true :=
  baseFull (.defeq_red e5431 e5449 e4974 true true true (h1249 s) (fun _ => h2120 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2122 (s : Reads G) : Core.DefEq G.1 G.2 e5414 e4974 true :=
  baseFull (.defeq_red e5414 e5431 e4974 true true true (h1207 s) (fun _ => h2121 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2123 (s : Reads G) : Core.DefEq G.1 G.2 e5408 e4974 true :=
  baseFull (.defeq_red e5408 e5414 e4974 true true true (h1178 s) (fun _ => h2122 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2124 (s : Reads G) : Core.DefEq G.1 G.2 e5406 e4974 false :=
  baseFull (.defeq_delta_nat 50 0 e518 e334 e5406 e4974 e4974 e4974 [e4972,e557] false false (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) rfl (by decide) (fun _ => relax (h2123 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h2125 (s : Reads G) : Core.DefEq G.1 G.2 e5404 e4974 false :=
  baseFull (.defeq_red e5404 e5406 e4974 false false true (h1158 s) (fun _ => h2124 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2126 (s : Reads G) : Core.DefEq G.1 G.2 e5399 e4974 false :=
  baseFull (.defeq_red e5399 e5404 e4974 false false true (h1148 s) (fun _ => h2125 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2127 (s : Reads G) : Core.DefEq G.1 G.2 e5393 e4974 false :=
  baseFull (.defeq_red e5393 e5399 e4974 false false true (h1138 s) (fun _ => h2126 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2128 (s : Reads G) : Core.DefEq G.1 G.2 e5353 e4974 false :=
  baseFull (.defeq_red e5353 e5393 e4974 false false true (h1130 s) (fun _ => h2127 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2129 (s : Reads G) : Core.DefEq G.1 G.2 e5341 e4974 false :=
  baseFull (.defeq_red e5341 e5353 e4974 false false true (h1055 s) (fun _ => h2128 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2130 (s : Reads G) : Core.DefEq G.1 G.2 e5262 e4974 false :=
  baseFull (.defeq_red e5262 e5341 e4974 false false true (h1031 s) (fun _ => h2129 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2131 (s : Reads G) : Core.DefEq G.1 G.2 e4974 e5262 false :=
  baseFull (.defeq_symm e4974 e5262 false false (h2130 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2913 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4964 true :=
  baseFull (.stuck_fvar e4964 e1 0 [] (by decide) (Spine.spine_head e4964 (fun _ _ h => nomatch h)))

private theorem h2914 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4967 false :=
  baseFull (.stuck_succ 2 e4964 e4964 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h2913 s))

private theorem h2915 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4967 e4964 :=
  baseFull (.nat_safe_stuck e37 e4964 (h2914 s) ⟨by decide, by decide⟩)

private theorem h3827 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4972 true :=
  baseFull (.stuck_fvar e4972 e1 1 [] (by decide) (Spine.spine_head e4972 (fun _ _ h => nomatch h)))

private theorem h3828 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4974 false :=
  baseFull (.stuck_succ 2 e4972 e4972 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3827 s))

private theorem h3829 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4974 e4972 :=
  baseFull (.nat_safe_stuck e37 e4972 (h3828 s) ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10129 (s : Reads G) : Core.Check G.1 G.2 e1313 e8810 :=
  baseFull (.check_const 397 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c68 (by lv) ⟨by decide, by decide⟩)

private theorem h11162 (s : Reads G) : Core.Check G.1 G.2 e339 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h13894 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e5887 false :=
  baseFull (.stuck_succ 2 e4974 e4974 false (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3828 s))

private theorem h13895 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5887 e4974 :=
  baseFull (.nat_safe_stuck e37 e4974 (h13894 s) ⟨by decide, by decide⟩)

private theorem h20383 (s : Reads G) : Core.Check G.1 G.2 e2218 e334 :=
  baseFull (.check_const 39 0 0 [] e334 e334 rfl s.c115 (by lv) ⟨by decide, by decide⟩)

private theorem h32638 (s : Reads G) : Core.Check G.1 G.2 e3063 e8811 :=
  baseFull (.check_app e1313 e1 e8810 e0 e8809 e0 e8811 (h10129 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35056 (s : Reads G) : Core.Check G.1 G.2 e2203 e36 :=
  baseFull (.check_const 37 0 0 [] e36 e36 rfl s.c118 (by lv) ⟨by decide, by decide⟩)

private theorem h35296 (s : Reads G) : Core.Red G.1 G.2 e2203 e2202 :=
  baseFull (.red_delta 37 0 0 [] e2202 e36 e2202 rfl s.plain118 s.elim118 s.v118 s.c118 (by lv) ⟨by decide, by decide⟩)

private theorem h35317 (s : Reads G) : Core.Red G.1 G.2 e2195 e18271 :=
  baseFull (.red_delta 36 1 0 [(Level.succ Level.zero)] e2194 e2186 e18271 rfl s.plain119 s.elim119 s.v119 s.c119 (by lv) ⟨by decide, by decide⟩)

private theorem h35318 (s : Reads G) : Core.Red G.1 G.2 e2196 e18272 :=
  baseFull (.red_app e2195 e18271 e1972 (h35317 s) ⟨by decide, by decide⟩)

private theorem h35337 (s : Reads G) : Core.Red G.1 G.2 e18272 e18285 :=
  baseFull (.red_beta e5415 e18270 e1972 e18285 (by exact plugCorrect [e1972] rfl e18270 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35375 (s : Reads G) : Core.Red G.1 G.2 e18279 e18301 :=
  baseFull (.red_app e1971 e5698 e18278 (h1765 s) ⟨by decide, by decide⟩)

private theorem h35406 (s : Reads G) : Core.Red G.1 G.2 e18301 e18317 :=
  baseFull (.red_beta e5415 e5697 e18278 e18317 (by exact plugCorrect [e18278] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35578 (s : Reads G) : Core.Red G.1 G.2 e18375 e18385 :=
  baseFull (.red_beta e5415 e5557 e18278 e18385 (by exact plugCorrect [e18278] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35579 (s : Reads G) : Core.Red G.1 G.2 e18376 e18386 :=
  baseFull (.red_app e18375 e18385 e18293 (h35578 s) ⟨by decide, by decide⟩)

private theorem h35592 (s : Reads G) : Core.Red G.1 G.2 e18386 e18391 :=
  baseFull (.red_beta e18305 e18384 e18293 e18391 (by exact plugCorrect [e18293] rfl e18384 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35593 (s : Reads G) : Core.Red G.1 G.2 e18376 e18391 :=
  baseFull (.red_trans e18376 e18386 e18391 (h35579 s) (h35592 s) ⟨by decide, by decide⟩)

private theorem h35594 (s : Reads G) : Core.Red G.1 G.2 e18377 e18392 :=
  baseFull (.red_app e18376 e18391 e18330 (h35593 s) ⟨by decide, by decide⟩)

private theorem h35605 (s : Reads G) : Core.Red G.1 G.2 e18392 e18396 :=
  baseFull (.red_beta e18338 e18390 e18330 e18396 (by exact plugCorrect [e18330] rfl e18390 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35606 (s : Reads G) : Core.Red G.1 G.2 e18377 e18396 :=
  baseFull (.red_trans e18377 e18392 e18396 (h35594 s) (h35605 s) ⟨by decide, by decide⟩)

private theorem h35607 (s : Reads G) : Core.Red G.1 G.2 e18378 e18397 :=
  baseFull (.red_app e18377 e18396 e4964 (h35606 s) ⟨by decide, by decide⟩)

private theorem h35613 (s : Reads G) : Core.Red G.1 G.2 e18397 e18400 :=
  baseFull (.red_beta e1 e18395 e4964 e18400 (by exact plugCorrect [e4964] rfl e18395 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35619 (s : Reads G) : Core.Red G.1 G.2 e18398 e18403 :=
  baseFull (.red_beta e1 e18329 e4964 e18403 (by exact plugCorrect [e4964] rfl e18329 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35620 (s : Reads G) : Core.Red G.1 G.2 e18400 e18404 :=
  baseFull (.red_app e18398 e18403 e18399 (h35619 s) ⟨by decide, by decide⟩)

private theorem h35622 (s : Reads G) : Core.Red G.1 G.2 e18404 e18402 :=
  baseFull (.red_beta e18401 e18402 e18399 e18402 (by exact plugCorrect [e18399] rfl e18402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35625 (s : Reads G) : Core.Red G.1 G.2 e18402 e18405 :=
  baseFull (.red_beta e1 e18298 e4964 e18405 (by exact plugCorrect [e4964] rfl e18298 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35626 (s : Reads G) : Core.Red G.1 G.2 e18405 e4964 :=
  baseFull (.red_beta e1 e5 e4964 e4964 (by exact plugCorrect [e4964] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h35627 (s : Reads G) : Core.Red G.1 G.2 e18402 e4964 :=
  baseFull (.red_trans e18402 e18405 e4964 (h35625 s) (h35626 s) ⟨by decide, by decide⟩)

private theorem h35628 (s : Reads G) : Core.Red G.1 G.2 e18404 e4964 :=
  baseFull (.red_trans e18404 e18402 e4964 (h35622 s) (h35627 s) ⟨by decide, by decide⟩)

private theorem h35629 (s : Reads G) : Core.Red G.1 G.2 e18400 e4964 :=
  baseFull (.red_trans e18400 e18404 e4964 (h35620 s) (h35628 s) ⟨by decide, by decide⟩)

private theorem h35630 (s : Reads G) : Core.Red G.1 G.2 e18397 e4964 :=
  baseFull (.red_trans e18397 e18400 e4964 (h35613 s) (h35629 s) ⟨by decide, by decide⟩)

private theorem h35631 (s : Reads G) : Core.Red G.1 G.2 e18378 e4964 :=
  baseFull (.red_trans e18378 e18397 e4964 (h35607 s) (h35630 s) ⟨by decide, by decide⟩)

private theorem h36342 (s : Reads G) : Core.Red G.1 G.2 e18670 e18697 :=
  baseFull (.red_app e1971 e5698 e18669 (h1765 s) ⟨by decide, by decide⟩)

private theorem h36374 (s : Reads G) : Core.Red G.1 G.2 e18697 e18714 :=
  baseFull (.red_beta e5415 e5697 e18669 e18714 (by exact plugCorrect [e18669] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36444 (s : Reads G) : Core.Red G.1 G.2 e18730 e18743 :=
  baseFull (.red_beta e5415 e5557 e18669 e18743 (by exact plugCorrect [e18669] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36558 (s : Reads G) : Core.Red G.1 G.2 e18784 e18796 :=
  baseFull (.red_app e18670 e18697 e339 (h36342 s) ⟨by decide, by decide⟩)

private theorem h36562 (s : Reads G) : Core.Red G.1 G.2 e18796 e18800 :=
  baseFull (.red_app e18697 e18714 e339 (h36374 s) ⟨by decide, by decide⟩)

private theorem h36569 (s : Reads G) : Core.Red G.1 G.2 e18800 e18803 :=
  baseFull (.red_beta e1 e18713 e339 e18803 (by exact plugCorrect [e339] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36570 (s : Reads G) : Core.Red G.1 G.2 e18796 e18803 :=
  baseFull (.red_trans e18796 e18800 e18803 (h36562 s) (h36569 s) ⟨by decide, by decide⟩)

private theorem h36591 (s : Reads G) : Core.Red G.1 G.2 e18809 e18813 :=
  baseFull (.red_beta e5415 e5777 e18669 e18813 (by exact plugCorrect [e18669] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h37345 (s : Reads G) : Core.Check G.1 G.2 e3414 e19045 :=
  baseFull (.check_const 3 1 0 [Level.zero] e349 e19045 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h37396 (s : Reads G) : Core.Red G.1 G.2 e3399 e19069 :=
  baseFull (.red_delta 110 3 0 [Level.zero,Level.zero,Level.zero] e2120 e2115 e19069 rfl s.plain108 s.elim108 s.v108 s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h37397 (s : Reads G) : Core.Red G.1 G.2 e3400 e19070 :=
  baseFull (.red_app e3399 e19069 e1 (h37396 s) ⟨by decide, by decide⟩)

private theorem h37398 (s : Reads G) : Core.Red G.1 G.2 e3401 e19071 :=
  baseFull (.red_app e3400 e19070 e1 (h37397 s) ⟨by decide, by decide⟩)

private theorem h37399 (s : Reads G) : Core.Red G.1 G.2 e3402 e19072 :=
  baseFull (.red_app e3401 e19071 e1 (h37398 s) ⟨by decide, by decide⟩)

private theorem h37400 (s : Reads G) : Core.Red G.1 G.2 e3407 e19073 :=
  baseFull (.red_app e3402 e19072 e3406 (h37399 s) ⟨by decide, by decide⟩)

private theorem h37401 (s : Reads G) : Core.Red G.1 G.2 e18990 e19074 :=
  baseFull (.red_app e3407 e19073 e4964 (h37400 s) ⟨by decide, by decide⟩)

private theorem h37402 (s : Reads G) : Core.Red G.1 G.2 e19027 e19075 :=
  baseFull (.red_app e18990 e19074 e339 (h37401 s) ⟨by decide, by decide⟩)

private theorem h37407 (s : Reads G) : Core.Red G.1 G.2 e19070 e19078 :=
  baseFull (.red_beta e0 e19068 e1 e19078 (by exact plugCorrect [e1] rfl e19068 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37408 (s : Reads G) : Core.Red G.1 G.2 e19071 e19079 :=
  baseFull (.red_app e19070 e19078 e1 (h37407 s) ⟨by decide, by decide⟩)

private theorem h37412 (s : Reads G) : Core.Red G.1 G.2 e19079 e19081 :=
  baseFull (.red_beta e0 e19077 e1 e19081 (by exact plugCorrect [e1] rfl e19077 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37413 (s : Reads G) : Core.Red G.1 G.2 e19071 e19081 :=
  baseFull (.red_trans e19071 e19079 e19081 (h37408 s) (h37412 s) ⟨by decide, by decide⟩)

private theorem h37414 (s : Reads G) : Core.Red G.1 G.2 e19072 e19082 :=
  baseFull (.red_app e19071 e19081 e1 (h37413 s) ⟨by decide, by decide⟩)

private theorem h37417 (s : Reads G) : Core.Red G.1 G.2 e19082 e19083 :=
  baseFull (.red_beta e5281 e19080 e1 e19083 (by exact plugCorrect [e1] rfl e19080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37418 (s : Reads G) : Core.Red G.1 G.2 e19072 e19083 :=
  baseFull (.red_trans e19072 e19082 e19083 (h37414 s) (h37417 s) ⟨by decide, by decide⟩)

private theorem h37419 (s : Reads G) : Core.Red G.1 G.2 e19073 e19084 :=
  baseFull (.red_app e19072 e19083 e3406 (h37418 s) ⟨by decide, by decide⟩)

private theorem h37423 (s : Reads G) : Core.Red G.1 G.2 e19084 e19085 :=
  baseFull (.red_beta e19016 e2116 e3406 e19085 (by exact plugCorrect [e3406] rfl e2116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37424 (s : Reads G) : Core.Red G.1 G.2 e19073 e19085 :=
  baseFull (.red_trans e19073 e19084 e19085 (h37419 s) (h37423 s) ⟨by decide, by decide⟩)

private theorem h37425 (s : Reads G) : Core.Red G.1 G.2 e19074 e19086 :=
  baseFull (.red_app e19073 e19085 e4964 (h37424 s) ⟨by decide, by decide⟩)

private theorem h37426 (s : Reads G) : Core.Red G.1 G.2 e19075 e19087 :=
  baseFull (.red_app e19074 e19086 e339 (h37425 s) ⟨by decide, by decide⟩)

private theorem h37441 (s : Reads G) : Core.Red G.1 G.2 e3403 e19101 :=
  baseFull (.red_delta 111 1 0 [Level.zero] e2163 e2149 e19101 rfl s.plain113 s.elim113 s.v113 s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h37442 (s : Reads G) : Core.Red G.1 G.2 e3404 e19102 :=
  baseFull (.red_app e3403 e19101 e1 (h37441 s) ⟨by decide, by decide⟩)

private theorem h37443 (s : Reads G) : Core.Red G.1 G.2 e3406 e19103 :=
  baseFull (.red_app e3404 e19102 e3405 (h37442 s) ⟨by decide, by decide⟩)

private theorem h37457 (s : Reads G) : Core.Red G.1 G.2 e19102 e19114 :=
  baseFull (.red_beta e0 e19100 e1 e19114 (by exact plugCorrect [e1] rfl e19100 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37458 (s : Reads G) : Core.Red G.1 G.2 e19103 e19115 :=
  baseFull (.red_app e19102 e19114 e3405 (h37457 s) ⟨by decide, by decide⟩)

private theorem h37473 (s : Reads G) : Core.Red G.1 G.2 e19115 e19121 :=
  baseFull (.red_beta e2165 e19113 e3405 e19121 (by exact plugCorrect [e3405] rfl e19113 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37474 (s : Reads G) : Core.Red G.1 G.2 e19103 e19121 :=
  baseFull (.red_trans e19103 e19115 e19121 (h37458 s) (h37473 s) ⟨by decide, by decide⟩)

private theorem h37475 (s : Reads G) : Core.Red G.1 G.2 e3406 e19121 :=
  baseFull (.red_trans e3406 e19103 e19121 (h37443 s) (h37474 s) ⟨by decide, by decide⟩)

private theorem h37482 (s : Reads G) : Core.Red G.1 G.2 e19085 e19120 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 107 0 e3406 e19121 e19120 (.inr (h37475 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨108,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e19120],s.hsub.fields,by decide,s.hsub.parent,IotaWitness.spine 108 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e19120],getOfLookup rfl,⟨rfl,⟨0,s.hsub.data⟩,rfl,s.hsub.universes.symm⟩⟩

private theorem h37483 (s : Reads G) : Core.Red G.1 G.2 e19086 e19122 :=
  baseFull (.red_app e19085 e19120 e4964 (h37482 s) ⟨by decide, by decide⟩)

private theorem h37488 (s : Reads G) : Core.Red G.1 G.2 e19122 e19125 :=
  baseFull (.red_beta e1 e19119 e4964 e19125 (by exact plugCorrect [e4964] rfl e19119 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37489 (s : Reads G) : Core.Red G.1 G.2 e19086 e19125 :=
  baseFull (.red_trans e19086 e19122 e19125 (h37483 s) (h37488 s) ⟨by decide, by decide⟩)

private theorem h37490 (s : Reads G) : Core.Red G.1 G.2 e19087 e19126 :=
  baseFull (.red_app e19086 e19125 e339 (h37489 s) ⟨by decide, by decide⟩)

private theorem h37493 (s : Reads G) : Core.Red G.1 G.2 e19126 e19127 :=
  baseFull (.red_beta e1 e19124 e339 e19127 (by exact plugCorrect [e339] rfl e19124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37494 (s : Reads G) : Core.Red G.1 G.2 e19087 e19127 :=
  baseFull (.red_trans e19087 e19126 e19127 (h37490 s) (h37493 s) ⟨by decide, by decide⟩)

private theorem h37498 (s : Reads G) : Core.Red G.1 G.2 e19092 e19129 :=
  baseFull (.red_delta 105 1 0 [Level.zero] e2143 e2140 e19129 rfl s.plain112 s.elim112 s.v112 s.c112 (by lv) ⟨by decide, by decide⟩)

private theorem h37499 (s : Reads G) : Core.Red G.1 G.2 e19107 e19130 :=
  baseFull (.red_app e19092 e19129 e1 (h37498 s) ⟨by decide, by decide⟩)

private theorem h37500 (s : Reads G) : Core.Red G.1 G.2 e19116 e19131 :=
  baseFull (.red_app e19107 e19130 e3405 (h37499 s) ⟨by decide, by decide⟩)

private theorem h37501 (s : Reads G) : Core.Red G.1 G.2 e19123 e19132 :=
  baseFull (.red_app e19116 e19131 e4964 (h37500 s) ⟨by decide, by decide⟩)

private theorem h37502 (s : Reads G) : Core.Red G.1 G.2 e19127 e19133 :=
  baseFull (.red_app e19123 e19132 e339 (h37501 s) ⟨by decide, by decide⟩)

private theorem h37505 (s : Reads G) : Core.Red G.1 G.2 e19130 e19134 :=
  baseFull (.red_beta e0 e19128 e1 e19134 (by exact plugCorrect [e1] rfl e19128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37506 (s : Reads G) : Core.Red G.1 G.2 e19131 e19135 :=
  baseFull (.red_app e19130 e19134 e3405 (h37505 s) ⟨by decide, by decide⟩)

private theorem h37509 (s : Reads G) : Core.Red G.1 G.2 e19135 e19136 :=
  baseFull (.red_beta e2165 e2141 e3405 e19136 (by exact plugCorrect [e3405] rfl e2141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37510 (s : Reads G) : Core.Red G.1 G.2 e19131 e19136 :=
  baseFull (.red_trans e19131 e19135 e19136 (h37506 s) (h37509 s) ⟨by decide, by decide⟩)

private theorem h37511 (s : Reads G) : Core.Red G.1 G.2 e19132 e19137 :=
  baseFull (.red_app e19131 e19136 e4964 (h37510 s) ⟨by decide, by decide⟩)

private theorem h37512 (s : Reads G) : Core.Red G.1 G.2 e19133 e19138 :=
  baseFull (.red_app e19132 e19137 e339 (h37511 s) ⟨by decide, by decide⟩)

private theorem h37514 (s : Reads G) : Core.Red G.1 G.2 e3405 e2219 :=
  baseFull (.red_delta 106 0 0 [] e2219 e2165 e2219 rfl s.plain114 s.elim114 s.v114 s.c114 (by lv) ⟨by decide, by decide⟩)

private theorem h37519 (s : Reads G) : Core.Red G.1 G.2 e19136 e2218 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 102 0 e3405 e2219 e2218 (.inr (h37514 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨103,1,1,0,0,[Level.zero],[e1,e2218],s.sub.fields,by decide,s.sub.parent,IotaWitness.spine 103 [Level.zero] [e1,e2218],getOfLookup rfl,⟨rfl,⟨0,s.sub.data⟩,rfl,s.sub.universes.symm⟩⟩

private theorem h37520 (s : Reads G) : Core.Red G.1 G.2 e19137 e19032 :=
  baseFull (.red_app e19136 e2218 e4964 (h37519 s) ⟨by decide, by decide⟩)

private theorem h37521 (s : Reads G) : Core.Red G.1 G.2 e19138 e19139 :=
  baseFull (.red_app e19137 e19032 e339 (h37520 s) ⟨by decide, by decide⟩)

private theorem h37532 (s : Reads G) : Core.Red G.1 G.2 e19140 e19143 :=
  baseFull (.red_beta e1 e2216 e4964 e19143 (by exact plugCorrect [e4964] rfl e2216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37533 (s : Reads G) : Core.Red G.1 G.2 e19141 e19144 :=
  baseFull (.red_app e19140 e19143 e339 (h37532 s) ⟨by decide, by decide⟩)

private theorem h37539 (s : Reads G) : Core.Red G.1 G.2 e19144 e19147 :=
  baseFull (.red_beta e1 e19142 e339 e19147 (by exact plugCorrect [e339] rfl e19142 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37540 (s : Reads G) : Core.Red G.1 G.2 e19141 e19147 :=
  baseFull (.red_trans e19141 e19144 e19147 (h37533 s) (h37539 s) ⟨by decide, by decide⟩)

private theorem h37541 (s : Reads G) : Core.Red G.1 G.2 e19145 e19148 :=
  baseFull (.red_app e435 e5428 e339 (h1204 s) ⟨by decide, by decide⟩)

private theorem h37542 (s : Reads G) : Core.Red G.1 G.2 e19146 e19149 :=
  baseFull (.red_app e19145 e19148 e2213 (h37541 s) ⟨by decide, by decide⟩)

private theorem h37543 (s : Reads G) : Core.Red G.1 G.2 e19147 e19150 :=
  baseFull (.red_app e19146 e19149 e4964 (h37542 s) ⟨by decide, by decide⟩)

private theorem h37544 (s : Reads G) : Core.Red G.1 G.2 e19148 e19151 :=
  baseFull (.red_app e5428 e5440 e339 (h1229 s) ⟨by decide, by decide⟩)

private theorem h37551 (s : Reads G) : Core.Red G.1 G.2 e19151 e19155 :=
  baseFull (.red_beta e1 e5439 e339 e19155 (by exact plugCorrect [e339] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37552 (s : Reads G) : Core.Red G.1 G.2 e19148 e19155 :=
  baseFull (.red_trans e19148 e19151 e19155 (h37544 s) (h37551 s) ⟨by decide, by decide⟩)

private theorem h37553 (s : Reads G) : Core.Red G.1 G.2 e19149 e19156 :=
  baseFull (.red_app e19148 e19155 e2213 (h37552 s) ⟨by decide, by decide⟩)

private theorem h37559 (s : Reads G) : Core.Red G.1 G.2 e19156 e19158 :=
  baseFull (.red_beta e5434 e19154 e2213 e19158 (by exact plugCorrect [e2213] rfl e19154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37560 (s : Reads G) : Core.Red G.1 G.2 e19149 e19158 :=
  baseFull (.red_trans e19149 e19156 e19158 (h37553 s) (h37559 s) ⟨by decide, by decide⟩)

private theorem h37561 (s : Reads G) : Core.Red G.1 G.2 e19150 e19159 :=
  baseFull (.red_app e19149 e19158 e4964 (h37560 s) ⟨by decide, by decide⟩)

private theorem h37562 (s : Reads G) : Core.Red G.1 G.2 e19152 e19160 :=
  baseFull (.red_app e5435 e5482 e339 (h1295 s) ⟨by decide, by decide⟩)

private theorem h37563 (s : Reads G) : Core.Red G.1 G.2 e19157 e19161 :=
  baseFull (.red_app e19152 e19160 e2213 (h37562 s) ⟨by decide, by decide⟩)

private theorem h37564 (s : Reads G) : Core.Red G.1 G.2 e19160 e19162 :=
  baseFull (.red_app e5482 e5509 e339 (h1345 s) ⟨by decide, by decide⟩)

private theorem h37568 (s : Reads G) : Core.Red G.1 G.2 e19162 e19164 :=
  baseFull (.red_beta e1 e5508 e339 e19164 (by exact plugCorrect [e339] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37569 (s : Reads G) : Core.Red G.1 G.2 e19160 e19164 :=
  baseFull (.red_trans e19160 e19162 e19164 (h37564 s) (h37568 s) ⟨by decide, by decide⟩)

private theorem h37570 (s : Reads G) : Core.Red G.1 G.2 e19161 e19165 :=
  baseFull (.red_app e19160 e19164 e2213 (h37569 s) ⟨by decide, by decide⟩)

private theorem h37594 (s : Reads G) : Core.Red G.1 G.2 e19165 e19178 :=
  baseFull (.red_beta e5434 e19163 e2213 e19178 (by exact plugCorrect [e2213] rfl e19163 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37603 (s : Reads G) : Core.Red G.1 G.2 e19178 e19180 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h37604 (s : Reads G) : Core.Red G.1 G.2 e19179 e19181 :=
  baseFull (.red_app e5780 e5784 e19169 (h1964 s) ⟨by decide, by decide⟩)

private theorem h37609 (s : Reads G) : Core.Red G.1 G.2 e19181 e19182 :=
  baseFull (.red_beta e5564 e5783 e19169 e19182 (by exact plugCorrect [e19169] rfl e5783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37610 (s : Reads G) : Core.Red G.1 G.2 e19179 e19182 :=
  baseFull (.red_trans e19179 e19181 e19182 (h37604 s) (h37609 s) ⟨by decide, by decide⟩)

private theorem h37611 (s : Reads G) : Core.Red G.1 G.2 e19180 e19183 :=
  baseFull (.red_app e19179 e19182 e19176 (h37610 s) ⟨by decide, by decide⟩)

private theorem h37613 (s : Reads G) : Core.Red G.1 G.2 e19183 e19169 :=
  baseFull (.red_beta e5568 e19169 e19176 e19169 (by exact plugCorrect [e19176] rfl e19169 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37614 (s : Reads G) : Core.Red G.1 G.2 e19180 e19169 :=
  baseFull (.red_trans e19180 e19183 e19169 (h37611 s) (h37613 s) ⟨by decide, by decide⟩)

private theorem h37615 (s : Reads G) : Core.Red G.1 G.2 e19178 e19169 :=
  baseFull (.red_trans e19178 e19180 e19169 (h37603 s) (h37614 s) ⟨by decide, by decide⟩)

private theorem h37616 (s : Reads G) : Core.Red G.1 G.2 e19165 e19169 :=
  baseFull (.red_trans e19165 e19178 e19169 (h37594 s) (h37615 s) ⟨by decide, by decide⟩)

private theorem h37617 (s : Reads G) : Core.Red G.1 G.2 e19161 e19169 :=
  baseFull (.red_trans e19161 e19165 e19169 (h37570 s) (h37616 s) ⟨by decide, by decide⟩)

private theorem h37618 (s : Reads G) : Core.Red G.1 G.2 e19157 e19169 :=
  baseFull (.red_trans e19157 e19161 e19169 (h37563 s) (h37617 s) ⟨by decide, by decide⟩)

private theorem h37623 (s : Reads G) : Core.Red G.1 G.2 e19158 e19167 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19157 e19169 e19167 (.inr (h37618 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e19167,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e19167,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h37624 (s : Reads G) : Core.Red G.1 G.2 e19159 e19184 :=
  baseFull (.red_app e19158 e19167 e4964 (h37623 s) ⟨by decide, by decide⟩)

private theorem h37626 (s : Reads G) : Core.Red G.1 G.2 e2213 e2212 :=
  baseFull (.red_delta 38 0 0 [] e2212 e441 e2212 rfl s.plain116 s.elim116 s.v116 s.c116 (by lv) ⟨by decide, by decide⟩)

private theorem h37627 (s : Reads G) : Core.Red G.1 G.2 e19166 e19185 :=
  baseFull (.red_app e2213 e2212 e339 (h37626 s) ⟨by decide, by decide⟩)

private theorem h37628 (s : Reads G) : Core.Red G.1 G.2 e19167 e19186 :=
  baseFull (.red_app e19166 e19185 e5462 (h37627 s) ⟨by decide, by decide⟩)

private theorem h37629 (s : Reads G) : Core.Red G.1 G.2 e19184 e19187 :=
  baseFull (.red_app e19167 e19186 e4964 (h37628 s) ⟨by decide, by decide⟩)

private theorem h37639 (s : Reads G) : Core.Red G.1 G.2 e19185 e19193 :=
  baseFull (.red_beta e1 e2211 e339 e19193 (by exact plugCorrect [e339] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37640 (s : Reads G) : Core.Red G.1 G.2 e19186 e19194 :=
  baseFull (.red_app e19185 e19193 e5462 (h37639 s) ⟨by decide, by decide⟩)

private theorem h37644 (s : Reads G) : Core.Red G.1 G.2 e19194 e19196 :=
  baseFull (.red_beta e498 e19192 e5462 e19196 (by exact plugCorrect [e5462] rfl e19192 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37645 (s : Reads G) : Core.Red G.1 G.2 e19186 e19196 :=
  baseFull (.red_trans e19186 e19194 e19196 (h37640 s) (h37644 s) ⟨by decide, by decide⟩)

private theorem h37646 (s : Reads G) : Core.Red G.1 G.2 e19187 e19197 :=
  baseFull (.red_app e19186 e19196 e4964 (h37645 s) ⟨by decide, by decide⟩)

private theorem h37655 (s : Reads G) : Core.Red G.1 G.2 e19197 e19202 :=
  baseFull (.red_beta e1 e19195 e4964 e19202 (by exact plugCorrect [e4964] rfl e19195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37656 (s : Reads G) : Core.Red G.1 G.2 e19187 e19202 :=
  baseFull (.red_trans e19187 e19197 e19202 (h37646 s) (h37655 s) ⟨by decide, by decide⟩)

private theorem h37662 (s : Reads G) : Core.Red G.1 G.2 e2178 e19206 :=
  baseFull (.red_delta 40 1 0 [(Level.succ Level.zero)] e2177 e2173 e19206 rfl s.plain117 s.elim117 s.v117 s.c117 (by lv) ⟨by decide, by decide⟩)

private theorem h37663 (s : Reads G) : Core.Red G.1 G.2 e2179 e19207 :=
  baseFull (.red_app e2178 e19206 e494 (h37662 s) ⟨by decide, by decide⟩)

private theorem h37664 (s : Reads G) : Core.Red G.1 G.2 e19198 e19208 :=
  baseFull (.red_app e2179 e19207 e4964 (h37663 s) ⟨by decide, by decide⟩)

private theorem h37665 (s : Reads G) : Core.Red G.1 G.2 e19199 e19209 :=
  baseFull (.red_app e19198 e19208 e339 (h37664 s) ⟨by decide, by decide⟩)

private theorem h37666 (s : Reads G) : Core.Red G.1 G.2 e19200 e19210 :=
  baseFull (.red_app e19199 e19209 e2184 (h37665 s) ⟨by decide, by decide⟩)

private theorem h37667 (s : Reads G) : Core.Red G.1 G.2 e19201 e19211 :=
  baseFull (.red_app e19200 e19210 e2207 (h37666 s) ⟨by decide, by decide⟩)

private theorem h37668 (s : Reads G) : Core.Red G.1 G.2 e19202 e19212 :=
  baseFull (.red_app e19201 e19211 e5462 (h37667 s) ⟨by decide, by decide⟩)

private theorem h37675 (s : Reads G) : Core.Red G.1 G.2 e19207 e19217 :=
  baseFull (.red_beta e5627 e19205 e494 e19217 (by exact plugCorrect [e494] rfl e19205 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37676 (s : Reads G) : Core.Red G.1 G.2 e19208 e19218 :=
  baseFull (.red_app e19207 e19217 e4964 (h37675 s) ⟨by decide, by decide⟩)

private theorem h37680 (s : Reads G) : Core.Red G.1 G.2 e19218 e19220 :=
  baseFull (.red_beta e1 e19216 e4964 e19220 (by exact plugCorrect [e4964] rfl e19216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37681 (s : Reads G) : Core.Red G.1 G.2 e19208 e19220 :=
  baseFull (.red_trans e19208 e19218 e19220 (h37676 s) (h37680 s) ⟨by decide, by decide⟩)

private theorem h37682 (s : Reads G) : Core.Red G.1 G.2 e19209 e19221 :=
  baseFull (.red_app e19208 e19220 e339 (h37681 s) ⟨by decide, by decide⟩)

private theorem h37685 (s : Reads G) : Core.Red G.1 G.2 e19221 e19222 :=
  baseFull (.red_beta e1 e19219 e339 e19222 (by exact plugCorrect [e339] rfl e19219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37686 (s : Reads G) : Core.Red G.1 G.2 e19209 e19222 :=
  baseFull (.red_trans e19209 e19221 e19222 (h37682 s) (h37685 s) ⟨by decide, by decide⟩)

private theorem h37687 (s : Reads G) : Core.Red G.1 G.2 e19210 e19223 :=
  baseFull (.red_app e19209 e19222 e2184 (h37686 s) ⟨by decide, by decide⟩)

private theorem h37698 (s : Reads G) : Core.Red G.1 G.2 e19223 e19227 :=
  baseFull (.red_beta e19214 e18787 e2184 e19227 (by exact plugCorrect [e2184] rfl e18787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37699 (s : Reads G) : Core.Red G.1 G.2 e19210 e19227 :=
  baseFull (.red_trans e19210 e19223 e19227 (h37687 s) (h37698 s) ⟨by decide, by decide⟩)

private theorem h37700 (s : Reads G) : Core.Red G.1 G.2 e19211 e19228 :=
  baseFull (.red_app e19210 e19227 e2207 (h37699 s) ⟨by decide, by decide⟩)

private theorem h37711 (s : Reads G) : Core.Red G.1 G.2 e19228 e19232 :=
  baseFull (.red_beta e5649 e19226 e2207 e19232 (by exact plugCorrect [e2207] rfl e19226 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37712 (s : Reads G) : Core.Red G.1 G.2 e19211 e19232 :=
  baseFull (.red_trans e19211 e19228 e19232 (h37700 s) (h37711 s) ⟨by decide, by decide⟩)

private theorem h37713 (s : Reads G) : Core.Red G.1 G.2 e19212 e19233 :=
  baseFull (.red_app e19211 e19232 e5462 (h37712 s) ⟨by decide, by decide⟩)

private theorem h37714 (s : Reads G) : Core.Red G.1 G.2 e19225 e19234 :=
  baseFull (.red_app e18784 e18796 e19224 (h36558 s) ⟨by decide, by decide⟩)

private theorem h37715 (s : Reads G) : Core.Red G.1 G.2 e19232 e19235 :=
  baseFull (.red_app e19225 e19234 e19231 (h37714 s) ⟨by decide, by decide⟩)

private theorem h37716 (s : Reads G) : Core.Red G.1 G.2 e19233 e19236 :=
  baseFull (.red_app e19232 e19235 e5462 (h37715 s) ⟨by decide, by decide⟩)

private theorem h37717 (s : Reads G) : Core.Red G.1 G.2 e19234 e19237 :=
  baseFull (.red_app e18796 e18803 e19224 (h36570 s) ⟨by decide, by decide⟩)

private theorem h37728 (s : Reads G) : Core.Red G.1 G.2 e19237 e19241 :=
  baseFull (.red_beta e18702 e18802 e19224 e19241 (by exact plugCorrect [e19224] rfl e18802 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37729 (s : Reads G) : Core.Red G.1 G.2 e19234 e19241 :=
  baseFull (.red_trans e19234 e19237 e19241 (h37717 s) (h37728 s) ⟨by decide, by decide⟩)

private theorem h37730 (s : Reads G) : Core.Red G.1 G.2 e19235 e19242 :=
  baseFull (.red_app e19234 e19241 e19231 (h37729 s) ⟨by decide, by decide⟩)

private theorem h37743 (s : Reads G) : Core.Red G.1 G.2 e19242 e19247 :=
  baseFull (.red_beta e18704 e19240 e19231 e19247 (by exact plugCorrect [e19231] rfl e19240 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37752 (s : Reads G) : Core.Red G.1 G.2 e19247 e19249 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e18669) (z := e19224) (s := e19245) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h37753 (s : Reads G) : Core.Red G.1 G.2 e19248 e19250 :=
  baseFull (.red_app e18809 e18813 e19224 (h36591 s) ⟨by decide, by decide⟩)

private theorem h37756 (s : Reads G) : Core.Red G.1 G.2 e19250 e19251 :=
  baseFull (.red_beta e18702 e18812 e19224 e19251 (by exact plugCorrect [e19224] rfl e18812 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37757 (s : Reads G) : Core.Red G.1 G.2 e19248 e19251 :=
  baseFull (.red_trans e19248 e19250 e19251 (h37753 s) (h37756 s) ⟨by decide, by decide⟩)

private theorem h37758 (s : Reads G) : Core.Red G.1 G.2 e19249 e19252 :=
  baseFull (.red_app e19248 e19251 e19245 (h37757 s) ⟨by decide, by decide⟩)

private theorem h37760 (s : Reads G) : Core.Red G.1 G.2 e19252 e19224 :=
  baseFull (.red_beta e18736 e19224 e19245 e19224 (by exact plugCorrect [e19245] rfl e19224 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37763 (s : Reads G) : Core.Red G.1 G.2 e19224 e19253 :=
  baseFull (.red_beta e1 e2183 e4964 e19253 (by exact plugCorrect [e4964] rfl e2183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37764 (s : Reads G) : Core.Red G.1 G.2 e19252 e19253 :=
  baseFull (.red_trans e19252 e19224 e19253 (h37760 s) (h37763 s) ⟨by decide, by decide⟩)

private theorem h37765 (s : Reads G) : Core.Red G.1 G.2 e19249 e19253 :=
  baseFull (.red_trans e19249 e19252 e19253 (h37758 s) (h37764 s) ⟨by decide, by decide⟩)

private theorem h37766 (s : Reads G) : Core.Red G.1 G.2 e19247 e19253 :=
  baseFull (.red_trans e19247 e19249 e19253 (h37752 s) (h37765 s) ⟨by decide, by decide⟩)

private theorem h37767 (s : Reads G) : Core.Red G.1 G.2 e19242 e19253 :=
  baseFull (.red_trans e19242 e19247 e19253 (h37743 s) (h37766 s) ⟨by decide, by decide⟩)

private theorem h37768 (s : Reads G) : Core.Red G.1 G.2 e19235 e19253 :=
  baseFull (.red_trans e19235 e19242 e19253 (h37730 s) (h37767 s) ⟨by decide, by decide⟩)

private theorem h37769 (s : Reads G) : Core.Red G.1 G.2 e19236 e19254 :=
  baseFull (.red_app e19235 e19253 e5462 (h37768 s) ⟨by decide, by decide⟩)

private theorem h37770 (s : Reads G) : Core.Red G.1 G.2 e19254 e4964 :=
  baseFull (.red_beta e2182 e4964 e5462 e4964 (by exact plugCorrect [e5462] rfl e4964 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37771 (s : Reads G) : Core.Red G.1 G.2 e19236 e4964 :=
  baseFull (.red_trans e19236 e19254 e4964 (h37769 s) (h37770 s) ⟨by decide, by decide⟩)

private theorem h37782 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e4964 2 :=
  baseFull (.normal_shape e4964 2 (.inr rfl) (.shape_other _ e4964 [] (Spine.spine_head e4964 (fun _ _ h => nomatch h)) (by trivial)))

private theorem h37846 (s : Reads G) : Core.Check G.1 G.2 e19032 e36 :=
  baseFull (.check_app e2218 e4964 e334 e1 e36 e1 e36 (h20383 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37847 (s : Reads G) : Core.Check G.1 G.2 e19257 e1 :=
  baseFull (.check_app e19032 e4972 e36 e1 e1 e1 e1 (h37846 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37892 (s : Reads G) : Core.Red G.1 G.2 e19255 e19298 :=
  baseFull (.red_app e18990 e19074 e4974 (h37401 s) ⟨by decide, by decide⟩)

private theorem h37893 (s : Reads G) : Core.Red G.1 G.2 e19298 e19299 :=
  baseFull (.red_app e19074 e19086 e4974 (h37425 s) ⟨by decide, by decide⟩)

private theorem h37894 (s : Reads G) : Core.Red G.1 G.2 e19299 e19300 :=
  baseFull (.red_app e19086 e19125 e4974 (h37489 s) ⟨by decide, by decide⟩)

private theorem h37897 (s : Reads G) : Core.Red G.1 G.2 e19300 e19301 :=
  baseFull (.red_beta e1 e19124 e4974 e19301 (by exact plugCorrect [e4974] rfl e19124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37898 (s : Reads G) : Core.Red G.1 G.2 e19299 e19301 :=
  baseFull (.red_trans e19299 e19300 e19301 (h37894 s) (h37897 s) ⟨by decide, by decide⟩)

private theorem h37899 (s : Reads G) : Core.Red G.1 G.2 e19301 e19302 :=
  baseFull (.red_app e19123 e19132 e4974 (h37501 s) ⟨by decide, by decide⟩)

private theorem h37900 (s : Reads G) : Core.Red G.1 G.2 e19302 e19303 :=
  baseFull (.red_app e19132 e19137 e4974 (h37511 s) ⟨by decide, by decide⟩)

private theorem h37901 (s : Reads G) : Core.Red G.1 G.2 e19303 e19304 :=
  baseFull (.red_app e19137 e19032 e4974 (h37520 s) ⟨by decide, by decide⟩)

private theorem h37904 (s : Reads G) : Core.Red G.1 G.2 e19305 e19306 :=
  baseFull (.red_app e19140 e19143 e4974 (h37532 s) ⟨by decide, by decide⟩)

private theorem h37911 (s : Reads G) : Core.Red G.1 G.2 e19306 e19309 :=
  baseFull (.red_beta e1 e19142 e4974 e19309 (by exact plugCorrect [e4974] rfl e19142 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37912 (s : Reads G) : Core.Red G.1 G.2 e19305 e19309 :=
  baseFull (.red_trans e19305 e19306 e19309 (h37904 s) (h37911 s) ⟨by decide, by decide⟩)

private theorem h37913 (s : Reads G) : Core.Red G.1 G.2 e19307 e19310 :=
  baseFull (.red_app e435 e5428 e4974 (h1204 s) ⟨by decide, by decide⟩)

private theorem h37914 (s : Reads G) : Core.Red G.1 G.2 e19308 e19311 :=
  baseFull (.red_app e19307 e19310 e2213 (h37913 s) ⟨by decide, by decide⟩)

private theorem h37915 (s : Reads G) : Core.Red G.1 G.2 e19309 e19312 :=
  baseFull (.red_app e19308 e19311 e4964 (h37914 s) ⟨by decide, by decide⟩)

private theorem h37916 (s : Reads G) : Core.Red G.1 G.2 e19310 e19313 :=
  baseFull (.red_app e5428 e5440 e4974 (h1229 s) ⟨by decide, by decide⟩)

private theorem h37923 (s : Reads G) : Core.Red G.1 G.2 e19313 e19317 :=
  baseFull (.red_beta e1 e5439 e4974 e19317 (by exact plugCorrect [e4974] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37924 (s : Reads G) : Core.Red G.1 G.2 e19310 e19317 :=
  baseFull (.red_trans e19310 e19313 e19317 (h37916 s) (h37923 s) ⟨by decide, by decide⟩)

private theorem h37925 (s : Reads G) : Core.Red G.1 G.2 e19311 e19318 :=
  baseFull (.red_app e19310 e19317 e2213 (h37924 s) ⟨by decide, by decide⟩)

private theorem h37929 (s : Reads G) : Core.Red G.1 G.2 e19318 e19320 :=
  baseFull (.red_beta e5434 e19316 e2213 e19320 (by exact plugCorrect [e2213] rfl e19316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37930 (s : Reads G) : Core.Red G.1 G.2 e19311 e19320 :=
  baseFull (.red_trans e19311 e19318 e19320 (h37925 s) (h37929 s) ⟨by decide, by decide⟩)

private theorem h37931 (s : Reads G) : Core.Red G.1 G.2 e19312 e19321 :=
  baseFull (.red_app e19311 e19320 e4964 (h37930 s) ⟨by decide, by decide⟩)

private theorem h37932 (s : Reads G) : Core.Red G.1 G.2 e19314 e19322 :=
  baseFull (.red_app e5435 e5482 e4974 (h1295 s) ⟨by decide, by decide⟩)

private theorem h37933 (s : Reads G) : Core.Red G.1 G.2 e19319 e19323 :=
  baseFull (.red_app e19314 e19322 e2213 (h37932 s) ⟨by decide, by decide⟩)

private theorem h37934 (s : Reads G) : Core.Red G.1 G.2 e19322 e19324 :=
  baseFull (.red_app e5482 e5509 e4974 (h1345 s) ⟨by decide, by decide⟩)

private theorem h37938 (s : Reads G) : Core.Red G.1 G.2 e19324 e19326 :=
  baseFull (.red_beta e1 e5508 e4974 e19326 (by exact plugCorrect [e4974] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37939 (s : Reads G) : Core.Red G.1 G.2 e19322 e19326 :=
  baseFull (.red_trans e19322 e19324 e19326 (h37934 s) (h37938 s) ⟨by decide, by decide⟩)

private theorem h37940 (s : Reads G) : Core.Red G.1 G.2 e19323 e19327 :=
  baseFull (.red_app e19322 e19326 e2213 (h37939 s) ⟨by decide, by decide⟩)

private theorem h37943 (s : Reads G) : Core.Red G.1 G.2 e19327 e19328 :=
  baseFull (.red_beta e5434 e19325 e2213 e19328 (by exact plugCorrect [e2213] rfl e19325 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37951 (s : Reads G) : Core.Red G.1 G.2 e19328 e19331 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e4974) (ts := []) (x := e4972) (safe := e4972) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h3829 s)

private theorem h37952 (s : Reads G) : Core.Red G.1 G.2 e19329 e19332 :=
  baseFull (.red_app e5560 e5575 e19169 (h1491 s) ⟨by decide, by decide⟩)

private theorem h37965 (s : Reads G) : Core.Red G.1 G.2 e19332 e19337 :=
  baseFull (.red_beta e5564 e5574 e19169 e19337 (by exact plugCorrect [e19169] rfl e5574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37966 (s : Reads G) : Core.Red G.1 G.2 e19329 e19337 :=
  baseFull (.red_trans e19329 e19332 e19337 (h37952 s) (h37965 s) ⟨by decide, by decide⟩)

private theorem h37967 (s : Reads G) : Core.Red G.1 G.2 e19330 e19338 :=
  baseFull (.red_app e19329 e19337 e19176 (h37966 s) ⟨by decide, by decide⟩)

private theorem h37978 (s : Reads G) : Core.Red G.1 G.2 e19338 e19342 :=
  baseFull (.red_beta e5568 e19336 e19176 e19342 (by exact plugCorrect [e19176] rfl e19336 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37979 (s : Reads G) : Core.Red G.1 G.2 e19330 e19342 :=
  baseFull (.red_trans e19330 e19338 e19342 (h37967 s) (h37978 s) ⟨by decide, by decide⟩)

private theorem h37980 (s : Reads G) : Core.Red G.1 G.2 e19331 e19343 :=
  baseFull (.red_app e19330 e19342 e4972 (h37979 s) ⟨by decide, by decide⟩)

private theorem h37986 (s : Reads G) : Core.Red G.1 G.2 e19343 e19346 :=
  baseFull (.red_beta e1 e19341 e4972 e19346 (by exact plugCorrect [e4972] rfl e19341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38011 (s : Reads G) : Core.Red G.1 G.2 e19344 e19358 :=
  baseFull (.red_beta e1 e19175 e4972 e19358 (by exact plugCorrect [e4972] rfl e19175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38012 (s : Reads G) : Core.Red G.1 G.2 e19346 e19359 :=
  baseFull (.red_app e19344 e19358 e19345 (h38011 s) ⟨by decide, by decide⟩)

private theorem h38020 (s : Reads G) : Core.Red G.1 G.2 e19359 e19362 :=
  baseFull (.red_beta e19350 e19357 e19345 e19362 (by exact plugCorrect [e19345] rfl e19357 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38021 (s : Reads G) : Core.Red G.1 G.2 e19346 e19362 :=
  baseFull (.red_trans e19346 e19359 e19362 (h38012 s) (h38020 s) ⟨by decide, by decide⟩)

private theorem h38022 (s : Reads G) : Core.Red G.1 G.2 e19343 e19362 :=
  baseFull (.red_trans e19343 e19346 e19362 (h37986 s) (h38021 s) ⟨by decide, by decide⟩)

private theorem h38023 (s : Reads G) : Core.Red G.1 G.2 e19331 e19362 :=
  baseFull (.red_trans e19331 e19343 e19362 (h37980 s) (h38022 s) ⟨by decide, by decide⟩)

private theorem h38024 (s : Reads G) : Core.Red G.1 G.2 e19328 e19362 :=
  baseFull (.red_trans e19328 e19331 e19362 (h37951 s) (h38023 s) ⟨by decide, by decide⟩)

private theorem h38025 (s : Reads G) : Core.Red G.1 G.2 e19327 e19362 :=
  baseFull (.red_trans e19327 e19328 e19362 (h37943 s) (h38024 s) ⟨by decide, by decide⟩)

private theorem h38026 (s : Reads G) : Core.Red G.1 G.2 e19323 e19362 :=
  baseFull (.red_trans e19323 e19327 e19362 (h37940 s) (h38025 s) ⟨by decide, by decide⟩)

private theorem h38027 (s : Reads G) : Core.Red G.1 G.2 e19319 e19362 :=
  baseFull (.red_trans e19319 e19323 e19362 (h37933 s) (h38026 s) ⟨by decide, by decide⟩)

private theorem h38034 (s : Reads G) : Core.Red G.1 G.2 e19320 e19360 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19319 e19362 e19360 (.inr (h38027 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e19351,e19350,e19360,e19345],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e19351,e19350,e19360,e19345],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h38035 (s : Reads G) : Core.Red G.1 G.2 e19321 e19363 :=
  baseFull (.red_app e19320 e19360 e4964 (h38034 s) ⟨by decide, by decide⟩)

private theorem h38036 (s : Reads G) : Core.Red G.1 G.2 e19354 e19364 :=
  baseFull (.red_app e2213 e2212 e4974 (h37626 s) ⟨by decide, by decide⟩)

private theorem h38037 (s : Reads G) : Core.Red G.1 G.2 e19360 e19365 :=
  baseFull (.red_app e19354 e19364 e19345 (h38036 s) ⟨by decide, by decide⟩)

private theorem h38038 (s : Reads G) : Core.Red G.1 G.2 e19363 e19366 :=
  baseFull (.red_app e19360 e19365 e4964 (h38037 s) ⟨by decide, by decide⟩)

private theorem h38051 (s : Reads G) : Core.Red G.1 G.2 e19364 e19373 :=
  baseFull (.red_beta e1 e2211 e4974 e19373 (by exact plugCorrect [e4974] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38052 (s : Reads G) : Core.Red G.1 G.2 e19365 e19374 :=
  baseFull (.red_app e19364 e19373 e19345 (h38051 s) ⟨by decide, by decide⟩)

private theorem h38058 (s : Reads G) : Core.Red G.1 G.2 e19374 e19376 :=
  baseFull (.red_beta e19367 e19372 e19345 e19376 (by exact plugCorrect [e19345] rfl e19372 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38059 (s : Reads G) : Core.Red G.1 G.2 e19365 e19376 :=
  baseFull (.red_trans e19365 e19374 e19376 (h38052 s) (h38058 s) ⟨by decide, by decide⟩)

private theorem h38060 (s : Reads G) : Core.Red G.1 G.2 e19366 e19377 :=
  baseFull (.red_app e19365 e19376 e4964 (h38059 s) ⟨by decide, by decide⟩)

private theorem h38066 (s : Reads G) : Core.Red G.1 G.2 e19377 e19381 :=
  baseFull (.red_beta e1 e19375 e4964 e19381 (by exact plugCorrect [e4964] rfl e19375 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38067 (s : Reads G) : Core.Red G.1 G.2 e19366 e19381 :=
  baseFull (.red_trans e19366 e19377 e19381 (h38060 s) (h38066 s) ⟨by decide, by decide⟩)

private theorem h38068 (s : Reads G) : Core.Red G.1 G.2 e19378 e19382 :=
  baseFull (.red_app e19198 e19208 e4974 (h37664 s) ⟨by decide, by decide⟩)

private theorem h38069 (s : Reads G) : Core.Red G.1 G.2 e19379 e19383 :=
  baseFull (.red_app e19378 e19382 e2184 (h38068 s) ⟨by decide, by decide⟩)

private theorem h38070 (s : Reads G) : Core.Red G.1 G.2 e19380 e19384 :=
  baseFull (.red_app e19379 e19383 e2207 (h38069 s) ⟨by decide, by decide⟩)

private theorem h38071 (s : Reads G) : Core.Red G.1 G.2 e19381 e19385 :=
  baseFull (.red_app e19380 e19384 e19345 (h38070 s) ⟨by decide, by decide⟩)

private theorem h38072 (s : Reads G) : Core.Red G.1 G.2 e19382 e19386 :=
  baseFull (.red_app e19208 e19220 e4974 (h37681 s) ⟨by decide, by decide⟩)

private theorem h38083 (s : Reads G) : Core.Red G.1 G.2 e19386 e19391 :=
  baseFull (.red_beta e1 e19219 e4974 e19391 (by exact plugCorrect [e4974] rfl e19219 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38084 (s : Reads G) : Core.Red G.1 G.2 e19382 e19391 :=
  baseFull (.red_trans e19382 e19386 e19391 (h38072 s) (h38083 s) ⟨by decide, by decide⟩)

private theorem h38085 (s : Reads G) : Core.Red G.1 G.2 e19383 e19392 :=
  baseFull (.red_app e19382 e19391 e2184 (h38084 s) ⟨by decide, by decide⟩)

private theorem h38090 (s : Reads G) : Core.Red G.1 G.2 e19392 e19395 :=
  baseFull (.red_beta e19214 e19390 e2184 e19395 (by exact plugCorrect [e2184] rfl e19390 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38091 (s : Reads G) : Core.Red G.1 G.2 e19383 e19395 :=
  baseFull (.red_trans e19383 e19392 e19395 (h38085 s) (h38090 s) ⟨by decide, by decide⟩)

private theorem h38092 (s : Reads G) : Core.Red G.1 G.2 e19384 e19396 :=
  baseFull (.red_app e19383 e19395 e2207 (h38091 s) ⟨by decide, by decide⟩)

private theorem h38095 (s : Reads G) : Core.Red G.1 G.2 e19396 e19397 :=
  baseFull (.red_beta e5649 e19394 e2207 e19397 (by exact plugCorrect [e2207] rfl e19394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38096 (s : Reads G) : Core.Red G.1 G.2 e19384 e19397 :=
  baseFull (.red_trans e19384 e19396 e19397 (h38092 s) (h38095 s) ⟨by decide, by decide⟩)

private theorem h38097 (s : Reads G) : Core.Red G.1 G.2 e19385 e19398 :=
  baseFull (.red_app e19384 e19397 e19345 (h38096 s) ⟨by decide, by decide⟩)

private theorem h38098 (s : Reads G) : Core.Red G.1 G.2 e19387 e19399 :=
  baseFull (.red_app e18670 e18697 e4974 (h36342 s) ⟨by decide, by decide⟩)

private theorem h38099 (s : Reads G) : Core.Red G.1 G.2 e19393 e19400 :=
  baseFull (.red_app e19387 e19399 e19224 (h38098 s) ⟨by decide, by decide⟩)

private theorem h38100 (s : Reads G) : Core.Red G.1 G.2 e19397 e19401 :=
  baseFull (.red_app e19393 e19400 e19231 (h38099 s) ⟨by decide, by decide⟩)

private theorem h38101 (s : Reads G) : Core.Red G.1 G.2 e19398 e19402 :=
  baseFull (.red_app e19397 e19401 e19345 (h38100 s) ⟨by decide, by decide⟩)

private theorem h38102 (s : Reads G) : Core.Red G.1 G.2 e19399 e19403 :=
  baseFull (.red_app e18697 e18714 e4974 (h36374 s) ⟨by decide, by decide⟩)

private theorem h38109 (s : Reads G) : Core.Red G.1 G.2 e19403 e19406 :=
  baseFull (.red_beta e1 e18713 e4974 e19406 (by exact plugCorrect [e4974] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38110 (s : Reads G) : Core.Red G.1 G.2 e19399 e19406 :=
  baseFull (.red_trans e19399 e19403 e19406 (h38102 s) (h38109 s) ⟨by decide, by decide⟩)

private theorem h38111 (s : Reads G) : Core.Red G.1 G.2 e19400 e19407 :=
  baseFull (.red_app e19399 e19406 e19224 (h38110 s) ⟨by decide, by decide⟩)

private theorem h38115 (s : Reads G) : Core.Red G.1 G.2 e19407 e19409 :=
  baseFull (.red_beta e18702 e19405 e19224 e19409 (by exact plugCorrect [e19224] rfl e19405 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38116 (s : Reads G) : Core.Red G.1 G.2 e19400 e19409 :=
  baseFull (.red_trans e19400 e19407 e19409 (h38111 s) (h38115 s) ⟨by decide, by decide⟩)

private theorem h38117 (s : Reads G) : Core.Red G.1 G.2 e19401 e19410 :=
  baseFull (.red_app e19400 e19409 e19231 (h38116 s) ⟨by decide, by decide⟩)

private theorem h38120 (s : Reads G) : Core.Red G.1 G.2 e19410 e19411 :=
  baseFull (.red_beta e18704 e19408 e19231 e19411 (by exact plugCorrect [e19231] rfl e19408 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38128 (s : Reads G) : Core.Red G.1 G.2 e19411 e19414 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e18669) (z := e19224) (s := e19245) (mj := e4974) (ts := []) (x := e4972) (safe := e4972) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h3829 s)

private theorem h38129 (s : Reads G) : Core.Red G.1 G.2 e19412 e19415 :=
  baseFull (.red_app e18730 e18743 e19224 (h36444 s) ⟨by decide, by decide⟩)

private theorem h38142 (s : Reads G) : Core.Red G.1 G.2 e19415 e19420 :=
  baseFull (.red_beta e18702 e18742 e19224 e19420 (by exact plugCorrect [e19224] rfl e18742 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38143 (s : Reads G) : Core.Red G.1 G.2 e19412 e19420 :=
  baseFull (.red_trans e19412 e19415 e19420 (h38129 s) (h38142 s) ⟨by decide, by decide⟩)

private theorem h38144 (s : Reads G) : Core.Red G.1 G.2 e19413 e19421 :=
  baseFull (.red_app e19412 e19420 e19245 (h38143 s) ⟨by decide, by decide⟩)

private theorem h38155 (s : Reads G) : Core.Red G.1 G.2 e19421 e19425 :=
  baseFull (.red_beta e18736 e19419 e19245 e19425 (by exact plugCorrect [e19245] rfl e19419 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38156 (s : Reads G) : Core.Red G.1 G.2 e19413 e19425 :=
  baseFull (.red_trans e19413 e19421 e19425 (h38144 s) (h38155 s) ⟨by decide, by decide⟩)

private theorem h38157 (s : Reads G) : Core.Red G.1 G.2 e19414 e19426 :=
  baseFull (.red_app e19413 e19425 e4972 (h38156 s) ⟨by decide, by decide⟩)

private theorem h38163 (s : Reads G) : Core.Red G.1 G.2 e19426 e19429 :=
  baseFull (.red_beta e1 e19424 e4972 e19429 (by exact plugCorrect [e4972] rfl e19424 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38169 (s : Reads G) : Core.Red G.1 G.2 e19427 e19432 :=
  baseFull (.red_beta e1 e19244 e4972 e19432 (by exact plugCorrect [e4972] rfl e19244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38170 (s : Reads G) : Core.Red G.1 G.2 e19429 e19433 :=
  baseFull (.red_app e19427 e19432 e19428 (h38169 s) ⟨by decide, by decide⟩)

private theorem h38172 (s : Reads G) : Core.Red G.1 G.2 e19433 e19431 :=
  baseFull (.red_beta e19430 e19431 e19428 e19431 (by exact plugCorrect [e19428] rfl e19431 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38175 (s : Reads G) : Core.Red G.1 G.2 e19431 e19434 :=
  baseFull (.red_beta e1 e19230 e4972 e19434 (by exact plugCorrect [e4972] rfl e19230 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38179 (s : Reads G) : Core.Red G.1 G.2 e19229 e19437 :=
  baseFull (.red_beta e1 e2206 e4964 e19437 (by exact plugCorrect [e4964] rfl e2206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38180 (s : Reads G) : Core.Red G.1 G.2 e19434 e19438 :=
  baseFull (.red_app e19229 e19437 e4972 (h38179 s) ⟨by decide, by decide⟩)

private theorem h38184 (s : Reads G) : Core.Red G.1 G.2 e19438 e19439 :=
  baseFull (.red_beta e1 e19436 e4972 e19439 (by exact plugCorrect [e4972] rfl e19436 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38185 (s : Reads G) : Core.Red G.1 G.2 e19434 e19439 :=
  baseFull (.red_trans e19434 e19438 e19439 (h38180 s) (h38184 s) ⟨by decide, by decide⟩)

private theorem h38186 (s : Reads G) : Core.Red G.1 G.2 e19431 e19439 :=
  baseFull (.red_trans e19431 e19434 e19439 (h38175 s) (h38185 s) ⟨by decide, by decide⟩)

private theorem h38187 (s : Reads G) : Core.Red G.1 G.2 e19433 e19439 :=
  baseFull (.red_trans e19433 e19431 e19439 (h38172 s) (h38186 s) ⟨by decide, by decide⟩)

private theorem h38188 (s : Reads G) : Core.Red G.1 G.2 e19429 e19439 :=
  baseFull (.red_trans e19429 e19433 e19439 (h38170 s) (h38187 s) ⟨by decide, by decide⟩)

private theorem h38189 (s : Reads G) : Core.Red G.1 G.2 e19426 e19439 :=
  baseFull (.red_trans e19426 e19429 e19439 (h38163 s) (h38188 s) ⟨by decide, by decide⟩)

private theorem h38190 (s : Reads G) : Core.Red G.1 G.2 e19414 e19439 :=
  baseFull (.red_trans e19414 e19426 e19439 (h38157 s) (h38189 s) ⟨by decide, by decide⟩)

private theorem h38191 (s : Reads G) : Core.Red G.1 G.2 e19411 e19439 :=
  baseFull (.red_trans e19411 e19414 e19439 (h38128 s) (h38190 s) ⟨by decide, by decide⟩)

private theorem h38192 (s : Reads G) : Core.Red G.1 G.2 e19410 e19439 :=
  baseFull (.red_trans e19410 e19411 e19439 (h38120 s) (h38191 s) ⟨by decide, by decide⟩)

private theorem h38193 (s : Reads G) : Core.Red G.1 G.2 e19401 e19439 :=
  baseFull (.red_trans e19401 e19410 e19439 (h38117 s) (h38192 s) ⟨by decide, by decide⟩)

private theorem h38194 (s : Reads G) : Core.Red G.1 G.2 e19402 e19440 :=
  baseFull (.red_app e19401 e19439 e19345 (h38193 s) ⟨by decide, by decide⟩)

private theorem h38200 (s : Reads G) : Core.Red G.1 G.2 e19440 e19443 :=
  baseFull (.red_beta e19367 e19435 e19345 e19443 (by exact plugCorrect [e19345] rfl e19435 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38201 (s : Reads G) : Core.Red G.1 G.2 e19402 e19443 :=
  baseFull (.red_trans e19402 e19440 e19443 (h38194 s) (h38200 s) ⟨by decide, by decide⟩)

private theorem h38204 (s : Reads G) : Core.Red G.1 G.2 e19444 e19445 :=
  baseFull (.red_app e19140 e19143 e4972 (h37532 s) ⟨by decide, by decide⟩)

private theorem h38210 (s : Reads G) : Core.Red G.1 G.2 e19445 e19448 :=
  baseFull (.red_beta e1 e19142 e4972 e19448 (by exact plugCorrect [e4972] rfl e19142 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38211 (s : Reads G) : Core.Red G.1 G.2 e19444 e19448 :=
  baseFull (.red_trans e19444 e19445 e19448 (h38204 s) (h38210 s) ⟨by decide, by decide⟩)

private theorem h38212 (s : Reads G) : Core.Red G.1 G.2 e19446 e19449 :=
  baseFull (.red_app e435 e5428 e4972 (h1204 s) ⟨by decide, by decide⟩)

private theorem h38213 (s : Reads G) : Core.Red G.1 G.2 e19447 e19450 :=
  baseFull (.red_app e19446 e19449 e2213 (h38212 s) ⟨by decide, by decide⟩)

private theorem h38214 (s : Reads G) : Core.Red G.1 G.2 e19448 e19451 :=
  baseFull (.red_app e19447 e19450 e4964 (h38213 s) ⟨by decide, by decide⟩)

private theorem h38215 (s : Reads G) : Core.Red G.1 G.2 e19449 e19452 :=
  baseFull (.red_app e5428 e5440 e4972 (h1229 s) ⟨by decide, by decide⟩)

private theorem h38222 (s : Reads G) : Core.Red G.1 G.2 e19452 e19456 :=
  baseFull (.red_beta e1 e5439 e4972 e19456 (by exact plugCorrect [e4972] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38223 (s : Reads G) : Core.Red G.1 G.2 e19449 e19456 :=
  baseFull (.red_trans e19449 e19452 e19456 (h38215 s) (h38222 s) ⟨by decide, by decide⟩)

private theorem h38224 (s : Reads G) : Core.Red G.1 G.2 e19450 e19457 :=
  baseFull (.red_app e19449 e19456 e2213 (h38223 s) ⟨by decide, by decide⟩)

private theorem h38228 (s : Reads G) : Core.Red G.1 G.2 e19457 e19459 :=
  baseFull (.red_beta e5434 e19455 e2213 e19459 (by exact plugCorrect [e2213] rfl e19455 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38229 (s : Reads G) : Core.Red G.1 G.2 e19450 e19459 :=
  baseFull (.red_trans e19450 e19457 e19459 (h38224 s) (h38228 s) ⟨by decide, by decide⟩)

private theorem h38230 (s : Reads G) : Core.Red G.1 G.2 e19451 e19460 :=
  baseFull (.red_app e19450 e19459 e4964 (h38229 s) ⟨by decide, by decide⟩)

private theorem h38231 (s : Reads G) : Core.Red G.1 G.2 e19453 e19461 :=
  baseFull (.red_app e5435 e5482 e4972 (h1295 s) ⟨by decide, by decide⟩)

private theorem h38232 (s : Reads G) : Core.Red G.1 G.2 e19458 e19462 :=
  baseFull (.red_app e19453 e19461 e2213 (h38231 s) ⟨by decide, by decide⟩)

private theorem h38233 (s : Reads G) : Core.Red G.1 G.2 e19461 e19463 :=
  baseFull (.red_app e5482 e5509 e4972 (h1345 s) ⟨by decide, by decide⟩)

private theorem h38237 (s : Reads G) : Core.Red G.1 G.2 e19463 e19465 :=
  baseFull (.red_beta e1 e5508 e4972 e19465 (by exact plugCorrect [e4972] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38238 (s : Reads G) : Core.Red G.1 G.2 e19461 e19465 :=
  baseFull (.red_trans e19461 e19463 e19465 (h38233 s) (h38237 s) ⟨by decide, by decide⟩)

private theorem h38239 (s : Reads G) : Core.Red G.1 G.2 e19462 e19466 :=
  baseFull (.red_app e19461 e19465 e2213 (h38238 s) ⟨by decide, by decide⟩)

private theorem h38242 (s : Reads G) : Core.Red G.1 G.2 e19466 e19345 :=
  baseFull (.red_beta e5434 e19464 e2213 e19345 (by exact plugCorrect [e2213] rfl e19464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38243 (s : Reads G) : Core.Red G.1 G.2 e19462 e19345 :=
  baseFull (.red_trans e19462 e19466 e19345 (h38239 s) (h38242 s) ⟨by decide, by decide⟩)

private theorem h38244 (s : Reads G) : Core.Infer G.1 G.2 e4972 e1 :=
  baseFull (.infer_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h38247 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e19345 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e19345 e4972 e4972 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e5488,e19169,e19176,e4972],[e5488,e19169,e19176],[],[],0,(Spine.spine_app _ e4972 _ [e5488,e19169,e19176] (Spine.spine_app _ e19176 _ [e5488,e19169] (Spine.spine_app _ e19169 _ [e5488] (Spine.spine_app _ e5488 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))),s.recKind28,s.recPrivate28,s.recData28,rfl,(.inl rfl)⟩ (h3827 s) ⟨e1,[],[],(h38244 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h38248 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19345 2 :=
  baseFull (.normal_stuck e19345 2 true (.inr rfl) (h38247 s))

private theorem h38249 (s : Reads G) : Core.DefEq G.1 G.2 e19462 e19345 true :=
  baseFull (.defeq_red_ev e19462 e19345 e19345 e19345 e19345 e19345 e19345 e19345 Level.zero true true false false (h38243 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,positiveLiteral,Expr.fvb]⟩) (fun _ => h38248 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38250 (s : Reads G) : Core.DefEq G.1 G.2 e19458 e19345 true :=
  baseFull (.defeq_red e19458 e19462 e19345 true true true (h38232 s) (fun _ => h38249 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38255 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19458 1 :=
  baseFull (.normal_shape e19458 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e434,e4972,e2213]) s.elim32 s.plain32))

private theorem h38257 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19459 1 :=
  baseFull (.normal_proj e19459 e19458 e5420 7 0 [] [e434,e4972,e2213] (Spine.spine_head e19459 (fun _ _ h => nomatch h)) (h38255 s) (Spine.spine_app _ e2213 _ [e434,e4972] (Spine.spine_app _ e4972 _ [e434] (Spine.spine_app _ e434 _ [] (Spine.spine_head e5420 (fun _ _ h => nomatch h))))) s.notCtor38257)

private theorem h38258 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19345 1 :=
  baseFull (.normal_stuck e19345 1 true (.inl rfl) (h38247 s))

private theorem h38260 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19441 1 :=
  baseFull (.normal_proj e19441 e19345 e5450 7 0 [] [e5488,e19169,e19176,e4972] (Spine.spine_head e19441 (fun _ _ h => nomatch h)) (h38258 s) (Spine.spine_app _ e4972 _ [e5488,e19169,e19176] (Spine.spine_app _ e19176 _ [e5488,e19169] (Spine.spine_app _ e19169 _ [e5488] (Spine.spine_app _ e5488 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))) s.notCtor38260)

private theorem h38261 (s : Reads G) : Core.DefEq G.1 G.2 e19459 e19441 true :=
  baseFull (.defeq_proj 7 0 e19458 e19345 true true (fun _ => h38250 s) (h38257 s) (h38260 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h38262 (s : Reads G) : Core.Red G.1 G.2 e19458 e19345 :=
  baseFull (.red_trans e19458 e19462 e19345 (h38232 s) (h38243 s) ⟨by decide, by decide⟩)

private theorem h38264 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e19460 true :=
  baseFull (.stuck_proj e19460 e19458 e19345 7 0 [e4964] (by decide) (Spine.spine_app _ e4964 _ [] (Spine.spine_head e19459 (fun _ _ h => nomatch h))) true (fun _ => h38262 s) (by intro h; first | rfl | cases h) (h38247 s))

private theorem h38265 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19460 2 :=
  baseFull (.normal_stuck e19460 2 true (.inr rfl) (h38264 s))

private theorem h38267 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e19442 true :=
  baseFull (.stuck_proj e19442 e19345 e19345 7 0 [e4964] (by decide) (Spine.spine_app _ e4964 _ [] (Spine.spine_head e19441 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h38247 s))

private theorem h38268 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19442 2 :=
  baseFull (.normal_stuck e19442 2 true (.inr rfl) (h38267 s))

private theorem h38269 (s : Reads G) : Core.DefEq G.1 G.2 e19460 e19442 true :=
  baseFull (.defeq_app_ev e19459 e4964 e19441 e4964 e19460 e19442 true true (fun _ => h38261 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, (fun _ => h38265 s), (fun _ => h38268 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h38270 (s : Reads G) : Core.DefEq G.1 G.2 e19451 e19442 true :=
  baseFull (.defeq_red e19451 e19460 e19442 true true true (h38230 s) (fun _ => h38269 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38271 (s : Reads G) : Core.DefEq G.1 G.2 e19448 e19442 true :=
  baseFull (.defeq_red e19448 e19451 e19442 true true true (h38214 s) (fun _ => h38270 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38272 (s : Reads G) : Core.DefEq G.1 G.2 e19444 e19442 true :=
  baseFull (.defeq_red e19444 e19448 e19442 true true true (h38211 s) (fun _ => h38271 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h38273 (s : Reads G) : Core.DefEq G.1 G.2 e19257 e19442 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19257 e19442 e19442 e19442 [e4964,e4972] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => relax (h38272 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (fun _ => h38268 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38274 (s : Reads G) : Core.DefEq G.1 G.2 e19442 e19257 false :=
  baseFull (.defeq_symm e19442 e19257 false false (h38273 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38280 (s : Reads G) : Core.DefEq G.1 G.2 e19443 e19283 false :=
  baseFull (.defeq_app e2203 e19442 e2203 e19257 false false (fun h => (h rfl).elim) (fun _ => h38274 s) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19442]) s.elim118 s.plain118) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19257]) s.elim118 s.plain118) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38281 (s : Reads G) : Core.DefEq G.1 G.2 e19402 e19283 false :=
  baseFull (.defeq_red e19402 e19443 e19283 false false true (h38201 s) (fun _ => h38280 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38282 (s : Reads G) : Core.DefEq G.1 G.2 e19398 e19283 false :=
  baseFull (.defeq_red e19398 e19402 e19283 false false true (h38101 s) (fun _ => h38281 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38283 (s : Reads G) : Core.DefEq G.1 G.2 e19385 e19283 false :=
  baseFull (.defeq_red e19385 e19398 e19283 false false true (h38097 s) (fun _ => h38282 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38284 (s : Reads G) : Core.DefEq G.1 G.2 e19381 e19283 false :=
  baseFull (.defeq_red e19381 e19385 e19283 false false true (h38071 s) (fun _ => h38283 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38285 (s : Reads G) : Core.DefEq G.1 G.2 e19366 e19283 false :=
  baseFull (.defeq_red e19366 e19381 e19283 false false true (h38067 s) (fun _ => h38284 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38286 (s : Reads G) : Core.DefEq G.1 G.2 e19363 e19283 false :=
  baseFull (.defeq_red e19363 e19366 e19283 false false true (h38038 s) (fun _ => h38285 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38287 (s : Reads G) : Core.DefEq G.1 G.2 e19321 e19283 false :=
  baseFull (.defeq_red e19321 e19363 e19283 false false true (h38035 s) (fun _ => h38286 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38288 (s : Reads G) : Core.DefEq G.1 G.2 e19312 e19283 false :=
  baseFull (.defeq_red e19312 e19321 e19283 false false true (h37931 s) (fun _ => h38287 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38289 (s : Reads G) : Core.DefEq G.1 G.2 e19309 e19283 false :=
  baseFull (.defeq_red e19309 e19312 e19283 false false true (h37915 s) (fun _ => h38288 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38290 (s : Reads G) : Core.DefEq G.1 G.2 e19305 e19283 false :=
  baseFull (.defeq_red e19305 e19309 e19283 false false true (h37912 s) (fun _ => h38289 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38291 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19283 2 :=
  baseFull (.normal_shape e19283 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19257]) s.elim118 s.plain118))

private theorem h38292 (s : Reads G) : Core.DefEq G.1 G.2 e19304 e19283 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19304 e19283 e19283 e19283 [e4964,e4974] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => h38290 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (fun _ => h38291 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38293 (s : Reads G) : Core.DefEq G.1 G.2 e19303 e19283 false :=
  baseFull (.defeq_red e19303 e19304 e19283 false false true (h37901 s) (fun _ => h38292 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38294 (s : Reads G) : Core.DefEq G.1 G.2 e19302 e19283 false :=
  baseFull (.defeq_red e19302 e19303 e19283 false false true (h37900 s) (fun _ => h38293 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38295 (s : Reads G) : Core.DefEq G.1 G.2 e19301 e19283 false :=
  baseFull (.defeq_red e19301 e19302 e19283 false false true (h37899 s) (fun _ => h38294 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38296 (s : Reads G) : Core.DefEq G.1 G.2 e19299 e19283 false :=
  baseFull (.defeq_red e19299 e19301 e19283 false false true (h37898 s) (fun _ => h38295 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38297 (s : Reads G) : Core.DefEq G.1 G.2 e19298 e19283 false :=
  baseFull (.defeq_red e19298 e19299 e19283 false false true (h37893 s) (fun _ => h38296 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38298 (s : Reads G) : Core.DefEq G.1 G.2 e19255 e19283 false :=
  baseFull (.defeq_red e19255 e19298 e19283 false false true (h37892 s) (fun _ => h38297 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38333 (s : Reads G) : Core.Red G.1 G.2 e18995 e19479 :=
  baseFull (.red_app e18990 e19074 e4972 (h37401 s) ⟨by decide, by decide⟩)

private theorem h38334 (s : Reads G) : Core.Red G.1 G.2 e19479 e19480 :=
  baseFull (.red_app e19074 e19086 e4972 (h37425 s) ⟨by decide, by decide⟩)

private theorem h38335 (s : Reads G) : Core.Red G.1 G.2 e19480 e19481 :=
  baseFull (.red_app e19086 e19125 e4972 (h37489 s) ⟨by decide, by decide⟩)

private theorem h38338 (s : Reads G) : Core.Red G.1 G.2 e19481 e19482 :=
  baseFull (.red_beta e1 e19124 e4972 e19482 (by exact plugCorrect [e4972] rfl e19124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38339 (s : Reads G) : Core.Red G.1 G.2 e19480 e19482 :=
  baseFull (.red_trans e19480 e19481 e19482 (h38335 s) (h38338 s) ⟨by decide, by decide⟩)

private theorem h38340 (s : Reads G) : Core.Red G.1 G.2 e19482 e19483 :=
  baseFull (.red_app e19123 e19132 e4972 (h37501 s) ⟨by decide, by decide⟩)

private theorem h38341 (s : Reads G) : Core.Red G.1 G.2 e19483 e19484 :=
  baseFull (.red_app e19132 e19137 e4972 (h37511 s) ⟨by decide, by decide⟩)

private theorem h38342 (s : Reads G) : Core.Red G.1 G.2 e19484 e19257 :=
  baseFull (.red_app e19137 e19032 e4972 (h37520 s) ⟨by decide, by decide⟩)

private theorem h38343 (s : Reads G) : Core.DefEq G.1 G.2 e19484 e19257 false :=
  baseFull (.defeq_red_ev e19484 e19257 e19257 e19257 e19257 e19257 e19257 e19257 Level.zero false false false false (h38342 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,positiveLiteral,Expr.fvb]⟩) (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43]) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inl rfl⟩)

private theorem h38344 (s : Reads G) : Core.DefEq G.1 G.2 e19483 e19257 false :=
  baseFull (.defeq_red e19483 e19484 e19257 false false true (h38341 s) (fun _ => h38343 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38345 (s : Reads G) : Core.DefEq G.1 G.2 e19482 e19257 false :=
  baseFull (.defeq_red e19482 e19483 e19257 false false true (h38340 s) (fun _ => h38344 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38346 (s : Reads G) : Core.DefEq G.1 G.2 e19480 e19257 false :=
  baseFull (.defeq_red e19480 e19482 e19257 false false true (h38339 s) (fun _ => h38345 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38347 (s : Reads G) : Core.DefEq G.1 G.2 e19479 e19257 false :=
  baseFull (.defeq_red e19479 e19480 e19257 false false true (h38334 s) (fun _ => h38346 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38348 (s : Reads G) : Core.DefEq G.1 G.2 e18995 e19257 false :=
  baseFull (.defeq_red e18995 e19479 e19257 false false true (h38333 s) (fun _ => h38347 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h38441 (s : Reads G) : Core.Check G.1 G.2 e19496 e36 :=
  baseFull (.check_app e3407 e4967 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38442 (s : Reads G) : Core.Check G.1 G.2 e19501 e1 :=
  baseFull (.check_app e19496 e4974 e36 e1 e1 e1 e1 (h38441 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38444 (s : Reads G) : Core.Check G.1 G.2 e19502 e28 :=
  baseFull (.check_app e839 e19501 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h38442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19501] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38446 (s : Reads G) : Core.Check G.1 G.2 e19503 e9 :=
  baseFull (.check_app e19502 e18995 e28 e1 e9 e1 e9 (h38444 s) (.inl rfl) (h37303 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18995] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38447 (s : Reads G) : Core.Check G.1 G.2 e19500 e9 :=
  baseFull (.check_pi e1 e19499 e19503 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e19499 0 (by decide)) (h1 s) (.inl rfl) (h38446 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h38448 (s : Reads G) : Core.Check G.1 G.2 e3447 e9 :=
  baseFull (.check_pi e1 e3446 e19500 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3446 0 (by decide)) (h1 s) (.inl rfl) (h38447 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h38478 (s : Reads G) : Core.Check G.1 G.2 e19504 e28 :=
  baseFull (.check_lam e1 e19499 e19503 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e19499 0 (by decide)) (h1 s) (.inl rfl) (h38446 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h38498 (s : Reads G) : Core.Check G.1 G.2 e19505 e19528 :=
  baseFull (.check_app e3414 e19504 e19045 e28 e348 e28 e19528 (h37345 s) (.inl rfl) (h38478 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19504] rfl e348 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38499 (s : Reads G) : Core.Check G.1 G.2 e3454 e1 :=
  baseFull (.check_app e37 e339 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38501 (s : Reads G) : Core.Check G.1 G.2 e19506 e1 :=
  baseFull (.check_app e19496 e3454 e36 e1 e1 e1 e1 (h38441 s) (.inl rfl) (h38499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3454] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38507 (s : Reads G) : Core.Check G.1 G.2 e19507 e19530 :=
  baseFull (.check_app e3063 e19506 e8811 e1 e3007 e1 e19530 (h32638 s) (.inl rfl) (h38501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19506] rfl e3007 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38514 (s : Reads G) : Core.Red G.1 G.2 e19521 e19531 :=
  baseFull (.red_beta e1 e19499 e339 e19531 (by exact plugCorrect [e339] rfl e19499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38515 (s : Reads G) : Core.Red G.1 G.2 e19496 e19532 :=
  baseFull (.red_app e3407 e19073 e4967 (h37400 s) ⟨by decide, by decide⟩)

private theorem h38516 (s : Reads G) : Core.Red G.1 G.2 e19506 e19533 :=
  baseFull (.red_app e19496 e19532 e3454 (h38515 s) ⟨by decide, by decide⟩)

private theorem h38517 (s : Reads G) : Core.Red G.1 G.2 e19532 e19534 :=
  baseFull (.red_app e19073 e19085 e4967 (h37424 s) ⟨by decide, by decide⟩)

private theorem h38518 (s : Reads G) : Core.Red G.1 G.2 e19533 e19535 :=
  baseFull (.red_app e19532 e19534 e3454 (h38517 s) ⟨by decide, by decide⟩)

private theorem h38519 (s : Reads G) : Core.Red G.1 G.2 e19534 e19536 :=
  baseFull (.red_app e19085 e19120 e4967 (h37482 s) ⟨by decide, by decide⟩)

private theorem h38524 (s : Reads G) : Core.Red G.1 G.2 e19536 e19539 :=
  baseFull (.red_beta e1 e19119 e4967 e19539 (by exact plugCorrect [e4967] rfl e19119 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38525 (s : Reads G) : Core.Red G.1 G.2 e19534 e19539 :=
  baseFull (.red_trans e19534 e19536 e19539 (h38519 s) (h38524 s) ⟨by decide, by decide⟩)

private theorem h38526 (s : Reads G) : Core.Red G.1 G.2 e19535 e19540 :=
  baseFull (.red_app e19534 e19539 e3454 (h38525 s) ⟨by decide, by decide⟩)

private theorem h38531 (s : Reads G) : Core.Red G.1 G.2 e19540 e19541 :=
  baseFull (.red_beta e1 e19538 e3454 e19541 (by exact plugCorrect [e3454] rfl e19538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38532 (s : Reads G) : Core.Red G.1 G.2 e19535 e19541 :=
  baseFull (.red_trans e19535 e19540 e19541 (h38526 s) (h38531 s) ⟨by decide, by decide⟩)

private theorem h38533 (s : Reads G) : Core.Red G.1 G.2 e19537 e19542 :=
  baseFull (.red_app e19116 e19131 e4967 (h37500 s) ⟨by decide, by decide⟩)

private theorem h38534 (s : Reads G) : Core.Red G.1 G.2 e19541 e19543 :=
  baseFull (.red_app e19537 e19542 e3454 (h38533 s) ⟨by decide, by decide⟩)

private theorem h38535 (s : Reads G) : Core.Red G.1 G.2 e19542 e19544 :=
  baseFull (.red_app e19131 e19136 e4967 (h37510 s) ⟨by decide, by decide⟩)

private theorem h38536 (s : Reads G) : Core.Red G.1 G.2 e19543 e19545 :=
  baseFull (.red_app e19542 e19544 e3454 (h38535 s) ⟨by decide, by decide⟩)

private theorem h38537 (s : Reads G) : Core.Red G.1 G.2 e19544 e19509 :=
  baseFull (.red_app e19136 e2218 e4967 (h37519 s) ⟨by decide, by decide⟩)

private theorem h38538 (s : Reads G) : Core.Red G.1 G.2 e19545 e19546 :=
  baseFull (.red_app e19544 e19509 e3454 (h38537 s) ⟨by decide, by decide⟩)

private theorem h38546 (s : Reads G) : Core.Red G.1 G.2 e19547 e19550 :=
  baseFull (.red_beta e1 e2216 e4967 e19550 (by exact plugCorrect [e4967] rfl e2216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38547 (s : Reads G) : Core.Red G.1 G.2 e19548 e19551 :=
  baseFull (.red_app e19547 e19550 e3454 (h38546 s) ⟨by decide, by decide⟩)

private theorem h38554 (s : Reads G) : Core.Red G.1 G.2 e19551 e19554 :=
  baseFull (.red_beta e1 e19549 e3454 e19554 (by exact plugCorrect [e3454] rfl e19549 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38555 (s : Reads G) : Core.Red G.1 G.2 e19548 e19554 :=
  baseFull (.red_trans e19548 e19551 e19554 (h38547 s) (h38554 s) ⟨by decide, by decide⟩)

private theorem h38556 (s : Reads G) : Core.Red G.1 G.2 e19552 e19555 :=
  baseFull (.red_app e435 e5428 e3454 (h1204 s) ⟨by decide, by decide⟩)

private theorem h38557 (s : Reads G) : Core.Red G.1 G.2 e19553 e19556 :=
  baseFull (.red_app e19552 e19555 e2213 (h38556 s) ⟨by decide, by decide⟩)

private theorem h38558 (s : Reads G) : Core.Red G.1 G.2 e19554 e19557 :=
  baseFull (.red_app e19553 e19556 e4967 (h38557 s) ⟨by decide, by decide⟩)

private theorem h38559 (s : Reads G) : Core.Red G.1 G.2 e19555 e19558 :=
  baseFull (.red_app e5428 e5440 e3454 (h1229 s) ⟨by decide, by decide⟩)

private theorem h38568 (s : Reads G) : Core.Red G.1 G.2 e19558 e19562 :=
  baseFull (.red_beta e1 e5439 e3454 e19562 (by exact plugCorrect [e3454] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38569 (s : Reads G) : Core.Red G.1 G.2 e19555 e19562 :=
  baseFull (.red_trans e19555 e19558 e19562 (h38559 s) (h38568 s) ⟨by decide, by decide⟩)

private theorem h38570 (s : Reads G) : Core.Red G.1 G.2 e19556 e19563 :=
  baseFull (.red_app e19555 e19562 e2213 (h38569 s) ⟨by decide, by decide⟩)

private theorem h38574 (s : Reads G) : Core.Red G.1 G.2 e19563 e19565 :=
  baseFull (.red_beta e5434 e19561 e2213 e19565 (by exact plugCorrect [e2213] rfl e19561 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38575 (s : Reads G) : Core.Red G.1 G.2 e19556 e19565 :=
  baseFull (.red_trans e19556 e19563 e19565 (h38570 s) (h38574 s) ⟨by decide, by decide⟩)

private theorem h38576 (s : Reads G) : Core.Red G.1 G.2 e19557 e19566 :=
  baseFull (.red_app e19556 e19565 e4967 (h38575 s) ⟨by decide, by decide⟩)

private theorem h38577 (s : Reads G) : Core.Red G.1 G.2 e19559 e19567 :=
  baseFull (.red_app e5435 e5482 e3454 (h1295 s) ⟨by decide, by decide⟩)

private theorem h38578 (s : Reads G) : Core.Red G.1 G.2 e19564 e19568 :=
  baseFull (.red_app e19559 e19567 e2213 (h38577 s) ⟨by decide, by decide⟩)

private theorem h38579 (s : Reads G) : Core.Red G.1 G.2 e19567 e19569 :=
  baseFull (.red_app e5482 e5509 e3454 (h1345 s) ⟨by decide, by decide⟩)

private theorem h38583 (s : Reads G) : Core.Red G.1 G.2 e19569 e19571 :=
  baseFull (.red_beta e1 e5508 e3454 e19571 (by exact plugCorrect [e3454] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38584 (s : Reads G) : Core.Red G.1 G.2 e19567 e19571 :=
  baseFull (.red_trans e19567 e19569 e19571 (h38579 s) (h38583 s) ⟨by decide, by decide⟩)

private theorem h38585 (s : Reads G) : Core.Red G.1 G.2 e19568 e19572 :=
  baseFull (.red_app e19567 e19571 e2213 (h38584 s) ⟨by decide, by decide⟩)

private theorem h38588 (s : Reads G) : Core.Red G.1 G.2 e19572 e19573 :=
  baseFull (.red_beta e5434 e19570 e2213 e19573 (by exact plugCorrect [e2213] rfl e19570 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38589 (s : Reads G) : Core.Red G.1 G.2 e3454 e539 := by
  let c := s.literals
  exact baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral
    2 0 _ e339 e339 NaturalLiteral.boundedOne false (fun h => nomatch h) (fun _ => rfl)
    true (fun _ => NaturalLiteral.zeroLaw c) (fun h => nomatch h) rfl rfl (by decide)
    (.nat_add_snoc 0 false false .nat_add_nil (by decide)) c.succ c.succType ⟨1,0,_,c.zero,c.zeroType⟩ ⟨rfl,rfl⟩)

private theorem h38590 (s : Reads G) : Core.Red G.1 G.2 e3454 e5542 :=
  baseFull (.red_trans e3454 e539 e5542 (h38589 s) (h1420 s) ⟨by decide, by decide⟩)

private theorem h38595 (s : Reads G) : Core.Red G.1 G.2 e19573 e19574 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e3454) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h38590 s)) (h1453 s)

private theorem h38596 (s : Reads G) : Core.Red G.1 G.2 e19574 e19575 :=
  baseFull (.red_app e19330 e19342 e683 (h37979 s) ⟨by decide, by decide⟩)

private theorem h38602 (s : Reads G) : Core.Red G.1 G.2 e19575 e19578 :=
  baseFull (.red_beta e1 e19341 e683 e19578 (by exact plugCorrect [e683] rfl e19341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38609 (s : Reads G) : Core.Red G.1 G.2 e19576 e19583 :=
  baseFull (.red_beta e1 e19175 e683 e19583 (by exact plugCorrect [e683] rfl e19175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38610 (s : Reads G) : Core.Red G.1 G.2 e19578 e19584 :=
  baseFull (.red_app e19576 e19583 e19577 (h38609 s) ⟨by decide, by decide⟩)

private theorem h38618 (s : Reads G) : Core.Red G.1 G.2 e19584 e19587 :=
  baseFull (.red_beta e5594 e19582 e19577 e19587 (by exact plugCorrect [e19577] rfl e19582 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38619 (s : Reads G) : Core.Red G.1 G.2 e19578 e19587 :=
  baseFull (.red_trans e19578 e19584 e19587 (h38610 s) (h38618 s) ⟨by decide, by decide⟩)

private theorem h38620 (s : Reads G) : Core.Red G.1 G.2 e19575 e19587 :=
  baseFull (.red_trans e19575 e19578 e19587 (h38602 s) (h38619 s) ⟨by decide, by decide⟩)

private theorem h38621 (s : Reads G) : Core.Red G.1 G.2 e19574 e19587 :=
  baseFull (.red_trans e19574 e19575 e19587 (h38596 s) (h38620 s) ⟨by decide, by decide⟩)

private theorem h38622 (s : Reads G) : Core.Red G.1 G.2 e19573 e19587 :=
  baseFull (.red_trans e19573 e19574 e19587 (h38595 s) (h38621 s) ⟨by decide, by decide⟩)

private theorem h38623 (s : Reads G) : Core.Red G.1 G.2 e19572 e19587 :=
  baseFull (.red_trans e19572 e19573 e19587 (h38588 s) (h38622 s) ⟨by decide, by decide⟩)

private theorem h38624 (s : Reads G) : Core.Red G.1 G.2 e19568 e19587 :=
  baseFull (.red_trans e19568 e19572 e19587 (h38585 s) (h38623 s) ⟨by decide, by decide⟩)

private theorem h38625 (s : Reads G) : Core.Red G.1 G.2 e19564 e19587 :=
  baseFull (.red_trans e19564 e19568 e19587 (h38578 s) (h38624 s) ⟨by decide, by decide⟩)

private theorem h38630 (s : Reads G) : Core.Red G.1 G.2 e19565 e19585 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19564 e19587 e19585 (.inr (h38625 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5595,e5594,e19585,e19577],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5595,e5594,e19585,e19577],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h38631 (s : Reads G) : Core.Red G.1 G.2 e19566 e19588 :=
  baseFull (.red_app e19565 e19585 e4967 (h38630 s) ⟨by decide, by decide⟩)

private theorem h38632 (s : Reads G) : Core.Red G.1 G.2 e19579 e19589 :=
  baseFull (.red_app e2213 e2212 e5542 (h37626 s) ⟨by decide, by decide⟩)

private theorem h38633 (s : Reads G) : Core.Red G.1 G.2 e19585 e19590 :=
  baseFull (.red_app e19579 e19589 e19577 (h38632 s) ⟨by decide, by decide⟩)

private theorem h38634 (s : Reads G) : Core.Red G.1 G.2 e19588 e19591 :=
  baseFull (.red_app e19585 e19590 e4967 (h38633 s) ⟨by decide, by decide⟩)

private theorem h38644 (s : Reads G) : Core.Red G.1 G.2 e19589 e19597 :=
  baseFull (.red_beta e1 e2211 e5542 e19597 (by exact plugCorrect [e5542] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38645 (s : Reads G) : Core.Red G.1 G.2 e19590 e19598 :=
  baseFull (.red_app e19589 e19597 e19577 (h38644 s) ⟨by decide, by decide⟩)

private theorem h38651 (s : Reads G) : Core.Red G.1 G.2 e19598 e19600 :=
  baseFull (.red_beta e5611 e19596 e19577 e19600 (by exact plugCorrect [e19577] rfl e19596 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38652 (s : Reads G) : Core.Red G.1 G.2 e19590 e19600 :=
  baseFull (.red_trans e19590 e19598 e19600 (h38645 s) (h38651 s) ⟨by decide, by decide⟩)

private theorem h38653 (s : Reads G) : Core.Red G.1 G.2 e19591 e19601 :=
  baseFull (.red_app e19590 e19600 e4967 (h38652 s) ⟨by decide, by decide⟩)

private theorem h38664 (s : Reads G) : Core.Red G.1 G.2 e19601 e19606 :=
  baseFull (.red_beta e1 e19599 e4967 e19606 (by exact plugCorrect [e4967] rfl e19599 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38665 (s : Reads G) : Core.Red G.1 G.2 e19591 e19606 :=
  baseFull (.red_trans e19591 e19601 e19606 (h38653 s) (h38664 s) ⟨by decide, by decide⟩)

private theorem h38666 (s : Reads G) : Core.Red G.1 G.2 e19602 e19607 :=
  baseFull (.red_app e2179 e19207 e4967 (h37663 s) ⟨by decide, by decide⟩)

private theorem h38667 (s : Reads G) : Core.Red G.1 G.2 e19603 e19608 :=
  baseFull (.red_app e19602 e19607 e5542 (h38666 s) ⟨by decide, by decide⟩)

private theorem h38668 (s : Reads G) : Core.Red G.1 G.2 e19604 e19609 :=
  baseFull (.red_app e19603 e19608 e2184 (h38667 s) ⟨by decide, by decide⟩)

private theorem h38669 (s : Reads G) : Core.Red G.1 G.2 e19605 e19610 :=
  baseFull (.red_app e19604 e19609 e2207 (h38668 s) ⟨by decide, by decide⟩)

private theorem h38670 (s : Reads G) : Core.Red G.1 G.2 e19606 e19611 :=
  baseFull (.red_app e19605 e19610 e19577 (h38669 s) ⟨by decide, by decide⟩)

private theorem h38671 (s : Reads G) : Core.Red G.1 G.2 e19607 e19612 :=
  baseFull (.red_app e19207 e19217 e4967 (h37675 s) ⟨by decide, by decide⟩)

private theorem h38692 (s : Reads G) : Core.Red G.1 G.2 e19612 e19625 :=
  baseFull (.red_beta e1 e19216 e4967 e19625 (by exact plugCorrect [e4967] rfl e19216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38693 (s : Reads G) : Core.Red G.1 G.2 e19607 e19625 :=
  baseFull (.red_trans e19607 e19612 e19625 (h38671 s) (h38692 s) ⟨by decide, by decide⟩)

private theorem h38694 (s : Reads G) : Core.Red G.1 G.2 e19608 e19626 :=
  baseFull (.red_app e19607 e19625 e5542 (h38693 s) ⟨by decide, by decide⟩)

private theorem h38704 (s : Reads G) : Core.Red G.1 G.2 e19626 e19631 :=
  baseFull (.red_beta e1 e19624 e5542 e19631 (by exact plugCorrect [e5542] rfl e19624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38705 (s : Reads G) : Core.Red G.1 G.2 e19608 e19631 :=
  baseFull (.red_trans e19608 e19626 e19631 (h38694 s) (h38704 s) ⟨by decide, by decide⟩)

private theorem h38706 (s : Reads G) : Core.Red G.1 G.2 e19609 e19632 :=
  baseFull (.red_app e19608 e19631 e2184 (h38705 s) ⟨by decide, by decide⟩)

private theorem h38714 (s : Reads G) : Core.Red G.1 G.2 e19632 e19636 :=
  baseFull (.red_beta e19214 e19630 e2184 e19636 (by exact plugCorrect [e2184] rfl e19630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38715 (s : Reads G) : Core.Red G.1 G.2 e19609 e19636 :=
  baseFull (.red_trans e19609 e19632 e19636 (h38706 s) (h38714 s) ⟨by decide, by decide⟩)

private theorem h38716 (s : Reads G) : Core.Red G.1 G.2 e19610 e19637 :=
  baseFull (.red_app e19609 e19636 e2207 (h38715 s) ⟨by decide, by decide⟩)

private theorem h38723 (s : Reads G) : Core.Red G.1 G.2 e19637 e19641 :=
  baseFull (.red_beta e5649 e19635 e2207 e19641 (by exact plugCorrect [e2207] rfl e19635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38724 (s : Reads G) : Core.Red G.1 G.2 e19610 e19641 :=
  baseFull (.red_trans e19610 e19637 e19641 (h38716 s) (h38723 s) ⟨by decide, by decide⟩)

private theorem h38725 (s : Reads G) : Core.Red G.1 G.2 e19611 e19642 :=
  baseFull (.red_app e19610 e19641 e19577 (h38724 s) ⟨by decide, by decide⟩)

private theorem h38726 (s : Reads G) : Core.Red G.1 G.2 e19616 e19643 :=
  baseFull (.red_app e1971 e5698 e19615 (h1765 s) ⟨by decide, by decide⟩)

private theorem h38727 (s : Reads G) : Core.Red G.1 G.2 e19627 e19644 :=
  baseFull (.red_app e19616 e19643 e5542 (h38726 s) ⟨by decide, by decide⟩)

private theorem h38728 (s : Reads G) : Core.Red G.1 G.2 e19634 e19645 :=
  baseFull (.red_app e19627 e19644 e19633 (h38727 s) ⟨by decide, by decide⟩)

private theorem h38729 (s : Reads G) : Core.Red G.1 G.2 e19641 e19646 :=
  baseFull (.red_app e19634 e19645 e19640 (h38728 s) ⟨by decide, by decide⟩)

private theorem h38730 (s : Reads G) : Core.Red G.1 G.2 e19642 e19647 :=
  baseFull (.red_app e19641 e19646 e19577 (h38729 s) ⟨by decide, by decide⟩)

private theorem h38758 (s : Reads G) : Core.Red G.1 G.2 e19643 e19660 :=
  baseFull (.red_beta e5415 e5697 e19615 e19660 (by exact plugCorrect [e19615] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38759 (s : Reads G) : Core.Red G.1 G.2 e19644 e19661 :=
  baseFull (.red_app e19643 e19660 e5542 (h38758 s) ⟨by decide, by decide⟩)

private theorem h38766 (s : Reads G) : Core.Red G.1 G.2 e19661 e19664 :=
  baseFull (.red_beta e1 e19659 e5542 e19664 (by exact plugCorrect [e5542] rfl e19659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38767 (s : Reads G) : Core.Red G.1 G.2 e19644 e19664 :=
  baseFull (.red_trans e19644 e19661 e19664 (h38759 s) (h38766 s) ⟨by decide, by decide⟩)

private theorem h38768 (s : Reads G) : Core.Red G.1 G.2 e19645 e19665 :=
  baseFull (.red_app e19644 e19664 e19633 (h38767 s) ⟨by decide, by decide⟩)

private theorem h38779 (s : Reads G) : Core.Red G.1 G.2 e19665 e19669 :=
  baseFull (.red_beta e19648 e19663 e19633 e19669 (by exact plugCorrect [e19633] rfl e19663 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38780 (s : Reads G) : Core.Red G.1 G.2 e19645 e19669 :=
  baseFull (.red_trans e19645 e19665 e19669 (h38768 s) (h38779 s) ⟨by decide, by decide⟩)

private theorem h38781 (s : Reads G) : Core.Red G.1 G.2 e19646 e19670 :=
  baseFull (.red_app e19645 e19669 e19640 (h38780 s) ⟨by decide, by decide⟩)

private theorem h38794 (s : Reads G) : Core.Red G.1 G.2 e19670 e19675 :=
  baseFull (.red_beta e19650 e19668 e19640 e19675 (by exact plugCorrect [e19640] rfl e19668 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38807 (s : Reads G) : Core.Red G.1 G.2 e19675 e19679 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e19615) (z := e19633) (s := e19673) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h38828 (s : Reads G) : Core.Red G.1 G.2 e19676 e19689 :=
  baseFull (.red_beta e5415 e5557 e19615 e19689 (by exact plugCorrect [e19615] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38829 (s : Reads G) : Core.Red G.1 G.2 e19677 e19690 :=
  baseFull (.red_app e19676 e19689 e19633 (h38828 s) ⟨by decide, by decide⟩)

private theorem h38843 (s : Reads G) : Core.Red G.1 G.2 e19690 e19695 :=
  baseFull (.red_beta e19648 e19688 e19633 e19695 (by exact plugCorrect [e19633] rfl e19688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38844 (s : Reads G) : Core.Red G.1 G.2 e19677 e19695 :=
  baseFull (.red_trans e19677 e19690 e19695 (h38829 s) (h38843 s) ⟨by decide, by decide⟩)

private theorem h38845 (s : Reads G) : Core.Red G.1 G.2 e19678 e19696 :=
  baseFull (.red_app e19677 e19695 e19673 (h38844 s) ⟨by decide, by decide⟩)

private theorem h38856 (s : Reads G) : Core.Red G.1 G.2 e19696 e19700 :=
  baseFull (.red_beta e19682 e19694 e19673 e19700 (by exact plugCorrect [e19673] rfl e19694 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38857 (s : Reads G) : Core.Red G.1 G.2 e19678 e19700 :=
  baseFull (.red_trans e19678 e19696 e19700 (h38845 s) (h38856 s) ⟨by decide, by decide⟩)

private theorem h38858 (s : Reads G) : Core.Red G.1 G.2 e19679 e19701 :=
  baseFull (.red_app e19678 e19700 e683 (h38857 s) ⟨by decide, by decide⟩)

private theorem h38864 (s : Reads G) : Core.Red G.1 G.2 e19701 e19704 :=
  baseFull (.red_beta e1 e19699 e683 e19704 (by exact plugCorrect [e683] rfl e19699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38870 (s : Reads G) : Core.Red G.1 G.2 e19702 e19707 :=
  baseFull (.red_beta e1 e19672 e683 e19707 (by exact plugCorrect [e683] rfl e19672 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38871 (s : Reads G) : Core.Red G.1 G.2 e19704 e19708 :=
  baseFull (.red_app e19702 e19707 e19703 (h38870 s) ⟨by decide, by decide⟩)

private theorem h38873 (s : Reads G) : Core.Red G.1 G.2 e19708 e19706 :=
  baseFull (.red_beta e19705 e19706 e19703 e19706 (by exact plugCorrect [e19703] rfl e19706 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38876 (s : Reads G) : Core.Red G.1 G.2 e19706 e19709 :=
  baseFull (.red_beta e1 e19639 e683 e19709 (by exact plugCorrect [e683] rfl e19639 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38883 (s : Reads G) : Core.Red G.1 G.2 e19638 e19713 :=
  baseFull (.red_beta e1 e2206 e4967 e19713 (by exact plugCorrect [e4967] rfl e2206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38884 (s : Reads G) : Core.Red G.1 G.2 e19709 e19714 :=
  baseFull (.red_app e19638 e19713 e683 (h38883 s) ⟨by decide, by decide⟩)

private theorem h38887 (s : Reads G) : Core.Red G.1 G.2 e19714 e19715 :=
  baseFull (.red_beta e1 e19712 e683 e19715 (by exact plugCorrect [e683] rfl e19712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38888 (s : Reads G) : Core.Red G.1 G.2 e19709 e19715 :=
  baseFull (.red_trans e19709 e19714 e19715 (h38884 s) (h38887 s) ⟨by decide, by decide⟩)

private theorem h38889 (s : Reads G) : Core.Red G.1 G.2 e19706 e19715 :=
  baseFull (.red_trans e19706 e19709 e19715 (h38876 s) (h38888 s) ⟨by decide, by decide⟩)

private theorem h38890 (s : Reads G) : Core.Red G.1 G.2 e19708 e19715 :=
  baseFull (.red_trans e19708 e19706 e19715 (h38873 s) (h38889 s) ⟨by decide, by decide⟩)

private theorem h38891 (s : Reads G) : Core.Red G.1 G.2 e19704 e19715 :=
  baseFull (.red_trans e19704 e19708 e19715 (h38871 s) (h38890 s) ⟨by decide, by decide⟩)

private theorem h38892 (s : Reads G) : Core.Red G.1 G.2 e19701 e19715 :=
  baseFull (.red_trans e19701 e19704 e19715 (h38864 s) (h38891 s) ⟨by decide, by decide⟩)

private theorem h38893 (s : Reads G) : Core.Red G.1 G.2 e19679 e19715 :=
  baseFull (.red_trans e19679 e19701 e19715 (h38858 s) (h38892 s) ⟨by decide, by decide⟩)

private theorem h38894 (s : Reads G) : Core.Red G.1 G.2 e19675 e19715 :=
  baseFull (.red_trans e19675 e19679 e19715 (h38807 s) (h38893 s) ⟨by decide, by decide⟩)

private theorem h38895 (s : Reads G) : Core.Red G.1 G.2 e19670 e19715 :=
  baseFull (.red_trans e19670 e19675 e19715 (h38794 s) (h38894 s) ⟨by decide, by decide⟩)

private theorem h38896 (s : Reads G) : Core.Red G.1 G.2 e19646 e19715 :=
  baseFull (.red_trans e19646 e19670 e19715 (h38781 s) (h38895 s) ⟨by decide, by decide⟩)

private theorem h38897 (s : Reads G) : Core.Red G.1 G.2 e19647 e19716 :=
  baseFull (.red_app e19646 e19715 e19577 (h38896 s) ⟨by decide, by decide⟩)

private theorem h38903 (s : Reads G) : Core.Red G.1 G.2 e19716 e19719 :=
  baseFull (.red_beta e5611 e19711 e19577 e19719 (by exact plugCorrect [e19577] rfl e19711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38904 (s : Reads G) : Core.Red G.1 G.2 e19647 e19719 :=
  baseFull (.red_trans e19647 e19716 e19719 (h38897 s) (h38903 s) ⟨by decide, by decide⟩)

private theorem h38905 (s : Reads G) : Core.Red G.1 G.2 e19719 e19720 :=
  baseFull (.red_app e2203 e2202 e19718 (h35296 s) ⟨by decide, by decide⟩)

private theorem h38914 (s : Reads G) : Core.Red G.1 G.2 e19720 e19723 :=
  baseFull (.red_beta e1 e2201 e19718 e19723 (by exact plugCorrect [e19718] rfl e2201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38915 (s : Reads G) : Core.Red G.1 G.2 e19721 e19724 :=
  baseFull (.red_app e2196 e18272 e19718 (h35318 s) ⟨by decide, by decide⟩)

private theorem h38916 (s : Reads G) : Core.Red G.1 G.2 e19722 e19725 :=
  baseFull (.red_app e19721 e19724 e2198 (h38915 s) ⟨by decide, by decide⟩)

private theorem h38917 (s : Reads G) : Core.Red G.1 G.2 e19723 e19726 :=
  baseFull (.red_app e19722 e19725 e2200 (h38916 s) ⟨by decide, by decide⟩)

private theorem h38918 (s : Reads G) : Core.Red G.1 G.2 e19724 e19727 :=
  baseFull (.red_app e18272 e18285 e19718 (h35337 s) ⟨by decide, by decide⟩)

private theorem h38930 (s : Reads G) : Core.Red G.1 G.2 e19727 e19732 :=
  baseFull (.red_beta e1 e18284 e19718 e19732 (by exact plugCorrect [e19718] rfl e18284 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38931 (s : Reads G) : Core.Red G.1 G.2 e19724 e19732 :=
  baseFull (.red_trans e19724 e19727 e19732 (h38918 s) (h38930 s) ⟨by decide, by decide⟩)

private theorem h38932 (s : Reads G) : Core.Red G.1 G.2 e19725 e19733 :=
  baseFull (.red_app e19724 e19732 e2198 (h38931 s) ⟨by decide, by decide⟩)

private theorem h38937 (s : Reads G) : Core.Red G.1 G.2 e19733 e19736 :=
  baseFull (.red_beta e18277 e19731 e2198 e19736 (by exact plugCorrect [e2198] rfl e19731 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38938 (s : Reads G) : Core.Red G.1 G.2 e19725 e19736 :=
  baseFull (.red_trans e19725 e19733 e19736 (h38932 s) (h38937 s) ⟨by decide, by decide⟩)

private theorem h38939 (s : Reads G) : Core.Red G.1 G.2 e19726 e19737 :=
  baseFull (.red_app e19725 e19736 e2200 (h38938 s) ⟨by decide, by decide⟩)

private theorem h38942 (s : Reads G) : Core.Red G.1 G.2 e19737 e19738 :=
  baseFull (.red_beta e11619 e19735 e2200 e19738 (by exact plugCorrect [e2200] rfl e19735 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38943 (s : Reads G) : Core.Red G.1 G.2 e19726 e19738 :=
  baseFull (.red_trans e19726 e19737 e19738 (h38939 s) (h38942 s) ⟨by decide, by decide⟩)

private theorem h38944 (s : Reads G) : Core.Red G.1 G.2 e19728 e19739 :=
  baseFull (.red_app e18279 e18301 e19718 (h35375 s) ⟨by decide, by decide⟩)

private theorem h38945 (s : Reads G) : Core.Red G.1 G.2 e19734 e19740 :=
  baseFull (.red_app e19728 e19739 e18293 (h38944 s) ⟨by decide, by decide⟩)

private theorem h38946 (s : Reads G) : Core.Red G.1 G.2 e19738 e19741 :=
  baseFull (.red_app e19734 e19740 e18299 (h38945 s) ⟨by decide, by decide⟩)

private theorem h38947 (s : Reads G) : Core.Red G.1 G.2 e19739 e19742 :=
  baseFull (.red_app e18301 e18317 e19718 (h35406 s) ⟨by decide, by decide⟩)

private theorem h38954 (s : Reads G) : Core.Red G.1 G.2 e19742 e19745 :=
  baseFull (.red_beta e1 e18316 e19718 e19745 (by exact plugCorrect [e19718] rfl e18316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38955 (s : Reads G) : Core.Red G.1 G.2 e19739 e19745 :=
  baseFull (.red_trans e19739 e19742 e19745 (h38947 s) (h38954 s) ⟨by decide, by decide⟩)

private theorem h38956 (s : Reads G) : Core.Red G.1 G.2 e19740 e19746 :=
  baseFull (.red_app e19739 e19745 e18293 (h38955 s) ⟨by decide, by decide⟩)

private theorem h38960 (s : Reads G) : Core.Red G.1 G.2 e19746 e19748 :=
  baseFull (.red_beta e18305 e19744 e18293 e19748 (by exact plugCorrect [e18293] rfl e19744 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38961 (s : Reads G) : Core.Red G.1 G.2 e19740 e19748 :=
  baseFull (.red_trans e19740 e19746 e19748 (h38956 s) (h38960 s) ⟨by decide, by decide⟩)

private theorem h38962 (s : Reads G) : Core.Red G.1 G.2 e19741 e19749 :=
  baseFull (.red_app e19740 e19748 e18299 (h38961 s) ⟨by decide, by decide⟩)

private theorem h38965 (s : Reads G) : Core.Red G.1 G.2 e19749 e19750 :=
  baseFull (.red_beta e18307 e19747 e18299 e19750 (by exact plugCorrect [e18299] rfl e19747 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38968 (s : Reads G) : Core.Red G.1 G.2 e19577 e19180 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e683) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1948 s))

private theorem h38969 (s : Reads G) : Core.Red G.1 G.2 e19577 e19169 :=
  baseFull (.red_trans e19577 e19180 e19169 (h38968 s) (h37614 s) ⟨by decide, by decide⟩)

private theorem h38970 (s : Reads G) : Core.Red G.1 G.2 e19717 e19167 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19577 e19169 e19167 (.inr (h38969 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e19167,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e19167,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h38971 (s : Reads G) : Core.Red G.1 G.2 e19718 e19751 :=
  baseFull (.red_app e19717 e19167 e4967 (h38970 s) ⟨by decide, by decide⟩)

private theorem h38972 (s : Reads G) : Core.Red G.1 G.2 e19751 e19752 :=
  baseFull (.red_app e19167 e19186 e4967 (h37628 s) ⟨by decide, by decide⟩)

private theorem h38973 (s : Reads G) : Core.Red G.1 G.2 e19752 e19753 :=
  baseFull (.red_app e19186 e19196 e4967 (h37645 s) ⟨by decide, by decide⟩)

private theorem h38979 (s : Reads G) : Core.Red G.1 G.2 e19753 e19757 :=
  baseFull (.red_beta e1 e19195 e4967 e19757 (by exact plugCorrect [e4967] rfl e19195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38980 (s : Reads G) : Core.Red G.1 G.2 e19752 e19757 :=
  baseFull (.red_trans e19752 e19753 e19757 (h38973 s) (h38979 s) ⟨by decide, by decide⟩)

private theorem h38981 (s : Reads G) : Core.Red G.1 G.2 e19754 e19758 :=
  baseFull (.red_app e19602 e19607 e339 (h38666 s) ⟨by decide, by decide⟩)

private theorem h38982 (s : Reads G) : Core.Red G.1 G.2 e19755 e19759 :=
  baseFull (.red_app e19754 e19758 e2184 (h38981 s) ⟨by decide, by decide⟩)

private theorem h38983 (s : Reads G) : Core.Red G.1 G.2 e19756 e19760 :=
  baseFull (.red_app e19755 e19759 e2207 (h38982 s) ⟨by decide, by decide⟩)

private theorem h38984 (s : Reads G) : Core.Red G.1 G.2 e19757 e19761 :=
  baseFull (.red_app e19756 e19760 e5462 (h38983 s) ⟨by decide, by decide⟩)

private theorem h38985 (s : Reads G) : Core.Red G.1 G.2 e19758 e19762 :=
  baseFull (.red_app e19607 e19625 e339 (h38693 s) ⟨by decide, by decide⟩)

private theorem h38994 (s : Reads G) : Core.Red G.1 G.2 e19762 e19767 :=
  baseFull (.red_beta e1 e19624 e339 e19767 (by exact plugCorrect [e339] rfl e19624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h38995 (s : Reads G) : Core.Red G.1 G.2 e19758 e19767 :=
  baseFull (.red_trans e19758 e19762 e19767 (h38985 s) (h38994 s) ⟨by decide, by decide⟩)

private theorem h38996 (s : Reads G) : Core.Red G.1 G.2 e19759 e19768 :=
  baseFull (.red_app e19758 e19767 e2184 (h38995 s) ⟨by decide, by decide⟩)

private theorem h39001 (s : Reads G) : Core.Red G.1 G.2 e19768 e19771 :=
  baseFull (.red_beta e19214 e19766 e2184 e19771 (by exact plugCorrect [e2184] rfl e19766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39002 (s : Reads G) : Core.Red G.1 G.2 e19759 e19771 :=
  baseFull (.red_trans e19759 e19768 e19771 (h38996 s) (h39001 s) ⟨by decide, by decide⟩)

private theorem h39003 (s : Reads G) : Core.Red G.1 G.2 e19760 e19772 :=
  baseFull (.red_app e19759 e19771 e2207 (h39002 s) ⟨by decide, by decide⟩)

private theorem h39006 (s : Reads G) : Core.Red G.1 G.2 e19772 e19773 :=
  baseFull (.red_beta e5649 e19770 e2207 e19773 (by exact plugCorrect [e2207] rfl e19770 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39007 (s : Reads G) : Core.Red G.1 G.2 e19760 e19773 :=
  baseFull (.red_trans e19760 e19772 e19773 (h39003 s) (h39006 s) ⟨by decide, by decide⟩)

private theorem h39008 (s : Reads G) : Core.Red G.1 G.2 e19761 e19774 :=
  baseFull (.red_app e19760 e19773 e5462 (h39007 s) ⟨by decide, by decide⟩)

private theorem h39009 (s : Reads G) : Core.Red G.1 G.2 e19763 e19775 :=
  baseFull (.red_app e19616 e19643 e339 (h38726 s) ⟨by decide, by decide⟩)

private theorem h39010 (s : Reads G) : Core.Red G.1 G.2 e19769 e19776 :=
  baseFull (.red_app e19763 e19775 e19633 (h39009 s) ⟨by decide, by decide⟩)

private theorem h39011 (s : Reads G) : Core.Red G.1 G.2 e19773 e19777 :=
  baseFull (.red_app e19769 e19776 e19640 (h39010 s) ⟨by decide, by decide⟩)

private theorem h39012 (s : Reads G) : Core.Red G.1 G.2 e19774 e19778 :=
  baseFull (.red_app e19773 e19777 e5462 (h39011 s) ⟨by decide, by decide⟩)

private theorem h39013 (s : Reads G) : Core.Red G.1 G.2 e19775 e19779 :=
  baseFull (.red_app e19643 e19660 e339 (h38758 s) ⟨by decide, by decide⟩)

private theorem h39020 (s : Reads G) : Core.Red G.1 G.2 e19779 e19782 :=
  baseFull (.red_beta e1 e19659 e339 e19782 (by exact plugCorrect [e339] rfl e19659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39021 (s : Reads G) : Core.Red G.1 G.2 e19775 e19782 :=
  baseFull (.red_trans e19775 e19779 e19782 (h39013 s) (h39020 s) ⟨by decide, by decide⟩)

private theorem h39022 (s : Reads G) : Core.Red G.1 G.2 e19776 e19783 :=
  baseFull (.red_app e19775 e19782 e19633 (h39021 s) ⟨by decide, by decide⟩)

private theorem h39026 (s : Reads G) : Core.Red G.1 G.2 e19783 e19785 :=
  baseFull (.red_beta e19648 e19781 e19633 e19785 (by exact plugCorrect [e19633] rfl e19781 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39027 (s : Reads G) : Core.Red G.1 G.2 e19776 e19785 :=
  baseFull (.red_trans e19776 e19783 e19785 (h39022 s) (h39026 s) ⟨by decide, by decide⟩)

private theorem h39028 (s : Reads G) : Core.Red G.1 G.2 e19777 e19786 :=
  baseFull (.red_app e19776 e19785 e19640 (h39027 s) ⟨by decide, by decide⟩)

private theorem h39031 (s : Reads G) : Core.Red G.1 G.2 e19786 e19787 :=
  baseFull (.red_beta e19650 e19784 e19640 e19787 (by exact plugCorrect [e19640] rfl e19784 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39038 (s : Reads G) : Core.Red G.1 G.2 e19787 e19790 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e19615) (z := e19633) (s := e19673) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h39042 (s : Reads G) : Core.Red G.1 G.2 e19788 e19792 :=
  baseFull (.red_beta e5415 e5777 e19615 e19792 (by exact plugCorrect [e19615] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39043 (s : Reads G) : Core.Red G.1 G.2 e19789 e19793 :=
  baseFull (.red_app e19788 e19792 e19633 (h39042 s) ⟨by decide, by decide⟩)

private theorem h39045 (s : Reads G) : Core.Red G.1 G.2 e19793 e19794 :=
  baseFull (.red_beta e19648 e19791 e19633 e19794 (by exact plugCorrect [e19633] rfl e19791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39046 (s : Reads G) : Core.Red G.1 G.2 e19789 e19794 :=
  baseFull (.red_trans e19789 e19793 e19794 (h39043 s) (h39045 s) ⟨by decide, by decide⟩)

private theorem h39047 (s : Reads G) : Core.Red G.1 G.2 e19790 e19795 :=
  baseFull (.red_app e19789 e19794 e19673 (h39046 s) ⟨by decide, by decide⟩)

private theorem h39049 (s : Reads G) : Core.Red G.1 G.2 e19795 e19633 :=
  baseFull (.red_beta e19682 e19633 e19673 e19633 (by exact plugCorrect [e19673] rfl e19633 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39052 (s : Reads G) : Core.Red G.1 G.2 e19633 e19796 :=
  baseFull (.red_beta e1 e2183 e4967 e19796 (by exact plugCorrect [e4967] rfl e2183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39053 (s : Reads G) : Core.Red G.1 G.2 e19795 e19796 :=
  baseFull (.red_trans e19795 e19633 e19796 (h39049 s) (h39052 s) ⟨by decide, by decide⟩)

private theorem h39054 (s : Reads G) : Core.Red G.1 G.2 e19790 e19796 :=
  baseFull (.red_trans e19790 e19795 e19796 (h39047 s) (h39053 s) ⟨by decide, by decide⟩)

private theorem h39055 (s : Reads G) : Core.Red G.1 G.2 e19787 e19796 :=
  baseFull (.red_trans e19787 e19790 e19796 (h39038 s) (h39054 s) ⟨by decide, by decide⟩)

private theorem h39056 (s : Reads G) : Core.Red G.1 G.2 e19786 e19796 :=
  baseFull (.red_trans e19786 e19787 e19796 (h39031 s) (h39055 s) ⟨by decide, by decide⟩)

private theorem h39057 (s : Reads G) : Core.Red G.1 G.2 e19777 e19796 :=
  baseFull (.red_trans e19777 e19786 e19796 (h39028 s) (h39056 s) ⟨by decide, by decide⟩)

private theorem h39058 (s : Reads G) : Core.Red G.1 G.2 e19778 e19797 :=
  baseFull (.red_app e19777 e19796 e5462 (h39057 s) ⟨by decide, by decide⟩)

private theorem h39060 (s : Reads G) : Core.Red G.1 G.2 e19797 e4967 :=
  baseFull (.red_beta e2182 e4967 e5462 e4967 (by exact plugCorrect [e5462] rfl e4967 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39061 (s : Reads G) : Core.Red G.1 G.2 e19778 e4967 :=
  baseFull (.red_trans e19778 e19797 e4967 (h39058 s) (h39060 s) ⟨by decide, by decide⟩)

private theorem h39062 (s : Reads G) : Core.Red G.1 G.2 e19774 e4967 :=
  baseFull (.red_trans e19774 e19778 e4967 (h39012 s) (h39061 s) ⟨by decide, by decide⟩)

private theorem h39063 (s : Reads G) : Core.Red G.1 G.2 e19761 e4967 :=
  baseFull (.red_trans e19761 e19774 e4967 (h39008 s) (h39062 s) ⟨by decide, by decide⟩)

private theorem h39064 (s : Reads G) : Core.Red G.1 G.2 e19757 e4967 :=
  baseFull (.red_trans e19757 e19761 e4967 (h38984 s) (h39063 s) ⟨by decide, by decide⟩)

private theorem h39065 (s : Reads G) : Core.Red G.1 G.2 e19752 e4967 :=
  baseFull (.red_trans e19752 e19757 e4967 (h38980 s) (h39064 s) ⟨by decide, by decide⟩)

private theorem h39066 (s : Reads G) : Core.Red G.1 G.2 e19751 e4967 :=
  baseFull (.red_trans e19751 e19752 e4967 (h38972 s) (h39065 s) ⟨by decide, by decide⟩)

private theorem h39067 (s : Reads G) : Core.Red G.1 G.2 e19718 e4967 :=
  baseFull (.red_trans e19718 e19751 e4967 (h38971 s) (h39066 s) ⟨by decide, by decide⟩)

private theorem h39070 (s : Reads G) : Core.Red G.1 G.2 e19750 e18378 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e18278) (z := e18293) (s := e18330) (mj := e19718) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h39067 s)) (h2915 s)

private theorem h39071 (s : Reads G) : Core.Red G.1 G.2 e19750 e4964 :=
  baseFull (.red_trans e19750 e18378 e4964 (h39070 s) (h35631 s) ⟨by decide, by decide⟩)

private theorem h39072 (s : Reads G) : Core.Red G.1 G.2 e19749 e4964 :=
  baseFull (.red_trans e19749 e19750 e4964 (h38965 s) (h39071 s) ⟨by decide, by decide⟩)

private theorem h39073 (s : Reads G) : Core.Red G.1 G.2 e19741 e4964 :=
  baseFull (.red_trans e19741 e19749 e4964 (h38962 s) (h39072 s) ⟨by decide, by decide⟩)

private theorem h39074 (s : Reads G) : Core.DefEq G.1 G.2 e19741 e4964 true :=
  baseFull (.defeq_red e19741 e4964 e4964 true true false (h39073 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4964 [] (Spine.spine_head e4964 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39075 (s : Reads G) : Core.DefEq G.1 G.2 e19738 e4964 true :=
  baseFull (.defeq_red e19738 e19741 e4964 true true true (h38946 s) (fun _ => h39074 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39076 (s : Reads G) : Core.DefEq G.1 G.2 e19726 e4964 true :=
  baseFull (.defeq_red e19726 e19738 e4964 true true true (h38943 s) (fun _ => h39075 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39077 (s : Reads G) : Core.DefEq G.1 G.2 e19723 e4964 true :=
  baseFull (.defeq_red e19723 e19726 e4964 true true true (h38917 s) (fun _ => h39076 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39078 (s : Reads G) : Core.DefEq G.1 G.2 e19720 e4964 true :=
  baseFull (.defeq_red e19720 e19723 e4964 true true true (h38914 s) (fun _ => h39077 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39079 (s : Reads G) : Core.DefEq G.1 G.2 e19719 e4964 true :=
  baseFull (.defeq_red e19719 e19720 e4964 true true true (h38905 s) (fun _ => h39078 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39080 (s : Reads G) : Core.DefEq G.1 G.2 e19647 e4964 true :=
  baseFull (.defeq_red e19647 e19719 e4964 true true true (h38904 s) (fun _ => h39079 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39081 (s : Reads G) : Core.DefEq G.1 G.2 e19642 e4964 true :=
  baseFull (.defeq_red e19642 e19647 e4964 true true true (h38730 s) (fun _ => h39080 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39082 (s : Reads G) : Core.DefEq G.1 G.2 e19611 e4964 true :=
  baseFull (.defeq_red e19611 e19642 e4964 true true true (h38725 s) (fun _ => h39081 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39083 (s : Reads G) : Core.DefEq G.1 G.2 e19606 e4964 true :=
  baseFull (.defeq_red e19606 e19611 e4964 true true true (h38670 s) (fun _ => h39082 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39084 (s : Reads G) : Core.DefEq G.1 G.2 e19591 e4964 true :=
  baseFull (.defeq_red e19591 e19606 e4964 true true true (h38665 s) (fun _ => h39083 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39085 (s : Reads G) : Core.DefEq G.1 G.2 e19588 e4964 true :=
  baseFull (.defeq_red e19588 e19591 e4964 true true true (h38634 s) (fun _ => h39084 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39086 (s : Reads G) : Core.DefEq G.1 G.2 e19566 e4964 true :=
  baseFull (.defeq_red e19566 e19588 e4964 true true true (h38631 s) (fun _ => h39085 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39087 (s : Reads G) : Core.DefEq G.1 G.2 e19557 e4964 true :=
  baseFull (.defeq_red e19557 e19566 e4964 true true true (h38576 s) (fun _ => h39086 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39088 (s : Reads G) : Core.DefEq G.1 G.2 e19554 e4964 true :=
  baseFull (.defeq_red e19554 e19557 e4964 true true true (h38558 s) (fun _ => h39087 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39089 (s : Reads G) : Core.DefEq G.1 G.2 e19548 e4964 true :=
  baseFull (.defeq_red e19548 e19554 e4964 true true true (h38555 s) (fun _ => h39088 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39090 (s : Reads G) : Core.DefEq G.1 G.2 e19546 e4964 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19546 e4964 e4964 e4964 [e4967,e3454] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => relax (h39089 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (fun _ => h37782 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h39091 (s : Reads G) : Core.DefEq G.1 G.2 e4964 e19546 false :=
  baseFull (.defeq_symm e4964 e19546 false false (h39090 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39092 (s : Reads G) : Core.DefEq G.1 G.2 e19236 e19546 false :=
  baseFull (.defeq_red e19236 e4964 e19546 false false true (h37771 s) (fun _ => h39091 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39093 (s : Reads G) : Core.DefEq G.1 G.2 e19233 e19546 false :=
  baseFull (.defeq_red e19233 e19236 e19546 false false true (h37716 s) (fun _ => h39092 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39094 (s : Reads G) : Core.DefEq G.1 G.2 e19212 e19546 false :=
  baseFull (.defeq_red e19212 e19233 e19546 false false true (h37713 s) (fun _ => h39093 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39095 (s : Reads G) : Core.DefEq G.1 G.2 e19202 e19546 false :=
  baseFull (.defeq_red e19202 e19212 e19546 false false true (h37668 s) (fun _ => h39094 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39096 (s : Reads G) : Core.DefEq G.1 G.2 e19187 e19546 false :=
  baseFull (.defeq_red e19187 e19202 e19546 false false true (h37656 s) (fun _ => h39095 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39097 (s : Reads G) : Core.DefEq G.1 G.2 e19184 e19546 false :=
  baseFull (.defeq_red e19184 e19187 e19546 false false true (h37629 s) (fun _ => h39096 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39098 (s : Reads G) : Core.DefEq G.1 G.2 e19159 e19546 false :=
  baseFull (.defeq_red e19159 e19184 e19546 false false true (h37624 s) (fun _ => h39097 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39099 (s : Reads G) : Core.DefEq G.1 G.2 e19150 e19546 false :=
  baseFull (.defeq_red e19150 e19159 e19546 false false true (h37561 s) (fun _ => h39098 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39100 (s : Reads G) : Core.DefEq G.1 G.2 e19147 e19546 false :=
  baseFull (.defeq_red e19147 e19150 e19546 false false true (h37543 s) (fun _ => h39099 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39101 (s : Reads G) : Core.DefEq G.1 G.2 e19141 e19546 false :=
  baseFull (.defeq_red e19141 e19147 e19546 false false true (h37540 s) (fun _ => h39100 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39102 (s : Reads G) : Core.DefEq G.1 G.2 e19139 e19546 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19139 e19546 e19546 e19546 [e4964,e339] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => h39101 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h39103 (s : Reads G) : Core.DefEq G.1 G.2 e19138 e19546 false :=
  baseFull (.defeq_red e19138 e19139 e19546 false false true (h37521 s) (fun _ => h39102 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39104 (s : Reads G) : Core.DefEq G.1 G.2 e19546 e19138 false :=
  baseFull (.defeq_symm e19546 e19138 false false (h39103 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39105 (s : Reads G) : Core.DefEq G.1 G.2 e19545 e19138 false :=
  baseFull (.defeq_red e19545 e19546 e19138 false false true (h38538 s) (fun _ => h39104 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39106 (s : Reads G) : Core.DefEq G.1 G.2 e19543 e19138 false :=
  baseFull (.defeq_red e19543 e19545 e19138 false false true (h38536 s) (fun _ => h39105 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39107 (s : Reads G) : Core.DefEq G.1 G.2 e19138 e19543 false :=
  baseFull (.defeq_symm e19138 e19543 false false (h39106 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39108 (s : Reads G) : Core.DefEq G.1 G.2 e19133 e19543 false :=
  baseFull (.defeq_red e19133 e19138 e19543 false false true (h37512 s) (fun _ => h39107 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39109 (s : Reads G) : Core.DefEq G.1 G.2 e19127 e19543 false :=
  baseFull (.defeq_red e19127 e19133 e19543 false false true (h37502 s) (fun _ => h39108 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39110 (s : Reads G) : Core.DefEq G.1 G.2 e19543 e19127 false :=
  baseFull (.defeq_symm e19543 e19127 false false (h39109 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39111 (s : Reads G) : Core.DefEq G.1 G.2 e19541 e19127 false :=
  baseFull (.defeq_red e19541 e19543 e19127 false false true (h38534 s) (fun _ => h39110 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39112 (s : Reads G) : Core.DefEq G.1 G.2 e19535 e19127 false :=
  baseFull (.defeq_red e19535 e19541 e19127 false false true (h38532 s) (fun _ => h39111 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39113 (s : Reads G) : Core.DefEq G.1 G.2 e19127 e19535 false :=
  baseFull (.defeq_symm e19127 e19535 false false (h39112 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39114 (s : Reads G) : Core.DefEq G.1 G.2 e19087 e19535 false :=
  baseFull (.defeq_red e19087 e19127 e19535 false false true (h37494 s) (fun _ => h39113 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39115 (s : Reads G) : Core.DefEq G.1 G.2 e19075 e19535 false :=
  baseFull (.defeq_red e19075 e19087 e19535 false false true (h37426 s) (fun _ => h39114 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39116 (s : Reads G) : Core.DefEq G.1 G.2 e19535 e19075 false :=
  baseFull (.defeq_symm e19535 e19075 false false (h39115 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39117 (s : Reads G) : Core.DefEq G.1 G.2 e19533 e19075 false :=
  baseFull (.defeq_red e19533 e19535 e19075 false false true (h38518 s) (fun _ => h39116 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39118 (s : Reads G) : Core.DefEq G.1 G.2 e19506 e19075 false :=
  baseFull (.defeq_red e19506 e19533 e19075 false false true (h38516 s) (fun _ => h39117 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39119 (s : Reads G) : Core.DefEq G.1 G.2 e19075 e19506 false :=
  baseFull (.defeq_symm e19075 e19506 false false (h39118 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39120 (s : Reads G) : Core.DefEq G.1 G.2 e19027 e19506 false :=
  baseFull (.defeq_red e19027 e19075 e19506 false false true (h37402 s) (fun _ => h39119 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39127 (s : Reads G) : Core.DefEq G.1 G.2 e19531 e19530 false :=
  baseFull (.defeq_app e19529 e19027 e19529 e19506 false false (fun h => (h rfl).elim) (fun _ => h39120 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19506,e19027]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19506,e19506]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h39128 (s : Reads G) : Core.DefEq G.1 G.2 e19521 e19530 false :=
  baseFull (.defeq_red e19521 e19531 e19530 false false true (h38514 s) (fun _ => h39127 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39129 (s : Reads G) : Core.DefEq G.1 G.2 e19530 e19521 false :=
  baseFull (.defeq_symm e19530 e19521 false false (h39128 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39131 (s : Reads G) : Core.Check G.1 G.2 e19508 e19527 :=
  baseFull (.check_app_open e19505 e19507 e19528 e19521 e19527 e19530 e19527 (h38498 s) (.inl rfl) (h38507 s) (fun _ => h39129 s) s.eager39131 (by exact plugCorrect [e19507] rfl e19527 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39177 (s : Reads G) : Core.Check G.1 G.2 e3469 e19815 :=
  baseFull (.check_const 954 2 0 [(Level.succ Level.zero),(Level.succ Level.zero)] e3468 e19815 rfl s.c146 (by lv) ⟨by decide, by decide⟩)

private theorem h39188 (s : Reads G) : Core.Check G.1 G.2 e3470 e19820 :=
  baseFull (.check_app e3469 e1 e19815 e0 e19814 e0 e19820 (h39177 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39198 (s : Reads G) : Core.Check G.1 G.2 e3471 e19826 :=
  baseFull (.check_app e3470 e1 e19820 e0 e19819 e0 e19826 (h39188 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19819 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39199 (s : Reads G) : Core.Check G.1 G.2 e19509 e36 :=
  baseFull (.check_app e2218 e4967 e334 e1 e36 e1 e36 (h20383 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39201 (s : Reads G) : Core.Check G.1 G.2 e19798 e1 :=
  baseFull (.check_app e19509 e5262 e36 e1 e1 e1 e1 (h39199 s) (.inl rfl) (h999 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5262] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39220 (s : Reads G) : Core.Check G.1 G.2 e19799 e19834 :=
  baseFull (.check_app e3471 e19798 e19826 e1 e19825 e1 e19834 (h39198 s) (.inl rfl) (h39201 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19798] rfl e19825 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39229 (s : Reads G) : Core.Check G.1 G.2 e19800 e19839 :=
  baseFull (.check_app e19799 e19257 e19834 e1 e19833 e1 e19839 (h39220 s) (.inl rfl) (h37847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19257] rfl e19833 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39241 (s : Reads G) : Core.Check G.1 G.2 e19801 e19843 :=
  baseFull (.check_app e19800 e2203 e19839 e36 e19838 e36 e19843 (h39229 s) (.inl rfl) (h35056 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2203] rfl e19838 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39242 (s : Reads G) : Core.Check G.1 G.2 e19804 e19503 :=
  baseFull (.check_fvar 2 e19503 ⟨by decide, by decide⟩)

private theorem h39243 (s : Reads G) : Core.Red G.1 G.2 e19501 e19844 :=
  baseFull (.red_app e19496 e19532 e4974 (h38515 s) ⟨by decide, by decide⟩)

private theorem h39244 (s : Reads G) : Core.Red G.1 G.2 e19844 e19845 :=
  baseFull (.red_app e19532 e19534 e4974 (h38517 s) ⟨by decide, by decide⟩)

private theorem h39245 (s : Reads G) : Core.Red G.1 G.2 e19845 e19846 :=
  baseFull (.red_app e19534 e19539 e4974 (h38525 s) ⟨by decide, by decide⟩)

private theorem h39248 (s : Reads G) : Core.Red G.1 G.2 e19846 e19847 :=
  baseFull (.red_beta e1 e19538 e4974 e19847 (by exact plugCorrect [e4974] rfl e19538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39249 (s : Reads G) : Core.Red G.1 G.2 e19845 e19847 :=
  baseFull (.red_trans e19845 e19846 e19847 (h39245 s) (h39248 s) ⟨by decide, by decide⟩)

private theorem h39250 (s : Reads G) : Core.Red G.1 G.2 e19847 e19848 :=
  baseFull (.red_app e19537 e19542 e4974 (h38533 s) ⟨by decide, by decide⟩)

private theorem h39251 (s : Reads G) : Core.Red G.1 G.2 e19848 e19849 :=
  baseFull (.red_app e19542 e19544 e4974 (h38535 s) ⟨by decide, by decide⟩)

private theorem h39252 (s : Reads G) : Core.Red G.1 G.2 e19849 e19850 :=
  baseFull (.red_app e19544 e19509 e4974 (h38537 s) ⟨by decide, by decide⟩)

private theorem h39253 (s : Reads G) : Core.DefEq G.1 G.2 e19850 e19798 false :=
  baseFull (.defeq_app_ev e19509 e4974 e19509 e5262 e19850 e19798 false false (fun h => (h rfl).elim) (fun _ => h2131 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43]), (by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h39254 (s : Reads G) : Core.DefEq G.1 G.2 e19849 e19798 false :=
  baseFull (.defeq_red e19849 e19850 e19798 false false true (h39252 s) (fun _ => h39253 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39255 (s : Reads G) : Core.DefEq G.1 G.2 e19848 e19798 false :=
  baseFull (.defeq_red e19848 e19849 e19798 false false true (h39251 s) (fun _ => h39254 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39256 (s : Reads G) : Core.DefEq G.1 G.2 e19847 e19798 false :=
  baseFull (.defeq_red e19847 e19848 e19798 false false true (h39250 s) (fun _ => h39255 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39257 (s : Reads G) : Core.DefEq G.1 G.2 e19845 e19798 false :=
  baseFull (.defeq_red e19845 e19847 e19798 false false true (h39249 s) (fun _ => h39256 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39258 (s : Reads G) : Core.DefEq G.1 G.2 e19844 e19798 false :=
  baseFull (.defeq_red e19844 e19845 e19798 false false true (h39244 s) (fun _ => h39257 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39259 (s : Reads G) : Core.DefEq G.1 G.2 e19501 e19798 false :=
  baseFull (.defeq_red e19501 e19844 e19798 false false true (h39243 s) (fun _ => h39258 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h39264 (s : Reads G) : Core.DefEq G.1 G.2 e19502 e19827 false :=
  baseFull (.defeq_app e839 e19501 e839 e19798 false false (fun h => (h rfl).elim) (fun _ => h39259 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19501]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19798]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h39269 (s : Reads G) : Core.DefEq G.1 G.2 e19503 e19835 false :=
  baseFull (.defeq_app e19502 e18995 e19827 e19257 false false (fun _ => h39264 s) (fun _ => h38348 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19501,e18995]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19798,e19257]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h39271 (s : Reads G) : Core.Check G.1 G.2 e19805 e19842 :=
  baseFull (.check_app_open e19801 e19804 e19843 e19835 e19842 e19503 e19842 (h39241 s) (.inl rfl) (h39242 s) (fun _ => h39269 s) trivial (by exact plugCorrect [e19804] rfl e19842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39273 (s : Reads G) : Core.Check G.1 G.2 e19803 e19851 :=
  baseFull (.check_lam e19503 e19802 e19805 e19842 e19842 e9 2 Level.zero (by decide) (by exact plugCorrect [e19804] rfl e19802 0 (by decide)) (h38446 s) (.inl rfl) (h39271 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h39291 (s : Reads G) : Core.Check G.1 G.2 e19516 e19857 :=
  baseFull (.check_lam e1 e19515 e19803 e19851 e19856 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e19515 0 (by decide)) (h1 s) (.inl rfl) (h39273 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h39302 (s : Reads G) : Core.Red G.1 G.2 e19858 e19503 :=
  baseFull (.red_beta e1 e19499 e4972 e19503 (by exact plugCorrect [e4972] rfl e19499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39303 (s : Reads G) : Core.DefEq G.1 G.2 e19858 e19503 true :=
  baseFull (.defeq_red e19858 e19503 e19503 true true false (h39302 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19501,e18995]) s.elim43 s.plain43) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39304 (s : Reads G) : Core.DefEq G.1 G.2 e19503 e19858 true :=
  baseFull (.defeq_symm e19503 e19858 true true (h39303 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h39313 (s : Reads G) : Core.Red G.1 G.2 e19859 e19863 :=
  baseFull (.red_beta e1 e19499 e4974 e19863 (by exact plugCorrect [e4974] rfl e19499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39314 (s : Reads G) : Core.Red G.1 G.2 e19861 e19864 :=
  baseFull (.red_app e19496 e19532 e5887 (h38515 s) ⟨by decide, by decide⟩)

private theorem h39315 (s : Reads G) : Core.Red G.1 G.2 e19864 e19865 :=
  baseFull (.red_app e19532 e19534 e5887 (h38517 s) ⟨by decide, by decide⟩)

private theorem h39316 (s : Reads G) : Core.Red G.1 G.2 e19865 e19866 :=
  baseFull (.red_app e19534 e19539 e5887 (h38525 s) ⟨by decide, by decide⟩)

private theorem h39319 (s : Reads G) : Core.Red G.1 G.2 e19866 e19867 :=
  baseFull (.red_beta e1 e19538 e5887 e19867 (by exact plugCorrect [e5887] rfl e19538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39320 (s : Reads G) : Core.Red G.1 G.2 e19865 e19867 :=
  baseFull (.red_trans e19865 e19866 e19867 (h39316 s) (h39319 s) ⟨by decide, by decide⟩)

private theorem h39321 (s : Reads G) : Core.Red G.1 G.2 e19867 e19868 :=
  baseFull (.red_app e19537 e19542 e5887 (h38533 s) ⟨by decide, by decide⟩)

private theorem h39322 (s : Reads G) : Core.Red G.1 G.2 e19868 e19869 :=
  baseFull (.red_app e19542 e19544 e5887 (h38535 s) ⟨by decide, by decide⟩)

private theorem h39323 (s : Reads G) : Core.Red G.1 G.2 e19869 e19870 :=
  baseFull (.red_app e19544 e19509 e5887 (h38537 s) ⟨by decide, by decide⟩)

private theorem h39326 (s : Reads G) : Core.Red G.1 G.2 e19871 e19872 :=
  baseFull (.red_app e19547 e19550 e5887 (h38546 s) ⟨by decide, by decide⟩)

private theorem h39333 (s : Reads G) : Core.Red G.1 G.2 e19872 e19875 :=
  baseFull (.red_beta e1 e19549 e5887 e19875 (by exact plugCorrect [e5887] rfl e19549 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39334 (s : Reads G) : Core.Red G.1 G.2 e19871 e19875 :=
  baseFull (.red_trans e19871 e19872 e19875 (h39326 s) (h39333 s) ⟨by decide, by decide⟩)

private theorem h39335 (s : Reads G) : Core.Red G.1 G.2 e19873 e19876 :=
  baseFull (.red_app e435 e5428 e5887 (h1204 s) ⟨by decide, by decide⟩)

private theorem h39336 (s : Reads G) : Core.Red G.1 G.2 e19874 e19877 :=
  baseFull (.red_app e19873 e19876 e2213 (h39335 s) ⟨by decide, by decide⟩)

private theorem h39337 (s : Reads G) : Core.Red G.1 G.2 e19875 e19878 :=
  baseFull (.red_app e19874 e19877 e4967 (h39336 s) ⟨by decide, by decide⟩)

private theorem h39338 (s : Reads G) : Core.Red G.1 G.2 e19876 e19879 :=
  baseFull (.red_app e5428 e5440 e5887 (h1229 s) ⟨by decide, by decide⟩)

private theorem h39347 (s : Reads G) : Core.Red G.1 G.2 e19879 e19883 :=
  baseFull (.red_beta e1 e5439 e5887 e19883 (by exact plugCorrect [e5887] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39348 (s : Reads G) : Core.Red G.1 G.2 e19876 e19883 :=
  baseFull (.red_trans e19876 e19879 e19883 (h39338 s) (h39347 s) ⟨by decide, by decide⟩)

private theorem h39349 (s : Reads G) : Core.Red G.1 G.2 e19877 e19884 :=
  baseFull (.red_app e19876 e19883 e2213 (h39348 s) ⟨by decide, by decide⟩)

private theorem h39353 (s : Reads G) : Core.Red G.1 G.2 e19884 e19886 :=
  baseFull (.red_beta e5434 e19882 e2213 e19886 (by exact plugCorrect [e2213] rfl e19882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39354 (s : Reads G) : Core.Red G.1 G.2 e19877 e19886 :=
  baseFull (.red_trans e19877 e19884 e19886 (h39349 s) (h39353 s) ⟨by decide, by decide⟩)

private theorem h39355 (s : Reads G) : Core.Red G.1 G.2 e19878 e19887 :=
  baseFull (.red_app e19877 e19886 e4967 (h39354 s) ⟨by decide, by decide⟩)

private theorem h39356 (s : Reads G) : Core.Red G.1 G.2 e19880 e19888 :=
  baseFull (.red_app e5435 e5482 e5887 (h1295 s) ⟨by decide, by decide⟩)

private theorem h39357 (s : Reads G) : Core.Red G.1 G.2 e19885 e19889 :=
  baseFull (.red_app e19880 e19888 e2213 (h39356 s) ⟨by decide, by decide⟩)

private theorem h39358 (s : Reads G) : Core.Red G.1 G.2 e19888 e19890 :=
  baseFull (.red_app e5482 e5509 e5887 (h1345 s) ⟨by decide, by decide⟩)

private theorem h39362 (s : Reads G) : Core.Red G.1 G.2 e19890 e19892 :=
  baseFull (.red_beta e1 e5508 e5887 e19892 (by exact plugCorrect [e5887] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39363 (s : Reads G) : Core.Red G.1 G.2 e19888 e19892 :=
  baseFull (.red_trans e19888 e19890 e19892 (h39358 s) (h39362 s) ⟨by decide, by decide⟩)

private theorem h39364 (s : Reads G) : Core.Red G.1 G.2 e19889 e19893 :=
  baseFull (.red_app e19888 e19892 e2213 (h39363 s) ⟨by decide, by decide⟩)

private theorem h39367 (s : Reads G) : Core.Red G.1 G.2 e19893 e19894 :=
  baseFull (.red_beta e5434 e19891 e2213 e19894 (by exact plugCorrect [e2213] rfl e19891 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39372 (s : Reads G) : Core.Red G.1 G.2 e19894 e19895 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e5887) (ts := []) (x := e4974) (safe := e4974) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h13895 s)

private theorem h39373 (s : Reads G) : Core.Red G.1 G.2 e19895 e19896 :=
  baseFull (.red_app e19330 e19342 e4974 (h37979 s) ⟨by decide, by decide⟩)

private theorem h39379 (s : Reads G) : Core.Red G.1 G.2 e19896 e19898 :=
  baseFull (.red_beta e1 e19341 e4974 e19898 (by exact plugCorrect [e4974] rfl e19341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39404 (s : Reads G) : Core.Red G.1 G.2 e19897 e19908 :=
  baseFull (.red_beta e1 e19175 e4974 e19908 (by exact plugCorrect [e4974] rfl e19175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39405 (s : Reads G) : Core.Red G.1 G.2 e19898 e19909 :=
  baseFull (.red_app e19897 e19908 e19328 (h39404 s) ⟨by decide, by decide⟩)

private theorem h39413 (s : Reads G) : Core.Red G.1 G.2 e19909 e19912 :=
  baseFull (.red_beta e19900 e19907 e19328 e19912 (by exact plugCorrect [e19328] rfl e19907 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39414 (s : Reads G) : Core.Red G.1 G.2 e19898 e19912 :=
  baseFull (.red_trans e19898 e19909 e19912 (h39405 s) (h39413 s) ⟨by decide, by decide⟩)

private theorem h39415 (s : Reads G) : Core.Red G.1 G.2 e19896 e19912 :=
  baseFull (.red_trans e19896 e19898 e19912 (h39379 s) (h39414 s) ⟨by decide, by decide⟩)

private theorem h39416 (s : Reads G) : Core.Red G.1 G.2 e19895 e19912 :=
  baseFull (.red_trans e19895 e19896 e19912 (h39373 s) (h39415 s) ⟨by decide, by decide⟩)

private theorem h39417 (s : Reads G) : Core.Red G.1 G.2 e19894 e19912 :=
  baseFull (.red_trans e19894 e19895 e19912 (h39372 s) (h39416 s) ⟨by decide, by decide⟩)

private theorem h39418 (s : Reads G) : Core.Red G.1 G.2 e19893 e19912 :=
  baseFull (.red_trans e19893 e19894 e19912 (h39367 s) (h39417 s) ⟨by decide, by decide⟩)

private theorem h39419 (s : Reads G) : Core.Red G.1 G.2 e19889 e19912 :=
  baseFull (.red_trans e19889 e19893 e19912 (h39364 s) (h39418 s) ⟨by decide, by decide⟩)

private theorem h39420 (s : Reads G) : Core.Red G.1 G.2 e19885 e19912 :=
  baseFull (.red_trans e19885 e19889 e19912 (h39357 s) (h39419 s) ⟨by decide, by decide⟩)

private theorem h39427 (s : Reads G) : Core.Red G.1 G.2 e19886 e19910 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19885 e19912 e19910 (.inr (h39420 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e19901,e19900,e19910,e19328],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e19901,e19900,e19910,e19328],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h39428 (s : Reads G) : Core.Red G.1 G.2 e19887 e19913 :=
  baseFull (.red_app e19886 e19910 e4967 (h39427 s) ⟨by decide, by decide⟩)

private theorem h39429 (s : Reads G) : Core.Red G.1 G.2 e19904 e19914 :=
  baseFull (.red_app e2213 e2212 e5887 (h37626 s) ⟨by decide, by decide⟩)

private theorem h39430 (s : Reads G) : Core.Red G.1 G.2 e19910 e19915 :=
  baseFull (.red_app e19904 e19914 e19328 (h39429 s) ⟨by decide, by decide⟩)

private theorem h39431 (s : Reads G) : Core.Red G.1 G.2 e19913 e19916 :=
  baseFull (.red_app e19910 e19915 e4967 (h39430 s) ⟨by decide, by decide⟩)

private theorem h39445 (s : Reads G) : Core.Red G.1 G.2 e19914 e19923 :=
  baseFull (.red_beta e1 e2211 e5887 e19923 (by exact plugCorrect [e5887] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39446 (s : Reads G) : Core.Red G.1 G.2 e19915 e19924 :=
  baseFull (.red_app e19914 e19923 e19328 (h39445 s) ⟨by decide, by decide⟩)

private theorem h39452 (s : Reads G) : Core.Red G.1 G.2 e19924 e19926 :=
  baseFull (.red_beta e19917 e19922 e19328 e19926 (by exact plugCorrect [e19328] rfl e19922 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39453 (s : Reads G) : Core.Red G.1 G.2 e19915 e19926 :=
  baseFull (.red_trans e19915 e19924 e19926 (h39446 s) (h39452 s) ⟨by decide, by decide⟩)

private theorem h39454 (s : Reads G) : Core.Red G.1 G.2 e19916 e19927 :=
  baseFull (.red_app e19915 e19926 e4967 (h39453 s) ⟨by decide, by decide⟩)

private theorem h39461 (s : Reads G) : Core.Red G.1 G.2 e19927 e19931 :=
  baseFull (.red_beta e1 e19925 e4967 e19931 (by exact plugCorrect [e4967] rfl e19925 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39462 (s : Reads G) : Core.Red G.1 G.2 e19916 e19931 :=
  baseFull (.red_trans e19916 e19927 e19931 (h39454 s) (h39461 s) ⟨by decide, by decide⟩)

private theorem h39463 (s : Reads G) : Core.Red G.1 G.2 e19928 e19932 :=
  baseFull (.red_app e19602 e19607 e5887 (h38666 s) ⟨by decide, by decide⟩)

private theorem h39464 (s : Reads G) : Core.Red G.1 G.2 e19929 e19933 :=
  baseFull (.red_app e19928 e19932 e2184 (h39463 s) ⟨by decide, by decide⟩)

private theorem h39465 (s : Reads G) : Core.Red G.1 G.2 e19930 e19934 :=
  baseFull (.red_app e19929 e19933 e2207 (h39464 s) ⟨by decide, by decide⟩)

private theorem h39466 (s : Reads G) : Core.Red G.1 G.2 e19931 e19935 :=
  baseFull (.red_app e19930 e19934 e19328 (h39465 s) ⟨by decide, by decide⟩)

private theorem h39467 (s : Reads G) : Core.Red G.1 G.2 e19932 e19936 :=
  baseFull (.red_app e19607 e19625 e5887 (h38693 s) ⟨by decide, by decide⟩)

private theorem h39478 (s : Reads G) : Core.Red G.1 G.2 e19936 e19941 :=
  baseFull (.red_beta e1 e19624 e5887 e19941 (by exact plugCorrect [e5887] rfl e19624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39479 (s : Reads G) : Core.Red G.1 G.2 e19932 e19941 :=
  baseFull (.red_trans e19932 e19936 e19941 (h39467 s) (h39478 s) ⟨by decide, by decide⟩)

private theorem h39480 (s : Reads G) : Core.Red G.1 G.2 e19933 e19942 :=
  baseFull (.red_app e19932 e19941 e2184 (h39479 s) ⟨by decide, by decide⟩)

private theorem h39485 (s : Reads G) : Core.Red G.1 G.2 e19942 e19945 :=
  baseFull (.red_beta e19214 e19940 e2184 e19945 (by exact plugCorrect [e2184] rfl e19940 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39486 (s : Reads G) : Core.Red G.1 G.2 e19933 e19945 :=
  baseFull (.red_trans e19933 e19942 e19945 (h39480 s) (h39485 s) ⟨by decide, by decide⟩)

private theorem h39487 (s : Reads G) : Core.Red G.1 G.2 e19934 e19946 :=
  baseFull (.red_app e19933 e19945 e2207 (h39486 s) ⟨by decide, by decide⟩)

private theorem h39490 (s : Reads G) : Core.Red G.1 G.2 e19946 e19947 :=
  baseFull (.red_beta e5649 e19944 e2207 e19947 (by exact plugCorrect [e2207] rfl e19944 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39491 (s : Reads G) : Core.Red G.1 G.2 e19934 e19947 :=
  baseFull (.red_trans e19934 e19946 e19947 (h39487 s) (h39490 s) ⟨by decide, by decide⟩)

private theorem h39492 (s : Reads G) : Core.Red G.1 G.2 e19935 e19948 :=
  baseFull (.red_app e19934 e19947 e19328 (h39491 s) ⟨by decide, by decide⟩)

private theorem h39493 (s : Reads G) : Core.Red G.1 G.2 e19937 e19949 :=
  baseFull (.red_app e19616 e19643 e5887 (h38726 s) ⟨by decide, by decide⟩)

private theorem h39494 (s : Reads G) : Core.Red G.1 G.2 e19943 e19950 :=
  baseFull (.red_app e19937 e19949 e19633 (h39493 s) ⟨by decide, by decide⟩)

private theorem h39495 (s : Reads G) : Core.Red G.1 G.2 e19947 e19951 :=
  baseFull (.red_app e19943 e19950 e19640 (h39494 s) ⟨by decide, by decide⟩)

private theorem h39496 (s : Reads G) : Core.Red G.1 G.2 e19948 e19952 :=
  baseFull (.red_app e19947 e19951 e19328 (h39495 s) ⟨by decide, by decide⟩)

private theorem h39497 (s : Reads G) : Core.Red G.1 G.2 e19949 e19953 :=
  baseFull (.red_app e19643 e19660 e5887 (h38758 s) ⟨by decide, by decide⟩)

private theorem h39504 (s : Reads G) : Core.Red G.1 G.2 e19953 e19956 :=
  baseFull (.red_beta e1 e19659 e5887 e19956 (by exact plugCorrect [e5887] rfl e19659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39505 (s : Reads G) : Core.Red G.1 G.2 e19949 e19956 :=
  baseFull (.red_trans e19949 e19953 e19956 (h39497 s) (h39504 s) ⟨by decide, by decide⟩)

private theorem h39506 (s : Reads G) : Core.Red G.1 G.2 e19950 e19957 :=
  baseFull (.red_app e19949 e19956 e19633 (h39505 s) ⟨by decide, by decide⟩)

private theorem h39510 (s : Reads G) : Core.Red G.1 G.2 e19957 e19959 :=
  baseFull (.red_beta e19648 e19955 e19633 e19959 (by exact plugCorrect [e19633] rfl e19955 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39511 (s : Reads G) : Core.Red G.1 G.2 e19950 e19959 :=
  baseFull (.red_trans e19950 e19957 e19959 (h39506 s) (h39510 s) ⟨by decide, by decide⟩)

private theorem h39512 (s : Reads G) : Core.Red G.1 G.2 e19951 e19960 :=
  baseFull (.red_app e19950 e19959 e19640 (h39511 s) ⟨by decide, by decide⟩)

private theorem h39515 (s : Reads G) : Core.Red G.1 G.2 e19960 e19961 :=
  baseFull (.red_beta e19650 e19958 e19640 e19961 (by exact plugCorrect [e19640] rfl e19958 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39520 (s : Reads G) : Core.Red G.1 G.2 e19961 e19962 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e19615) (z := e19633) (s := e19673) (mj := e5887) (ts := []) (x := e4974) (safe := e4974) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h13895 s)

private theorem h39521 (s : Reads G) : Core.Red G.1 G.2 e19962 e19963 :=
  baseFull (.red_app e19678 e19700 e4974 (h38857 s) ⟨by decide, by decide⟩)

private theorem h39527 (s : Reads G) : Core.Red G.1 G.2 e19963 e19966 :=
  baseFull (.red_beta e1 e19699 e4974 e19966 (by exact plugCorrect [e4974] rfl e19699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39533 (s : Reads G) : Core.Red G.1 G.2 e19964 e19969 :=
  baseFull (.red_beta e1 e19672 e4974 e19969 (by exact plugCorrect [e4974] rfl e19672 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39534 (s : Reads G) : Core.Red G.1 G.2 e19966 e19970 :=
  baseFull (.red_app e19964 e19969 e19965 (h39533 s) ⟨by decide, by decide⟩)

private theorem h39536 (s : Reads G) : Core.Red G.1 G.2 e19970 e19968 :=
  baseFull (.red_beta e19967 e19968 e19965 e19968 (by exact plugCorrect [e19965] rfl e19968 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39539 (s : Reads G) : Core.Red G.1 G.2 e19968 e19971 :=
  baseFull (.red_beta e1 e19639 e4974 e19971 (by exact plugCorrect [e4974] rfl e19639 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39540 (s : Reads G) : Core.Red G.1 G.2 e19971 e19972 :=
  baseFull (.red_app e19638 e19713 e4974 (h38883 s) ⟨by decide, by decide⟩)

private theorem h39544 (s : Reads G) : Core.Red G.1 G.2 e19972 e19973 :=
  baseFull (.red_beta e1 e19712 e4974 e19973 (by exact plugCorrect [e4974] rfl e19712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39545 (s : Reads G) : Core.Red G.1 G.2 e19971 e19973 :=
  baseFull (.red_trans e19971 e19972 e19973 (h39540 s) (h39544 s) ⟨by decide, by decide⟩)

private theorem h39546 (s : Reads G) : Core.Red G.1 G.2 e19968 e19973 :=
  baseFull (.red_trans e19968 e19971 e19973 (h39539 s) (h39545 s) ⟨by decide, by decide⟩)

private theorem h39547 (s : Reads G) : Core.Red G.1 G.2 e19970 e19973 :=
  baseFull (.red_trans e19970 e19968 e19973 (h39536 s) (h39546 s) ⟨by decide, by decide⟩)

private theorem h39548 (s : Reads G) : Core.Red G.1 G.2 e19966 e19973 :=
  baseFull (.red_trans e19966 e19970 e19973 (h39534 s) (h39547 s) ⟨by decide, by decide⟩)

private theorem h39549 (s : Reads G) : Core.Red G.1 G.2 e19963 e19973 :=
  baseFull (.red_trans e19963 e19966 e19973 (h39527 s) (h39548 s) ⟨by decide, by decide⟩)

private theorem h39550 (s : Reads G) : Core.Red G.1 G.2 e19962 e19973 :=
  baseFull (.red_trans e19962 e19963 e19973 (h39521 s) (h39549 s) ⟨by decide, by decide⟩)

private theorem h39551 (s : Reads G) : Core.Red G.1 G.2 e19961 e19973 :=
  baseFull (.red_trans e19961 e19962 e19973 (h39520 s) (h39550 s) ⟨by decide, by decide⟩)

private theorem h39552 (s : Reads G) : Core.Red G.1 G.2 e19960 e19973 :=
  baseFull (.red_trans e19960 e19961 e19973 (h39515 s) (h39551 s) ⟨by decide, by decide⟩)

private theorem h39553 (s : Reads G) : Core.Red G.1 G.2 e19951 e19973 :=
  baseFull (.red_trans e19951 e19960 e19973 (h39512 s) (h39552 s) ⟨by decide, by decide⟩)

private theorem h39554 (s : Reads G) : Core.Red G.1 G.2 e19952 e19974 :=
  baseFull (.red_app e19951 e19973 e19328 (h39553 s) ⟨by decide, by decide⟩)

private theorem h39560 (s : Reads G) : Core.Red G.1 G.2 e19974 e19977 :=
  baseFull (.red_beta e19917 e19711 e19328 e19977 (by exact plugCorrect [e19328] rfl e19711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39561 (s : Reads G) : Core.Red G.1 G.2 e19952 e19977 :=
  baseFull (.red_trans e19952 e19974 e19977 (h39554 s) (h39560 s) ⟨by decide, by decide⟩)

private theorem h39562 (s : Reads G) : Core.Red G.1 G.2 e19975 e19360 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e19328 e19362 e19360 (.inr (h38024 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e19351,e19350,e19360,e19345],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e19351,e19350,e19360,e19345],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h39563 (s : Reads G) : Core.Red G.1 G.2 e19976 e19978 :=
  baseFull (.red_app e19975 e19360 e4967 (h39562 s) ⟨by decide, by decide⟩)

private theorem h39564 (s : Reads G) : Core.Red G.1 G.2 e19978 e19979 :=
  baseFull (.red_app e19360 e19365 e4967 (h38037 s) ⟨by decide, by decide⟩)

private theorem h39565 (s : Reads G) : Core.Red G.1 G.2 e19979 e19980 :=
  baseFull (.red_app e19365 e19376 e4967 (h38059 s) ⟨by decide, by decide⟩)

private theorem h39572 (s : Reads G) : Core.Red G.1 G.2 e19980 e19984 :=
  baseFull (.red_beta e1 e19375 e4967 e19984 (by exact plugCorrect [e4967] rfl e19375 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39573 (s : Reads G) : Core.Red G.1 G.2 e19979 e19984 :=
  baseFull (.red_trans e19979 e19980 e19984 (h39565 s) (h39572 s) ⟨by decide, by decide⟩)

private theorem h39574 (s : Reads G) : Core.Red G.1 G.2 e19981 e19985 :=
  baseFull (.red_app e19602 e19607 e4974 (h38666 s) ⟨by decide, by decide⟩)

private theorem h39575 (s : Reads G) : Core.Red G.1 G.2 e19982 e19986 :=
  baseFull (.red_app e19981 e19985 e2184 (h39574 s) ⟨by decide, by decide⟩)

private theorem h39576 (s : Reads G) : Core.Red G.1 G.2 e19983 e19987 :=
  baseFull (.red_app e19982 e19986 e2207 (h39575 s) ⟨by decide, by decide⟩)

private theorem h39577 (s : Reads G) : Core.Red G.1 G.2 e19984 e19988 :=
  baseFull (.red_app e19983 e19987 e19345 (h39576 s) ⟨by decide, by decide⟩)

private theorem h39578 (s : Reads G) : Core.Red G.1 G.2 e19985 e19989 :=
  baseFull (.red_app e19607 e19625 e4974 (h38693 s) ⟨by decide, by decide⟩)

private theorem h39587 (s : Reads G) : Core.Red G.1 G.2 e19989 e19994 :=
  baseFull (.red_beta e1 e19624 e4974 e19994 (by exact plugCorrect [e4974] rfl e19624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39588 (s : Reads G) : Core.Red G.1 G.2 e19985 e19994 :=
  baseFull (.red_trans e19985 e19989 e19994 (h39578 s) (h39587 s) ⟨by decide, by decide⟩)

private theorem h39589 (s : Reads G) : Core.Red G.1 G.2 e19986 e19995 :=
  baseFull (.red_app e19985 e19994 e2184 (h39588 s) ⟨by decide, by decide⟩)

private theorem h39594 (s : Reads G) : Core.Red G.1 G.2 e19995 e19998 :=
  baseFull (.red_beta e19214 e19993 e2184 e19998 (by exact plugCorrect [e2184] rfl e19993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39595 (s : Reads G) : Core.Red G.1 G.2 e19986 e19998 :=
  baseFull (.red_trans e19986 e19995 e19998 (h39589 s) (h39594 s) ⟨by decide, by decide⟩)

private theorem h39596 (s : Reads G) : Core.Red G.1 G.2 e19987 e19999 :=
  baseFull (.red_app e19986 e19998 e2207 (h39595 s) ⟨by decide, by decide⟩)

private theorem h39599 (s : Reads G) : Core.Red G.1 G.2 e19999 e20000 :=
  baseFull (.red_beta e5649 e19997 e2207 e20000 (by exact plugCorrect [e2207] rfl e19997 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39600 (s : Reads G) : Core.Red G.1 G.2 e19987 e20000 :=
  baseFull (.red_trans e19987 e19999 e20000 (h39596 s) (h39599 s) ⟨by decide, by decide⟩)

private theorem h39601 (s : Reads G) : Core.Red G.1 G.2 e19988 e20001 :=
  baseFull (.red_app e19987 e20000 e19345 (h39600 s) ⟨by decide, by decide⟩)

private theorem h39602 (s : Reads G) : Core.Red G.1 G.2 e19990 e20002 :=
  baseFull (.red_app e19616 e19643 e4974 (h38726 s) ⟨by decide, by decide⟩)

private theorem h39603 (s : Reads G) : Core.Red G.1 G.2 e19996 e20003 :=
  baseFull (.red_app e19990 e20002 e19633 (h39602 s) ⟨by decide, by decide⟩)

private theorem h39604 (s : Reads G) : Core.Red G.1 G.2 e20000 e20004 :=
  baseFull (.red_app e19996 e20003 e19640 (h39603 s) ⟨by decide, by decide⟩)

private theorem h39605 (s : Reads G) : Core.Red G.1 G.2 e20001 e20005 :=
  baseFull (.red_app e20000 e20004 e19345 (h39604 s) ⟨by decide, by decide⟩)

private theorem h39606 (s : Reads G) : Core.Red G.1 G.2 e20002 e20006 :=
  baseFull (.red_app e19643 e19660 e4974 (h38758 s) ⟨by decide, by decide⟩)

private theorem h39613 (s : Reads G) : Core.Red G.1 G.2 e20006 e20009 :=
  baseFull (.red_beta e1 e19659 e4974 e20009 (by exact plugCorrect [e4974] rfl e19659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39614 (s : Reads G) : Core.Red G.1 G.2 e20002 e20009 :=
  baseFull (.red_trans e20002 e20006 e20009 (h39606 s) (h39613 s) ⟨by decide, by decide⟩)

private theorem h39615 (s : Reads G) : Core.Red G.1 G.2 e20003 e20010 :=
  baseFull (.red_app e20002 e20009 e19633 (h39614 s) ⟨by decide, by decide⟩)

private theorem h39619 (s : Reads G) : Core.Red G.1 G.2 e20010 e20012 :=
  baseFull (.red_beta e19648 e20008 e19633 e20012 (by exact plugCorrect [e19633] rfl e20008 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39620 (s : Reads G) : Core.Red G.1 G.2 e20003 e20012 :=
  baseFull (.red_trans e20003 e20010 e20012 (h39615 s) (h39619 s) ⟨by decide, by decide⟩)

private theorem h39621 (s : Reads G) : Core.Red G.1 G.2 e20004 e20013 :=
  baseFull (.red_app e20003 e20012 e19640 (h39620 s) ⟨by decide, by decide⟩)

private theorem h39624 (s : Reads G) : Core.Red G.1 G.2 e20013 e19965 :=
  baseFull (.red_beta e19650 e20011 e19640 e19965 (by exact plugCorrect [e19640] rfl e20011 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39629 (s : Reads G) : Core.Red G.1 G.2 e19965 e20014 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e19615) (z := e19633) (s := e19673) (mj := e4974) (ts := []) (x := e4972) (safe := e4972) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h3829 s)

private theorem h39630 (s : Reads G) : Core.Red G.1 G.2 e20014 e20015 :=
  baseFull (.red_app e19678 e19700 e4972 (h38857 s) ⟨by decide, by decide⟩)

private theorem h39636 (s : Reads G) : Core.Red G.1 G.2 e20015 e20018 :=
  baseFull (.red_beta e1 e19699 e4972 e20018 (by exact plugCorrect [e4972] rfl e19699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39642 (s : Reads G) : Core.Red G.1 G.2 e20016 e20021 :=
  baseFull (.red_beta e1 e19672 e4972 e20021 (by exact plugCorrect [e4972] rfl e19672 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39643 (s : Reads G) : Core.Red G.1 G.2 e20018 e20022 :=
  baseFull (.red_app e20016 e20021 e20017 (h39642 s) ⟨by decide, by decide⟩)

private theorem h39645 (s : Reads G) : Core.Red G.1 G.2 e20022 e20020 :=
  baseFull (.red_beta e20019 e20020 e20017 e20020 (by exact plugCorrect [e20017] rfl e20020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39648 (s : Reads G) : Core.Red G.1 G.2 e20020 e20023 :=
  baseFull (.red_beta e1 e19639 e4972 e20023 (by exact plugCorrect [e4972] rfl e19639 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39649 (s : Reads G) : Core.Red G.1 G.2 e20023 e20024 :=
  baseFull (.red_app e19638 e19713 e4972 (h38883 s) ⟨by decide, by decide⟩)

private theorem h39652 (s : Reads G) : Core.Red G.1 G.2 e20024 e20025 :=
  baseFull (.red_beta e1 e19712 e4972 e20025 (by exact plugCorrect [e4972] rfl e19712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39653 (s : Reads G) : Core.Red G.1 G.2 e20023 e20025 :=
  baseFull (.red_trans e20023 e20024 e20025 (h39649 s) (h39652 s) ⟨by decide, by decide⟩)

private theorem h39654 (s : Reads G) : Core.Red G.1 G.2 e20020 e20025 :=
  baseFull (.red_trans e20020 e20023 e20025 (h39648 s) (h39653 s) ⟨by decide, by decide⟩)

private theorem h39655 (s : Reads G) : Core.Red G.1 G.2 e20022 e20025 :=
  baseFull (.red_trans e20022 e20020 e20025 (h39645 s) (h39654 s) ⟨by decide, by decide⟩)

private theorem h39656 (s : Reads G) : Core.Red G.1 G.2 e20018 e20025 :=
  baseFull (.red_trans e20018 e20022 e20025 (h39643 s) (h39655 s) ⟨by decide, by decide⟩)

private theorem h39657 (s : Reads G) : Core.Red G.1 G.2 e20015 e20025 :=
  baseFull (.red_trans e20015 e20018 e20025 (h39636 s) (h39656 s) ⟨by decide, by decide⟩)

private theorem h39658 (s : Reads G) : Core.Red G.1 G.2 e20014 e20025 :=
  baseFull (.red_trans e20014 e20015 e20025 (h39630 s) (h39657 s) ⟨by decide, by decide⟩)

private theorem h39659 (s : Reads G) : Core.Red G.1 G.2 e19965 e20025 :=
  baseFull (.red_trans e19965 e20014 e20025 (h39629 s) (h39658 s) ⟨by decide, by decide⟩)

private theorem h39660 (s : Reads G) : Core.Red G.1 G.2 e20013 e20025 :=
  baseFull (.red_trans e20013 e19965 e20025 (h39624 s) (h39659 s) ⟨by decide, by decide⟩)

private theorem h39661 (s : Reads G) : Core.Red G.1 G.2 e20004 e20025 :=
  baseFull (.red_trans e20004 e20013 e20025 (h39621 s) (h39660 s) ⟨by decide, by decide⟩)

private theorem h39662 (s : Reads G) : Core.Red G.1 G.2 e20005 e20026 :=
  baseFull (.red_app e20004 e20025 e19345 (h39661 s) ⟨by decide, by decide⟩)

private theorem h39666 (s : Reads G) : Core.Red G.1 G.2 e20026 e20028 :=
  baseFull (.red_beta e19367 e19711 e19345 e20028 (by exact plugCorrect [e19345] rfl e19711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39667 (s : Reads G) : Core.Red G.1 G.2 e20005 e20028 :=
  baseFull (.red_trans e20005 e20026 e20028 (h39662 s) (h39666 s) ⟨by decide, by decide⟩)

private theorem h39670 (s : Reads G) : Core.Red G.1 G.2 e20029 e20030 :=
  baseFull (.red_app e19547 e19550 e5262 (h38546 s) ⟨by decide, by decide⟩)

private theorem h39677 (s : Reads G) : Core.Red G.1 G.2 e20030 e20033 :=
  baseFull (.red_beta e1 e19549 e5262 e20033 (by exact plugCorrect [e5262] rfl e19549 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39678 (s : Reads G) : Core.Red G.1 G.2 e20029 e20033 :=
  baseFull (.red_trans e20029 e20030 e20033 (h39670 s) (h39677 s) ⟨by decide, by decide⟩)

private theorem h39679 (s : Reads G) : Core.Red G.1 G.2 e20031 e20034 :=
  baseFull (.red_app e435 e5428 e5262 (h1204 s) ⟨by decide, by decide⟩)

private theorem h39680 (s : Reads G) : Core.Red G.1 G.2 e20032 e20035 :=
  baseFull (.red_app e20031 e20034 e2213 (h39679 s) ⟨by decide, by decide⟩)

private theorem h39681 (s : Reads G) : Core.Red G.1 G.2 e20033 e20036 :=
  baseFull (.red_app e20032 e20035 e4967 (h39680 s) ⟨by decide, by decide⟩)

private theorem h39682 (s : Reads G) : Core.Red G.1 G.2 e20034 e20037 :=
  baseFull (.red_app e5428 e5440 e5262 (h1229 s) ⟨by decide, by decide⟩)

private theorem h39690 (s : Reads G) : Core.Red G.1 G.2 e20037 e20041 :=
  baseFull (.red_beta e1 e5439 e5262 e20041 (by exact plugCorrect [e5262] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39691 (s : Reads G) : Core.Red G.1 G.2 e20034 e20041 :=
  baseFull (.red_trans e20034 e20037 e20041 (h39682 s) (h39690 s) ⟨by decide, by decide⟩)

private theorem h39692 (s : Reads G) : Core.Red G.1 G.2 e20035 e20042 :=
  baseFull (.red_app e20034 e20041 e2213 (h39691 s) ⟨by decide, by decide⟩)

private theorem h39696 (s : Reads G) : Core.Red G.1 G.2 e20042 e20044 :=
  baseFull (.red_beta e5434 e20040 e2213 e20044 (by exact plugCorrect [e2213] rfl e20040 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39697 (s : Reads G) : Core.Red G.1 G.2 e20035 e20044 :=
  baseFull (.red_trans e20035 e20042 e20044 (h39692 s) (h39696 s) ⟨by decide, by decide⟩)

private theorem h39698 (s : Reads G) : Core.Red G.1 G.2 e20036 e20045 :=
  baseFull (.red_app e20035 e20044 e4967 (h39697 s) ⟨by decide, by decide⟩)

private theorem h39699 (s : Reads G) : Core.Red G.1 G.2 e20038 e20046 :=
  baseFull (.red_app e5435 e5482 e5262 (h1295 s) ⟨by decide, by decide⟩)

private theorem h39700 (s : Reads G) : Core.Red G.1 G.2 e20043 e20047 :=
  baseFull (.red_app e20038 e20046 e2213 (h39699 s) ⟨by decide, by decide⟩)

private theorem h39701 (s : Reads G) : Core.Red G.1 G.2 e20046 e20048 :=
  baseFull (.red_app e5482 e5509 e5262 (h1345 s) ⟨by decide, by decide⟩)

private theorem h39705 (s : Reads G) : Core.Red G.1 G.2 e20048 e20050 :=
  baseFull (.red_beta e1 e5508 e5262 e20050 (by exact plugCorrect [e5262] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39706 (s : Reads G) : Core.Red G.1 G.2 e20046 e20050 :=
  baseFull (.red_trans e20046 e20048 e20050 (h39701 s) (h39705 s) ⟨by decide, by decide⟩)

private theorem h39707 (s : Reads G) : Core.Red G.1 G.2 e20047 e20051 :=
  baseFull (.red_app e20046 e20050 e2213 (h39706 s) ⟨by decide, by decide⟩)

private theorem h39710 (s : Reads G) : Core.Red G.1 G.2 e20051 e20052 :=
  baseFull (.red_beta e5434 e20049 e2213 e20052 (by exact plugCorrect [e2213] rfl e20049 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39711 (s : Reads G) : Core.Red G.1 G.2 e5350 e5386 :=
  baseFull (.red_trans e5350 e5351 e5386 (h1052 s) (h1116 s) ⟨by decide, by decide⟩)

private theorem h39712 (s : Reads G) : Core.Red G.1 G.2 e5339 e5386 :=
  baseFull (.red_trans e5339 e5350 e5386 (h1048 s) (h39711 s) ⟨by decide, by decide⟩)

private theorem h39713 (s : Reads G) : Core.Red G.1 G.2 e5340 e5388 :=
  baseFull (.red_app e5339 e5386 e4972 (h39712 s) ⟨by decide, by decide⟩)

private theorem h39714 (s : Reads G) : Core.Red G.1 G.2 e5340 e5391 :=
  baseFull (.red_trans e5340 e5388 e5391 (h39713 s) (h1122 s) ⟨by decide, by decide⟩)

private theorem h39715 (s : Reads G) : Core.Red G.1 G.2 e5341 e5392 :=
  baseFull (.red_app e5340 e5391 e557 (h39714 s) ⟨by decide, by decide⟩)

private theorem h39716 (s : Reads G) : Core.Red G.1 G.2 e5341 e5393 :=
  baseFull (.red_trans e5341 e5392 e5393 (h39715 s) (h1129 s) ⟨by decide, by decide⟩)

private theorem h39717 (s : Reads G) : Core.Red G.1 G.2 e5401 e519 :=
  baseFull (.red_trans e5401 e5402 e519 (h1145 s) (h1156 s) ⟨by decide, by decide⟩)

private theorem h39718 (s : Reads G) : Core.Red G.1 G.2 e5397 e519 :=
  baseFull (.red_trans e5397 e5401 e519 (h1142 s) (h39717 s) ⟨by decide, by decide⟩)

private theorem h39719 (s : Reads G) : Core.Red G.1 G.2 e5398 e5405 :=
  baseFull (.red_app e5397 e519 e4972 (h39718 s) ⟨by decide, by decide⟩)

private theorem h39720 (s : Reads G) : Core.Red G.1 G.2 e5399 e5406 :=
  baseFull (.red_app e5398 e5405 e557 (h39719 s) ⟨by decide, by decide⟩)

private theorem h39721 (s : Reads G) : Core.Red G.1 G.2 e5406 e5408 :=
  baseFull (.red_delta_nat_left 50 0 e518 e334 e4972 e557 e4972 true (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3827 s) ⟨by decide, by decide⟩)

private theorem h39722 (s : Reads G) : Core.Red G.1 G.2 e5446 e5604 :=
  baseFull (.red_trans e5446 e5448 e5604 (h1247 s) (h1584 s) ⟨by decide, by decide⟩)

private theorem h39723 (s : Reads G) : Core.Red G.1 G.2 e5430 e5604 :=
  baseFull (.red_trans e5430 e5446 e5604 (h1241 s) (h39722 s) ⟨by decide, by decide⟩)

private theorem h39724 (s : Reads G) : Core.Red G.1 G.2 e5431 e5607 :=
  baseFull (.red_app e5430 e5604 e4972 (h39723 s) ⟨by decide, by decide⟩)

private theorem h39725 (s : Reads G) : Core.Red G.1 G.2 e5691 e5775 :=
  baseFull (.red_trans e5691 e5703 e5775 (h1770 s) (h1947 s) ⟨by decide, by decide⟩)

private theorem h39726 (s : Reads G) : Core.Red G.1 G.2 e5642 e5775 :=
  baseFull (.red_trans e5642 e5691 e5775 (h1754 s) (h39725 s) ⟨by decide, by decide⟩)

private theorem h39727 (s : Reads G) : Core.Red G.1 G.2 e5626 e5775 :=
  baseFull (.red_trans e5626 e5642 e5775 (h1651 s) (h39726 s) ⟨by decide, by decide⟩)

private theorem h39728 (s : Reads G) : Core.Red G.1 G.2 e5610 e5775 :=
  baseFull (.red_trans e5610 e5626 e5775 (h1628 s) (h39727 s) ⟨by decide, by decide⟩)

private theorem h39729 (s : Reads G) : Core.Red G.1 G.2 e5607 e5775 :=
  baseFull (.red_trans e5607 e5610 e5775 (h1590 s) (h39728 s) ⟨by decide, by decide⟩)

private theorem h39730 (s : Reads G) : Core.Red G.1 G.2 e5431 e5775 :=
  baseFull (.red_trans e5431 e5607 e5775 (h39724 s) (h39729 s) ⟨by decide, by decide⟩)

private theorem h39731 (s : Reads G) : Core.Red G.1 G.2 e5414 e5775 :=
  baseFull (.red_trans e5414 e5431 e5775 (h1207 s) (h39730 s) ⟨by decide, by decide⟩)

private theorem h39732 (s : Reads G) : Core.Red G.1 G.2 e5408 e5775 :=
  baseFull (.red_trans e5408 e5414 e5775 (h1178 s) (h39731 s) ⟨by decide, by decide⟩)

private theorem h39733 (s : Reads G) : Core.Red G.1 G.2 e5406 e5775 :=
  baseFull (.red_trans e5406 e5408 e5775 (h39721 s) (h39732 s) ⟨by decide, by decide⟩)

private theorem h39734 (s : Reads G) : Core.Red G.1 G.2 e5399 e5775 :=
  baseFull (.red_trans e5399 e5406 e5775 (h39720 s) (h39733 s) ⟨by decide, by decide⟩)

private theorem h39735 (s : Reads G) : Core.Red G.1 G.2 e5393 e5775 :=
  baseFull (.red_trans e5393 e5399 e5775 (h1138 s) (h39734 s) ⟨by decide, by decide⟩)

private theorem h39736 (s : Reads G) : Core.Red G.1 G.2 e5341 e5775 :=
  baseFull (.red_trans e5341 e5393 e5775 (h39716 s) (h39735 s) ⟨by decide, by decide⟩)

private theorem h39737 (s : Reads G) : Core.Red G.1 G.2 e5262 e5775 :=
  baseFull (.red_trans e5262 e5341 e5775 (h1031 s) (h39736 s) ⟨by decide, by decide⟩)

private theorem h39744 (s : Reads G) : Core.Red G.1 G.2 e5822 e4972 :=
  baseFull (.red_trans e5822 e5826 e4972 (h2054 s) (h2103 s) ⟨by decide, by decide⟩)

private theorem h39745 (s : Reads G) : Core.Red G.1 G.2 e5809 e4972 :=
  baseFull (.red_trans e5809 e5822 e4972 (h2050 s) (h39744 s) ⟨by decide, by decide⟩)

private theorem h39746 (s : Reads G) : Core.Red G.1 G.2 e5805 e4972 :=
  baseFull (.red_trans e5805 e5809 e4972 (h2024 s) (h39745 s) ⟨by decide, by decide⟩)

private theorem h39747 (s : Reads G) : Core.Red G.1 G.2 e5791 e4972 :=
  baseFull (.red_trans e5791 e5805 e4972 (h2020 s) (h39746 s) ⟨by decide, by decide⟩)

private theorem h39748 (s : Reads G) : Core.Red G.1 G.2 e5788 e4972 :=
  baseFull (.red_trans e5788 e5791 e4972 (h1985 s) (h39747 s) ⟨by decide, by decide⟩)

private theorem h39749 (s : Reads G) : Core.Red G.1 G.2 e5774 e4972 :=
  baseFull (.red_trans e5774 e5788 e4972 (h1982 s) (h39748 s) ⟨by decide, by decide⟩)

private theorem h39750 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e5775 false :=
  baseFull (.stuck_succ 2 e5774 e4972 true (by decide) s.class7 s.elimSucc true (fun _ => h39749 s) (by intro h; first | rfl | cases h) (h3827 s))

private theorem h39751 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5775 e5774 :=
  baseFull (.nat_safe_stuck e37 e5774 (h39750 s) ⟨by decide, by decide⟩)

private theorem h39752 (s : Reads G) : Core.Red G.1 G.2 e20052 e20053 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e19169) (s := e19176) (mj := e5262) (ts := []) (x := e5774) (safe := e5774) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h39737 s)) (h39751 s)

private theorem h39753 (s : Reads G) : Core.Red G.1 G.2 e20053 e20054 :=
  baseFull (.red_app e19330 e19342 e5774 (h37979 s) ⟨by decide, by decide⟩)

private theorem h39761 (s : Reads G) : Core.Red G.1 G.2 e20054 e20057 :=
  baseFull (.red_beta e1 e19341 e5774 e20057 (by exact plugCorrect [e5774] rfl e19341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39790 (s : Reads G) : Core.Red G.1 G.2 e20055 e20069 :=
  baseFull (.red_beta e1 e19175 e5774 e20069 (by exact plugCorrect [e5774] rfl e19175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39791 (s : Reads G) : Core.Red G.1 G.2 e20057 e20070 :=
  baseFull (.red_app e20055 e20069 e20056 (h39790 s) ⟨by decide, by decide⟩)

private theorem h39799 (s : Reads G) : Core.Red G.1 G.2 e20070 e20073 :=
  baseFull (.red_beta e20061 e20068 e20056 e20073 (by exact plugCorrect [e20056] rfl e20068 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39800 (s : Reads G) : Core.Red G.1 G.2 e20057 e20073 :=
  baseFull (.red_trans e20057 e20070 e20073 (h39791 s) (h39799 s) ⟨by decide, by decide⟩)

private theorem h39801 (s : Reads G) : Core.Red G.1 G.2 e20054 e20073 :=
  baseFull (.red_trans e20054 e20057 e20073 (h39761 s) (h39800 s) ⟨by decide, by decide⟩)

private theorem h39802 (s : Reads G) : Core.Red G.1 G.2 e20053 e20073 :=
  baseFull (.red_trans e20053 e20054 e20073 (h39753 s) (h39801 s) ⟨by decide, by decide⟩)

private theorem h39803 (s : Reads G) : Core.Red G.1 G.2 e20052 e20073 :=
  baseFull (.red_trans e20052 e20053 e20073 (h39752 s) (h39802 s) ⟨by decide, by decide⟩)

private theorem h39804 (s : Reads G) : Core.Red G.1 G.2 e20051 e20073 :=
  baseFull (.red_trans e20051 e20052 e20073 (h39710 s) (h39803 s) ⟨by decide, by decide⟩)

private theorem h39805 (s : Reads G) : Core.Red G.1 G.2 e20047 e20073 :=
  baseFull (.red_trans e20047 e20051 e20073 (h39707 s) (h39804 s) ⟨by decide, by decide⟩)

private theorem h39806 (s : Reads G) : Core.Red G.1 G.2 e20043 e20073 :=
  baseFull (.red_trans e20043 e20047 e20073 (h39700 s) (h39805 s) ⟨by decide, by decide⟩)

private theorem h39813 (s : Reads G) : Core.Red G.1 G.2 e20044 e20071 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e20043 e20073 e20071 (.inr (h39806 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e20062,e20061,e20071,e20056],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e20062,e20061,e20071,e20056],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h39814 (s : Reads G) : Core.Red G.1 G.2 e20045 e20074 :=
  baseFull (.red_app e20044 e20071 e4967 (h39813 s) ⟨by decide, by decide⟩)

private theorem h39815 (s : Reads G) : Core.Red G.1 G.2 e20065 e20075 :=
  baseFull (.red_app e2213 e2212 e5775 (h37626 s) ⟨by decide, by decide⟩)

private theorem h39816 (s : Reads G) : Core.Red G.1 G.2 e20071 e20076 :=
  baseFull (.red_app e20065 e20075 e20056 (h39815 s) ⟨by decide, by decide⟩)

private theorem h39817 (s : Reads G) : Core.Red G.1 G.2 e20074 e20077 :=
  baseFull (.red_app e20071 e20076 e4967 (h39816 s) ⟨by decide, by decide⟩)

private theorem h39834 (s : Reads G) : Core.Red G.1 G.2 e20075 e20084 :=
  baseFull (.red_beta e1 e2211 e5775 e20084 (by exact plugCorrect [e5775] rfl e2211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39835 (s : Reads G) : Core.Red G.1 G.2 e20076 e20085 :=
  baseFull (.red_app e20075 e20084 e20056 (h39834 s) ⟨by decide, by decide⟩)

private theorem h39841 (s : Reads G) : Core.Red G.1 G.2 e20085 e20087 :=
  baseFull (.red_beta e20078 e20083 e20056 e20087 (by exact plugCorrect [e20056] rfl e20083 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39842 (s : Reads G) : Core.Red G.1 G.2 e20076 e20087 :=
  baseFull (.red_trans e20076 e20085 e20087 (h39835 s) (h39841 s) ⟨by decide, by decide⟩)

private theorem h39843 (s : Reads G) : Core.Red G.1 G.2 e20077 e20088 :=
  baseFull (.red_app e20076 e20087 e4967 (h39842 s) ⟨by decide, by decide⟩)

private theorem h39850 (s : Reads G) : Core.Red G.1 G.2 e20088 e20092 :=
  baseFull (.red_beta e1 e20086 e4967 e20092 (by exact plugCorrect [e4967] rfl e20086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39851 (s : Reads G) : Core.Red G.1 G.2 e20077 e20092 :=
  baseFull (.red_trans e20077 e20088 e20092 (h39843 s) (h39850 s) ⟨by decide, by decide⟩)

private theorem h39852 (s : Reads G) : Core.Red G.1 G.2 e20089 e20093 :=
  baseFull (.red_app e19602 e19607 e5775 (h38666 s) ⟨by decide, by decide⟩)

private theorem h39853 (s : Reads G) : Core.Red G.1 G.2 e20090 e20094 :=
  baseFull (.red_app e20089 e20093 e2184 (h39852 s) ⟨by decide, by decide⟩)

private theorem h39854 (s : Reads G) : Core.Red G.1 G.2 e20091 e20095 :=
  baseFull (.red_app e20090 e20094 e2207 (h39853 s) ⟨by decide, by decide⟩)

private theorem h39855 (s : Reads G) : Core.Red G.1 G.2 e20092 e20096 :=
  baseFull (.red_app e20091 e20095 e20056 (h39854 s) ⟨by decide, by decide⟩)

private theorem h39856 (s : Reads G) : Core.Red G.1 G.2 e20093 e20097 :=
  baseFull (.red_app e19607 e19625 e5775 (h38693 s) ⟨by decide, by decide⟩)

private theorem h39867 (s : Reads G) : Core.Red G.1 G.2 e20097 e20102 :=
  baseFull (.red_beta e1 e19624 e5775 e20102 (by exact plugCorrect [e5775] rfl e19624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39868 (s : Reads G) : Core.Red G.1 G.2 e20093 e20102 :=
  baseFull (.red_trans e20093 e20097 e20102 (h39856 s) (h39867 s) ⟨by decide, by decide⟩)

private theorem h39869 (s : Reads G) : Core.Red G.1 G.2 e20094 e20103 :=
  baseFull (.red_app e20093 e20102 e2184 (h39868 s) ⟨by decide, by decide⟩)

private theorem h39874 (s : Reads G) : Core.Red G.1 G.2 e20103 e20106 :=
  baseFull (.red_beta e19214 e20101 e2184 e20106 (by exact plugCorrect [e2184] rfl e20101 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39875 (s : Reads G) : Core.Red G.1 G.2 e20094 e20106 :=
  baseFull (.red_trans e20094 e20103 e20106 (h39869 s) (h39874 s) ⟨by decide, by decide⟩)

private theorem h39876 (s : Reads G) : Core.Red G.1 G.2 e20095 e20107 :=
  baseFull (.red_app e20094 e20106 e2207 (h39875 s) ⟨by decide, by decide⟩)

private theorem h39879 (s : Reads G) : Core.Red G.1 G.2 e20107 e20108 :=
  baseFull (.red_beta e5649 e20105 e2207 e20108 (by exact plugCorrect [e2207] rfl e20105 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39880 (s : Reads G) : Core.Red G.1 G.2 e20095 e20108 :=
  baseFull (.red_trans e20095 e20107 e20108 (h39876 s) (h39879 s) ⟨by decide, by decide⟩)

private theorem h39881 (s : Reads G) : Core.Red G.1 G.2 e20096 e20109 :=
  baseFull (.red_app e20095 e20108 e20056 (h39880 s) ⟨by decide, by decide⟩)

private theorem h39882 (s : Reads G) : Core.Red G.1 G.2 e20098 e20110 :=
  baseFull (.red_app e19616 e19643 e5775 (h38726 s) ⟨by decide, by decide⟩)

private theorem h39883 (s : Reads G) : Core.Red G.1 G.2 e20104 e20111 :=
  baseFull (.red_app e20098 e20110 e19633 (h39882 s) ⟨by decide, by decide⟩)

private theorem h39884 (s : Reads G) : Core.Red G.1 G.2 e20108 e20112 :=
  baseFull (.red_app e20104 e20111 e19640 (h39883 s) ⟨by decide, by decide⟩)

private theorem h39885 (s : Reads G) : Core.Red G.1 G.2 e20109 e20113 :=
  baseFull (.red_app e20108 e20112 e20056 (h39884 s) ⟨by decide, by decide⟩)

private theorem h39886 (s : Reads G) : Core.Red G.1 G.2 e20110 e20114 :=
  baseFull (.red_app e19643 e19660 e5775 (h38758 s) ⟨by decide, by decide⟩)

private theorem h39893 (s : Reads G) : Core.Red G.1 G.2 e20114 e20117 :=
  baseFull (.red_beta e1 e19659 e5775 e20117 (by exact plugCorrect [e5775] rfl e19659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39894 (s : Reads G) : Core.Red G.1 G.2 e20110 e20117 :=
  baseFull (.red_trans e20110 e20114 e20117 (h39886 s) (h39893 s) ⟨by decide, by decide⟩)

private theorem h39895 (s : Reads G) : Core.Red G.1 G.2 e20111 e20118 :=
  baseFull (.red_app e20110 e20117 e19633 (h39894 s) ⟨by decide, by decide⟩)

private theorem h39899 (s : Reads G) : Core.Red G.1 G.2 e20118 e20120 :=
  baseFull (.red_beta e19648 e20116 e19633 e20120 (by exact plugCorrect [e19633] rfl e20116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39900 (s : Reads G) : Core.Red G.1 G.2 e20111 e20120 :=
  baseFull (.red_trans e20111 e20118 e20120 (h39895 s) (h39899 s) ⟨by decide, by decide⟩)

private theorem h39901 (s : Reads G) : Core.Red G.1 G.2 e20112 e20121 :=
  baseFull (.red_app e20111 e20120 e19640 (h39900 s) ⟨by decide, by decide⟩)

private theorem h39904 (s : Reads G) : Core.Red G.1 G.2 e20121 e20122 :=
  baseFull (.red_beta e19650 e20119 e19640 e20122 (by exact plugCorrect [e19640] rfl e20119 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39909 (s : Reads G) : Core.Red G.1 G.2 e20122 e20123 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e19615) (z := e19633) (s := e19673) (mj := e5775) (ts := []) (x := e5774) (safe := e5774) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h39751 s)

private theorem h39910 (s : Reads G) : Core.Red G.1 G.2 e20123 e20124 :=
  baseFull (.red_app e19678 e19700 e5774 (h38857 s) ⟨by decide, by decide⟩)

private theorem h39916 (s : Reads G) : Core.Red G.1 G.2 e20124 e20127 :=
  baseFull (.red_beta e1 e19699 e5774 e20127 (by exact plugCorrect [e5774] rfl e19699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39922 (s : Reads G) : Core.Red G.1 G.2 e20125 e20130 :=
  baseFull (.red_beta e1 e19672 e5774 e20130 (by exact plugCorrect [e5774] rfl e19672 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39923 (s : Reads G) : Core.Red G.1 G.2 e20127 e20131 :=
  baseFull (.red_app e20125 e20130 e20126 (h39922 s) ⟨by decide, by decide⟩)

private theorem h39925 (s : Reads G) : Core.Red G.1 G.2 e20131 e20129 :=
  baseFull (.red_beta e20128 e20129 e20126 e20129 (by exact plugCorrect [e20126] rfl e20129 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39928 (s : Reads G) : Core.Red G.1 G.2 e20129 e20132 :=
  baseFull (.red_beta e1 e19639 e5774 e20132 (by exact plugCorrect [e5774] rfl e19639 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39929 (s : Reads G) : Core.Red G.1 G.2 e20132 e20133 :=
  baseFull (.red_app e19638 e19713 e5774 (h38883 s) ⟨by decide, by decide⟩)

private theorem h39935 (s : Reads G) : Core.Red G.1 G.2 e20133 e20134 :=
  baseFull (.red_beta e1 e19712 e5774 e20134 (by exact plugCorrect [e5774] rfl e19712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39936 (s : Reads G) : Core.Red G.1 G.2 e20132 e20134 :=
  baseFull (.red_trans e20132 e20133 e20134 (h39929 s) (h39935 s) ⟨by decide, by decide⟩)

private theorem h39937 (s : Reads G) : Core.Red G.1 G.2 e20129 e20134 :=
  baseFull (.red_trans e20129 e20132 e20134 (h39928 s) (h39936 s) ⟨by decide, by decide⟩)

private theorem h39938 (s : Reads G) : Core.Red G.1 G.2 e20131 e20134 :=
  baseFull (.red_trans e20131 e20129 e20134 (h39925 s) (h39937 s) ⟨by decide, by decide⟩)

private theorem h39939 (s : Reads G) : Core.Red G.1 G.2 e20127 e20134 :=
  baseFull (.red_trans e20127 e20131 e20134 (h39923 s) (h39938 s) ⟨by decide, by decide⟩)

private theorem h39940 (s : Reads G) : Core.Red G.1 G.2 e20124 e20134 :=
  baseFull (.red_trans e20124 e20127 e20134 (h39916 s) (h39939 s) ⟨by decide, by decide⟩)

private theorem h39941 (s : Reads G) : Core.Red G.1 G.2 e20123 e20134 :=
  baseFull (.red_trans e20123 e20124 e20134 (h39910 s) (h39940 s) ⟨by decide, by decide⟩)

private theorem h39942 (s : Reads G) : Core.Red G.1 G.2 e20122 e20134 :=
  baseFull (.red_trans e20122 e20123 e20134 (h39909 s) (h39941 s) ⟨by decide, by decide⟩)

private theorem h39943 (s : Reads G) : Core.Red G.1 G.2 e20121 e20134 :=
  baseFull (.red_trans e20121 e20122 e20134 (h39904 s) (h39942 s) ⟨by decide, by decide⟩)

private theorem h39944 (s : Reads G) : Core.Red G.1 G.2 e20112 e20134 :=
  baseFull (.red_trans e20112 e20121 e20134 (h39901 s) (h39943 s) ⟨by decide, by decide⟩)

private theorem h39945 (s : Reads G) : Core.Red G.1 G.2 e20113 e20135 :=
  baseFull (.red_app e20112 e20134 e20056 (h39944 s) ⟨by decide, by decide⟩)

private theorem h39951 (s : Reads G) : Core.Red G.1 G.2 e20135 e20138 :=
  baseFull (.red_beta e20078 e19711 e20056 e20138 (by exact plugCorrect [e20056] rfl e19711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39952 (s : Reads G) : Core.Red G.1 G.2 e20113 e20138 :=
  baseFull (.red_trans e20113 e20135 e20138 (h39945 s) (h39951 s) ⟨by decide, by decide⟩)

private theorem h39955 (s : Reads G) : Core.Infer G.1 G.2 e5450 e20139 :=
  baseFull (.infer_const 3 1 0 [(Level.succ Level.zero)] e349 e20139 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h39960 (s : Reads G) : Core.Infer G.1 G.2 e5489 e20142 :=
  baseFull (.infer_app e5450 e5488 e20139 e5415 e348 e20142 (h39955 s) (.inl rfl) (by exact plugCorrect [e5488] rfl e348 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39962 (s : Reads G) : Core.Infer G.1 G.2 e5518 e20141 :=
  baseFull (.infer_app e5489 e5517 e20142 e5564 e20141 e20141 (h39960 s) (.inl rfl) (by exact plugCorrect [e5517] rfl e20141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39964 (s : Reads G) : Core.Infer G.1 G.2 e5525 e20140 :=
  baseFull (.infer_app e5518 e5524 e20141 e5568 e20140 e20140 (h39962 s) (.inl rfl) (by exact plugCorrect [e5524] rfl e20140 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39967 (s : Reads G) : Core.Infer G.1 G.2 e5589 e20143 :=
  baseFull (.infer_app e5525 e683 e20140 e1 e5565 e20143 (h39964 s) (.inl rfl) (by exact plugCorrect [e683] rfl e5565 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h39968 (s : Reads G) : Core.Red G.1 G.2 e20143 e5594 :=
  baseFull (.red_beta e1 e5487 e683 e5594 (by exact plugCorrect [e683] rfl e5487 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40018 (s : Reads G) : Core.Infer G.1 G.2 e5773 e5591 :=
  RecordedProjection.inferFirstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e5591) (b := e5593) (h39967 s) (.inr (h39968 s)) rfl rfl rfl

private theorem h40020 (s : Reads G) : Core.Red G.1 G.2 e5591 e36 :=
  baseFull (.red_beta e1 e36 e683 e36 (by exact plugCorrect [e683] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40021 (s : Reads G) : Core.Infer G.1 G.2 e5774 e1 :=
  baseFull (.infer_app e5773 e4972 e5591 e1 e1 e1 (h40018 s) (.inr (h40020 s)) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40024 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e20056 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e20056 e4972 e5774 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e5488,e19169,e19176,e5774],[e5488,e19169,e19176],[],[],0,(Spine.spine_app _ e5774 _ [e5488,e19169,e19176] (Spine.spine_app _ e19176 _ [e5488,e19169] (Spine.spine_app _ e19169 _ [e5488] (Spine.spine_app _ e5488 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))),s.recKind28,s.recPrivate28,s.recData28,rfl,(.inr (h39749 s))⟩ (h3827 s) ⟨e1,[],[],(h40021 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h40025 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e20056 2 :=
  baseFull (.normal_stuck e20056 2 true (.inr rfl) (h40024 s))

private theorem h40026 (s : Reads G) : Core.DefEq G.1 G.2 e20056 e19345 true :=
  baseFull (.defeq_app_ev e19177 e5774 e19177 e4972 e20056 e19345 true true (fun h => (h rfl).elim) (fun _ => h2112 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, (fun _ => h40025 s), (fun _ => h38248 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h40027 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e20056 1 :=
  baseFull (.normal_stuck e20056 1 true (.inl rfl) (h40024 s))

private theorem h40029 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e20136 1 :=
  baseFull (.normal_proj e20136 e20056 e5450 7 0 [] [e5488,e19169,e19176,e5774] (Spine.spine_head e20136 (fun _ _ h => nomatch h)) (h40027 s) (Spine.spine_app _ e5774 _ [e5488,e19169,e19176] (Spine.spine_app _ e19176 _ [e5488,e19169] (Spine.spine_app _ e19169 _ [e5488] (Spine.spine_app _ e5488 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))) s.notCtor40029)

private theorem h40030 (s : Reads G) : Core.DefEq G.1 G.2 e20136 e19441 true :=
  baseFull (.defeq_proj 7 0 e20056 e19345 true true (fun _ => h40026 s) (h40029 s) (h38260 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40032 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e20137 true :=
  baseFull (.stuck_proj e20137 e20056 e20056 7 0 [e4967] (by decide) (Spine.spine_app _ e4967 _ [] (Spine.spine_head e20136 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h40024 s))

private theorem h40033 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e20137 2 :=
  baseFull (.normal_stuck e20137 2 true (.inr rfl) (h40032 s))

private theorem h40035 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e20027 true :=
  baseFull (.stuck_proj e20027 e19345 e19345 7 0 [e4967] (by decide) (Spine.spine_app _ e4967 _ [] (Spine.spine_head e19441 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h38247 s))

private theorem h40036 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e20027 2 :=
  baseFull (.normal_stuck e20027 2 true (.inr rfl) (h40035 s))

private theorem h40037 (s : Reads G) : Core.DefEq G.1 G.2 e20137 e20027 true :=
  baseFull (.defeq_app_ev e20136 e4967 e19441 e4967 e20137 e20027 true true (fun _ => h40030 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]⟩, (fun _ => h40033 s), (fun _ => h40036 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h40042 (s : Reads G) : Core.DefEq G.1 G.2 e20138 e20028 true :=
  baseFull (.defeq_app e2203 e20137 e2203 e20027 true true (fun h => (h rfl).elim) (fun _ => h40037 s) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e20137]) s.elim118 s.plain118) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e20027]) s.elim118 s.plain118) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40043 (s : Reads G) : Core.DefEq G.1 G.2 e20113 e20028 true :=
  baseFull (.defeq_red e20113 e20138 e20028 true true true (h39952 s) (fun _ => h40042 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40044 (s : Reads G) : Core.DefEq G.1 G.2 e20109 e20028 true :=
  baseFull (.defeq_red e20109 e20113 e20028 true true true (h39885 s) (fun _ => h40043 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40045 (s : Reads G) : Core.DefEq G.1 G.2 e20096 e20028 true :=
  baseFull (.defeq_red e20096 e20109 e20028 true true true (h39881 s) (fun _ => h40044 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40046 (s : Reads G) : Core.DefEq G.1 G.2 e20092 e20028 true :=
  baseFull (.defeq_red e20092 e20096 e20028 true true true (h39855 s) (fun _ => h40045 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40047 (s : Reads G) : Core.DefEq G.1 G.2 e20077 e20028 true :=
  baseFull (.defeq_red e20077 e20092 e20028 true true true (h39851 s) (fun _ => h40046 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40048 (s : Reads G) : Core.DefEq G.1 G.2 e20074 e20028 true :=
  baseFull (.defeq_red e20074 e20077 e20028 true true true (h39817 s) (fun _ => h40047 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40049 (s : Reads G) : Core.DefEq G.1 G.2 e20045 e20028 true :=
  baseFull (.defeq_red e20045 e20074 e20028 true true true (h39814 s) (fun _ => h40048 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40050 (s : Reads G) : Core.DefEq G.1 G.2 e20036 e20028 true :=
  baseFull (.defeq_red e20036 e20045 e20028 true true true (h39698 s) (fun _ => h40049 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40051 (s : Reads G) : Core.DefEq G.1 G.2 e20033 e20028 true :=
  baseFull (.defeq_red e20033 e20036 e20028 true true true (h39681 s) (fun _ => h40050 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40052 (s : Reads G) : Core.DefEq G.1 G.2 e20029 e20028 true :=
  baseFull (.defeq_red e20029 e20033 e20028 true true true (h39678 s) (fun _ => h40051 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h40053 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e20028 2 :=
  baseFull (.normal_shape e20028 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e20027]) s.elim118 s.plain118))

private theorem h40054 (s : Reads G) : Core.DefEq G.1 G.2 e19798 e20028 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19798 e20028 e20028 e20028 [e4967,e5262] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => relax (h40052 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (fun _ => h40053 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40055 (s : Reads G) : Core.DefEq G.1 G.2 e20028 e19798 false :=
  baseFull (.defeq_symm e20028 e19798 false false (h40054 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40056 (s : Reads G) : Core.DefEq G.1 G.2 e20005 e19798 false :=
  baseFull (.defeq_red e20005 e20028 e19798 false false true (h39667 s) (fun _ => h40055 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40057 (s : Reads G) : Core.DefEq G.1 G.2 e20001 e19798 false :=
  baseFull (.defeq_red e20001 e20005 e19798 false false true (h39605 s) (fun _ => h40056 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40058 (s : Reads G) : Core.DefEq G.1 G.2 e19988 e19798 false :=
  baseFull (.defeq_red e19988 e20001 e19798 false false true (h39601 s) (fun _ => h40057 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40059 (s : Reads G) : Core.DefEq G.1 G.2 e19984 e19798 false :=
  baseFull (.defeq_red e19984 e19988 e19798 false false true (h39577 s) (fun _ => h40058 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40060 (s : Reads G) : Core.DefEq G.1 G.2 e19979 e19798 false :=
  baseFull (.defeq_red e19979 e19984 e19798 false false true (h39573 s) (fun _ => h40059 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40061 (s : Reads G) : Core.DefEq G.1 G.2 e19978 e19798 false :=
  baseFull (.defeq_red e19978 e19979 e19798 false false true (h39564 s) (fun _ => h40060 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40062 (s : Reads G) : Core.DefEq G.1 G.2 e19976 e19798 false :=
  baseFull (.defeq_red e19976 e19978 e19798 false false true (h39563 s) (fun _ => h40061 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40067 (s : Reads G) : Core.DefEq G.1 G.2 e19977 e19840 false :=
  baseFull (.defeq_app e2203 e19976 e2203 e19798 false false (fun h => (h rfl).elim) (fun _ => h40062 s) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19976]) s.elim118 s.plain118) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19798]) s.elim118 s.plain118) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40068 (s : Reads G) : Core.DefEq G.1 G.2 e19952 e19840 false :=
  baseFull (.defeq_red e19952 e19977 e19840 false false true (h39561 s) (fun _ => h40067 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40069 (s : Reads G) : Core.DefEq G.1 G.2 e19948 e19840 false :=
  baseFull (.defeq_red e19948 e19952 e19840 false false true (h39496 s) (fun _ => h40068 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40070 (s : Reads G) : Core.DefEq G.1 G.2 e19935 e19840 false :=
  baseFull (.defeq_red e19935 e19948 e19840 false false true (h39492 s) (fun _ => h40069 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40071 (s : Reads G) : Core.DefEq G.1 G.2 e19931 e19840 false :=
  baseFull (.defeq_red e19931 e19935 e19840 false false true (h39466 s) (fun _ => h40070 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40072 (s : Reads G) : Core.DefEq G.1 G.2 e19916 e19840 false :=
  baseFull (.defeq_red e19916 e19931 e19840 false false true (h39462 s) (fun _ => h40071 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40073 (s : Reads G) : Core.DefEq G.1 G.2 e19913 e19840 false :=
  baseFull (.defeq_red e19913 e19916 e19840 false false true (h39431 s) (fun _ => h40072 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40074 (s : Reads G) : Core.DefEq G.1 G.2 e19887 e19840 false :=
  baseFull (.defeq_red e19887 e19913 e19840 false false true (h39428 s) (fun _ => h40073 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40075 (s : Reads G) : Core.DefEq G.1 G.2 e19878 e19840 false :=
  baseFull (.defeq_red e19878 e19887 e19840 false false true (h39355 s) (fun _ => h40074 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40076 (s : Reads G) : Core.DefEq G.1 G.2 e19875 e19840 false :=
  baseFull (.defeq_red e19875 e19878 e19840 false false true (h39337 s) (fun _ => h40075 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40077 (s : Reads G) : Core.DefEq G.1 G.2 e19871 e19840 false :=
  baseFull (.defeq_red e19871 e19875 e19840 false false true (h39334 s) (fun _ => h40076 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40078 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e19840 2 :=
  baseFull (.normal_shape e19840 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 37 [] [e19798]) s.elim118 s.plain118))

private theorem h40079 (s : Reads G) : Core.DefEq G.1 G.2 e19870 e19840 false :=
  baseFull (.defeq_delta_nat 39 0 e2217 e334 e19870 e19840 e19840 e19840 [e4967,e5887] false false (by rw [s.class115]; decide) (by rw [s.class115]; decide) s.v115 s.c115 (by lv) rfl (by decide) (fun _ => h40077 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class28, s.class32, s.class115, s.class118, s.class43,Expr.fvb]) (fun _ => h40078 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40080 (s : Reads G) : Core.DefEq G.1 G.2 e19869 e19840 false :=
  baseFull (.defeq_red e19869 e19870 e19840 false false true (h39323 s) (fun _ => h40079 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40081 (s : Reads G) : Core.DefEq G.1 G.2 e19868 e19840 false :=
  baseFull (.defeq_red e19868 e19869 e19840 false false true (h39322 s) (fun _ => h40080 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40082 (s : Reads G) : Core.DefEq G.1 G.2 e19867 e19840 false :=
  baseFull (.defeq_red e19867 e19868 e19840 false false true (h39321 s) (fun _ => h40081 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40083 (s : Reads G) : Core.DefEq G.1 G.2 e19865 e19840 false :=
  baseFull (.defeq_red e19865 e19867 e19840 false false true (h39320 s) (fun _ => h40082 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40084 (s : Reads G) : Core.DefEq G.1 G.2 e19864 e19840 false :=
  baseFull (.defeq_red e19864 e19865 e19840 false false true (h39315 s) (fun _ => h40083 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40085 (s : Reads G) : Core.DefEq G.1 G.2 e19861 e19840 false :=
  baseFull (.defeq_red e19861 e19864 e19840 false false true (h39314 s) (fun _ => h40084 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40090 (s : Reads G) : Core.DefEq G.1 G.2 e19862 e19841 false :=
  baseFull (.defeq_app e839 e19861 e839 e19840 false false (fun h => (h rfl).elim) (fun _ => h40085 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19861]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19840]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40095 (s : Reads G) : Core.DefEq G.1 G.2 e19863 e19842 false :=
  baseFull (.defeq_app e19862 e19255 e19841 e19283 false false (fun _ => h40090 s) (fun _ => h38298 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19861,e19255]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e19840,e19283]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40096 (s : Reads G) : Core.DefEq G.1 G.2 e19859 e19842 false :=
  baseFull (.defeq_red e19859 e19863 e19842 false false true (h39313 s) (fun _ => h40095 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40097 (s : Reads G) : Core.DefEq G.1 G.2 e19842 e19859 false :=
  baseFull (.defeq_symm e19842 e19859 false false (h40096 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h40098 (s : Reads G) : Core.DefEq G.1 G.2 e19851 e19860 false :=
  baseFull (.defeq_pi e19503 e19858 e19842 e19859 e19842 e19859 2 false false (fun _ => relax (h39304 s) (by decide) (by decide)) (by decide) (by decide) (by exact plugCorrect [e19804] rfl e19842 0 (by decide)) (by exact plugCorrect [e19804] rfl e19859 0 (by decide)) (fun _ => h40097 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40099 (s : Reads G) : Core.DefEq G.1 G.2 e19857 e19525 false :=
  baseFull (.defeq_pi e1 e1 e19856 e19524 e19851 e19860 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e19856 0 (by decide)) (by exact plugCorrect [e4972] rfl e19524 0 (by decide)) (fun _ => h40098 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h40101 (s : Reads G) : Core.Check G.1 G.2 e19517 e19526 :=
  baseFull (.check_app_open e19508 e19516 e19527 e19525 e19526 e19857 e19526 (h39131 s) (.inl rfl) (h39291 s) (fun _ => h40099 s) trivial (by exact plugCorrect [e19516] rfl e19526 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40102 (s : Reads G) : Core.Check G.1 G.2 e19520 e19858 :=
  baseFull (.check_app e19517 e4972 e19526 e1 e19522 e1 e19858 (h40101 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e19522 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40105 (s : Reads G) : Core.Check G.1 G.2 e19519 e19526 :=
  baseFull (.check_lam e1 e19518 e19520 e19858 e19522 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e19518 0 (by decide)) (h1 s) (.inl rfl) (h40102 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40115 (s : Reads G) : Core.Check G.1 G.2 e3485 e20159 :=
  baseFull (.check_lam e1 e3484 e19519 e19526 e20158 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3484 0 (by decide)) (h1 s) (.inl rfl) (h40105 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h40118 (s : Reads G) : Core.DefEq G.1 G.2 e19526 e19500 true :=
  baseFull (.defeq_pi e1 e1 e19522 e19499 e19858 e19503 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e19522 0 (by decide)) (by exact plugCorrect [e4972] rfl e19499 0 (by decide)) (fun _ => h39303 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h40119 (s : Reads G) : Core.DefEq G.1 G.2 e20159 e3447 true :=
  baseFull (.defeq_pi e1 e1 e20158 e3446 e19526 e19500 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e20158 0 (by decide)) (by exact plugCorrect [e4964] rfl e3446 0 (by decide)) (fun _ => h40118 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3447
def declValue : Expr := e3485
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ_sub_succ_eq_sub"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h38448 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h40115 s,.inr (relax (h40119 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HAdd") "hAdd")
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 37 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pred")
  | 3 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "rec")
  | 39 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "sub")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 954 => (ConLeche.Name.str .anonymous "congrArg")
  | 96 => (ConLeche.Name.str .anonymous "instAddNat")
  | 101 => (ConLeche.Name.str .anonymous "instHAdd")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | 397 => (ConLeche.Name.str .anonymous "rfl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 997).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 997)) := by decide

end VLean.TermAdmission.NatProofNatSucc_sub_succ_eq_sub
