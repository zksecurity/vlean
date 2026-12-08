import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.StringCertificate.Data
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatWitnessMul
import Proof.TermAdmission.DecidableWitness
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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatMod_ltMatch_1_3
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
private abbrev e13 : Expr := (Expr.pi e1 e1)
private abbrev e2 : Expr := (Expr.sort (Level.param 0))
private abbrev e3 : Expr := (Expr.pi e1 e2)
private abbrev e24 : Expr := (Expr.bvar 1)
private abbrev e7 : Expr := (Expr.const 1 [])
private abbrev e40 : Expr := (Expr.app e24 e7)
private abbrev e6 : Expr := (Expr.bvar 3)
private abbrev e14 : Expr := (Expr.const 2 [])
private abbrev e15 : Expr := (Expr.bvar 0)
private abbrev e16 : Expr := (Expr.app e14 e15)
private abbrev e41 : Expr := (Expr.app e6 e16)
private abbrev e42 : Expr := (Expr.pi e1 e41)
private abbrev e43 : Expr := (Expr.bvar 2)
private abbrev e44 : Expr := (Expr.app e6 e43)
private abbrev e45 : Expr := (Expr.pi e42 e44)
private abbrev e46 : Expr := (Expr.pi e40 e45)
private abbrev e47 : Expr := (Expr.pi e1 e46)
private abbrev e48 : Expr := (Expr.pi e3 e47)
private abbrev e131 : Expr := (Expr.const 15 [])
private abbrev e132 : Expr := (Expr.pi e1 e131)
private abbrev e170 : Expr := (Expr.pi e1 e132)
private abbrev e244 : Expr := (Expr.sort Level.zero)
private abbrev e313 : Expr := (Expr.pi e24 e244)
private abbrev e314 : Expr := (Expr.pi e15 e313)
private abbrev e315 : Expr := (Expr.pi e2 e314)
private abbrev e316 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e317 : Expr := (Expr.app e316 e24)
private abbrev e318 : Expr := (Expr.app e317 e15)
private abbrev e319 : Expr := (Expr.app e318 e15)
private abbrev e320 : Expr := (Expr.pi e15 e319)
private abbrev e321 : Expr := (Expr.pi e2 e320)
private abbrev e387 : Expr := (Expr.pi e15 e1)
private abbrev e388 : Expr := (Expr.app e316 e6)
private abbrev e389 : Expr := (Expr.app e388 e24)
private abbrev e390 : Expr := (Expr.app e389 e15)
private abbrev e271 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e272 : Expr := (Expr.lam e131 e244)
private abbrev e273 : Expr := (Expr.app e271 e272)
private abbrev e274 : Expr := (Expr.const 153 [])
private abbrev e275 : Expr := (Expr.app e273 e274)
private abbrev e276 : Expr := (Expr.const 150 [])
private abbrev e277 : Expr := (Expr.app e275 e276)
private abbrev e278 : Expr := (Expr.const 26 [])
private abbrev e391 : Expr := (Expr.app e278 e44)
private abbrev e121 : Expr := (Expr.app e6 e24)
private abbrev e392 : Expr := (Expr.app e391 e121)
private abbrev e393 : Expr := (Expr.app e277 e392)
private abbrev e394 : Expr := (Expr.pi e390 e393)
private abbrev e395 : Expr := (Expr.pi e43 e394)
private abbrev e396 : Expr := (Expr.pi e24 e395)
private abbrev e397 : Expr := (Expr.pi e387 e396)
private abbrev e398 : Expr := (Expr.pi e2 e397)
private abbrev e519 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e522 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e523 : Expr := (Expr.app e522 e24)
private abbrev e524 : Expr := (Expr.app e523 e15)
private abbrev e525 : Expr := (Expr.pi e524 e43)
private abbrev e526 : Expr := (Expr.pi e1 e525)
private abbrev e527 : Expr := (Expr.pi e519 e526)
private abbrev e535 : Expr := (Expr.const 28 [Level.zero])
private abbrev e536 : Expr := (Expr.app e535 e1)
private abbrev e537 : Expr := (Expr.app e536 e15)
private abbrev e538 : Expr := (Expr.pi e1 e537)
private abbrev e618 : Expr := (Expr.pi e274 e24)
private abbrev e619 : Expr := (Expr.pi e2 e618)
private abbrev e648 : Expr := (Expr.pi e15 e244)
private abbrev e649 : Expr := (Expr.pi e2 e648)
private abbrev e650 : Expr := (Expr.pi e15 e649)
private abbrev e651 : Expr := (Expr.pi e2 e650)
private abbrev e694 : Expr := (Expr.const 173 [(Level.param 0)])
private abbrev e695 : Expr := (Expr.app e694 e24)
private abbrev e696 : Expr := (Expr.app e695 e15)
private abbrev e697 : Expr := (Expr.app e696 e24)
private abbrev e698 : Expr := (Expr.app e697 e15)
private abbrev e699 : Expr := (Expr.pi e15 e698)
private abbrev e700 : Expr := (Expr.pi e2 e699)
private abbrev e245 : Expr := (Expr.pi e1 e244)
private abbrev e748 : Expr := (Expr.pi e1 e245)
private abbrev e749 : Expr := (Expr.const 65 [])
private abbrev e766 : Expr := (Expr.app e749 e15)
private abbrev e767 : Expr := (Expr.app e766 e15)
private abbrev e768 : Expr := (Expr.pi e1 e767)
private abbrev e775 : Expr := (Expr.app e749 e24)
private abbrev e776 : Expr := (Expr.app e775 e15)
private abbrev e777 : Expr := (Expr.app e749 e43)
private abbrev e25 : Expr := (Expr.app e14 e24)
private abbrev e778 : Expr := (Expr.app e777 e25)
private abbrev e779 : Expr := (Expr.pi e776 e778)
private abbrev e780 : Expr := (Expr.pi e1 e779)
private abbrev e781 : Expr := (Expr.pi e1 e780)
private abbrev e2449 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e2450 : Expr := (Expr.app e2449 e15)
private abbrev e732 : Expr := (Expr.pi e43 e244)
private abbrev e733 : Expr := (Expr.pi e24 e732)
private abbrev e2451 : Expr := (Expr.pi e2450 e733)
private abbrev e2452 : Expr := (Expr.pi e519 e2451)
private abbrev e2458 : Expr := (Expr.const 76 [Level.zero])
private abbrev e2459 : Expr := (Expr.app e2458 e1)
private abbrev e798 : Expr := (Expr.pi e776 e244)
private abbrev e799 : Expr := (Expr.pi e1 e798)
private abbrev e800 : Expr := (Expr.app e777 e15)
private abbrev e478 : Expr := (Expr.app e43 e6)
private abbrev e769 : Expr := (Expr.const 66 [])
private abbrev e2483 : Expr := (Expr.app e769 e6)
private abbrev e2484 : Expr := (Expr.app e478 e2483)
private abbrev e19 : Expr := (Expr.bvar 5)
private abbrev e868 : Expr := (Expr.app e749 e19)
private abbrev e869 : Expr := (Expr.app e868 e15)
private abbrev e2485 : Expr := (Expr.app e19 e25)
private abbrev e782 : Expr := (Expr.const 67 [])
private abbrev e30 : Expr := (Expr.bvar 6)
private abbrev e2486 : Expr := (Expr.app e782 e30)
private abbrev e2487 : Expr := (Expr.app e2486 e24)
private abbrev e2488 : Expr := (Expr.app e2487 e15)
private abbrev e2489 : Expr := (Expr.app e2485 e2488)
private abbrev e2490 : Expr := (Expr.pi e869 e2489)
private abbrev e2491 : Expr := (Expr.pi e1 e2490)
private abbrev e11 : Expr := (Expr.bvar 4)
private abbrev e404 : Expr := (Expr.app e11 e6)
private abbrev e1785 : Expr := (Expr.app e404 e43)
private abbrev e2492 : Expr := (Expr.pi e2491 e1785)
private abbrev e2493 : Expr := (Expr.pi e2484 e2492)
private abbrev e2494 : Expr := (Expr.pi e800 e2493)
private abbrev e2495 : Expr := (Expr.pi e1 e2494)
private abbrev e2496 : Expr := (Expr.pi e799 e2495)
private abbrev e2497 : Expr := (Expr.pi e1 e2496)
private abbrev e59 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e60 : Expr := (Expr.app e59 e6)
private abbrev e61 : Expr := (Expr.app e60 e24)
private abbrev e62 : Expr := (Expr.app e11 e15)
private abbrev e63 : Expr := (Expr.app e43 e24)
private abbrev e64 : Expr := (Expr.lam e62 e63)
private abbrev e65 : Expr := (Expr.lam e1 e64)
private abbrev e66 : Expr := (Expr.app e61 e65)
private abbrev e67 : Expr := (Expr.app e66 e43)
private abbrev e68 : Expr := (Expr.lam e42 e67)
private abbrev e69 : Expr := (Expr.lam e40 e68)
private abbrev e70 : Expr := (Expr.lam e1 e69)
private abbrev e71 : Expr := (Expr.lam e3 e70)
private abbrev e528 : Expr := (Expr.proj 28 0 e15)
private abbrev e529 : Expr := (Expr.lam e524 e528)
private abbrev e530 : Expr := (Expr.lam e1 e529)
private abbrev e531 : Expr := (Expr.lam e519 e530)
private abbrev e544 : Expr := (Expr.const 29 [Level.zero])
private abbrev e545 : Expr := (Expr.app e544 e1)
private abbrev e546 : Expr := (Expr.app e545 e15)
private abbrev e547 : Expr := (Expr.app e546 e15)
private abbrev e548 : Expr := (Expr.lam e1 e547)
private abbrev e2453 : Expr := (Expr.proj 76 0 e15)
private abbrev e2454 : Expr := (Expr.lam e2450 e2453)
private abbrev e2455 : Expr := (Expr.lam e519 e2454)
private abbrev e2463 : Expr := (Expr.const 77 [Level.zero])
private abbrev e2464 : Expr := (Expr.app e2463 e1)
private abbrev e2469 : Expr := (Expr.const 70 [])
private abbrev e2470 : Expr := (Expr.app e2464 e2469)
private abbrev e2465 : Expr := (Expr.app e749 e25)
private abbrev e2466 : Expr := (Expr.app e2465 e15)
private abbrev e2467 : Expr := (Expr.lam e1 e2466)
private abbrev e2468 : Expr := (Expr.lam e1 e2467)
private abbrev e2517 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e2518 : Expr := (Expr.lam e1 e1)
private abbrev e2519 : Expr := (Expr.app e2517 e2518)
private abbrev e2520 : Expr := (Expr.app e2519 e15)
private abbrev e451 : Expr := (Expr.natLit 0)
private abbrev e2521 : Expr := (Expr.app e2520 e451)
private abbrev e453 : Expr := (Expr.natLit 1)
private abbrev e2522 : Expr := (Expr.lam e1 e453)
private abbrev e2523 : Expr := (Expr.app e2521 e2522)
private abbrev e2524 : Expr := (Expr.lam e1 e2523)
private abbrev e4409 : Expr := (Expr.fvar 1 e1)
private abbrev e4425 : Expr := (Expr.app e14 e4409)
private abbrev e4417 : Expr := (Expr.fvar 2 e1)
private abbrev e4433 : Expr := (Expr.app e14 e4417)
private abbrev e4542 : Expr := (Expr.fvar 5 e1)
private abbrev e4386 : Expr := (Expr.fvar 0 e1)
private abbrev e4858 : Expr := (Expr.pi e245 e47)
private abbrev e250 : Expr := (Expr.const 11 [Level.zero])
private abbrev e4869 : Expr := (Expr.fvar 4 e1)
private abbrev e4616 : Expr := (Expr.pi e1 e0)
private abbrev e5051 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5124 : Expr := (Expr.app e5051 e6)
private abbrev e5313 : Expr := (Expr.app e5124 e24)
private abbrev e5314 : Expr := (Expr.app e5313 e65)
private abbrev e5315 : Expr := (Expr.app e5314 e43)
private abbrev e5316 : Expr := (Expr.lam e42 e5315)
private abbrev e5317 : Expr := (Expr.lam e40 e5316)
private abbrev e5318 : Expr := (Expr.lam e1 e5317)
private abbrev e5319 : Expr := (Expr.lam e4616 e5318)
private abbrev e5828 : Expr := (Expr.pi e0 e314)
private abbrev e402 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e403 : Expr := (Expr.app e402 e1)
private abbrev e6014 : Expr := (Expr.app e535 e24)
private abbrev e6015 : Expr := (Expr.app e6014 e15)
private abbrev e6016 : Expr := (Expr.pi e6015 e43)
private abbrev e6017 : Expr := (Expr.pi e1 e6016)
private abbrev e6018 : Expr := (Expr.pi e0 e6017)
private abbrev e532 : Expr := (Expr.const 31 [Level.zero])
private abbrev e6019 : Expr := (Expr.pi e537 e1)
private abbrev e6020 : Expr := (Expr.pi e1 e6019)
private abbrev e533 : Expr := (Expr.app e532 e1)
private abbrev e6021 : Expr := (Expr.app e536 e451)
private abbrev e6022 : Expr := (Expr.pi e6021 e1)
private abbrev e534 : Expr := (Expr.app e533 e451)
private abbrev e549 : Expr := (Expr.const 32 [])
private abbrev e550 : Expr := (Expr.app e549 e451)
private abbrev e551 : Expr := (Expr.app e534 e550)
private abbrev e6182 : Expr := (Expr.lam e6015 e528)
private abbrev e6183 : Expr := (Expr.lam e1 e6182)
private abbrev e6184 : Expr := (Expr.lam e0 e6183)
private abbrev e6185 : Expr := (Expr.app e6184 e1)
private abbrev e6186 : Expr := (Expr.app e6185 e451)
private abbrev e6187 : Expr := (Expr.app e6186 e550)
private abbrev e6188 : Expr := (Expr.lam e537 e528)
private abbrev e6189 : Expr := (Expr.lam e1 e6188)
private abbrev e6190 : Expr := (Expr.app e6189 e451)
private abbrev e6191 : Expr := (Expr.lam e6021 e528)
private abbrev e6192 : Expr := (Expr.app e6191 e550)
private abbrev e6193 : Expr := (Expr.proj 28 0 e550)
private abbrev e6194 : Expr := (Expr.app e548 e451)
private abbrev e6195 : Expr := (Expr.app e545 e451)
private abbrev e6196 : Expr := (Expr.app e6195 e451)
private abbrev e6206 : Expr := (Expr.fvar 6 e1)
private abbrev e6318 : Expr := (Expr.pi e244 e618)
private abbrev e620 : Expr := (Expr.const 156 [Level.zero])
private abbrev e6365 : Expr := (Expr.pi e244 e648)
private abbrev e6366 : Expr := (Expr.pi e15 e6365)
private abbrev e6367 : Expr := (Expr.pi e244 e6366)
private abbrev e652 : Expr := (Expr.const 173 [Level.zero])
private abbrev e6388 : Expr := (Expr.app e402 e24)
private abbrev e6389 : Expr := (Expr.app e6388 e15)
private abbrev e6390 : Expr := (Expr.app e6389 e15)
private abbrev e6391 : Expr := (Expr.pi e15 e6390)
private abbrev e6392 : Expr := (Expr.pi e0 e6391)
private abbrev e676 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e6321 : Expr := (Expr.app e402 e6)
private abbrev e6397 : Expr := (Expr.app e6321 e24)
private abbrev e6398 : Expr := (Expr.app e6397 e15)
private abbrev e6399 : Expr := (Expr.pi e6398 e393)
private abbrev e6400 : Expr := (Expr.pi e43 e6399)
private abbrev e6401 : Expr := (Expr.pi e24 e6400)
private abbrev e6402 : Expr := (Expr.pi e387 e6401)
private abbrev e6403 : Expr := (Expr.pi e0 e6402)
private abbrev e682 : Expr := (Expr.const 192 [(Level.succ Level.zero)])
private abbrev e151 : Expr := (Expr.const 16 [])
private abbrev e4893 : Expr := (Expr.app e272 e151)
private abbrev e147 : Expr := (Expr.const 17 [])
private abbrev e4894 : Expr := (Expr.app e272 e147)
private abbrev e6801 : Expr := (Expr.lam e4894 e24)
private abbrev e6802 : Expr := (Expr.lam e4893 e6801)
private abbrev e4890 : Expr := (Expr.pi e131 e0)
private abbrev e265 : Expr := (Expr.app e15 e151)
private abbrev e266 : Expr := (Expr.app e24 e147)
private abbrev e6786 : Expr := (Expr.lam e266 e24)
private abbrev e6787 : Expr := (Expr.lam e265 e6786)
private abbrev e6789 : Expr := (Expr.lam e4890 e6787)
private abbrev e6798 : Expr := (Expr.app e6789 e272)
private abbrev e6803 : Expr := (Expr.app e6802 e274)
private abbrev e6799 : Expr := (Expr.app e6798 e274)
private abbrev e6804 : Expr := (Expr.lam e4894 e274)
private abbrev e6805 : Expr := (Expr.app e6804 e276)
private abbrev e6800 : Expr := (Expr.app e6799 e276)
private abbrev e6822 : Expr := (Expr.app e652 e24)
private abbrev e6823 : Expr := (Expr.app e6822 e15)
private abbrev e6824 : Expr := (Expr.app e6823 e24)
private abbrev e6825 : Expr := (Expr.app e6824 e15)
private abbrev e6826 : Expr := (Expr.pi e15 e6825)
private abbrev e6827 : Expr := (Expr.pi e244 e6826)
private abbrev e701 : Expr := (Expr.const 174 [Level.zero])
private abbrev e3532 : Expr := (Expr.app e403 e15)
private abbrev e3533 : Expr := (Expr.app e3532 e15)
private abbrev e10821 : Expr := (Expr.pi e1 e3533)
private abbrev e1645 : Expr := (Expr.app e676 e1)
private abbrev e11671 : Expr := (Expr.app e14 e451)
private abbrev e4544 : Expr := (Expr.app e14 e4542)
private abbrev e14639 : Expr := (Expr.app e2458 e15)
private abbrev e14640 : Expr := (Expr.pi e14639 e733)
private abbrev e14641 : Expr := (Expr.pi e0 e14640)
private abbrev e2456 : Expr := (Expr.const 79 [Level.zero])
private abbrev e14642 : Expr := (Expr.pi e2459 e748)
private abbrev e2457 : Expr := (Expr.app e2456 e1)
private abbrev e2471 : Expr := (Expr.const 80 [])
private abbrev e2472 : Expr := (Expr.app e2457 e2471)
private abbrev e14657 : Expr := (Expr.lam e14639 e2453)
private abbrev e14658 : Expr := (Expr.lam e0 e14657)
private abbrev e14659 : Expr := (Expr.app e14658 e1)
private abbrev e14660 : Expr := (Expr.app e14659 e2471)
private abbrev e14663 : Expr := (Expr.lam e2459 e2453)
private abbrev e14664 : Expr := (Expr.app e14663 e2471)
private abbrev e14665 : Expr := (Expr.proj 76 0 e2471)
private abbrev e2549 : Expr := (Expr.const 69 [])
private abbrev e2553 : Expr := (Expr.app e403 e7)
private abbrev e2415 : Expr := (Expr.app e403 e24)
private abbrev e3501 : Expr := (Expr.app e2415 e15)
private abbrev e15041 : Expr := (Expr.pi e3501 e393)
private abbrev e15042 : Expr := (Expr.pi e1 e15041)
private abbrev e15043 : Expr := (Expr.pi e1 e15042)
private abbrev e15044 : Expr := (Expr.pi e13 e15043)
private abbrev e2581 : Expr := (Expr.app e682 e1)
private abbrev e2582 : Expr := (Expr.const 179 [])
private abbrev e15045 : Expr := (Expr.app e2582 e43)
private abbrev e15046 : Expr := (Expr.app e278 e15045)
private abbrev e15047 : Expr := (Expr.app e2582 e24)
private abbrev e15048 : Expr := (Expr.app e15046 e15047)
private abbrev e15049 : Expr := (Expr.app e277 e15048)
private abbrev e15050 : Expr := (Expr.pi e3501 e15049)
private abbrev e15051 : Expr := (Expr.pi e1 e15050)
private abbrev e15052 : Expr := (Expr.pi e1 e15051)
private abbrev e2583 : Expr := (Expr.app e2581 e2582)
private abbrev e15053 : Expr := (Expr.app e2553 e15)
private abbrev e15054 : Expr := (Expr.app e2582 e7)
private abbrev e15055 : Expr := (Expr.app e278 e15054)
private abbrev e15056 : Expr := (Expr.app e15055 e15047)
private abbrev e15057 : Expr := (Expr.app e277 e15056)
private abbrev e15058 : Expr := (Expr.pi e15053 e15057)
private abbrev e15059 : Expr := (Expr.pi e1 e15058)
private abbrev e2584 : Expr := (Expr.app e2583 e7)
private abbrev e15064 : Expr := (Expr.app e2524 e7)
private abbrev e15065 : Expr := (Expr.app e2519 e7)
private abbrev e15066 : Expr := (Expr.app e15065 e451)
private abbrev e15067 : Expr := (Expr.app e15066 e2522)
private abbrev e15068 : Expr := (Expr.app e5319 e2518)
private abbrev e15069 : Expr := (Expr.app e15068 e7)
private abbrev e15070 : Expr := (Expr.app e15069 e451)
private abbrev e15071 : Expr := (Expr.app e15070 e2522)
private abbrev e14796 : Expr := (Expr.app e2518 e7)
private abbrev e14797 : Expr := (Expr.app e2518 e16)
private abbrev e14798 : Expr := (Expr.pi e1 e14797)
private abbrev e15072 : Expr := (Expr.app e5051 e2518)
private abbrev e15073 : Expr := (Expr.app e15072 e24)
private abbrev e14807 : Expr := (Expr.app e2518 e15)
private abbrev e15074 : Expr := (Expr.lam e14807 e63)
private abbrev e15075 : Expr := (Expr.lam e1 e15074)
private abbrev e15076 : Expr := (Expr.app e15073 e15075)
private abbrev e15077 : Expr := (Expr.app e15076 e43)
private abbrev e15078 : Expr := (Expr.lam e14798 e15077)
private abbrev e15079 : Expr := (Expr.lam e14796 e15078)
private abbrev e15080 : Expr := (Expr.lam e1 e15079)
private abbrev e15081 : Expr := (Expr.app e15080 e7)
private abbrev e15082 : Expr := (Expr.app e15076 e7)
private abbrev e15083 : Expr := (Expr.lam e14798 e15082)
private abbrev e15084 : Expr := (Expr.lam e14796 e15083)
private abbrev e15085 : Expr := (Expr.app e15084 e451)
private abbrev e15086 : Expr := (Expr.app e15072 e451)
private abbrev e15087 : Expr := (Expr.app e15086 e15075)
private abbrev e15088 : Expr := (Expr.app e15087 e7)
private abbrev e15089 : Expr := (Expr.lam e14798 e15088)
private abbrev e15090 : Expr := (Expr.app e15089 e2522)
private abbrev e15091 : Expr := (Expr.app e2522 e24)
private abbrev e15092 : Expr := (Expr.lam e14807 e15091)
private abbrev e15093 : Expr := (Expr.lam e1 e15092)
private abbrev e15094 : Expr := (Expr.app e15086 e15093)
private abbrev e15095 : Expr := (Expr.app e15094 e7)
private abbrev e49 : Expr := (Expr.app e15 e7)
private abbrev e50 : Expr := (Expr.app e43 e15)
private abbrev e51 : Expr := (Expr.app e6 e25)
private abbrev e52 : Expr := (Expr.pi e50 e51)
private abbrev e53 : Expr := (Expr.pi e1 e52)
private abbrev e6711 : Expr := (Expr.lam e53 e24)
private abbrev e6712 : Expr := (Expr.lam e49 e6711)
private abbrev e6714 : Expr := (Expr.lam e4616 e6712)
private abbrev e15096 : Expr := (Expr.app e6714 e2518)
private abbrev e15097 : Expr := (Expr.app e15096 e451)
private abbrev e15098 : Expr := (Expr.app e15097 e15093)
private abbrev e15099 : Expr := (Expr.app e2518 e25)
private abbrev e15100 : Expr := (Expr.pi e14807 e15099)
private abbrev e15101 : Expr := (Expr.pi e1 e15100)
private abbrev e15102 : Expr := (Expr.lam e15101 e24)
private abbrev e15103 : Expr := (Expr.lam e14796 e15102)
private abbrev e15104 : Expr := (Expr.app e15103 e451)
private abbrev e15105 : Expr := (Expr.lam e15101 e451)
private abbrev e15106 : Expr := (Expr.app e15105 e15093)
private abbrev e256 : Expr := (Expr.app e24 e15)
private abbrev e15127 : Expr := (Expr.app e15072 e43)
private abbrev e15128 : Expr := (Expr.app e15127 e24)
private abbrev e15129 : Expr := (Expr.app e15128 e15)
private abbrev e15130 : Expr := (Expr.app e256 e15129)
private abbrev e15131 : Expr := (Expr.lam e1 e15130)
private abbrev e15132 : Expr := (Expr.lam e15101 e15131)
private abbrev e15133 : Expr := (Expr.lam e14796 e15132)
private abbrev e5125 : Expr := (Expr.app e5124 e43)
private abbrev e5126 : Expr := (Expr.app e5125 e24)
private abbrev e5127 : Expr := (Expr.app e5126 e15)
private abbrev e5128 : Expr := (Expr.app e256 e5127)
private abbrev e5129 : Expr := (Expr.lam e1 e5128)
private abbrev e5130 : Expr := (Expr.lam e53 e5129)
private abbrev e5131 : Expr := (Expr.lam e49 e5130)
private abbrev e5132 : Expr := (Expr.lam e4616 e5131)
private abbrev e15123 : Expr := (Expr.app e5132 e2518)
private abbrev e15134 : Expr := (Expr.app e15133 e451)
private abbrev e15124 : Expr := (Expr.app e15123 e451)
private abbrev e15135 : Expr := (Expr.app e15086 e24)
private abbrev e15136 : Expr := (Expr.app e15135 e15)
private abbrev e15137 : Expr := (Expr.app e256 e15136)
private abbrev e15138 : Expr := (Expr.lam e1 e15137)
private abbrev e15139 : Expr := (Expr.lam e15101 e15138)
private abbrev e15140 : Expr := (Expr.app e15139 e15093)
private abbrev e15125 : Expr := (Expr.app e15124 e15093)
private abbrev e15141 : Expr := (Expr.app e15093 e15)
private abbrev e15142 : Expr := (Expr.app e15094 e15)
private abbrev e15143 : Expr := (Expr.app e15141 e15142)
private abbrev e15144 : Expr := (Expr.lam e1 e15143)
private abbrev e15229 : Expr := (Expr.app e2553 e7)
private abbrev e2606 : Expr := (Expr.app e1645 e7)
private abbrev e3366 : Expr := (Expr.app e2472 e551)
private abbrev e19072 : Expr := (Expr.app e3366 e4409)
private abbrev e19209 : Expr := (Expr.app e3366 e4386)
private abbrev e19260 : Expr := (Expr.app e3366 e4417)
private abbrev e19294 : Expr := (Expr.app e3366 e4425)
private abbrev e19301 : Expr := (Expr.fvar 2 e19294)
private abbrev e3456 : Expr := (Expr.app e3366 e7)
private abbrev e19488 : Expr := (Expr.app e14660 e551)
private abbrev e19489 : Expr := (Expr.app e19488 e7)
private abbrev e19491 : Expr := (Expr.app e14665 e551)
private abbrev e19493 : Expr := (Expr.app e19491 e7)
private abbrev e19494 : Expr := (Expr.app e2469 e551)
private abbrev e19495 : Expr := (Expr.app e19494 e7)
private abbrev e19215 : Expr := (Expr.fvar 2 e19072)
private abbrev e24558 : Expr := (Expr.pi e19209 e244)
private abbrev e23904 : Expr := (Expr.fvar 1 e19209)
private abbrev e3367 : Expr := (Expr.app e3366 e15)
private abbrev e4290 : Expr := (Expr.pi e3367 e244)
private abbrev e4291 : Expr := (Expr.pi e1 e4290)
private abbrev e4292 : Expr := (Expr.pi e1 e4291)
private abbrev e24559 : Expr := (Expr.fvar 0 e4292)
private abbrev e24560 : Expr := (Expr.app e24559 e551)
private abbrev e24599 : Expr := (Expr.pi e19294 e244)
private abbrev e24595 : Expr := (Expr.app e24560 e4425)
private abbrev e24598 : Expr := (Expr.app e24595 e19301)
private abbrev e24596 : Expr := (Expr.app e24595 e15)
private abbrev e24597 : Expr := (Expr.pi e19294 e24596)
private abbrev e3422 : Expr := (Expr.app e3366 e16)
private abbrev e24561 : Expr := (Expr.app e24560 e25)
private abbrev e24562 : Expr := (Expr.app e24561 e15)
private abbrev e24563 : Expr := (Expr.pi e3422 e24562)
private abbrev e24564 : Expr := (Expr.pi e1 e24563)
private abbrev e24601 : Expr := (Expr.app e24559 e4425)
private abbrev e19335 : Expr := (Expr.pi e19260 e244)
private abbrev e24606 : Expr := (Expr.app e24601 e4417)
private abbrev e24591 : Expr := (Expr.fvar 3 e19260)
private abbrev e24609 : Expr := (Expr.app e24606 e24591)
private abbrev e24607 : Expr := (Expr.app e24606 e15)
private abbrev e24608 : Expr := (Expr.pi e19260 e24607)
private abbrev e24602 : Expr := (Expr.app e24601 e24)
private abbrev e24603 : Expr := (Expr.app e24602 e15)
private abbrev e24604 : Expr := (Expr.pi e3367 e24603)
private abbrev e24605 : Expr := (Expr.pi e1 e24604)
private abbrev e565 : Expr := (Expr.app e14 e43)
private abbrev e24565 : Expr := (Expr.app e24559 e565)
private abbrev e24566 : Expr := (Expr.app e24565 e24)
private abbrev e24567 : Expr := (Expr.app e24566 e15)
private abbrev e24568 : Expr := (Expr.pi e3367 e24567)
private abbrev e24569 : Expr := (Expr.pi e1 e24568)
private abbrev e24570 : Expr := (Expr.pi e1 e24569)
private abbrev e24579 : Expr := (Expr.app e24559 e4409)
private abbrev e24586 : Expr := (Expr.app e24579 e4417)
private abbrev e24592 : Expr := (Expr.app e24586 e24591)
private abbrev e24593 : Expr := (Expr.pi e24570 e24592)
private abbrev e24610 : Expr := (Expr.fvar 4 e24570)
private abbrev e24594 : Expr := (Expr.pi e24564 e24593)
private abbrev e24600 : Expr := (Expr.fvar 4 e24564)
private abbrev e24587 : Expr := (Expr.app e24586 e43)
private abbrev e24588 : Expr := (Expr.pi e24570 e24587)
private abbrev e24589 : Expr := (Expr.pi e24564 e24588)
private abbrev e24590 : Expr := (Expr.pi e19260 e24589)
private abbrev e24580 : Expr := (Expr.app e24579 e6)
private abbrev e24581 : Expr := (Expr.app e24580 e43)
private abbrev e24582 : Expr := (Expr.pi e24570 e24581)
private abbrev e24583 : Expr := (Expr.pi e24564 e24582)
private abbrev e24584 : Expr := (Expr.pi e3367 e24583)
private abbrev e24585 : Expr := (Expr.pi e1 e24584)
private abbrev e24571 : Expr := (Expr.app e24559 e11)
private abbrev e24572 : Expr := (Expr.app e24571 e6)
private abbrev e24573 : Expr := (Expr.app e24572 e43)
private abbrev e24574 : Expr := (Expr.pi e24570 e24573)
private abbrev e24575 : Expr := (Expr.pi e24564 e24574)
private abbrev e24576 : Expr := (Expr.pi e3367 e24575)
private abbrev e24577 : Expr := (Expr.pi e1 e24576)
private abbrev e24578 : Expr := (Expr.pi e1 e24577)
private abbrev e556 : Expr := (Expr.app e19 e551)
private abbrev e4293 : Expr := (Expr.app e556 e25)
private abbrev e4294 : Expr := (Expr.app e4293 e15)
private abbrev e4295 : Expr := (Expr.pi e3422 e4294)
private abbrev e4296 : Expr := (Expr.pi e1 e4295)
private abbrev e23 : Expr := (Expr.bvar 7)
private abbrev e566 : Expr := (Expr.app e23 e565)
private abbrev e4297 : Expr := (Expr.app e566 e24)
private abbrev e4298 : Expr := (Expr.app e4297 e15)
private abbrev e4299 : Expr := (Expr.pi e3367 e4298)
private abbrev e4300 : Expr := (Expr.pi e1 e4299)
private abbrev e4301 : Expr := (Expr.pi e1 e4300)
private abbrev e407 : Expr := (Expr.app e19 e11)
private abbrev e466 : Expr := (Expr.app e407 e6)
private abbrev e572 : Expr := (Expr.app e466 e43)
private abbrev e4302 : Expr := (Expr.pi e4301 e572)
private abbrev e4303 : Expr := (Expr.pi e4296 e4302)
private abbrev e4304 : Expr := (Expr.pi e3367 e4303)
private abbrev e4305 : Expr := (Expr.pi e1 e4304)
private abbrev e4306 : Expr := (Expr.pi e1 e4305)
private abbrev e4307 : Expr := (Expr.pi e4292 e4306)
private abbrev e24689 : Expr := (Expr.app e24559 e4869)
private abbrev e24690 : Expr := (Expr.app e24689 e4417)
private abbrev e24691 : Expr := (Expr.app e24690 e24591)
private abbrev e24611 : Expr := (Expr.app e24559 e15)
private abbrev e24646 : Expr := (Expr.app e24611 e4417)
private abbrev e24663 : Expr := (Expr.app e24646 e24591)
private abbrev e24664 : Expr := (Expr.lam e1 e24663)
private abbrev e24692 : Expr := (Expr.app e24664 e7)
private abbrev e24693 : Expr := (Expr.app e24664 e16)
private abbrev e24694 : Expr := (Expr.pi e1 e24693)
private abbrev e24695 : Expr := (Expr.app e24664 e43)
private abbrev e24696 : Expr := (Expr.pi e24694 e24695)
private abbrev e24697 : Expr := (Expr.pi e24692 e24696)
private abbrev e24698 : Expr := (Expr.pi e1 e24697)
private abbrev e24665 : Expr := (Expr.app e250 e24664)
private abbrev e24699 : Expr := (Expr.app e24664 e4409)
private abbrev e24700 : Expr := (Expr.pi e24694 e24699)
private abbrev e24701 : Expr := (Expr.pi e24692 e24700)
private abbrev e24666 : Expr := (Expr.app e24665 e4409)
private abbrev e24617 : Expr := (Expr.app e24559 e7)
private abbrev e19212 : Expr := (Expr.pi e19072 e244)
private abbrev e24702 : Expr := (Expr.app e24617 e4409)
private abbrev e24705 : Expr := (Expr.app e24702 e19215)
private abbrev e24703 : Expr := (Expr.app e24702 e15)
private abbrev e24704 : Expr := (Expr.pi e19072 e24703)
private abbrev e24618 : Expr := (Expr.app e24617 e24)
private abbrev e24619 : Expr := (Expr.app e24618 e15)
private abbrev e24620 : Expr := (Expr.pi e3367 e24619)
private abbrev e24621 : Expr := (Expr.lam e1 e24620)
private abbrev e24706 : Expr := (Expr.app e24621 e7)
private abbrev e24707 : Expr := (Expr.app e24621 e16)
private abbrev e24708 : Expr := (Expr.pi e1 e24707)
private abbrev e24709 : Expr := (Expr.app e24621 e43)
private abbrev e24710 : Expr := (Expr.pi e24708 e24709)
private abbrev e24711 : Expr := (Expr.pi e24706 e24710)
private abbrev e24712 : Expr := (Expr.pi e1 e24711)
private abbrev e24622 : Expr := (Expr.app e250 e24621)
private abbrev e24713 : Expr := (Expr.app e24621 e4417)
private abbrev e24714 : Expr := (Expr.pi e24708 e24713)
private abbrev e24715 : Expr := (Expr.pi e24706 e24714)
private abbrev e24651 : Expr := (Expr.app e24622 e4417)
private abbrev e24749 : Expr := (Expr.pi e3456 e244)
private abbrev e24624 : Expr := (Expr.app e24617 e7)
private abbrev e24716 : Expr := (Expr.fvar 1 e3456)
private abbrev e24717 : Expr := (Expr.app e24624 e24716)
private abbrev e24750 : Expr := (Expr.pi e274 e24717)
private abbrev e24718 : Expr := (Expr.app e620 e24717)
private abbrev e4322 : Expr := (Expr.app e14 e551)
private abbrev e4324 : Expr := (Expr.app e749 e4322)
private abbrev e4325 : Expr := (Expr.app e4324 e15)
private abbrev e24751 : Expr := (Expr.pi e4325 e244)
private abbrev e24752 : Expr := (Expr.pi e1 e24751)
private abbrev e24753 : Expr := (Expr.app e43 e4322)
private abbrev e4342 : Expr := (Expr.app e769 e4322)
private abbrev e24754 : Expr := (Expr.app e24753 e4342)
private abbrev e4353 : Expr := (Expr.app e782 e4322)
private abbrev e24755 : Expr := (Expr.app e4353 e24)
private abbrev e24756 : Expr := (Expr.app e24755 e15)
private abbrev e24757 : Expr := (Expr.app e2485 e24756)
private abbrev e24758 : Expr := (Expr.pi e4325 e24757)
private abbrev e24759 : Expr := (Expr.pi e1 e24758)
private abbrev e24760 : Expr := (Expr.pi e24759 e1785)
private abbrev e24761 : Expr := (Expr.pi e24754 e24760)
private abbrev e24762 : Expr := (Expr.pi e4325 e24761)
private abbrev e24763 : Expr := (Expr.pi e1 e24762)
private abbrev e24764 : Expr := (Expr.pi e24752 e24763)
private abbrev e4323 : Expr := (Expr.app e2549 e4322)
private abbrev e24765 : Expr := (Expr.app e4324 e4417)
private abbrev e24766 : Expr := (Expr.app e2553 e4417)
private abbrev e24777 : Expr := (Expr.pi e3456 e6365)
private abbrev e4326 : Expr := (Expr.app e652 e3456)
private abbrev e24719 : Expr := (Expr.app e4326 e24716)
private abbrev e24778 : Expr := (Expr.pi e24765 e244)
private abbrev e24767 : Expr := (Expr.app e24719 e24765)
private abbrev e24772 : Expr := (Expr.fvar 3 e24765)
private abbrev e24773 : Expr := (Expr.app e24767 e24772)
private abbrev e24774 : Expr := (Expr.pi e24773 e274)
private abbrev e24779 : Expr := (Expr.fvar 4 e24773)
private abbrev e24775 : Expr := (Expr.pi e24766 e24774)
private abbrev e24776 : Expr := (Expr.fvar 4 e24766)
private abbrev e24768 : Expr := (Expr.app e24767 e24)
private abbrev e24769 : Expr := (Expr.pi e24768 e274)
private abbrev e24770 : Expr := (Expr.pi e24766 e24769)
private abbrev e24771 : Expr := (Expr.lam e24765 e24770)
private abbrev e2554 : Expr := (Expr.app e2553 e24)
private abbrev e4328 : Expr := (Expr.app e4324 e43)
private abbrev e24720 : Expr := (Expr.app e24719 e4328)
private abbrev e24721 : Expr := (Expr.app e24720 e24)
private abbrev e24722 : Expr := (Expr.pi e24721 e274)
private abbrev e24723 : Expr := (Expr.pi e2554 e24722)
private abbrev e24724 : Expr := (Expr.lam e4325 e24723)
private abbrev e24725 : Expr := (Expr.lam e1 e24724)
private abbrev e24780 : Expr := (Expr.app e24725 e4322)
private abbrev e24781 : Expr := (Expr.app e24780 e4342)
private abbrev e24782 : Expr := (Expr.app e24725 e25)
private abbrev e24783 : Expr := (Expr.app e24782 e24756)
private abbrev e24784 : Expr := (Expr.pi e4325 e24783)
private abbrev e24785 : Expr := (Expr.pi e1 e24784)
private abbrev e24786 : Expr := (Expr.app e24725 e6)
private abbrev e24787 : Expr := (Expr.app e24786 e43)
private abbrev e24788 : Expr := (Expr.pi e24785 e24787)
private abbrev e24789 : Expr := (Expr.pi e24781 e24788)
private abbrev e24790 : Expr := (Expr.pi e4325 e24789)
private abbrev e24791 : Expr := (Expr.pi e1 e24790)
private abbrev e24726 : Expr := (Expr.app e4323 e24725)
private abbrev e24792 : Expr := (Expr.app e4324 e7)
private abbrev e24793 : Expr := (Expr.app e24725 e7)
private abbrev e24794 : Expr := (Expr.app e24793 e43)
private abbrev e24795 : Expr := (Expr.pi e24785 e24794)
private abbrev e24796 : Expr := (Expr.pi e24781 e24795)
private abbrev e24797 : Expr := (Expr.pi e24792 e24796)
private abbrev e24727 : Expr := (Expr.app e24726 e7)
private abbrev e24798 : Expr := (Expr.app e2468 e551)
private abbrev e24799 : Expr := (Expr.app e24798 e7)
private abbrev e24800 : Expr := (Expr.lam e1 e4325)
private abbrev e24801 : Expr := (Expr.app e24800 e7)
private abbrev e24802 : Expr := (Expr.app e24793 e24716)
private abbrev e24803 : Expr := (Expr.pi e24785 e24802)
private abbrev e24804 : Expr := (Expr.pi e24781 e24803)
private abbrev e24728 : Expr := (Expr.app e24727 e24716)
private abbrev e4338 : Expr := (Expr.app e2553 e4322)
private abbrev e4340 : Expr := (Expr.app e4324 e4322)
private abbrev e24808 : Expr := (Expr.pi e4340 e244)
private abbrev e24729 : Expr := (Expr.app e24719 e4340)
private abbrev e24730 : Expr := (Expr.app e24729 e4342)
private abbrev e24731 : Expr := (Expr.pi e24730 e274)
private abbrev e24809 : Expr := (Expr.fvar 2 e24730)
private abbrev e24810 : Expr := (Expr.pi e274 e24731)
private abbrev e24732 : Expr := (Expr.app e620 e24731)
private abbrev e24811 : Expr := (Expr.app e2582 e4322)
private abbrev e24812 : Expr := (Expr.app e15055 e24811)
private abbrev e24813 : Expr := (Expr.app e277 e24812)
private abbrev e24814 : Expr := (Expr.pi e4338 e24813)
private abbrev e4346 : Expr := (Expr.app e2584 e4322)
private abbrev e24805 : Expr := (Expr.fvar 2 e4338)
private abbrev e24806 : Expr := (Expr.app e4346 e24805)
private abbrev e24815 : Expr := (Expr.app e2524 e4322)
private abbrev e24816 : Expr := (Expr.app e2519 e4322)
private abbrev e24817 : Expr := (Expr.app e24816 e451)
private abbrev e24818 : Expr := (Expr.app e24817 e2522)
private abbrev e24819 : Expr := (Expr.app e15068 e4322)
private abbrev e24820 : Expr := (Expr.app e24819 e451)
private abbrev e24821 : Expr := (Expr.app e24820 e2522)
private abbrev e24822 : Expr := (Expr.app e15080 e4322)
private abbrev e24823 : Expr := (Expr.app e15076 e4322)
private abbrev e24824 : Expr := (Expr.lam e14798 e24823)
private abbrev e24825 : Expr := (Expr.lam e14796 e24824)
private abbrev e24826 : Expr := (Expr.app e24825 e451)
private abbrev e24827 : Expr := (Expr.app e15087 e4322)
private abbrev e24828 : Expr := (Expr.lam e14798 e24827)
private abbrev e24829 : Expr := (Expr.app e24828 e2522)
private abbrev e24830 : Expr := (Expr.app e15094 e4322)
private abbrev e24831 : Expr := (Expr.app e15125 e451)
private abbrev e24832 : Expr := (Expr.app e15144 e451)
private abbrev e24833 : Expr := (Expr.app e15093 e451)
private abbrev e24834 : Expr := (Expr.app e15094 e451)
private abbrev e24835 : Expr := (Expr.app e24833 e24834)
private abbrev e24836 : Expr := (Expr.app e2518 e451)
private abbrev e24837 : Expr := (Expr.app e2522 e451)
private abbrev e24838 : Expr := (Expr.lam e24836 e24837)
private abbrev e24839 : Expr := (Expr.app e24838 e24834)
private abbrev e24807 : Expr := (Expr.app e24732 e24806)
private abbrev e24840 : Expr := (Expr.pi e4338 e24731)
private abbrev e4347 : Expr := (Expr.app e4346 e15)
private abbrev e24733 : Expr := (Expr.app e24732 e4347)
private abbrev e24734 : Expr := (Expr.lam e4338 e24733)
private abbrev e24841 : Expr := (Expr.app e24729 e24)
private abbrev e24842 : Expr := (Expr.pi e24841 e274)
private abbrev e24843 : Expr := (Expr.pi e4338 e24842)
private abbrev e24844 : Expr := (Expr.lam e4340 e24843)
private abbrev e24845 : Expr := (Expr.app e24844 e4342)
private abbrev e24735 : Expr := (Expr.app e24728 e24734)
private abbrev e24846 : Expr := (Expr.app e2553 e4433)
private abbrev e24847 : Expr := (Expr.app e4324 e4433)
private abbrev e24868 : Expr := (Expr.pi e24847 e244)
private abbrev e24848 : Expr := (Expr.app e24719 e24847)
private abbrev e24869 : Expr := (Expr.app e4324 e25)
private abbrev e24870 : Expr := (Expr.pi e4325 e24869)
private abbrev e24871 : Expr := (Expr.pi e1 e24870)
private abbrev e24872 : Expr := (Expr.pi e24765 e24847)
private abbrev e24849 : Expr := (Expr.app e4353 e4417)
private abbrev e24859 : Expr := (Expr.app e24849 e24772)
private abbrev e24860 : Expr := (Expr.app e24848 e24859)
private abbrev e24861 : Expr := (Expr.pi e24860 e274)
private abbrev e24873 : Expr := (Expr.fvar 4 e24860)
private abbrev e24874 : Expr := (Expr.pi e274 e24861)
private abbrev e24862 : Expr := (Expr.app e620 e24861)
private abbrev e24875 : Expr := (Expr.app e2582 e4433)
private abbrev e24876 : Expr := (Expr.app e15055 e24875)
private abbrev e24877 : Expr := (Expr.app e277 e24876)
private abbrev e24878 : Expr := (Expr.pi e24846 e24877)
private abbrev e24854 : Expr := (Expr.app e2584 e4433)
private abbrev e24865 : Expr := (Expr.fvar 4 e24846)
private abbrev e24866 : Expr := (Expr.app e24854 e24865)
private abbrev e24879 : Expr := (Expr.app e2524 e4433)
private abbrev e24880 : Expr := (Expr.app e2519 e4433)
private abbrev e24881 : Expr := (Expr.app e24880 e451)
private abbrev e24882 : Expr := (Expr.app e24881 e2522)
private abbrev e24883 : Expr := (Expr.app e15068 e4433)
private abbrev e24884 : Expr := (Expr.app e24883 e451)
private abbrev e24885 : Expr := (Expr.app e24884 e2522)
private abbrev e24886 : Expr := (Expr.app e15080 e4433)
private abbrev e24887 : Expr := (Expr.app e15076 e4433)
private abbrev e24888 : Expr := (Expr.lam e14798 e24887)
private abbrev e24889 : Expr := (Expr.lam e14796 e24888)
private abbrev e24890 : Expr := (Expr.app e24889 e451)
private abbrev e24891 : Expr := (Expr.app e15087 e4433)
private abbrev e24892 : Expr := (Expr.lam e14798 e24891)
private abbrev e24893 : Expr := (Expr.app e24892 e2522)
private abbrev e24894 : Expr := (Expr.app e15094 e4433)
private abbrev e24895 : Expr := (Expr.app e15125 e4417)
private abbrev e24896 : Expr := (Expr.app e15144 e4417)
private abbrev e24897 : Expr := (Expr.app e15093 e4417)
private abbrev e24898 : Expr := (Expr.app e15094 e4417)
private abbrev e24899 : Expr := (Expr.app e24897 e24898)
private abbrev e24900 : Expr := (Expr.app e2518 e4417)
private abbrev e24901 : Expr := (Expr.app e2522 e4417)
private abbrev e24902 : Expr := (Expr.lam e24900 e24901)
private abbrev e24903 : Expr := (Expr.app e24902 e24898)
private abbrev e24867 : Expr := (Expr.app e24862 e24866)
private abbrev e24904 : Expr := (Expr.pi e24846 e24861)
private abbrev e24855 : Expr := (Expr.app e24854 e15)
private abbrev e24863 : Expr := (Expr.app e24862 e24855)
private abbrev e24864 : Expr := (Expr.lam e24846 e24863)
private abbrev e24850 : Expr := (Expr.app e24849 e24)
private abbrev e24851 : Expr := (Expr.app e24848 e24850)
private abbrev e24852 : Expr := (Expr.pi e24851 e274)
private abbrev e24905 : Expr := (Expr.pi e24846 e24852)
private abbrev e24906 : Expr := (Expr.pi e24765 e24905)
private abbrev e24853 : Expr := (Expr.app e620 e24852)
private abbrev e24856 : Expr := (Expr.app e24853 e24855)
private abbrev e24857 : Expr := (Expr.lam e24846 e24856)
private abbrev e24858 : Expr := (Expr.lam e24765 e24857)
private abbrev e2590 : Expr := (Expr.app e2553 e25)
private abbrev e4351 : Expr := (Expr.app e4324 e565)
private abbrev e24736 : Expr := (Expr.app e24719 e4351)
private abbrev e4354 : Expr := (Expr.app e4353 e43)
private abbrev e4355 : Expr := (Expr.app e4354 e24)
private abbrev e24737 : Expr := (Expr.app e24736 e4355)
private abbrev e24738 : Expr := (Expr.pi e24737 e274)
private abbrev e24907 : Expr := (Expr.pi e2590 e24738)
private abbrev e24908 : Expr := (Expr.pi e4325 e24907)
private abbrev e24909 : Expr := (Expr.pi e1 e24908)
private abbrev e24739 : Expr := (Expr.app e620 e24738)
private abbrev e2599 : Expr := (Expr.app e2584 e565)
private abbrev e2600 : Expr := (Expr.app e2599 e15)
private abbrev e24740 : Expr := (Expr.app e24739 e2600)
private abbrev e24741 : Expr := (Expr.lam e2590 e24740)
private abbrev e24742 : Expr := (Expr.lam e4325 e24741)
private abbrev e24743 : Expr := (Expr.lam e1 e24742)
private abbrev e24915 : Expr := (Expr.app e24848 e24)
private abbrev e24916 : Expr := (Expr.pi e24915 e274)
private abbrev e24917 : Expr := (Expr.pi e24846 e24916)
private abbrev e24918 : Expr := (Expr.lam e24847 e24917)
private abbrev e24910 : Expr := (Expr.app e24725 e4433)
private abbrev e24919 : Expr := (Expr.app e24918 e24859)
private abbrev e24914 : Expr := (Expr.app e24910 e24859)
private abbrev e24911 : Expr := (Expr.app e24849 e15)
private abbrev e24912 : Expr := (Expr.app e24910 e24911)
private abbrev e24913 : Expr := (Expr.pi e24765 e24912)
private abbrev e24744 : Expr := (Expr.app e24735 e24743)
private abbrev e24920 : Expr := (Expr.app e24719 e24792)
private abbrev e24921 : Expr := (Expr.app e24920 e24)
private abbrev e24922 : Expr := (Expr.pi e24921 e274)
private abbrev e24923 : Expr := (Expr.pi e15229 e24922)
private abbrev e24924 : Expr := (Expr.lam e24792 e24923)
private abbrev e24925 : Expr := (Expr.app e24924 e24716)
private abbrev e24926 : Expr := (Expr.app e24920 e24716)
private abbrev e24927 : Expr := (Expr.pi e24926 e274)
private abbrev e24928 : Expr := (Expr.pi e15229 e24927)
private abbrev e24745 : Expr := (Expr.app e24744 e2606)
private abbrev e24929 : Expr := (Expr.app e4326 e15)
private abbrev e24930 : Expr := (Expr.app e24929 e3456)
private abbrev e24931 : Expr := (Expr.app e24930 e15)
private abbrev e24932 : Expr := (Expr.pi e3456 e24931)
private abbrev e4365 : Expr := (Expr.app e701 e3456)
private abbrev e24933 : Expr := (Expr.app e24719 e3456)
private abbrev e24934 : Expr := (Expr.app e24933 e24716)
private abbrev e24746 : Expr := (Expr.app e4365 e24716)
private abbrev e24747 : Expr := (Expr.app e24745 e24746)
private abbrev e24748 : Expr := (Expr.app e24718 e24747)
private abbrev e24625 : Expr := (Expr.app e24624 e15)
private abbrev e24935 : Expr := (Expr.pi e3456 e24625)
private abbrev e24626 : Expr := (Expr.app e620 e24625)
private abbrev e4327 : Expr := (Expr.app e4326 e6)
private abbrev e4329 : Expr := (Expr.app e4327 e4328)
private abbrev e4330 : Expr := (Expr.app e4329 e24)
private abbrev e4331 : Expr := (Expr.pi e4330 e274)
private abbrev e4332 : Expr := (Expr.pi e2554 e4331)
private abbrev e4333 : Expr := (Expr.lam e4325 e4332)
private abbrev e4334 : Expr := (Expr.lam e1 e4333)
private abbrev e4335 : Expr := (Expr.app e4323 e4334)
private abbrev e4336 : Expr := (Expr.app e4335 e7)
private abbrev e4337 : Expr := (Expr.app e4336 e15)
private abbrev e4339 : Expr := (Expr.app e4326 e24)
private abbrev e4341 : Expr := (Expr.app e4339 e4340)
private abbrev e4343 : Expr := (Expr.app e4341 e4342)
private abbrev e4344 : Expr := (Expr.pi e4343 e274)
private abbrev e4345 : Expr := (Expr.app e620 e4344)
private abbrev e4348 : Expr := (Expr.app e4345 e4347)
private abbrev e4349 : Expr := (Expr.lam e4338 e4348)
private abbrev e4350 : Expr := (Expr.app e4337 e4349)
private abbrev e4352 : Expr := (Expr.app e4327 e4351)
private abbrev e4356 : Expr := (Expr.app e4352 e4355)
private abbrev e4357 : Expr := (Expr.pi e4356 e274)
private abbrev e4358 : Expr := (Expr.app e620 e4357)
private abbrev e4359 : Expr := (Expr.app e4358 e2600)
private abbrev e4360 : Expr := (Expr.lam e2590 e4359)
private abbrev e4361 : Expr := (Expr.lam e4325 e4360)
private abbrev e4362 : Expr := (Expr.lam e1 e4361)
private abbrev e4363 : Expr := (Expr.app e4350 e4362)
private abbrev e4364 : Expr := (Expr.app e4363 e2606)
private abbrev e4366 : Expr := (Expr.app e4365 e15)
private abbrev e4367 : Expr := (Expr.app e4364 e4366)
private abbrev e24627 : Expr := (Expr.app e24626 e4367)
private abbrev e24628 : Expr := (Expr.lam e3456 e24627)
private abbrev e24652 : Expr := (Expr.app e24651 e24628)
private abbrev e19634 : Expr := (Expr.app e3366 e4544)
private abbrev e24941 : Expr := (Expr.app e24560 e4544)
private abbrev e24942 : Expr := (Expr.app e24941 e15)
private abbrev e24943 : Expr := (Expr.pi e19634 e24942)
private abbrev e24936 : Expr := (Expr.app e24600 e4542)
private abbrev e24939 : Expr := (Expr.fvar 6 e19634)
private abbrev e24944 : Expr := (Expr.app e24941 e24939)
private abbrev e24940 : Expr := (Expr.app e24936 e24939)
private abbrev e24937 : Expr := (Expr.app e24936 e15)
private abbrev e24938 : Expr := (Expr.lam e19634 e24937)
private abbrev e24674 : Expr := (Expr.app e24600 e24)
private abbrev e24675 : Expr := (Expr.app e24674 e15)
private abbrev e24676 : Expr := (Expr.lam e3422 e24675)
private abbrev e24677 : Expr := (Expr.lam e1 e24676)
private abbrev e24946 : Expr := (Expr.app e24617 e4425)
private abbrev e24947 : Expr := (Expr.app e24946 e15)
private abbrev e24948 : Expr := (Expr.pi e19294 e24947)
private abbrev e24945 : Expr := (Expr.app e24621 e4425)
private abbrev e24949 : Expr := (Expr.app e24946 e19301)
private abbrev e24678 : Expr := (Expr.app e24652 e24677)
private abbrev e24950 : Expr := (Expr.app e24617 e4417)
private abbrev e24951 : Expr := (Expr.app e24950 e15)
private abbrev e24952 : Expr := (Expr.pi e19260 e24951)
private abbrev e24953 : Expr := (Expr.app e24950 e24591)
private abbrev e24679 : Expr := (Expr.app e24678 e24591)
private abbrev e24680 : Expr := (Expr.app e24666 e24679)
private abbrev e24683 : Expr := (Expr.fvar 5 e24570)
private abbrev e6207 : Expr := (Expr.app e14 e6206)
private abbrev e24957 : Expr := (Expr.app e24559 e6207)
private abbrev e24958 : Expr := (Expr.app e24957 e24)
private abbrev e24959 : Expr := (Expr.app e24958 e15)
private abbrev e24960 : Expr := (Expr.pi e3367 e24959)
private abbrev e24961 : Expr := (Expr.pi e1 e24960)
private abbrev e24954 : Expr := (Expr.app e24683 e6206)
private abbrev e24962 : Expr := (Expr.app e24957 e4417)
private abbrev e24963 : Expr := (Expr.app e24962 e15)
private abbrev e24964 : Expr := (Expr.pi e19260 e24963)
private abbrev e24955 : Expr := (Expr.app e24954 e4417)
private abbrev e24965 : Expr := (Expr.app e24962 e24591)
private abbrev e24956 : Expr := (Expr.app e24955 e24591)
private abbrev e24966 : Expr := (Expr.app e24559 e16)
private abbrev e24967 : Expr := (Expr.app e24966 e4417)
private abbrev e24968 : Expr := (Expr.app e24967 e24591)
private abbrev e24969 : Expr := (Expr.pi e1 e24968)
private abbrev e24684 : Expr := (Expr.app e24683 e15)
private abbrev e24685 : Expr := (Expr.app e24684 e4417)
private abbrev e24686 : Expr := (Expr.app e24685 e24591)
private abbrev e24687 : Expr := (Expr.lam e1 e24686)
private abbrev e4871 : Expr := (Expr.app e14 e4869)
private abbrev e24970 : Expr := (Expr.app e24559 e4871)
private abbrev e24971 : Expr := (Expr.app e24970 e4417)
private abbrev e24972 : Expr := (Expr.app e24971 e24591)
private abbrev e24973 : Expr := (Expr.app e24664 e4871)
private abbrev e24688 : Expr := (Expr.app e24680 e24687)
private abbrev e24974 : Expr := (Expr.pi e24570 e24699)
private abbrev e24656 : Expr := (Expr.app e256 e4417)
private abbrev e24669 : Expr := (Expr.app e24656 e24591)
private abbrev e24670 : Expr := (Expr.lam e1 e24669)
private abbrev e24681 : Expr := (Expr.app e24680 e24670)
private abbrev e24682 : Expr := (Expr.lam e24570 e24681)
private abbrev e24975 : Expr := (Expr.pi e24564 e24974)
private abbrev e355 : Expr := (Expr.app e121 e15)
private abbrev e4371 : Expr := (Expr.lam e3422 e355)
private abbrev e4372 : Expr := (Expr.lam e1 e4371)
private abbrev e24653 : Expr := (Expr.app e24652 e4372)
private abbrev e24667 : Expr := (Expr.app e24653 e24591)
private abbrev e24668 : Expr := (Expr.app e24666 e24667)
private abbrev e24671 : Expr := (Expr.app e24668 e24670)
private abbrev e24672 : Expr := (Expr.lam e24570 e24671)
private abbrev e24673 : Expr := (Expr.lam e24564 e24672)
private abbrev e24647 : Expr := (Expr.app e24646 e6)
private abbrev e24648 : Expr := (Expr.lam e1 e24647)
private abbrev e24976 : Expr := (Expr.app e24648 e4409)
private abbrev e24977 : Expr := (Expr.pi e24570 e24976)
private abbrev e24978 : Expr := (Expr.pi e24564 e24977)
private abbrev e24979 : Expr := (Expr.pi e19260 e24978)
private abbrev e24649 : Expr := (Expr.app e250 e24648)
private abbrev e24650 : Expr := (Expr.app e24649 e4409)
private abbrev e24654 : Expr := (Expr.app e24653 e43)
private abbrev e24655 : Expr := (Expr.app e24650 e24654)
private abbrev e24657 : Expr := (Expr.app e24656 e6)
private abbrev e24658 : Expr := (Expr.lam e1 e24657)
private abbrev e24659 : Expr := (Expr.app e24655 e24658)
private abbrev e24660 : Expr := (Expr.lam e24570 e24659)
private abbrev e24661 : Expr := (Expr.lam e24564 e24660)
private abbrev e24662 : Expr := (Expr.lam e19260 e24661)
private abbrev e24612 : Expr := (Expr.app e24611 e11)
private abbrev e24613 : Expr := (Expr.app e24612 e6)
private abbrev e24614 : Expr := (Expr.lam e1 e24613)
private abbrev e24980 : Expr := (Expr.app e24614 e4409)
private abbrev e24981 : Expr := (Expr.pi e24570 e24980)
private abbrev e24982 : Expr := (Expr.pi e24564 e24981)
private abbrev e24983 : Expr := (Expr.pi e3367 e24982)
private abbrev e24984 : Expr := (Expr.pi e1 e24983)
private abbrev e24615 : Expr := (Expr.app e250 e24614)
private abbrev e24639 : Expr := (Expr.app e24615 e4409)
private abbrev e24623 : Expr := (Expr.app e24622 e6)
private abbrev e24629 : Expr := (Expr.app e24623 e24628)
private abbrev e24630 : Expr := (Expr.app e24629 e4372)
private abbrev e24631 : Expr := (Expr.app e24630 e43)
private abbrev e24640 : Expr := (Expr.app e24639 e24631)
private abbrev e4376 : Expr := (Expr.app e256 e11)
private abbrev e4377 : Expr := (Expr.app e4376 e6)
private abbrev e4378 : Expr := (Expr.lam e1 e4377)
private abbrev e24641 : Expr := (Expr.app e24640 e4378)
private abbrev e24642 : Expr := (Expr.lam e24570 e24641)
private abbrev e24643 : Expr := (Expr.lam e24564 e24642)
private abbrev e24644 : Expr := (Expr.lam e3367 e24643)
private abbrev e24645 : Expr := (Expr.lam e1 e24644)
private abbrev e24985 : Expr := (Expr.app e24614 e11)
private abbrev e24986 : Expr := (Expr.pi e24570 e24985)
private abbrev e24987 : Expr := (Expr.pi e24564 e24986)
private abbrev e24988 : Expr := (Expr.pi e3367 e24987)
private abbrev e24989 : Expr := (Expr.pi e1 e24988)
private abbrev e24990 : Expr := (Expr.pi e1 e24989)
private abbrev e24616 : Expr := (Expr.app e24615 e11)
private abbrev e24632 : Expr := (Expr.app e24616 e24631)
private abbrev e24633 : Expr := (Expr.app e24632 e4378)
private abbrev e24634 : Expr := (Expr.lam e24570 e24633)
private abbrev e24635 : Expr := (Expr.lam e24564 e24634)
private abbrev e24636 : Expr := (Expr.lam e3367 e24635)
private abbrev e24637 : Expr := (Expr.lam e1 e24636)
private abbrev e24638 : Expr := (Expr.lam e1 e24637)
private abbrev e473 : Expr := (Expr.app e30 e15)
private abbrev e474 : Expr := (Expr.app e473 e11)
private abbrev e4308 : Expr := (Expr.app e474 e6)
private abbrev e4309 : Expr := (Expr.lam e1 e4308)
private abbrev e24991 : Expr := (Expr.app e4309 e11)
private abbrev e24992 : Expr := (Expr.pi e4301 e24991)
private abbrev e24993 : Expr := (Expr.pi e4296 e24992)
private abbrev e24994 : Expr := (Expr.pi e3367 e24993)
private abbrev e24995 : Expr := (Expr.pi e1 e24994)
private abbrev e24996 : Expr := (Expr.pi e1 e24995)
private abbrev e24997 : Expr := (Expr.pi e4292 e24996)
private abbrev e4310 : Expr := (Expr.app e250 e4309)
private abbrev e4311 : Expr := (Expr.app e4310 e11)
private abbrev e78 : Expr := (Expr.app e23 e7)
private abbrev e4312 : Expr := (Expr.app e78 e24)
private abbrev e4313 : Expr := (Expr.app e4312 e15)
private abbrev e4314 : Expr := (Expr.pi e3367 e4313)
private abbrev e4315 : Expr := (Expr.lam e1 e4314)
private abbrev e4316 : Expr := (Expr.app e250 e4315)
private abbrev e4317 : Expr := (Expr.app e4316 e6)
private abbrev e4318 : Expr := (Expr.app e30 e7)
private abbrev e4319 : Expr := (Expr.app e4318 e7)
private abbrev e4320 : Expr := (Expr.app e4319 e15)
private abbrev e4321 : Expr := (Expr.app e620 e4320)
private abbrev e4368 : Expr := (Expr.app e4321 e4367)
private abbrev e4369 : Expr := (Expr.lam e3456 e4368)
private abbrev e4370 : Expr := (Expr.app e4317 e4369)
private abbrev e4373 : Expr := (Expr.app e4370 e4372)
private abbrev e4374 : Expr := (Expr.app e4373 e43)
private abbrev e4375 : Expr := (Expr.app e4311 e4374)
private abbrev e4379 : Expr := (Expr.app e4375 e4378)
private abbrev e4380 : Expr := (Expr.lam e4301 e4379)
private abbrev e4381 : Expr := (Expr.lam e4296 e4380)
private abbrev e4382 : Expr := (Expr.lam e3367 e4381)
private abbrev e4383 : Expr := (Expr.lam e1 e4382)
private abbrev e4384 : Expr := (Expr.lam e1 e4383)
private abbrev e4385 : Expr := (Expr.lam e4292 e4384)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c3 : G.1.constType 1 0 e1 0
  c4 : G.1.constType 2 0 e13 0
  c5 : G.1.constType 11 1 e48 0
  c15 : G.1.constType 26 0 e170 0
  c23 : G.1.constType 153 0 e244 0
  c28 : G.1.constType 170 1 e315 0
  c29 : G.1.constType 171 1 e321 0
  c32 : G.1.constType 192 1 e398 0
  c39 : G.1.constType 31 1 e527 0
  c41 : G.1.constType 32 0 e538 0
  c43 : G.1.constType 156 1 e619 0
  c45 : G.1.constType 173 1 e651 0
  c46 : G.1.constType 174 1 e700 0
  c53 : G.1.constType 65 0 e748 0
  c54 : G.1.constType 66 0 e768 0
  c55 : G.1.constType 67 0 e781 0
  c120 : G.1.constType 79 1 e2452 0
  c122 : G.1.constType 80 0 e2459 0
  c124 : G.1.constType 70 0 e748 0
  c125 : G.1.constType 69 0 e2497 0
  c126 : G.1.constType 179 0 e13 0
  v5 : G.1.constValue 11 e71 0
  v39 : G.1.constValue 31 e531 0
  v41 : G.1.constValue 32 e548 0
  v120 : G.1.constValue 79 e2455 0
  v122 : G.1.constValue 80 e2470 0
  v124 : G.1.constValue 70 e2468 0
  v126 : G.1.constValue 179 e2524 0
  plain3 : G.1.natOpClass 1 = 0
  elim3 : G.1.eliminator 1 = false
  plain5 : G.1.natOpClass 11 = 0
  elim5 : G.1.eliminator 11 = false
  plain23 : G.1.natOpClass 153 = 0
  elim23 : G.1.eliminator 153 = false
  plain39 : G.1.natOpClass 31 = 0
  elim39 : G.1.eliminator 31 = false
  plain41 : G.1.natOpClass 32 = 0
  elim41 : G.1.eliminator 32 = false
  plain45 : G.1.natOpClass 173 = 0
  elim45 : G.1.eliminator 173 = false
  plain53 : G.1.natOpClass 65 = 0
  elim53 : G.1.eliminator 65 = false
  plain120 : G.1.natOpClass 79 = 0
  elim120 : G.1.eliminator 79 = false
  plain122 : G.1.natOpClass 80 = 0
  elim122 : G.1.eliminator 80 = false
  plain124 : G.1.natOpClass 70 = 0
  elim124 : G.1.eliminator 70 = false
  plain126 : G.1.natOpClass 179 = 0
  elim126 : G.1.eliminator 179 = false
  bool : NatReflectsReduction.BoolColumns G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  boolFalse : G.1.constType 16 0 BoolWitness.choice 0
  boolAddrFalse : G.1.boolCtorAddress 16 = some false
  class4 : G.1.natOpClass 2 = 15
  class15 : G.1.natOpClass 26 = 8
  class45 : G.1.natOpClass 173 = 0
  elimSucc : G.1.eliminator 2 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h91 (s : Reads G) : Core.Check G.1 G.2 e7 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c3 (by lv) ⟨by decide, by decide⟩)

private theorem h105 (s : Reads G) : Core.Check G.1 G.2 e14 e13 :=
  baseFull (.check_const 2 0 0 [] e13 e13 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h106 (s : Reads G) : Core.Check G.1 G.2 e4409 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h107 (s : Reads G) : Core.Check G.1 G.2 e4425 e1 :=
  baseFull (.check_app e14 e4409 e13 e1 e1 e1 e1 (h105 s) (.inl rfl) (h106 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4409] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h134 (s : Reads G) : Core.Check G.1 G.2 e4417 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h136 (s : Reads G) : Core.Check G.1 G.2 e4433 e1 :=
  baseFull (.check_app e14 e4417 e13 e1 e1 e1 e1 (h105 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h395 (s : Reads G) : Core.Check G.1 G.2 e4542 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h738 (s : Reads G) : Core.Check G.1 G.2 e4386 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h1339 (s : Reads G) : Core.Check G.1 G.2 e244 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h1432 (s : Reads G) : Core.Check G.1 G.2 e250 e4858 :=
  baseFull (.check_const 11 1 0 [Level.zero] e48 e4858 rfl s.c5 (by lv) ⟨by decide, by decide⟩)

private theorem h1477 (s : Reads G) : Core.Check G.1 G.2 e4869 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h1596 (s : Reads G) : Core.Check G.1 G.2 e274 e244 :=
  baseFull (.check_const 153 0 0 [] e244 e244 rfl s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h1702 (s : Reads G) : Core.Red G.1 G.2 e451 e7 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h2549 (s : Reads G) : Core.Red G.1 G.2 e2517 e5319 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e71 e48 e5319 rfl s.plain5 s.elim5 s.v5 s.c5 (by lv) ⟨by decide, by decide⟩)

private theorem h3967 (s : Reads G) : Core.Check G.1 G.2 e402 e5828 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e315 e5828 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e403 e748 :=
  baseFull (.check_app e402 e1 e5828 e0 e314 e0 e748 (h3967 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e314 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4421 (s : Reads G) : Core.Check G.1 G.2 e451 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h4591 (s : Reads G) : Core.Check G.1 G.2 e532 e6018 :=
  baseFull (.check_const 31 1 0 [Level.zero] e527 e6018 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h4599 (s : Reads G) : Core.Check G.1 G.2 e533 e6020 :=
  baseFull (.check_app e532 e1 e6018 e0 e6017 e0 e6020 (h4591 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e6017 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4606 (s : Reads G) : Core.Check G.1 G.2 e534 e6022 :=
  baseFull (.check_app e533 e451 e6020 e1 e6019 e1 e6022 (h4599 s) (.inl rfl) (h4421 s) (fun h => (h rfl).elim) (by exact plugCorrect [e451] rfl e6019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4608 (s : Reads G) : Core.Check G.1 G.2 e549 e538 :=
  baseFull (.check_const 32 0 0 [] e538 e538 rfl s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h4609 (s : Reads G) : Core.Check G.1 G.2 e550 e6021 :=
  baseFull (.check_app e549 e451 e538 e1 e537 e1 e6021 (h4608 s) (.inl rfl) (h4421 s) (fun h => (h rfl).elim) (by exact plugCorrect [e451] rfl e537 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4611 (s : Reads G) : Core.Check G.1 G.2 e551 e1 :=
  baseFull (.check_app e534 e550 e6022 e6021 e1 e6021 e1 (h4606 s) (.inl rfl) (h4609 s) (fun h => (h rfl).elim) (by exact plugCorrect [e550] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4981 (s : Reads G) : Core.Red G.1 G.2 e532 e6184 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e531 e527 e6184 rfl s.plain39 s.elim39 s.v39 s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h4982 (s : Reads G) : Core.Red G.1 G.2 e533 e6185 :=
  baseFull (.red_app e532 e6184 e1 (h4981 s) ⟨by decide, by decide⟩)

private theorem h4983 (s : Reads G) : Core.Red G.1 G.2 e534 e6186 :=
  baseFull (.red_app e533 e6185 e451 (h4982 s) ⟨by decide, by decide⟩)

private theorem h4984 (s : Reads G) : Core.Red G.1 G.2 e551 e6187 :=
  baseFull (.red_app e534 e6186 e550 (h4983 s) ⟨by decide, by decide⟩)

private theorem h4988 (s : Reads G) : Core.Red G.1 G.2 e6185 e6189 :=
  baseFull (.red_beta e0 e6183 e1 e6189 (by exact plugCorrect [e1] rfl e6183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4989 (s : Reads G) : Core.Red G.1 G.2 e6186 e6190 :=
  baseFull (.red_app e6185 e6189 e451 (h4988 s) ⟨by decide, by decide⟩)

private theorem h4992 (s : Reads G) : Core.Red G.1 G.2 e6190 e6191 :=
  baseFull (.red_beta e1 e6188 e451 e6191 (by exact plugCorrect [e451] rfl e6188 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4993 (s : Reads G) : Core.Red G.1 G.2 e6186 e6191 :=
  baseFull (.red_trans e6186 e6190 e6191 (h4989 s) (h4992 s) ⟨by decide, by decide⟩)

private theorem h4994 (s : Reads G) : Core.Red G.1 G.2 e6187 e6192 :=
  baseFull (.red_app e6186 e6191 e550 (h4993 s) ⟨by decide, by decide⟩)

private theorem h4998 (s : Reads G) : Core.Red G.1 G.2 e6192 e6193 :=
  baseFull (.red_beta e6021 e528 e550 e6193 (by exact plugCorrect [e550] rfl e528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4999 (s : Reads G) : Core.Red G.1 G.2 e6187 e6193 :=
  baseFull (.red_trans e6187 e6192 e6193 (h4994 s) (h4998 s) ⟨by decide, by decide⟩)

private theorem h5001 (s : Reads G) : Core.Red G.1 G.2 e549 e548 :=
  baseFull (.red_delta 32 0 0 [] e548 e538 e548 rfl s.plain41 s.elim41 s.v41 s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h5002 (s : Reads G) : Core.Red G.1 G.2 e550 e6194 :=
  baseFull (.red_app e549 e548 e451 (h5001 s) ⟨by decide, by decide⟩)

private theorem h5006 (s : Reads G) : Core.Red G.1 G.2 e6194 e6196 :=
  baseFull (.red_beta e1 e547 e451 e6196 (by exact plugCorrect [e451] rfl e547 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5007 (s : Reads G) : Core.Red G.1 G.2 e550 e6196 :=
  baseFull (.red_trans e550 e6194 e6196 (h5002 s) (h5006 s) ⟨by decide, by decide⟩)

private theorem h5014 (s : Reads G) : Core.Red G.1 G.2 e6193 e451 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e550 e6196 e451 (.inr (h5007 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e451,e451],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e451,e451],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h5017 (s : Reads G) : Core.DefEq G.1 G.2 e451 e7 true :=
  baseFull (.defeq_red e451 e7 e7 true true false (h1702 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 1 [] []) s.elim3 s.plain3) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5018 (s : Reads G) : Core.DefEq G.1 G.2 e6193 e7 true :=
  baseFull (.defeq_red e6193 e451 e7 true true true (h5014 s) (fun _ => h5017 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5019 (s : Reads G) : Core.DefEq G.1 G.2 e6187 e7 true :=
  baseFull (.defeq_red e6187 e6193 e7 true true true (h4999 s) (fun _ => h5018 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5020 (s : Reads G) : Core.DefEq G.1 G.2 e551 e7 true :=
  baseFull (.defeq_red e551 e6187 e7 true true true (h4984 s) (fun _ => h5019 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5021 (s : Reads G) : Core.DefEq G.1 G.2 e7 e551 true :=
  baseFull (.defeq_symm e7 e551 true true (h5020 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5232 (s : Reads G) : Core.Check G.1 G.2 e6206 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h5366 (s : Reads G) : Core.Check G.1 G.2 e620 e6318 :=
  baseFull (.check_const 156 1 0 [Level.zero] e619 e6318 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h5493 (s : Reads G) : Core.Check G.1 G.2 e652 e6367 :=
  baseFull (.check_const 173 1 0 [Level.zero] e651 e6367 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h5575 (s : Reads G) : Core.Check G.1 G.2 e676 e6392 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e321 e6392 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h5607 (s : Reads G) : Core.Check G.1 G.2 e682 e6403 :=
  baseFull (.check_const 192 1 0 [(Level.succ Level.zero)] e398 e6403 rfl s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h6532 (s : Reads G) : Core.Red G.1 G.2 e6798 e6802 :=
  baseFull (.red_beta e4890 e6787 e272 e6802 (by exact plugCorrect [e272] rfl e6787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6533 (s : Reads G) : Core.Red G.1 G.2 e6799 e6803 :=
  baseFull (.red_app e6798 e6802 e274 (h6532 s) ⟨by decide, by decide⟩)

private theorem h6538 (s : Reads G) : Core.Red G.1 G.2 e6803 e6804 :=
  baseFull (.red_beta e4893 e6801 e274 e6804 (by exact plugCorrect [e274] rfl e6801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6539 (s : Reads G) : Core.Red G.1 G.2 e6799 e6804 :=
  baseFull (.red_trans e6799 e6803 e6804 (h6533 s) (h6538 s) ⟨by decide, by decide⟩)

private theorem h6540 (s : Reads G) : Core.Red G.1 G.2 e6800 e6805 :=
  baseFull (.red_app e6799 e6804 e276 (h6539 s) ⟨by decide, by decide⟩)

private theorem h6542 (s : Reads G) : Core.Red G.1 G.2 e6805 e274 :=
  baseFull (.red_beta e4894 e274 e276 e274 (by exact plugCorrect [e276] rfl e274 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6543 (s : Reads G) : Core.Red G.1 G.2 e6800 e274 :=
  baseFull (.red_trans e6800 e6805 e274 (h6540 s) (h6542 s) ⟨by decide, by decide⟩)

private theorem h6617 (s : Reads G) : Core.Check G.1 G.2 e701 e6827 :=
  baseFull (.check_const 174 1 0 [Level.zero] e700 e6827 rfl s.c46 (by lv) ⟨by decide, by decide⟩)

private theorem h6987 (s : Reads G) : Core.Check G.1 G.2 e769 e768 :=
  baseFull (.check_const 66 0 0 [] e768 e768 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h7064 (s : Reads G) : Core.Check G.1 G.2 e782 e781 :=
  baseFull (.check_const 67 0 0 [] e781 e781 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h7322 (s : Reads G) : Core.Check G.1 G.2 e749 e748 :=
  baseFull (.check_const 65 0 0 [] e748 e748 rfl s.c53 (by lv) ⟨by decide, by decide⟩)

private theorem h17471 (s : Reads G) : Core.Check G.1 G.2 e1645 e10821 :=
  baseFull (.check_app e676 e1 e6392 e0 e6391 e0 e10821 (h5575 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e6391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20617 (s : Reads G) : Core.Red G.1 G.2 e453 e11671 :=
  NaturalLiteral.succLawOne s.literals

private theorem h20633 (s : Reads G) : Core.Red G.1 G.2 e11671 e453 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e13 e451 e451 NaturalLiteral.boundedOne false (fun h => nomatch h) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h20634 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e11671 e453 :=
  baseFull (.nat_safe_red e11671 e453 (h20633 s) ⟨by decide, by decide⟩)

private theorem h22947 (s : Reads G) : Core.Red G.1 G.2 e6192 e451 :=
  baseFull (.red_trans e6192 e6193 e451 (h4998 s) (h5014 s) ⟨by decide, by decide⟩)

private theorem h22948 (s : Reads G) : Core.Red G.1 G.2 e6187 e451 :=
  baseFull (.red_trans e6187 e6192 e451 (h4994 s) (h22947 s) ⟨by decide, by decide⟩)

private theorem h22949 (s : Reads G) : Core.Red G.1 G.2 e551 e451 :=
  baseFull (.red_trans e551 e6187 e451 (h4984 s) (h22948 s) ⟨by decide, by decide⟩)

private theorem h28440 (s : Reads G) : Core.Check G.1 G.2 e4544 e1 :=
  baseFull (.check_app e14 e4542 e13 e1 e1 e1 e1 (h105 s) (.inl rfl) (h395 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4542] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28646 (s : Reads G) : Core.Check G.1 G.2 e2456 e14641 :=
  baseFull (.check_const 79 1 0 [Level.zero] e2452 e14641 rfl s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h28650 (s : Reads G) : Core.Check G.1 G.2 e2457 e14642 :=
  baseFull (.check_app e2456 e1 e14641 e0 e14640 e0 e14642 (h28646 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e14640 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28652 (s : Reads G) : Core.Check G.1 G.2 e2471 e2459 :=
  baseFull (.check_const 80 0 0 [] e2459 e2459 rfl s.c122 (by lv) ⟨by decide, by decide⟩)

private theorem h28654 (s : Reads G) : Core.Check G.1 G.2 e2472 e748 :=
  baseFull (.check_app e2457 e2471 e14642 e2459 e748 e2459 e748 (h28650 s) (.inl rfl) (h28652 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2471] rfl e748 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28697 (s : Reads G) : Core.Red G.1 G.2 e2456 e14658 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e2455 e2452 e14658 rfl s.plain120 s.elim120 s.v120 s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h28698 (s : Reads G) : Core.Red G.1 G.2 e2457 e14659 :=
  baseFull (.red_app e2456 e14658 e1 (h28697 s) ⟨by decide, by decide⟩)

private theorem h28699 (s : Reads G) : Core.Red G.1 G.2 e2472 e14660 :=
  baseFull (.red_app e2457 e14659 e2471 (h28698 s) ⟨by decide, by decide⟩)

private theorem h28704 (s : Reads G) : Core.Red G.1 G.2 e14659 e14663 :=
  baseFull (.red_beta e0 e14657 e1 e14663 (by exact plugCorrect [e1] rfl e14657 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28705 (s : Reads G) : Core.Red G.1 G.2 e14660 e14664 :=
  baseFull (.red_app e14659 e14663 e2471 (h28704 s) ⟨by decide, by decide⟩)

private theorem h28709 (s : Reads G) : Core.Red G.1 G.2 e14664 e14665 :=
  baseFull (.red_beta e2459 e2453 e2471 e14665 (by exact plugCorrect [e2471] rfl e2453 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h28710 (s : Reads G) : Core.Red G.1 G.2 e14660 e14665 :=
  baseFull (.red_trans e14660 e14664 e14665 (h28705 s) (h28709 s) ⟨by decide, by decide⟩)

private theorem h28716 (s : Reads G) : Core.Red G.1 G.2 e2471 e2470 :=
  baseFull (.red_delta 80 0 0 [] e2470 e2459 e2470 rfl s.plain122 s.elim122 s.v122 s.c122 (by lv) ⟨by decide, by decide⟩)

private theorem h28722 (s : Reads G) : Core.Red G.1 G.2 e14665 e2469 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e2471 e2470 e2469 (.inr (h28716 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e2469],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e2469],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h28726 (s : Reads G) : Core.Red G.1 G.2 e2469 e2468 :=
  baseFull (.red_delta 70 0 0 [] e2468 e748 e2468 rfl s.plain124 s.elim124 s.v124 s.c124 (by lv) ⟨by decide, by decide⟩)

private theorem h29480 (s : Reads G) : Core.Check G.1 G.2 e2549 e2497 :=
  baseFull (.check_const 69 0 0 [] e2497 e2497 rfl s.c125 (by lv) ⟨by decide, by decide⟩)

private theorem h29534 (s : Reads G) : Core.Check G.1 G.2 e2553 e245 :=
  baseFull (.check_app e403 e7 e748 e1 e245 e1 e245 (h3971 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29652 (s : Reads G) : Core.Check G.1 G.2 e2581 e15044 :=
  baseFull (.check_app e682 e1 e6403 e0 e6402 e0 e15044 (h5607 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e6402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29653 (s : Reads G) : Core.Check G.1 G.2 e2582 e13 :=
  baseFull (.check_const 179 0 0 [] e13 e13 rfl s.c126 (by lv) ⟨by decide, by decide⟩)

private theorem h29671 (s : Reads G) : Core.Check G.1 G.2 e2583 e15052 :=
  baseFull (.check_app e2581 e2582 e15044 e13 e15043 e13 e15052 (h29652 s) (.inl rfl) (h29653 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2582] rfl e15043 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29685 (s : Reads G) : Core.Check G.1 G.2 e2584 e15059 :=
  baseFull (.check_app e2583 e7 e15052 e1 e15051 e1 e15059 (h29671 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e15051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29699 (s : Reads G) : Core.Red G.1 G.2 e2582 e2524 :=
  baseFull (.red_delta 179 0 0 [] e2524 e13 e2524 rfl s.plain126 s.elim126 s.v126 s.c126 (by lv) ⟨by decide, by decide⟩)

private theorem h29700 (s : Reads G) : Core.Red G.1 G.2 e15054 e15064 :=
  baseFull (.red_app e2582 e2524 e7 (h29699 s) ⟨by decide, by decide⟩)

private theorem h29707 (s : Reads G) : Core.Red G.1 G.2 e15064 e15067 :=
  baseFull (.red_beta e1 e2523 e7 e15067 (by exact plugCorrect [e7] rfl e2523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29708 (s : Reads G) : Core.Red G.1 G.2 e2519 e15068 :=
  baseFull (.red_app e2517 e5319 e2518 (h2549 s) ⟨by decide, by decide⟩)

private theorem h29709 (s : Reads G) : Core.Red G.1 G.2 e15065 e15069 :=
  baseFull (.red_app e2519 e15068 e7 (h29708 s) ⟨by decide, by decide⟩)

private theorem h29710 (s : Reads G) : Core.Red G.1 G.2 e15066 e15070 :=
  baseFull (.red_app e15065 e15069 e451 (h29709 s) ⟨by decide, by decide⟩)

private theorem h29711 (s : Reads G) : Core.Red G.1 G.2 e15067 e15071 :=
  baseFull (.red_app e15066 e15070 e2522 (h29710 s) ⟨by decide, by decide⟩)

private theorem h29728 (s : Reads G) : Core.Red G.1 G.2 e15068 e15080 :=
  baseFull (.red_beta e4616 e5318 e2518 e15080 (by exact plugCorrect [e2518] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29729 (s : Reads G) : Core.Red G.1 G.2 e15069 e15081 :=
  baseFull (.red_app e15068 e15080 e7 (h29728 s) ⟨by decide, by decide⟩)

private theorem h29736 (s : Reads G) : Core.Red G.1 G.2 e15081 e15084 :=
  baseFull (.red_beta e1 e15079 e7 e15084 (by exact plugCorrect [e7] rfl e15079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29737 (s : Reads G) : Core.Red G.1 G.2 e15069 e15084 :=
  baseFull (.red_trans e15069 e15081 e15084 (h29729 s) (h29736 s) ⟨by decide, by decide⟩)

private theorem h29738 (s : Reads G) : Core.Red G.1 G.2 e15070 e15085 :=
  baseFull (.red_app e15069 e15084 e451 (h29737 s) ⟨by decide, by decide⟩)

private theorem h29747 (s : Reads G) : Core.Red G.1 G.2 e15085 e15089 :=
  baseFull (.red_beta e14796 e15083 e451 e15089 (by exact plugCorrect [e451] rfl e15083 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29748 (s : Reads G) : Core.Red G.1 G.2 e15070 e15089 :=
  baseFull (.red_trans e15070 e15085 e15089 (h29738 s) (h29747 s) ⟨by decide, by decide⟩)

private theorem h29749 (s : Reads G) : Core.Red G.1 G.2 e15071 e15090 :=
  baseFull (.red_app e15070 e15089 e2522 (h29748 s) ⟨by decide, by decide⟩)

private theorem h29762 (s : Reads G) : Core.Red G.1 G.2 e15090 e15095 :=
  baseFull (.red_beta e14798 e15088 e2522 e15095 (by exact plugCorrect [e2522] rfl e15088 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29773 (s : Reads G) : Core.Red G.1 G.2 e15095 e15098 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e2518) (z := e451) (s := e15093) (mj := e7) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h29788 (s : Reads G) : Core.Red G.1 G.2 e15096 e15103 :=
  baseFull (.red_beta e4616 e6712 e2518 e15103 (by exact plugCorrect [e2518] rfl e6712 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29789 (s : Reads G) : Core.Red G.1 G.2 e15097 e15104 :=
  baseFull (.red_app e15096 e15103 e451 (h29788 s) ⟨by decide, by decide⟩)

private theorem h29792 (s : Reads G) : Core.Red G.1 G.2 e15104 e15105 :=
  baseFull (.red_beta e14796 e15102 e451 e15105 (by exact plugCorrect [e451] rfl e15102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29793 (s : Reads G) : Core.Red G.1 G.2 e15097 e15105 :=
  baseFull (.red_trans e15097 e15104 e15105 (h29789 s) (h29792 s) ⟨by decide, by decide⟩)

private theorem h29794 (s : Reads G) : Core.Red G.1 G.2 e15098 e15106 :=
  baseFull (.red_app e15097 e15105 e15093 (h29793 s) ⟨by decide, by decide⟩)

private theorem h29796 (s : Reads G) : Core.Red G.1 G.2 e15106 e451 :=
  baseFull (.red_beta e15101 e451 e15093 e451 (by exact plugCorrect [e15093] rfl e451 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29797 (s : Reads G) : Core.Red G.1 G.2 e15098 e451 :=
  baseFull (.red_trans e15098 e15106 e451 (h29794 s) (h29796 s) ⟨by decide, by decide⟩)

private theorem h29798 (s : Reads G) : Core.Red G.1 G.2 e15095 e451 :=
  baseFull (.red_trans e15095 e15098 e451 (h29773 s) (h29797 s) ⟨by decide, by decide⟩)

private theorem h29799 (s : Reads G) : Core.Red G.1 G.2 e15090 e451 :=
  baseFull (.red_trans e15090 e15095 e451 (h29762 s) (h29798 s) ⟨by decide, by decide⟩)

private theorem h29800 (s : Reads G) : Core.Red G.1 G.2 e15071 e451 :=
  baseFull (.red_trans e15071 e15090 e451 (h29749 s) (h29799 s) ⟨by decide, by decide⟩)

private theorem h29801 (s : Reads G) : Core.Red G.1 G.2 e15067 e451 :=
  baseFull (.red_trans e15067 e15071 e451 (h29711 s) (h29800 s) ⟨by decide, by decide⟩)

private theorem h29802 (s : Reads G) : Core.Red G.1 G.2 e15064 e451 :=
  baseFull (.red_trans e15064 e15067 e451 (h29707 s) (h29801 s) ⟨by decide, by decide⟩)

private theorem h29803 (s : Reads G) : Core.Red G.1 G.2 e15054 e451 :=
  baseFull (.red_trans e15054 e15064 e451 (h29700 s) (h29802 s) ⟨by decide, by decide⟩)

private theorem h29852 (s : Reads G) : Core.Red G.1 G.2 e15123 e15133 :=
  baseFull (.red_beta e4616 e5131 e2518 e15133 (by exact plugCorrect [e2518] rfl e5131 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29853 (s : Reads G) : Core.Red G.1 G.2 e15124 e15134 :=
  baseFull (.red_app e15123 e15133 e451 (h29852 s) ⟨by decide, by decide⟩)

private theorem h29865 (s : Reads G) : Core.Red G.1 G.2 e15134 e15139 :=
  baseFull (.red_beta e14796 e15132 e451 e15139 (by exact plugCorrect [e451] rfl e15132 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29866 (s : Reads G) : Core.Red G.1 G.2 e15124 e15139 :=
  baseFull (.red_trans e15124 e15134 e15139 (h29853 s) (h29865 s) ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Red G.1 G.2 e15125 e15140 :=
  baseFull (.red_app e15124 e15139 e15093 (h29866 s) ⟨by decide, by decide⟩)

private theorem h29878 (s : Reads G) : Core.Red G.1 G.2 e15140 e15144 :=
  baseFull (.red_beta e15101 e15138 e15093 e15144 (by exact plugCorrect [e15093] rfl e15138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29879 (s : Reads G) : Core.Red G.1 G.2 e15125 e15144 :=
  baseFull (.red_trans e15125 e15140 e15144 (h29867 s) (h29878 s) ⟨by decide, by decide⟩)

private theorem h30199 (s : Reads G) : Core.Check G.1 G.2 e2606 e15229 :=
  baseFull (.check_app e1645 e7 e10821 e1 e3533 e1 e15229 (h17471 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e3533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40451 (s : Reads G) : Core.Check G.1 G.2 e3366 e245 :=
  baseFull (.check_app e2472 e551 e748 e1 e245 e1 e245 (h28654 s) (.inl rfl) (h4611 s) (fun h => (h rfl).elim) (by exact plugCorrect [e551] rfl e245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40452 (s : Reads G) : Core.Check G.1 G.2 e19072 e244 :=
  baseFull (.check_app e3366 e4409 e245 e1 e244 e1 e244 (h40451 s) (.inl rfl) (h106 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4409] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h40885 (s : Reads G) : Core.Check G.1 G.2 e19209 e244 :=
  baseFull (.check_app e3366 e4386 e245 e1 e244 e1 e244 (h40451 s) (.inl rfl) (h738 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4386] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41005 (s : Reads G) : Core.Check G.1 G.2 e19260 e244 :=
  baseFull (.check_app e3366 e4417 e245 e1 e244 e1 e244 (h40451 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41063 (s : Reads G) : Core.Check G.1 G.2 e19294 e244 :=
  baseFull (.check_app e3366 e4425 e245 e1 e244 e1 e244 (h40451 s) (.inl rfl) (h107 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4425] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41086 (s : Reads G) : Core.Check G.1 G.2 e19301 e19294 :=
  baseFull (.check_fvar 2 e19294 ⟨by decide, by decide⟩)

private theorem h41432 (s : Reads G) : Core.Check G.1 G.2 e3456 e244 :=
  baseFull (.check_app e3366 e7 e245 e1 e244 e1 e244 (h40451 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41449 (s : Reads G) : Core.Red G.1 G.2 e3366 e19488 :=
  baseFull (.red_app e2472 e14660 e551 (h28699 s) ⟨by decide, by decide⟩)

private theorem h41450 (s : Reads G) : Core.Red G.1 G.2 e3456 e19489 :=
  baseFull (.red_app e3366 e19488 e7 (h41449 s) ⟨by decide, by decide⟩)

private theorem h41452 (s : Reads G) : Core.Red G.1 G.2 e19488 e19491 :=
  baseFull (.red_app e14660 e14665 e551 (h28710 s) ⟨by decide, by decide⟩)

private theorem h41454 (s : Reads G) : Core.Red G.1 G.2 e19489 e19493 :=
  baseFull (.red_app e19488 e19491 e7 (h41452 s) ⟨by decide, by decide⟩)

private theorem h41455 (s : Reads G) : Core.Red G.1 G.2 e19491 e19494 :=
  baseFull (.red_app e14665 e2469 e551 (h28722 s) ⟨by decide, by decide⟩)

private theorem h41456 (s : Reads G) : Core.Red G.1 G.2 e19493 e19495 :=
  baseFull (.red_app e19491 e19494 e7 (h41455 s) ⟨by decide, by decide⟩)

private theorem h51978 (s : Reads G) : Core.Check G.1 G.2 e19215 e19072 :=
  baseFull (.check_fvar 2 e19072 ⟨by decide, by decide⟩)

private theorem h54337 (s : Reads G) : Core.Check G.1 G.2 e24558 e0 :=
  baseFull (.check_pi e19209 e244 e244 e244 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e23904] rfl e244 0 (by decide)) (h40885 s) (.inl rfl) (h1339 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54338 (s : Reads G) : Core.Check G.1 G.2 e4291 e0 :=
  baseFull (.check_pi e1 e4290 e24558 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4386] rfl e4290 0 (by decide)) (h1 s) (.inl rfl) (h54337 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54339 (s : Reads G) : Core.Check G.1 G.2 e4292 e0 :=
  baseFull (.check_pi e1 e4291 e4291 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4386] rfl e4291 0 (by decide)) (h1 s) (.inl rfl) (h54338 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54413 (s : Reads G) : Core.Check G.1 G.2 e24559 e4292 :=
  baseFull (.check_fvar 0 e4292 ⟨by decide, by decide⟩)

private theorem h54415 (s : Reads G) : Core.Check G.1 G.2 e24560 e4291 :=
  baseFull (.check_app e24559 e551 e4292 e1 e4291 e1 e4291 (h54413 s) (.inl rfl) (h4611 s) (fun h => (h rfl).elim) (by exact plugCorrect [e551] rfl e4291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54419 (s : Reads G) : Core.Check G.1 G.2 e24595 e24599 :=
  baseFull (.check_app e24560 e4425 e4291 e1 e4290 e1 e24599 (h54415 s) (.inl rfl) (h107 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4425] rfl e4290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54421 (s : Reads G) : Core.Check G.1 G.2 e24598 e244 :=
  baseFull (.check_app e24595 e19301 e24599 e19294 e244 e19294 e244 (h54419 s) (.inl rfl) (h41086 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19301] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54422 (s : Reads G) : Core.Check G.1 G.2 e24597 e244 :=
  baseFull (.check_pi e19294 e24596 e24598 e244 e244 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e19301] rfl e24596 0 (by decide)) (h41063 s) (.inl rfl) (h54421 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54423 (s : Reads G) : Core.Check G.1 G.2 e24564 e244 :=
  baseFull (.check_pi e1 e24563 e24597 e0 e244 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4409] rfl e24563 0 (by decide)) (h1 s) (.inl rfl) (h54422 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54439 (s : Reads G) : Core.Check G.1 G.2 e24601 e4291 :=
  baseFull (.check_app e24559 e4425 e4292 e1 e4291 e1 e4291 (h54413 s) (.inl rfl) (h107 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4425] rfl e4291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54441 (s : Reads G) : Core.Check G.1 G.2 e24606 e19335 :=
  baseFull (.check_app e24601 e4417 e4291 e1 e4290 e1 e19335 (h54439 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e4290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54442 (s : Reads G) : Core.Check G.1 G.2 e24591 e19260 :=
  baseFull (.check_fvar 3 e19260 ⟨by decide, by decide⟩)

private theorem h54444 (s : Reads G) : Core.Check G.1 G.2 e24609 e244 :=
  baseFull (.check_app e24606 e24591 e19335 e19260 e244 e19260 e244 (h54441 s) (.inl rfl) (h54442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24591] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54445 (s : Reads G) : Core.Check G.1 G.2 e24608 e244 :=
  baseFull (.check_pi e19260 e24607 e24609 e244 e244 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24591] rfl e24607 0 (by decide)) (h41005 s) (.inl rfl) (h54444 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54446 (s : Reads G) : Core.Check G.1 G.2 e24605 e244 :=
  baseFull (.check_pi e1 e24604 e24608 e0 e244 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4417] rfl e24604 0 (by decide)) (h1 s) (.inl rfl) (h54445 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54447 (s : Reads G) : Core.Check G.1 G.2 e24570 e244 :=
  baseFull (.check_pi e1 e24569 e24605 e0 e244 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4409] rfl e24569 0 (by decide)) (h1 s) (.inl rfl) (h54446 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54450 (s : Reads G) : Core.Check G.1 G.2 e24579 e4291 :=
  baseFull (.check_app e24559 e4409 e4292 e1 e4291 e1 e4291 (h54413 s) (.inl rfl) (h106 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4409] rfl e4291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54451 (s : Reads G) : Core.Check G.1 G.2 e24586 e19335 :=
  baseFull (.check_app e24579 e4417 e4291 e1 e4290 e1 e19335 (h54450 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e4290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54452 (s : Reads G) : Core.Check G.1 G.2 e24592 e244 :=
  baseFull (.check_app e24586 e24591 e19335 e19260 e244 e19260 e244 (h54451 s) (.inl rfl) (h54442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24591] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54453 (s : Reads G) : Core.Check G.1 G.2 e24593 e244 :=
  baseFull (.check_pi e24570 e24592 e24592 e244 e244 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24610] rfl e24592 0 (by decide)) (h54447 s) (.inl rfl) (h54452 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54454 (s : Reads G) : Core.Check G.1 G.2 e24594 e244 :=
  baseFull (.check_pi e24564 e24593 e24593 e244 e244 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24600] rfl e24593 0 (by decide)) (h54423 s) (.inl rfl) (h54453 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54455 (s : Reads G) : Core.Check G.1 G.2 e24590 e244 :=
  baseFull (.check_pi e19260 e24589 e24594 e244 e244 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24591] rfl e24589 0 (by decide)) (h41005 s) (.inl rfl) (h54454 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54456 (s : Reads G) : Core.Check G.1 G.2 e24585 e244 :=
  baseFull (.check_pi e1 e24584 e24590 e0 e244 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4417] rfl e24584 0 (by decide)) (h1 s) (.inl rfl) (h54455 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54457 (s : Reads G) : Core.Check G.1 G.2 e24578 e244 :=
  baseFull (.check_pi e1 e24577 e24585 e0 e244 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4409] rfl e24577 0 (by decide)) (h1 s) (.inl rfl) (h54456 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54458 (s : Reads G) : Core.Check G.1 G.2 e4307 e244 :=
  baseFull (.check_pi e4292 e4306 e24578 e0 e244 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e24559] rfl e4306 0 (by decide)) (h54339 s) (.inl rfl) (h54457 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54588 (s : Reads G) : Core.Check G.1 G.2 e24689 e4291 :=
  baseFull (.check_app e24559 e4869 e4292 e1 e4291 e1 e4291 (h54413 s) (.inl rfl) (h1477 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4869] rfl e4291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54589 (s : Reads G) : Core.Check G.1 G.2 e24690 e19335 :=
  baseFull (.check_app e24689 e4417 e4291 e1 e4290 e1 e19335 (h54588 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e4290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54590 (s : Reads G) : Core.Check G.1 G.2 e24691 e244 :=
  baseFull (.check_app e24690 e24591 e19335 e19260 e244 e19260 e244 (h54589 s) (.inl rfl) (h54442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24591] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54592 (s : Reads G) : Core.Check G.1 G.2 e24664 e245 :=
  baseFull (.check_lam e1 e24663 e24691 e244 e244 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4869] rfl e24663 0 (by decide)) (h1 s) (.inl rfl) (h54590 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h54608 (s : Reads G) : Core.Check G.1 G.2 e24665 e24698 :=
  baseFull (.check_app e250 e24664 e4858 e245 e47 e245 e24698 (h1432 s) (.inl rfl) (h54592 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24664] rfl e47 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54615 (s : Reads G) : Core.Check G.1 G.2 e24666 e24701 :=
  baseFull (.check_app e24665 e4409 e24698 e1 e24697 e1 e24701 (h54608 s) (.inl rfl) (h106 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4409] rfl e24697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54623 (s : Reads G) : Core.Check G.1 G.2 e24617 e4291 :=
  baseFull (.check_app e24559 e7 e4292 e1 e4291 e1 e4291 (h54413 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e4291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54625 (s : Reads G) : Core.Check G.1 G.2 e24702 e19212 :=
  baseFull (.check_app e24617 e4409 e4291 e1 e4290 e1 e19212 (h54623 s) (.inl rfl) (h106 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4409] rfl e4290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54626 (s : Reads G) : Core.Check G.1 G.2 e24705 e244 :=
  baseFull (.check_app e24702 e19215 e19212 e19072 e244 e19072 e244 (h54625 s) (.inl rfl) (h51978 s) (fun h => (h rfl).elim) (by exact plugCorrect [e19215] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54627 (s : Reads G) : Core.Check G.1 G.2 e24704 e244 :=
  baseFull (.check_pi e19072 e24703 e24705 e244 e244 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e19215] rfl e24703 0 (by decide)) (h40452 s) (.inl rfl) (h54626 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54628 (s : Reads G) : Core.Check G.1 G.2 e24621 e245 :=
  baseFull (.check_lam e1 e24620 e24704 e244 e244 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4409] rfl e24620 0 (by decide)) (h1 s) (.inl rfl) (h54627 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h54644 (s : Reads G) : Core.Check G.1 G.2 e24622 e24712 :=
  baseFull (.check_app e250 e24621 e4858 e245 e47 e245 e24712 (h1432 s) (.inl rfl) (h54628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24621] rfl e47 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54651 (s : Reads G) : Core.Check G.1 G.2 e24651 e24715 :=
  baseFull (.check_app e24622 e4417 e24712 e1 e24711 e1 e24715 (h54644 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e24711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54715 (s : Reads G) : Core.Check G.1 G.2 e24624 e24749 :=
  baseFull (.check_app e24617 e7 e4291 e1 e4290 e1 e24749 (h54623 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e4290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54716 (s : Reads G) : Core.Check G.1 G.2 e24716 e3456 :=
  baseFull (.check_fvar 1 e3456 ⟨by decide, by decide⟩)

private theorem h54718 (s : Reads G) : Core.Check G.1 G.2 e24717 e244 :=
  baseFull (.check_app e24624 e24716 e24749 e3456 e244 e3456 e244 (h54715 s) (.inl rfl) (h54716 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24716] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54723 (s : Reads G) : Core.Check G.1 G.2 e24718 e24750 :=
  baseFull (.check_app e620 e24717 e6318 e244 e618 e244 e24750 (h5366 s) (.inl rfl) (h54718 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24717] rfl e618 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54724 (s : Reads G) : Core.Check G.1 G.2 e4322 e1 :=
  baseFull (.check_app e14 e551 e13 e1 e1 e1 e1 (h105 s) (.inl rfl) (h4611 s) (fun h => (h rfl).elim) (by exact plugCorrect [e551] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54770 (s : Reads G) : Core.Check G.1 G.2 e4323 e24764 :=
  baseFull (.check_app e2549 e4322 e2497 e1 e2496 e1 e24764 (h29480 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e2496 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54785 (s : Reads G) : Core.Check G.1 G.2 e4324 e245 :=
  baseFull (.check_app e749 e4322 e748 e1 e245 e1 e245 (h7322 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54786 (s : Reads G) : Core.Check G.1 G.2 e24765 e244 :=
  baseFull (.check_app e4324 e4417 e245 e1 e244 e1 e244 (h54785 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54795 (s : Reads G) : Core.Check G.1 G.2 e24766 e244 :=
  baseFull (.check_app e2553 e4417 e245 e1 e244 e1 e244 (h29534 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54801 (s : Reads G) : Core.Check G.1 G.2 e4326 e24777 :=
  baseFull (.check_app e652 e3456 e6367 e244 e6366 e244 e24777 (h5493 s) (.inl rfl) (h41432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3456] rfl e6366 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54803 (s : Reads G) : Core.Check G.1 G.2 e24719 e6365 :=
  baseFull (.check_app e4326 e24716 e24777 e3456 e6365 e3456 e6365 (h54801 s) (.inl rfl) (h54716 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24716] rfl e6365 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54808 (s : Reads G) : Core.Check G.1 G.2 e24767 e24778 :=
  baseFull (.check_app e24719 e24765 e6365 e244 e648 e244 e24778 (h54803 s) (.inl rfl) (h54786 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24765] rfl e648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54809 (s : Reads G) : Core.Check G.1 G.2 e24772 e24765 :=
  baseFull (.check_fvar 3 e24765 ⟨by decide, by decide⟩)

private theorem h54811 (s : Reads G) : Core.Check G.1 G.2 e24773 e244 :=
  baseFull (.check_app e24767 e24772 e24778 e24765 e244 e24765 e244 (h54808 s) (.inl rfl) (h54809 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24772] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54813 (s : Reads G) : Core.Check G.1 G.2 e24774 e244 :=
  baseFull (.check_pi e24773 e274 e274 e244 e244 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24779] rfl e274 0 (by decide)) (h54811 s) (.inl rfl) (h1596 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54814 (s : Reads G) : Core.Check G.1 G.2 e24775 e244 :=
  baseFull (.check_pi e24766 e24774 e24774 e244 e244 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24776] rfl e24774 0 (by decide)) (h54795 s) (.inl rfl) (h54813 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54816 (s : Reads G) : Core.Check G.1 G.2 e24771 e24778 :=
  baseFull (.check_lam e24765 e24770 e24775 e244 e244 e244 3 Level.zero (by decide) (by exact plugCorrect [e24772] rfl e24770 0 (by decide)) (h54786 s) (.inl rfl) (h54814 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h54820 (s : Reads G) : Core.Check G.1 G.2 e24725 e24752 :=
  baseFull (.check_lam e1 e24724 e24771 e24778 e24751 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4417] rfl e24724 0 (by decide)) (h1 s) (.inl rfl) (h54816 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h54847 (s : Reads G) : Core.Check G.1 G.2 e24726 e24791 :=
  baseFull (.check_app e4323 e24725 e24764 e24752 e24763 e24752 e24791 (h54770 s) (.inl rfl) (h54820 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24725] rfl e24763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54858 (s : Reads G) : Core.Check G.1 G.2 e24727 e24797 :=
  baseFull (.check_app e24726 e7 e24791 e1 e24790 e1 e24797 (h54847 s) (.inl rfl) (h91 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7] rfl e24790 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54859 (s : Reads G) : Core.Red G.1 G.2 e19494 e24798 :=
  baseFull (.red_app e2469 e2468 e551 (h28726 s) ⟨by decide, by decide⟩)

private theorem h54860 (s : Reads G) : Core.Red G.1 G.2 e19495 e24799 :=
  baseFull (.red_app e19494 e24798 e7 (h54859 s) ⟨by decide, by decide⟩)

private theorem h54864 (s : Reads G) : Core.Red G.1 G.2 e24798 e24800 :=
  baseFull (.red_beta e1 e2467 e551 e24800 (by exact plugCorrect [e551] rfl e2467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54865 (s : Reads G) : Core.Red G.1 G.2 e24799 e24801 :=
  baseFull (.red_app e24798 e24800 e7 (h54864 s) ⟨by decide, by decide⟩)

private theorem h54866 (s : Reads G) : Core.Red G.1 G.2 e24801 e24792 :=
  baseFull (.red_beta e1 e4325 e7 e24792 (by exact plugCorrect [e7] rfl e4325 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54867 (s : Reads G) : Core.Red G.1 G.2 e24799 e24792 :=
  baseFull (.red_trans e24799 e24801 e24792 (h54865 s) (h54866 s) ⟨by decide, by decide⟩)

private theorem h54871 (s : Reads G) : Core.DefEq G.1 G.2 e24799 e24792 true :=
  baseFull (.defeq_red e24799 e24792 e24792 true true false (h54867 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4322,e7]) s.elim53 s.plain53) ⟨by decide, by decide,.inr rfl⟩)

private theorem h54872 (s : Reads G) : Core.DefEq G.1 G.2 e19495 e24792 true :=
  baseFull (.defeq_red e19495 e24799 e24792 true true true (h54860 s) (fun _ => h54871 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h54873 (s : Reads G) : Core.DefEq G.1 G.2 e19493 e24792 true :=
  baseFull (.defeq_red e19493 e19495 e24792 true true true (h41456 s) (fun _ => h54872 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h54874 (s : Reads G) : Core.DefEq G.1 G.2 e19489 e24792 true :=
  baseFull (.defeq_red e19489 e19493 e24792 true true true (h41454 s) (fun _ => h54873 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h54875 (s : Reads G) : Core.DefEq G.1 G.2 e3456 e24792 true :=
  baseFull (.defeq_red e3456 e19489 e24792 true true true (h41450 s) (fun _ => h54874 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h54883 (s : Reads G) : Core.Check G.1 G.2 e24728 e24804 :=
  baseFull (.check_app e24727 e24716 e24797 e24792 e24796 e3456 e24804 (h54858 s) (.inl rfl) (h54716 s) (fun _ => h54875 s) (by exact plugCorrect [e24716] rfl e24796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54885 (s : Reads G) : Core.Check G.1 G.2 e4338 e244 :=
  baseFull (.check_app e2553 e4322 e245 e1 e244 e1 e244 (h29534 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54892 (s : Reads G) : Core.Check G.1 G.2 e4340 e244 :=
  baseFull (.check_app e4324 e4322 e245 e1 e244 e1 e244 (h54785 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54897 (s : Reads G) : Core.Check G.1 G.2 e24729 e24808 :=
  baseFull (.check_app e24719 e4340 e6365 e244 e648 e244 e24808 (h54803 s) (.inl rfl) (h54892 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4340] rfl e648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54902 (s : Reads G) : Core.Check G.1 G.2 e4342 e4340 :=
  baseFull (.check_app e769 e4322 e768 e1 e767 e1 e4340 (h6987 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e767 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54904 (s : Reads G) : Core.Check G.1 G.2 e24730 e244 :=
  baseFull (.check_app e24729 e4342 e24808 e4340 e244 e4340 e244 (h54897 s) (.inl rfl) (h54902 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4342] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54906 (s : Reads G) : Core.Check G.1 G.2 e24731 e244 :=
  baseFull (.check_pi e24730 e274 e274 e244 e244 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24809] rfl e274 0 (by decide)) (h54904 s) (.inl rfl) (h1596 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h54911 (s : Reads G) : Core.Check G.1 G.2 e24732 e24810 :=
  baseFull (.check_app e620 e24731 e6318 e244 e618 e244 e24810 (h5366 s) (.inl rfl) (h54906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24731] rfl e618 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54921 (s : Reads G) : Core.Check G.1 G.2 e4346 e24814 :=
  baseFull (.check_app e2584 e4322 e15059 e1 e15058 e1 e24814 (h29685 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e15058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54922 (s : Reads G) : Core.Check G.1 G.2 e24805 e4338 :=
  baseFull (.check_fvar 2 e4338 ⟨by decide, by decide⟩)

private theorem h54924 (s : Reads G) : Core.Check G.1 G.2 e24806 e24813 :=
  baseFull (.check_app e4346 e24805 e24814 e4338 e24813 e4338 e24813 (h54921 s) (.inl rfl) (h54922 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24805] rfl e24813 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54925 (s : Reads G) : Core.Red G.1 G.2 e24811 e24815 :=
  baseFull (.red_app e2582 e2524 e4322 (h29699 s) ⟨by decide, by decide⟩)

private theorem h54932 (s : Reads G) : Core.Red G.1 G.2 e24815 e24818 :=
  baseFull (.red_beta e1 e2523 e4322 e24818 (by exact plugCorrect [e4322] rfl e2523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54933 (s : Reads G) : Core.Red G.1 G.2 e24816 e24819 :=
  baseFull (.red_app e2519 e15068 e4322 (h29708 s) ⟨by decide, by decide⟩)

private theorem h54934 (s : Reads G) : Core.Red G.1 G.2 e24817 e24820 :=
  baseFull (.red_app e24816 e24819 e451 (h54933 s) ⟨by decide, by decide⟩)

private theorem h54935 (s : Reads G) : Core.Red G.1 G.2 e24818 e24821 :=
  baseFull (.red_app e24817 e24820 e2522 (h54934 s) ⟨by decide, by decide⟩)

private theorem h54936 (s : Reads G) : Core.Red G.1 G.2 e24819 e24822 :=
  baseFull (.red_app e15068 e15080 e4322 (h29728 s) ⟨by decide, by decide⟩)

private theorem h54943 (s : Reads G) : Core.Red G.1 G.2 e24822 e24825 :=
  baseFull (.red_beta e1 e15079 e4322 e24825 (by exact plugCorrect [e4322] rfl e15079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54944 (s : Reads G) : Core.Red G.1 G.2 e24819 e24825 :=
  baseFull (.red_trans e24819 e24822 e24825 (h54936 s) (h54943 s) ⟨by decide, by decide⟩)

private theorem h54945 (s : Reads G) : Core.Red G.1 G.2 e24820 e24826 :=
  baseFull (.red_app e24819 e24825 e451 (h54944 s) ⟨by decide, by decide⟩)

private theorem h54949 (s : Reads G) : Core.Red G.1 G.2 e24826 e24828 :=
  baseFull (.red_beta e14796 e24824 e451 e24828 (by exact plugCorrect [e451] rfl e24824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54950 (s : Reads G) : Core.Red G.1 G.2 e24820 e24828 :=
  baseFull (.red_trans e24820 e24826 e24828 (h54945 s) (h54949 s) ⟨by decide, by decide⟩)

private theorem h54951 (s : Reads G) : Core.Red G.1 G.2 e24821 e24829 :=
  baseFull (.red_app e24820 e24828 e2522 (h54950 s) ⟨by decide, by decide⟩)

private theorem h54954 (s : Reads G) : Core.Red G.1 G.2 e24829 e24830 :=
  baseFull (.red_beta e14798 e24827 e2522 e24830 (by exact plugCorrect [e2522] rfl e24827 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54955 (s : Reads G) : Core.Red G.1 G.2 e4322 e453 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e13 e551 e451 NaturalLiteral.boundedOne true (fun _ => h22949 s) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h54956 (s : Reads G) : Core.Red G.1 G.2 e4322 e11671 :=
  baseFull (.red_trans e4322 e453 e11671 (h54955 s) (h20617 s) ⟨by decide, by decide⟩)

private theorem h54961 (s : Reads G) : Core.Red G.1 G.2 e24830 e24831 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e2518) (z := e451) (s := e15093) (mj := e4322) (ts := []) (x := e451) (safe := e453) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h54956 s)) (h20634 s)

private theorem h54962 (s : Reads G) : Core.Red G.1 G.2 e24831 e24832 :=
  baseFull (.red_app e15125 e15144 e451 (h29879 s) ⟨by decide, by decide⟩)

private theorem h54968 (s : Reads G) : Core.Red G.1 G.2 e24832 e24835 :=
  baseFull (.red_beta e1 e15143 e451 e24835 (by exact plugCorrect [e451] rfl e15143 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54974 (s : Reads G) : Core.Red G.1 G.2 e24833 e24838 :=
  baseFull (.red_beta e1 e15092 e451 e24838 (by exact plugCorrect [e451] rfl e15092 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54975 (s : Reads G) : Core.Red G.1 G.2 e24835 e24839 :=
  baseFull (.red_app e24833 e24838 e24834 (h54974 s) ⟨by decide, by decide⟩)

private theorem h54977 (s : Reads G) : Core.Red G.1 G.2 e24839 e24837 :=
  baseFull (.red_beta e24836 e24837 e24834 e24837 (by exact plugCorrect [e24834] rfl e24837 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54979 (s : Reads G) : Core.Red G.1 G.2 e24837 e453 :=
  baseFull (.red_beta e1 e453 e451 e453 (by exact plugCorrect [e451] rfl e453 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54980 (s : Reads G) : Core.Red G.1 G.2 e24839 e453 :=
  baseFull (.red_trans e24839 e24837 e453 (h54977 s) (h54979 s) ⟨by decide, by decide⟩)

private theorem h54981 (s : Reads G) : Core.Red G.1 G.2 e24835 e453 :=
  baseFull (.red_trans e24835 e24839 e453 (h54975 s) (h54980 s) ⟨by decide, by decide⟩)

private theorem h54982 (s : Reads G) : Core.Red G.1 G.2 e24832 e453 :=
  baseFull (.red_trans e24832 e24835 e453 (h54968 s) (h54981 s) ⟨by decide, by decide⟩)

private theorem h54983 (s : Reads G) : Core.Red G.1 G.2 e24831 e453 :=
  baseFull (.red_trans e24831 e24832 e453 (h54962 s) (h54982 s) ⟨by decide, by decide⟩)

private theorem h54984 (s : Reads G) : Core.Red G.1 G.2 e24830 e453 :=
  baseFull (.red_trans e24830 e24831 e453 (h54961 s) (h54983 s) ⟨by decide, by decide⟩)

private theorem h54985 (s : Reads G) : Core.Red G.1 G.2 e24829 e453 :=
  baseFull (.red_trans e24829 e24830 e453 (h54954 s) (h54984 s) ⟨by decide, by decide⟩)

private theorem h54986 (s : Reads G) : Core.Red G.1 G.2 e24821 e453 :=
  baseFull (.red_trans e24821 e24829 e453 (h54951 s) (h54985 s) ⟨by decide, by decide⟩)

private theorem h54987 (s : Reads G) : Core.Red G.1 G.2 e24818 e453 :=
  baseFull (.red_trans e24818 e24821 e453 (h54935 s) (h54986 s) ⟨by decide, by decide⟩)

private theorem h54988 (s : Reads G) : Core.Red G.1 G.2 e24815 e453 :=
  baseFull (.red_trans e24815 e24818 e453 (h54932 s) (h54987 s) ⟨by decide, by decide⟩)

private theorem h54989 (s : Reads G) : Core.Red G.1 G.2 e24811 e453 :=
  baseFull (.red_trans e24811 e24815 e453 (h54925 s) (h54988 s) ⟨by decide, by decide⟩)

private theorem h54990 (s : Reads G) : Core.Red G.1 G.2 e24812 e151 :=
  baseFull (.red_nat_beq_less 26 0 e170 e15054 e24811 e451 e453 (⟨[],by decide⟩ : Core.Primitive.Literal) (⟨[1],by decide⟩ : Core.Primitive.Literal) s.class15 s.c15 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h29803 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h54989 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 16 0 BoolWitness.choice s.boolAddrFalse s.boolFalse (⟨[1],by decide⟩ : Core.Primitive.Literal) (by decide) (by unfold Core.Primitive.Sum; first | exact .nat_add_nil | exact .nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨by decide, by decide⟩)

private theorem h54993 (s : Reads G) : Core.Red G.1 G.2 e24813 e6800 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e272) (l := e274) (r := e276) (major := e24812) (.inr (h54990 s)) rfl rfl rfl rfl

private theorem h54994 (s : Reads G) : Core.Red G.1 G.2 e24813 e274 :=
  baseFull (.red_trans e24813 e6800 e274 (h54993 s) (h6543 s) ⟨by decide, by decide⟩)

private theorem h54995 (s : Reads G) : Core.DefEq G.1 G.2 e24813 e274 true :=
  baseFull (.defeq_red e24813 e274 e274 true true false (h54994 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim23 s.plain23) ⟨by decide, by decide,.inr rfl⟩)

private theorem h54997 (s : Reads G) : Core.Check G.1 G.2 e24807 e24731 :=
  baseFull (.check_app e24732 e24806 e24810 e274 e24731 e24813 e24731 (h54911 s) (.inl rfl) (h54924 s) (fun _ => h54995 s) (by exact plugCorrect [e24806] rfl e24731 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h54999 (s : Reads G) : Core.Check G.1 G.2 e24734 e24840 :=
  baseFull (.check_lam e4338 e24733 e24807 e24731 e24731 e244 2 Level.zero (by decide) (by exact plugCorrect [e24805] rfl e24733 0 (by decide)) (h54885 s) (.inl rfl) (h54997 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55014 (s : Reads G) : Core.Red G.1 G.2 e24780 e24844 :=
  baseFull (.red_beta e1 e24724 e4322 e24844 (by exact plugCorrect [e4322] rfl e24724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55015 (s : Reads G) : Core.Red G.1 G.2 e24781 e24845 :=
  baseFull (.red_app e24780 e24844 e4342 (h55014 s) ⟨by decide, by decide⟩)

private theorem h55024 (s : Reads G) : Core.Red G.1 G.2 e24845 e24840 :=
  baseFull (.red_beta e4340 e24843 e4342 e24840 (by exact plugCorrect [e4342] rfl e24843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55025 (s : Reads G) : Core.Red G.1 G.2 e24781 e24840 :=
  baseFull (.red_trans e24781 e24845 e24840 (h55015 s) (h55024 s) ⟨by decide, by decide⟩)

private theorem h55028 (s : Reads G) : Core.DefEq G.1 G.2 e24781 e24840 true :=
  baseFull (.defeq_red e24781 e24840 e24840 true true false (h55025 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e24840 [] (Spine.spine_head e24840 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55029 (s : Reads G) : Core.DefEq G.1 G.2 e24840 e24781 true :=
  baseFull (.defeq_symm e24840 e24781 true true (h55028 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55031 (s : Reads G) : Core.Check G.1 G.2 e24735 e24803 :=
  baseFull (.check_app e24728 e24734 e24804 e24781 e24803 e24840 e24803 (h54883 s) (.inl rfl) (h54999 s) (fun _ => h55029 s) (by exact plugCorrect [e24734] rfl e24803 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55059 (s : Reads G) : Core.Check G.1 G.2 e24846 e244 :=
  baseFull (.check_app e2553 e4433 e245 e1 e244 e1 e244 (h29534 s) (.inl rfl) (h136 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4433] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55066 (s : Reads G) : Core.Check G.1 G.2 e24847 e244 :=
  baseFull (.check_app e4324 e4433 e245 e1 e244 e1 e244 (h54785 s) (.inl rfl) (h136 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4433] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55071 (s : Reads G) : Core.Check G.1 G.2 e24848 e24868 :=
  baseFull (.check_app e24719 e24847 e6365 e244 e648 e244 e24868 (h54803 s) (.inl rfl) (h55066 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24847] rfl e648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55076 (s : Reads G) : Core.Check G.1 G.2 e4353 e24871 :=
  baseFull (.check_app e782 e4322 e781 e1 e780 e1 e24871 (h7064 s) (.inl rfl) (h54724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4322] rfl e780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55080 (s : Reads G) : Core.Check G.1 G.2 e24849 e24872 :=
  baseFull (.check_app e4353 e4417 e24871 e1 e24870 e1 e24872 (h55076 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e24870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55082 (s : Reads G) : Core.Check G.1 G.2 e24859 e24847 :=
  baseFull (.check_app e24849 e24772 e24872 e24765 e24847 e24765 e24847 (h55080 s) (.inl rfl) (h54809 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24772] rfl e24847 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55084 (s : Reads G) : Core.Check G.1 G.2 e24860 e244 :=
  baseFull (.check_app e24848 e24859 e24868 e24847 e244 e24847 e244 (h55071 s) (.inl rfl) (h55082 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24859] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55086 (s : Reads G) : Core.Check G.1 G.2 e24861 e244 :=
  baseFull (.check_pi e24860 e274 e274 e244 e244 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e24873] rfl e274 0 (by decide)) (h55084 s) (.inl rfl) (h1596 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h55091 (s : Reads G) : Core.Check G.1 G.2 e24862 e24874 :=
  baseFull (.check_app e620 e24861 e6318 e244 e618 e244 e24874 (h5366 s) (.inl rfl) (h55086 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24861] rfl e618 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55101 (s : Reads G) : Core.Check G.1 G.2 e24854 e24878 :=
  baseFull (.check_app e2584 e4433 e15059 e1 e15058 e1 e24878 (h29685 s) (.inl rfl) (h136 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4433] rfl e15058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55102 (s : Reads G) : Core.Check G.1 G.2 e24865 e24846 :=
  baseFull (.check_fvar 4 e24846 ⟨by decide, by decide⟩)

private theorem h55104 (s : Reads G) : Core.Check G.1 G.2 e24866 e24877 :=
  baseFull (.check_app e24854 e24865 e24878 e24846 e24877 e24846 e24877 (h55101 s) (.inl rfl) (h55102 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24865] rfl e24877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55105 (s : Reads G) : Core.Red G.1 G.2 e24875 e24879 :=
  baseFull (.red_app e2582 e2524 e4433 (h29699 s) ⟨by decide, by decide⟩)

private theorem h55112 (s : Reads G) : Core.Red G.1 G.2 e24879 e24882 :=
  baseFull (.red_beta e1 e2523 e4433 e24882 (by exact plugCorrect [e4433] rfl e2523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55113 (s : Reads G) : Core.Red G.1 G.2 e24880 e24883 :=
  baseFull (.red_app e2519 e15068 e4433 (h29708 s) ⟨by decide, by decide⟩)

private theorem h55114 (s : Reads G) : Core.Red G.1 G.2 e24881 e24884 :=
  baseFull (.red_app e24880 e24883 e451 (h55113 s) ⟨by decide, by decide⟩)

private theorem h55115 (s : Reads G) : Core.Red G.1 G.2 e24882 e24885 :=
  baseFull (.red_app e24881 e24884 e2522 (h55114 s) ⟨by decide, by decide⟩)

private theorem h55116 (s : Reads G) : Core.Red G.1 G.2 e24883 e24886 :=
  baseFull (.red_app e15068 e15080 e4433 (h29728 s) ⟨by decide, by decide⟩)

private theorem h55124 (s : Reads G) : Core.Red G.1 G.2 e24886 e24889 :=
  baseFull (.red_beta e1 e15079 e4433 e24889 (by exact plugCorrect [e4433] rfl e15079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55125 (s : Reads G) : Core.Red G.1 G.2 e24883 e24889 :=
  baseFull (.red_trans e24883 e24886 e24889 (h55116 s) (h55124 s) ⟨by decide, by decide⟩)

private theorem h55126 (s : Reads G) : Core.Red G.1 G.2 e24884 e24890 :=
  baseFull (.red_app e24883 e24889 e451 (h55125 s) ⟨by decide, by decide⟩)

private theorem h55130 (s : Reads G) : Core.Red G.1 G.2 e24890 e24892 :=
  baseFull (.red_beta e14796 e24888 e451 e24892 (by exact plugCorrect [e451] rfl e24888 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55131 (s : Reads G) : Core.Red G.1 G.2 e24884 e24892 :=
  baseFull (.red_trans e24884 e24890 e24892 (h55126 s) (h55130 s) ⟨by decide, by decide⟩)

private theorem h55132 (s : Reads G) : Core.Red G.1 G.2 e24885 e24893 :=
  baseFull (.red_app e24884 e24892 e2522 (h55131 s) ⟨by decide, by decide⟩)

private theorem h55135 (s : Reads G) : Core.Red G.1 G.2 e24893 e24894 :=
  baseFull (.red_beta e14798 e24891 e2522 e24894 (by exact plugCorrect [e2522] rfl e24891 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55142 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4417 true :=
  baseFull (.stuck_fvar e4417 e1 2 [] (by decide) (Spine.spine_head e4417 (fun _ _ h => nomatch h)))

private theorem h55143 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4433 false :=
  baseFull (.stuck_succ 2 e4417 e4417 true (by decide) s.class4 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h55142 s))

private theorem h55144 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4433 e4417 :=
  baseFull (.nat_safe_stuck e14 e4417 (h55143 s) ⟨by decide, by decide⟩)

private theorem h55145 (s : Reads G) : Core.Red G.1 G.2 e24894 e24895 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e2518) (z := e451) (s := e15093) (mj := e4433) (ts := []) (x := e4417) (safe := e4417) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h55144 s)

private theorem h55146 (s : Reads G) : Core.Red G.1 G.2 e24895 e24896 :=
  baseFull (.red_app e15125 e15144 e4417 (h29879 s) ⟨by decide, by decide⟩)

private theorem h55152 (s : Reads G) : Core.Red G.1 G.2 e24896 e24899 :=
  baseFull (.red_beta e1 e15143 e4417 e24899 (by exact plugCorrect [e4417] rfl e15143 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55158 (s : Reads G) : Core.Red G.1 G.2 e24897 e24902 :=
  baseFull (.red_beta e1 e15092 e4417 e24902 (by exact plugCorrect [e4417] rfl e15092 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55159 (s : Reads G) : Core.Red G.1 G.2 e24899 e24903 :=
  baseFull (.red_app e24897 e24902 e24898 (h55158 s) ⟨by decide, by decide⟩)

private theorem h55161 (s : Reads G) : Core.Red G.1 G.2 e24903 e24901 :=
  baseFull (.red_beta e24900 e24901 e24898 e24901 (by exact plugCorrect [e24898] rfl e24901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55163 (s : Reads G) : Core.Red G.1 G.2 e24901 e453 :=
  baseFull (.red_beta e1 e453 e4417 e453 (by exact plugCorrect [e4417] rfl e453 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55164 (s : Reads G) : Core.Red G.1 G.2 e24903 e453 :=
  baseFull (.red_trans e24903 e24901 e453 (h55161 s) (h55163 s) ⟨by decide, by decide⟩)

private theorem h55165 (s : Reads G) : Core.Red G.1 G.2 e24899 e453 :=
  baseFull (.red_trans e24899 e24903 e453 (h55159 s) (h55164 s) ⟨by decide, by decide⟩)

private theorem h55166 (s : Reads G) : Core.Red G.1 G.2 e24896 e453 :=
  baseFull (.red_trans e24896 e24899 e453 (h55152 s) (h55165 s) ⟨by decide, by decide⟩)

private theorem h55167 (s : Reads G) : Core.Red G.1 G.2 e24895 e453 :=
  baseFull (.red_trans e24895 e24896 e453 (h55146 s) (h55166 s) ⟨by decide, by decide⟩)

private theorem h55168 (s : Reads G) : Core.Red G.1 G.2 e24894 e453 :=
  baseFull (.red_trans e24894 e24895 e453 (h55145 s) (h55167 s) ⟨by decide, by decide⟩)

private theorem h55169 (s : Reads G) : Core.Red G.1 G.2 e24893 e453 :=
  baseFull (.red_trans e24893 e24894 e453 (h55135 s) (h55168 s) ⟨by decide, by decide⟩)

private theorem h55170 (s : Reads G) : Core.Red G.1 G.2 e24885 e453 :=
  baseFull (.red_trans e24885 e24893 e453 (h55132 s) (h55169 s) ⟨by decide, by decide⟩)

private theorem h55171 (s : Reads G) : Core.Red G.1 G.2 e24882 e453 :=
  baseFull (.red_trans e24882 e24885 e453 (h55115 s) (h55170 s) ⟨by decide, by decide⟩)

private theorem h55172 (s : Reads G) : Core.Red G.1 G.2 e24879 e453 :=
  baseFull (.red_trans e24879 e24882 e453 (h55112 s) (h55171 s) ⟨by decide, by decide⟩)

private theorem h55173 (s : Reads G) : Core.Red G.1 G.2 e24875 e453 :=
  baseFull (.red_trans e24875 e24879 e453 (h55105 s) (h55172 s) ⟨by decide, by decide⟩)

private theorem h55174 (s : Reads G) : Core.Red G.1 G.2 e24876 e151 :=
  baseFull (.red_nat_beq_less 26 0 e170 e15054 e24875 e451 e453 (⟨[],by decide⟩ : Core.Primitive.Literal) (⟨[1],by decide⟩ : Core.Primitive.Literal) s.class15 s.c15 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h29803 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h55173 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 16 0 BoolWitness.choice s.boolAddrFalse s.boolFalse (⟨[1],by decide⟩ : Core.Primitive.Literal) (by decide) (by unfold Core.Primitive.Sum; first | exact .nat_add_nil | exact .nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨by decide, by decide⟩)

private theorem h55177 (s : Reads G) : Core.Red G.1 G.2 e24877 e6800 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e272) (l := e274) (r := e276) (major := e24876) (.inr (h55174 s)) rfl rfl rfl rfl

private theorem h55178 (s : Reads G) : Core.Red G.1 G.2 e24877 e274 :=
  baseFull (.red_trans e24877 e6800 e274 (h55177 s) (h6543 s) ⟨by decide, by decide⟩)

private theorem h55179 (s : Reads G) : Core.DefEq G.1 G.2 e24877 e274 true :=
  baseFull (.defeq_red e24877 e274 e274 true true false (h55178 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim23 s.plain23) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55181 (s : Reads G) : Core.Check G.1 G.2 e24867 e24861 :=
  baseFull (.check_app e24862 e24866 e24874 e274 e24861 e24877 e24861 (h55091 s) (.inl rfl) (h55104 s) (fun _ => h55179 s) (by exact plugCorrect [e24866] rfl e24861 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55183 (s : Reads G) : Core.Check G.1 G.2 e24864 e24904 :=
  baseFull (.check_lam e24846 e24863 e24867 e24861 e24861 e244 4 Level.zero (by decide) (by exact plugCorrect [e24865] rfl e24863 0 (by decide)) (h55059 s) (.inl rfl) (h55181 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55193 (s : Reads G) : Core.Check G.1 G.2 e24858 e24906 :=
  baseFull (.check_lam e24765 e24857 e24864 e24904 e24905 e244 3 Level.zero (by decide) (by exact plugCorrect [e24772] rfl e24857 0 (by decide)) (h54786 s) (.inl rfl) (h55183 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55210 (s : Reads G) : Core.Check G.1 G.2 e24743 e24909 :=
  baseFull (.check_lam e1 e24742 e24858 e24906 e24908 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4417] rfl e24742 0 (by decide)) (h1 s) (.inl rfl) (h55193 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55240 (s : Reads G) : Core.Red G.1 G.2 e24910 e24918 :=
  baseFull (.red_beta e1 e24724 e4433 e24918 (by exact plugCorrect [e4433] rfl e24724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55241 (s : Reads G) : Core.Red G.1 G.2 e24914 e24919 :=
  baseFull (.red_app e24910 e24918 e24859 (h55240 s) ⟨by decide, by decide⟩)

private theorem h55250 (s : Reads G) : Core.Red G.1 G.2 e24919 e24904 :=
  baseFull (.red_beta e24847 e24917 e24859 e24904 (by exact plugCorrect [e24859] rfl e24917 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55251 (s : Reads G) : Core.Red G.1 G.2 e24914 e24904 :=
  baseFull (.red_trans e24914 e24919 e24904 (h55241 s) (h55250 s) ⟨by decide, by decide⟩)

private theorem h55254 (s : Reads G) : Core.DefEq G.1 G.2 e24914 e24904 true :=
  baseFull (.defeq_red e24914 e24904 e24904 true true false (h55251 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e24904 [] (Spine.spine_head e24904 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55255 (s : Reads G) : Core.DefEq G.1 G.2 e24904 e24914 true :=
  baseFull (.defeq_symm e24904 e24914 true true (h55254 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55256 (s : Reads G) : Core.DefEq G.1 G.2 e24906 e24913 true :=
  baseFull (.defeq_pi e24765 e24765 e24905 e24912 e24904 e24914 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e24772] rfl e24905 0 (by decide)) (by exact plugCorrect [e24772] rfl e24912 0 (by decide)) (fun _ => h55255 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55257 (s : Reads G) : Core.DefEq G.1 G.2 e24909 e24785 true :=
  baseFull (.defeq_pi e1 e1 e24908 e24784 e24906 e24913 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4417] rfl e24908 0 (by decide)) (by exact plugCorrect [e4417] rfl e24784 0 (by decide)) (fun _ => h55256 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55259 (s : Reads G) : Core.Check G.1 G.2 e24744 e24802 :=
  baseFull (.check_app e24735 e24743 e24803 e24785 e24802 e24909 e24802 (h55031 s) (.inl rfl) (h55210 s) (fun _ => h55257 s) (by exact plugCorrect [e24743] rfl e24802 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55268 (s : Reads G) : Core.Red G.1 G.2 e24793 e24924 :=
  baseFull (.red_beta e1 e24724 e7 e24924 (by exact plugCorrect [e7] rfl e24724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55269 (s : Reads G) : Core.Red G.1 G.2 e24802 e24925 :=
  baseFull (.red_app e24793 e24924 e24716 (h55268 s) ⟨by decide, by decide⟩)

private theorem h55275 (s : Reads G) : Core.Red G.1 G.2 e24925 e24928 :=
  baseFull (.red_beta e24792 e24923 e24716 e24928 (by exact plugCorrect [e24716] rfl e24923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55276 (s : Reads G) : Core.Red G.1 G.2 e24802 e24928 :=
  baseFull (.red_trans e24802 e24925 e24928 (h55269 s) (h55275 s) ⟨by decide, by decide⟩)

private theorem h55278 (s : Reads G) : Core.Check G.1 G.2 e24745 e24927 :=
  baseFull (.check_app e24744 e2606 e24802 e15229 e24927 e15229 e24927 (h55259 s) (.inr (h55276 s)) (h30199 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2606] rfl e24927 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55287 (s : Reads G) : Core.Check G.1 G.2 e4365 e24932 :=
  baseFull (.check_app e701 e3456 e6827 e244 e6826 e244 e24932 (h6617 s) (.inl rfl) (h41432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3456] rfl e6826 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55293 (s : Reads G) : Core.Check G.1 G.2 e24746 e24934 :=
  baseFull (.check_app e4365 e24716 e24932 e3456 e24931 e3456 e24934 (h55287 s) (.inl rfl) (h54716 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24716] rfl e24931 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55300 (s : Reads G) : Core.DefEq G.1 G.2 e24933 e24920 true :=
  baseFull (.defeq_app e24719 e3456 e24719 e24792 true true (fun h => (h rfl).elim) (fun _ => h54875 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e3456,e24716,e3456]) s.elim45 s.plain45) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e3456,e24716,e24792]) s.elim45 s.plain45) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55305 (s : Reads G) : Core.DefEq G.1 G.2 e24934 e24926 true :=
  baseFull (.defeq_app e24933 e24716 e24920 e24716 true true (fun _ => h55300 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e3456,e24716,e3456,e24716]) s.elim45 s.plain45) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e3456,e24716,e24792,e24716]) s.elim45 s.plain45) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55307 (s : Reads G) : Core.Check G.1 G.2 e24747 e274 :=
  baseFull (.check_app e24745 e24746 e24927 e24926 e274 e24934 e274 (h55278 s) (.inl rfl) (h55293 s) (fun _ => h55305 s) (by exact plugCorrect [e24746] rfl e274 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55309 (s : Reads G) : Core.Check G.1 G.2 e24748 e24717 :=
  baseFull (.check_app e24718 e24747 e24750 e274 e24717 e274 e24717 (h54723 s) (.inl rfl) (h55307 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24747] rfl e24717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55313 (s : Reads G) : Core.Check G.1 G.2 e24628 e24935 :=
  baseFull (.check_lam e3456 e24627 e24748 e24717 e24625 e244 1 Level.zero (by decide) (by exact plugCorrect [e24716] rfl e24627 0 (by decide)) (h41432 s) (.inl rfl) (h55309 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55318 (s : Reads G) : Core.Red G.1 G.2 e24706 e24935 :=
  baseFull (.red_beta e1 e24620 e7 e24935 (by exact plugCorrect [e7] rfl e24620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55321 (s : Reads G) : Core.DefEq G.1 G.2 e24706 e24935 true :=
  baseFull (.defeq_red e24706 e24935 e24935 true true false (h55318 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e24935 [] (Spine.spine_head e24935 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55322 (s : Reads G) : Core.DefEq G.1 G.2 e24935 e24706 true :=
  baseFull (.defeq_symm e24935 e24706 true true (h55321 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55324 (s : Reads G) : Core.Check G.1 G.2 e24652 e24714 :=
  baseFull (.check_app e24651 e24628 e24715 e24706 e24714 e24935 e24714 (h54651 s) (.inl rfl) (h55313 s) (fun _ => h55322 s) (by exact plugCorrect [e24628] rfl e24714 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55329 (s : Reads G) : Core.Check G.1 G.2 e19634 e244 :=
  baseFull (.check_app e3366 e4544 e245 e1 e244 e1 e244 (h40451 s) (.inl rfl) (h28440 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4544] rfl e244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55334 (s : Reads G) : Core.Check G.1 G.2 e24600 e24564 :=
  baseFull (.check_fvar 4 e24564 ⟨by decide, by decide⟩)

private theorem h55339 (s : Reads G) : Core.Check G.1 G.2 e24936 e24943 :=
  baseFull (.check_app e24600 e4542 e24564 e1 e24563 e1 e24943 (h55334 s) (.inl rfl) (h395 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4542] rfl e24563 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55340 (s : Reads G) : Core.Check G.1 G.2 e24939 e19634 :=
  baseFull (.check_fvar 6 e19634 ⟨by decide, by decide⟩)

private theorem h55343 (s : Reads G) : Core.Check G.1 G.2 e24940 e24944 :=
  baseFull (.check_app e24936 e24939 e24943 e19634 e24942 e19634 e24944 (h55339 s) (.inl rfl) (h55340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24939] rfl e24942 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55347 (s : Reads G) : Core.Check G.1 G.2 e24938 e24943 :=
  baseFull (.check_lam e19634 e24937 e24940 e24944 e24942 e244 6 Level.zero (by decide) (by exact plugCorrect [e24939] rfl e24937 0 (by decide)) (h55329 s) (.inl rfl) (h55343 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55354 (s : Reads G) : Core.Check G.1 G.2 e24677 e24564 :=
  baseFull (.check_lam e1 e24676 e24938 e24943 e24563 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4542] rfl e24676 0 (by decide)) (h1 s) (.inl rfl) (h55347 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55361 (s : Reads G) : Core.Red G.1 G.2 e24945 e24948 :=
  baseFull (.red_beta e1 e24620 e4425 e24948 (by exact plugCorrect [e4425] rfl e24620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55369 (s : Reads G) : Core.DefEq G.1 G.2 e24617 e24560 true :=
  baseFull (.defeq_app e24559 e7 e24559 e551 true true (fun h => (h rfl).elim) (fun _ => h5021 s) (.shape_other _ e24559 [e7] (Spine.spine_app _ e7 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e24559 [e551] (Spine.spine_app _ e551 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55374 (s : Reads G) : Core.DefEq G.1 G.2 e24946 e24595 true :=
  baseFull (.defeq_app e24617 e4425 e24560 e4425 true true (fun _ => h55369 s) (fun h => (h rfl).elim) (.shape_other _ e24559 [e7,e4425] (Spine.spine_app _ e4425 _ [e7] (Spine.spine_app _ e7 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e24559 [e551,e4425] (Spine.spine_app _ e4425 _ [e551] (Spine.spine_app _ e551 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55379 (s : Reads G) : Core.DefEq G.1 G.2 e24949 e24598 true :=
  baseFull (.defeq_app e24946 e19301 e24595 e19301 true true (fun _ => h55374 s) (fun h => (h rfl).elim) (.shape_other _ e24559 [e7,e4425,e19301] (Spine.spine_app _ e19301 _ [e7,e4425] (Spine.spine_app _ e4425 _ [e7] (Spine.spine_app _ e7 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))))) (by trivial)) (.shape_other _ e24559 [e551,e4425,e19301] (Spine.spine_app _ e19301 _ [e551,e4425] (Spine.spine_app _ e4425 _ [e551] (Spine.spine_app _ e551 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55380 (s : Reads G) : Core.DefEq G.1 G.2 e24948 e24597 true :=
  baseFull (.defeq_pi e19294 e19294 e24947 e24596 e24949 e24598 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e19301] rfl e24947 0 (by decide)) (by exact plugCorrect [e19301] rfl e24596 0 (by decide)) (fun _ => h55379 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55381 (s : Reads G) : Core.DefEq G.1 G.2 e24945 e24597 true :=
  baseFull (.defeq_red e24945 e24948 e24597 true true true (h55361 s) (fun _ => h55380 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55382 (s : Reads G) : Core.DefEq G.1 G.2 e24597 e24945 true :=
  baseFull (.defeq_symm e24597 e24945 true true (h55381 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55383 (s : Reads G) : Core.DefEq G.1 G.2 e24564 e24708 true :=
  baseFull (.defeq_pi e1 e1 e24563 e24707 e24597 e24945 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4409] rfl e24563 0 (by decide)) (by exact plugCorrect [e4409] rfl e24707 0 (by decide)) (fun _ => h55382 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55385 (s : Reads G) : Core.Check G.1 G.2 e24678 e24713 :=
  baseFull (.check_app e24652 e24677 e24714 e24708 e24713 e24564 e24713 (h55324 s) (.inl rfl) (h55354 s) (fun _ => h55383 s) (by exact plugCorrect [e24677] rfl e24713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55390 (s : Reads G) : Core.Red G.1 G.2 e24713 e24952 :=
  baseFull (.red_beta e1 e24620 e4417 e24952 (by exact plugCorrect [e4417] rfl e24620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55393 (s : Reads G) : Core.Check G.1 G.2 e24679 e24953 :=
  baseFull (.check_app e24678 e24591 e24713 e19260 e24951 e19260 e24953 (h55385 s) (.inr (h55390 s)) (h54442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24591] rfl e24951 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55399 (s : Reads G) : Core.Red G.1 G.2 e24692 e24953 :=
  baseFull (.red_beta e1 e24663 e7 e24953 (by exact plugCorrect [e7] rfl e24663 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55403 (s : Reads G) : Core.DefEq G.1 G.2 e24692 e24953 true :=
  baseFull (.defeq_red e24692 e24953 e24953 true true false (h55399 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e24559 [e7,e4417,e24591] (Spine.spine_app _ e24591 _ [e7,e4417] (Spine.spine_app _ e4417 _ [e7] (Spine.spine_app _ e7 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55404 (s : Reads G) : Core.DefEq G.1 G.2 e24953 e24692 true :=
  baseFull (.defeq_symm e24953 e24692 true true (h55403 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55406 (s : Reads G) : Core.Check G.1 G.2 e24680 e24700 :=
  baseFull (.check_app e24666 e24679 e24701 e24692 e24700 e24953 e24700 (h54615 s) (.inl rfl) (h55393 s) (fun _ => h55404 s) (by exact plugCorrect [e24679] rfl e24700 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55412 (s : Reads G) : Core.Check G.1 G.2 e24683 e24570 :=
  baseFull (.check_fvar 5 e24570 ⟨by decide, by decide⟩)

private theorem h55420 (s : Reads G) : Core.Check G.1 G.2 e24954 e24961 :=
  baseFull (.check_app e24683 e6206 e24570 e1 e24569 e1 e24961 (h55412 s) (.inl rfl) (h5232 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6206] rfl e24569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55425 (s : Reads G) : Core.Check G.1 G.2 e24955 e24964 :=
  baseFull (.check_app e24954 e4417 e24961 e1 e24960 e1 e24964 (h55420 s) (.inl rfl) (h134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4417] rfl e24960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55428 (s : Reads G) : Core.Check G.1 G.2 e24956 e24965 :=
  baseFull (.check_app e24955 e24591 e24964 e19260 e24963 e19260 e24965 (h55425 s) (.inl rfl) (h54442 s) (fun h => (h rfl).elim) (by exact plugCorrect [e24591] rfl e24963 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55434 (s : Reads G) : Core.Check G.1 G.2 e24687 e24969 :=
  baseFull (.check_lam e1 e24686 e24956 e24965 e24968 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6206] rfl e24686 0 (by decide)) (h1 s) (.inl rfl) (h55428 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55446 (s : Reads G) : Core.Red G.1 G.2 e24973 e24972 :=
  baseFull (.red_beta e1 e24663 e4871 e24972 (by exact plugCorrect [e4871] rfl e24663 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55451 (s : Reads G) : Core.DefEq G.1 G.2 e24973 e24972 true :=
  baseFull (.defeq_red e24973 e24972 e24972 true true false (h55446 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e24559 [e4871,e4417,e24591] (Spine.spine_app _ e24591 _ [e4871,e4417] (Spine.spine_app _ e4417 _ [e4871] (Spine.spine_app _ e4871 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55452 (s : Reads G) : Core.DefEq G.1 G.2 e24972 e24973 true :=
  baseFull (.defeq_symm e24972 e24973 true true (h55451 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55453 (s : Reads G) : Core.DefEq G.1 G.2 e24969 e24694 true :=
  baseFull (.defeq_pi e1 e1 e24968 e24693 e24972 e24973 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4869] rfl e24968 0 (by decide)) (by exact plugCorrect [e4869] rfl e24693 0 (by decide)) (fun _ => h55452 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55455 (s : Reads G) : Core.Check G.1 G.2 e24688 e24699 :=
  baseFull (.check_app e24680 e24687 e24700 e24694 e24699 e24969 e24699 (h55406 s) (.inl rfl) (h55434 s) (fun _ => h55453 s) (by exact plugCorrect [e24687] rfl e24699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55457 (s : Reads G) : Core.Check G.1 G.2 e24682 e24974 :=
  baseFull (.check_lam e24570 e24681 e24688 e24699 e24699 e244 5 Level.zero (by decide) (by exact plugCorrect [e24683] rfl e24681 0 (by decide)) (h54447 s) (.inl rfl) (h55455 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55459 (s : Reads G) : Core.Check G.1 G.2 e24673 e24975 :=
  baseFull (.check_lam e24564 e24672 e24682 e24974 e24974 e244 4 Level.zero (by decide) (by exact plugCorrect [e24600] rfl e24672 0 (by decide)) (h54423 s) (.inl rfl) (h55457 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55471 (s : Reads G) : Core.Check G.1 G.2 e24662 e24979 :=
  baseFull (.check_lam e19260 e24661 e24673 e24975 e24978 e244 3 Level.zero (by decide) (by exact plugCorrect [e24591] rfl e24661 0 (by decide)) (h41005 s) (.inl rfl) (h55459 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55485 (s : Reads G) : Core.Check G.1 G.2 e24645 e24984 :=
  baseFull (.check_lam e1 e24644 e24662 e24979 e24983 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4417] rfl e24644 0 (by decide)) (h1 s) (.inl rfl) (h55471 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55495 (s : Reads G) : Core.Check G.1 G.2 e24638 e24990 :=
  baseFull (.check_lam e1 e24637 e24645 e24984 e24989 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4409] rfl e24637 0 (by decide)) (h1 s) (.inl rfl) (h55485 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55538 (s : Reads G) : Core.Check G.1 G.2 e4385 e24997 :=
  baseFull (.check_lam e4292 e4384 e24638 e24990 e24996 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e24559] rfl e4384 0 (by decide)) (h54339 s) (.inl rfl) (h55495 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h55565 (s : Reads G) : Core.Red G.1 G.2 e24699 e24592 :=
  baseFull (.red_beta e1 e24663 e4409 e24592 (by exact plugCorrect [e4409] rfl e24663 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h55570 (s : Reads G) : Core.DefEq G.1 G.2 e24699 e24592 true :=
  baseFull (.defeq_red e24699 e24592 e24592 true true false (h55565 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e24559 [e4409,e4417,e24591] (Spine.spine_app _ e24591 _ [e4409,e4417] (Spine.spine_app _ e4417 _ [e4409] (Spine.spine_app _ e4409 _ [] (Spine.spine_head e24559 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h55571 (s : Reads G) : Core.DefEq G.1 G.2 e24974 e24593 true :=
  baseFull (.defeq_pi e24570 e24570 e24699 e24592 e24699 e24592 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e24610] rfl e24699 0 (by decide)) (by exact plugCorrect [e24610] rfl e24592 0 (by decide)) (fun _ => h55570 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55572 (s : Reads G) : Core.DefEq G.1 G.2 e24975 e24594 true :=
  baseFull (.defeq_pi e24564 e24564 e24974 e24593 e24974 e24593 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e24600] rfl e24974 0 (by decide)) (by exact plugCorrect [e24600] rfl e24593 0 (by decide)) (fun _ => h55571 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55573 (s : Reads G) : Core.DefEq G.1 G.2 e24979 e24590 true :=
  baseFull (.defeq_pi e19260 e19260 e24978 e24589 e24975 e24594 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e24591] rfl e24978 0 (by decide)) (by exact plugCorrect [e24591] rfl e24589 0 (by decide)) (fun _ => h55572 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55574 (s : Reads G) : Core.DefEq G.1 G.2 e24984 e24585 true :=
  baseFull (.defeq_pi e1 e1 e24983 e24584 e24979 e24590 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4417] rfl e24983 0 (by decide)) (by exact plugCorrect [e4417] rfl e24584 0 (by decide)) (fun _ => h55573 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55575 (s : Reads G) : Core.DefEq G.1 G.2 e24990 e24578 true :=
  baseFull (.defeq_pi e1 e1 e24989 e24577 e24984 e24585 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4409] rfl e24989 0 (by decide)) (by exact plugCorrect [e4409] rfl e24577 0 (by decide)) (fun _ => h55574 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h55576 (s : Reads G) : Core.DefEq G.1 G.2 e24997 e4307 true :=
  baseFull (.defeq_pi e4292 e4292 e24996 e4306 e24990 e24578 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e24559] rfl e24996 0 (by decide)) (by exact plugCorrect [e24559] rfl e4306 0 (by decide)) (fun _ => h55575 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e4307
def declValue : Expr := e4385
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "mod_lt") "match_1_3"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h54458 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h55538 s,.inr (relax (h55576 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | 153 => (ConLeche.Name.str .anonymous "False")
  | 156 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "elim")
  | 173 => (ConLeche.Name.str .anonymous "HEq")
  | 174 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HEq") "refl")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 179 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ctorIdx")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 69 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "casesOn")
  | 66 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "refl")
  | 67 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "step")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 192 => (ConLeche.Name.str .anonymous "noConfusion_of_Nat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1139).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1139)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatMod_ltMatch_1_3
