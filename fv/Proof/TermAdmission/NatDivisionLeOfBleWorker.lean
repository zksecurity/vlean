/- The exported propositional worker used by Nat.le_of_ble_eq_true.
   Its projection and open Nat.ble reductions are checked at the original
   arguments, independently of any proof of the theorem's conclusion. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.StringWitnessListBelowAt
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatLeOfBleWorker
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


private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e39 : Expr := (Expr.app e33 e38)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e41 : Expr := (Expr.app e39 e40)
private abbrev e42 : Expr := (Expr.pi e35 e41)
private abbrev e43 : Expr := (Expr.pi e1 e42)
private abbrev e44 : Expr := (Expr.pi e1 e43)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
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
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e445 : Expr := (Expr.app e37 e5)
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
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e581 : Expr := (Expr.lam e1 e579)
private abbrev e584 : Expr := (Expr.app e437 e581)
private abbrev e585 : Expr := (Expr.app e584 e5)
private abbrev e586 : Expr := (Expr.pi e585 e579)
private abbrev e587 : Expr := (Expr.pi e1 e586)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e588 : Expr := (Expr.app e45 e339)
private abbrev e589 : Expr := (Expr.app e588 e5)
private abbrev e590 : Expr := (Expr.pi e1 e589)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e591 : Expr := (Expr.app e50 e445)
private abbrev e592 : Expr := (Expr.app e591 e339)
private abbrev e593 : Expr := (Expr.pi e1 e592)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e594 : Expr := (Expr.app e97 e40)
private abbrev e595 : Expr := (Expr.app e594 e445)
private abbrev e596 : Expr := (Expr.pi e1 e595)
private abbrev e597 : Expr := (Expr.pi e1 e596)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e219 : Expr := (Expr.app e218 e45)
private abbrev e598 : Expr := (Expr.pi e597 e219)
private abbrev e599 : Expr := (Expr.pi e593 e598)
private abbrev e600 : Expr := (Expr.pi e590 e599)
private abbrev e601 : Expr := (Expr.pi e1 e600)
private abbrev e602 : Expr := (Expr.pi e1 e601)
private abbrev e603 : Expr := (Expr.pi e442 e602)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e663 : Expr := (Expr.app e578 e662)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e664 : Expr := (Expr.app e663 e636)
private abbrev e680 : Expr := (Expr.pi e664 e9)
private abbrev e681 : Expr := (Expr.pi e1 e680)
private abbrev e682 : Expr := (Expr.pi e1 e681)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e687 : Expr := (Expr.app e660 e686)
private abbrev e688 : Expr := (Expr.app e687 e5)
private abbrev e689 : Expr := (Expr.app e578 e688)
private abbrev e690 : Expr := (Expr.app e689 e636)
private abbrev e691 : Expr := (Expr.app e69 e686)
private abbrev e692 : Expr := (Expr.app e691 e7)
private abbrev e693 : Expr := (Expr.app e692 e5)
private abbrev e694 : Expr := (Expr.pi e690 e693)
private abbrev e695 : Expr := (Expr.pi e1 e694)
private abbrev e696 : Expr := (Expr.app e660 e40)
private abbrev e697 : Expr := (Expr.app e696 e445)
private abbrev e698 : Expr := (Expr.app e578 e697)
private abbrev e699 : Expr := (Expr.app e698 e636)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e700 : Expr := (Expr.app e147 e38)
private abbrev e701 : Expr := (Expr.app e700 e40)
private abbrev e702 : Expr := (Expr.app e701 e5)
private abbrev e703 : Expr := (Expr.pi e699 e702)
private abbrev e704 : Expr := (Expr.pi e1 e703)
private abbrev e705 : Expr := (Expr.pi e1 e704)
private abbrev e220 : Expr := (Expr.app e219 e8)
private abbrev e706 : Expr := (Expr.pi e705 e220)
private abbrev e707 : Expr := (Expr.pi e695 e706)
private abbrev e708 : Expr := (Expr.pi e664 e707)
private abbrev e709 : Expr := (Expr.pi e1 e708)
private abbrev e710 : Expr := (Expr.pi e1 e709)
private abbrev e711 : Expr := (Expr.pi e682 e710)
private abbrev e724 : Expr := (Expr.app e33 e686)
private abbrev e725 : Expr := (Expr.app e724 e5)
private abbrev e726 : Expr := (Expr.pi e1 e725)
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
private abbrev e345 : Expr := (Expr.app e45 e5)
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
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e582 : Expr := (Expr.app e433 e581)
private abbrev e583 : Expr := (Expr.app e582 e7)
private abbrev e655 : Expr := (Expr.const 20 [])
private abbrev e656 : Expr := (Expr.app e583 e655)
private abbrev e657 : Expr := (Expr.app e656 e5)
private abbrev e658 : Expr := (Expr.lam e1 e657)
private abbrev e659 : Expr := (Expr.lam e1 e658)
private abbrev e627 : Expr := (Expr.const 19 [(Level.succ Level.zero)])
private abbrev e628 : Expr := (Expr.app e584 e7)
private abbrev e629 : Expr := (Expr.pi e628 e577)
private abbrev e630 : Expr := (Expr.lam e1 e629)
private abbrev e631 : Expr := (Expr.lam e1 e630)
private abbrev e632 : Expr := (Expr.app e627 e631)
private abbrev e633 : Expr := (Expr.app e632 e8)
private abbrev e634 : Expr := (Expr.app e633 e5)
private abbrev e635 : Expr := (Expr.app e584 e339)
private abbrev e637 : Expr := (Expr.lam e635 e636)
private abbrev e638 : Expr := (Expr.lam e1 e637)
private abbrev e639 : Expr := (Expr.app e634 e638)
private abbrev e640 : Expr := (Expr.app e584 e445)
private abbrev e641 : Expr := (Expr.const 16 [])
private abbrev e642 : Expr := (Expr.lam e640 e641)
private abbrev e643 : Expr := (Expr.lam e1 e642)
private abbrev e644 : Expr := (Expr.app e639 e643)
private abbrev e645 : Expr := (Expr.app e584 e40)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e646 : Expr := (Expr.app e503 e7)
private abbrev e647 : Expr := (Expr.lam e645 e646)
private abbrev e648 : Expr := (Expr.lam e1 e647)
private abbrev e649 : Expr := (Expr.lam e1 e648)
private abbrev e650 : Expr := (Expr.app e644 e649)
private abbrev e651 : Expr := (Expr.app e650 e7)
private abbrev e652 : Expr := (Expr.lam e1 e651)
private abbrev e653 : Expr := (Expr.lam e585 e652)
private abbrev e654 : Expr := (Expr.lam e1 e653)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e604 : Expr := (Expr.app e97 e5)
private abbrev e605 : Expr := (Expr.app e604 e50)
private abbrev e606 : Expr := (Expr.lam e1 e605)
private abbrev e607 : Expr := (Expr.app e475 e606)
private abbrev e608 : Expr := (Expr.app e607 e50)
private abbrev e609 : Expr := (Expr.app e8 e45)
private abbrev e610 : Expr := (Expr.app e608 e609)
private abbrev e611 : Expr := (Expr.app e147 e40)
private abbrev e612 : Expr := (Expr.app e611 e5)
private abbrev e613 : Expr := (Expr.lam e1 e612)
private abbrev e614 : Expr := (Expr.app e475 e613)
private abbrev e615 : Expr := (Expr.app e614 e50)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e616 : Expr := (Expr.app e615 e341)
private abbrev e91 : Expr := (Expr.app e90 e5)
private abbrev e617 : Expr := (Expr.lam e1 e91)
private abbrev e618 : Expr := (Expr.app e616 e617)
private abbrev e619 : Expr := (Expr.lam e1 e618)
private abbrev e620 : Expr := (Expr.app e610 e619)
private abbrev e621 : Expr := (Expr.lam e597 e620)
private abbrev e622 : Expr := (Expr.lam e593 e621)
private abbrev e623 : Expr := (Expr.lam e590 e622)
private abbrev e624 : Expr := (Expr.lam e1 e623)
private abbrev e625 : Expr := (Expr.lam e1 e624)
private abbrev e626 : Expr := (Expr.lam e442 e625)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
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
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5945 : Expr := (Expr.pi e28 e5415)
private abbrev e574 : Expr := (Expr.const 10 [Level.zero])
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e5949 : Expr := (Expr.pi e5948 e4973)
private abbrev e5951 : Expr := (Expr.fvar 2 e5948)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e5942 : Expr := (Expr.pi e5940 e5941)
private abbrev e5943 : Expr := (Expr.pi e1 e5942)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e666 : Expr := (Expr.pi e664 e665)
private abbrev e667 : Expr := (Expr.pi e1 e666)
private abbrev e668 : Expr := (Expr.lam e1 e667)
private abbrev e669 : Expr := (Expr.app e574 e668)
private abbrev e5936 : Expr := (Expr.app e669 e4964)
private abbrev e5944 : Expr := (Expr.pi e5936 e5943)
private abbrev e5952 : Expr := (Expr.fvar 1 e5936)
private abbrev e670 : Expr := (Expr.app e669 e5)
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e672 : Expr := (Expr.app e671 e5)
private abbrev e673 : Expr := (Expr.app e578 e672)
private abbrev e674 : Expr := (Expr.app e673 e636)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e675 : Expr := (Expr.app e46 e7)
private abbrev e676 : Expr := (Expr.pi e674 e675)
private abbrev e677 : Expr := (Expr.pi e1 e676)
private abbrev e678 : Expr := (Expr.pi e670 e677)
private abbrev e679 : Expr := (Expr.pi e1 e678)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e5966 : Expr := (Expr.app e5937 e5965)
private abbrev e5967 : Expr := (Expr.app e578 e5966)
private abbrev e5968 : Expr := (Expr.app e5967 e636)
private abbrev e712 : Expr := (Expr.const 969 [])
private abbrev e5984 : Expr := (Expr.pi e5936 e4973)
private abbrev e5986 : Expr := (Expr.fvar 2 e5936)
private abbrev e5987 : Expr := (Expr.pi e5948 e9)
private abbrev e5985 : Expr := (Expr.lam e5948 e5984)
private abbrev e5988 : Expr := (Expr.pi e5940 e9)
private abbrev e5989 : Expr := (Expr.pi e1 e5988)
private abbrev e5980 : Expr := (Expr.app e4965 e8)
private abbrev e5981 : Expr := (Expr.pi e5936 e5980)
private abbrev e5982 : Expr := (Expr.lam e5940 e5981)
private abbrev e5983 : Expr := (Expr.lam e1 e5982)
private abbrev e713 : Expr := (Expr.app e669 e8)
private abbrev e714 : Expr := (Expr.app e46 e8)
private abbrev e715 : Expr := (Expr.pi e713 e714)
private abbrev e716 : Expr := (Expr.lam e664 e715)
private abbrev e717 : Expr := (Expr.lam e1 e716)
private abbrev e718 : Expr := (Expr.lam e1 e717)
private abbrev e5990 : Expr := (Expr.app e718 e686)
private abbrev e5991 : Expr := (Expr.app e5990 e7)
private abbrev e5992 : Expr := (Expr.app e5991 e5)
private abbrev e5993 : Expr := (Expr.pi e690 e5992)
private abbrev e5994 : Expr := (Expr.pi e1 e5993)
private abbrev e5995 : Expr := (Expr.app e718 e38)
private abbrev e5996 : Expr := (Expr.app e5995 e40)
private abbrev e5997 : Expr := (Expr.app e5996 e5)
private abbrev e5998 : Expr := (Expr.pi e699 e5997)
private abbrev e5999 : Expr := (Expr.pi e1 e5998)
private abbrev e6000 : Expr := (Expr.pi e1 e5999)
private abbrev e6001 : Expr := (Expr.app e718 e50)
private abbrev e6002 : Expr := (Expr.app e6001 e45)
private abbrev e6003 : Expr := (Expr.app e6002 e8)
private abbrev e6004 : Expr := (Expr.pi e6000 e6003)
private abbrev e6005 : Expr := (Expr.pi e5994 e6004)
private abbrev e6006 : Expr := (Expr.pi e664 e6005)
private abbrev e6007 : Expr := (Expr.pi e1 e6006)
private abbrev e6008 : Expr := (Expr.pi e1 e6007)
private abbrev e719 : Expr := (Expr.app e712 e718)
private abbrev e6009 : Expr := (Expr.app e718 e4964)
private abbrev e6010 : Expr := (Expr.app e6009 e45)
private abbrev e6011 : Expr := (Expr.app e6010 e8)
private abbrev e6012 : Expr := (Expr.pi e6000 e6011)
private abbrev e6013 : Expr := (Expr.pi e5994 e6012)
private abbrev e6014 : Expr := (Expr.pi e5940 e6013)
private abbrev e6015 : Expr := (Expr.pi e1 e6014)
private abbrev e5953 : Expr := (Expr.app e719 e4964)
private abbrev e6016 : Expr := (Expr.app e6009 e5965)
private abbrev e6017 : Expr := (Expr.app e6016 e8)
private abbrev e6018 : Expr := (Expr.pi e6000 e6017)
private abbrev e6019 : Expr := (Expr.pi e5994 e6018)
private abbrev e6020 : Expr := (Expr.pi e5968 e6019)
private abbrev e5969 : Expr := (Expr.app e5953 e5965)
private abbrev e5975 : Expr := (Expr.fvar 3 e5968)
private abbrev e6021 : Expr := (Expr.app e6016 e5975)
private abbrev e6022 : Expr := (Expr.pi e6000 e6021)
private abbrev e6023 : Expr := (Expr.pi e5994 e6022)
private abbrev e5976 : Expr := (Expr.app e5969 e5975)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e6024 : Expr := (Expr.app e687 e4964)
private abbrev e6025 : Expr := (Expr.app e578 e6024)
private abbrev e6026 : Expr := (Expr.app e6025 e636)
private abbrev e723 : Expr := (Expr.app e669 e686)
private abbrev e727 : Expr := (Expr.const 945 [])
private abbrev e6034 : Expr := (Expr.app e724 e4964)
private abbrev e6027 : Expr := (Expr.app e727 e4964)
private abbrev e6035 : Expr := (Expr.pi e723 e6034)
private abbrev e6028 : Expr := (Expr.lam e723 e6027)
private abbrev e6033 : Expr := (Expr.fvar 1 e723)
private abbrev e6036 : Expr := (Expr.pi e6026 e6035)
private abbrev e6029 : Expr := (Expr.lam e6026 e6028)
private abbrev e6032 : Expr := (Expr.fvar 1 e6026)
private abbrev e6037 : Expr := (Expr.app e724 e8)
private abbrev e6038 : Expr := (Expr.pi e723 e6037)
private abbrev e6039 : Expr := (Expr.pi e690 e6038)
private abbrev e6040 : Expr := (Expr.pi e1 e6039)
private abbrev e728 : Expr := (Expr.app e727 e8)
private abbrev e729 : Expr := (Expr.lam e723 e728)
private abbrev e730 : Expr := (Expr.lam e690 e729)
private abbrev e731 : Expr := (Expr.lam e1 e730)
private abbrev e6045 : Expr := (Expr.lam e690 e6038)
private abbrev e6046 : Expr := (Expr.lam e1 e6045)
private abbrev e6047 : Expr := (Expr.app e6046 e4964)
private abbrev e6041 : Expr := (Expr.app e5990 e4964)
private abbrev e6048 : Expr := (Expr.lam e6026 e6035)
private abbrev e6049 : Expr := (Expr.app e6048 e6032)
private abbrev e6044 : Expr := (Expr.app e6041 e6032)
private abbrev e6042 : Expr := (Expr.app e6041 e5)
private abbrev e6043 : Expr := (Expr.pi e6026 e6042)
private abbrev e5977 : Expr := (Expr.app e5976 e731)
private abbrev e6050 : Expr := (Expr.app e660 e4967)
private abbrev e6061 : Expr := (Expr.app e6050 e4974)
private abbrev e6062 : Expr := (Expr.app e578 e6061)
private abbrev e6063 : Expr := (Expr.app e6062 e636)
private abbrev e6054 : Expr := (Expr.app e669 e4967)
private abbrev e734 : Expr := (Expr.const 958 [])
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e4969 : Expr := (Expr.app e4968 e40)
private abbrev e4970 : Expr := (Expr.pi e4966 e4969)
private abbrev e4971 : Expr := (Expr.pi e1 e4970)
private abbrev e6055 : Expr := (Expr.app e734 e4964)
private abbrev e4975 : Expr := (Expr.app e4968 e4974)
private abbrev e4976 : Expr := (Expr.pi e4973 e4975)
private abbrev e6064 : Expr := (Expr.app e6055 e4972)
private abbrev e6073 : Expr := (Expr.fvar 3 e6054)
private abbrev e6078 : Expr := (Expr.const 3 [(Level.succ (Level.succ Level.zero))])
private abbrev e6079 : Expr := (Expr.lam e1 e0)
private abbrev e6080 : Expr := (Expr.app e6078 e6079)
private abbrev e6081 : Expr := (Expr.app e6080 e5460)
private abbrev e6082 : Expr := (Expr.const 7 [Level.zero,(Level.succ Level.zero)])
private abbrev e6083 : Expr := (Expr.app e6082 e360)
private abbrev e6084 : Expr := (Expr.app e6083 e5)
private abbrev e6085 : Expr := (Expr.lam e0 e6084)
private abbrev e6086 : Expr := (Expr.lam e1 e6085)
private abbrev e6087 : Expr := (Expr.app e6081 e6086)
private abbrev e6088 : Expr := (Expr.app e6087 e5)
private abbrev e6089 : Expr := (Expr.lam e1 e6088)
private abbrev e6090 : Expr := (Expr.lam e28 e6089)
private abbrev e6091 : Expr := (Expr.app e6090 e668)
private abbrev e6092 : Expr := (Expr.app e6091 e4967)
private abbrev e6093 : Expr := (Expr.app e668 e7)
private abbrev e6094 : Expr := (Expr.app e6082 e6093)
private abbrev e6095 : Expr := (Expr.app e6094 e5)
private abbrev e6096 : Expr := (Expr.lam e0 e6095)
private abbrev e6097 : Expr := (Expr.lam e1 e6096)
private abbrev e6098 : Expr := (Expr.app e6081 e6097)
private abbrev e6099 : Expr := (Expr.app e6098 e5)
private abbrev e6100 : Expr := (Expr.lam e1 e6099)
private abbrev e6101 : Expr := (Expr.app e6100 e4967)
private abbrev e6102 : Expr := (Expr.app e6098 e4967)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e6103 : Expr := (Expr.pi e1 e5303)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e771 : Expr := (Expr.app e7 e5)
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
private abbrev e6114 : Expr := (Expr.app e6113 e5460)
private abbrev e6115 : Expr := (Expr.app e6114 e6097)
private abbrev e6116 : Expr := (Expr.app e6115 e4964)
private abbrev e6117 : Expr := (Expr.app e6079 e339)
private abbrev e6118 : Expr := (Expr.app e6079 e5)
private abbrev e6119 : Expr := (Expr.app e6079 e40)
private abbrev e6120 : Expr := (Expr.pi e6118 e6119)
private abbrev e6121 : Expr := (Expr.pi e1 e6120)
private abbrev e6122 : Expr := (Expr.app e6080 e8)
private abbrev e6123 : Expr := (Expr.app e6122 e7)
private abbrev e6124 : Expr := (Expr.app e6123 e5)
private abbrev e6125 : Expr := (Expr.app e771 e6124)
private abbrev e6126 : Expr := (Expr.lam e1 e6125)
private abbrev e6127 : Expr := (Expr.lam e6121 e6126)
private abbrev e6128 : Expr := (Expr.lam e6117 e6127)
private abbrev e6129 : Expr := (Expr.app e6128 e5460)
private abbrev e6130 : Expr := (Expr.app e6081 e7)
private abbrev e6131 : Expr := (Expr.app e6130 e5)
private abbrev e6132 : Expr := (Expr.app e771 e6131)
private abbrev e6133 : Expr := (Expr.lam e1 e6132)
private abbrev e6134 : Expr := (Expr.lam e6121 e6133)
private abbrev e6135 : Expr := (Expr.app e6134 e6097)
private abbrev e6136 : Expr := (Expr.app e6097 e5)
private abbrev e6137 : Expr := (Expr.app e6136 e6099)
private abbrev e6138 : Expr := (Expr.lam e1 e6137)
private abbrev e6139 : Expr := (Expr.app e6138 e4964)
private abbrev e6140 : Expr := (Expr.app e6097 e4964)
private abbrev e6141 : Expr := (Expr.app e6098 e4964)
private abbrev e6142 : Expr := (Expr.app e6140 e6141)
private abbrev e6143 : Expr := (Expr.app e668 e4964)
private abbrev e6144 : Expr := (Expr.app e6082 e6143)
private abbrev e6145 : Expr := (Expr.app e6144 e5)
private abbrev e6146 : Expr := (Expr.lam e0 e6145)
private abbrev e6147 : Expr := (Expr.app e6146 e6141)
private abbrev e6148 : Expr := (Expr.app e6144 e6141)
private abbrev e6074 : Expr := (Expr.proj 7 0 e6073)
private abbrev e6075 : Expr := (Expr.app e6074 e4972)
private abbrev e6069 : Expr := (Expr.fvar 2 e6063)
private abbrev e6165 : Expr := (Expr.app e582 e4967)
private abbrev e6166 : Expr := (Expr.app e6165 e655)
private abbrev e6167 : Expr := (Expr.app e6166 e5)
private abbrev e6168 : Expr := (Expr.lam e1 e6167)
private abbrev e6163 : Expr := (Expr.app e659 e4967)
private abbrev e6169 : Expr := (Expr.app e6168 e4974)
private abbrev e6164 : Expr := (Expr.app e6163 e4974)
private abbrev e6170 : Expr := (Expr.app e6166 e4974)
private abbrev e6171 : Expr := (Expr.app e5427 e581)
private abbrev e6172 : Expr := (Expr.app e6171 e4967)
private abbrev e6173 : Expr := (Expr.app e6172 e655)
private abbrev e6174 : Expr := (Expr.app e6173 e4974)
private abbrev e6175 : Expr := (Expr.app e581 e7)
private abbrev e6176 : Expr := (Expr.pi e585 e6175)
private abbrev e6177 : Expr := (Expr.pi e1 e6176)
private abbrev e6178 : Expr := (Expr.app e5420 e581)
private abbrev e6179 : Expr := (Expr.app e6178 e7)
private abbrev e6180 : Expr := (Expr.app e6179 e5)
private abbrev e6181 : Expr := (Expr.proj 7 0 e6180)
private abbrev e6182 : Expr := (Expr.lam e6177 e6181)
private abbrev e6183 : Expr := (Expr.lam e1 e6182)
private abbrev e6184 : Expr := (Expr.app e6183 e4967)
private abbrev e6185 : Expr := (Expr.app e6178 e4967)
private abbrev e6186 : Expr := (Expr.app e6185 e5)
private abbrev e6187 : Expr := (Expr.proj 7 0 e6186)
private abbrev e6188 : Expr := (Expr.lam e6177 e6187)
private abbrev e6189 : Expr := (Expr.app e6188 e655)
private abbrev e6190 : Expr := (Expr.app e6185 e655)
private abbrev e6191 : Expr := (Expr.proj 7 0 e6190)
private abbrev e6192 : Expr := (Expr.app e6191 e4974)
private abbrev e6193 : Expr := (Expr.app e5481 e581)
private abbrev e6194 : Expr := (Expr.app e6193 e4967)
private abbrev e6195 : Expr := (Expr.app e6194 e655)
private abbrev e6196 : Expr := (Expr.app e581 e5)
private abbrev e6197 : Expr := (Expr.app e5451 e6196)
private abbrev e6198 : Expr := (Expr.app e6197 e585)
private abbrev e6199 : Expr := (Expr.lam e1 e6198)
private abbrev e6200 : Expr := (Expr.app e5450 e6199)
private abbrev e6201 : Expr := (Expr.app e581 e339)
private abbrev e6202 : Expr := (Expr.app e5458 e6201)
private abbrev e6203 : Expr := (Expr.app e6202 e5460)
private abbrev e6204 : Expr := (Expr.app e6203 e5463)
private abbrev e6205 : Expr := (Expr.app e6204 e5462)
private abbrev e6206 : Expr := (Expr.app e6200 e6205)
private abbrev e6207 : Expr := (Expr.app e581 e40)
private abbrev e6208 : Expr := (Expr.app e5458 e6207)
private abbrev e6209 : Expr := (Expr.app e5451 e6175)
private abbrev e6210 : Expr := (Expr.app e6209 e628)
private abbrev e6211 : Expr := (Expr.app e6208 e6210)
private abbrev e6212 : Expr := (Expr.app e6211 e415)
private abbrev e6213 : Expr := (Expr.app e6212 e5)
private abbrev e6214 : Expr := (Expr.lam e6198 e6213)
private abbrev e6215 : Expr := (Expr.lam e1 e6214)
private abbrev e6216 : Expr := (Expr.app e6206 e6215)
private abbrev e6217 : Expr := (Expr.app e6216 e7)
private abbrev e6218 : Expr := (Expr.lam e6177 e6217)
private abbrev e6219 : Expr := (Expr.lam e1 e6218)
private abbrev e6220 : Expr := (Expr.app e6219 e4967)
private abbrev e6221 : Expr := (Expr.app e6216 e4967)
private abbrev e6222 : Expr := (Expr.lam e6177 e6221)
private abbrev e6223 : Expr := (Expr.app e6222 e655)
private abbrev e6224 : Expr := (Expr.app e655 e339)
private abbrev e6225 : Expr := (Expr.app e6224 e5462)
private abbrev e6226 : Expr := (Expr.app e6203 e6225)
private abbrev e6227 : Expr := (Expr.app e6226 e5462)
private abbrev e6228 : Expr := (Expr.app e6200 e6227)
private abbrev e6229 : Expr := (Expr.app e655 e40)
private abbrev e6230 : Expr := (Expr.app e6229 e5)
private abbrev e6231 : Expr := (Expr.app e6211 e6230)
private abbrev e6232 : Expr := (Expr.app e6231 e5)
private abbrev e6233 : Expr := (Expr.lam e6198 e6232)
private abbrev e6234 : Expr := (Expr.lam e1 e6233)
private abbrev e6235 : Expr := (Expr.app e6228 e6234)
private abbrev e6236 : Expr := (Expr.app e6235 e4967)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e6237 : Expr := (Expr.app e5559 e6199)
private abbrev e6238 : Expr := (Expr.app e6237 e6227)
private abbrev e6239 : Expr := (Expr.app e6238 e6234)
private abbrev e6240 : Expr := (Expr.app e6239 e4964)
private abbrev e6241 : Expr := (Expr.app e6199 e339)
private abbrev e6242 : Expr := (Expr.app e6199 e5)
private abbrev e6243 : Expr := (Expr.app e6199 e40)
private abbrev e6244 : Expr := (Expr.pi e6242 e6243)
private abbrev e6245 : Expr := (Expr.pi e1 e6244)
private abbrev e6246 : Expr := (Expr.app e6200 e8)
private abbrev e6247 : Expr := (Expr.app e6246 e7)
private abbrev e6248 : Expr := (Expr.app e6247 e5)
private abbrev e6249 : Expr := (Expr.app e771 e6248)
private abbrev e6250 : Expr := (Expr.lam e1 e6249)
private abbrev e6251 : Expr := (Expr.lam e6245 e6250)
private abbrev e6252 : Expr := (Expr.lam e6241 e6251)
private abbrev e6253 : Expr := (Expr.app e6252 e6227)
private abbrev e6254 : Expr := (Expr.app e6228 e7)
private abbrev e6255 : Expr := (Expr.app e6254 e5)
private abbrev e6256 : Expr := (Expr.app e771 e6255)
private abbrev e6257 : Expr := (Expr.lam e1 e6256)
private abbrev e6258 : Expr := (Expr.lam e6245 e6257)
private abbrev e6259 : Expr := (Expr.app e6258 e6234)
private abbrev e6260 : Expr := (Expr.app e6234 e5)
private abbrev e6261 : Expr := (Expr.app e6235 e5)
private abbrev e6262 : Expr := (Expr.app e6260 e6261)
private abbrev e6263 : Expr := (Expr.lam e1 e6262)
private abbrev e6264 : Expr := (Expr.app e6263 e4964)
private abbrev e6265 : Expr := (Expr.app e6234 e4964)
private abbrev e6266 : Expr := (Expr.app e6235 e4964)
private abbrev e6267 : Expr := (Expr.app e6265 e6266)
private abbrev e6268 : Expr := (Expr.app e581 e4964)
private abbrev e6269 : Expr := (Expr.app e5451 e6268)
private abbrev e6270 : Expr := (Expr.app e584 e4964)
private abbrev e6271 : Expr := (Expr.app e6269 e6270)
private abbrev e6272 : Expr := (Expr.app e581 e4967)
private abbrev e6273 : Expr := (Expr.app e5458 e6272)
private abbrev e6274 : Expr := (Expr.app e6273 e6271)
private abbrev e6275 : Expr := (Expr.app e655 e4967)
private abbrev e6276 : Expr := (Expr.app e6275 e5)
private abbrev e6277 : Expr := (Expr.app e6274 e6276)
private abbrev e6278 : Expr := (Expr.app e6277 e5)
private abbrev e6279 : Expr := (Expr.lam e6271 e6278)
private abbrev e6280 : Expr := (Expr.app e6279 e6266)
private abbrev e6281 : Expr := (Expr.app e6275 e6266)
private abbrev e6282 : Expr := (Expr.app e6274 e6281)
private abbrev e6283 : Expr := (Expr.app e6282 e6266)
private abbrev e6284 : Expr := (Expr.app e6281 e4974)
private abbrev e6285 : Expr := (Expr.app e654 e4967)
private abbrev e6286 : Expr := (Expr.app e6285 e6266)
private abbrev e6287 : Expr := (Expr.app e6286 e4974)
private abbrev e6288 : Expr := (Expr.app e584 e4967)
private abbrev e6289 : Expr := (Expr.app e632 e4967)
private abbrev e6290 : Expr := (Expr.app e6289 e5)
private abbrev e6291 : Expr := (Expr.app e6290 e638)
private abbrev e6292 : Expr := (Expr.app e6291 e643)
private abbrev e6293 : Expr := (Expr.app e6292 e649)
private abbrev e6294 : Expr := (Expr.app e6293 e7)
private abbrev e6295 : Expr := (Expr.lam e1 e6294)
private abbrev e6296 : Expr := (Expr.lam e6288 e6295)
private abbrev e6297 : Expr := (Expr.app e6296 e6266)
private abbrev e6298 : Expr := (Expr.app e6293 e6266)
private abbrev e6299 : Expr := (Expr.lam e1 e6298)
private abbrev e6300 : Expr := (Expr.app e6299 e4974)
private abbrev e6301 : Expr := (Expr.app e6289 e4974)
private abbrev e6302 : Expr := (Expr.app e6301 e638)
private abbrev e6303 : Expr := (Expr.app e6302 e643)
private abbrev e6304 : Expr := (Expr.app e6303 e649)
private abbrev e6305 : Expr := (Expr.app e6304 e6266)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e6306 : Expr := (Expr.app e1971 e606)
private abbrev e6307 : Expr := (Expr.app e6306 e50)
private abbrev e6308 : Expr := (Expr.app e6307 e609)
private abbrev e6309 : Expr := (Expr.app e1971 e613)
private abbrev e6310 : Expr := (Expr.app e6309 e50)
private abbrev e6311 : Expr := (Expr.app e6310 e341)
private abbrev e6312 : Expr := (Expr.app e6311 e617)
private abbrev e6313 : Expr := (Expr.lam e1 e6312)
private abbrev e6314 : Expr := (Expr.app e6308 e6313)
private abbrev e6315 : Expr := (Expr.lam e597 e6314)
private abbrev e6316 : Expr := (Expr.lam e593 e6315)
private abbrev e6317 : Expr := (Expr.lam e590 e6316)
private abbrev e6318 : Expr := (Expr.lam e1 e6317)
private abbrev e6319 : Expr := (Expr.lam e1 e6318)
private abbrev e6320 : Expr := (Expr.lam e5627 e6319)
private abbrev e6321 : Expr := (Expr.app e6320 e631)
private abbrev e6322 : Expr := (Expr.app e6321 e4967)
private abbrev e6323 : Expr := (Expr.app e6322 e4974)
private abbrev e6324 : Expr := (Expr.app e6323 e638)
private abbrev e6325 : Expr := (Expr.app e6324 e643)
private abbrev e6326 : Expr := (Expr.app e6325 e649)
private abbrev e6327 : Expr := (Expr.app e6326 e6266)
private abbrev e6328 : Expr := (Expr.app e631 e339)
private abbrev e6329 : Expr := (Expr.app e6328 e5)
private abbrev e6330 : Expr := (Expr.pi e1 e6329)
private abbrev e6331 : Expr := (Expr.app e631 e445)
private abbrev e6332 : Expr := (Expr.app e6331 e339)
private abbrev e6333 : Expr := (Expr.pi e1 e6332)
private abbrev e6334 : Expr := (Expr.app e631 e40)
private abbrev e6335 : Expr := (Expr.app e6334 e445)
private abbrev e6336 : Expr := (Expr.pi e1 e6335)
private abbrev e6337 : Expr := (Expr.pi e1 e6336)
private abbrev e6338 : Expr := (Expr.app e631 e5)
private abbrev e6339 : Expr := (Expr.app e6338 e50)
private abbrev e6340 : Expr := (Expr.lam e1 e6339)
private abbrev e6341 : Expr := (Expr.app e1971 e6340)
private abbrev e6342 : Expr := (Expr.app e6341 e50)
private abbrev e6343 : Expr := (Expr.app e6342 e609)
private abbrev e6344 : Expr := (Expr.app e6334 e5)
private abbrev e6345 : Expr := (Expr.lam e1 e6344)
private abbrev e6346 : Expr := (Expr.app e1971 e6345)
private abbrev e6347 : Expr := (Expr.app e6346 e50)
private abbrev e6348 : Expr := (Expr.app e6347 e341)
private abbrev e6349 : Expr := (Expr.app e6348 e617)
private abbrev e6350 : Expr := (Expr.lam e1 e6349)
private abbrev e6351 : Expr := (Expr.app e6343 e6350)
private abbrev e6352 : Expr := (Expr.lam e6337 e6351)
private abbrev e6353 : Expr := (Expr.lam e6333 e6352)
private abbrev e6354 : Expr := (Expr.lam e6330 e6353)
private abbrev e6355 : Expr := (Expr.lam e1 e6354)
private abbrev e6356 : Expr := (Expr.lam e1 e6355)
private abbrev e6357 : Expr := (Expr.app e6356 e4967)
private abbrev e6358 : Expr := (Expr.app e6341 e4967)
private abbrev e6359 : Expr := (Expr.app e6358 e609)
private abbrev e6360 : Expr := (Expr.app e6359 e6350)
private abbrev e6361 : Expr := (Expr.lam e6337 e6360)
private abbrev e6362 : Expr := (Expr.lam e6333 e6361)
private abbrev e6363 : Expr := (Expr.lam e6330 e6362)
private abbrev e6364 : Expr := (Expr.lam e1 e6363)
private abbrev e6365 : Expr := (Expr.app e6364 e4974)
private abbrev e6366 : Expr := (Expr.app e6338 e4974)
private abbrev e6367 : Expr := (Expr.lam e1 e6366)
private abbrev e6368 : Expr := (Expr.app e1971 e6367)
private abbrev e6369 : Expr := (Expr.app e6368 e4967)
private abbrev e6370 : Expr := (Expr.app e8 e4974)
private abbrev e6371 : Expr := (Expr.app e6369 e6370)
private abbrev e6372 : Expr := (Expr.app e6346 e4974)
private abbrev e6373 : Expr := (Expr.app e6372 e341)
private abbrev e6374 : Expr := (Expr.app e6373 e617)
private abbrev e6375 : Expr := (Expr.lam e1 e6374)
private abbrev e6376 : Expr := (Expr.app e6371 e6375)
private abbrev e6377 : Expr := (Expr.lam e6337 e6376)
private abbrev e6378 : Expr := (Expr.lam e6333 e6377)
private abbrev e6379 : Expr := (Expr.lam e6330 e6378)
private abbrev e6380 : Expr := (Expr.app e6379 e638)
private abbrev e6381 : Expr := (Expr.app e638 e4974)
private abbrev e6382 : Expr := (Expr.app e6369 e6381)
private abbrev e6383 : Expr := (Expr.app e6382 e6375)
private abbrev e6384 : Expr := (Expr.lam e6337 e6383)
private abbrev e6385 : Expr := (Expr.lam e6333 e6384)
private abbrev e6386 : Expr := (Expr.app e6385 e643)
private abbrev e6387 : Expr := (Expr.app e643 e5)
private abbrev e6388 : Expr := (Expr.app e6372 e6387)
private abbrev e6389 : Expr := (Expr.app e6388 e617)
private abbrev e6390 : Expr := (Expr.lam e1 e6389)
private abbrev e6391 : Expr := (Expr.app e6382 e6390)
private abbrev e6392 : Expr := (Expr.lam e6337 e6391)
private abbrev e6393 : Expr := (Expr.app e6392 e649)
private abbrev e6394 : Expr := (Expr.app e649 e7)
private abbrev e6395 : Expr := (Expr.app e6394 e5)
private abbrev e6396 : Expr := (Expr.lam e1 e6395)
private abbrev e6397 : Expr := (Expr.app e6388 e6396)
private abbrev e6398 : Expr := (Expr.lam e1 e6397)
private abbrev e6399 : Expr := (Expr.app e6382 e6398)
private abbrev e6400 : Expr := (Expr.app e6399 e6266)
private abbrev e6401 : Expr := (Expr.app e5698 e6367)
private abbrev e6402 : Expr := (Expr.app e6401 e4967)
private abbrev e6403 : Expr := (Expr.app e6402 e6381)
private abbrev e6404 : Expr := (Expr.app e6403 e6398)
private abbrev e6405 : Expr := (Expr.app e6404 e6266)
private abbrev e6406 : Expr := (Expr.app e6367 e339)
private abbrev e6407 : Expr := (Expr.app e6367 e445)
private abbrev e6408 : Expr := (Expr.pi e1 e6407)
private abbrev e6409 : Expr := (Expr.app e5450 e6367)
private abbrev e6410 : Expr := (Expr.app e6409 e7)
private abbrev e6411 : Expr := (Expr.app e6367 e5)
private abbrev e6412 : Expr := (Expr.lam e6411 e90)
private abbrev e6413 : Expr := (Expr.lam e1 e6412)
private abbrev e6414 : Expr := (Expr.app e6410 e6413)
private abbrev e6415 : Expr := (Expr.app e6414 e8)
private abbrev e6416 : Expr := (Expr.lam e6408 e6415)
private abbrev e6417 : Expr := (Expr.lam e6406 e6416)
private abbrev e6418 : Expr := (Expr.lam e1 e6417)
private abbrev e6419 : Expr := (Expr.app e6418 e4967)
private abbrev e6420 : Expr := (Expr.app e6414 e4967)
private abbrev e6421 : Expr := (Expr.lam e6408 e6420)
private abbrev e6422 : Expr := (Expr.lam e6406 e6421)
private abbrev e6423 : Expr := (Expr.app e6422 e6381)
private abbrev e6424 : Expr := (Expr.app e6409 e6381)
private abbrev e6425 : Expr := (Expr.app e6424 e6413)
private abbrev e6426 : Expr := (Expr.app e6425 e4967)
private abbrev e6427 : Expr := (Expr.lam e6408 e6426)
private abbrev e6428 : Expr := (Expr.app e6427 e6398)
private abbrev e6429 : Expr := (Expr.app e6398 e7)
private abbrev e6430 : Expr := (Expr.lam e6411 e6429)
private abbrev e6431 : Expr := (Expr.lam e1 e6430)
private abbrev e6432 : Expr := (Expr.app e6424 e6431)
private abbrev e6433 : Expr := (Expr.app e6432 e4967)
private abbrev e6434 : Expr := (Expr.app e5559 e6367)
private abbrev e6435 : Expr := (Expr.app e6434 e6381)
private abbrev e6436 : Expr := (Expr.app e6435 e6431)
private abbrev e6437 : Expr := (Expr.app e6436 e4964)
private abbrev e6438 : Expr := (Expr.app e6367 e40)
private abbrev e6439 : Expr := (Expr.pi e6411 e6438)
private abbrev e6440 : Expr := (Expr.pi e1 e6439)
private abbrev e6441 : Expr := (Expr.app e6409 e8)
private abbrev e6442 : Expr := (Expr.app e6441 e7)
private abbrev e6443 : Expr := (Expr.app e6442 e5)
private abbrev e6444 : Expr := (Expr.app e771 e6443)
private abbrev e6445 : Expr := (Expr.lam e1 e6444)
private abbrev e6446 : Expr := (Expr.lam e6440 e6445)
private abbrev e6447 : Expr := (Expr.lam e6406 e6446)
private abbrev e6448 : Expr := (Expr.app e6447 e6381)
private abbrev e6449 : Expr := (Expr.app e6424 e7)
private abbrev e6450 : Expr := (Expr.app e6449 e5)
private abbrev e6451 : Expr := (Expr.app e771 e6450)
private abbrev e6452 : Expr := (Expr.lam e1 e6451)
private abbrev e6453 : Expr := (Expr.lam e6440 e6452)
private abbrev e6454 : Expr := (Expr.app e6453 e6431)
private abbrev e6455 : Expr := (Expr.app e6431 e5)
private abbrev e6456 : Expr := (Expr.app e6432 e5)
private abbrev e6457 : Expr := (Expr.app e6455 e6456)
private abbrev e6458 : Expr := (Expr.lam e1 e6457)
private abbrev e6459 : Expr := (Expr.app e6458 e4964)
private abbrev e6460 : Expr := (Expr.app e6431 e4964)
private abbrev e6461 : Expr := (Expr.app e6432 e4964)
private abbrev e6462 : Expr := (Expr.app e6460 e6461)
private abbrev e6463 : Expr := (Expr.app e6367 e4964)
private abbrev e6464 : Expr := (Expr.app e6398 e4964)
private abbrev e6465 : Expr := (Expr.lam e6463 e6464)
private abbrev e6466 : Expr := (Expr.app e6465 e6461)
private abbrev e6467 : Expr := (Expr.app e631 e4967)
private abbrev e6468 : Expr := (Expr.app e6467 e5)
private abbrev e6469 : Expr := (Expr.lam e1 e6468)
private abbrev e6470 : Expr := (Expr.app e1971 e6469)
private abbrev e6471 : Expr := (Expr.app e6470 e4974)
private abbrev e6472 : Expr := (Expr.app e643 e4964)
private abbrev e6473 : Expr := (Expr.app e6471 e6472)
private abbrev e6474 : Expr := (Expr.app e649 e4964)
private abbrev e6475 : Expr := (Expr.app e6474 e5)
private abbrev e6476 : Expr := (Expr.lam e1 e6475)
private abbrev e6477 : Expr := (Expr.app e6473 e6476)
private abbrev e6478 : Expr := (Expr.app e6477 e6266)
private abbrev e6479 : Expr := (Expr.app e5698 e6469)
private abbrev e6480 : Expr := (Expr.app e6479 e4974)
private abbrev e6481 : Expr := (Expr.app e6480 e6472)
private abbrev e6482 : Expr := (Expr.app e6481 e6476)
private abbrev e6483 : Expr := (Expr.app e6482 e6266)
private abbrev e6484 : Expr := (Expr.app e6469 e339)
private abbrev e6485 : Expr := (Expr.app e6469 e445)
private abbrev e6486 : Expr := (Expr.pi e1 e6485)
private abbrev e6487 : Expr := (Expr.app e5450 e6469)
private abbrev e6488 : Expr := (Expr.app e6487 e7)
private abbrev e6489 : Expr := (Expr.app e6469 e5)
private abbrev e6490 : Expr := (Expr.lam e6489 e90)
private abbrev e6491 : Expr := (Expr.lam e1 e6490)
private abbrev e6492 : Expr := (Expr.app e6488 e6491)
private abbrev e6493 : Expr := (Expr.app e6492 e8)
private abbrev e6494 : Expr := (Expr.lam e6486 e6493)
private abbrev e6495 : Expr := (Expr.lam e6484 e6494)
private abbrev e6496 : Expr := (Expr.lam e1 e6495)
private abbrev e6497 : Expr := (Expr.app e6496 e4974)
private abbrev e6498 : Expr := (Expr.app e6492 e4974)
private abbrev e6499 : Expr := (Expr.lam e6486 e6498)
private abbrev e6500 : Expr := (Expr.lam e6484 e6499)
private abbrev e6501 : Expr := (Expr.app e6500 e6472)
private abbrev e6502 : Expr := (Expr.app e6487 e6472)
private abbrev e6503 : Expr := (Expr.app e6502 e6491)
private abbrev e6504 : Expr := (Expr.app e6503 e4974)
private abbrev e6505 : Expr := (Expr.lam e6486 e6504)
private abbrev e6506 : Expr := (Expr.app e6505 e6476)
private abbrev e6507 : Expr := (Expr.app e6476 e7)
private abbrev e6508 : Expr := (Expr.lam e6489 e6507)
private abbrev e6509 : Expr := (Expr.lam e1 e6508)
private abbrev e6510 : Expr := (Expr.app e6502 e6509)
private abbrev e6511 : Expr := (Expr.app e6510 e4974)
private abbrev e6512 : Expr := (Expr.app e5559 e6469)
private abbrev e6513 : Expr := (Expr.app e6512 e6472)
private abbrev e6514 : Expr := (Expr.app e6513 e6509)
private abbrev e6515 : Expr := (Expr.app e6514 e4972)
private abbrev e6516 : Expr := (Expr.app e6469 e40)
private abbrev e6517 : Expr := (Expr.pi e6489 e6516)
private abbrev e6518 : Expr := (Expr.pi e1 e6517)
private abbrev e6519 : Expr := (Expr.app e6487 e8)
private abbrev e6520 : Expr := (Expr.app e6519 e7)
private abbrev e6521 : Expr := (Expr.app e6520 e5)
private abbrev e6522 : Expr := (Expr.app e771 e6521)
private abbrev e6523 : Expr := (Expr.lam e1 e6522)
private abbrev e6524 : Expr := (Expr.lam e6518 e6523)
private abbrev e6525 : Expr := (Expr.lam e6484 e6524)
private abbrev e6526 : Expr := (Expr.app e6525 e6472)
private abbrev e6527 : Expr := (Expr.app e6502 e7)
private abbrev e6528 : Expr := (Expr.app e6527 e5)
private abbrev e6529 : Expr := (Expr.app e771 e6528)
private abbrev e6530 : Expr := (Expr.lam e1 e6529)
private abbrev e6531 : Expr := (Expr.lam e6518 e6530)
private abbrev e6532 : Expr := (Expr.app e6531 e6509)
private abbrev e6533 : Expr := (Expr.app e6509 e5)
private abbrev e6534 : Expr := (Expr.app e6510 e5)
private abbrev e6535 : Expr := (Expr.app e6533 e6534)
private abbrev e6536 : Expr := (Expr.lam e1 e6535)
private abbrev e6537 : Expr := (Expr.app e6536 e4972)
private abbrev e6538 : Expr := (Expr.app e6509 e4972)
private abbrev e6539 : Expr := (Expr.app e6510 e4972)
private abbrev e6540 : Expr := (Expr.app e6538 e6539)
private abbrev e6541 : Expr := (Expr.app e6469 e4972)
private abbrev e6542 : Expr := (Expr.app e6476 e4972)
private abbrev e6543 : Expr := (Expr.lam e6541 e6542)
private abbrev e6544 : Expr := (Expr.app e6543 e6539)
private abbrev e6545 : Expr := (Expr.app e6474 e4972)
private abbrev e6546 : Expr := (Expr.lam e6288 e646)
private abbrev e6547 : Expr := (Expr.lam e1 e6546)
private abbrev e6548 : Expr := (Expr.app e6547 e4972)
private abbrev e5766 : Expr := (Expr.app e503 e4972)
private abbrev e6549 : Expr := (Expr.lam e6288 e5766)
private abbrev e6550 : Expr := (Expr.app e6549 e6266)
private abbrev e6551 : Expr := (Expr.proj 7 0 e6266)
private abbrev e6552 : Expr := (Expr.app e6551 e4972)
private abbrev e6555 : Expr := (Expr.app e582 e4964)
private abbrev e6556 : Expr := (Expr.app e6555 e655)
private abbrev e6557 : Expr := (Expr.app e6556 e5)
private abbrev e6558 : Expr := (Expr.lam e1 e6557)
private abbrev e6553 : Expr := (Expr.app e659 e4964)
private abbrev e6559 : Expr := (Expr.app e6558 e4972)
private abbrev e6554 : Expr := (Expr.app e6553 e4972)
private abbrev e6560 : Expr := (Expr.app e6556 e4972)
private abbrev e6561 : Expr := (Expr.app e6171 e4964)
private abbrev e6562 : Expr := (Expr.app e6561 e655)
private abbrev e6563 : Expr := (Expr.app e6562 e4972)
private abbrev e6564 : Expr := (Expr.app e6183 e4964)
private abbrev e6565 : Expr := (Expr.app e6178 e4964)
private abbrev e6566 : Expr := (Expr.app e6565 e5)
private abbrev e6567 : Expr := (Expr.proj 7 0 e6566)
private abbrev e6568 : Expr := (Expr.lam e6177 e6567)
private abbrev e6569 : Expr := (Expr.app e6568 e655)
private abbrev e6570 : Expr := (Expr.app e6565 e655)
private abbrev e6571 : Expr := (Expr.proj 7 0 e6570)
private abbrev e6572 : Expr := (Expr.app e6571 e4972)
private abbrev e6573 : Expr := (Expr.app e6193 e4964)
private abbrev e6574 : Expr := (Expr.app e6573 e655)
private abbrev e6575 : Expr := (Expr.app e6219 e4964)
private abbrev e6576 : Expr := (Expr.app e6216 e4964)
private abbrev e6577 : Expr := (Expr.lam e6177 e6576)
private abbrev e6578 : Expr := (Expr.app e6577 e655)
private abbrev e6076 : Expr := (Expr.app e6075 e6069)
private abbrev e6077 : Expr := (Expr.app e6064 e6076)
private abbrev e6579 : Expr := (Expr.pi e6054 e4975)
private abbrev e6070 : Expr := (Expr.app e5766 e6069)
private abbrev e6071 : Expr := (Expr.app e6064 e6070)
private abbrev e6072 : Expr := (Expr.lam e6054 e6071)
private abbrev e6580 : Expr := (Expr.pi e6063 e6579)
private abbrev e6065 : Expr := (Expr.app e5766 e7)
private abbrev e6066 : Expr := (Expr.app e6064 e6065)
private abbrev e6067 : Expr := (Expr.lam e6054 e6066)
private abbrev e6068 : Expr := (Expr.lam e6063 e6067)
private abbrev e6051 : Expr := (Expr.app e6050 e445)
private abbrev e6052 : Expr := (Expr.app e578 e6051)
private abbrev e6053 : Expr := (Expr.app e6052 e636)
private abbrev e5005 : Expr := (Expr.app e4968 e38)
private abbrev e6581 : Expr := (Expr.pi e6054 e5005)
private abbrev e6582 : Expr := (Expr.pi e6053 e6581)
private abbrev e6583 : Expr := (Expr.pi e1 e6582)
private abbrev e6056 : Expr := (Expr.app e6055 e8)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e737 : Expr := (Expr.app e504 e7)
private abbrev e6057 : Expr := (Expr.app e6056 e737)
private abbrev e6058 : Expr := (Expr.lam e6054 e6057)
private abbrev e6059 : Expr := (Expr.lam e6053 e6058)
private abbrev e6060 : Expr := (Expr.lam e1 e6059)
private abbrev e733 : Expr := (Expr.app e669 e38)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e6584 : Expr := (Expr.app e33 e173)
private abbrev e6585 : Expr := (Expr.app e6584 e38)
private abbrev e6586 : Expr := (Expr.pi e733 e6585)
private abbrev e6587 : Expr := (Expr.pi e699 e6586)
private abbrev e6588 : Expr := (Expr.pi e1 e6587)
private abbrev e6589 : Expr := (Expr.pi e1 e6588)
private abbrev e735 : Expr := (Expr.app e734 e45)
private abbrev e736 : Expr := (Expr.app e735 e8)
private abbrev e738 : Expr := (Expr.app e736 e737)
private abbrev e739 : Expr := (Expr.lam e733 e738)
private abbrev e740 : Expr := (Expr.lam e699 e739)
private abbrev e741 : Expr := (Expr.lam e1 e740)
private abbrev e742 : Expr := (Expr.lam e1 e741)
private abbrev e6599 : Expr := (Expr.app e6050 e5)
private abbrev e6600 : Expr := (Expr.app e578 e6599)
private abbrev e6601 : Expr := (Expr.app e6600 e636)
private abbrev e6602 : Expr := (Expr.app e4968 e8)
private abbrev e6603 : Expr := (Expr.pi e6054 e6602)
private abbrev e6604 : Expr := (Expr.lam e6601 e6603)
private abbrev e6605 : Expr := (Expr.lam e1 e6604)
private abbrev e6590 : Expr := (Expr.app e718 e4967)
private abbrev e6606 : Expr := (Expr.app e6605 e4974)
private abbrev e6595 : Expr := (Expr.app e6590 e4974)
private abbrev e6607 : Expr := (Expr.lam e6063 e6579)
private abbrev e6608 : Expr := (Expr.app e6607 e6069)
private abbrev e6598 : Expr := (Expr.app e6595 e6069)
private abbrev e6596 : Expr := (Expr.app e6595 e5)
private abbrev e6597 : Expr := (Expr.pi e6063 e6596)
private abbrev e6591 : Expr := (Expr.app e6590 e40)
private abbrev e6592 : Expr := (Expr.app e6591 e5)
private abbrev e6593 : Expr := (Expr.pi e6053 e6592)
private abbrev e6594 : Expr := (Expr.pi e1 e6593)
private abbrev e5978 : Expr := (Expr.app e5977 e742)
private abbrev e6609 : Expr := (Expr.app e5983 e5965)
private abbrev e6610 : Expr := (Expr.app e4965 e5965)
private abbrev e6611 : Expr := (Expr.pi e5936 e6610)
private abbrev e6612 : Expr := (Expr.lam e5968 e6611)
private abbrev e6613 : Expr := (Expr.app e6612 e5975)
private abbrev e5979 : Expr := (Expr.app e5978 e5952)
private abbrev e6614 : Expr := (Expr.pi e5968 e6610)
private abbrev e5970 : Expr := (Expr.app e5969 e5)
private abbrev e5971 : Expr := (Expr.app e5970 e731)
private abbrev e5972 : Expr := (Expr.app e5971 e742)
private abbrev e5973 : Expr := (Expr.app e5972 e5952)
private abbrev e5974 : Expr := (Expr.lam e5968 e5973)
private abbrev e5954 : Expr := (Expr.app e5953 e7)
private abbrev e5955 : Expr := (Expr.app e5954 e5)
private abbrev e5956 : Expr := (Expr.app e5955 e731)
private abbrev e5957 : Expr := (Expr.app e5956 e742)
private abbrev e5962 : Expr := (Expr.app e5957 e5952)
private abbrev e5963 : Expr := (Expr.lam e5940 e5962)
private abbrev e5964 : Expr := (Expr.lam e1 e5963)
private abbrev e5958 : Expr := (Expr.app e5957 e8)
private abbrev e5959 : Expr := (Expr.lam e5940 e5958)
private abbrev e5960 : Expr := (Expr.lam e1 e5959)
private abbrev e5961 : Expr := (Expr.lam e5936 e5960)
private abbrev e720 : Expr := (Expr.app e719 e45)
private abbrev e721 : Expr := (Expr.app e720 e7)
private abbrev e722 : Expr := (Expr.app e721 e5)
private abbrev e732 : Expr := (Expr.app e722 e731)
private abbrev e743 : Expr := (Expr.app e732 e742)
private abbrev e744 : Expr := (Expr.app e743 e8)
private abbrev e745 : Expr := (Expr.lam e674 e744)
private abbrev e746 : Expr := (Expr.lam e1 e745)
private abbrev e747 : Expr := (Expr.lam e670 e746)
private abbrev e748 : Expr := (Expr.lam e1 e747)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 958 0 e44 0
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c26 : G.1.constType 14 1 e376 0
  c27 : G.1.constType 10 1 e338 0
  c32 : G.1.constType 13 1 e382 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c43 : G.1.constType 170 1 e575 0
  c44 : G.1.constType 15 0 e0 0
  c45 : G.1.constType 21 0 e580 0
  c46 : G.1.constType 20 0 e587 0
  c47 : G.1.constType 19 1 e603 0
  c48 : G.1.constType 17 0 e577 0
  c50 : G.1.constType 969 0 e711 0
  c51 : G.1.constType 945 0 e726 0
  v26 : G.1.constValue 14 e432 0
  v27 : G.1.constValue 10 e368 0
  v32 : G.1.constValue 13 e424 0
  v37 : G.1.constValue 11 e474 0
  v45 : G.1.constValue 21 e659 0
  v46 : G.1.constValue 20 e654 0
  v47 : G.1.constValue 19 e626 0
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain27 : G.1.natOpClass 10 = 0
  elim27 : G.1.eliminator 10 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  plain46 : G.1.natOpClass 20 = 0
  elim46 : G.1.eliminator 20 = false
  plain47 : G.1.natOpClass 19 = 0
  elim47 : G.1.eliminator 19 = false
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 2 = 15
  class28 : G.1.natOpClass 3 = 0
  class32 : G.1.natOpClass 13 = 0
  class43 : G.1.natOpClass 170 = 0
  class45 : G.1.natOpClass 21 = 9
  recKind28 : G.1.kind 3 = .recursorSlot
  recPrivate28 : G.1.slotPrivate 3 = false
  recData28 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false
  notCtor3988 : G.1.kind 13 ≠ .ctorSlot
  notCtor3991 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4965 e4972 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h2445 (s : Reads G) : Core.Check G.1 G.2 e574 e5945 :=
  baseFull (.check_const 10 1 0 [Level.zero] e338 e5945 rfl s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e577 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h2475 (s : Reads G) : Core.Check G.1 G.2 e578 e4145 :=
  baseFull (.check_app e576 e577 e5950 e0 e22 e0 e4145 (h2467 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5947 e1808 :=
  baseFull (.check_app e578 e5946 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h2487 (s : Reads G) : Core.Check G.1 G.2 e5948 e9 :=
  baseFull (.check_app e5947 e636 e1808 e577 e9 e577 e9 (h2483 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2489 (s : Reads G) : Core.Check G.1 G.2 e5949 e9 :=
  baseFull (.check_pi e5948 e4973 e4973 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5951] rfl e4973 0 (by decide)) (h2487 s) (.inl rfl) (h61 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2490 (s : Reads G) : Core.Check G.1 G.2 e5943 e9 :=
  baseFull (.check_pi e1 e5942 e5949 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e5942 0 (by decide)) (h1 s) (.inl rfl) (h2489 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2492 (s : Reads G) : Core.Check G.1 G.2 e668 e28 :=
  baseFull (.check_lam e1 e667 e5943 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e667 0 (by decide)) (h1 s) (.inl rfl) (h2490 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2494 (s : Reads G) : Core.Check G.1 G.2 e669 e5415 :=
  baseFull (.check_app e574 e668 e5945 e28 e5415 e28 e5415 (h2445 s) (.inl rfl) (h2492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e668] rfl e5415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2496 (s : Reads G) : Core.Check G.1 G.2 e5936 e0 :=
  baseFull (.check_app e669 e4964 e5415 e1 e0 e1 e0 (h2494 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2498 (s : Reads G) : Core.Check G.1 G.2 e5944 e9 :=
  baseFull (.check_pi e5936 e5943 e5943 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5952] rfl e5943 0 (by decide)) (h2496 s) (.inl rfl) (h2490 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2499 (s : Reads G) : Core.Check G.1 G.2 e679 e9 :=
  baseFull (.check_pi e1 e678 e5944 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e678 0 (by decide)) (h1 s) (.inl rfl) (h2498 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2542 (s : Reads G) : Core.Check G.1 G.2 e5966 e577 :=
  baseFull (.check_app e5937 e5965 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2544 (s : Reads G) : Core.Check G.1 G.2 e5967 e1808 :=
  baseFull (.check_app e578 e5966 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2542 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5966] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2545 (s : Reads G) : Core.Check G.1 G.2 e5968 e9 :=
  baseFull (.check_app e5967 e636 e1808 e577 e9 e577 e9 (h2544 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2557 (s : Reads G) : Core.Check G.1 G.2 e712 e711 :=
  baseFull (.check_const 969 0 0 [] e711 e711 rfl s.c50 (by lv) ⟨by decide, by decide⟩)

private theorem h2571 (s : Reads G) : Core.Check G.1 G.2 e5984 e9 :=
  baseFull (.check_pi e5936 e4973 e4973 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5986] rfl e4973 0 (by decide)) (h2496 s) (.inl rfl) (h61 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2573 (s : Reads G) : Core.Check G.1 G.2 e5985 e5987 :=
  baseFull (.check_lam e5948 e5984 e5984 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e5951] rfl e5984 0 (by decide)) (h2487 s) (.inl rfl) (h2571 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2581 (s : Reads G) : Core.Check G.1 G.2 e5983 e5989 :=
  baseFull (.check_lam e1 e5982 e5985 e5987 e5988 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e5982 0 (by decide)) (h1 s) (.inl rfl) (h2573 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2592 (s : Reads G) : Core.Check G.1 G.2 e718 e682 :=
  baseFull (.check_lam e1 e717 e5983 e5989 e681 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e717 0 (by decide)) (h1 s) (.inl rfl) (h2581 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2632 (s : Reads G) : Core.Check G.1 G.2 e719 e6008 :=
  baseFull (.check_app e712 e718 e711 e682 e710 e682 e6008 (h2557 s) (.inl rfl) (h2592 s) (fun h => (h rfl).elim) (by exact plugCorrect [e718] rfl e710 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2645 (s : Reads G) : Core.Check G.1 G.2 e5953 e6015 :=
  baseFull (.check_app e719 e4964 e6008 e1 e6007 e1 e6015 (h2632 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e6007 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2656 (s : Reads G) : Core.Check G.1 G.2 e5969 e6020 :=
  baseFull (.check_app e5953 e5965 e6015 e1 e6014 e1 e6020 (h2645 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e6014 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2657 (s : Reads G) : Core.Check G.1 G.2 e5975 e5968 :=
  baseFull (.check_fvar 3 e5968 ⟨by decide, by decide⟩)

private theorem h2665 (s : Reads G) : Core.Check G.1 G.2 e5976 e6023 :=
  baseFull (.check_app e5969 e5975 e6020 e5968 e6019 e5968 e6023 (h2656 s) (.inl rfl) (h2657 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5975] rfl e6019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2687 (s : Reads G) : Core.Check G.1 G.2 e687 e579 :=
  baseFull (.check_app e660 e686 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2689 (s : Reads G) : Core.Check G.1 G.2 e6024 e577 :=
  baseFull (.check_app e687 e4964 e579 e1 e577 e1 e577 (h2687 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2691 (s : Reads G) : Core.Check G.1 G.2 e6025 e1808 :=
  baseFull (.check_app e578 e6024 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2689 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6024] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2692 (s : Reads G) : Core.Check G.1 G.2 e6026 e9 :=
  baseFull (.check_app e6025 e636 e1808 e577 e9 e577 e9 (h2691 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2695 (s : Reads G) : Core.Check G.1 G.2 e723 e0 :=
  baseFull (.check_app e669 e686 e5415 e1 e0 e1 e0 (h2494 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2698 (s : Reads G) : Core.Check G.1 G.2 e727 e726 :=
  baseFull (.check_const 945 0 0 [] e726 e726 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h2701 (s : Reads G) : Core.Check G.1 G.2 e6027 e6034 :=
  baseFull (.check_app e727 e4964 e726 e1 e725 e1 e6034 (h2698 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e725 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2703 (s : Reads G) : Core.Check G.1 G.2 e6028 e6035 :=
  baseFull (.check_lam e723 e6027 e6027 e6034 e6034 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6033] rfl e6027 0 (by decide)) (h2695 s) (.inl rfl) (h2701 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2705 (s : Reads G) : Core.Check G.1 G.2 e6029 e6036 :=
  baseFull (.check_lam e6026 e6028 e6028 e6035 e6035 e9 1 Level.zero (by decide) (by exact plugCorrect [e6032] rfl e6028 0 (by decide)) (h2692 s) (.inl rfl) (h2703 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2719 (s : Reads G) : Core.Check G.1 G.2 e731 e6040 :=
  baseFull (.check_lam e1 e730 e6029 e6036 e6039 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e730 0 (by decide)) (h1 s) (.inl rfl) (h2705 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2755 (s : Reads G) : Core.Red G.1 G.2 e5990 e6046 :=
  baseFull (.red_beta e1 e717 e686 e6046 (by exact plugCorrect [e686] rfl e717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2756 (s : Reads G) : Core.Red G.1 G.2 e6041 e6047 :=
  baseFull (.red_app e5990 e6046 e4964 (h2755 s) ⟨by decide, by decide⟩)

private theorem h2758 (s : Reads G) : Core.Red G.1 G.2 e6047 e6048 :=
  baseFull (.red_beta e1 e6045 e4964 e6048 (by exact plugCorrect [e4964] rfl e6045 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2759 (s : Reads G) : Core.Red G.1 G.2 e6041 e6048 :=
  baseFull (.red_trans e6041 e6047 e6048 (h2756 s) (h2758 s) ⟨by decide, by decide⟩)

private theorem h2760 (s : Reads G) : Core.Red G.1 G.2 e6044 e6049 :=
  baseFull (.red_app e6041 e6048 e6032 (h2759 s) ⟨by decide, by decide⟩)

private theorem h2761 (s : Reads G) : Core.Red G.1 G.2 e6049 e6035 :=
  baseFull (.red_beta e6026 e6035 e6032 e6035 (by exact plugCorrect [e6032] rfl e6035 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2762 (s : Reads G) : Core.Red G.1 G.2 e6044 e6035 :=
  baseFull (.red_trans e6044 e6049 e6035 (h2760 s) (h2761 s) ⟨by decide, by decide⟩)

private theorem h2765 (s : Reads G) : Core.DefEq G.1 G.2 e6044 e6035 true :=
  baseFull (.defeq_red e6044 e6035 e6035 true true false (h2762 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6035 [] (Spine.spine_head e6035 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2766 (s : Reads G) : Core.DefEq G.1 G.2 e6035 e6044 true :=
  baseFull (.defeq_symm e6035 e6044 true true (h2765 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2767 (s : Reads G) : Core.DefEq G.1 G.2 e6036 e6043 true :=
  baseFull (.defeq_pi e6026 e6026 e6035 e6042 e6035 e6044 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6032] rfl e6035 0 (by decide)) (by exact plugCorrect [e6032] rfl e6042 0 (by decide)) (fun _ => h2766 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2768 (s : Reads G) : Core.DefEq G.1 G.2 e6040 e5994 true :=
  baseFull (.defeq_pi e1 e1 e6039 e5993 e6036 e6043 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e6039 0 (by decide)) (by exact plugCorrect [e4964] rfl e5993 0 (by decide)) (fun _ => h2767 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2770 (s : Reads G) : Core.Check G.1 G.2 e5977 e6022 :=
  baseFull (.check_app e5976 e731 e6023 e5994 e6022 e6040 e6022 (h2665 s) (.inl rfl) (h2719 s) (fun _ => h2768 s) (by exact plugCorrect [e731] rfl e6022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2801 (s : Reads G) : Core.Check G.1 G.2 e6050 e579 :=
  baseFull (.check_app e660 e4967 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2803 (s : Reads G) : Core.Check G.1 G.2 e6061 e577 :=
  baseFull (.check_app e6050 e4974 e579 e1 e577 e1 e577 (h2801 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2805 (s : Reads G) : Core.Check G.1 G.2 e6062 e1808 :=
  baseFull (.check_app e578 e6061 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2803 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6061] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2806 (s : Reads G) : Core.Check G.1 G.2 e6063 e9 :=
  baseFull (.check_app e6062 e636 e1808 e577 e9 e577 e9 (h2805 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2816 (s : Reads G) : Core.Check G.1 G.2 e6054 e0 :=
  baseFull (.check_app e669 e4967 e5415 e1 e0 e1 e0 (h2494 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2827 (s : Reads G) : Core.Check G.1 G.2 e734 e44 :=
  baseFull (.check_const 958 0 0 [] e44 e44 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h2828 (s : Reads G) : Core.Check G.1 G.2 e6055 e4971 :=
  baseFull (.check_app e734 e4964 e44 e1 e43 e1 e4971 (h2827 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e43 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2829 (s : Reads G) : Core.Check G.1 G.2 e6064 e4976 :=
  baseFull (.check_app e6055 e4972 e4971 e1 e4970 e1 e4976 (h2828 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e4970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2830 (s : Reads G) : Core.Check G.1 G.2 e6073 e6054 :=
  baseFull (.check_fvar 3 e6054 ⟨by decide, by decide⟩)

private theorem h2850 (s : Reads G) : Core.Red G.1 G.2 e574 e6090 :=
  baseFull (.red_delta 10 1 0 [Level.zero] e368 e338 e6090 rfl s.plain27 s.elim27 s.v27 s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h2851 (s : Reads G) : Core.Red G.1 G.2 e669 e6091 :=
  baseFull (.red_app e574 e6090 e668 (h2850 s) ⟨by decide, by decide⟩)

private theorem h2852 (s : Reads G) : Core.Red G.1 G.2 e6054 e6092 :=
  baseFull (.red_app e669 e6091 e4967 (h2851 s) ⟨by decide, by decide⟩)

private theorem h2871 (s : Reads G) : Core.Red G.1 G.2 e6091 e6100 :=
  baseFull (.red_beta e28 e6089 e668 e6100 (by exact plugCorrect [e668] rfl e6089 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2872 (s : Reads G) : Core.Red G.1 G.2 e6092 e6101 :=
  baseFull (.red_app e6091 e6100 e4967 (h2871 s) ⟨by decide, by decide⟩)

private theorem h2875 (s : Reads G) : Core.Red G.1 G.2 e6101 e6102 :=
  baseFull (.red_beta e1 e6099 e4967 e6102 (by exact plugCorrect [e4967] rfl e6099 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2913 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4964 true :=
  baseFull (.stuck_fvar e4964 e1 0 [] (by decide) (Spine.spine_head e4964 (fun _ _ h => nomatch h)))

private theorem h2914 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4967 false :=
  baseFull (.stuck_succ 2 e4964 e4964 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h2913 s))

private theorem h2915 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4967 e4964 :=
  baseFull (.nat_safe_stuck e37 e4964 (h2914 s) ⟨by decide, by decide⟩)

private theorem h2916 (s : Reads G) : Core.Red G.1 G.2 e6102 e6116 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e6079) (z := e5460) (s := e6097) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h2944 (s : Reads G) : Core.Red G.1 G.2 e6113 e6128 :=
  baseFull (.red_beta e6103 e6111 e6079 e6128 (by exact plugCorrect [e6079] rfl e6111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2945 (s : Reads G) : Core.Red G.1 G.2 e6114 e6129 :=
  baseFull (.red_app e6113 e6128 e5460 (h2944 s) ⟨by decide, by decide⟩)

private theorem h2960 (s : Reads G) : Core.Red G.1 G.2 e6129 e6134 :=
  baseFull (.red_beta e6117 e6127 e5460 e6134 (by exact plugCorrect [e5460] rfl e6127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2961 (s : Reads G) : Core.Red G.1 G.2 e6114 e6134 :=
  baseFull (.red_trans e6114 e6129 e6134 (h2945 s) (h2960 s) ⟨by decide, by decide⟩)

private theorem h2962 (s : Reads G) : Core.Red G.1 G.2 e6115 e6135 :=
  baseFull (.red_app e6114 e6134 e6097 (h2961 s) ⟨by decide, by decide⟩)

private theorem h2973 (s : Reads G) : Core.Red G.1 G.2 e6135 e6138 :=
  baseFull (.red_beta e6121 e6133 e6097 e6138 (by exact plugCorrect [e6097] rfl e6133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2974 (s : Reads G) : Core.Red G.1 G.2 e6115 e6138 :=
  baseFull (.red_trans e6115 e6135 e6138 (h2962 s) (h2973 s) ⟨by decide, by decide⟩)

private theorem h2975 (s : Reads G) : Core.Red G.1 G.2 e6116 e6139 :=
  baseFull (.red_app e6115 e6138 e4964 (h2974 s) ⟨by decide, by decide⟩)

private theorem h2981 (s : Reads G) : Core.Red G.1 G.2 e6139 e6142 :=
  baseFull (.red_beta e1 e6137 e4964 e6142 (by exact plugCorrect [e4964] rfl e6137 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2988 (s : Reads G) : Core.Red G.1 G.2 e6140 e6146 :=
  baseFull (.red_beta e1 e6096 e4964 e6146 (by exact plugCorrect [e4964] rfl e6096 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2989 (s : Reads G) : Core.Red G.1 G.2 e6142 e6147 :=
  baseFull (.red_app e6140 e6146 e6141 (h2988 s) ⟨by decide, by decide⟩)

private theorem h2994 (s : Reads G) : Core.Red G.1 G.2 e6147 e6148 :=
  baseFull (.red_beta e0 e6145 e6141 e6148 (by exact plugCorrect [e6141] rfl e6145 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2995 (s : Reads G) : Core.Red G.1 G.2 e6142 e6148 :=
  baseFull (.red_trans e6142 e6147 e6148 (h2989 s) (h2994 s) ⟨by decide, by decide⟩)

private theorem h2996 (s : Reads G) : Core.Red G.1 G.2 e6139 e6148 :=
  baseFull (.red_trans e6139 e6142 e6148 (h2981 s) (h2995 s) ⟨by decide, by decide⟩)

private theorem h2997 (s : Reads G) : Core.Red G.1 G.2 e6116 e6148 :=
  baseFull (.red_trans e6116 e6139 e6148 (h2975 s) (h2996 s) ⟨by decide, by decide⟩)

private theorem h2998 (s : Reads G) : Core.Red G.1 G.2 e6102 e6148 :=
  baseFull (.red_trans e6102 e6116 e6148 (h2916 s) (h2997 s) ⟨by decide, by decide⟩)

private theorem h2999 (s : Reads G) : Core.Red G.1 G.2 e6101 e6148 :=
  baseFull (.red_trans e6101 e6102 e6148 (h2875 s) (h2998 s) ⟨by decide, by decide⟩)

private theorem h3000 (s : Reads G) : Core.Red G.1 G.2 e6092 e6148 :=
  baseFull (.red_trans e6092 e6101 e6148 (h2872 s) (h2999 s) ⟨by decide, by decide⟩)

private theorem h3001 (s : Reads G) : Core.Red G.1 G.2 e6054 e6148 :=
  baseFull (.red_trans e6054 e6092 e6148 (h2852 s) (h3000 s) ⟨by decide, by decide⟩)

private theorem h3063 (s : Reads G) : Core.Check G.1 G.2 e6074 e6143 :=
  StringListBelowAt.firstField s.proj Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_zero_r _) (.lmax_same _) rfl (a := e6143) (b := e6141) (h2830 s) (.inr (h3001 s)) rfl rfl rfl

private theorem h3064 (s : Reads G) : Core.Red G.1 G.2 e6143 e5943 :=
  baseFull (.red_beta e1 e667 e4964 e5943 (by exact plugCorrect [e4964] rfl e667 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3065 (s : Reads G) : Core.Check G.1 G.2 e6075 e5949 :=
  baseFull (.check_app e6074 e4972 e6143 e1 e5942 e1 e5949 (h3063 s) (.inr (h3064 s)) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e5942 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3066 (s : Reads G) : Core.Check G.1 G.2 e6069 e6063 :=
  baseFull (.check_fvar 2 e6063 ⟨by decide, by decide⟩)

private theorem h3080 (s : Reads G) : Core.Red G.1 G.2 e6163 e6168 :=
  baseFull (.red_beta e1 e658 e4967 e6168 (by exact plugCorrect [e4967] rfl e658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3081 (s : Reads G) : Core.Red G.1 G.2 e6164 e6169 :=
  baseFull (.red_app e6163 e6168 e4974 (h3080 s) ⟨by decide, by decide⟩)

private theorem h3084 (s : Reads G) : Core.Red G.1 G.2 e6169 e6170 :=
  baseFull (.red_beta e1 e6167 e4974 e6170 (by exact plugCorrect [e4974] rfl e6167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3085 (s : Reads G) : Core.Red G.1 G.2 e6164 e6170 :=
  baseFull (.red_trans e6164 e6169 e6170 (h3081 s) (h3084 s) ⟨by decide, by decide⟩)

private theorem h3086 (s : Reads G) : Core.Red G.1 G.2 e582 e6171 :=
  baseFull (.red_app e433 e5427 e581 (h1203 s) ⟨by decide, by decide⟩)

private theorem h3087 (s : Reads G) : Core.Red G.1 G.2 e6165 e6172 :=
  baseFull (.red_app e582 e6171 e4967 (h3086 s) ⟨by decide, by decide⟩)

private theorem h3088 (s : Reads G) : Core.Red G.1 G.2 e6166 e6173 :=
  baseFull (.red_app e6165 e6172 e655 (h3087 s) ⟨by decide, by decide⟩)

private theorem h3089 (s : Reads G) : Core.Red G.1 G.2 e6170 e6174 :=
  baseFull (.red_app e6166 e6173 e4974 (h3088 s) ⟨by decide, by decide⟩)

private theorem h3111 (s : Reads G) : Core.Red G.1 G.2 e6171 e6183 :=
  baseFull (.red_beta e5415 e5426 e581 e6183 (by exact plugCorrect [e581] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3112 (s : Reads G) : Core.Red G.1 G.2 e6172 e6184 :=
  baseFull (.red_app e6171 e6183 e4967 (h3111 s) ⟨by decide, by decide⟩)

private theorem h3119 (s : Reads G) : Core.Red G.1 G.2 e6184 e6188 :=
  baseFull (.red_beta e1 e6182 e4967 e6188 (by exact plugCorrect [e4967] rfl e6182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3120 (s : Reads G) : Core.Red G.1 G.2 e6172 e6188 :=
  baseFull (.red_trans e6172 e6184 e6188 (h3112 s) (h3119 s) ⟨by decide, by decide⟩)

private theorem h3121 (s : Reads G) : Core.Red G.1 G.2 e6173 e6189 :=
  baseFull (.red_app e6172 e6188 e655 (h3120 s) ⟨by decide, by decide⟩)

private theorem h3127 (s : Reads G) : Core.Red G.1 G.2 e6189 e6191 :=
  baseFull (.red_beta e6177 e6187 e655 e6191 (by exact plugCorrect [e655] rfl e6187 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3128 (s : Reads G) : Core.Red G.1 G.2 e6173 e6191 :=
  baseFull (.red_trans e6173 e6189 e6191 (h3121 s) (h3127 s) ⟨by decide, by decide⟩)

private theorem h3129 (s : Reads G) : Core.Red G.1 G.2 e6174 e6192 :=
  baseFull (.red_app e6173 e6191 e4974 (h3128 s) ⟨by decide, by decide⟩)

private theorem h3130 (s : Reads G) : Core.Red G.1 G.2 e6178 e6193 :=
  baseFull (.red_app e5420 e5481 e581 (h1294 s) ⟨by decide, by decide⟩)

private theorem h3131 (s : Reads G) : Core.Red G.1 G.2 e6185 e6194 :=
  baseFull (.red_app e6178 e6193 e4967 (h3130 s) ⟨by decide, by decide⟩)

private theorem h3132 (s : Reads G) : Core.Red G.1 G.2 e6190 e6195 :=
  baseFull (.red_app e6185 e6194 e655 (h3131 s) ⟨by decide, by decide⟩)

private theorem h3180 (s : Reads G) : Core.Red G.1 G.2 e6193 e6219 :=
  baseFull (.red_beta e5415 e5480 e581 e6219 (by exact plugCorrect [e581] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3181 (s : Reads G) : Core.Red G.1 G.2 e6194 e6220 :=
  baseFull (.red_app e6193 e6219 e4967 (h3180 s) ⟨by decide, by decide⟩)

private theorem h3185 (s : Reads G) : Core.Red G.1 G.2 e6220 e6222 :=
  baseFull (.red_beta e1 e6218 e4967 e6222 (by exact plugCorrect [e4967] rfl e6218 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3186 (s : Reads G) : Core.Red G.1 G.2 e6194 e6222 :=
  baseFull (.red_trans e6194 e6220 e6222 (h3181 s) (h3185 s) ⟨by decide, by decide⟩)

private theorem h3187 (s : Reads G) : Core.Red G.1 G.2 e6195 e6223 :=
  baseFull (.red_app e6194 e6222 e655 (h3186 s) ⟨by decide, by decide⟩)

private theorem h3212 (s : Reads G) : Core.Red G.1 G.2 e6223 e6236 :=
  baseFull (.red_beta e6177 e6221 e655 e6236 (by exact plugCorrect [e655] rfl e6221 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3225 (s : Reads G) : Core.Red G.1 G.2 e6236 e6240 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e6199) (z := e6227) (s := e6234) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h3253 (s : Reads G) : Core.Red G.1 G.2 e6237 e6252 :=
  baseFull (.red_beta e5415 e5557 e6199 e6252 (by exact plugCorrect [e6199] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3254 (s : Reads G) : Core.Red G.1 G.2 e6238 e6253 :=
  baseFull (.red_app e6237 e6252 e6227 (h3253 s) ⟨by decide, by decide⟩)

private theorem h3269 (s : Reads G) : Core.Red G.1 G.2 e6253 e6258 :=
  baseFull (.red_beta e6241 e6251 e6227 e6258 (by exact plugCorrect [e6227] rfl e6251 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3270 (s : Reads G) : Core.Red G.1 G.2 e6238 e6258 :=
  baseFull (.red_trans e6238 e6253 e6258 (h3254 s) (h3269 s) ⟨by decide, by decide⟩)

private theorem h3271 (s : Reads G) : Core.Red G.1 G.2 e6239 e6259 :=
  baseFull (.red_app e6238 e6258 e6234 (h3270 s) ⟨by decide, by decide⟩)

private theorem h3282 (s : Reads G) : Core.Red G.1 G.2 e6259 e6263 :=
  baseFull (.red_beta e6245 e6257 e6234 e6263 (by exact plugCorrect [e6234] rfl e6257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3283 (s : Reads G) : Core.Red G.1 G.2 e6239 e6263 :=
  baseFull (.red_trans e6239 e6259 e6263 (h3271 s) (h3282 s) ⟨by decide, by decide⟩)

private theorem h3284 (s : Reads G) : Core.Red G.1 G.2 e6240 e6264 :=
  baseFull (.red_app e6239 e6263 e4964 (h3283 s) ⟨by decide, by decide⟩)

private theorem h3290 (s : Reads G) : Core.Red G.1 G.2 e6264 e6267 :=
  baseFull (.red_beta e1 e6262 e4964 e6267 (by exact plugCorrect [e4964] rfl e6262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3315 (s : Reads G) : Core.Red G.1 G.2 e6265 e6279 :=
  baseFull (.red_beta e1 e6233 e4964 e6279 (by exact plugCorrect [e4964] rfl e6233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3316 (s : Reads G) : Core.Red G.1 G.2 e6267 e6280 :=
  baseFull (.red_app e6265 e6279 e6266 (h3315 s) ⟨by decide, by decide⟩)

private theorem h3324 (s : Reads G) : Core.Red G.1 G.2 e6280 e6283 :=
  baseFull (.red_beta e6271 e6278 e6266 e6283 (by exact plugCorrect [e6266] rfl e6278 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3325 (s : Reads G) : Core.Red G.1 G.2 e6267 e6283 :=
  baseFull (.red_trans e6267 e6280 e6283 (h3316 s) (h3324 s) ⟨by decide, by decide⟩)

private theorem h3326 (s : Reads G) : Core.Red G.1 G.2 e6264 e6283 :=
  baseFull (.red_trans e6264 e6267 e6283 (h3290 s) (h3325 s) ⟨by decide, by decide⟩)

private theorem h3327 (s : Reads G) : Core.Red G.1 G.2 e6240 e6283 :=
  baseFull (.red_trans e6240 e6264 e6283 (h3284 s) (h3326 s) ⟨by decide, by decide⟩)

private theorem h3328 (s : Reads G) : Core.Red G.1 G.2 e6236 e6283 :=
  baseFull (.red_trans e6236 e6240 e6283 (h3225 s) (h3327 s) ⟨by decide, by decide⟩)

private theorem h3329 (s : Reads G) : Core.Red G.1 G.2 e6223 e6283 :=
  baseFull (.red_trans e6223 e6236 e6283 (h3212 s) (h3328 s) ⟨by decide, by decide⟩)

private theorem h3330 (s : Reads G) : Core.Red G.1 G.2 e6195 e6283 :=
  baseFull (.red_trans e6195 e6223 e6283 (h3187 s) (h3329 s) ⟨by decide, by decide⟩)

private theorem h3331 (s : Reads G) : Core.Red G.1 G.2 e6190 e6283 :=
  baseFull (.red_trans e6190 e6195 e6283 (h3132 s) (h3330 s) ⟨by decide, by decide⟩)

private theorem h3338 (s : Reads G) : Core.Red G.1 G.2 e6191 e6281 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e6190 e6283 e6281 (.inr (h3331 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e6272,e6271,e6281,e6266],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e6272,e6271,e6281,e6266],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h3339 (s : Reads G) : Core.Red G.1 G.2 e6192 e6284 :=
  baseFull (.red_app e6191 e6281 e4974 (h3338 s) ⟨by decide, by decide⟩)

private theorem h3341 (s : Reads G) : Core.Red G.1 G.2 e655 e654 :=
  baseFull (.red_delta 20 0 0 [] e654 e587 e654 rfl s.plain46 s.elim46 s.v46 s.c46 (by lv) ⟨by decide, by decide⟩)

private theorem h3342 (s : Reads G) : Core.Red G.1 G.2 e6275 e6285 :=
  baseFull (.red_app e655 e654 e4967 (h3341 s) ⟨by decide, by decide⟩)

private theorem h3343 (s : Reads G) : Core.Red G.1 G.2 e6281 e6286 :=
  baseFull (.red_app e6275 e6285 e6266 (h3342 s) ⟨by decide, by decide⟩)

private theorem h3344 (s : Reads G) : Core.Red G.1 G.2 e6284 e6287 :=
  baseFull (.red_app e6281 e6286 e4974 (h3343 s) ⟨by decide, by decide⟩)

private theorem h3362 (s : Reads G) : Core.Red G.1 G.2 e6285 e6296 :=
  baseFull (.red_beta e1 e653 e4967 e6296 (by exact plugCorrect [e4967] rfl e653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3363 (s : Reads G) : Core.Red G.1 G.2 e6286 e6297 :=
  baseFull (.red_app e6285 e6296 e6266 (h3362 s) ⟨by decide, by decide⟩)

private theorem h3369 (s : Reads G) : Core.Red G.1 G.2 e6297 e6299 :=
  baseFull (.red_beta e6288 e6295 e6266 e6299 (by exact plugCorrect [e6266] rfl e6295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3370 (s : Reads G) : Core.Red G.1 G.2 e6286 e6299 :=
  baseFull (.red_trans e6286 e6297 e6299 (h3363 s) (h3369 s) ⟨by decide, by decide⟩)

private theorem h3371 (s : Reads G) : Core.Red G.1 G.2 e6287 e6300 :=
  baseFull (.red_app e6286 e6299 e4974 (h3370 s) ⟨by decide, by decide⟩)

private theorem h3382 (s : Reads G) : Core.Red G.1 G.2 e6300 e6305 :=
  baseFull (.red_beta e1 e6298 e4974 e6305 (by exact plugCorrect [e4974] rfl e6298 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3383 (s : Reads G) : Core.Red G.1 G.2 e6287 e6305 :=
  baseFull (.red_trans e6287 e6300 e6305 (h3371 s) (h3382 s) ⟨by decide, by decide⟩)

private theorem h3407 (s : Reads G) : Core.Red G.1 G.2 e627 e6320 :=
  baseFull (.red_delta 19 1 0 [(Level.succ Level.zero)] e626 e603 e6320 rfl s.plain47 s.elim47 s.v47 s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h3408 (s : Reads G) : Core.Red G.1 G.2 e632 e6321 :=
  baseFull (.red_app e627 e6320 e631 (h3407 s) ⟨by decide, by decide⟩)

private theorem h3409 (s : Reads G) : Core.Red G.1 G.2 e6289 e6322 :=
  baseFull (.red_app e632 e6321 e4967 (h3408 s) ⟨by decide, by decide⟩)

private theorem h3410 (s : Reads G) : Core.Red G.1 G.2 e6301 e6323 :=
  baseFull (.red_app e6289 e6322 e4974 (h3409 s) ⟨by decide, by decide⟩)

private theorem h3411 (s : Reads G) : Core.Red G.1 G.2 e6302 e6324 :=
  baseFull (.red_app e6301 e6323 e638 (h3410 s) ⟨by decide, by decide⟩)

private theorem h3412 (s : Reads G) : Core.Red G.1 G.2 e6303 e6325 :=
  baseFull (.red_app e6302 e6324 e643 (h3411 s) ⟨by decide, by decide⟩)

private theorem h3413 (s : Reads G) : Core.Red G.1 G.2 e6304 e6326 :=
  baseFull (.red_app e6303 e6325 e649 (h3412 s) ⟨by decide, by decide⟩)

private theorem h3414 (s : Reads G) : Core.Red G.1 G.2 e6305 e6327 :=
  baseFull (.red_app e6304 e6326 e6266 (h3413 s) ⟨by decide, by decide⟩)

private theorem h3473 (s : Reads G) : Core.Red G.1 G.2 e6321 e6356 :=
  baseFull (.red_beta e5627 e6319 e631 e6356 (by exact plugCorrect [e631] rfl e6319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3474 (s : Reads G) : Core.Red G.1 G.2 e6322 e6357 :=
  baseFull (.red_app e6321 e6356 e4967 (h3473 s) ⟨by decide, by decide⟩)

private theorem h3489 (s : Reads G) : Core.Red G.1 G.2 e6357 e6364 :=
  baseFull (.red_beta e1 e6355 e4967 e6364 (by exact plugCorrect [e4967] rfl e6355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3490 (s : Reads G) : Core.Red G.1 G.2 e6322 e6364 :=
  baseFull (.red_trans e6322 e6357 e6364 (h3474 s) (h3489 s) ⟨by decide, by decide⟩)

private theorem h3491 (s : Reads G) : Core.Red G.1 G.2 e6323 e6365 :=
  baseFull (.red_app e6322 e6364 e4974 (h3490 s) ⟨by decide, by decide⟩)

private theorem h3519 (s : Reads G) : Core.Red G.1 G.2 e6365 e6379 :=
  baseFull (.red_beta e1 e6363 e4974 e6379 (by exact plugCorrect [e4974] rfl e6363 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3520 (s : Reads G) : Core.Red G.1 G.2 e6323 e6379 :=
  baseFull (.red_trans e6323 e6365 e6379 (h3491 s) (h3519 s) ⟨by decide, by decide⟩)

private theorem h3521 (s : Reads G) : Core.Red G.1 G.2 e6324 e6380 :=
  baseFull (.red_app e6323 e6379 e638 (h3520 s) ⟨by decide, by decide⟩)

private theorem h3534 (s : Reads G) : Core.Red G.1 G.2 e6380 e6385 :=
  baseFull (.red_beta e6330 e6378 e638 e6385 (by exact plugCorrect [e638] rfl e6378 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3535 (s : Reads G) : Core.Red G.1 G.2 e6324 e6385 :=
  baseFull (.red_trans e6324 e6380 e6385 (h3521 s) (h3534 s) ⟨by decide, by decide⟩)

private theorem h3536 (s : Reads G) : Core.Red G.1 G.2 e6325 e6386 :=
  baseFull (.red_app e6324 e6385 e643 (h3535 s) ⟨by decide, by decide⟩)

private theorem h3551 (s : Reads G) : Core.Red G.1 G.2 e6386 e6392 :=
  baseFull (.red_beta e6333 e6384 e643 e6392 (by exact plugCorrect [e643] rfl e6384 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3552 (s : Reads G) : Core.Red G.1 G.2 e6325 e6392 :=
  baseFull (.red_trans e6325 e6386 e6392 (h3536 s) (h3551 s) ⟨by decide, by decide⟩)

private theorem h3553 (s : Reads G) : Core.Red G.1 G.2 e6326 e6393 :=
  baseFull (.red_app e6325 e6392 e649 (h3552 s) ⟨by decide, by decide⟩)

private theorem h3568 (s : Reads G) : Core.Red G.1 G.2 e6393 e6399 :=
  baseFull (.red_beta e6337 e6391 e649 e6399 (by exact plugCorrect [e649] rfl e6391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3569 (s : Reads G) : Core.Red G.1 G.2 e6326 e6399 :=
  baseFull (.red_trans e6326 e6393 e6399 (h3553 s) (h3568 s) ⟨by decide, by decide⟩)

private theorem h3570 (s : Reads G) : Core.Red G.1 G.2 e6327 e6400 :=
  baseFull (.red_app e6326 e6399 e6266 (h3569 s) ⟨by decide, by decide⟩)

private theorem h3571 (s : Reads G) : Core.Red G.1 G.2 e6368 e6401 :=
  baseFull (.red_app e1971 e5698 e6367 (h1765 s) ⟨by decide, by decide⟩)

private theorem h3572 (s : Reads G) : Core.Red G.1 G.2 e6369 e6402 :=
  baseFull (.red_app e6368 e6401 e4967 (h3571 s) ⟨by decide, by decide⟩)

private theorem h3573 (s : Reads G) : Core.Red G.1 G.2 e6382 e6403 :=
  baseFull (.red_app e6369 e6402 e6381 (h3572 s) ⟨by decide, by decide⟩)

private theorem h3574 (s : Reads G) : Core.Red G.1 G.2 e6399 e6404 :=
  baseFull (.red_app e6382 e6403 e6398 (h3573 s) ⟨by decide, by decide⟩)

private theorem h3575 (s : Reads G) : Core.Red G.1 G.2 e6400 e6405 :=
  baseFull (.red_app e6399 e6404 e6266 (h3574 s) ⟨by decide, by decide⟩)

private theorem h3603 (s : Reads G) : Core.Red G.1 G.2 e6401 e6418 :=
  baseFull (.red_beta e5415 e5697 e6367 e6418 (by exact plugCorrect [e6367] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3604 (s : Reads G) : Core.Red G.1 G.2 e6402 e6419 :=
  baseFull (.red_app e6401 e6418 e4967 (h3603 s) ⟨by decide, by decide⟩)

private theorem h3611 (s : Reads G) : Core.Red G.1 G.2 e6419 e6422 :=
  baseFull (.red_beta e1 e6417 e4967 e6422 (by exact plugCorrect [e4967] rfl e6417 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3612 (s : Reads G) : Core.Red G.1 G.2 e6402 e6422 :=
  baseFull (.red_trans e6402 e6419 e6422 (h3604 s) (h3611 s) ⟨by decide, by decide⟩)

private theorem h3613 (s : Reads G) : Core.Red G.1 G.2 e6403 e6423 :=
  baseFull (.red_app e6402 e6422 e6381 (h3612 s) ⟨by decide, by decide⟩)

private theorem h3624 (s : Reads G) : Core.Red G.1 G.2 e6423 e6427 :=
  baseFull (.red_beta e6406 e6421 e6381 e6427 (by exact plugCorrect [e6381] rfl e6421 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3625 (s : Reads G) : Core.Red G.1 G.2 e6403 e6427 :=
  baseFull (.red_trans e6403 e6423 e6427 (h3613 s) (h3624 s) ⟨by decide, by decide⟩)

private theorem h3626 (s : Reads G) : Core.Red G.1 G.2 e6404 e6428 :=
  baseFull (.red_app e6403 e6427 e6398 (h3625 s) ⟨by decide, by decide⟩)

private theorem h3639 (s : Reads G) : Core.Red G.1 G.2 e6428 e6433 :=
  baseFull (.red_beta e6408 e6426 e6398 e6433 (by exact plugCorrect [e6398] rfl e6426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3652 (s : Reads G) : Core.Red G.1 G.2 e6433 e6437 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e6367) (z := e6381) (s := e6431) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h3673 (s : Reads G) : Core.Red G.1 G.2 e6434 e6447 :=
  baseFull (.red_beta e5415 e5557 e6367 e6447 (by exact plugCorrect [e6367] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3674 (s : Reads G) : Core.Red G.1 G.2 e6435 e6448 :=
  baseFull (.red_app e6434 e6447 e6381 (h3673 s) ⟨by decide, by decide⟩)

private theorem h3688 (s : Reads G) : Core.Red G.1 G.2 e6448 e6453 :=
  baseFull (.red_beta e6406 e6446 e6381 e6453 (by exact plugCorrect [e6381] rfl e6446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3689 (s : Reads G) : Core.Red G.1 G.2 e6435 e6453 :=
  baseFull (.red_trans e6435 e6448 e6453 (h3674 s) (h3688 s) ⟨by decide, by decide⟩)

private theorem h3690 (s : Reads G) : Core.Red G.1 G.2 e6436 e6454 :=
  baseFull (.red_app e6435 e6453 e6431 (h3689 s) ⟨by decide, by decide⟩)

private theorem h3701 (s : Reads G) : Core.Red G.1 G.2 e6454 e6458 :=
  baseFull (.red_beta e6440 e6452 e6431 e6458 (by exact plugCorrect [e6431] rfl e6452 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3702 (s : Reads G) : Core.Red G.1 G.2 e6436 e6458 :=
  baseFull (.red_trans e6436 e6454 e6458 (h3690 s) (h3701 s) ⟨by decide, by decide⟩)

private theorem h3703 (s : Reads G) : Core.Red G.1 G.2 e6437 e6459 :=
  baseFull (.red_app e6436 e6458 e4964 (h3702 s) ⟨by decide, by decide⟩)

private theorem h3709 (s : Reads G) : Core.Red G.1 G.2 e6459 e6462 :=
  baseFull (.red_beta e1 e6457 e4964 e6462 (by exact plugCorrect [e4964] rfl e6457 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3715 (s : Reads G) : Core.Red G.1 G.2 e6460 e6465 :=
  baseFull (.red_beta e1 e6430 e4964 e6465 (by exact plugCorrect [e4964] rfl e6430 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3716 (s : Reads G) : Core.Red G.1 G.2 e6462 e6466 :=
  baseFull (.red_app e6460 e6465 e6461 (h3715 s) ⟨by decide, by decide⟩)

private theorem h3718 (s : Reads G) : Core.Red G.1 G.2 e6466 e6464 :=
  baseFull (.red_beta e6463 e6464 e6461 e6464 (by exact plugCorrect [e6461] rfl e6464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3735 (s : Reads G) : Core.Red G.1 G.2 e6464 e6477 :=
  baseFull (.red_beta e1 e6397 e4964 e6477 (by exact plugCorrect [e4964] rfl e6397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3736 (s : Reads G) : Core.Red G.1 G.2 e6466 e6477 :=
  baseFull (.red_trans e6466 e6464 e6477 (h3718 s) (h3735 s) ⟨by decide, by decide⟩)

private theorem h3737 (s : Reads G) : Core.Red G.1 G.2 e6462 e6477 :=
  baseFull (.red_trans e6462 e6466 e6477 (h3716 s) (h3736 s) ⟨by decide, by decide⟩)

private theorem h3738 (s : Reads G) : Core.Red G.1 G.2 e6459 e6477 :=
  baseFull (.red_trans e6459 e6462 e6477 (h3709 s) (h3737 s) ⟨by decide, by decide⟩)

private theorem h3739 (s : Reads G) : Core.Red G.1 G.2 e6437 e6477 :=
  baseFull (.red_trans e6437 e6459 e6477 (h3703 s) (h3738 s) ⟨by decide, by decide⟩)

private theorem h3740 (s : Reads G) : Core.Red G.1 G.2 e6433 e6477 :=
  baseFull (.red_trans e6433 e6437 e6477 (h3652 s) (h3739 s) ⟨by decide, by decide⟩)

private theorem h3741 (s : Reads G) : Core.Red G.1 G.2 e6428 e6477 :=
  baseFull (.red_trans e6428 e6433 e6477 (h3639 s) (h3740 s) ⟨by decide, by decide⟩)

private theorem h3742 (s : Reads G) : Core.Red G.1 G.2 e6404 e6477 :=
  baseFull (.red_trans e6404 e6428 e6477 (h3626 s) (h3741 s) ⟨by decide, by decide⟩)

private theorem h3743 (s : Reads G) : Core.Red G.1 G.2 e6405 e6478 :=
  baseFull (.red_app e6404 e6477 e6266 (h3742 s) ⟨by decide, by decide⟩)

private theorem h3744 (s : Reads G) : Core.Red G.1 G.2 e6470 e6479 :=
  baseFull (.red_app e1971 e5698 e6469 (h1765 s) ⟨by decide, by decide⟩)

private theorem h3745 (s : Reads G) : Core.Red G.1 G.2 e6471 e6480 :=
  baseFull (.red_app e6470 e6479 e4974 (h3744 s) ⟨by decide, by decide⟩)

private theorem h3746 (s : Reads G) : Core.Red G.1 G.2 e6473 e6481 :=
  baseFull (.red_app e6471 e6480 e6472 (h3745 s) ⟨by decide, by decide⟩)

private theorem h3747 (s : Reads G) : Core.Red G.1 G.2 e6477 e6482 :=
  baseFull (.red_app e6473 e6481 e6476 (h3746 s) ⟨by decide, by decide⟩)

private theorem h3748 (s : Reads G) : Core.Red G.1 G.2 e6478 e6483 :=
  baseFull (.red_app e6477 e6482 e6266 (h3747 s) ⟨by decide, by decide⟩)

private theorem h3776 (s : Reads G) : Core.Red G.1 G.2 e6479 e6496 :=
  baseFull (.red_beta e5415 e5697 e6469 e6496 (by exact plugCorrect [e6469] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3777 (s : Reads G) : Core.Red G.1 G.2 e6480 e6497 :=
  baseFull (.red_app e6479 e6496 e4974 (h3776 s) ⟨by decide, by decide⟩)

private theorem h3784 (s : Reads G) : Core.Red G.1 G.2 e6497 e6500 :=
  baseFull (.red_beta e1 e6495 e4974 e6500 (by exact plugCorrect [e4974] rfl e6495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3785 (s : Reads G) : Core.Red G.1 G.2 e6480 e6500 :=
  baseFull (.red_trans e6480 e6497 e6500 (h3777 s) (h3784 s) ⟨by decide, by decide⟩)

private theorem h3786 (s : Reads G) : Core.Red G.1 G.2 e6481 e6501 :=
  baseFull (.red_app e6480 e6500 e6472 (h3785 s) ⟨by decide, by decide⟩)

private theorem h3797 (s : Reads G) : Core.Red G.1 G.2 e6501 e6505 :=
  baseFull (.red_beta e6484 e6499 e6472 e6505 (by exact plugCorrect [e6472] rfl e6499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3798 (s : Reads G) : Core.Red G.1 G.2 e6481 e6505 :=
  baseFull (.red_trans e6481 e6501 e6505 (h3786 s) (h3797 s) ⟨by decide, by decide⟩)

private theorem h3799 (s : Reads G) : Core.Red G.1 G.2 e6482 e6506 :=
  baseFull (.red_app e6481 e6505 e6476 (h3798 s) ⟨by decide, by decide⟩)

private theorem h3812 (s : Reads G) : Core.Red G.1 G.2 e6506 e6511 :=
  baseFull (.red_beta e6486 e6504 e6476 e6511 (by exact plugCorrect [e6476] rfl e6504 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3827 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4972 true :=
  baseFull (.stuck_fvar e4972 e1 1 [] (by decide) (Spine.spine_head e4972 (fun _ _ h => nomatch h)))

private theorem h3828 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4974 false :=
  baseFull (.stuck_succ 2 e4972 e4972 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3827 s))

private theorem h3829 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4974 e4972 :=
  baseFull (.nat_safe_stuck e37 e4972 (h3828 s) ⟨by decide, by decide⟩)

private theorem h3830 (s : Reads G) : Core.Red G.1 G.2 e6511 e6515 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e6469) (z := e6472) (s := e6509) (mj := e4974) (ts := []) (x := e4972) (safe := e4972) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h3829 s)

private theorem h3851 (s : Reads G) : Core.Red G.1 G.2 e6512 e6525 :=
  baseFull (.red_beta e5415 e5557 e6469 e6525 (by exact plugCorrect [e6469] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3852 (s : Reads G) : Core.Red G.1 G.2 e6513 e6526 :=
  baseFull (.red_app e6512 e6525 e6472 (h3851 s) ⟨by decide, by decide⟩)

private theorem h3866 (s : Reads G) : Core.Red G.1 G.2 e6526 e6531 :=
  baseFull (.red_beta e6484 e6524 e6472 e6531 (by exact plugCorrect [e6472] rfl e6524 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3867 (s : Reads G) : Core.Red G.1 G.2 e6513 e6531 :=
  baseFull (.red_trans e6513 e6526 e6531 (h3852 s) (h3866 s) ⟨by decide, by decide⟩)

private theorem h3868 (s : Reads G) : Core.Red G.1 G.2 e6514 e6532 :=
  baseFull (.red_app e6513 e6531 e6509 (h3867 s) ⟨by decide, by decide⟩)

private theorem h3879 (s : Reads G) : Core.Red G.1 G.2 e6532 e6536 :=
  baseFull (.red_beta e6518 e6530 e6509 e6536 (by exact plugCorrect [e6509] rfl e6530 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3880 (s : Reads G) : Core.Red G.1 G.2 e6514 e6536 :=
  baseFull (.red_trans e6514 e6532 e6536 (h3868 s) (h3879 s) ⟨by decide, by decide⟩)

private theorem h3881 (s : Reads G) : Core.Red G.1 G.2 e6515 e6537 :=
  baseFull (.red_app e6514 e6536 e4972 (h3880 s) ⟨by decide, by decide⟩)

private theorem h3887 (s : Reads G) : Core.Red G.1 G.2 e6537 e6540 :=
  baseFull (.red_beta e1 e6535 e4972 e6540 (by exact plugCorrect [e4972] rfl e6535 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3893 (s : Reads G) : Core.Red G.1 G.2 e6538 e6543 :=
  baseFull (.red_beta e1 e6508 e4972 e6543 (by exact plugCorrect [e4972] rfl e6508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3894 (s : Reads G) : Core.Red G.1 G.2 e6540 e6544 :=
  baseFull (.red_app e6538 e6543 e6539 (h3893 s) ⟨by decide, by decide⟩)

private theorem h3896 (s : Reads G) : Core.Red G.1 G.2 e6544 e6542 :=
  baseFull (.red_beta e6541 e6542 e6539 e6542 (by exact plugCorrect [e6539] rfl e6542 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3899 (s : Reads G) : Core.Red G.1 G.2 e6542 e6545 :=
  baseFull (.red_beta e1 e6475 e4972 e6545 (by exact plugCorrect [e4972] rfl e6475 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3904 (s : Reads G) : Core.Red G.1 G.2 e6474 e6547 :=
  baseFull (.red_beta e1 e648 e4964 e6547 (by exact plugCorrect [e4964] rfl e648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3905 (s : Reads G) : Core.Red G.1 G.2 e6545 e6548 :=
  baseFull (.red_app e6474 e6547 e4972 (h3904 s) ⟨by decide, by decide⟩)

private theorem h3910 (s : Reads G) : Core.Red G.1 G.2 e6548 e6549 :=
  baseFull (.red_beta e1 e6546 e4972 e6549 (by exact plugCorrect [e4972] rfl e6546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3911 (s : Reads G) : Core.Red G.1 G.2 e6545 e6549 :=
  baseFull (.red_trans e6545 e6548 e6549 (h3905 s) (h3910 s) ⟨by decide, by decide⟩)

private theorem h3912 (s : Reads G) : Core.Red G.1 G.2 e6542 e6549 :=
  baseFull (.red_trans e6542 e6545 e6549 (h3899 s) (h3911 s) ⟨by decide, by decide⟩)

private theorem h3913 (s : Reads G) : Core.Red G.1 G.2 e6544 e6549 :=
  baseFull (.red_trans e6544 e6542 e6549 (h3896 s) (h3912 s) ⟨by decide, by decide⟩)

private theorem h3914 (s : Reads G) : Core.Red G.1 G.2 e6540 e6549 :=
  baseFull (.red_trans e6540 e6544 e6549 (h3894 s) (h3913 s) ⟨by decide, by decide⟩)

private theorem h3915 (s : Reads G) : Core.Red G.1 G.2 e6537 e6549 :=
  baseFull (.red_trans e6537 e6540 e6549 (h3887 s) (h3914 s) ⟨by decide, by decide⟩)

private theorem h3916 (s : Reads G) : Core.Red G.1 G.2 e6515 e6549 :=
  baseFull (.red_trans e6515 e6537 e6549 (h3881 s) (h3915 s) ⟨by decide, by decide⟩)

private theorem h3917 (s : Reads G) : Core.Red G.1 G.2 e6511 e6549 :=
  baseFull (.red_trans e6511 e6515 e6549 (h3830 s) (h3916 s) ⟨by decide, by decide⟩)

private theorem h3918 (s : Reads G) : Core.Red G.1 G.2 e6506 e6549 :=
  baseFull (.red_trans e6506 e6511 e6549 (h3812 s) (h3917 s) ⟨by decide, by decide⟩)

private theorem h3919 (s : Reads G) : Core.Red G.1 G.2 e6482 e6549 :=
  baseFull (.red_trans e6482 e6506 e6549 (h3799 s) (h3918 s) ⟨by decide, by decide⟩)

private theorem h3920 (s : Reads G) : Core.Red G.1 G.2 e6483 e6550 :=
  baseFull (.red_app e6482 e6549 e6266 (h3919 s) ⟨by decide, by decide⟩)

private theorem h3924 (s : Reads G) : Core.Red G.1 G.2 e6550 e6552 :=
  baseFull (.red_beta e6288 e5766 e6266 e6552 (by exact plugCorrect [e6266] rfl e5766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3925 (s : Reads G) : Core.Red G.1 G.2 e6483 e6552 :=
  baseFull (.red_trans e6483 e6550 e6552 (h3920 s) (h3924 s) ⟨by decide, by decide⟩)

private theorem h3935 (s : Reads G) : Core.Red G.1 G.2 e6553 e6558 :=
  baseFull (.red_beta e1 e658 e4964 e6558 (by exact plugCorrect [e4964] rfl e658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3936 (s : Reads G) : Core.Red G.1 G.2 e6554 e6559 :=
  baseFull (.red_app e6553 e6558 e4972 (h3935 s) ⟨by decide, by decide⟩)

private theorem h3939 (s : Reads G) : Core.Red G.1 G.2 e6559 e6560 :=
  baseFull (.red_beta e1 e6557 e4972 e6560 (by exact plugCorrect [e4972] rfl e6557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3940 (s : Reads G) : Core.Red G.1 G.2 e6554 e6560 :=
  baseFull (.red_trans e6554 e6559 e6560 (h3936 s) (h3939 s) ⟨by decide, by decide⟩)

private theorem h3941 (s : Reads G) : Core.Red G.1 G.2 e6555 e6561 :=
  baseFull (.red_app e582 e6171 e4964 (h3086 s) ⟨by decide, by decide⟩)

private theorem h3942 (s : Reads G) : Core.Red G.1 G.2 e6556 e6562 :=
  baseFull (.red_app e6555 e6561 e655 (h3941 s) ⟨by decide, by decide⟩)

private theorem h3943 (s : Reads G) : Core.Red G.1 G.2 e6560 e6563 :=
  baseFull (.red_app e6556 e6562 e4972 (h3942 s) ⟨by decide, by decide⟩)

private theorem h3944 (s : Reads G) : Core.Red G.1 G.2 e6561 e6564 :=
  baseFull (.red_app e6171 e6183 e4964 (h3111 s) ⟨by decide, by decide⟩)

private theorem h3951 (s : Reads G) : Core.Red G.1 G.2 e6564 e6568 :=
  baseFull (.red_beta e1 e6182 e4964 e6568 (by exact plugCorrect [e4964] rfl e6182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3952 (s : Reads G) : Core.Red G.1 G.2 e6561 e6568 :=
  baseFull (.red_trans e6561 e6564 e6568 (h3944 s) (h3951 s) ⟨by decide, by decide⟩)

private theorem h3953 (s : Reads G) : Core.Red G.1 G.2 e6562 e6569 :=
  baseFull (.red_app e6561 e6568 e655 (h3952 s) ⟨by decide, by decide⟩)

private theorem h3957 (s : Reads G) : Core.Red G.1 G.2 e6569 e6571 :=
  baseFull (.red_beta e6177 e6567 e655 e6571 (by exact plugCorrect [e655] rfl e6567 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3958 (s : Reads G) : Core.Red G.1 G.2 e6562 e6571 :=
  baseFull (.red_trans e6562 e6569 e6571 (h3953 s) (h3957 s) ⟨by decide, by decide⟩)

private theorem h3959 (s : Reads G) : Core.Red G.1 G.2 e6563 e6572 :=
  baseFull (.red_app e6562 e6571 e4972 (h3958 s) ⟨by decide, by decide⟩)

private theorem h3960 (s : Reads G) : Core.Red G.1 G.2 e6565 e6573 :=
  baseFull (.red_app e6178 e6193 e4964 (h3130 s) ⟨by decide, by decide⟩)

private theorem h3961 (s : Reads G) : Core.Red G.1 G.2 e6570 e6574 :=
  baseFull (.red_app e6565 e6573 e655 (h3960 s) ⟨by decide, by decide⟩)

private theorem h3962 (s : Reads G) : Core.Red G.1 G.2 e6573 e6575 :=
  baseFull (.red_app e6193 e6219 e4964 (h3180 s) ⟨by decide, by decide⟩)

private theorem h3966 (s : Reads G) : Core.Red G.1 G.2 e6575 e6577 :=
  baseFull (.red_beta e1 e6218 e4964 e6577 (by exact plugCorrect [e4964] rfl e6218 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3967 (s : Reads G) : Core.Red G.1 G.2 e6573 e6577 :=
  baseFull (.red_trans e6573 e6575 e6577 (h3962 s) (h3966 s) ⟨by decide, by decide⟩)

private theorem h3968 (s : Reads G) : Core.Red G.1 G.2 e6574 e6578 :=
  baseFull (.red_app e6573 e6577 e655 (h3967 s) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Red G.1 G.2 e6578 e6266 :=
  baseFull (.red_beta e6177 e6576 e655 e6266 (by exact plugCorrect [e655] rfl e6576 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3972 (s : Reads G) : Core.Red G.1 G.2 e6574 e6266 :=
  baseFull (.red_trans e6574 e6578 e6266 (h3968 s) (h3971 s) ⟨by decide, by decide⟩)

private theorem h3973 (s : Reads G) : Core.Infer G.1 G.2 e4964 e1 :=
  baseFull (.infer_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h3977 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6266 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e6266 e4964 e4964 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e6199,e6227,e6234,e4964],[e6199,e6227,e6234],[],[],0,(Spine.spine_app _ e4964 _ [e6199,e6227,e6234] (Spine.spine_app _ e6234 _ [e6199,e6227] (Spine.spine_app _ e6227 _ [e6199] (Spine.spine_app _ e6199 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))),s.recKind28,s.recPrivate28,s.recData28,rfl,(.inl rfl)⟩ (h2913 s) ⟨e1,[],[],(h3973 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h3978 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6266 2 :=
  baseFull (.normal_stuck e6266 2 true (.inr rfl) (h3977 s))

private theorem h3979 (s : Reads G) : Core.DefEq G.1 G.2 e6574 e6266 true :=
  baseFull (.defeq_red_ev e6574 e6266 e6266 e6266 e6266 e6266 e6266 e6266 Level.zero true true false false (h3972 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class28, s.class32, s.class45, s.class43,positiveLiteral,Expr.fvb]⟩) (fun _ => h3978 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3980 (s : Reads G) : Core.DefEq G.1 G.2 e6570 e6266 true :=
  baseFull (.defeq_red e6570 e6574 e6266 true true true (h3961 s) (fun _ => h3979 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3986 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6570 1 :=
  baseFull (.normal_shape e6570 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e581,e4964,e655]) s.elim32 s.plain32))

private theorem h3988 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6571 1 :=
  baseFull (.normal_proj e6571 e6570 e5420 7 0 [] [e581,e4964,e655] (Spine.spine_head e6571 (fun _ _ h => nomatch h)) (h3986 s) (Spine.spine_app _ e655 _ [e581,e4964] (Spine.spine_app _ e4964 _ [e581] (Spine.spine_app _ e581 _ [] (Spine.spine_head e5420 (fun _ _ h => nomatch h))))) s.notCtor3988)

private theorem h3989 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6266 1 :=
  baseFull (.normal_stuck e6266 1 true (.inl rfl) (h3977 s))

private theorem h3991 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6551 1 :=
  baseFull (.normal_proj e6551 e6266 e5450 7 0 [] [e6199,e6227,e6234,e4964] (Spine.spine_head e6551 (fun _ _ h => nomatch h)) (h3989 s) (Spine.spine_app _ e4964 _ [e6199,e6227,e6234] (Spine.spine_app _ e6234 _ [e6199,e6227] (Spine.spine_app _ e6227 _ [e6199] (Spine.spine_app _ e6199 _ [] (Spine.spine_head e5450 (fun _ _ h => nomatch h)))))) s.notCtor3991)

private theorem h3992 (s : Reads G) : Core.DefEq G.1 G.2 e6571 e6551 true :=
  baseFull (.defeq_proj 7 0 e6570 e6266 true true (fun _ => h3980 s) (h3988 s) (h3991 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3993 (s : Reads G) : Core.Red G.1 G.2 e6570 e6266 :=
  baseFull (.red_trans e6570 e6574 e6266 (h3961 s) (h3972 s) ⟨by decide, by decide⟩)

private theorem h3995 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6572 true :=
  baseFull (.stuck_proj e6572 e6570 e6266 7 0 [e4972] (by decide) (Spine.spine_app _ e4972 _ [] (Spine.spine_head e6571 (fun _ _ h => nomatch h))) true (fun _ => h3993 s) (by intro h; first | rfl | cases h) (h3977 s))

private theorem h3996 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6572 2 :=
  baseFull (.normal_stuck e6572 2 true (.inr rfl) (h3995 s))

private theorem h3998 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6552 true :=
  baseFull (.stuck_proj e6552 e6266 e6266 7 0 [e4972] (by decide) (Spine.spine_app _ e4972 _ [] (Spine.spine_head e6551 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3977 s))

private theorem h3999 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e6552 2 :=
  baseFull (.normal_stuck e6552 2 true (.inr rfl) (h3998 s))

private theorem h4000 (s : Reads G) : Core.DefEq G.1 G.2 e6572 e6552 true :=
  baseFull (.defeq_app_ev e6571 e4972 e6551 e4972 e6572 e6552 true true (fun _ => h3992 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class28, s.class32, s.class45, s.class43,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class28, s.class32, s.class45, s.class43,Expr.fvb]⟩, (fun _ => h3996 s), (fun _ => h3999 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h4001 (s : Reads G) : Core.DefEq G.1 G.2 e6563 e6552 true :=
  baseFull (.defeq_red e6563 e6572 e6552 true true true (h3959 s) (fun _ => h4000 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4002 (s : Reads G) : Core.DefEq G.1 G.2 e6560 e6552 true :=
  baseFull (.defeq_red e6560 e6563 e6552 true true true (h3943 s) (fun _ => h4001 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4003 (s : Reads G) : Core.DefEq G.1 G.2 e6554 e6552 true :=
  baseFull (.defeq_red e6554 e6560 e6552 true true true (h3940 s) (fun _ => h4002 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4004 (s : Reads G) : Core.DefEq G.1 G.2 e5946 e6552 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e5946 e6552 e6552 e6552 [e4964,e4972] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => relax (h4003 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class28, s.class32, s.class45, s.class43,Expr.fvb]) (fun _ => h3999 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h4005 (s : Reads G) : Core.DefEq G.1 G.2 e6552 e5946 false :=
  baseFull (.defeq_symm e6552 e5946 false false (h4004 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4006 (s : Reads G) : Core.DefEq G.1 G.2 e6483 e5946 false :=
  baseFull (.defeq_red e6483 e6552 e5946 false false true (h3925 s) (fun _ => h4005 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4007 (s : Reads G) : Core.DefEq G.1 G.2 e6478 e5946 false :=
  baseFull (.defeq_red e6478 e6483 e5946 false false true (h3748 s) (fun _ => h4006 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4008 (s : Reads G) : Core.DefEq G.1 G.2 e6405 e5946 false :=
  baseFull (.defeq_red e6405 e6478 e5946 false false true (h3743 s) (fun _ => h4007 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4009 (s : Reads G) : Core.DefEq G.1 G.2 e6400 e5946 false :=
  baseFull (.defeq_red e6400 e6405 e5946 false false true (h3575 s) (fun _ => h4008 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4010 (s : Reads G) : Core.DefEq G.1 G.2 e6327 e5946 false :=
  baseFull (.defeq_red e6327 e6400 e5946 false false true (h3570 s) (fun _ => h4009 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4011 (s : Reads G) : Core.DefEq G.1 G.2 e6305 e5946 false :=
  baseFull (.defeq_red e6305 e6327 e5946 false false true (h3414 s) (fun _ => h4010 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4012 (s : Reads G) : Core.DefEq G.1 G.2 e6287 e5946 false :=
  baseFull (.defeq_red e6287 e6305 e5946 false false true (h3383 s) (fun _ => h4011 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4013 (s : Reads G) : Core.DefEq G.1 G.2 e6284 e5946 false :=
  baseFull (.defeq_red e6284 e6287 e5946 false false true (h3344 s) (fun _ => h4012 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4014 (s : Reads G) : Core.DefEq G.1 G.2 e6192 e5946 false :=
  baseFull (.defeq_red e6192 e6284 e5946 false false true (h3339 s) (fun _ => h4013 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4015 (s : Reads G) : Core.DefEq G.1 G.2 e6174 e5946 false :=
  baseFull (.defeq_red e6174 e6192 e5946 false false true (h3129 s) (fun _ => h4014 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4016 (s : Reads G) : Core.DefEq G.1 G.2 e6170 e5946 false :=
  baseFull (.defeq_red e6170 e6174 e5946 false false true (h3089 s) (fun _ => h4015 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4017 (s : Reads G) : Core.DefEq G.1 G.2 e6164 e5946 false :=
  baseFull (.defeq_red e6164 e6170 e5946 false false true (h3085 s) (fun _ => h4016 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h4018 (s : Reads G) : Core.DefEq G.1 G.2 e6061 e5946 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e6061 e5946 e5946 e5946 [e4967,e4974] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => h4017 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class28, s.class32, s.class45, s.class43,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class28, s.class32, s.class45, s.class43]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h4025 (s : Reads G) : Core.DefEq G.1 G.2 e6062 e5947 false :=
  baseFull (.defeq_app e578 e6061 e578 e5946 false false (fun h => (h rfl).elim) (fun _ => h4018 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e6061]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h4030 (s : Reads G) : Core.DefEq G.1 G.2 e6063 e5948 false :=
  baseFull (.defeq_app e6062 e636 e5947 e636 false false (fun _ => h4025 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e6061,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946,e636]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h4032 (s : Reads G) : Core.Check G.1 G.2 e6076 e4973 :=
  baseFull (.check_app_open e6075 e6069 e5949 e5948 e4973 e6063 e4973 (h3065 s) (.inl rfl) (h3066 s) (fun _ => h4030 s) trivial (by exact plugCorrect [e6069] rfl e4973 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4034 (s : Reads G) : Core.Check G.1 G.2 e6077 e4975 :=
  baseFull (.check_app e6064 e6076 e4976 e4973 e4975 e4973 e4975 (h2829 s) (.inl rfl) (h4032 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6076] rfl e4975 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4036 (s : Reads G) : Core.Check G.1 G.2 e6072 e6579 :=
  baseFull (.check_lam e6054 e6071 e6077 e4975 e4975 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6073] rfl e6071 0 (by decide)) (h2816 s) (.inl rfl) (h4034 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4038 (s : Reads G) : Core.Check G.1 G.2 e6068 e6580 :=
  baseFull (.check_lam e6063 e6067 e6072 e6579 e6579 e9 2 Level.zero (by decide) (by exact plugCorrect [e6069] rfl e6067 0 (by decide)) (h2806 s) (.inl rfl) (h4036 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4052 (s : Reads G) : Core.Check G.1 G.2 e6060 e6583 :=
  baseFull (.check_lam e1 e6059 e6068 e6580 e6582 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e6059 0 (by decide)) (h1 s) (.inl rfl) (h4038 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4072 (s : Reads G) : Core.Check G.1 G.2 e742 e6589 :=
  baseFull (.check_lam e1 e741 e6060 e6583 e6588 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e741 0 (by decide)) (h1 s) (.inl rfl) (h4052 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4114 (s : Reads G) : Core.Red G.1 G.2 e6590 e6605 :=
  baseFull (.red_beta e1 e717 e4967 e6605 (by exact plugCorrect [e4967] rfl e717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4115 (s : Reads G) : Core.Red G.1 G.2 e6595 e6606 :=
  baseFull (.red_app e6590 e6605 e4974 (h4114 s) ⟨by decide, by decide⟩)

private theorem h4126 (s : Reads G) : Core.Red G.1 G.2 e6606 e6607 :=
  baseFull (.red_beta e1 e6604 e4974 e6607 (by exact plugCorrect [e4974] rfl e6604 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4127 (s : Reads G) : Core.Red G.1 G.2 e6595 e6607 :=
  baseFull (.red_trans e6595 e6606 e6607 (h4115 s) (h4126 s) ⟨by decide, by decide⟩)

private theorem h4128 (s : Reads G) : Core.Red G.1 G.2 e6598 e6608 :=
  baseFull (.red_app e6595 e6607 e6069 (h4127 s) ⟨by decide, by decide⟩)

private theorem h4129 (s : Reads G) : Core.Red G.1 G.2 e6608 e6579 :=
  baseFull (.red_beta e6063 e6579 e6069 e6579 (by exact plugCorrect [e6069] rfl e6579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4130 (s : Reads G) : Core.Red G.1 G.2 e6598 e6579 :=
  baseFull (.red_trans e6598 e6608 e6579 (h4128 s) (h4129 s) ⟨by decide, by decide⟩)

private theorem h4133 (s : Reads G) : Core.DefEq G.1 G.2 e6598 e6579 true :=
  baseFull (.defeq_red e6598 e6579 e6579 true true false (h4130 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6579 [] (Spine.spine_head e6579 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4134 (s : Reads G) : Core.DefEq G.1 G.2 e6579 e6598 true :=
  baseFull (.defeq_symm e6579 e6598 true true (h4133 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4135 (s : Reads G) : Core.DefEq G.1 G.2 e6580 e6597 true :=
  baseFull (.defeq_pi e6063 e6063 e6579 e6596 e6579 e6598 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6069] rfl e6579 0 (by decide)) (by exact plugCorrect [e6069] rfl e6596 0 (by decide)) (fun _ => h4134 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4136 (s : Reads G) : Core.DefEq G.1 G.2 e6583 e6594 true :=
  baseFull (.defeq_pi e1 e1 e6582 e6593 e6580 e6597 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e6582 0 (by decide)) (by exact plugCorrect [e4972] rfl e6593 0 (by decide)) (fun _ => h4135 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4137 (s : Reads G) : Core.DefEq G.1 G.2 e6589 e6000 true :=
  baseFull (.defeq_pi e1 e1 e6588 e5999 e6583 e6594 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e6588 0 (by decide)) (by exact plugCorrect [e4964] rfl e5999 0 (by decide)) (fun _ => h4136 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4139 (s : Reads G) : Core.Check G.1 G.2 e5978 e6021 :=
  baseFull (.check_app e5977 e742 e6022 e6000 e6021 e6589 e6021 (h2770 s) (.inl rfl) (h4072 s) (fun _ => h4137 s) (by exact plugCorrect [e742] rfl e6021 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4140 (s : Reads G) : Core.Red G.1 G.2 e6009 e5983 :=
  baseFull (.red_beta e1 e717 e4964 e5983 (by exact plugCorrect [e4964] rfl e717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4141 (s : Reads G) : Core.Red G.1 G.2 e6016 e6609 :=
  baseFull (.red_app e6009 e5983 e5965 (h4140 s) ⟨by decide, by decide⟩)

private theorem h4148 (s : Reads G) : Core.Red G.1 G.2 e6609 e6612 :=
  baseFull (.red_beta e1 e5982 e5965 e6612 (by exact plugCorrect [e5965] rfl e5982 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4149 (s : Reads G) : Core.Red G.1 G.2 e6016 e6612 :=
  baseFull (.red_trans e6016 e6609 e6612 (h4141 s) (h4148 s) ⟨by decide, by decide⟩)

private theorem h4150 (s : Reads G) : Core.Red G.1 G.2 e6021 e6613 :=
  baseFull (.red_app e6016 e6612 e5975 (h4149 s) ⟨by decide, by decide⟩)

private theorem h4152 (s : Reads G) : Core.Red G.1 G.2 e6613 e6611 :=
  baseFull (.red_beta e5968 e6611 e5975 e6611 (by exact plugCorrect [e5975] rfl e6611 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4153 (s : Reads G) : Core.Red G.1 G.2 e6021 e6611 :=
  baseFull (.red_trans e6021 e6613 e6611 (h4150 s) (h4152 s) ⟨by decide, by decide⟩)

private theorem h4154 (s : Reads G) : Core.Check G.1 G.2 e5952 e5936 :=
  baseFull (.check_fvar 1 e5936 ⟨by decide, by decide⟩)

private theorem h4156 (s : Reads G) : Core.Check G.1 G.2 e5979 e6610 :=
  baseFull (.check_app e5978 e5952 e6021 e5936 e6610 e5936 e6610 (h4139 s) (.inr (h4153 s)) (h4154 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5952] rfl e6610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4158 (s : Reads G) : Core.Check G.1 G.2 e5974 e6614 :=
  baseFull (.check_lam e5968 e5973 e5979 e6610 e6610 e9 3 Level.zero (by decide) (by exact plugCorrect [e5975] rfl e5973 0 (by decide)) (h2545 s) (.inl rfl) (h4156 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4170 (s : Reads G) : Core.Check G.1 G.2 e5964 e5943 :=
  baseFull (.check_lam e1 e5963 e5974 e6614 e5942 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e5963 0 (by decide)) (h1 s) (.inl rfl) (h4158 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4172 (s : Reads G) : Core.Check G.1 G.2 e5961 e5944 :=
  baseFull (.check_lam e5936 e5960 e5964 e5943 e5943 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5952] rfl e5960 0 (by decide)) (h2496 s) (.inl rfl) (h4170 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4188 (s : Reads G) : Core.Check G.1 G.2 e748 e679 :=
  baseFull (.check_lam e1 e747 e5961 e5944 e678 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e747 0 (by decide)) (h1 s) (.inl rfl) (h4172 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e679
def declValue : Expr := e748
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_ble_eq_true") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h2499 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h4188 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 958 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ_le_succ")
  | 945 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_le")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 969 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "le_of_ble_eq_true") "match_1_1")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 946).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 946)) := by decide

end VLean.TermAdmission.NatProofNatLeOfBleWorker
