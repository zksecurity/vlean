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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatPow_posMatch_1_1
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
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e4971 : Expr := (Expr.fvar 2 e4940)
private abbrev e6124 : Expr := (Expr.pi e28 e624)
private abbrev e645 : Expr := (Expr.const 11 [Level.zero])
private abbrev e6135 : Expr := (Expr.fvar 4 e1)
private abbrev e6602 : Expr := (Expr.fvar 2 e1)
private abbrev e6649 : Expr := (Expr.app e32 e6602)
private abbrev e6837 : Expr := (Expr.fvar 6 e1)
private abbrev e14492 : Expr := (Expr.pi e4940 e9)
private abbrev e14462 : Expr := (Expr.fvar 1 e4940)
private abbrev e14493 : Expr := (Expr.pi e1 e14492)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e14502 : Expr := (Expr.fvar 1 e14493)
private abbrev e14503 : Expr := (Expr.app e14502 e612)
private abbrev e14525 : Expr := (Expr.app e14503 e4971)
private abbrev e14504 : Expr := (Expr.app e14503 e5)
private abbrev e14505 : Expr := (Expr.pi e4940 e14504)
private abbrev e14527 : Expr := (Expr.app e14502 e6649)
private abbrev e14521 : Expr := (Expr.fvar 3 e4940)
private abbrev e14530 : Expr := (Expr.app e14527 e14521)
private abbrev e14528 : Expr := (Expr.app e14527 e5)
private abbrev e14529 : Expr := (Expr.pi e4940 e14528)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e14506 : Expr := (Expr.app e14502 e33)
private abbrev e14507 : Expr := (Expr.app e14506 e5)
private abbrev e14508 : Expr := (Expr.pi e4940 e14507)
private abbrev e14509 : Expr := (Expr.pi e1 e14508)
private abbrev e14516 : Expr := (Expr.app e14502 e6602)
private abbrev e14522 : Expr := (Expr.app e14516 e14521)
private abbrev e14523 : Expr := (Expr.pi e14509 e14522)
private abbrev e14531 : Expr := (Expr.fvar 4 e14509)
private abbrev e14524 : Expr := (Expr.pi e14505 e14523)
private abbrev e14526 : Expr := (Expr.fvar 4 e14505)
private abbrev e14517 : Expr := (Expr.app e14516 e8)
private abbrev e14518 : Expr := (Expr.pi e14509 e14517)
private abbrev e14519 : Expr := (Expr.pi e14505 e14518)
private abbrev e14520 : Expr := (Expr.pi e4940 e14519)
private abbrev e14510 : Expr := (Expr.app e14502 e127)
private abbrev e14511 : Expr := (Expr.app e14510 e8)
private abbrev e14512 : Expr := (Expr.pi e14509 e14511)
private abbrev e14513 : Expr := (Expr.pi e14505 e14512)
private abbrev e14514 : Expr := (Expr.pi e4940 e14513)
private abbrev e14515 : Expr := (Expr.pi e1 e14514)
private abbrev e1725 : Expr := (Expr.app e127 e612)
private abbrev e1726 : Expr := (Expr.app e1725 e5)
private abbrev e14494 : Expr := (Expr.pi e4940 e1726)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e1539 : Expr := (Expr.app e169 e33)
private abbrev e2384 : Expr := (Expr.app e1539 e5)
private abbrev e14495 : Expr := (Expr.pi e4940 e2384)
private abbrev e14496 : Expr := (Expr.pi e1 e14495)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e14497 : Expr := (Expr.pi e14496 e138)
private abbrev e14498 : Expr := (Expr.pi e14494 e14497)
private abbrev e14499 : Expr := (Expr.pi e4940 e14498)
private abbrev e14500 : Expr := (Expr.pi e1 e14499)
private abbrev e14501 : Expr := (Expr.pi e14493 e14500)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2381 : Expr := (Expr.pi e333 e9)
private abbrev e2382 : Expr := (Expr.pi e1 e2381)
private abbrev e335 : Expr := (Expr.app e75 e8)
private abbrev e336 : Expr := (Expr.app e75 e127)
private abbrev e2383 : Expr := (Expr.pi e336 e1726)
private abbrev e359 : Expr := (Expr.app e75 e169)
private abbrev e2385 : Expr := (Expr.pi e359 e2384)
private abbrev e2386 : Expr := (Expr.pi e1 e2385)
private abbrev e2387 : Expr := (Expr.pi e2386 e138)
private abbrev e2388 : Expr := (Expr.pi e2383 e2387)
private abbrev e2389 : Expr := (Expr.pi e335 e2388)
private abbrev e2390 : Expr := (Expr.pi e1 e2389)
private abbrev e2391 : Expr := (Expr.pi e2382 e2390)
private abbrev e2392 : Expr := (Expr.pi e1 e2391)
private abbrev e14574 : Expr := (Expr.app e14502 e6135)
private abbrev e14575 : Expr := (Expr.app e14574 e14521)
private abbrev e14537 : Expr := (Expr.app e14502 e5)
private abbrev e14554 : Expr := (Expr.app e14537 e14521)
private abbrev e14555 : Expr := (Expr.lam e1 e14554)
private abbrev e14576 : Expr := (Expr.app e14555 e612)
private abbrev e14577 : Expr := (Expr.app e14555 e76)
private abbrev e14578 : Expr := (Expr.pi e1 e14577)
private abbrev e14579 : Expr := (Expr.app e14555 e8)
private abbrev e14580 : Expr := (Expr.pi e14578 e14579)
private abbrev e14581 : Expr := (Expr.pi e14576 e14580)
private abbrev e14582 : Expr := (Expr.pi e1 e14581)
private abbrev e14556 : Expr := (Expr.app e645 e14555)
private abbrev e14583 : Expr := (Expr.app e14555 e6602)
private abbrev e14584 : Expr := (Expr.pi e14578 e14583)
private abbrev e14585 : Expr := (Expr.pi e14576 e14584)
private abbrev e14557 : Expr := (Expr.app e14556 e6602)
private abbrev e14586 : Expr := (Expr.app e14503 e14521)
private abbrev e14565 : Expr := (Expr.app e14526 e14521)
private abbrev e14566 : Expr := (Expr.app e14557 e14565)
private abbrev e14569 : Expr := (Expr.fvar 5 e14509)
private abbrev e6838 : Expr := (Expr.app e32 e6837)
private abbrev e14589 : Expr := (Expr.app e14502 e6838)
private abbrev e14590 : Expr := (Expr.app e14589 e5)
private abbrev e14591 : Expr := (Expr.pi e4940 e14590)
private abbrev e14587 : Expr := (Expr.app e14569 e6837)
private abbrev e14592 : Expr := (Expr.app e14589 e14521)
private abbrev e14588 : Expr := (Expr.app e14587 e14521)
private abbrev e14593 : Expr := (Expr.app e14502 e76)
private abbrev e14594 : Expr := (Expr.app e14593 e14521)
private abbrev e14595 : Expr := (Expr.pi e1 e14594)
private abbrev e14570 : Expr := (Expr.app e14569 e5)
private abbrev e14571 : Expr := (Expr.app e14570 e14521)
private abbrev e14572 : Expr := (Expr.lam e1 e14571)
private abbrev e6137 : Expr := (Expr.app e32 e6135)
private abbrev e14596 : Expr := (Expr.app e14502 e6137)
private abbrev e14597 : Expr := (Expr.app e14596 e14521)
private abbrev e14598 : Expr := (Expr.app e14555 e6137)
private abbrev e14573 : Expr := (Expr.app e14566 e14572)
private abbrev e14599 : Expr := (Expr.pi e14509 e14583)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e14560 : Expr := (Expr.app e521 e14521)
private abbrev e14561 : Expr := (Expr.lam e1 e14560)
private abbrev e14567 : Expr := (Expr.app e14566 e14561)
private abbrev e14568 : Expr := (Expr.lam e14509 e14567)
private abbrev e14600 : Expr := (Expr.pi e14505 e14599)
private abbrev e14558 : Expr := (Expr.app e7 e14521)
private abbrev e14559 : Expr := (Expr.app e14557 e14558)
private abbrev e14562 : Expr := (Expr.app e14559 e14561)
private abbrev e14563 : Expr := (Expr.lam e14509 e14562)
private abbrev e14564 : Expr := (Expr.lam e14505 e14563)
private abbrev e14538 : Expr := (Expr.app e14537 e127)
private abbrev e14539 : Expr := (Expr.lam e1 e14538)
private abbrev e14601 : Expr := (Expr.app e14539 e6602)
private abbrev e14602 : Expr := (Expr.pi e14509 e14601)
private abbrev e14603 : Expr := (Expr.pi e14505 e14602)
private abbrev e14604 : Expr := (Expr.pi e4940 e14603)
private abbrev e14540 : Expr := (Expr.app e645 e14539)
private abbrev e14548 : Expr := (Expr.app e14540 e6602)
private abbrev e175 : Expr := (Expr.app e7 e8)
private abbrev e14549 : Expr := (Expr.app e14548 e175)
private abbrev e2396 : Expr := (Expr.app e521 e127)
private abbrev e2397 : Expr := (Expr.lam e1 e2396)
private abbrev e14550 : Expr := (Expr.app e14549 e2397)
private abbrev e14551 : Expr := (Expr.lam e14509 e14550)
private abbrev e14552 : Expr := (Expr.lam e14505 e14551)
private abbrev e14553 : Expr := (Expr.lam e4940 e14552)
private abbrev e14605 : Expr := (Expr.app e14539 e127)
private abbrev e14606 : Expr := (Expr.pi e14509 e14605)
private abbrev e14607 : Expr := (Expr.pi e14505 e14606)
private abbrev e14608 : Expr := (Expr.pi e4940 e14607)
private abbrev e14609 : Expr := (Expr.pi e1 e14608)
private abbrev e14541 : Expr := (Expr.app e14540 e127)
private abbrev e14542 : Expr := (Expr.app e14541 e175)
private abbrev e14543 : Expr := (Expr.app e14542 e2397)
private abbrev e14544 : Expr := (Expr.lam e14509 e14543)
private abbrev e14545 : Expr := (Expr.lam e14505 e14544)
private abbrev e14546 : Expr := (Expr.lam e4940 e14545)
private abbrev e14547 : Expr := (Expr.lam e1 e14546)
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e171 : Expr := (Expr.app e170 e127)
private abbrev e2203 : Expr := (Expr.lam e1 e171)
private abbrev e14610 : Expr := (Expr.app e2203 e127)
private abbrev e14611 : Expr := (Expr.pi e14496 e14610)
private abbrev e14612 : Expr := (Expr.pi e14494 e14611)
private abbrev e14613 : Expr := (Expr.pi e4940 e14612)
private abbrev e14614 : Expr := (Expr.pi e1 e14613)
private abbrev e14615 : Expr := (Expr.pi e14493 e14614)
private abbrev e2393 : Expr := (Expr.app e645 e2203)
private abbrev e2394 : Expr := (Expr.app e2393 e127)
private abbrev e2395 : Expr := (Expr.app e2394 e175)
private abbrev e2398 : Expr := (Expr.app e2395 e2397)
private abbrev e14532 : Expr := (Expr.lam e14496 e2398)
private abbrev e14533 : Expr := (Expr.lam e14494 e14532)
private abbrev e14534 : Expr := (Expr.lam e4940 e14533)
private abbrev e14535 : Expr := (Expr.lam e1 e14534)
private abbrev e14536 : Expr := (Expr.lam e14493 e14535)
private abbrev e14616 : Expr := (Expr.pi e2386 e14610)
private abbrev e14617 : Expr := (Expr.pi e2383 e14616)
private abbrev e14618 : Expr := (Expr.pi e335 e14617)
private abbrev e14619 : Expr := (Expr.pi e1 e14618)
private abbrev e14620 : Expr := (Expr.pi e2382 e14619)
private abbrev e14621 : Expr := (Expr.pi e1 e14620)
private abbrev e2399 : Expr := (Expr.lam e2386 e2398)
private abbrev e2400 : Expr := (Expr.lam e2383 e2399)
private abbrev e2401 : Expr := (Expr.lam e335 e2400)
private abbrev e2402 : Expr := (Expr.lam e1 e2401)
private abbrev e2403 : Expr := (Expr.lam e2382 e2402)
private abbrev e2404 : Expr := (Expr.lam e1 e2403)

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

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1953 (s : Reads G) : Core.Check G.1 G.2 e4971 e4940 :=
  baseFull (.check_fvar 2 e4940 ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5123 (s : Reads G) : Core.Check G.1 G.2 e645 e6124 :=
  baseFull (.check_const 11 1 0 [Level.zero] e625 e6124 rfl s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h5172 (s : Reads G) : Core.Check G.1 G.2 e6135 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h6604 (s : Reads G) : Core.Check G.1 G.2 e6602 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h6731 (s : Reads G) : Core.Check G.1 G.2 e6649 e1 :=
  baseFull (.check_app e32 e6602 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7144 (s : Reads G) : Core.Check G.1 G.2 e6837 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h26223 (s : Reads G) : Core.Check G.1 G.2 e14492 e0 :=
  baseFull (.check_pi e4940 e9 e9 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14462] rfl e9 0 (by decide)) (h1900 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26224 (s : Reads G) : Core.Check G.1 G.2 e14493 e0 :=
  baseFull (.check_pi e1 e14492 e14492 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e14492 0 (by decide)) (h1 s) (.inl rfl) (h26223 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26274 (s : Reads G) : Core.Check G.1 G.2 e14502 e14493 :=
  baseFull (.check_fvar 1 e14493 ⟨by decide, by decide⟩)

private theorem h26276 (s : Reads G) : Core.Check G.1 G.2 e14503 e14492 :=
  baseFull (.check_app e14502 e612 e14493 e1 e14492 e1 e14492 (h26274 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e14492 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26278 (s : Reads G) : Core.Check G.1 G.2 e14525 e9 :=
  baseFull (.check_app e14503 e4971 e14492 e4940 e9 e4940 e9 (h26276 s) (.inl rfl) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26279 (s : Reads G) : Core.Check G.1 G.2 e14505 e9 :=
  baseFull (.check_pi e4940 e14504 e14525 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4971] rfl e14504 0 (by decide)) (h1900 s) (.inl rfl) (h26278 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26289 (s : Reads G) : Core.Check G.1 G.2 e14527 e14492 :=
  baseFull (.check_app e14502 e6649 e14493 e1 e14492 e1 e14492 (h26274 s) (.inl rfl) (h6731 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6649] rfl e14492 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26290 (s : Reads G) : Core.Check G.1 G.2 e14521 e4940 :=
  baseFull (.check_fvar 3 e4940 ⟨by decide, by decide⟩)

private theorem h26292 (s : Reads G) : Core.Check G.1 G.2 e14530 e9 :=
  baseFull (.check_app e14527 e14521 e14492 e4940 e9 e4940 e9 (h26289 s) (.inl rfl) (h26290 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14521] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26293 (s : Reads G) : Core.Check G.1 G.2 e14529 e9 :=
  baseFull (.check_pi e4940 e14528 e14530 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14521] rfl e14528 0 (by decide)) (h1900 s) (.inl rfl) (h26292 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26294 (s : Reads G) : Core.Check G.1 G.2 e14509 e9 :=
  baseFull (.check_pi e1 e14508 e14529 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e14508 0 (by decide)) (h1 s) (.inl rfl) (h26293 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26297 (s : Reads G) : Core.Check G.1 G.2 e14516 e14492 :=
  baseFull (.check_app e14502 e6602 e14493 e1 e14492 e1 e14492 (h26274 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e14492 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26298 (s : Reads G) : Core.Check G.1 G.2 e14522 e9 :=
  baseFull (.check_app e14516 e14521 e14492 e4940 e9 e4940 e9 (h26297 s) (.inl rfl) (h26290 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14521] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26299 (s : Reads G) : Core.Check G.1 G.2 e14523 e9 :=
  baseFull (.check_pi e14509 e14522 e14522 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14531] rfl e14522 0 (by decide)) (h26294 s) (.inl rfl) (h26298 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26300 (s : Reads G) : Core.Check G.1 G.2 e14524 e9 :=
  baseFull (.check_pi e14505 e14523 e14523 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14526] rfl e14523 0 (by decide)) (h26279 s) (.inl rfl) (h26299 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26301 (s : Reads G) : Core.Check G.1 G.2 e14520 e9 :=
  baseFull (.check_pi e4940 e14519 e14524 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14521] rfl e14519 0 (by decide)) (h1900 s) (.inl rfl) (h26300 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26302 (s : Reads G) : Core.Check G.1 G.2 e14515 e9 :=
  baseFull (.check_pi e1 e14514 e14520 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e14514 0 (by decide)) (h1 s) (.inl rfl) (h26301 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26303 (s : Reads G) : Core.Check G.1 G.2 e14501 e9 :=
  baseFull (.check_pi e14493 e14500 e14515 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e14502] rfl e14500 0 (by decide)) (h26224 s) (.inl rfl) (h26302 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26304 (s : Reads G) : Core.Check G.1 G.2 e2392 e9 :=
  baseFull (.check_pi e1 e2391 e14501 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2391 0 (by decide)) (h1 s) (.inl rfl) (h26303 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h26379 (s : Reads G) : Core.Check G.1 G.2 e14574 e14492 :=
  baseFull (.check_app e14502 e6135 e14493 e1 e14492 e1 e14492 (h26274 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e14492 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26380 (s : Reads G) : Core.Check G.1 G.2 e14575 e9 :=
  baseFull (.check_app e14574 e14521 e14492 e4940 e9 e4940 e9 (h26379 s) (.inl rfl) (h26290 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14521] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26382 (s : Reads G) : Core.Check G.1 G.2 e14555 e28 :=
  baseFull (.check_lam e1 e14554 e14575 e9 e9 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6135] rfl e14554 0 (by decide)) (h1 s) (.inl rfl) (h26380 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26398 (s : Reads G) : Core.Check G.1 G.2 e14556 e14582 :=
  baseFull (.check_app e645 e14555 e6124 e28 e624 e28 e14582 (h5123 s) (.inl rfl) (h26382 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14555] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26405 (s : Reads G) : Core.Check G.1 G.2 e14557 e14585 :=
  baseFull (.check_app e14556 e6602 e14582 e1 e14581 e1 e14585 (h26398 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e14581 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26406 (s : Reads G) : Core.Check G.1 G.2 e14526 e14505 :=
  baseFull (.check_fvar 4 e14505 ⟨by decide, by decide⟩)

private theorem h26409 (s : Reads G) : Core.Check G.1 G.2 e14565 e14586 :=
  baseFull (.check_app e14526 e14521 e14505 e4940 e14504 e4940 e14586 (h26406 s) (.inl rfl) (h26290 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14521] rfl e14504 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26414 (s : Reads G) : Core.Red G.1 G.2 e14576 e14586 :=
  baseFull (.red_beta e1 e14554 e612 e14586 (by exact plugCorrect [e612] rfl e14554 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26419 (s : Reads G) : Core.DefEq G.1 G.2 e14576 e14586 true :=
  baseFull (.defeq_red e14576 e14586 e14586 true true false (h26414 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e14502 [e612,e14521] (Spine.spine_app _ e14521 _ [e612] (Spine.spine_app _ e612 _ [] (Spine.spine_head e14502 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26420 (s : Reads G) : Core.DefEq G.1 G.2 e14586 e14576 true :=
  baseFull (.defeq_symm e14586 e14576 true true (h26419 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26422 (s : Reads G) : Core.Check G.1 G.2 e14566 e14584 :=
  baseFull (.check_app e14557 e14565 e14585 e14576 e14584 e14586 e14584 (h26405 s) (.inl rfl) (h26409 s) (fun _ => h26420 s) (by exact plugCorrect [e14565] rfl e14584 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26427 (s : Reads G) : Core.Check G.1 G.2 e14569 e14509 :=
  baseFull (.check_fvar 5 e14509 ⟨by decide, by decide⟩)

private theorem h26433 (s : Reads G) : Core.Check G.1 G.2 e14587 e14591 :=
  baseFull (.check_app e14569 e6837 e14509 e1 e14508 e1 e14591 (h26427 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e14508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26436 (s : Reads G) : Core.Check G.1 G.2 e14588 e14592 :=
  baseFull (.check_app e14587 e14521 e14591 e4940 e14590 e4940 e14592 (h26433 s) (.inl rfl) (h26290 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14521] rfl e14590 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26441 (s : Reads G) : Core.Check G.1 G.2 e14572 e14595 :=
  baseFull (.check_lam e1 e14571 e14588 e14592 e14594 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6837] rfl e14571 0 (by decide)) (h1 s) (.inl rfl) (h26436 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26450 (s : Reads G) : Core.Red G.1 G.2 e14598 e14597 :=
  baseFull (.red_beta e1 e14554 e6137 e14597 (by exact plugCorrect [e6137] rfl e14554 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26454 (s : Reads G) : Core.DefEq G.1 G.2 e14598 e14597 true :=
  baseFull (.defeq_red e14598 e14597 e14597 true true false (h26450 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e14502 [e6137,e14521] (Spine.spine_app _ e14521 _ [e6137] (Spine.spine_app _ e6137 _ [] (Spine.spine_head e14502 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26455 (s : Reads G) : Core.DefEq G.1 G.2 e14597 e14598 true :=
  baseFull (.defeq_symm e14597 e14598 true true (h26454 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26456 (s : Reads G) : Core.DefEq G.1 G.2 e14595 e14578 true :=
  baseFull (.defeq_pi e1 e1 e14594 e14577 e14597 e14598 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6135] rfl e14594 0 (by decide)) (by exact plugCorrect [e6135] rfl e14577 0 (by decide)) (fun _ => h26455 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26458 (s : Reads G) : Core.Check G.1 G.2 e14573 e14583 :=
  baseFull (.check_app e14566 e14572 e14584 e14578 e14583 e14595 e14583 (h26422 s) (.inl rfl) (h26441 s) (fun _ => h26456 s) (by exact plugCorrect [e14572] rfl e14583 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26460 (s : Reads G) : Core.Check G.1 G.2 e14568 e14599 :=
  baseFull (.check_lam e14509 e14567 e14573 e14583 e14583 e9 5 Level.zero (by decide) (by exact plugCorrect [e14569] rfl e14567 0 (by decide)) (h26294 s) (.inl rfl) (h26458 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26462 (s : Reads G) : Core.Check G.1 G.2 e14564 e14600 :=
  baseFull (.check_lam e14505 e14563 e14568 e14599 e14599 e9 4 Level.zero (by decide) (by exact plugCorrect [e14526] rfl e14563 0 (by decide)) (h26279 s) (.inl rfl) (h26460 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26474 (s : Reads G) : Core.Check G.1 G.2 e14553 e14604 :=
  baseFull (.check_lam e4940 e14552 e14564 e14600 e14603 e9 3 Level.zero (by decide) (by exact plugCorrect [e14521] rfl e14552 0 (by decide)) (h1900 s) (.inl rfl) (h26462 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26484 (s : Reads G) : Core.Check G.1 G.2 e14547 e14609 :=
  baseFull (.check_lam e1 e14546 e14553 e14604 e14608 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6602] rfl e14546 0 (by decide)) (h1 s) (.inl rfl) (h26474 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26514 (s : Reads G) : Core.Check G.1 G.2 e14536 e14615 :=
  baseFull (.check_lam e14493 e14535 e14547 e14609 e14614 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14502] rfl e14535 0 (by decide)) (h26224 s) (.inl rfl) (h26484 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26531 (s : Reads G) : Core.Check G.1 G.2 e2404 e14621 :=
  baseFull (.check_lam e1 e2403 e14536 e14615 e14620 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2403 0 (by decide)) (h1 s) (.inl rfl) (h26514 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26557 (s : Reads G) : Core.Red G.1 G.2 e14583 e14522 :=
  baseFull (.red_beta e1 e14554 e6602 e14522 (by exact plugCorrect [e6602] rfl e14554 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26561 (s : Reads G) : Core.DefEq G.1 G.2 e14583 e14522 true :=
  baseFull (.defeq_red e14583 e14522 e14522 true true false (h26557 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e14502 [e6602,e14521] (Spine.spine_app _ e14521 _ [e6602] (Spine.spine_app _ e6602 _ [] (Spine.spine_head e14502 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26562 (s : Reads G) : Core.DefEq G.1 G.2 e14599 e14523 true :=
  baseFull (.defeq_pi e14509 e14509 e14583 e14522 e14583 e14522 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14531] rfl e14583 0 (by decide)) (by exact plugCorrect [e14531] rfl e14522 0 (by decide)) (fun _ => h26561 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26563 (s : Reads G) : Core.DefEq G.1 G.2 e14600 e14524 true :=
  baseFull (.defeq_pi e14505 e14505 e14599 e14523 e14599 e14523 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14526] rfl e14599 0 (by decide)) (by exact plugCorrect [e14526] rfl e14523 0 (by decide)) (fun _ => h26562 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26564 (s : Reads G) : Core.DefEq G.1 G.2 e14604 e14520 true :=
  baseFull (.defeq_pi e4940 e4940 e14603 e14519 e14600 e14524 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14521] rfl e14603 0 (by decide)) (by exact plugCorrect [e14521] rfl e14519 0 (by decide)) (fun _ => h26563 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26565 (s : Reads G) : Core.DefEq G.1 G.2 e14609 e14515 true :=
  baseFull (.defeq_pi e1 e1 e14608 e14514 e14604 e14520 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6602] rfl e14608 0 (by decide)) (by exact plugCorrect [e6602] rfl e14514 0 (by decide)) (fun _ => h26564 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26566 (s : Reads G) : Core.DefEq G.1 G.2 e14615 e14501 true :=
  baseFull (.defeq_pi e14493 e14493 e14614 e14500 e14609 e14515 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14502] rfl e14614 0 (by decide)) (by exact plugCorrect [e14502] rfl e14500 0 (by decide)) (fun _ => h26565 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26567 (s : Reads G) : Core.DefEq G.1 G.2 e14621 e2392 true :=
  baseFull (.defeq_pi e1 e1 e14620 e2391 e14615 e14501 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e14620 0 (by decide)) (by exact plugCorrect [e4352] rfl e2391 0 (by decide)) (fun _ => h26566 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2392
def declValue : Expr := e2404
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "pow_pos") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h26304 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h26531 s,.inr (relax (h26567 s) rfl rfl)⟩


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
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1105).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1105)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatPow_posMatch_1_1
