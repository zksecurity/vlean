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

namespace VLean.TermAdmission.StringRealNatLt_of_not_le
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
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e573 : Expr := (Expr.app e193 e7)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e574 : Expr := (Expr.pi e573 e127)
private abbrev e575 : Expr := (Expr.pi e469 e574)
private abbrev e576 : Expr := (Expr.pi e9 e575)
private abbrev e577 : Expr := (Expr.pi e9 e576)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e660 : Expr := (Expr.app e467 e659)
private abbrev e661 : Expr := (Expr.const 1117 [Level.zero])
private abbrev e662 : Expr := (Expr.app e661 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e663 : Expr := (Expr.app e662 e96)
private abbrev e664 : Expr := (Expr.app e663 e7)
private abbrev e665 : Expr := (Expr.app e664 e5)
private abbrev e666 : Expr := (Expr.app e660 e665)
private abbrev e1456 : Expr := (Expr.pi e1 e666)
private abbrev e1457 : Expr := (Expr.pi e1 e1456)
private abbrev e83 : Expr := (Expr.proj 71 0 e5)
private abbrev e84 : Expr := (Expr.lam e80 e83)
private abbrev e85 : Expr := (Expr.lam e2 e84)
private abbrev e93 : Expr := (Expr.const 72 [Level.zero])
private abbrev e94 : Expr := (Expr.app e93 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e95 : Expr := (Expr.app e94 e30)
private abbrev e602 : Expr := (Expr.const 74 [(Level.param 0)])
private abbrev e603 : Expr := (Expr.app e602 e127)
private abbrev e604 : Expr := (Expr.app e603 e8)
private abbrev e605 : Expr := (Expr.app e604 e5)
private abbrev e606 : Expr := (Expr.app e605 e7)
private abbrev e607 : Expr := (Expr.lam e8 e606)
private abbrev e608 : Expr := (Expr.lam e7 e607)
private abbrev e609 : Expr := (Expr.lam e80 e608)
private abbrev e610 : Expr := (Expr.lam e2 e609)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5256 : Expr := (Expr.app e97 e4352)
private abbrev e5281 : Expr := (Expr.app e5256 e4522)
private abbrev e5320 : Expr := (Expr.app e4385 e4352)
private abbrev e5321 : Expr := (Expr.app e5320 e4522)
private abbrev e5327 : Expr := (Expr.app e4401 e4352)
private abbrev e5328 : Expr := (Expr.app e5327 e4522)
private abbrev e5329 : Expr := (Expr.app e30 e4352)
private abbrev e5330 : Expr := (Expr.app e5329 e4522)
private abbrev e5289 : Expr := (Expr.app e193 e5281)
private abbrev e6400 : Expr := (Expr.app e41 e4522)
private abbrev e6401 : Expr := (Expr.app e6400 e4352)
private abbrev e8401 : Expr := (Expr.app e86 e127)
private abbrev e8402 : Expr := (Expr.app e8401 e8)
private abbrev e8403 : Expr := (Expr.app e8402 e5)
private abbrev e8404 : Expr := (Expr.app e8403 e7)
private abbrev e8405 : Expr := (Expr.lam e8 e8404)
private abbrev e8406 : Expr := (Expr.lam e7 e8405)
private abbrev e8407 : Expr := (Expr.lam e4381 e8406)
private abbrev e8408 : Expr := (Expr.lam e0 e8407)
private abbrev e8409 : Expr := (Expr.app e8408 e1)
private abbrev e8410 : Expr := (Expr.app e8409 e96)
private abbrev e8413 : Expr := (Expr.app e87 e8)
private abbrev e8414 : Expr := (Expr.app e8413 e5)
private abbrev e8415 : Expr := (Expr.app e8414 e7)
private abbrev e8416 : Expr := (Expr.lam e1 e8415)
private abbrev e8417 : Expr := (Expr.lam e1 e8416)
private abbrev e8418 : Expr := (Expr.lam e89 e8417)
private abbrev e8419 : Expr := (Expr.app e8418 e96)
private abbrev e246 : Expr := (Expr.app e97 e5)
private abbrev e8420 : Expr := (Expr.app e246 e7)
private abbrev e8421 : Expr := (Expr.lam e1 e8420)
private abbrev e8422 : Expr := (Expr.lam e1 e8421)
private abbrev e8684 : Expr := (Expr.pi e5289 e6401)
private abbrev e8685 : Expr := (Expr.fvar 2 e5289)
private abbrev e5257 : Expr := (Expr.app e5256 e5)
private abbrev e8681 : Expr := (Expr.app e193 e5257)
private abbrev e6375 : Expr := (Expr.app e658 e4352)
private abbrev e8682 : Expr := (Expr.pi e8681 e6375)
private abbrev e8683 : Expr := (Expr.pi e1 e8682)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e1465 : Expr := (Expr.app e193 e99)
private abbrev e747 : Expr := (Expr.app e658 e8)
private abbrev e1466 : Expr := (Expr.pi e1465 e747)
private abbrev e1467 : Expr := (Expr.pi e1 e1466)
private abbrev e1468 : Expr := (Expr.pi e1 e1467)
private abbrev e1469 : Expr := (Expr.const 1120 [])
private abbrev e8704 : Expr := (Expr.app e467 e6401)
private abbrev e8705 : Expr := (Expr.app e8704 e5)
private abbrev e8706 : Expr := (Expr.pi e573 e6401)
private abbrev e8707 : Expr := (Expr.pi e8705 e8706)
private abbrev e8708 : Expr := (Expr.pi e9 e8707)
private abbrev e8694 : Expr := (Expr.app e1469 e6401)
private abbrev e8695 : Expr := (Expr.app e663 e4522)
private abbrev e8696 : Expr := (Expr.app e8695 e4352)
private abbrev e8709 : Expr := (Expr.app e8704 e8696)
private abbrev e8710 : Expr := (Expr.app e193 e8696)
private abbrev e8711 : Expr := (Expr.pi e8710 e6401)
private abbrev e8712 : Expr := (Expr.pi e8709 e8711)
private abbrev e8697 : Expr := (Expr.app e8694 e8696)
private abbrev e1473 : Expr := (Expr.const 1131 [])
private abbrev e8713 : Expr := (Expr.app e6400 e5)
private abbrev e8714 : Expr := (Expr.app e467 e8713)
private abbrev e8715 : Expr := (Expr.app e8695 e5)
private abbrev e8716 : Expr := (Expr.app e8714 e8715)
private abbrev e8717 : Expr := (Expr.pi e1 e8716)
private abbrev e8698 : Expr := (Expr.app e1473 e4522)
private abbrev e8699 : Expr := (Expr.app e8698 e4352)
private abbrev e8700 : Expr := (Expr.app e8697 e8699)
private abbrev e8718 : Expr := (Expr.app e8410 e4522)
private abbrev e8719 : Expr := (Expr.app e8718 e4352)
private abbrev e8720 : Expr := (Expr.app e8422 e4522)
private abbrev e8721 : Expr := (Expr.app e246 e4522)
private abbrev e8722 : Expr := (Expr.lam e1 e8721)
private abbrev e8723 : Expr := (Expr.app e8722 e4352)
private abbrev e8703 : Expr := (Expr.app e8700 e8685)
private abbrev e8701 : Expr := (Expr.app e8700 e5)
private abbrev e8702 : Expr := (Expr.lam e5289 e8701)
private abbrev e8686 : Expr := (Expr.app e1469 e6375)
private abbrev e8687 : Expr := (Expr.app e664 e4352)
private abbrev e8688 : Expr := (Expr.app e8686 e8687)
private abbrev e1474 : Expr := (Expr.app e1473 e7)
private abbrev e8689 : Expr := (Expr.app e1474 e4352)
private abbrev e8690 : Expr := (Expr.app e8688 e8689)
private abbrev e8691 : Expr := (Expr.app e8690 e5)
private abbrev e8692 : Expr := (Expr.lam e8681 e8691)
private abbrev e8693 : Expr := (Expr.lam e1 e8692)
private abbrev e1470 : Expr := (Expr.app e1469 e747)
private abbrev e1471 : Expr := (Expr.app e664 e8)
private abbrev e1472 : Expr := (Expr.app e1470 e1471)
private abbrev e1475 : Expr := (Expr.app e1474 e8)
private abbrev e1476 : Expr := (Expr.app e1472 e1475)
private abbrev e1477 : Expr := (Expr.app e1476 e5)
private abbrev e1478 : Expr := (Expr.lam e1465 e1477)
private abbrev e1479 : Expr := (Expr.lam e1 e1478)
private abbrev e1480 : Expr := (Expr.lam e1 e1479)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c28 : G.1.constType 155 0 e123 0
  c46 : G.1.constType 1120 0 e577 0
  c48 : G.1.constType 1117 1 e82 0
  c89 : G.1.constType 1131 0 e1457 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v48 : G.1.constValue 1117 e610 0
  plain7 : G.1.natOpClass 65 = 0
  elim7 : G.1.eliminator 65 = false
  plain14 : G.1.natOpClass 74 = 0
  elim14 : G.1.eliminator 74 = false
  plain16 : G.1.natOpClass 75 = 0
  elim16 : G.1.eliminator 75 = false
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
  plain48 : G.1.natOpClass 1117 = 0
  elim48 : G.1.eliminator 1117 = false
  le : NatWitnessLE.Slots G
  class28 : G.1.natOpClass 155 = 0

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

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h129 (s : Reads G) : Core.Red G.1 G.2 e86 e4383 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e85 e82 e4383 rfl s.plain14 s.elim14 s.v14 s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h130 (s : Reads G) : Core.Red G.1 G.2 e87 e4384 :=
  baseFull (.red_app e86 e4383 e1 (h129 s) ⟨by decide, by decide⟩)

private theorem h131 (s : Reads G) : Core.Red G.1 G.2 e97 e4385 :=
  baseFull (.red_app e87 e4384 e96 (h130 s) ⟨by decide, by decide⟩)

private theorem h157 (s : Reads G) : Core.Red G.1 G.2 e4384 e4399 :=
  baseFull (.red_beta e0 e4382 e1 e4399 (by exact plugCorrect [e1] rfl e4382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h158 (s : Reads G) : Core.Red G.1 G.2 e4385 e4400 :=
  baseFull (.red_app e4384 e4399 e96 (h157 s) ⟨by decide, by decide⟩)

private theorem h162 (s : Reads G) : Core.Red G.1 G.2 e4400 e4401 :=
  baseFull (.red_beta e89 e83 e96 e4401 (by exact plugCorrect [e96] rfl e83 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h163 (s : Reads G) : Core.Red G.1 G.2 e4385 e4401 :=
  baseFull (.red_trans e4385 e4400 e4401 (h158 s) (h162 s) ⟨by decide, by decide⟩)

private theorem h167 (s : Reads G) : Core.Red G.1 G.2 e96 e95 :=
  baseFull (.red_delta 75 0 0 [] e95 e89 e95 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h173 (s : Reads G) : Core.Red G.1 G.2 e4401 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e96 e95 e30 (.inr (h167 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h652 (s : Reads G) : Core.Check G.1 G.2 e86 e4542 :=
  baseFull (.check_const 74 1 0 [Level.zero] e82 e4542 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h654 (s : Reads G) : Core.Check G.1 G.2 e87 e4543 :=
  baseFull (.check_app e86 e1 e4542 e0 e4541 e0 e4543 (h652 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4541 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h656 (s : Reads G) : Core.Check G.1 G.2 e96 e89 :=
  baseFull (.check_const 75 0 0 [] e89 e89 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h658 (s : Reads G) : Core.Check G.1 G.2 e97 e29 :=
  baseFull (.check_app e87 e96 e4543 e89 e29 e89 e29 (h654 s) (.inl rfl) (h656 s) (fun h => (h rfl).elim) (by exact plugCorrect [e96] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h2865 (s : Reads G) : Core.Check G.1 G.2 e5256 e28 :=
  baseFull (.check_app e97 e4352 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2867 (s : Reads G) : Core.Check G.1 G.2 e5281 e9 :=
  baseFull (.check_app e5256 e4522 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2921 (s : Reads G) : Core.Red G.1 G.2 e5256 e5320 :=
  baseFull (.red_app e97 e4385 e4352 (h131 s) ⟨by decide, by decide⟩)

private theorem h2922 (s : Reads G) : Core.Red G.1 G.2 e5281 e5321 :=
  baseFull (.red_app e5256 e5320 e4522 (h2921 s) ⟨by decide, by decide⟩)

private theorem h2934 (s : Reads G) : Core.Red G.1 G.2 e5320 e5327 :=
  baseFull (.red_app e4385 e4401 e4352 (h163 s) ⟨by decide, by decide⟩)

private theorem h2935 (s : Reads G) : Core.Red G.1 G.2 e5321 e5328 :=
  baseFull (.red_app e5320 e5327 e4522 (h2934 s) ⟨by decide, by decide⟩)

private theorem h2936 (s : Reads G) : Core.Red G.1 G.2 e5327 e5329 :=
  baseFull (.red_app e4401 e30 e4352 (h173 s) ⟨by decide, by decide⟩)

private theorem h2937 (s : Reads G) : Core.Red G.1 G.2 e5328 e5330 :=
  baseFull (.red_app e5327 e5329 e4522 (h2936 s) ⟨by decide, by decide⟩)

private theorem h3070 (s : Reads G) : Core.DefEq G.1 G.2 e5328 e5330 true :=
  baseFull (.defeq_red e5328 e5330 e5330 true true false (h2937 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4352,e4522]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3071 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e5330 true :=
  baseFull (.defeq_red e5321 e5328 e5330 true true true (h2935 s) (fun _ => h3070 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3072 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e5330 true :=
  baseFull (.defeq_red e5281 e5321 e5330 true true true (h2922 s) (fun _ => h3071 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3092 (s : Reads G) : Core.Check G.1 G.2 e5289 e9 :=
  baseFull (.check_app e193 e5281 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5343 (s : Reads G) : Core.Check G.1 G.2 e661 e4542 :=
  baseFull (.check_const 1117 1 0 [Level.zero] e82 e4542 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h5344 (s : Reads G) : Core.Check G.1 G.2 e662 e4543 :=
  baseFull (.check_app e661 e1 e4542 e0 e4541 e0 e4543 (h5343 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4541 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5345 (s : Reads G) : Core.Check G.1 G.2 e663 e29 :=
  baseFull (.check_app e662 e96 e4543 e89 e29 e89 e29 (h5344 s) (.inl rfl) (h656 s) (fun h => (h rfl).elim) (by exact plugCorrect [e96] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6020 (s : Reads G) : Core.Check G.1 G.2 e6400 e28 :=
  baseFull (.check_app e41 e4522 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6021 (s : Reads G) : Core.Check G.1 G.2 e6401 e9 :=
  baseFull (.check_app e6400 e4352 e28 e1 e9 e1 e9 (h6020 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11306 (s : Reads G) : Core.Red G.1 G.2 e661 e8408 :=
  baseFull (.red_delta 1117 1 0 [Level.zero] e610 e82 e8408 rfl s.plain48 s.elim48 s.v48 s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h11307 (s : Reads G) : Core.Red G.1 G.2 e662 e8409 :=
  baseFull (.red_app e661 e8408 e1 (h11306 s) ⟨by decide, by decide⟩)

private theorem h11308 (s : Reads G) : Core.Red G.1 G.2 e663 e8410 :=
  baseFull (.red_app e662 e8409 e96 (h11307 s) ⟨by decide, by decide⟩)

private theorem h11319 (s : Reads G) : Core.Red G.1 G.2 e8409 e8418 :=
  baseFull (.red_beta e0 e8407 e1 e8418 (by exact plugCorrect [e1] rfl e8407 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11320 (s : Reads G) : Core.Red G.1 G.2 e8410 e8419 :=
  baseFull (.red_app e8409 e8418 e96 (h11319 s) ⟨by decide, by decide⟩)

private theorem h11332 (s : Reads G) : Core.Red G.1 G.2 e8419 e8422 :=
  baseFull (.red_beta e89 e8417 e96 e8422 (by exact plugCorrect [e96] rfl e8417 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11333 (s : Reads G) : Core.Red G.1 G.2 e8410 e8422 :=
  baseFull (.red_trans e8410 e8419 e8422 (h11320 s) (h11332 s) ⟨by decide, by decide⟩)

private theorem h12165 (s : Reads G) : Core.Check G.1 G.2 e8684 e9 :=
  baseFull (.check_pi e5289 e6401 e6401 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8685] rfl e6401 0 (by decide)) (h3092 s) (.inl rfl) (h6021 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12166 (s : Reads G) : Core.Check G.1 G.2 e8683 e9 :=
  baseFull (.check_pi e1 e8682 e8684 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e8682 0 (by decide)) (h1 s) (.inl rfl) (h12165 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12167 (s : Reads G) : Core.Check G.1 G.2 e1468 e9 :=
  baseFull (.check_pi e1 e1467 e8683 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e1467 0 (by decide)) (h1 s) (.inl rfl) (h12166 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12196 (s : Reads G) : Core.Check G.1 G.2 e1469 e577 :=
  baseFull (.check_const 1120 0 0 [] e577 e577 rfl s.c46 (by lv) ⟨by decide, by decide⟩)

private theorem h12205 (s : Reads G) : Core.Check G.1 G.2 e8694 e8708 :=
  baseFull (.check_app e1469 e6401 e577 e9 e576 e9 e8708 (h12196 s) (.inl rfl) (h6021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6401] rfl e576 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12206 (s : Reads G) : Core.Check G.1 G.2 e8695 e28 :=
  baseFull (.check_app e663 e4522 e29 e1 e28 e1 e28 (h5345 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12207 (s : Reads G) : Core.Check G.1 G.2 e8696 e9 :=
  baseFull (.check_app e8695 e4352 e28 e1 e9 e1 e9 (h12206 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12218 (s : Reads G) : Core.Check G.1 G.2 e8697 e8712 :=
  baseFull (.check_app e8694 e8696 e8708 e9 e8707 e9 e8712 (h12205 s) (.inl rfl) (h12207 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8696] rfl e8707 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12220 (s : Reads G) : Core.Check G.1 G.2 e1473 e1457 :=
  baseFull (.check_const 1131 0 0 [] e1457 e1457 rfl s.c89 (by lv) ⟨by decide, by decide⟩)

private theorem h12226 (s : Reads G) : Core.Check G.1 G.2 e8698 e8717 :=
  baseFull (.check_app e1473 e4522 e1457 e1 e1456 e1 e8717 (h12220 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12234 (s : Reads G) : Core.Check G.1 G.2 e8699 e8709 :=
  baseFull (.check_app e8698 e4352 e8717 e1 e8716 e1 e8709 (h12226 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e8716 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12236 (s : Reads G) : Core.Check G.1 G.2 e8700 e8711 :=
  baseFull (.check_app e8697 e8699 e8712 e8709 e8711 e8709 e8711 (h12218 s) (.inl rfl) (h12234 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8699] rfl e8711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12237 (s : Reads G) : Core.Check G.1 G.2 e8685 e5289 :=
  baseFull (.check_fvar 2 e5289 ⟨by decide, by decide⟩)

private theorem h12238 (s : Reads G) : Core.Red G.1 G.2 e8695 e8718 :=
  baseFull (.red_app e663 e8410 e4522 (h11308 s) ⟨by decide, by decide⟩)

private theorem h12239 (s : Reads G) : Core.Red G.1 G.2 e8696 e8719 :=
  baseFull (.red_app e8695 e8718 e4352 (h12238 s) ⟨by decide, by decide⟩)

private theorem h12240 (s : Reads G) : Core.Red G.1 G.2 e8718 e8720 :=
  baseFull (.red_app e8410 e8422 e4522 (h11333 s) ⟨by decide, by decide⟩)

private theorem h12244 (s : Reads G) : Core.Red G.1 G.2 e8720 e8722 :=
  baseFull (.red_beta e1 e8421 e4522 e8722 (by exact plugCorrect [e4522] rfl e8421 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12245 (s : Reads G) : Core.Red G.1 G.2 e8718 e8722 :=
  baseFull (.red_trans e8718 e8720 e8722 (h12240 s) (h12244 s) ⟨by decide, by decide⟩)

private theorem h12246 (s : Reads G) : Core.Red G.1 G.2 e8719 e8723 :=
  baseFull (.red_app e8718 e8722 e4352 (h12245 s) ⟨by decide, by decide⟩)

private theorem h12250 (s : Reads G) : Core.Red G.1 G.2 e8723 e5281 :=
  baseFull (.red_beta e1 e8721 e4352 e5281 (by exact plugCorrect [e4352] rfl e8721 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12251 (s : Reads G) : Core.Red G.1 G.2 e8719 e5281 :=
  baseFull (.red_trans e8719 e8723 e5281 (h12246 s) (h12250 s) ⟨by decide, by decide⟩)

private theorem h12252 (s : Reads G) : Core.DefEq G.1 G.2 e8719 e5330 true :=
  baseFull (.defeq_red e8719 e5281 e5330 true true true (h12251 s) (fun _ => h3072 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12253 (s : Reads G) : Core.DefEq G.1 G.2 e8696 e5330 true :=
  baseFull (.defeq_red e8696 e8719 e5330 true true true (h12239 s) (fun _ => h12252 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12254 (s : Reads G) : Core.DefEq G.1 G.2 e5330 e8696 true :=
  baseFull (.defeq_symm e5330 e8696 true true (h12253 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12255 (s : Reads G) : Core.DefEq G.1 G.2 e5328 e8696 true :=
  baseFull (.defeq_red e5328 e5330 e8696 true true true (h2937 s) (fun _ => h12254 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12256 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e8696 true :=
  baseFull (.defeq_red e5321 e5328 e8696 true true true (h2935 s) (fun _ => h12255 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12257 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e8696 true :=
  baseFull (.defeq_red e5281 e5321 e8696 true true true (h2922 s) (fun _ => h12256 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12260 (s : Reads G) : Core.DefEq G.1 G.2 e5289 e8710 true :=
  baseFull (.defeq_app e193 e5281 e193 e8696 true true (fun h => (h rfl).elim) (fun _ => h12257 s) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e5281]) s.elim28 s.plain28) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e8696]) s.elim28 s.plain28) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12261 (s : Reads G) : Core.Check G.1 G.2 e8703 e6401 :=
  baseFull (.check_app e8700 e8685 e8711 e8710 e6401 e5289 e6401 (h12236 s) (.inl rfl) (h12237 s) (fun _ => h12260 s) (by exact plugCorrect [e8685] rfl e6401 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12263 (s : Reads G) : Core.Check G.1 G.2 e8702 e8684 :=
  baseFull (.check_lam e5289 e8701 e8703 e6401 e6401 e9 2 Level.zero (by decide) (by exact plugCorrect [e8685] rfl e8701 0 (by decide)) (h3092 s) (.inl rfl) (h12261 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12267 (s : Reads G) : Core.Check G.1 G.2 e8693 e8683 :=
  baseFull (.check_lam e1 e8692 e8702 e8684 e8682 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8692 0 (by decide)) (h1 s) (.inl rfl) (h12263 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12272 (s : Reads G) : Core.Check G.1 G.2 e1480 e1468 :=
  baseFull (.check_lam e1 e1479 e8693 e8683 e1467 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1479 0 (by decide)) (h1 s) (.inl rfl) (h12267 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1468
def declValue : Expr := e1480
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_of_not_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h12167 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h12272 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 1117 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "GE") "ge")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 1131 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_or_ge")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 1120 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "resolve_right")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1132).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1132)) := by decide

end VLean.TermAdmission.StringRealNatLt_of_not_le
