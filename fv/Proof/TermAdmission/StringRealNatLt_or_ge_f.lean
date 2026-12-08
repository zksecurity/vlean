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

namespace VLean.TermAdmission.StringRealNatLt_or_ge_f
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
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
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
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e109 : Expr := (Expr.app e97 e74)
private abbrev e110 : Expr := (Expr.app e109 e5)
private abbrev e111 : Expr := (Expr.pi e1 e110)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e471 : Expr := (Expr.app e467 e8)
private abbrev e472 : Expr := (Expr.app e471 e7)
private abbrev e473 : Expr := (Expr.pi e7 e472)
private abbrev e474 : Expr := (Expr.pi e9 e473)
private abbrev e475 : Expr := (Expr.pi e9 e474)
private abbrev e482 : Expr := (Expr.pi e5 e472)
private abbrev e483 : Expr := (Expr.pi e9 e482)
private abbrev e484 : Expr := (Expr.pi e9 e483)
private abbrev e611 : Expr := (Expr.const 22 [])
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e613 : Expr := (Expr.app e8 e612)
private abbrev e614 : Expr := (Expr.pi e611 e613)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e618 : Expr := (Expr.pi e614 e617)
private abbrev e619 : Expr := (Expr.pi e1 e618)
private abbrev e620 : Expr := (Expr.pi e28 e619)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e660 : Expr := (Expr.app e467 e659)
private abbrev e661 : Expr := (Expr.const 1117 [Level.zero])
private abbrev e662 : Expr := (Expr.app e661 e1)
private abbrev e663 : Expr := (Expr.app e662 e96)
private abbrev e664 : Expr := (Expr.app e663 e7)
private abbrev e665 : Expr := (Expr.app e664 e5)
private abbrev e666 : Expr := (Expr.app e660 e665)
private abbrev e667 : Expr := (Expr.pi e666 e9)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e669 : Expr := (Expr.app e668 e7)
private abbrev e670 : Expr := (Expr.app e467 e669)
private abbrev e671 : Expr := (Expr.app e663 e8)
private abbrev e672 : Expr := (Expr.app e671 e7)
private abbrev e673 : Expr := (Expr.app e670 e672)
private abbrev e674 : Expr := (Expr.app e41 e127)
private abbrev e675 : Expr := (Expr.app e674 e8)
private abbrev e476 : Expr := (Expr.const 338 [])
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e676 : Expr := (Expr.app e41 e132)
private abbrev e677 : Expr := (Expr.app e676 e127)
private abbrev e678 : Expr := (Expr.app e476 e677)
private abbrev e679 : Expr := (Expr.app e663 e132)
private abbrev e680 : Expr := (Expr.app e679 e127)
private abbrev e681 : Expr := (Expr.app e678 e680)
private abbrev e682 : Expr := (Expr.app e681 e5)
private abbrev e683 : Expr := (Expr.app e8 e682)
private abbrev e684 : Expr := (Expr.pi e675 e683)
private abbrev e485 : Expr := (Expr.const 339 [])
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e685 : Expr := (Expr.app e41 e169)
private abbrev e686 : Expr := (Expr.app e685 e132)
private abbrev e687 : Expr := (Expr.app e485 e686)
private abbrev e688 : Expr := (Expr.app e663 e169)
private abbrev e689 : Expr := (Expr.app e688 e132)
private abbrev e690 : Expr := (Expr.app e687 e689)
private abbrev e691 : Expr := (Expr.app e690 e5)
private abbrev e692 : Expr := (Expr.app e127 e691)
private abbrev e693 : Expr := (Expr.pi e680 e692)
private abbrev e694 : Expr := (Expr.pi e693 e147)
private abbrev e695 : Expr := (Expr.pi e684 e694)
private abbrev e696 : Expr := (Expr.pi e673 e695)
private abbrev e697 : Expr := (Expr.pi e667 e696)
private abbrev e698 : Expr := (Expr.pi e1 e697)
private abbrev e699 : Expr := (Expr.pi e1 e698)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e717 : Expr := (Expr.app e252 e33)
private abbrev e718 : Expr := (Expr.pi e99 e717)
private abbrev e719 : Expr := (Expr.pi e1 e718)
private abbrev e720 : Expr := (Expr.pi e1 e719)
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e738 : Expr := (Expr.app e737 e5)
private abbrev e739 : Expr := (Expr.app e738 e7)
private abbrev e740 : Expr := (Expr.app e467 e739)
private abbrev e388 : Expr := (Expr.app e41 e5)
private abbrev e741 : Expr := (Expr.app e388 e7)
private abbrev e742 : Expr := (Expr.app e740 e741)
private abbrev e743 : Expr := (Expr.pi e742 e9)
private abbrev e744 : Expr := (Expr.app e737 e7)
private abbrev e745 : Expr := (Expr.app e744 e8)
private abbrev e746 : Expr := (Expr.app e467 e745)
private abbrev e747 : Expr := (Expr.app e658 e8)
private abbrev e748 : Expr := (Expr.app e746 e747)
private abbrev e749 : Expr := (Expr.app e737 e8)
private abbrev e750 : Expr := (Expr.app e749 e127)
private abbrev e751 : Expr := (Expr.app e737 e127)
private abbrev e752 : Expr := (Expr.app e751 e132)
private abbrev e753 : Expr := (Expr.app e476 e752)
private abbrev e754 : Expr := (Expr.app e674 e132)
private abbrev e755 : Expr := (Expr.app e753 e754)
private abbrev e756 : Expr := (Expr.app e755 e5)
private abbrev e757 : Expr := (Expr.app e8 e756)
private abbrev e758 : Expr := (Expr.pi e750 e757)
private abbrev e759 : Expr := (Expr.app e737 e132)
private abbrev e760 : Expr := (Expr.app e759 e169)
private abbrev e761 : Expr := (Expr.app e485 e760)
private abbrev e762 : Expr := (Expr.app e676 e169)
private abbrev e763 : Expr := (Expr.app e761 e762)
private abbrev e764 : Expr := (Expr.app e763 e5)
private abbrev e765 : Expr := (Expr.app e127 e764)
private abbrev e766 : Expr := (Expr.pi e754 e765)
private abbrev e767 : Expr := (Expr.pi e766 e147)
private abbrev e768 : Expr := (Expr.pi e758 e767)
private abbrev e769 : Expr := (Expr.pi e748 e768)
private abbrev e770 : Expr := (Expr.pi e743 e769)
private abbrev e771 : Expr := (Expr.pi e1 e770)
private abbrev e772 : Expr := (Expr.pi e1 e771)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e735 : Expr := (Expr.pi e119 e22)
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e936 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.param 0)))
private abbrev e937 : Expr := (Expr.pi e1 e936)
private abbrev e938 : Expr := (Expr.pi e621 e937)
private abbrev e944 : Expr := (Expr.sort (Level.param 1))
private abbrev e1062 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e1063 : Expr := (Expr.app e1062 e8)
private abbrev e1064 : Expr := (Expr.app e1063 e7)
private abbrev e1065 : Expr := (Expr.app e1064 e5)
private abbrev e1066 : Expr := (Expr.pi e1065 e119)
private abbrev e1067 : Expr := (Expr.pi e7 e1066)
private abbrev e1068 : Expr := (Expr.app e5 e7)
private abbrev e1069 : Expr := (Expr.const 171 [(Level.param 1)])
private abbrev e1070 : Expr := (Expr.app e1069 e8)
private abbrev e1071 : Expr := (Expr.app e1070 e7)
private abbrev e1072 : Expr := (Expr.app e1068 e1071)
private abbrev e1073 : Expr := (Expr.app e1062 e132)
private abbrev e1074 : Expr := (Expr.app e1073 e127)
private abbrev e1075 : Expr := (Expr.app e1074 e5)
private abbrev e949 : Expr := (Expr.app e127 e7)
private abbrev e1076 : Expr := (Expr.app e949 e5)
private abbrev e1077 : Expr := (Expr.pi e1075 e1076)
private abbrev e1078 : Expr := (Expr.pi e127 e1077)
private abbrev e1079 : Expr := (Expr.pi e1072 e1078)
private abbrev e1080 : Expr := (Expr.pi e1067 e1079)
private abbrev e1081 : Expr := (Expr.pi e5 e1080)
private abbrev e1082 : Expr := (Expr.pi e944 e1081)
private abbrev e896 : Expr := (Expr.app e749 e7)
private abbrev e897 : Expr := (Expr.app e467 e896)
private abbrev e898 : Expr := (Expr.app e897 e669)
private abbrev e959 : Expr := (Expr.pi e99 e898)
private abbrev e960 : Expr := (Expr.pi e1 e959)
private abbrev e1337 : Expr := (Expr.pi e1 e960)
private abbrev e246 : Expr := (Expr.app e97 e5)
private abbrev e1432 : Expr := (Expr.app e246 e5)
private abbrev e1433 : Expr := (Expr.pi e1 e1432)
private abbrev e14 : Expr := (Expr.proj 76 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 77 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e38 : Expr := (Expr.const 70 [])
private abbrev e39 : Expr := (Expr.app e27 e38)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e34 : Expr := (Expr.app e30 e33)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e36 : Expr := (Expr.lam e1 e35)
private abbrev e37 : Expr := (Expr.lam e1 e36)
private abbrev e50 : Expr := (Expr.proj 28 0 e5)
private abbrev e51 : Expr := (Expr.lam e46 e50)
private abbrev e52 : Expr := (Expr.lam e1 e51)
private abbrev e53 : Expr := (Expr.lam e2 e52)
private abbrev e67 : Expr := (Expr.const 29 [Level.zero])
private abbrev e68 : Expr := (Expr.app e67 e1)
private abbrev e69 : Expr := (Expr.app e68 e5)
private abbrev e70 : Expr := (Expr.app e69 e5)
private abbrev e71 : Expr := (Expr.lam e1 e70)
private abbrev e83 : Expr := (Expr.proj 71 0 e5)
private abbrev e84 : Expr := (Expr.lam e80 e83)
private abbrev e85 : Expr := (Expr.lam e2 e84)
private abbrev e93 : Expr := (Expr.const 72 [Level.zero])
private abbrev e94 : Expr := (Expr.app e93 e1)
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
private abbrev e939 : Expr := (Expr.const 3 [(Level.succ (Level.max (Level.succ Level.zero) (Level.param 0)))])
private abbrev e940 : Expr := (Expr.lam e1 e936)
private abbrev e941 : Expr := (Expr.app e939 e940)
private abbrev e942 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e943 : Expr := (Expr.app e941 e942)
private abbrev e948 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e950 : Expr := (Expr.app e948 e949)
private abbrev e951 : Expr := (Expr.app e950 e5)
private abbrev e952 : Expr := (Expr.lam e936 e951)
private abbrev e953 : Expr := (Expr.lam e1 e952)
private abbrev e954 : Expr := (Expr.app e943 e953)
private abbrev e955 : Expr := (Expr.app e954 e5)
private abbrev e956 : Expr := (Expr.lam e1 e955)
private abbrev e957 : Expr := (Expr.lam e621 e956)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e112 : Expr := (Expr.const 945 [])
private abbrev e4376 : Expr := (Expr.app e109 e4352)
private abbrev e4369 : Expr := (Expr.app e112 e4352)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e4388 : Expr := (Expr.lam e4355 e14)
private abbrev e4389 : Expr := (Expr.lam e0 e4388)
private abbrev e4390 : Expr := (Expr.app e4389 e1)
private abbrev e4391 : Expr := (Expr.app e4390 e40)
private abbrev e4394 : Expr := (Expr.lam e20 e14)
private abbrev e4395 : Expr := (Expr.app e4394 e40)
private abbrev e4396 : Expr := (Expr.proj 76 0 e40)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4566 : Expr := (Expr.app e4385 e4522)
private abbrev e4523 : Expr := (Expr.app e97 e4522)
private abbrev e4579 : Expr := (Expr.app e4401 e4522)
private abbrev e4581 : Expr := (Expr.app e30 e4522)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e5238 : Expr := (Expr.app e4391 e4352)
private abbrev e5240 : Expr := (Expr.app e4385 e4353)
private abbrev e5233 : Expr := (Expr.app e97 e4353)
private abbrev e5242 : Expr := (Expr.app e4401 e4353)
private abbrev e5244 : Expr := (Expr.app e4396 e4352)
private abbrev e5246 : Expr := (Expr.app e38 e4352)
private abbrev e5248 : Expr := (Expr.app e30 e4353)
private abbrev e5250 : Expr := (Expr.app e37 e4352)
private abbrev e5252 : Expr := (Expr.app e5248 e5)
private abbrev e5253 : Expr := (Expr.lam e1 e5252)
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e6180 : Expr := (Expr.app e5229 e4522)
private abbrev e6181 : Expr := (Expr.app e467 e6180)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e6152 : Expr := (Expr.app e663 e4352)
private abbrev e6182 : Expr := (Expr.app e6152 e4522)
private abbrev e6183 : Expr := (Expr.app e6181 e6182)
private abbrev e6418 : Expr := (Expr.pi e0 e22)
private abbrev e6397 : Expr := (Expr.app e737 e4522)
private abbrev e6398 : Expr := (Expr.app e6397 e4352)
private abbrev e6399 : Expr := (Expr.app e467 e6398)
private abbrev e6400 : Expr := (Expr.app e41 e4522)
private abbrev e6401 : Expr := (Expr.app e6400 e4352)
private abbrev e6402 : Expr := (Expr.app e6399 e6401)
private abbrev e6602 : Expr := (Expr.fvar 2 e1)
private abbrev e2359 : Expr := (Expr.pi e1 e0)
private abbrev e7129 : Expr := (Expr.pi e28 e2359)
private abbrev e958 : Expr := (Expr.const 10 [Level.zero])
private abbrev e7274 : Expr := (Expr.app e4385 e74)
private abbrev e7275 : Expr := (Expr.app e7274 e4352)
private abbrev e7276 : Expr := (Expr.app e4385 e612)
private abbrev e793 : Expr := (Expr.app e97 e612)
private abbrev e7277 : Expr := (Expr.app e7276 e4352)
private abbrev e7271 : Expr := (Expr.app e793 e4352)
private abbrev e7278 : Expr := (Expr.app e4401 e612)
private abbrev e7279 : Expr := (Expr.app e7278 e4352)
private abbrev e7280 : Expr := (Expr.app e4401 e74)
private abbrev e7281 : Expr := (Expr.app e7280 e4352)
private abbrev e7282 : Expr := (Expr.app e30 e74)
private abbrev e7283 : Expr := (Expr.app e7282 e4352)
private abbrev e7284 : Expr := (Expr.app e30 e612)
private abbrev e7285 : Expr := (Expr.app e7284 e4352)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e7286 : Expr := (Expr.lam e4360 e50)
private abbrev e7287 : Expr := (Expr.lam e1 e7286)
private abbrev e7288 : Expr := (Expr.lam e0 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e1)
private abbrev e7290 : Expr := (Expr.app e7289 e56)
private abbrev e7291 : Expr := (Expr.app e7290 e73)
private abbrev e7292 : Expr := (Expr.lam e60 e50)
private abbrev e7293 : Expr := (Expr.lam e1 e7292)
private abbrev e7294 : Expr := (Expr.app e7293 e56)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e7295 : Expr := (Expr.lam e4366 e50)
private abbrev e7296 : Expr := (Expr.app e7295 e73)
private abbrev e7297 : Expr := (Expr.proj 28 0 e73)
private abbrev e7298 : Expr := (Expr.app e71 e56)
private abbrev e7299 : Expr := (Expr.app e68 e56)
private abbrev e7300 : Expr := (Expr.app e7299 e56)
private abbrev e7483 : Expr := (Expr.const 3 [(Level.succ (Level.succ Level.zero))])
private abbrev e7484 : Expr := (Expr.lam e1 e0)
private abbrev e7485 : Expr := (Expr.app e7483 e7484)
private abbrev e7486 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e7487 : Expr := (Expr.app e7485 e7486)
private abbrev e7488 : Expr := (Expr.const 7 [Level.zero,(Level.succ Level.zero)])
private abbrev e7489 : Expr := (Expr.app e7488 e949)
private abbrev e7490 : Expr := (Expr.app e7489 e5)
private abbrev e7491 : Expr := (Expr.lam e0 e7490)
private abbrev e7492 : Expr := (Expr.lam e1 e7491)
private abbrev e7493 : Expr := (Expr.app e7487 e7492)
private abbrev e7494 : Expr := (Expr.app e7493 e5)
private abbrev e7495 : Expr := (Expr.lam e1 e7494)
private abbrev e7496 : Expr := (Expr.lam e28 e7495)
private abbrev e7532 : Expr := (Expr.app e7484 e612)
private abbrev e7533 : Expr := (Expr.app e7484 e5)
private abbrev e7534 : Expr := (Expr.app e7484 e33)
private abbrev e7535 : Expr := (Expr.pi e7533 e7534)
private abbrev e7536 : Expr := (Expr.pi e1 e7535)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e7537 : Expr := (Expr.app e7485 e8)
private abbrev e7538 : Expr := (Expr.app e7537 e7)
private abbrev e7539 : Expr := (Expr.app e7538 e5)
private abbrev e7540 : Expr := (Expr.app e521 e7539)
private abbrev e7541 : Expr := (Expr.lam e1 e7540)
private abbrev e7542 : Expr := (Expr.lam e7536 e7541)
private abbrev e7543 : Expr := (Expr.lam e7532 e7542)
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7510 : Expr := (Expr.pi e1 e7509)
private abbrev e626 : Expr := (Expr.app e5 e612)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e627 : Expr := (Expr.app e127 e33)
private abbrev e628 : Expr := (Expr.pi e228 e627)
private abbrev e629 : Expr := (Expr.pi e1 e628)
private abbrev e7511 : Expr := (Expr.app e7483 e127)
private abbrev e7513 : Expr := (Expr.app e7511 e8)
private abbrev e7515 : Expr := (Expr.app e7513 e7)
private abbrev e7517 : Expr := (Expr.app e7515 e5)
private abbrev e7519 : Expr := (Expr.app e521 e7517)
private abbrev e7521 : Expr := (Expr.lam e1 e7519)
private abbrev e7523 : Expr := (Expr.lam e629 e7521)
private abbrev e7525 : Expr := (Expr.lam e626 e7523)
private abbrev e7527 : Expr := (Expr.lam e7510 e7525)
private abbrev e7528 : Expr := (Expr.app e7527 e7484)
private abbrev e7544 : Expr := (Expr.app e7543 e7486)
private abbrev e7529 : Expr := (Expr.app e7528 e7486)
private abbrev e7545 : Expr := (Expr.app e7487 e7)
private abbrev e7546 : Expr := (Expr.app e7545 e5)
private abbrev e7547 : Expr := (Expr.app e521 e7546)
private abbrev e7548 : Expr := (Expr.lam e1 e7547)
private abbrev e7549 : Expr := (Expr.lam e7536 e7548)
private abbrev e7588 : Expr := (Expr.app e736 e8)
private abbrev e7589 : Expr := (Expr.app e7588 e7)
private abbrev e7590 : Expr := (Expr.app e7589 e5)
private abbrev e7591 : Expr := (Expr.pi e7590 e9)
private abbrev e7592 : Expr := (Expr.pi e7 e7591)
private abbrev e1635 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e7593 : Expr := (Expr.app e1635 e8)
private abbrev e7594 : Expr := (Expr.app e7593 e7)
private abbrev e7595 : Expr := (Expr.app e1068 e7594)
private abbrev e7596 : Expr := (Expr.app e736 e132)
private abbrev e7597 : Expr := (Expr.app e7596 e127)
private abbrev e7598 : Expr := (Expr.app e7597 e5)
private abbrev e7599 : Expr := (Expr.pi e7598 e1076)
private abbrev e7600 : Expr := (Expr.pi e127 e7599)
private abbrev e7601 : Expr := (Expr.pi e7595 e7600)
private abbrev e7602 : Expr := (Expr.pi e7592 e7601)
private abbrev e7603 : Expr := (Expr.pi e5 e7602)
private abbrev e7604 : Expr := (Expr.pi e0 e7603)
private abbrev e1083 : Expr := (Expr.const 172 [Level.zero,(Level.succ Level.zero)])
private abbrev e892 : Expr := (Expr.app e744 e5)
private abbrev e7605 : Expr := (Expr.pi e892 e9)
private abbrev e7606 : Expr := (Expr.pi e1 e7605)
private abbrev e1636 : Expr := (Expr.app e1635 e1)
private abbrev e7607 : Expr := (Expr.app e1636 e7)
private abbrev e7608 : Expr := (Expr.app e1068 e7607)
private abbrev e7609 : Expr := (Expr.app e751 e5)
private abbrev e7610 : Expr := (Expr.pi e7609 e1076)
private abbrev e7611 : Expr := (Expr.pi e1 e7610)
private abbrev e7612 : Expr := (Expr.pi e7608 e7611)
private abbrev e7613 : Expr := (Expr.pi e7606 e7612)
private abbrev e7614 : Expr := (Expr.pi e1 e7613)
private abbrev e1084 : Expr := (Expr.app e1083 e1)
private abbrev e7645 : Expr := (Expr.fvar 2 e6180)
private abbrev e7696 : Expr := (Expr.app e5238 e4522)
private abbrev e7701 : Expr := (Expr.app e5244 e4522)
private abbrev e7702 : Expr := (Expr.app e5246 e4522)
private abbrev e7705 : Expr := (Expr.app e5250 e4522)
private abbrev e7706 : Expr := (Expr.app e5253 e4522)
private abbrev e7707 : Expr := (Expr.app e5248 e4522)
private abbrev e6150 : Expr := (Expr.app e5229 e5)
private abbrev e6151 : Expr := (Expr.app e467 e6150)
private abbrev e6153 : Expr := (Expr.app e6152 e5)
private abbrev e6154 : Expr := (Expr.app e6151 e6153)
private abbrev e8305 : Expr := (Expr.lam e1 e6154)
private abbrev e8306 : Expr := (Expr.app e958 e8305)
private abbrev e8310 : Expr := (Expr.app e8306 e4522)
private abbrev e8311 : Expr := (Expr.pi e8310 e6183)
private abbrev e8312 : Expr := (Expr.fvar 2 e8310)
private abbrev e8307 : Expr := (Expr.app e8306 e5)
private abbrev e6156 : Expr := (Expr.app e5229 e7)
private abbrev e6157 : Expr := (Expr.app e467 e6156)
private abbrev e6158 : Expr := (Expr.app e6152 e7)
private abbrev e6159 : Expr := (Expr.app e6157 e6158)
private abbrev e8308 : Expr := (Expr.pi e8307 e6159)
private abbrev e8309 : Expr := (Expr.pi e1 e8308)
private abbrev e1348 : Expr := (Expr.app e668 e5)
private abbrev e1349 : Expr := (Expr.app e467 e1348)
private abbrev e1350 : Expr := (Expr.app e671 e5)
private abbrev e1351 : Expr := (Expr.app e1349 e1350)
private abbrev e1352 : Expr := (Expr.lam e1 e1351)
private abbrev e1353 : Expr := (Expr.app e958 e1352)
private abbrev e1354 : Expr := (Expr.app e1353 e5)
private abbrev e1355 : Expr := (Expr.pi e1354 e673)
private abbrev e1356 : Expr := (Expr.pi e1 e1355)
private abbrev e1357 : Expr := (Expr.pi e1 e1356)
private abbrev e1358 : Expr := (Expr.const 1124 [])
private abbrev e8313 : Expr := (Expr.lam e1 e8308)
private abbrev e8383 : Expr := (Expr.app e8313 e612)
private abbrev e8384 : Expr := (Expr.pi e611 e8383)
private abbrev e8385 : Expr := (Expr.app e8313 e76)
private abbrev e8386 : Expr := (Expr.pi e1 e8385)
private abbrev e8387 : Expr := (Expr.app e8313 e8)
private abbrev e8388 : Expr := (Expr.pi e8386 e8387)
private abbrev e8389 : Expr := (Expr.pi e8384 e8388)
private abbrev e8390 : Expr := (Expr.pi e1 e8389)
private abbrev e8314 : Expr := (Expr.app e1358 e8313)
private abbrev e8391 : Expr := (Expr.app e8313 e4522)
private abbrev e8392 : Expr := (Expr.pi e8386 e8391)
private abbrev e8393 : Expr := (Expr.pi e8384 e8392)
private abbrev e8377 : Expr := (Expr.app e8314 e4522)
private abbrev e8316 : Expr := (Expr.app e8306 e612)
private abbrev e8317 : Expr := (Expr.app e5229 e612)
private abbrev e8395 : Expr := (Expr.app e467 e8317)
private abbrev e8396 : Expr := (Expr.app e8395 e7)
private abbrev e8397 : Expr := (Expr.pi e5 e8396)
private abbrev e8398 : Expr := (Expr.pi e9 e8397)
private abbrev e8318 : Expr := (Expr.app e485 e8317)
private abbrev e8319 : Expr := (Expr.app e6152 e612)
private abbrev e8399 : Expr := (Expr.app e8395 e8319)
private abbrev e8400 : Expr := (Expr.pi e8319 e8399)
private abbrev e8320 : Expr := (Expr.app e8318 e8319)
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
private abbrev e8411 : Expr := (Expr.app e8410 e4352)
private abbrev e8412 : Expr := (Expr.app e8411 e612)
private abbrev e8413 : Expr := (Expr.app e87 e8)
private abbrev e8414 : Expr := (Expr.app e8413 e5)
private abbrev e8415 : Expr := (Expr.app e8414 e7)
private abbrev e8416 : Expr := (Expr.lam e1 e8415)
private abbrev e8417 : Expr := (Expr.lam e1 e8416)
private abbrev e8418 : Expr := (Expr.lam e89 e8417)
private abbrev e8419 : Expr := (Expr.app e8418 e96)
private abbrev e8420 : Expr := (Expr.app e246 e7)
private abbrev e8421 : Expr := (Expr.lam e1 e8420)
private abbrev e8422 : Expr := (Expr.lam e1 e8421)
private abbrev e8423 : Expr := (Expr.app e8422 e4352)
private abbrev e8424 : Expr := (Expr.app e246 e4352)
private abbrev e8425 : Expr := (Expr.lam e1 e8424)
private abbrev e8426 : Expr := (Expr.app e8425 e612)
private abbrev e8321 : Expr := (Expr.app e8320 e4369)
private abbrev e8427 : Expr := (Expr.pi e8316 e8399)
private abbrev e8322 : Expr := (Expr.lam e8316 e8321)
private abbrev e8394 : Expr := (Expr.fvar 1 e8316)
private abbrev e8428 : Expr := (Expr.pi e611 e8427)
private abbrev e8323 : Expr := (Expr.lam e611 e8322)
private abbrev e6097 : Expr := (Expr.fvar 1 e611)
private abbrev e8378 : Expr := (Expr.app e8377 e8323)
private abbrev e8429 : Expr := (Expr.app e8306 e6099)
private abbrev e1385 : Expr := (Expr.const 1123 [])
private abbrev e6155 : Expr := (Expr.pi e6154 e9)
private abbrev e6160 : Expr := (Expr.app e5229 e8)
private abbrev e6161 : Expr := (Expr.app e5229 e127)
private abbrev e6162 : Expr := (Expr.app e476 e6161)
private abbrev e6163 : Expr := (Expr.app e6152 e127)
private abbrev e6164 : Expr := (Expr.app e6162 e6163)
private abbrev e6165 : Expr := (Expr.app e6164 e5)
private abbrev e6166 : Expr := (Expr.app e8 e6165)
private abbrev e6167 : Expr := (Expr.pi e6160 e6166)
private abbrev e6168 : Expr := (Expr.app e5229 e132)
private abbrev e6169 : Expr := (Expr.app e485 e6168)
private abbrev e6170 : Expr := (Expr.app e6152 e132)
private abbrev e6171 : Expr := (Expr.app e6169 e6170)
private abbrev e6172 : Expr := (Expr.app e6171 e5)
private abbrev e6173 : Expr := (Expr.app e127 e6172)
private abbrev e6174 : Expr := (Expr.pi e6163 e6173)
private abbrev e6175 : Expr := (Expr.pi e6174 e147)
private abbrev e6176 : Expr := (Expr.pi e6167 e6175)
private abbrev e6177 : Expr := (Expr.pi e6159 e6176)
private abbrev e6178 : Expr := (Expr.pi e6155 e6177)
private abbrev e6179 : Expr := (Expr.pi e1 e6178)
private abbrev e8326 : Expr := (Expr.app e1385 e4352)
private abbrev e6184 : Expr := (Expr.pi e6183 e9)
private abbrev e6185 : Expr := (Expr.app e476 e6180)
private abbrev e6186 : Expr := (Expr.app e6185 e6182)
private abbrev e6187 : Expr := (Expr.app e6186 e5)
private abbrev e6188 : Expr := (Expr.app e8 e6187)
private abbrev e6189 : Expr := (Expr.pi e6180 e6188)
private abbrev e6190 : Expr := (Expr.app e485 e6180)
private abbrev e6191 : Expr := (Expr.app e6190 e6182)
private abbrev e6192 : Expr := (Expr.app e6191 e5)
private abbrev e6193 : Expr := (Expr.app e127 e6192)
private abbrev e6194 : Expr := (Expr.pi e6182 e6193)
private abbrev e6195 : Expr := (Expr.pi e6194 e147)
private abbrev e6196 : Expr := (Expr.pi e6189 e6195)
private abbrev e6197 : Expr := (Expr.pi e6183 e6196)
private abbrev e6198 : Expr := (Expr.pi e6184 e6197)
private abbrev e8430 : Expr := (Expr.app e8326 e4522)
private abbrev e8431 : Expr := (Expr.app e5229 e6099)
private abbrev e8432 : Expr := (Expr.app e467 e8431)
private abbrev e8433 : Expr := (Expr.app e6152 e6099)
private abbrev e8434 : Expr := (Expr.app e8432 e8433)
private abbrev e8435 : Expr := (Expr.lam e6183 e8434)
private abbrev e6199 : Expr := (Expr.fvar 2 e6183)
private abbrev e8478 : Expr := (Expr.app e8435 e6187)
private abbrev e8479 : Expr := (Expr.pi e6180 e8478)
private abbrev e8480 : Expr := (Expr.app e8435 e6192)
private abbrev e8481 : Expr := (Expr.pi e6182 e8480)
private abbrev e8482 : Expr := (Expr.app e8435 e8)
private abbrev e8483 : Expr := (Expr.pi e8481 e8482)
private abbrev e8484 : Expr := (Expr.pi e8479 e8483)
private abbrev e8485 : Expr := (Expr.pi e6183 e8484)
private abbrev e8436 : Expr := (Expr.app e8430 e8435)
private abbrev e8473 : Expr := (Expr.fvar 2 e8429)
private abbrev e8486 : Expr := (Expr.app e7496 e8305)
private abbrev e8487 : Expr := (Expr.app e8486 e6099)
private abbrev e8488 : Expr := (Expr.app e8305 e7)
private abbrev e8489 : Expr := (Expr.app e7488 e8488)
private abbrev e8490 : Expr := (Expr.app e8489 e5)
private abbrev e8491 : Expr := (Expr.lam e0 e8490)
private abbrev e8492 : Expr := (Expr.lam e1 e8491)
private abbrev e8493 : Expr := (Expr.app e7487 e8492)
private abbrev e8494 : Expr := (Expr.app e8493 e5)
private abbrev e8495 : Expr := (Expr.lam e1 e8494)
private abbrev e8496 : Expr := (Expr.app e8495 e6099)
private abbrev e8497 : Expr := (Expr.app e8493 e6099)
private abbrev e8498 : Expr := (Expr.app e7529 e8492)
private abbrev e8499 : Expr := (Expr.app e8498 e4522)
private abbrev e8500 : Expr := (Expr.app e7549 e8492)
private abbrev e8501 : Expr := (Expr.app e8492 e5)
private abbrev e8502 : Expr := (Expr.app e8501 e8494)
private abbrev e8503 : Expr := (Expr.lam e1 e8502)
private abbrev e8504 : Expr := (Expr.app e8503 e4522)
private abbrev e8505 : Expr := (Expr.app e8492 e4522)
private abbrev e8506 : Expr := (Expr.app e8493 e4522)
private abbrev e8507 : Expr := (Expr.app e8505 e8506)
private abbrev e8508 : Expr := (Expr.app e8305 e4522)
private abbrev e8509 : Expr := (Expr.app e7488 e8508)
private abbrev e8510 : Expr := (Expr.app e8509 e5)
private abbrev e8511 : Expr := (Expr.lam e0 e8510)
private abbrev e8512 : Expr := (Expr.app e8511 e8506)
private abbrev e8513 : Expr := (Expr.app e8509 e8506)
private abbrev e8474 : Expr := (Expr.proj 7 0 e8473)
private abbrev e8520 : Expr := (Expr.app e8435 e8474)
private abbrev e8521 : Expr := (Expr.pi e8481 e8520)
private abbrev e8522 : Expr := (Expr.pi e8479 e8521)
private abbrev e8475 : Expr := (Expr.app e8436 e8474)
private abbrev e8525 : Expr := (Expr.app e8432 e7)
private abbrev e8526 : Expr := (Expr.pi e8431 e8525)
private abbrev e8527 : Expr := (Expr.pi e9 e8526)
private abbrev e8438 : Expr := (Expr.app e476 e8431)
private abbrev e8528 : Expr := (Expr.pi e8431 e8434)
private abbrev e8439 : Expr := (Expr.app e8438 e8433)
private abbrev e1397 : Expr := (Expr.const 1129 [])
private abbrev e7372 : Expr := (Expr.app e5233 e5)
private abbrev e8529 : Expr := (Expr.app e5233 e33)
private abbrev e8530 : Expr := (Expr.pi e7372 e8529)
private abbrev e8531 : Expr := (Expr.pi e1 e8530)
private abbrev e8337 : Expr := (Expr.app e1397 e4353)
private abbrev e8532 : Expr := (Expr.app e5233 e4522)
private abbrev e7426 : Expr := (Expr.app e5233 e6099)
private abbrev e8533 : Expr := (Expr.pi e8532 e7426)
private abbrev e8440 : Expr := (Expr.app e8337 e4522)
private abbrev e8534 : Expr := (Expr.app e5240 e4522)
private abbrev e8535 : Expr := (Expr.app e5242 e4522)
private abbrev e8523 : Expr := (Expr.app e8440 e7645)
private abbrev e8536 : Expr := (Expr.app e5240 e6099)
private abbrev e8537 : Expr := (Expr.app e5238 e6099)
private abbrev e8538 : Expr := (Expr.app e5244 e6099)
private abbrev e8539 : Expr := (Expr.app e5242 e6099)
private abbrev e8540 : Expr := (Expr.app e5248 e6099)
private abbrev e8541 : Expr := (Expr.app e5246 e6099)
private abbrev e8542 : Expr := (Expr.app e5250 e6099)
private abbrev e8543 : Expr := (Expr.app e5253 e6099)
private abbrev e8524 : Expr := (Expr.app e8439 e8523)
private abbrev e8544 : Expr := (Expr.pi e6180 e8434)
private abbrev e8441 : Expr := (Expr.app e8440 e5)
private abbrev e8442 : Expr := (Expr.app e8439 e8441)
private abbrev e8443 : Expr := (Expr.lam e6180 e8442)
private abbrev e8545 : Expr := (Expr.app e6186 e7645)
private abbrev e8546 : Expr := (Expr.app e8435 e8545)
private abbrev e8476 : Expr := (Expr.app e8475 e8443)
private abbrev e1404 : Expr := (Expr.const 1122 [])
private abbrev e6368 : Expr := (Expr.app e738 e4352)
private abbrev e6369 : Expr := (Expr.app e467 e6368)
private abbrev e6370 : Expr := (Expr.app e388 e4352)
private abbrev e6371 : Expr := (Expr.app e6369 e6370)
private abbrev e6372 : Expr := (Expr.pi e6371 e9)
private abbrev e6373 : Expr := (Expr.app e744 e4352)
private abbrev e6374 : Expr := (Expr.app e467 e6373)
private abbrev e6375 : Expr := (Expr.app e658 e4352)
private abbrev e6376 : Expr := (Expr.app e6374 e6375)
private abbrev e6377 : Expr := (Expr.app e749 e4352)
private abbrev e6378 : Expr := (Expr.app e751 e4352)
private abbrev e6379 : Expr := (Expr.app e476 e6378)
private abbrev e6380 : Expr := (Expr.app e674 e4352)
private abbrev e6381 : Expr := (Expr.app e6379 e6380)
private abbrev e6382 : Expr := (Expr.app e6381 e5)
private abbrev e6383 : Expr := (Expr.app e8 e6382)
private abbrev e6384 : Expr := (Expr.pi e6377 e6383)
private abbrev e6385 : Expr := (Expr.app e759 e4352)
private abbrev e6386 : Expr := (Expr.app e485 e6385)
private abbrev e6387 : Expr := (Expr.app e676 e4352)
private abbrev e6388 : Expr := (Expr.app e6386 e6387)
private abbrev e6389 : Expr := (Expr.app e6388 e5)
private abbrev e6390 : Expr := (Expr.app e127 e6389)
private abbrev e6391 : Expr := (Expr.pi e6380 e6390)
private abbrev e6392 : Expr := (Expr.pi e6391 e147)
private abbrev e6393 : Expr := (Expr.pi e6384 e6392)
private abbrev e6394 : Expr := (Expr.pi e6376 e6393)
private abbrev e6395 : Expr := (Expr.pi e6372 e6394)
private abbrev e6396 : Expr := (Expr.pi e1 e6395)
private abbrev e8343 : Expr := (Expr.app e1404 e4352)
private abbrev e6403 : Expr := (Expr.pi e6402 e9)
private abbrev e6404 : Expr := (Expr.app e476 e6398)
private abbrev e6405 : Expr := (Expr.app e6404 e6401)
private abbrev e6406 : Expr := (Expr.app e6405 e5)
private abbrev e6407 : Expr := (Expr.app e8 e6406)
private abbrev e6408 : Expr := (Expr.pi e6398 e6407)
private abbrev e6409 : Expr := (Expr.app e485 e6398)
private abbrev e6410 : Expr := (Expr.app e6409 e6401)
private abbrev e6411 : Expr := (Expr.app e6410 e5)
private abbrev e6412 : Expr := (Expr.app e127 e6411)
private abbrev e6413 : Expr := (Expr.pi e6401 e6412)
private abbrev e6414 : Expr := (Expr.pi e6413 e147)
private abbrev e6415 : Expr := (Expr.pi e6408 e6414)
private abbrev e6416 : Expr := (Expr.pi e6402 e6415)
private abbrev e6417 : Expr := (Expr.pi e6403 e6416)
private abbrev e8445 : Expr := (Expr.app e8343 e4522)
private abbrev e8446 : Expr := (Expr.lam e6402 e8434)
private abbrev e6419 : Expr := (Expr.fvar 2 e6402)
private abbrev e8552 : Expr := (Expr.app e8446 e6406)
private abbrev e8553 : Expr := (Expr.pi e6398 e8552)
private abbrev e8554 : Expr := (Expr.app e8446 e6411)
private abbrev e8555 : Expr := (Expr.pi e6401 e8554)
private abbrev e8556 : Expr := (Expr.app e8446 e8)
private abbrev e8557 : Expr := (Expr.pi e8555 e8556)
private abbrev e8558 : Expr := (Expr.pi e8553 e8557)
private abbrev e8559 : Expr := (Expr.pi e6402 e8558)
private abbrev e8447 : Expr := (Expr.app e8445 e8446)
private abbrev e1419 : Expr := (Expr.const 1128 [])
private abbrev e6592 : Expr := (Expr.app e4523 e5)
private abbrev e8560 : Expr := (Expr.app e6397 e7)
private abbrev e8561 : Expr := (Expr.app e467 e8560)
private abbrev e8562 : Expr := (Expr.app e6400 e7)
private abbrev e8563 : Expr := (Expr.app e8561 e8562)
private abbrev e8564 : Expr := (Expr.pi e6592 e8563)
private abbrev e8565 : Expr := (Expr.pi e1 e8564)
private abbrev e8448 : Expr := (Expr.app e1419 e4522)
private abbrev e8566 : Expr := (Expr.app e4523 e4352)
private abbrev e8567 : Expr := (Expr.pi e8566 e6402)
private abbrev e8449 : Expr := (Expr.app e8448 e4352)
private abbrev e8547 : Expr := (Expr.fvar 2 e6182)
private abbrev e8568 : Expr := (Expr.app e4566 e4352)
private abbrev e8569 : Expr := (Expr.app e4579 e4352)
private abbrev e8570 : Expr := (Expr.app e4581 e4352)
private abbrev e8571 : Expr := (Expr.app e8411 e4522)
private abbrev e8572 : Expr := (Expr.app e8425 e4522)
private abbrev e8548 : Expr := (Expr.app e8449 e8547)
private abbrev e8573 : Expr := (Expr.app e8446 e8548)
private abbrev e8574 : Expr := (Expr.pi e8555 e8573)
private abbrev e8575 : Expr := (Expr.pi e8553 e8574)
private abbrev e8549 : Expr := (Expr.app e8447 e8548)
private abbrev e8453 : Expr := (Expr.app e6397 e5)
private abbrev e8579 : Expr := (Expr.pi e8453 e9)
private abbrev e8580 : Expr := (Expr.pi e1 e8579)
private abbrev e8581 : Expr := (Expr.app e5 e4522)
private abbrev e8582 : Expr := (Expr.app e1636 e4522)
private abbrev e8583 : Expr := (Expr.app e8581 e8582)
private abbrev e8584 : Expr := (Expr.pi e8453 e1076)
private abbrev e8585 : Expr := (Expr.pi e1 e8584)
private abbrev e8586 : Expr := (Expr.pi e8583 e8585)
private abbrev e8587 : Expr := (Expr.pi e8580 e8586)
private abbrev e8452 : Expr := (Expr.app e1084 e4522)
private abbrev e8588 : Expr := (Expr.app e6397 e6602)
private abbrev e8589 : Expr := (Expr.app e41 e6602)
private abbrev e8590 : Expr := (Expr.app e8589 e6099)
private abbrev e8593 : Expr := (Expr.pi e8588 e9)
private abbrev e8591 : Expr := (Expr.lam e8588 e8590)
private abbrev e8592 : Expr := (Expr.fvar 3 e8588)
private abbrev e8454 : Expr := (Expr.app e658 e6099)
private abbrev e8455 : Expr := (Expr.lam e8453 e8454)
private abbrev e8456 : Expr := (Expr.lam e1 e8455)
private abbrev e8594 : Expr := (Expr.app e8456 e4522)
private abbrev e8595 : Expr := (Expr.app e8594 e8582)
private abbrev e8596 : Expr := (Expr.app e8456 e7)
private abbrev e8597 : Expr := (Expr.app e8596 e5)
private abbrev e8598 : Expr := (Expr.pi e8453 e8597)
private abbrev e8599 : Expr := (Expr.pi e1 e8598)
private abbrev e8600 : Expr := (Expr.pi e8595 e8599)
private abbrev e8457 : Expr := (Expr.app e8452 e8456)
private abbrev e1434 : Expr := (Expr.const 190 [])
private abbrev e6631 : Expr := (Expr.app e97 e6099)
private abbrev e8601 : Expr := (Expr.app e6631 e6099)
private abbrev e8458 : Expr := (Expr.app e1434 e6099)
private abbrev e8602 : Expr := (Expr.app e6397 e4522)
private abbrev e8603 : Expr := (Expr.app e6400 e6099)
private abbrev e8604 : Expr := (Expr.lam e8602 e8603)
private abbrev e8605 : Expr := (Expr.app e8604 e8582)
private abbrev e8606 : Expr := (Expr.app e4391 e4522)
private abbrev e8607 : Expr := (Expr.app e8606 e6099)
private abbrev e8608 : Expr := (Expr.app e4385 e6099)
private abbrev e8609 : Expr := (Expr.app e8608 e6099)
private abbrev e8610 : Expr := (Expr.app e4401 e6099)
private abbrev e8611 : Expr := (Expr.app e8610 e6099)
private abbrev e8612 : Expr := (Expr.app e4396 e4522)
private abbrev e8613 : Expr := (Expr.app e8612 e6099)
private abbrev e8614 : Expr := (Expr.app e38 e4522)
private abbrev e8615 : Expr := (Expr.app e8614 e6099)
private abbrev e8616 : Expr := (Expr.app e30 e6099)
private abbrev e8617 : Expr := (Expr.app e8616 e6099)
private abbrev e8618 : Expr := (Expr.app e37 e4522)
private abbrev e8619 : Expr := (Expr.app e8618 e6099)
private abbrev e8620 : Expr := (Expr.app e8616 e5)
private abbrev e8621 : Expr := (Expr.lam e1 e8620)
private abbrev e8622 : Expr := (Expr.app e8621 e6099)
private abbrev e8459 : Expr := (Expr.app e8457 e8458)
private abbrev e8623 : Expr := (Expr.app e8456 e4352)
private abbrev e8624 : Expr := (Expr.app e8623 e5)
private abbrev e8625 : Expr := (Expr.pi e6398 e8624)
private abbrev e8460 : Expr := (Expr.app e8459 e4352)
private abbrev e8576 : Expr := (Expr.fvar 2 e6398)
private abbrev e8626 : Expr := (Expr.app e8623 e8576)
private abbrev e8577 : Expr := (Expr.app e8460 e8576)
private abbrev e8627 : Expr := (Expr.lam e6398 e8431)
private abbrev e8628 : Expr := (Expr.app e8627 e8576)
private abbrev e8578 : Expr := (Expr.app e8439 e8577)
private abbrev e8629 : Expr := (Expr.pi e6398 e8434)
private abbrev e8461 : Expr := (Expr.app e8460 e5)
private abbrev e8462 : Expr := (Expr.app e8439 e8461)
private abbrev e8463 : Expr := (Expr.lam e6398 e8462)
private abbrev e8630 : Expr := (Expr.app e6405 e8576)
private abbrev e8631 : Expr := (Expr.app e8446 e8630)
private abbrev e8550 : Expr := (Expr.app e8549 e8463)
private abbrev e8634 : Expr := (Expr.pi e5 e8525)
private abbrev e8635 : Expr := (Expr.pi e9 e8634)
private abbrev e8465 : Expr := (Expr.app e485 e8431)
private abbrev e8636 : Expr := (Expr.pi e8433 e8434)
private abbrev e8466 : Expr := (Expr.app e8465 e8433)
private abbrev e8632 : Expr := (Expr.fvar 2 e6401)
private abbrev e8637 : Expr := (Expr.app e8606 e4352)
private abbrev e8638 : Expr := (Expr.app e8612 e4352)
private abbrev e8639 : Expr := (Expr.app e8614 e4352)
private abbrev e8640 : Expr := (Expr.app e8618 e4352)
private abbrev e8641 : Expr := (Expr.app e8411 e6099)
private abbrev e8642 : Expr := (Expr.app e8425 e6099)
private abbrev e8643 : Expr := (Expr.app e6631 e4352)
private abbrev e8644 : Expr := (Expr.app e8621 e4352)
private abbrev e8645 : Expr := (Expr.app e8616 e4352)
private abbrev e8646 : Expr := (Expr.app e8608 e4352)
private abbrev e8647 : Expr := (Expr.app e8610 e4352)
private abbrev e8633 : Expr := (Expr.app e8466 e8632)
private abbrev e8648 : Expr := (Expr.pi e6401 e8434)
private abbrev e8467 : Expr := (Expr.app e8466 e5)
private abbrev e8468 : Expr := (Expr.lam e6401 e8467)
private abbrev e8649 : Expr := (Expr.app e6410 e8632)
private abbrev e8650 : Expr := (Expr.app e8446 e8649)
private abbrev e8551 : Expr := (Expr.app e8550 e8468)
private abbrev e8450 : Expr := (Expr.app e8449 e5)
private abbrev e8651 : Expr := (Expr.app e8446 e8450)
private abbrev e8652 : Expr := (Expr.pi e6182 e8651)
private abbrev e8451 : Expr := (Expr.app e8447 e8450)
private abbrev e8464 : Expr := (Expr.app e8451 e8463)
private abbrev e8469 : Expr := (Expr.app e8464 e8468)
private abbrev e8470 : Expr := (Expr.lam e6182 e8469)
private abbrev e8653 : Expr := (Expr.app e6191 e8547)
private abbrev e8654 : Expr := (Expr.app e8435 e8653)
private abbrev e8477 : Expr := (Expr.app e8476 e8470)
private abbrev e1293 : Expr := (Expr.proj 7 0 e5)
private abbrev e8655 : Expr := (Expr.app e8435 e1293)
private abbrev e8656 : Expr := (Expr.pi e8429 e8655)
private abbrev e8437 : Expr := (Expr.app e8436 e1293)
private abbrev e8444 : Expr := (Expr.app e8437 e8443)
private abbrev e8471 : Expr := (Expr.app e8444 e8470)
private abbrev e8472 : Expr := (Expr.lam e8429 e8471)
private abbrev e8325 : Expr := (Expr.app e8306 e76)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e8328 : Expr := (Expr.app e5229 e100)
private abbrev e8329 : Expr := (Expr.app e467 e8328)
private abbrev e8330 : Expr := (Expr.app e6152 e100)
private abbrev e8331 : Expr := (Expr.app e8329 e8330)
private abbrev e8332 : Expr := (Expr.lam e6159 e8331)
private abbrev e8657 : Expr := (Expr.app e8332 e1293)
private abbrev e8658 : Expr := (Expr.pi e8325 e8657)
private abbrev e8659 : Expr := (Expr.pi e1 e8658)
private abbrev e8327 : Expr := (Expr.app e8326 e7)
private abbrev e8333 : Expr := (Expr.app e8327 e8332)
private abbrev e8334 : Expr := (Expr.app e8333 e1293)
private abbrev e8335 : Expr := (Expr.app e476 e8328)
private abbrev e8336 : Expr := (Expr.app e8335 e8330)
private abbrev e8338 : Expr := (Expr.app e8337 e8)
private abbrev e8339 : Expr := (Expr.app e8338 e5)
private abbrev e8340 : Expr := (Expr.app e8336 e8339)
private abbrev e8341 : Expr := (Expr.lam e6156 e8340)
private abbrev e8342 : Expr := (Expr.app e8334 e8341)
private abbrev e8344 : Expr := (Expr.app e8343 e8)
private abbrev e8345 : Expr := (Expr.app e467 e6377)
private abbrev e8346 : Expr := (Expr.app e668 e4352)
private abbrev e8347 : Expr := (Expr.app e8345 e8346)
private abbrev e253 : Expr := (Expr.app e32 e127)
private abbrev e8348 : Expr := (Expr.app e5229 e253)
private abbrev e8349 : Expr := (Expr.app e467 e8348)
private abbrev e8350 : Expr := (Expr.app e6152 e253)
private abbrev e8351 : Expr := (Expr.app e8349 e8350)
private abbrev e8352 : Expr := (Expr.lam e8347 e8351)
private abbrev e8353 : Expr := (Expr.app e8344 e8352)
private abbrev e1420 : Expr := (Expr.app e1419 e8)
private abbrev e8354 : Expr := (Expr.app e1420 e4352)
private abbrev e8355 : Expr := (Expr.app e8354 e5)
private abbrev e8356 : Expr := (Expr.app e8353 e8355)
private abbrev e8357 : Expr := (Expr.app e476 e8348)
private abbrev e8358 : Expr := (Expr.app e8357 e8350)
private abbrev e1426 : Expr := (Expr.app e1084 e127)
private abbrev e1427 : Expr := (Expr.app e759 e5)
private abbrev e265 : Expr := (Expr.app e32 e169)
private abbrev e1428 : Expr := (Expr.app e658 e265)
private abbrev e1429 : Expr := (Expr.lam e1427 e1428)
private abbrev e1430 : Expr := (Expr.lam e1 e1429)
private abbrev e1431 : Expr := (Expr.app e1426 e1430)
private abbrev e1435 : Expr := (Expr.app e1434 e253)
private abbrev e1436 : Expr := (Expr.app e1431 e1435)
private abbrev e8359 : Expr := (Expr.app e1436 e4352)
private abbrev e8360 : Expr := (Expr.app e8359 e5)
private abbrev e8361 : Expr := (Expr.app e8358 e8360)
private abbrev e8362 : Expr := (Expr.lam e6377 e8361)
private abbrev e8363 : Expr := (Expr.app e8356 e8362)
private abbrev e8364 : Expr := (Expr.app e485 e8348)
private abbrev e8365 : Expr := (Expr.app e8364 e8350)
private abbrev e8366 : Expr := (Expr.app e8365 e5)
private abbrev e8367 : Expr := (Expr.lam e8346 e8366)
private abbrev e8368 : Expr := (Expr.app e8363 e8367)
private abbrev e8369 : Expr := (Expr.lam e6158 e8368)
private abbrev e8370 : Expr := (Expr.app e8342 e8369)
private abbrev e8371 : Expr := (Expr.lam e8325 e8370)
private abbrev e8372 : Expr := (Expr.lam e1 e8371)
private abbrev e8661 : Expr := (Expr.pi e8429 e8434)
private abbrev e8660 : Expr := (Expr.app e8313 e6099)
private abbrev e8379 : Expr := (Expr.app e8378 e8372)
private abbrev e8382 : Expr := (Expr.app e8379 e8312)
private abbrev e8380 : Expr := (Expr.app e8379 e5)
private abbrev e8381 : Expr := (Expr.lam e8310 e8380)
private abbrev e8315 : Expr := (Expr.app e8314 e7)
private abbrev e8324 : Expr := (Expr.app e8315 e8323)
private abbrev e8373 : Expr := (Expr.app e8324 e8372)
private abbrev e8374 : Expr := (Expr.app e8373 e5)
private abbrev e8375 : Expr := (Expr.lam e8307 e8374)
private abbrev e8376 : Expr := (Expr.lam e1 e8375)
private abbrev e1359 : Expr := (Expr.app e676 e5)
private abbrev e1360 : Expr := (Expr.app e467 e1359)
private abbrev e1361 : Expr := (Expr.app e679 e5)
private abbrev e1362 : Expr := (Expr.app e1360 e1361)
private abbrev e1363 : Expr := (Expr.lam e1 e1362)
private abbrev e1364 : Expr := (Expr.app e958 e1363)
private abbrev e1365 : Expr := (Expr.app e1364 e5)
private abbrev e1366 : Expr := (Expr.app e676 e7)
private abbrev e1367 : Expr := (Expr.app e467 e1366)
private abbrev e1368 : Expr := (Expr.app e679 e7)
private abbrev e1369 : Expr := (Expr.app e1367 e1368)
private abbrev e1370 : Expr := (Expr.pi e1365 e1369)
private abbrev e1371 : Expr := (Expr.lam e1 e1370)
private abbrev e1372 : Expr := (Expr.app e1358 e1371)
private abbrev e1373 : Expr := (Expr.app e1372 e7)
private abbrev e1374 : Expr := (Expr.app e1364 e612)
private abbrev e1375 : Expr := (Expr.app e676 e612)
private abbrev e1376 : Expr := (Expr.app e485 e1375)
private abbrev e1377 : Expr := (Expr.app e679 e612)
private abbrev e1378 : Expr := (Expr.app e1376 e1377)
private abbrev e1379 : Expr := (Expr.app e112 e132)
private abbrev e1380 : Expr := (Expr.app e1378 e1379)
private abbrev e1381 : Expr := (Expr.lam e1374 e1380)
private abbrev e1382 : Expr := (Expr.lam e611 e1381)
private abbrev e1383 : Expr := (Expr.app e1373 e1382)
private abbrev e1384 : Expr := (Expr.app e1364 e76)
private abbrev e1386 : Expr := (Expr.app e1385 e132)
private abbrev e1387 : Expr := (Expr.app e1386 e7)
private abbrev e1388 : Expr := (Expr.app e685 e100)
private abbrev e1389 : Expr := (Expr.app e467 e1388)
private abbrev e1390 : Expr := (Expr.app e688 e100)
private abbrev e1391 : Expr := (Expr.app e1389 e1390)
private abbrev e1392 : Expr := (Expr.lam e1369 e1391)
private abbrev e1393 : Expr := (Expr.app e1387 e1392)
private abbrev e1394 : Expr := (Expr.app e1393 e1293)
private abbrev e1395 : Expr := (Expr.app e476 e1388)
private abbrev e1396 : Expr := (Expr.app e1395 e1390)
private abbrev e1398 : Expr := (Expr.app e1397 e265)
private abbrev e1399 : Expr := (Expr.app e1398 e8)
private abbrev e1400 : Expr := (Expr.app e1399 e5)
private abbrev e1401 : Expr := (Expr.app e1396 e1400)
private abbrev e1402 : Expr := (Expr.lam e1366 e1401)
private abbrev e1403 : Expr := (Expr.app e1394 e1402)
private abbrev e1405 : Expr := (Expr.app e1404 e169)
private abbrev e1406 : Expr := (Expr.app e1405 e8)
private abbrev e1407 : Expr := (Expr.app e749 e169)
private abbrev e1408 : Expr := (Expr.app e467 e1407)
private abbrev e1409 : Expr := (Expr.app e668 e169)
private abbrev e1410 : Expr := (Expr.app e1408 e1409)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e1411 : Expr := (Expr.app e41 e286)
private abbrev e1412 : Expr := (Expr.app e1411 e253)
private abbrev e1413 : Expr := (Expr.app e467 e1412)
private abbrev e1414 : Expr := (Expr.app e663 e286)
private abbrev e1415 : Expr := (Expr.app e1414 e253)
private abbrev e1416 : Expr := (Expr.app e1413 e1415)
private abbrev e1417 : Expr := (Expr.lam e1410 e1416)
private abbrev e1418 : Expr := (Expr.app e1406 e1417)
private abbrev e1421 : Expr := (Expr.app e1420 e169)
private abbrev e1422 : Expr := (Expr.app e1421 e5)
private abbrev e1423 : Expr := (Expr.app e1418 e1422)
private abbrev e1424 : Expr := (Expr.app e476 e1412)
private abbrev e1425 : Expr := (Expr.app e1424 e1415)
private abbrev e1437 : Expr := (Expr.app e1436 e286)
private abbrev e1438 : Expr := (Expr.app e1437 e5)
private abbrev e1439 : Expr := (Expr.app e1425 e1438)
private abbrev e1440 : Expr := (Expr.lam e1407 e1439)
private abbrev e1441 : Expr := (Expr.app e1423 e1440)
private abbrev e1442 : Expr := (Expr.app e485 e1412)
private abbrev e1443 : Expr := (Expr.app e1442 e1415)
private abbrev e1444 : Expr := (Expr.app e1443 e5)
private abbrev e1445 : Expr := (Expr.lam e1409 e1444)
private abbrev e1446 : Expr := (Expr.app e1441 e1445)
private abbrev e1447 : Expr := (Expr.lam e1368 e1446)
private abbrev e1448 : Expr := (Expr.app e1403 e1447)
private abbrev e1449 : Expr := (Expr.lam e1384 e1448)
private abbrev e1450 : Expr := (Expr.lam e1 e1449)
private abbrev e1451 : Expr := (Expr.app e1383 e1450)
private abbrev e1452 : Expr := (Expr.app e1451 e5)
private abbrev e1453 : Expr := (Expr.lam e1354 e1452)
private abbrev e1454 : Expr := (Expr.lam e1 e1453)
private abbrev e1455 : Expr := (Expr.lam e1 e1454)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c6 : G.1.constType 70 0 e29 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c18 : G.1.constType 945 0 e111 0
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0
  c48 : G.1.constType 1117 1 e82 0
  c49 : G.1.constType 1124 0 e620 0
  c50 : G.1.constType 22 0 e0 0
  c51 : G.1.constType 1 0 e1 0
  c55 : G.1.constType 1123 0 e699 0
  c56 : G.1.constType 1129 0 e720 0
  c58 : G.1.constType 1122 0 e772 0
  c59 : G.1.constType 170 1 e735 0
  c63 : G.1.constType 10 1 e938 0
  c68 : G.1.constType 172 2 e1082 0
  c86 : G.1.constType 1128 0 e1337 0
  c88 : G.1.constType 190 0 e1433 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v6 : G.1.constValue 70 e37 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v48 : G.1.constValue 1117 e610 0
  v63 : G.1.constValue 10 e957 0
  plain2 : G.1.natOpClass 79 = 0
  elim2 : G.1.eliminator 79 = false
  plain4 : G.1.natOpClass 80 = 0
  elim4 : G.1.eliminator 80 = false
  plain6 : G.1.natOpClass 70 = 0
  elim6 : G.1.eliminator 70 = false
  plain7 : G.1.natOpClass 65 = 0
  elim7 : G.1.eliminator 65 = false
  plain9 : G.1.natOpClass 31 = 0
  elim9 : G.1.eliminator 31 = false
  plain11 : G.1.natOpClass 32 = 0
  elim11 : G.1.eliminator 32 = false
  plain14 : G.1.natOpClass 74 = 0
  elim14 : G.1.eliminator 74 = false
  plain16 : G.1.natOpClass 75 = 0
  elim16 : G.1.eliminator 75 = false
  plain39 : G.1.natOpClass 337 = 0
  elim39 : G.1.eliminator 337 = false
  plain48 : G.1.natOpClass 1117 = 0
  elim48 : G.1.eliminator 1117 = false
  plain51 : G.1.natOpClass 1 = 0
  elim51 : G.1.eliminator 1 = false
  plain63 : G.1.natOpClass 10 = 0
  elim63 : G.1.eliminator 10 = false
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 65 = 0
  class8 : G.1.natOpClass 2 = 15
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false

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

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h73 (s : Reads G) : Core.Check G.1 G.2 e4353 e1 :=
  baseFull (.check_app e32 e4352 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h112 (s : Reads G) : Core.Check G.1 G.2 e112 e111 :=
  baseFull (.check_const 945 0 0 [] e111 e111 rfl s.c18 (by lv) ⟨by decide, by decide⟩)

private theorem h113 (s : Reads G) : Core.Check G.1 G.2 e4369 e4376 :=
  baseFull (.check_app e112 e4352 e111 e1 e110 e1 e4376 (h112 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e110 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h129 (s : Reads G) : Core.Red G.1 G.2 e86 e4383 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e85 e82 e4383 rfl s.plain14 s.elim14 s.v14 s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h130 (s : Reads G) : Core.Red G.1 G.2 e87 e4384 :=
  baseFull (.red_app e86 e4383 e1 (h129 s) ⟨by decide, by decide⟩)

private theorem h131 (s : Reads G) : Core.Red G.1 G.2 e97 e4385 :=
  baseFull (.red_app e87 e4384 e96 (h130 s) ⟨by decide, by decide⟩)

private theorem h137 (s : Reads G) : Core.Red G.1 G.2 e17 e4389 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e16 e13 e4389 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h138 (s : Reads G) : Core.Red G.1 G.2 e18 e4390 :=
  baseFull (.red_app e17 e4389 e1 (h137 s) ⟨by decide, by decide⟩)

private theorem h139 (s : Reads G) : Core.Red G.1 G.2 e41 e4391 :=
  baseFull (.red_app e18 e4390 e40 (h138 s) ⟨by decide, by decide⟩)

private theorem h144 (s : Reads G) : Core.Red G.1 G.2 e4390 e4394 :=
  baseFull (.red_beta e0 e4388 e1 e4394 (by exact plugCorrect [e1] rfl e4388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h145 (s : Reads G) : Core.Red G.1 G.2 e4391 e4395 :=
  baseFull (.red_app e4390 e4394 e40 (h144 s) ⟨by decide, by decide⟩)

private theorem h149 (s : Reads G) : Core.Red G.1 G.2 e4395 e4396 :=
  baseFull (.red_beta e20 e14 e40 e4396 (by exact plugCorrect [e40] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h150 (s : Reads G) : Core.Red G.1 G.2 e4391 e4396 :=
  baseFull (.red_trans e4391 e4395 e4396 (h145 s) (h149 s) ⟨by decide, by decide⟩)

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

private theorem h177 (s : Reads G) : Core.Red G.1 G.2 e40 e39 :=
  baseFull (.red_delta 80 0 0 [] e39 e20 e39 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h183 (s : Reads G) : Core.Red G.1 G.2 e4396 e38 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e40 e39 e38 (.inr (h177 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e38],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e38],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h187 (s : Reads G) : Core.Red G.1 G.2 e38 e37 :=
  baseFull (.red_delta 70 0 0 [] e37 e29 e37 rfl s.plain6 s.elim6 s.v6 s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h656 (s : Reads G) : Core.Check G.1 G.2 e96 e89 :=
  baseFull (.check_const 75 0 0 [] e89 e89 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h724 (s : Reads G) : Core.Red G.1 G.2 e4523 e4566 :=
  baseFull (.red_app e97 e4385 e4522 (h131 s) ⟨by decide, by decide⟩)

private theorem h752 (s : Reads G) : Core.Red G.1 G.2 e4566 e4579 :=
  baseFull (.red_app e4385 e4401 e4522 (h163 s) ⟨by decide, by decide⟩)

private theorem h754 (s : Reads G) : Core.Red G.1 G.2 e4579 e4581 :=
  baseFull (.red_app e4401 e30 e4522 (h173 s) ⟨by decide, by decide⟩)

private theorem h2722 (s : Reads G) : Core.Check G.1 G.2 e5229 e28 :=
  baseFull (.check_app e41 e4352 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2753 (s : Reads G) : Core.Red G.1 G.2 e5229 e5238 :=
  baseFull (.red_app e41 e4391 e4352 (h139 s) ⟨by decide, by decide⟩)

private theorem h2755 (s : Reads G) : Core.Red G.1 G.2 e5233 e5240 :=
  baseFull (.red_app e97 e4385 e4353 (h131 s) ⟨by decide, by decide⟩)

private theorem h2757 (s : Reads G) : Core.Red G.1 G.2 e5240 e5242 :=
  baseFull (.red_app e4385 e4401 e4353 (h163 s) ⟨by decide, by decide⟩)

private theorem h2759 (s : Reads G) : Core.Red G.1 G.2 e5238 e5244 :=
  baseFull (.red_app e4391 e4396 e4352 (h150 s) ⟨by decide, by decide⟩)

private theorem h2761 (s : Reads G) : Core.Red G.1 G.2 e5244 e5246 :=
  baseFull (.red_app e4396 e38 e4352 (h183 s) ⟨by decide, by decide⟩)

private theorem h2763 (s : Reads G) : Core.Red G.1 G.2 e5242 e5248 :=
  baseFull (.red_app e4401 e30 e4353 (h173 s) ⟨by decide, by decide⟩)

private theorem h2765 (s : Reads G) : Core.Red G.1 G.2 e5246 e5250 :=
  baseFull (.red_app e38 e37 e4352 (h187 s) ⟨by decide, by decide⟩)

private theorem h2772 (s : Reads G) : Core.Red G.1 G.2 e5250 e5253 :=
  baseFull (.red_beta e1 e36 e4352 e5253 (by exact plugCorrect [e4352] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h4012 (s : Reads G) : Core.Check G.1 G.2 e476 e475 :=
  baseFull (.check_const 338 0 0 [] e475 e475 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h4033 (s : Reads G) : Core.Check G.1 G.2 e485 e484 :=
  baseFull (.check_const 339 0 0 [] e484 e484 rfl s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h5055 (s : Reads G) : Core.Check G.1 G.2 e611 e0 :=
  baseFull (.check_const 22 0 0 [] e0 e0 rfl s.c50 (by lv) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5340 (s : Reads G) : Core.Check G.1 G.2 e6180 e9 :=
  baseFull (.check_app e5229 e4522 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5342 (s : Reads G) : Core.Check G.1 G.2 e6181 e123 :=
  baseFull (.check_app e467 e6180 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5343 (s : Reads G) : Core.Check G.1 G.2 e661 e4542 :=
  baseFull (.check_const 1117 1 0 [Level.zero] e82 e4542 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h5344 (s : Reads G) : Core.Check G.1 G.2 e662 e4543 :=
  baseFull (.check_app e661 e1 e4542 e0 e4541 e0 e4543 (h5343 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4541 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5345 (s : Reads G) : Core.Check G.1 G.2 e663 e29 :=
  baseFull (.check_app e662 e96 e4543 e89 e29 e89 e29 (h5344 s) (.inl rfl) (h656 s) (fun h => (h rfl).elim) (by exact plugCorrect [e96] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5346 (s : Reads G) : Core.Check G.1 G.2 e6152 e28 :=
  baseFull (.check_app e663 e4352 e29 e1 e28 e1 e28 (h5345 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5347 (s : Reads G) : Core.Check G.1 G.2 e6182 e9 :=
  baseFull (.check_app e6152 e4522 e28 e1 e9 e1 e9 (h5346 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5349 (s : Reads G) : Core.Check G.1 G.2 e6183 e9 :=
  baseFull (.check_app e6181 e6182 e123 e9 e9 e9 e9 (h5342 s) (.inl rfl) (h5347 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6182] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6011 (s : Reads G) : Core.Check G.1 G.2 e736 e6418 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e735 e6418 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6015 (s : Reads G) : Core.Check G.1 G.2 e737 e29 :=
  baseFull (.check_app e736 e1 e6418 e0 e22 e0 e29 (h6011 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6016 (s : Reads G) : Core.Check G.1 G.2 e6397 e28 :=
  baseFull (.check_app e737 e4522 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6017 (s : Reads G) : Core.Check G.1 G.2 e6398 e9 :=
  baseFull (.check_app e6397 e4352 e28 e1 e9 e1 e9 (h6016 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6019 (s : Reads G) : Core.Check G.1 G.2 e6399 e123 :=
  baseFull (.check_app e467 e6398 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h6017 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6398] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6020 (s : Reads G) : Core.Check G.1 G.2 e6400 e28 :=
  baseFull (.check_app e41 e4522 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6021 (s : Reads G) : Core.Check G.1 G.2 e6401 e9 :=
  baseFull (.check_app e6400 e4352 e28 e1 e9 e1 e9 (h6020 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6023 (s : Reads G) : Core.Check G.1 G.2 e6402 e9 :=
  baseFull (.check_app e6399 e6401 e123 e9 e9 e9 e9 (h6019 s) (.inl rfl) (h6021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6401] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6604 (s : Reads G) : Core.Check G.1 G.2 e6602 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h8194 (s : Reads G) : Core.Check G.1 G.2 e958 e7129 :=
  baseFull (.check_const 10 1 0 [Level.zero] e938 e7129 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h8543 (s : Reads G) : Core.Red G.1 G.2 e109 e7274 :=
  baseFull (.red_app e97 e4385 e74 (h131 s) ⟨by decide, by decide⟩)

private theorem h8544 (s : Reads G) : Core.Red G.1 G.2 e4376 e7275 :=
  baseFull (.red_app e109 e7274 e4352 (h8543 s) ⟨by decide, by decide⟩)

private theorem h8545 (s : Reads G) : Core.Red G.1 G.2 e793 e7276 :=
  baseFull (.red_app e97 e4385 e612 (h131 s) ⟨by decide, by decide⟩)

private theorem h8546 (s : Reads G) : Core.Red G.1 G.2 e7271 e7277 :=
  baseFull (.red_app e793 e7276 e4352 (h8545 s) ⟨by decide, by decide⟩)

private theorem h8547 (s : Reads G) : Core.Red G.1 G.2 e7276 e7278 :=
  baseFull (.red_app e4385 e4401 e612 (h163 s) ⟨by decide, by decide⟩)

private theorem h8548 (s : Reads G) : Core.Red G.1 G.2 e7277 e7279 :=
  baseFull (.red_app e7276 e7278 e4352 (h8547 s) ⟨by decide, by decide⟩)

private theorem h8549 (s : Reads G) : Core.Red G.1 G.2 e7274 e7280 :=
  baseFull (.red_app e4385 e4401 e74 (h163 s) ⟨by decide, by decide⟩)

private theorem h8550 (s : Reads G) : Core.Red G.1 G.2 e7275 e7281 :=
  baseFull (.red_app e7274 e7280 e4352 (h8549 s) ⟨by decide, by decide⟩)

private theorem h8551 (s : Reads G) : Core.Red G.1 G.2 e7280 e7282 :=
  baseFull (.red_app e4401 e30 e74 (h173 s) ⟨by decide, by decide⟩)

private theorem h8552 (s : Reads G) : Core.Red G.1 G.2 e7281 e7283 :=
  baseFull (.red_app e7280 e7282 e4352 (h8551 s) ⟨by decide, by decide⟩)

private theorem h8553 (s : Reads G) : Core.Red G.1 G.2 e7278 e7284 :=
  baseFull (.red_app e4401 e30 e612 (h173 s) ⟨by decide, by decide⟩)

private theorem h8554 (s : Reads G) : Core.Red G.1 G.2 e7279 e7285 :=
  baseFull (.red_app e7278 e7284 e4352 (h8553 s) ⟨by decide, by decide⟩)

private theorem h8559 (s : Reads G) : Core.Red G.1 G.2 e54 e7288 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e53 e49 e7288 rfl s.plain9 s.elim9 s.v9 s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h8560 (s : Reads G) : Core.Red G.1 G.2 e55 e7289 :=
  baseFull (.red_app e54 e7288 e1 (h8559 s) ⟨by decide, by decide⟩)

private theorem h8561 (s : Reads G) : Core.Red G.1 G.2 e57 e7290 :=
  baseFull (.red_app e55 e7289 e56 (h8560 s) ⟨by decide, by decide⟩)

private theorem h8562 (s : Reads G) : Core.Red G.1 G.2 e74 e7291 :=
  baseFull (.red_app e57 e7290 e73 (h8561 s) ⟨by decide, by decide⟩)

private theorem h8566 (s : Reads G) : Core.Red G.1 G.2 e7289 e7293 :=
  baseFull (.red_beta e0 e7287 e1 e7293 (by exact plugCorrect [e1] rfl e7287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8567 (s : Reads G) : Core.Red G.1 G.2 e7290 e7294 :=
  baseFull (.red_app e7289 e7293 e56 (h8566 s) ⟨by decide, by decide⟩)

private theorem h8570 (s : Reads G) : Core.Red G.1 G.2 e7294 e7295 :=
  baseFull (.red_beta e1 e7292 e56 e7295 (by exact plugCorrect [e56] rfl e7292 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8571 (s : Reads G) : Core.Red G.1 G.2 e7290 e7295 :=
  baseFull (.red_trans e7290 e7294 e7295 (h8567 s) (h8570 s) ⟨by decide, by decide⟩)

private theorem h8572 (s : Reads G) : Core.Red G.1 G.2 e7291 e7296 :=
  baseFull (.red_app e7290 e7295 e73 (h8571 s) ⟨by decide, by decide⟩)

private theorem h8576 (s : Reads G) : Core.Red G.1 G.2 e7296 e7297 :=
  baseFull (.red_beta e4366 e50 e73 e7297 (by exact plugCorrect [e73] rfl e50 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8577 (s : Reads G) : Core.Red G.1 G.2 e7291 e7297 :=
  baseFull (.red_trans e7291 e7296 e7297 (h8572 s) (h8576 s) ⟨by decide, by decide⟩)

private theorem h8579 (s : Reads G) : Core.Red G.1 G.2 e72 e71 :=
  baseFull (.red_delta 32 0 0 [] e71 e61 e71 rfl s.plain11 s.elim11 s.v11 s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h8580 (s : Reads G) : Core.Red G.1 G.2 e73 e7298 :=
  baseFull (.red_app e72 e71 e56 (h8579 s) ⟨by decide, by decide⟩)

private theorem h8584 (s : Reads G) : Core.Red G.1 G.2 e7298 e7300 :=
  baseFull (.red_beta e1 e70 e56 e7300 (by exact plugCorrect [e56] rfl e70 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8585 (s : Reads G) : Core.Red G.1 G.2 e73 e7300 :=
  baseFull (.red_trans e73 e7298 e7300 (h8580 s) (h8584 s) ⟨by decide, by decide⟩)

private theorem h8592 (s : Reads G) : Core.Red G.1 G.2 e7297 e56 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e73 e7300 e56 (.inr (h8585 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e56,e56],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e56,e56],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h8593 (s : Reads G) : Core.Red G.1 G.2 e56 e612 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h8596 (s : Reads G) : Core.DefEq G.1 G.2 e56 e612 true :=
  baseFull (.defeq_red e56 e612 e612 true true false (h8593 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 1 [] []) s.elim51 s.plain51) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8597 (s : Reads G) : Core.DefEq G.1 G.2 e7297 e612 true :=
  baseFull (.defeq_red e7297 e56 e612 true true true (h8592 s) (fun _ => h8596 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8598 (s : Reads G) : Core.DefEq G.1 G.2 e7291 e612 true :=
  baseFull (.defeq_red e7291 e7297 e612 true true true (h8577 s) (fun _ => h8597 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8599 (s : Reads G) : Core.DefEq G.1 G.2 e74 e612 true :=
  baseFull (.defeq_red e74 e7291 e612 true true true (h8562 s) (fun _ => h8598 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8600 (s : Reads G) : Core.DefEq G.1 G.2 e612 e74 true :=
  baseFull (.defeq_symm e612 e74 true true (h8599 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8605 (s : Reads G) : Core.DefEq G.1 G.2 e7284 e7282 true :=
  baseFull (.defeq_app e30 e612 e30 e74 true true (fun h => (h rfl).elim) (fun _ => h8600 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e612]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e74]) s.elim7 s.plain7) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8610 (s : Reads G) : Core.DefEq G.1 G.2 e7285 e7283 true :=
  baseFull (.defeq_app e7284 e4352 e7282 e4352 true true (fun _ => h8605 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e612,e4352]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e74,e4352]) s.elim7 s.plain7) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8611 (s : Reads G) : Core.DefEq G.1 G.2 e7279 e7283 true :=
  baseFull (.defeq_red e7279 e7285 e7283 true true true (h8554 s) (fun _ => h8610 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9099 (s : Reads G) : Core.Red G.1 G.2 e958 e7496 :=
  baseFull (.red_delta 10 1 0 [Level.zero] e957 e938 e7496 rfl s.plain63 s.elim63 s.v63 s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h9204 (s : Reads G) : Core.Red G.1 G.2 e7528 e7543 :=
  baseFull (.red_beta e7510 e7525 e7484 e7543 (by exact plugCorrect [e7484] rfl e7525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9205 (s : Reads G) : Core.Red G.1 G.2 e7529 e7544 :=
  baseFull (.red_app e7528 e7543 e7486 (h9204 s) ⟨by decide, by decide⟩)

private theorem h9220 (s : Reads G) : Core.Red G.1 G.2 e7544 e7549 :=
  baseFull (.red_beta e7532 e7542 e7486 e7549 (by exact plugCorrect [e7486] rfl e7542 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9221 (s : Reads G) : Core.Red G.1 G.2 e7529 e7549 :=
  baseFull (.red_trans e7529 e7544 e7549 (h9205 s) (h9220 s) ⟨by decide, by decide⟩)

private theorem h9386 (s : Reads G) : Core.Check G.1 G.2 e1083 e7604 :=
  baseFull (.check_const 172 2 0 [Level.zero,(Level.succ Level.zero)] e1082 e7604 rfl s.c68 (by lv) ⟨by decide, by decide⟩)

private theorem h9414 (s : Reads G) : Core.Check G.1 G.2 e1084 e7614 :=
  baseFull (.check_app e1083 e1 e7604 e0 e7603 e0 e7614 (h9386 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7603 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9664 (s : Reads G) : Core.Check G.1 G.2 e7645 e6180 :=
  baseFull (.check_fvar 2 e6180 ⟨by decide, by decide⟩)

private theorem h9665 (s : Reads G) : Core.Red G.1 G.2 e6180 e7696 :=
  baseFull (.red_app e5229 e5238 e4522 (h2753 s) ⟨by decide, by decide⟩)

private theorem h9670 (s : Reads G) : Core.Red G.1 G.2 e7696 e7701 :=
  baseFull (.red_app e5238 e5244 e4522 (h2759 s) ⟨by decide, by decide⟩)

private theorem h9671 (s : Reads G) : Core.Red G.1 G.2 e7701 e7702 :=
  baseFull (.red_app e5244 e5246 e4522 (h2761 s) ⟨by decide, by decide⟩)

private theorem h9674 (s : Reads G) : Core.Red G.1 G.2 e7702 e7705 :=
  baseFull (.red_app e5246 e5250 e4522 (h2765 s) ⟨by decide, by decide⟩)

private theorem h9675 (s : Reads G) : Core.Red G.1 G.2 e7705 e7706 :=
  baseFull (.red_app e5250 e5253 e4522 (h2772 s) ⟨by decide, by decide⟩)

private theorem h9678 (s : Reads G) : Core.Red G.1 G.2 e7706 e7707 :=
  baseFull (.red_beta e1 e5252 e4522 e7707 (by exact plugCorrect [e4522] rfl e5252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9679 (s : Reads G) : Core.Red G.1 G.2 e7705 e7707 :=
  baseFull (.red_trans e7705 e7706 e7707 (h9675 s) (h9678 s) ⟨by decide, by decide⟩)

private theorem h11122 (s : Reads G) : Core.Check G.1 G.2 e8305 e28 :=
  baseFull (.check_lam e1 e6154 e6183 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6154 0 (by decide)) (h1 s) (.inl rfl) (h5349 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11124 (s : Reads G) : Core.Check G.1 G.2 e8306 e2359 :=
  baseFull (.check_app e958 e8305 e7129 e28 e2359 e28 e2359 (h8194 s) (.inl rfl) (h11122 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8305] rfl e2359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11126 (s : Reads G) : Core.Check G.1 G.2 e8310 e0 :=
  baseFull (.check_app e8306 e4522 e2359 e1 e0 e1 e0 (h11124 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11128 (s : Reads G) : Core.Check G.1 G.2 e8311 e9 :=
  baseFull (.check_pi e8310 e6183 e6183 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e8312] rfl e6183 0 (by decide)) (h11126 s) (.inl rfl) (h5349 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11129 (s : Reads G) : Core.Check G.1 G.2 e8309 e9 :=
  baseFull (.check_pi e1 e8308 e8311 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e8308 0 (by decide)) (h1 s) (.inl rfl) (h11128 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11130 (s : Reads G) : Core.Check G.1 G.2 e1357 e9 :=
  baseFull (.check_pi e1 e1356 e8309 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e1356 0 (by decide)) (h1 s) (.inl rfl) (h11129 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11247 (s : Reads G) : Core.Check G.1 G.2 e1358 e620 :=
  baseFull (.check_const 1124 0 0 [] e620 e620 rfl s.c49 (by lv) ⟨by decide, by decide⟩)

private theorem h11248 (s : Reads G) : Core.Check G.1 G.2 e8313 e28 :=
  baseFull (.check_lam e1 e8308 e8311 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8308 0 (by decide)) (h1 s) (.inl rfl) (h11128 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11266 (s : Reads G) : Core.Check G.1 G.2 e8314 e8390 :=
  baseFull (.check_app e1358 e8313 e620 e28 e619 e28 e8390 (h11247 s) (.inl rfl) (h11248 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8313] rfl e619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11273 (s : Reads G) : Core.Check G.1 G.2 e8377 e8393 :=
  baseFull (.check_app e8314 e4522 e8390 e1 e8389 e1 e8393 (h11266 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e8389 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11275 (s : Reads G) : Core.Check G.1 G.2 e8316 e0 :=
  baseFull (.check_app e8306 e612 e2359 e1 e0 e1 e0 (h11124 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11277 (s : Reads G) : Core.Check G.1 G.2 e8317 e9 :=
  baseFull (.check_app e5229 e612 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11288 (s : Reads G) : Core.Check G.1 G.2 e8318 e8398 :=
  baseFull (.check_app e485 e8317 e484 e9 e483 e9 e8398 (h4033 s) (.inl rfl) (h11277 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8317] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11289 (s : Reads G) : Core.Check G.1 G.2 e8319 e9 :=
  baseFull (.check_app e6152 e612 e28 e1 e9 e1 e9 (h5346 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11296 (s : Reads G) : Core.Check G.1 G.2 e8320 e8400 :=
  baseFull (.check_app e8318 e8319 e8398 e9 e8397 e9 e8400 (h11288 s) (.inl rfl) (h11289 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8319] rfl e8397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11306 (s : Reads G) : Core.Red G.1 G.2 e661 e8408 :=
  baseFull (.red_delta 1117 1 0 [Level.zero] e610 e82 e8408 rfl s.plain48 s.elim48 s.v48 s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h11307 (s : Reads G) : Core.Red G.1 G.2 e662 e8409 :=
  baseFull (.red_app e661 e8408 e1 (h11306 s) ⟨by decide, by decide⟩)

private theorem h11308 (s : Reads G) : Core.Red G.1 G.2 e663 e8410 :=
  baseFull (.red_app e662 e8409 e96 (h11307 s) ⟨by decide, by decide⟩)

private theorem h11309 (s : Reads G) : Core.Red G.1 G.2 e6152 e8411 :=
  baseFull (.red_app e663 e8410 e4352 (h11308 s) ⟨by decide, by decide⟩)

private theorem h11310 (s : Reads G) : Core.Red G.1 G.2 e8319 e8412 :=
  baseFull (.red_app e6152 e8411 e612 (h11309 s) ⟨by decide, by decide⟩)

private theorem h11319 (s : Reads G) : Core.Red G.1 G.2 e8409 e8418 :=
  baseFull (.red_beta e0 e8407 e1 e8418 (by exact plugCorrect [e1] rfl e8407 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11320 (s : Reads G) : Core.Red G.1 G.2 e8410 e8419 :=
  baseFull (.red_app e8409 e8418 e96 (h11319 s) ⟨by decide, by decide⟩)

private theorem h11332 (s : Reads G) : Core.Red G.1 G.2 e8419 e8422 :=
  baseFull (.red_beta e89 e8417 e96 e8422 (by exact plugCorrect [e96] rfl e8417 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11333 (s : Reads G) : Core.Red G.1 G.2 e8410 e8422 :=
  baseFull (.red_trans e8410 e8419 e8422 (h11320 s) (h11332 s) ⟨by decide, by decide⟩)

private theorem h11334 (s : Reads G) : Core.Red G.1 G.2 e8411 e8423 :=
  baseFull (.red_app e8410 e8422 e4352 (h11333 s) ⟨by decide, by decide⟩)

private theorem h11337 (s : Reads G) : Core.Red G.1 G.2 e8423 e8425 :=
  baseFull (.red_beta e1 e8421 e4352 e8425 (by exact plugCorrect [e4352] rfl e8421 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11338 (s : Reads G) : Core.Red G.1 G.2 e8411 e8425 :=
  baseFull (.red_trans e8411 e8423 e8425 (h11334 s) (h11337 s) ⟨by decide, by decide⟩)

private theorem h11339 (s : Reads G) : Core.Red G.1 G.2 e8412 e8426 :=
  baseFull (.red_app e8411 e8425 e612 (h11338 s) ⟨by decide, by decide⟩)

private theorem h11342 (s : Reads G) : Core.Red G.1 G.2 e8426 e7271 :=
  baseFull (.red_beta e1 e8424 e612 e7271 (by exact plugCorrect [e612] rfl e8424 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11343 (s : Reads G) : Core.Red G.1 G.2 e8412 e7271 :=
  baseFull (.red_trans e8412 e8426 e7271 (h11339 s) (h11342 s) ⟨by decide, by decide⟩)

private theorem h11344 (s : Reads G) : Core.DefEq G.1 G.2 e7277 e7283 true :=
  baseFull (.defeq_red e7277 e7279 e7283 true true true (h8548 s) (fun _ => h8611 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11345 (s : Reads G) : Core.DefEq G.1 G.2 e7271 e7283 true :=
  baseFull (.defeq_red e7271 e7277 e7283 true true true (h8546 s) (fun _ => h11344 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11346 (s : Reads G) : Core.DefEq G.1 G.2 e8412 e7283 true :=
  baseFull (.defeq_red e8412 e7271 e7283 true true true (h11343 s) (fun _ => h11345 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11347 (s : Reads G) : Core.DefEq G.1 G.2 e8319 e7283 true :=
  baseFull (.defeq_red e8319 e8412 e7283 true true true (h11310 s) (fun _ => h11346 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11348 (s : Reads G) : Core.DefEq G.1 G.2 e7283 e8319 true :=
  baseFull (.defeq_symm e7283 e8319 true true (h11347 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11349 (s : Reads G) : Core.DefEq G.1 G.2 e7281 e8319 true :=
  baseFull (.defeq_red e7281 e7283 e8319 true true true (h8552 s) (fun _ => h11348 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11350 (s : Reads G) : Core.DefEq G.1 G.2 e7275 e8319 true :=
  baseFull (.defeq_red e7275 e7281 e8319 true true true (h8550 s) (fun _ => h11349 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11351 (s : Reads G) : Core.DefEq G.1 G.2 e4376 e8319 true :=
  baseFull (.defeq_red e4376 e7275 e8319 true true true (h8544 s) (fun _ => h11350 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11353 (s : Reads G) : Core.Check G.1 G.2 e8321 e8399 :=
  baseFull (.check_app e8320 e4369 e8400 e8319 e8399 e4376 e8399 (h11296 s) (.inl rfl) (h113 s) (fun _ => h11351 s) (by exact plugCorrect [e4369] rfl e8399 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11355 (s : Reads G) : Core.Check G.1 G.2 e8322 e8427 :=
  baseFull (.check_lam e8316 e8321 e8321 e8399 e8399 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8394] rfl e8321 0 (by decide)) (h11275 s) (.inl rfl) (h11353 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11357 (s : Reads G) : Core.Check G.1 G.2 e8323 e8428 :=
  baseFull (.check_lam e611 e8322 e8322 e8427 e8427 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6097] rfl e8322 0 (by decide)) (h5055 s) (.inl rfl) (h11355 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11370 (s : Reads G) : Core.Red G.1 G.2 e8383 e8427 :=
  baseFull (.red_beta e1 e8308 e612 e8427 (by exact plugCorrect [e612] rfl e8308 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11373 (s : Reads G) : Core.DefEq G.1 G.2 e8383 e8427 true :=
  baseFull (.defeq_red e8383 e8427 e8427 true true false (h11370 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8427 [] (Spine.spine_head e8427 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11374 (s : Reads G) : Core.DefEq G.1 G.2 e8427 e8383 true :=
  baseFull (.defeq_symm e8427 e8383 true true (h11373 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11375 (s : Reads G) : Core.DefEq G.1 G.2 e8428 e8384 true :=
  baseFull (.defeq_pi e611 e611 e8427 e8383 e8427 e8383 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6097] rfl e8427 0 (by decide)) (by exact plugCorrect [e6097] rfl e8383 0 (by decide)) (fun _ => h11374 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11377 (s : Reads G) : Core.Check G.1 G.2 e8378 e8392 :=
  baseFull (.check_app e8377 e8323 e8393 e8384 e8392 e8428 e8392 (h11273 s) (.inl rfl) (h11357 s) (fun _ => h11375 s) (by exact plugCorrect [e8323] rfl e8392 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11448 (s : Reads G) : Core.Check G.1 G.2 e8429 e0 :=
  baseFull (.check_app e8306 e6099 e2359 e1 e0 e1 e0 (h11124 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11459 (s : Reads G) : Core.Check G.1 G.2 e1385 e699 :=
  baseFull (.check_const 1123 0 0 [] e699 e699 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h11460 (s : Reads G) : Core.Check G.1 G.2 e8326 e6179 :=
  baseFull (.check_app e1385 e4352 e699 e1 e698 e1 e6179 (h11459 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11461 (s : Reads G) : Core.Check G.1 G.2 e8430 e6198 :=
  baseFull (.check_app e8326 e4522 e6179 e1 e6178 e1 e6198 (h11460 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6178 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11463 (s : Reads G) : Core.Check G.1 G.2 e8431 e9 :=
  baseFull (.check_app e5229 e6099 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11465 (s : Reads G) : Core.Check G.1 G.2 e8432 e123 :=
  baseFull (.check_app e467 e8431 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h11463 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8431] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11466 (s : Reads G) : Core.Check G.1 G.2 e8433 e9 :=
  baseFull (.check_app e6152 e6099 e28 e1 e9 e1 e9 (h5346 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11468 (s : Reads G) : Core.Check G.1 G.2 e8434 e9 :=
  baseFull (.check_app e8432 e8433 e123 e9 e9 e9 e9 (h11465 s) (.inl rfl) (h11466 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8433] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11470 (s : Reads G) : Core.Check G.1 G.2 e8435 e6184 :=
  baseFull (.check_lam e6183 e8434 e8434 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e6199] rfl e8434 0 (by decide)) (h5349 s) (.inl rfl) (h11468 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11488 (s : Reads G) : Core.Check G.1 G.2 e8436 e8485 :=
  baseFull (.check_app e8430 e8435 e6198 e6184 e6197 e6184 e8485 (h11461 s) (.inl rfl) (h11470 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8435] rfl e6197 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11489 (s : Reads G) : Core.Check G.1 G.2 e8473 e8429 :=
  baseFull (.check_fvar 2 e8429 ⟨by decide, by decide⟩)

private theorem h11490 (s : Reads G) : Core.Red G.1 G.2 e8306 e8486 :=
  baseFull (.red_app e958 e7496 e8305 (h9099 s) ⟨by decide, by decide⟩)

private theorem h11491 (s : Reads G) : Core.Red G.1 G.2 e8429 e8487 :=
  baseFull (.red_app e8306 e8486 e6099 (h11490 s) ⟨by decide, by decide⟩)

private theorem h11510 (s : Reads G) : Core.Red G.1 G.2 e8486 e8495 :=
  baseFull (.red_beta e28 e7495 e8305 e8495 (by exact plugCorrect [e8305] rfl e7495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11511 (s : Reads G) : Core.Red G.1 G.2 e8487 e8496 :=
  baseFull (.red_app e8486 e8495 e6099 (h11510 s) ⟨by decide, by decide⟩)

private theorem h11514 (s : Reads G) : Core.Red G.1 G.2 e8496 e8497 :=
  baseFull (.red_beta e1 e8494 e6099 e8497 (by exact plugCorrect [e6099] rfl e8494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11526 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4522 true :=
  baseFull (.stuck_fvar e4522 e1 1 [] (by decide) (Spine.spine_head e4522 (fun _ _ h => nomatch h)))

private theorem h11527 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6099 false :=
  baseFull (.stuck_succ 2 e4522 e4522 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h11526 s))

private theorem h11528 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6099 e4522 :=
  baseFull (.nat_safe_stuck e32 e4522 (h11527 s) ⟨by decide, by decide⟩)

private theorem h11529 (s : Reads G) : Core.Red G.1 G.2 e8497 e8499 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e8492) (mj := e6099) (ts := []) (x := e4522) (safe := e4522) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11528 s)

private theorem h11530 (s : Reads G) : Core.Red G.1 G.2 e8498 e8500 :=
  baseFull (.red_app e7529 e7549 e8492 (h9221 s) ⟨by decide, by decide⟩)

private theorem h11541 (s : Reads G) : Core.Red G.1 G.2 e8500 e8503 :=
  baseFull (.red_beta e7536 e7548 e8492 e8503 (by exact plugCorrect [e8492] rfl e7548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11542 (s : Reads G) : Core.Red G.1 G.2 e8498 e8503 :=
  baseFull (.red_trans e8498 e8500 e8503 (h11530 s) (h11541 s) ⟨by decide, by decide⟩)

private theorem h11543 (s : Reads G) : Core.Red G.1 G.2 e8499 e8504 :=
  baseFull (.red_app e8498 e8503 e4522 (h11542 s) ⟨by decide, by decide⟩)

private theorem h11549 (s : Reads G) : Core.Red G.1 G.2 e8504 e8507 :=
  baseFull (.red_beta e1 e8502 e4522 e8507 (by exact plugCorrect [e4522] rfl e8502 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11556 (s : Reads G) : Core.Red G.1 G.2 e8505 e8511 :=
  baseFull (.red_beta e1 e8491 e4522 e8511 (by exact plugCorrect [e4522] rfl e8491 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11557 (s : Reads G) : Core.Red G.1 G.2 e8507 e8512 :=
  baseFull (.red_app e8505 e8511 e8506 (h11556 s) ⟨by decide, by decide⟩)

private theorem h11562 (s : Reads G) : Core.Red G.1 G.2 e8512 e8513 :=
  baseFull (.red_beta e0 e8510 e8506 e8513 (by exact plugCorrect [e8506] rfl e8510 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11563 (s : Reads G) : Core.Red G.1 G.2 e8507 e8513 :=
  baseFull (.red_trans e8507 e8512 e8513 (h11557 s) (h11562 s) ⟨by decide, by decide⟩)

private theorem h11564 (s : Reads G) : Core.Red G.1 G.2 e8504 e8513 :=
  baseFull (.red_trans e8504 e8507 e8513 (h11549 s) (h11563 s) ⟨by decide, by decide⟩)

private theorem h11565 (s : Reads G) : Core.Red G.1 G.2 e8499 e8513 :=
  baseFull (.red_trans e8499 e8504 e8513 (h11543 s) (h11564 s) ⟨by decide, by decide⟩)

private theorem h11566 (s : Reads G) : Core.Red G.1 G.2 e8497 e8513 :=
  baseFull (.red_trans e8497 e8499 e8513 (h11529 s) (h11565 s) ⟨by decide, by decide⟩)

private theorem h11567 (s : Reads G) : Core.Red G.1 G.2 e8496 e8513 :=
  baseFull (.red_trans e8496 e8497 e8513 (h11514 s) (h11566 s) ⟨by decide, by decide⟩)

private theorem h11568 (s : Reads G) : Core.Red G.1 G.2 e8487 e8513 :=
  baseFull (.red_trans e8487 e8496 e8513 (h11511 s) (h11567 s) ⟨by decide, by decide⟩)

private theorem h11569 (s : Reads G) : Core.Red G.1 G.2 e8429 e8513 :=
  baseFull (.red_trans e8429 e8487 e8513 (h11491 s) (h11568 s) ⟨by decide, by decide⟩)

private theorem h11600 (s : Reads G) : Core.Check G.1 G.2 e8474 e8508 :=
  StringListBelowAt.firstField s.proj Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_zero_r _) (.lmax_same _) rfl (a := e8508) (b := e8506) (h11489 s) (.inr (h11569 s)) rfl rfl rfl

private theorem h11601 (s : Reads G) : Core.Red G.1 G.2 e8508 e6183 :=
  baseFull (.red_beta e1 e6154 e4522 e6183 (by exact plugCorrect [e4522] rfl e6154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11605 (s : Reads G) : Core.DefEq G.1 G.2 e8508 e6183 true :=
  baseFull (.defeq_red e8508 e6183 e6183 true true false (h11601 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e6180,e6182]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11614 (s : Reads G) : Core.Check G.1 G.2 e8475 e8522 :=
  baseFull (.check_app e8436 e8474 e8485 e6183 e8484 e8508 e8522 (h11488 s) (.inl rfl) (h11600 s) (fun _ => h11605 s) (by exact plugCorrect [e8474] rfl e8484 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11629 (s : Reads G) : Core.Check G.1 G.2 e8438 e8527 :=
  baseFull (.check_app e476 e8431 e475 e9 e474 e9 e8527 (h4012 s) (.inl rfl) (h11463 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8431] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11636 (s : Reads G) : Core.Check G.1 G.2 e8439 e8528 :=
  baseFull (.check_app e8438 e8433 e8527 e9 e8526 e9 e8528 (h11629 s) (.inl rfl) (h11466 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8433] rfl e8526 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11638 (s : Reads G) : Core.Check G.1 G.2 e1397 e720 :=
  baseFull (.check_const 1129 0 0 [] e720 e720 rfl s.c56 (by lv) ⟨by decide, by decide⟩)

private theorem h11645 (s : Reads G) : Core.Check G.1 G.2 e8337 e8531 :=
  baseFull (.check_app e1397 e4353 e720 e1 e719 e1 e8531 (h11638 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e719 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11650 (s : Reads G) : Core.Check G.1 G.2 e8440 e8533 :=
  baseFull (.check_app e8337 e4522 e8531 e1 e8530 e1 e8533 (h11645 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e8530 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11651 (s : Reads G) : Core.Red G.1 G.2 e8532 e8534 :=
  baseFull (.red_app e5233 e5240 e4522 (h2755 s) ⟨by decide, by decide⟩)

private theorem h11652 (s : Reads G) : Core.Red G.1 G.2 e8534 e8535 :=
  baseFull (.red_app e5240 e5242 e4522 (h2757 s) ⟨by decide, by decide⟩)

private theorem h11653 (s : Reads G) : Core.Red G.1 G.2 e8535 e7707 :=
  baseFull (.red_app e5242 e5248 e4522 (h2763 s) ⟨by decide, by decide⟩)

private theorem h11654 (s : Reads G) : Core.DefEq G.1 G.2 e7705 e7707 true :=
  baseFull (.defeq_red e7705 e7707 e7707 true true false (h9679 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353,e4522]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11655 (s : Reads G) : Core.DefEq G.1 G.2 e7702 e7707 true :=
  baseFull (.defeq_red e7702 e7705 e7707 true true true (h9674 s) (fun _ => h11654 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11656 (s : Reads G) : Core.DefEq G.1 G.2 e7707 e7702 true :=
  baseFull (.defeq_symm e7707 e7702 true true (h11655 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11657 (s : Reads G) : Core.DefEq G.1 G.2 e8535 e7702 true :=
  baseFull (.defeq_red e8535 e7707 e7702 true true true (h11653 s) (fun _ => h11656 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11658 (s : Reads G) : Core.DefEq G.1 G.2 e7702 e8535 true :=
  baseFull (.defeq_symm e7702 e8535 true true (h11657 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11659 (s : Reads G) : Core.DefEq G.1 G.2 e7701 e8535 true :=
  baseFull (.defeq_red e7701 e7702 e8535 true true true (h9671 s) (fun _ => h11658 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11660 (s : Reads G) : Core.DefEq G.1 G.2 e7696 e8535 true :=
  baseFull (.defeq_red e7696 e7701 e8535 true true true (h9670 s) (fun _ => h11659 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11661 (s : Reads G) : Core.DefEq G.1 G.2 e8535 e7696 true :=
  baseFull (.defeq_symm e8535 e7696 true true (h11660 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11662 (s : Reads G) : Core.DefEq G.1 G.2 e8534 e7696 true :=
  baseFull (.defeq_red e8534 e8535 e7696 true true true (h11652 s) (fun _ => h11661 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11663 (s : Reads G) : Core.DefEq G.1 G.2 e8532 e7696 true :=
  baseFull (.defeq_red e8532 e8534 e7696 true true true (h11651 s) (fun _ => h11662 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11664 (s : Reads G) : Core.DefEq G.1 G.2 e7696 e8532 true :=
  baseFull (.defeq_symm e7696 e8532 true true (h11663 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11665 (s : Reads G) : Core.DefEq G.1 G.2 e6180 e8532 true :=
  baseFull (.defeq_red e6180 e7696 e8532 true true true (h9665 s) (fun _ => h11664 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11667 (s : Reads G) : Core.Check G.1 G.2 e8523 e7426 :=
  baseFull (.check_app e8440 e7645 e8533 e8532 e7426 e6180 e7426 (h11650 s) (.inl rfl) (h9664 s) (fun _ => h11665 s) (by exact plugCorrect [e7645] rfl e7426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11668 (s : Reads G) : Core.Red G.1 G.2 e7426 e8536 :=
  baseFull (.red_app e5233 e5240 e6099 (h2755 s) ⟨by decide, by decide⟩)

private theorem h11669 (s : Reads G) : Core.Red G.1 G.2 e8431 e8537 :=
  baseFull (.red_app e5229 e5238 e6099 (h2753 s) ⟨by decide, by decide⟩)

private theorem h11670 (s : Reads G) : Core.Red G.1 G.2 e8537 e8538 :=
  baseFull (.red_app e5238 e5244 e6099 (h2759 s) ⟨by decide, by decide⟩)

private theorem h11671 (s : Reads G) : Core.Red G.1 G.2 e8536 e8539 :=
  baseFull (.red_app e5240 e5242 e6099 (h2757 s) ⟨by decide, by decide⟩)

private theorem h11672 (s : Reads G) : Core.Red G.1 G.2 e8539 e8540 :=
  baseFull (.red_app e5242 e5248 e6099 (h2763 s) ⟨by decide, by decide⟩)

private theorem h11673 (s : Reads G) : Core.Red G.1 G.2 e8538 e8541 :=
  baseFull (.red_app e5244 e5246 e6099 (h2761 s) ⟨by decide, by decide⟩)

private theorem h11674 (s : Reads G) : Core.Red G.1 G.2 e8541 e8542 :=
  baseFull (.red_app e5246 e5250 e6099 (h2765 s) ⟨by decide, by decide⟩)

private theorem h11675 (s : Reads G) : Core.Red G.1 G.2 e8542 e8543 :=
  baseFull (.red_app e5250 e5253 e6099 (h2772 s) ⟨by decide, by decide⟩)

private theorem h11678 (s : Reads G) : Core.Red G.1 G.2 e8543 e8540 :=
  baseFull (.red_beta e1 e5252 e6099 e8540 (by exact plugCorrect [e6099] rfl e5252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11679 (s : Reads G) : Core.Red G.1 G.2 e8542 e8540 :=
  baseFull (.red_trans e8542 e8543 e8540 (h11675 s) (h11678 s) ⟨by decide, by decide⟩)

private theorem h11682 (s : Reads G) : Core.DefEq G.1 G.2 e8542 e8540 true :=
  baseFull (.defeq_red e8542 e8540 e8540 true true false (h11679 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353,e6099]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11683 (s : Reads G) : Core.DefEq G.1 G.2 e8541 e8540 true :=
  baseFull (.defeq_red e8541 e8542 e8540 true true true (h11674 s) (fun _ => h11682 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11684 (s : Reads G) : Core.DefEq G.1 G.2 e8538 e8540 true :=
  baseFull (.defeq_red e8538 e8541 e8540 true true true (h11673 s) (fun _ => h11683 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11685 (s : Reads G) : Core.DefEq G.1 G.2 e8540 e8538 true :=
  baseFull (.defeq_symm e8540 e8538 true true (h11684 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11686 (s : Reads G) : Core.DefEq G.1 G.2 e8539 e8538 true :=
  baseFull (.defeq_red e8539 e8540 e8538 true true true (h11672 s) (fun _ => h11685 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11687 (s : Reads G) : Core.DefEq G.1 G.2 e8536 e8538 true :=
  baseFull (.defeq_red e8536 e8539 e8538 true true true (h11671 s) (fun _ => h11686 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11688 (s : Reads G) : Core.DefEq G.1 G.2 e8538 e8536 true :=
  baseFull (.defeq_symm e8538 e8536 true true (h11687 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11689 (s : Reads G) : Core.DefEq G.1 G.2 e8537 e8536 true :=
  baseFull (.defeq_red e8537 e8538 e8536 true true true (h11670 s) (fun _ => h11688 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11690 (s : Reads G) : Core.DefEq G.1 G.2 e8431 e8536 true :=
  baseFull (.defeq_red e8431 e8537 e8536 true true true (h11669 s) (fun _ => h11689 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11691 (s : Reads G) : Core.DefEq G.1 G.2 e8536 e8431 true :=
  baseFull (.defeq_symm e8536 e8431 true true (h11690 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11692 (s : Reads G) : Core.DefEq G.1 G.2 e7426 e8431 true :=
  baseFull (.defeq_red e7426 e8536 e8431 true true true (h11668 s) (fun _ => h11691 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11694 (s : Reads G) : Core.Check G.1 G.2 e8524 e8434 :=
  baseFull (.check_app e8439 e8523 e8528 e8431 e8434 e7426 e8434 (h11636 s) (.inl rfl) (h11667 s) (fun _ => h11692 s) (by exact plugCorrect [e8523] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11696 (s : Reads G) : Core.Check G.1 G.2 e8443 e8544 :=
  baseFull (.check_lam e6180 e8442 e8524 e8434 e8434 e9 2 Level.zero (by decide) (by exact plugCorrect [e7645] rfl e8442 0 (by decide)) (h5340 s) (.inl rfl) (h11694 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11703 (s : Reads G) : Core.Red G.1 G.2 e8546 e8434 :=
  baseFull (.red_beta e6183 e8434 e8545 e8434 (by exact plugCorrect [e8545] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11707 (s : Reads G) : Core.DefEq G.1 G.2 e8546 e8434 true :=
  baseFull (.defeq_red e8546 e8434 e8434 true true false (h11703 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e8431,e8433]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11708 (s : Reads G) : Core.DefEq G.1 G.2 e8434 e8546 true :=
  baseFull (.defeq_symm e8434 e8546 true true (h11707 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11709 (s : Reads G) : Core.DefEq G.1 G.2 e8544 e8479 true :=
  baseFull (.defeq_pi e6180 e6180 e8434 e8478 e8434 e8546 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7645] rfl e8434 0 (by decide)) (by exact plugCorrect [e7645] rfl e8478 0 (by decide)) (fun _ => h11708 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11711 (s : Reads G) : Core.Check G.1 G.2 e8476 e8521 :=
  baseFull (.check_app e8475 e8443 e8522 e8479 e8521 e8544 e8521 (h11614 s) (.inl rfl) (h11696 s) (fun _ => h11709 s) (by exact plugCorrect [e8443] rfl e8521 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11723 (s : Reads G) : Core.Check G.1 G.2 e1404 e772 :=
  baseFull (.check_const 1122 0 0 [] e772 e772 rfl s.c58 (by lv) ⟨by decide, by decide⟩)

private theorem h11724 (s : Reads G) : Core.Check G.1 G.2 e8343 e6396 :=
  baseFull (.check_app e1404 e4352 e772 e1 e771 e1 e6396 (h11723 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e771 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11725 (s : Reads G) : Core.Check G.1 G.2 e8445 e6417 :=
  baseFull (.check_app e8343 e4522 e6396 e1 e6395 e1 e6417 (h11724 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6395 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11728 (s : Reads G) : Core.Check G.1 G.2 e8446 e6403 :=
  baseFull (.check_lam e6402 e8434 e8434 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e6419] rfl e8434 0 (by decide)) (h6023 s) (.inl rfl) (h11468 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11746 (s : Reads G) : Core.Check G.1 G.2 e8447 e8559 :=
  baseFull (.check_app e8445 e8446 e6417 e6403 e6416 e6403 e8559 (h11725 s) (.inl rfl) (h11728 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8446] rfl e6416 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11748 (s : Reads G) : Core.Check G.1 G.2 e1419 e1337 :=
  baseFull (.check_const 1128 0 0 [] e1337 e1337 rfl s.c86 (by lv) ⟨by decide, by decide⟩)

private theorem h11755 (s : Reads G) : Core.Check G.1 G.2 e8448 e8565 :=
  baseFull (.check_app e1419 e4522 e1337 e1 e960 e1 e8565 (h11748 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11765 (s : Reads G) : Core.Check G.1 G.2 e8449 e8567 :=
  baseFull (.check_app e8448 e4352 e8565 e1 e8564 e1 e8567 (h11755 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e8564 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11766 (s : Reads G) : Core.Check G.1 G.2 e8547 e6182 :=
  baseFull (.check_fvar 2 e6182 ⟨by decide, by decide⟩)

private theorem h11767 (s : Reads G) : Core.Red G.1 G.2 e8566 e8568 :=
  baseFull (.red_app e4523 e4566 e4352 (h724 s) ⟨by decide, by decide⟩)

private theorem h11768 (s : Reads G) : Core.Red G.1 G.2 e8568 e8569 :=
  baseFull (.red_app e4566 e4579 e4352 (h752 s) ⟨by decide, by decide⟩)

private theorem h11769 (s : Reads G) : Core.Red G.1 G.2 e8569 e8570 :=
  baseFull (.red_app e4579 e4581 e4352 (h754 s) ⟨by decide, by decide⟩)

private theorem h11770 (s : Reads G) : Core.Red G.1 G.2 e6182 e8571 :=
  baseFull (.red_app e6152 e8411 e4522 (h11309 s) ⟨by decide, by decide⟩)

private theorem h11771 (s : Reads G) : Core.Red G.1 G.2 e8571 e8572 :=
  baseFull (.red_app e8411 e8425 e4522 (h11338 s) ⟨by decide, by decide⟩)

private theorem h11773 (s : Reads G) : Core.Red G.1 G.2 e8572 e8566 :=
  baseFull (.red_beta e1 e8424 e4522 e8566 (by exact plugCorrect [e4522] rfl e8424 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11774 (s : Reads G) : Core.Red G.1 G.2 e8571 e8566 :=
  baseFull (.red_trans e8571 e8572 e8566 (h11771 s) (h11773 s) ⟨by decide, by decide⟩)

private theorem h11777 (s : Reads G) : Core.DefEq G.1 G.2 e8569 e8570 true :=
  baseFull (.defeq_red e8569 e8570 e8570 true true false (h11769 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e4352]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11778 (s : Reads G) : Core.DefEq G.1 G.2 e8568 e8570 true :=
  baseFull (.defeq_red e8568 e8569 e8570 true true true (h11768 s) (fun _ => h11777 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11779 (s : Reads G) : Core.DefEq G.1 G.2 e8566 e8570 true :=
  baseFull (.defeq_red e8566 e8568 e8570 true true true (h11767 s) (fun _ => h11778 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11780 (s : Reads G) : Core.DefEq G.1 G.2 e8571 e8570 true :=
  baseFull (.defeq_red e8571 e8566 e8570 true true true (h11774 s) (fun _ => h11779 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11781 (s : Reads G) : Core.DefEq G.1 G.2 e6182 e8570 true :=
  baseFull (.defeq_red e6182 e8571 e8570 true true true (h11770 s) (fun _ => h11780 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11782 (s : Reads G) : Core.DefEq G.1 G.2 e8570 e6182 true :=
  baseFull (.defeq_symm e8570 e6182 true true (h11781 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11783 (s : Reads G) : Core.DefEq G.1 G.2 e8569 e6182 true :=
  baseFull (.defeq_red e8569 e8570 e6182 true true true (h11769 s) (fun _ => h11782 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11784 (s : Reads G) : Core.DefEq G.1 G.2 e8568 e6182 true :=
  baseFull (.defeq_red e8568 e8569 e6182 true true true (h11768 s) (fun _ => h11783 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11785 (s : Reads G) : Core.DefEq G.1 G.2 e8566 e6182 true :=
  baseFull (.defeq_red e8566 e8568 e6182 true true true (h11767 s) (fun _ => h11784 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11786 (s : Reads G) : Core.DefEq G.1 G.2 e6182 e8566 true :=
  baseFull (.defeq_symm e6182 e8566 true true (h11785 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11788 (s : Reads G) : Core.Check G.1 G.2 e8548 e6402 :=
  baseFull (.check_app e8449 e8547 e8567 e8566 e6402 e6182 e6402 (h11765 s) (.inl rfl) (h11766 s) (fun _ => h11786 s) (by exact plugCorrect [e8547] rfl e6402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11797 (s : Reads G) : Core.Check G.1 G.2 e8549 e8575 :=
  baseFull (.check_app e8447 e8548 e8559 e6402 e8558 e6402 e8575 (h11746 s) (.inl rfl) (h11788 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8548] rfl e8558 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11818 (s : Reads G) : Core.Check G.1 G.2 e8452 e8587 :=
  baseFull (.check_app e1084 e4522 e7614 e1 e7613 e1 e8587 (h9414 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e7613 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11826 (s : Reads G) : Core.Check G.1 G.2 e8588 e9 :=
  baseFull (.check_app e6397 e6602 e28 e1 e9 e1 e9 (h6016 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11829 (s : Reads G) : Core.Check G.1 G.2 e8589 e28 :=
  baseFull (.check_app e41 e6602 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11830 (s : Reads G) : Core.Check G.1 G.2 e8590 e9 :=
  baseFull (.check_app e8589 e6099 e28 e1 e9 e1 e9 (h11829 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11832 (s : Reads G) : Core.Check G.1 G.2 e8591 e8593 :=
  baseFull (.check_lam e8588 e8590 e8590 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e8592] rfl e8590 0 (by decide)) (h11826 s) (.inl rfl) (h11830 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11837 (s : Reads G) : Core.Check G.1 G.2 e8456 e8580 :=
  baseFull (.check_lam e1 e8455 e8591 e8593 e8579 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6602] rfl e8455 0 (by decide)) (h1 s) (.inl rfl) (h11832 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11854 (s : Reads G) : Core.Check G.1 G.2 e8457 e8600 :=
  baseFull (.check_app e8452 e8456 e8587 e8580 e8586 e8580 e8600 (h11818 s) (.inl rfl) (h11837 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8456] rfl e8586 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11856 (s : Reads G) : Core.Check G.1 G.2 e1434 e1433 :=
  baseFull (.check_const 190 0 0 [] e1433 e1433 rfl s.c88 (by lv) ⟨by decide, by decide⟩)

private theorem h11860 (s : Reads G) : Core.Check G.1 G.2 e8458 e8601 :=
  baseFull (.check_app e1434 e6099 e1433 e1 e1432 e1 e8601 (h11856 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e1432 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11866 (s : Reads G) : Core.Red G.1 G.2 e8594 e8604 :=
  baseFull (.red_beta e1 e8455 e4522 e8604 (by exact plugCorrect [e4522] rfl e8455 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11867 (s : Reads G) : Core.Red G.1 G.2 e8595 e8605 :=
  baseFull (.red_app e8594 e8604 e8582 (h11866 s) ⟨by decide, by decide⟩)

private theorem h11869 (s : Reads G) : Core.Red G.1 G.2 e8605 e8603 :=
  baseFull (.red_beta e8602 e8603 e8582 e8603 (by exact plugCorrect [e8582] rfl e8603 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11870 (s : Reads G) : Core.Red G.1 G.2 e8595 e8603 :=
  baseFull (.red_trans e8595 e8605 e8603 (h11867 s) (h11869 s) ⟨by decide, by decide⟩)

private theorem h11871 (s : Reads G) : Core.Red G.1 G.2 e6400 e8606 :=
  baseFull (.red_app e41 e4391 e4522 (h139 s) ⟨by decide, by decide⟩)

private theorem h11872 (s : Reads G) : Core.Red G.1 G.2 e8603 e8607 :=
  baseFull (.red_app e6400 e8606 e6099 (h11871 s) ⟨by decide, by decide⟩)

private theorem h11873 (s : Reads G) : Core.Red G.1 G.2 e6631 e8608 :=
  baseFull (.red_app e97 e4385 e6099 (h131 s) ⟨by decide, by decide⟩)

private theorem h11874 (s : Reads G) : Core.Red G.1 G.2 e8601 e8609 :=
  baseFull (.red_app e6631 e8608 e6099 (h11873 s) ⟨by decide, by decide⟩)

private theorem h11875 (s : Reads G) : Core.Red G.1 G.2 e8608 e8610 :=
  baseFull (.red_app e4385 e4401 e6099 (h163 s) ⟨by decide, by decide⟩)

private theorem h11876 (s : Reads G) : Core.Red G.1 G.2 e8609 e8611 :=
  baseFull (.red_app e8608 e8610 e6099 (h11875 s) ⟨by decide, by decide⟩)

private theorem h11877 (s : Reads G) : Core.Red G.1 G.2 e8606 e8612 :=
  baseFull (.red_app e4391 e4396 e4522 (h150 s) ⟨by decide, by decide⟩)

private theorem h11878 (s : Reads G) : Core.Red G.1 G.2 e8607 e8613 :=
  baseFull (.red_app e8606 e8612 e6099 (h11877 s) ⟨by decide, by decide⟩)

private theorem h11879 (s : Reads G) : Core.Red G.1 G.2 e8612 e8614 :=
  baseFull (.red_app e4396 e38 e4522 (h183 s) ⟨by decide, by decide⟩)

private theorem h11880 (s : Reads G) : Core.Red G.1 G.2 e8613 e8615 :=
  baseFull (.red_app e8612 e8614 e6099 (h11879 s) ⟨by decide, by decide⟩)

private theorem h11881 (s : Reads G) : Core.Red G.1 G.2 e8610 e8616 :=
  baseFull (.red_app e4401 e30 e6099 (h173 s) ⟨by decide, by decide⟩)

private theorem h11882 (s : Reads G) : Core.Red G.1 G.2 e8611 e8617 :=
  baseFull (.red_app e8610 e8616 e6099 (h11881 s) ⟨by decide, by decide⟩)

private theorem h11883 (s : Reads G) : Core.Red G.1 G.2 e8614 e8618 :=
  baseFull (.red_app e38 e37 e4522 (h187 s) ⟨by decide, by decide⟩)

private theorem h11884 (s : Reads G) : Core.Red G.1 G.2 e8615 e8619 :=
  baseFull (.red_app e8614 e8618 e6099 (h11883 s) ⟨by decide, by decide⟩)

private theorem h11889 (s : Reads G) : Core.Red G.1 G.2 e8618 e8621 :=
  baseFull (.red_beta e1 e36 e4522 e8621 (by exact plugCorrect [e4522] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11890 (s : Reads G) : Core.Red G.1 G.2 e8619 e8622 :=
  baseFull (.red_app e8618 e8621 e6099 (h11889 s) ⟨by decide, by decide⟩)

private theorem h11893 (s : Reads G) : Core.Red G.1 G.2 e8622 e8617 :=
  baseFull (.red_beta e1 e8620 e6099 e8617 (by exact plugCorrect [e6099] rfl e8620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11894 (s : Reads G) : Core.Red G.1 G.2 e8619 e8617 :=
  baseFull (.red_trans e8619 e8622 e8617 (h11890 s) (h11893 s) ⟨by decide, by decide⟩)

private theorem h11898 (s : Reads G) : Core.DefEq G.1 G.2 e8619 e8617 true :=
  baseFull (.defeq_red e8619 e8617 e8617 true true false (h11894 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e6099,e6099]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11899 (s : Reads G) : Core.DefEq G.1 G.2 e8615 e8617 true :=
  baseFull (.defeq_red e8615 e8619 e8617 true true true (h11884 s) (fun _ => h11898 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11900 (s : Reads G) : Core.DefEq G.1 G.2 e8617 e8615 true :=
  baseFull (.defeq_symm e8617 e8615 true true (h11899 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11901 (s : Reads G) : Core.DefEq G.1 G.2 e8611 e8615 true :=
  baseFull (.defeq_red e8611 e8617 e8615 true true true (h11882 s) (fun _ => h11900 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11902 (s : Reads G) : Core.DefEq G.1 G.2 e8615 e8611 true :=
  baseFull (.defeq_symm e8615 e8611 true true (h11901 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11903 (s : Reads G) : Core.DefEq G.1 G.2 e8613 e8611 true :=
  baseFull (.defeq_red e8613 e8615 e8611 true true true (h11880 s) (fun _ => h11902 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11904 (s : Reads G) : Core.DefEq G.1 G.2 e8607 e8611 true :=
  baseFull (.defeq_red e8607 e8613 e8611 true true true (h11878 s) (fun _ => h11903 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11905 (s : Reads G) : Core.DefEq G.1 G.2 e8611 e8607 true :=
  baseFull (.defeq_symm e8611 e8607 true true (h11904 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11906 (s : Reads G) : Core.DefEq G.1 G.2 e8609 e8607 true :=
  baseFull (.defeq_red e8609 e8611 e8607 true true true (h11876 s) (fun _ => h11905 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11907 (s : Reads G) : Core.DefEq G.1 G.2 e8601 e8607 true :=
  baseFull (.defeq_red e8601 e8609 e8607 true true true (h11874 s) (fun _ => h11906 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11908 (s : Reads G) : Core.DefEq G.1 G.2 e8607 e8601 true :=
  baseFull (.defeq_symm e8607 e8601 true true (h11907 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11909 (s : Reads G) : Core.DefEq G.1 G.2 e8603 e8601 true :=
  baseFull (.defeq_red e8603 e8607 e8601 true true true (h11872 s) (fun _ => h11908 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11910 (s : Reads G) : Core.DefEq G.1 G.2 e8595 e8601 true :=
  baseFull (.defeq_red e8595 e8603 e8601 true true true (h11870 s) (fun _ => h11909 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11911 (s : Reads G) : Core.DefEq G.1 G.2 e8601 e8595 true :=
  baseFull (.defeq_symm e8601 e8595 true true (h11910 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11913 (s : Reads G) : Core.Check G.1 G.2 e8459 e8599 :=
  baseFull (.check_app e8457 e8458 e8600 e8595 e8599 e8601 e8599 (h11854 s) (.inl rfl) (h11860 s) (fun _ => h11911 s) (by exact plugCorrect [e8458] rfl e8599 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11920 (s : Reads G) : Core.Check G.1 G.2 e8460 e8625 :=
  baseFull (.check_app e8459 e4352 e8599 e1 e8598 e1 e8625 (h11913 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e8598 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11921 (s : Reads G) : Core.Check G.1 G.2 e8576 e6398 :=
  baseFull (.check_fvar 2 e6398 ⟨by decide, by decide⟩)

private theorem h11924 (s : Reads G) : Core.Check G.1 G.2 e8577 e8626 :=
  baseFull (.check_app e8460 e8576 e8625 e6398 e8624 e6398 e8626 (h11920 s) (.inl rfl) (h11921 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8576] rfl e8624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11928 (s : Reads G) : Core.Red G.1 G.2 e8623 e8627 :=
  baseFull (.red_beta e1 e8455 e4352 e8627 (by exact plugCorrect [e4352] rfl e8455 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11929 (s : Reads G) : Core.Red G.1 G.2 e8626 e8628 :=
  baseFull (.red_app e8623 e8627 e8576 (h11928 s) ⟨by decide, by decide⟩)

private theorem h11931 (s : Reads G) : Core.Red G.1 G.2 e8628 e8431 :=
  baseFull (.red_beta e6398 e8431 e8576 e8431 (by exact plugCorrect [e8576] rfl e8431 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11932 (s : Reads G) : Core.Red G.1 G.2 e8626 e8431 :=
  baseFull (.red_trans e8626 e8628 e8431 (h11929 s) (h11931 s) ⟨by decide, by decide⟩)

private theorem h11939 (s : Reads G) : Core.DefEq G.1 G.2 e8626 e8431 true :=
  baseFull (.defeq_red e8626 e8431 e8431 true true false (h11932 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e4352,e6099]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11941 (s : Reads G) : Core.Check G.1 G.2 e8578 e8434 :=
  baseFull (.check_app e8439 e8577 e8528 e8431 e8434 e8626 e8434 (h11636 s) (.inl rfl) (h11924 s) (fun _ => h11939 s) (by exact plugCorrect [e8577] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11943 (s : Reads G) : Core.Check G.1 G.2 e8463 e8629 :=
  baseFull (.check_lam e6398 e8462 e8578 e8434 e8434 e9 2 Level.zero (by decide) (by exact plugCorrect [e8576] rfl e8462 0 (by decide)) (h6017 s) (.inl rfl) (h11941 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11950 (s : Reads G) : Core.Red G.1 G.2 e8631 e8434 :=
  baseFull (.red_beta e6402 e8434 e8630 e8434 (by exact plugCorrect [e8630] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11951 (s : Reads G) : Core.DefEq G.1 G.2 e8631 e8434 true :=
  baseFull (.defeq_red e8631 e8434 e8434 true true false (h11950 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e8431,e8433]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11952 (s : Reads G) : Core.DefEq G.1 G.2 e8434 e8631 true :=
  baseFull (.defeq_symm e8434 e8631 true true (h11951 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11953 (s : Reads G) : Core.DefEq G.1 G.2 e8629 e8553 true :=
  baseFull (.defeq_pi e6398 e6398 e8434 e8552 e8434 e8631 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8576] rfl e8434 0 (by decide)) (by exact plugCorrect [e8576] rfl e8552 0 (by decide)) (fun _ => h11952 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11955 (s : Reads G) : Core.Check G.1 G.2 e8550 e8574 :=
  baseFull (.check_app e8549 e8463 e8575 e8553 e8574 e8629 e8574 (h11797 s) (.inl rfl) (h11943 s) (fun _ => h11953 s) (by exact plugCorrect [e8463] rfl e8574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11963 (s : Reads G) : Core.Check G.1 G.2 e8465 e8635 :=
  baseFull (.check_app e485 e8431 e484 e9 e483 e9 e8635 (h4033 s) (.inl rfl) (h11463 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8431] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11966 (s : Reads G) : Core.Check G.1 G.2 e8466 e8636 :=
  baseFull (.check_app e8465 e8433 e8635 e9 e8634 e9 e8636 (h11963 s) (.inl rfl) (h11466 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8433] rfl e8634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11967 (s : Reads G) : Core.Check G.1 G.2 e8632 e6401 :=
  baseFull (.check_fvar 2 e6401 ⟨by decide, by decide⟩)

private theorem h11968 (s : Reads G) : Core.Red G.1 G.2 e6401 e8637 :=
  baseFull (.red_app e6400 e8606 e4352 (h11871 s) ⟨by decide, by decide⟩)

private theorem h11969 (s : Reads G) : Core.Red G.1 G.2 e8637 e8638 :=
  baseFull (.red_app e8606 e8612 e4352 (h11877 s) ⟨by decide, by decide⟩)

private theorem h11970 (s : Reads G) : Core.Red G.1 G.2 e8638 e8639 :=
  baseFull (.red_app e8612 e8614 e4352 (h11879 s) ⟨by decide, by decide⟩)

private theorem h11971 (s : Reads G) : Core.Red G.1 G.2 e8639 e8640 :=
  baseFull (.red_app e8614 e8618 e4352 (h11883 s) ⟨by decide, by decide⟩)

private theorem h11972 (s : Reads G) : Core.Red G.1 G.2 e8433 e8641 :=
  baseFull (.red_app e6152 e8411 e6099 (h11309 s) ⟨by decide, by decide⟩)

private theorem h11973 (s : Reads G) : Core.Red G.1 G.2 e8641 e8642 :=
  baseFull (.red_app e8411 e8425 e6099 (h11338 s) ⟨by decide, by decide⟩)

private theorem h11976 (s : Reads G) : Core.Red G.1 G.2 e8642 e8643 :=
  baseFull (.red_beta e1 e8424 e6099 e8643 (by exact plugCorrect [e6099] rfl e8424 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11977 (s : Reads G) : Core.Red G.1 G.2 e8641 e8643 :=
  baseFull (.red_trans e8641 e8642 e8643 (h11973 s) (h11976 s) ⟨by decide, by decide⟩)

private theorem h11978 (s : Reads G) : Core.Red G.1 G.2 e8640 e8644 :=
  baseFull (.red_app e8618 e8621 e4352 (h11889 s) ⟨by decide, by decide⟩)

private theorem h11981 (s : Reads G) : Core.Red G.1 G.2 e8644 e8645 :=
  baseFull (.red_beta e1 e8620 e4352 e8645 (by exact plugCorrect [e4352] rfl e8620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11982 (s : Reads G) : Core.Red G.1 G.2 e8640 e8645 :=
  baseFull (.red_trans e8640 e8644 e8645 (h11978 s) (h11981 s) ⟨by decide, by decide⟩)

private theorem h11983 (s : Reads G) : Core.Red G.1 G.2 e8643 e8646 :=
  baseFull (.red_app e6631 e8608 e4352 (h11873 s) ⟨by decide, by decide⟩)

private theorem h11984 (s : Reads G) : Core.Red G.1 G.2 e8646 e8647 :=
  baseFull (.red_app e8608 e8610 e4352 (h11875 s) ⟨by decide, by decide⟩)

private theorem h11985 (s : Reads G) : Core.Red G.1 G.2 e8647 e8645 :=
  baseFull (.red_app e8610 e8616 e4352 (h11881 s) ⟨by decide, by decide⟩)

private theorem h11988 (s : Reads G) : Core.DefEq G.1 G.2 e8647 e8645 true :=
  baseFull (.defeq_red e8647 e8645 e8645 true true false (h11985 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e6099,e4352]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11989 (s : Reads G) : Core.DefEq G.1 G.2 e8646 e8645 true :=
  baseFull (.defeq_red e8646 e8647 e8645 true true true (h11984 s) (fun _ => h11988 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11990 (s : Reads G) : Core.DefEq G.1 G.2 e8643 e8645 true :=
  baseFull (.defeq_red e8643 e8646 e8645 true true true (h11983 s) (fun _ => h11989 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11991 (s : Reads G) : Core.DefEq G.1 G.2 e8645 e8643 true :=
  baseFull (.defeq_symm e8645 e8643 true true (h11990 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11992 (s : Reads G) : Core.DefEq G.1 G.2 e8640 e8643 true :=
  baseFull (.defeq_red e8640 e8645 e8643 true true true (h11982 s) (fun _ => h11991 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11993 (s : Reads G) : Core.DefEq G.1 G.2 e8643 e8640 true :=
  baseFull (.defeq_symm e8643 e8640 true true (h11992 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11994 (s : Reads G) : Core.DefEq G.1 G.2 e8641 e8640 true :=
  baseFull (.defeq_red e8641 e8643 e8640 true true true (h11977 s) (fun _ => h11993 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11995 (s : Reads G) : Core.DefEq G.1 G.2 e8433 e8640 true :=
  baseFull (.defeq_red e8433 e8641 e8640 true true true (h11972 s) (fun _ => h11994 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11996 (s : Reads G) : Core.DefEq G.1 G.2 e8640 e8433 true :=
  baseFull (.defeq_symm e8640 e8433 true true (h11995 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11997 (s : Reads G) : Core.DefEq G.1 G.2 e8639 e8433 true :=
  baseFull (.defeq_red e8639 e8640 e8433 true true true (h11971 s) (fun _ => h11996 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11998 (s : Reads G) : Core.DefEq G.1 G.2 e8638 e8433 true :=
  baseFull (.defeq_red e8638 e8639 e8433 true true true (h11970 s) (fun _ => h11997 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11999 (s : Reads G) : Core.DefEq G.1 G.2 e8637 e8433 true :=
  baseFull (.defeq_red e8637 e8638 e8433 true true true (h11969 s) (fun _ => h11998 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12000 (s : Reads G) : Core.DefEq G.1 G.2 e6401 e8433 true :=
  baseFull (.defeq_red e6401 e8637 e8433 true true true (h11968 s) (fun _ => h11999 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12002 (s : Reads G) : Core.Check G.1 G.2 e8633 e8434 :=
  baseFull (.check_app e8466 e8632 e8636 e8433 e8434 e6401 e8434 (h11966 s) (.inl rfl) (h11967 s) (fun _ => h12000 s) (by exact plugCorrect [e8632] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12004 (s : Reads G) : Core.Check G.1 G.2 e8468 e8648 :=
  baseFull (.check_lam e6401 e8467 e8633 e8434 e8434 e9 2 Level.zero (by decide) (by exact plugCorrect [e8632] rfl e8467 0 (by decide)) (h6021 s) (.inl rfl) (h12002 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12010 (s : Reads G) : Core.Red G.1 G.2 e8650 e8434 :=
  baseFull (.red_beta e6402 e8434 e8649 e8434 (by exact plugCorrect [e8649] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12011 (s : Reads G) : Core.DefEq G.1 G.2 e8650 e8434 true :=
  baseFull (.defeq_red e8650 e8434 e8434 true true false (h12010 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e8431,e8433]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12012 (s : Reads G) : Core.DefEq G.1 G.2 e8434 e8650 true :=
  baseFull (.defeq_symm e8434 e8650 true true (h12011 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12013 (s : Reads G) : Core.DefEq G.1 G.2 e8648 e8555 true :=
  baseFull (.defeq_pi e6401 e6401 e8434 e8554 e8434 e8650 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8632] rfl e8434 0 (by decide)) (by exact plugCorrect [e8632] rfl e8554 0 (by decide)) (fun _ => h12012 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12015 (s : Reads G) : Core.Check G.1 G.2 e8551 e8573 :=
  baseFull (.check_app e8550 e8468 e8574 e8555 e8573 e8648 e8573 (h11955 s) (.inl rfl) (h12004 s) (fun _ => h12013 s) (by exact plugCorrect [e8468] rfl e8573 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12021 (s : Reads G) : Core.Check G.1 G.2 e8470 e8652 :=
  baseFull (.check_lam e6182 e8469 e8551 e8573 e8651 e9 2 Level.zero (by decide) (by exact plugCorrect [e8547] rfl e8469 0 (by decide)) (h5347 s) (.inl rfl) (h12015 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12029 (s : Reads G) : Core.Red G.1 G.2 e8573 e8434 :=
  baseFull (.red_beta e6402 e8434 e8548 e8434 (by exact plugCorrect [e8548] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12031 (s : Reads G) : Core.Red G.1 G.2 e8654 e8434 :=
  baseFull (.red_beta e6183 e8434 e8653 e8434 (by exact plugCorrect [e8653] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12032 (s : Reads G) : Core.DefEq G.1 G.2 e8654 e8434 true :=
  baseFull (.defeq_red e8654 e8434 e8434 true true false (h12031 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e8431,e8433]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12033 (s : Reads G) : Core.DefEq G.1 G.2 e8434 e8654 true :=
  baseFull (.defeq_symm e8434 e8654 true true (h12032 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12034 (s : Reads G) : Core.DefEq G.1 G.2 e8573 e8654 true :=
  baseFull (.defeq_red e8573 e8434 e8654 true true true (h12029 s) (fun _ => h12033 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12035 (s : Reads G) : Core.DefEq G.1 G.2 e8652 e8481 true :=
  baseFull (.defeq_pi e6182 e6182 e8651 e8480 e8573 e8654 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8547] rfl e8651 0 (by decide)) (by exact plugCorrect [e8547] rfl e8480 0 (by decide)) (fun _ => h12034 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12037 (s : Reads G) : Core.Check G.1 G.2 e8477 e8520 :=
  baseFull (.check_app e8476 e8470 e8521 e8481 e8520 e8652 e8520 (h11711 s) (.inl rfl) (h12021 s) (fun _ => h12035 s) (by exact plugCorrect [e8470] rfl e8520 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12042 (s : Reads G) : Core.Check G.1 G.2 e8472 e8656 :=
  baseFull (.check_lam e8429 e8471 e8477 e8520 e8655 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8473] rfl e8471 0 (by decide)) (h11448 s) (.inl rfl) (h12037 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12056 (s : Reads G) : Core.Check G.1 G.2 e8372 e8659 :=
  baseFull (.check_lam e1 e8371 e8472 e8656 e8658 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8371 0 (by decide)) (h1 s) (.inl rfl) (h12042 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12071 (s : Reads G) : Core.Red G.1 G.2 e8660 e8661 :=
  baseFull (.red_beta e1 e8308 e6099 e8661 (by exact plugCorrect [e6099] rfl e8308 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12076 (s : Reads G) : Core.Red G.1 G.2 e8520 e8434 :=
  baseFull (.red_beta e6183 e8434 e8474 e8434 (by exact plugCorrect [e8474] rfl e8434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12077 (s : Reads G) : Core.DefEq G.1 G.2 e8520 e8434 true :=
  baseFull (.defeq_red e8520 e8434 e8434 true true false (h12076 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e8431,e8433]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12078 (s : Reads G) : Core.DefEq G.1 G.2 e8434 e8520 true :=
  baseFull (.defeq_symm e8434 e8520 true true (h12077 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12079 (s : Reads G) : Core.DefEq G.1 G.2 e8661 e8656 true :=
  baseFull (.defeq_pi e8429 e8429 e8434 e8655 e8434 e8520 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8473] rfl e8434 0 (by decide)) (by exact plugCorrect [e8473] rfl e8655 0 (by decide)) (fun _ => h12078 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12080 (s : Reads G) : Core.DefEq G.1 G.2 e8660 e8656 true :=
  baseFull (.defeq_red e8660 e8661 e8656 true true true (h12071 s) (fun _ => h12079 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12081 (s : Reads G) : Core.DefEq G.1 G.2 e8656 e8660 true :=
  baseFull (.defeq_symm e8656 e8660 true true (h12080 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12082 (s : Reads G) : Core.DefEq G.1 G.2 e8659 e8386 true :=
  baseFull (.defeq_pi e1 e1 e8658 e8385 e8656 e8660 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e8658 0 (by decide)) (by exact plugCorrect [e4522] rfl e8385 0 (by decide)) (fun _ => h12081 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12084 (s : Reads G) : Core.Check G.1 G.2 e8379 e8391 :=
  baseFull (.check_app e8378 e8372 e8392 e8386 e8391 e8659 e8391 (h11377 s) (.inl rfl) (h12056 s) (fun _ => h12082 s) (by exact plugCorrect [e8372] rfl e8391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12085 (s : Reads G) : Core.Red G.1 G.2 e8391 e8311 :=
  baseFull (.red_beta e1 e8308 e4522 e8311 (by exact plugCorrect [e4522] rfl e8308 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12086 (s : Reads G) : Core.Check G.1 G.2 e8312 e8310 :=
  baseFull (.check_fvar 2 e8310 ⟨by decide, by decide⟩)

private theorem h12087 (s : Reads G) : Core.Check G.1 G.2 e8382 e6183 :=
  baseFull (.check_app e8379 e8312 e8391 e8310 e6183 e8310 e6183 (h12084 s) (.inr (h12085 s)) (h12086 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8312] rfl e6183 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12089 (s : Reads G) : Core.Check G.1 G.2 e8381 e8311 :=
  baseFull (.check_lam e8310 e8380 e8382 e6183 e6183 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8312] rfl e8380 0 (by decide)) (h11126 s) (.inl rfl) (h12087 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12092 (s : Reads G) : Core.Check G.1 G.2 e8376 e8309 :=
  baseFull (.check_lam e1 e8375 e8381 e8311 e8308 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8375 0 (by decide)) (h1 s) (.inl rfl) (h12089 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12103 (s : Reads G) : Core.Check G.1 G.2 e1455 e1357 :=
  baseFull (.check_lam e1 e1454 e8376 e8309 e1356 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1454 0 (by decide)) (h1 s) (.inl rfl) (h12092 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1357
def declValue : Expr := e1455
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_or_ge") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h11130 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h12103 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | 1117 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "GE") "ge")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 1128 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "eq_or_lt_of_le")
  | 190 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_refl")
  | 1129 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_succ_of_le")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 945 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_le")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 22 => (ConLeche.Name.str .anonymous "Unit")
  | 1122 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "lt_or_ge") "match_1_1")
  | 1123 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "lt_or_ge") "match_1_3")
  | 1124 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "lt_or_ge") "match_1_5")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1130).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1130)) := by decide

end VLean.TermAdmission.StringRealNatLt_or_ge_f
