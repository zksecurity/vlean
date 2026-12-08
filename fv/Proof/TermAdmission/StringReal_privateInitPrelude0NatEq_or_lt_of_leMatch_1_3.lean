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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_3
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
private abbrev e31 : Expr := (Expr.pi e1 e1)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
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
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4523 : Expr := (Expr.app e97 e4522)
private abbrev e5256 : Expr := (Expr.app e97 e4352)
private abbrev e5281 : Expr := (Expr.app e5256 e4522)
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e6124 : Expr := (Expr.pi e28 e624)
private abbrev e645 : Expr := (Expr.const 11 [Level.zero])
private abbrev e6561 : Expr := (Expr.pi e5281 e9)
private abbrev e6344 : Expr := (Expr.fvar 2 e5281)
private abbrev e5257 : Expr := (Expr.app e5256 e5)
private abbrev e6559 : Expr := (Expr.pi e5257 e9)
private abbrev e6560 : Expr := (Expr.pi e1 e6559)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e790 : Expr := (Expr.pi e99 e9)
private abbrev e791 : Expr := (Expr.pi e1 e790)
private abbrev e792 : Expr := (Expr.pi e1 e791)
private abbrev e6602 : Expr := (Expr.fvar 2 e1)
private abbrev e6603 : Expr := (Expr.app e4523 e6602)
private abbrev e793 : Expr := (Expr.app e97 e612)
private abbrev e794 : Expr := (Expr.app e793 e612)
private abbrev e6562 : Expr := (Expr.fvar 0 e792)
private abbrev e839 : Expr := (Expr.app e793 e5)
private abbrev e6619 : Expr := (Expr.pi e839 e9)
private abbrev e6620 : Expr := (Expr.pi e1 e6619)
private abbrev e6563 : Expr := (Expr.app e6562 e612)
private abbrev e6621 : Expr := (Expr.pi e794 e9)
private abbrev e6564 : Expr := (Expr.app e6563 e612)
private abbrev e6617 : Expr := (Expr.fvar 1 e794)
private abbrev e6618 : Expr := (Expr.app e6564 e6617)
private abbrev e6565 : Expr := (Expr.app e6564 e5)
private abbrev e6566 : Expr := (Expr.pi e794 e6565)
private abbrev e6623 : Expr := (Expr.app e793 e6099)
private abbrev e6629 : Expr := (Expr.pi e6623 e9)
private abbrev e6624 : Expr := (Expr.app e6563 e6099)
private abbrev e6627 : Expr := (Expr.fvar 2 e6623)
private abbrev e6628 : Expr := (Expr.app e6624 e6627)
private abbrev e6625 : Expr := (Expr.app e6624 e5)
private abbrev e6626 : Expr := (Expr.pi e6623 e6625)
private abbrev e799 : Expr := (Expr.app e793 e76)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e6567 : Expr := (Expr.app e6563 e33)
private abbrev e6568 : Expr := (Expr.app e6567 e5)
private abbrev e6569 : Expr := (Expr.pi e799 e6568)
private abbrev e6570 : Expr := (Expr.pi e1 e6569)
private abbrev e6631 : Expr := (Expr.app e97 e6099)
private abbrev e6632 : Expr := (Expr.app e6631 e612)
private abbrev e6639 : Expr := (Expr.app e6631 e5)
private abbrev e6640 : Expr := (Expr.pi e6639 e9)
private abbrev e6641 : Expr := (Expr.pi e1 e6640)
private abbrev e6633 : Expr := (Expr.app e6562 e6099)
private abbrev e6642 : Expr := (Expr.pi e6632 e9)
private abbrev e6634 : Expr := (Expr.app e6633 e612)
private abbrev e6637 : Expr := (Expr.fvar 2 e6632)
private abbrev e6638 : Expr := (Expr.app e6634 e6637)
private abbrev e6635 : Expr := (Expr.app e6634 e5)
private abbrev e6636 : Expr := (Expr.pi e6632 e6635)
private abbrev e392 : Expr := (Expr.app e97 e76)
private abbrev e805 : Expr := (Expr.app e392 e612)
private abbrev e6571 : Expr := (Expr.app e6562 e33)
private abbrev e6572 : Expr := (Expr.app e6571 e612)
private abbrev e6573 : Expr := (Expr.app e6572 e5)
private abbrev e6574 : Expr := (Expr.pi e805 e6573)
private abbrev e6575 : Expr := (Expr.pi e1 e6574)
private abbrev e6649 : Expr := (Expr.app e32 e6602)
private abbrev e6650 : Expr := (Expr.app e6631 e6649)
private abbrev e6656 : Expr := (Expr.pi e6650 e9)
private abbrev e6651 : Expr := (Expr.app e6633 e6649)
private abbrev e6654 : Expr := (Expr.fvar 3 e6650)
private abbrev e6655 : Expr := (Expr.app e6651 e6654)
private abbrev e6652 : Expr := (Expr.app e6651 e5)
private abbrev e6653 : Expr := (Expr.pi e6650 e6652)
private abbrev e6644 : Expr := (Expr.app e6631 e76)
private abbrev e6645 : Expr := (Expr.app e6633 e33)
private abbrev e6646 : Expr := (Expr.app e6645 e5)
private abbrev e6647 : Expr := (Expr.pi e6644 e6646)
private abbrev e6648 : Expr := (Expr.pi e1 e6647)
private abbrev e811 : Expr := (Expr.app e97 e33)
private abbrev e812 : Expr := (Expr.app e811 e76)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e6576 : Expr := (Expr.app e6562 e100)
private abbrev e6577 : Expr := (Expr.app e6576 e33)
private abbrev e6578 : Expr := (Expr.app e6577 e5)
private abbrev e6579 : Expr := (Expr.pi e812 e6578)
private abbrev e6580 : Expr := (Expr.pi e1 e6579)
private abbrev e6581 : Expr := (Expr.pi e1 e6580)
private abbrev e6592 : Expr := (Expr.app e4523 e5)
private abbrev e6658 : Expr := (Expr.pi e6592 e9)
private abbrev e6659 : Expr := (Expr.pi e1 e6658)
private abbrev e6593 : Expr := (Expr.app e6562 e4522)
private abbrev e6660 : Expr := (Expr.pi e6603 e9)
private abbrev e6604 : Expr := (Expr.app e6593 e6602)
private abbrev e6611 : Expr := (Expr.fvar 3 e6603)
private abbrev e6612 : Expr := (Expr.app e6604 e6611)
private abbrev e6613 : Expr := (Expr.pi e6581 e6612)
private abbrev e6657 : Expr := (Expr.fvar 4 e6581)
private abbrev e6614 : Expr := (Expr.pi e6575 e6613)
private abbrev e6643 : Expr := (Expr.fvar 4 e6575)
private abbrev e6615 : Expr := (Expr.pi e6570 e6614)
private abbrev e6630 : Expr := (Expr.fvar 4 e6570)
private abbrev e6616 : Expr := (Expr.pi e6566 e6615)
private abbrev e6622 : Expr := (Expr.fvar 4 e6566)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e6605 : Expr := (Expr.app e6604 e132)
private abbrev e6606 : Expr := (Expr.pi e6581 e6605)
private abbrev e6607 : Expr := (Expr.pi e6575 e6606)
private abbrev e6608 : Expr := (Expr.pi e6570 e6607)
private abbrev e6609 : Expr := (Expr.pi e6566 e6608)
private abbrev e6610 : Expr := (Expr.pi e6603 e6609)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e6594 : Expr := (Expr.app e6593 e169)
private abbrev e6595 : Expr := (Expr.app e6594 e132)
private abbrev e6596 : Expr := (Expr.pi e6581 e6595)
private abbrev e6597 : Expr := (Expr.pi e6575 e6596)
private abbrev e6598 : Expr := (Expr.pi e6570 e6597)
private abbrev e6599 : Expr := (Expr.pi e6566 e6598)
private abbrev e6600 : Expr := (Expr.pi e6592 e6599)
private abbrev e6601 : Expr := (Expr.pi e1 e6600)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e6582 : Expr := (Expr.app e6562 e286)
private abbrev e6583 : Expr := (Expr.app e6582 e169)
private abbrev e6584 : Expr := (Expr.app e6583 e132)
private abbrev e6585 : Expr := (Expr.pi e6581 e6584)
private abbrev e6586 : Expr := (Expr.pi e6575 e6585)
private abbrev e6587 : Expr := (Expr.pi e6570 e6586)
private abbrev e6588 : Expr := (Expr.pi e6566 e6587)
private abbrev e6589 : Expr := (Expr.pi e99 e6588)
private abbrev e6590 : Expr := (Expr.pi e1 e6589)
private abbrev e6591 : Expr := (Expr.pi e1 e6590)
private abbrev e795 : Expr := (Expr.app e132 e612)
private abbrev e796 : Expr := (Expr.app e795 e612)
private abbrev e797 : Expr := (Expr.app e796 e5)
private abbrev e798 : Expr := (Expr.pi e794 e797)
private abbrev e800 : Expr := (Expr.app e286 e612)
private abbrev e801 : Expr := (Expr.app e800 e33)
private abbrev e802 : Expr := (Expr.app e801 e5)
private abbrev e803 : Expr := (Expr.pi e799 e802)
private abbrev e804 : Expr := (Expr.pi e1 e803)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e806 : Expr := (Expr.app e291 e33)
private abbrev e807 : Expr := (Expr.app e806 e612)
private abbrev e808 : Expr := (Expr.app e807 e5)
private abbrev e809 : Expr := (Expr.pi e805 e808)
private abbrev e810 : Expr := (Expr.pi e1 e809)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e813 : Expr := (Expr.app e298 e100)
private abbrev e814 : Expr := (Expr.app e813 e33)
private abbrev e815 : Expr := (Expr.app e814 e5)
private abbrev e816 : Expr := (Expr.pi e812 e815)
private abbrev e817 : Expr := (Expr.pi e1 e816)
private abbrev e818 : Expr := (Expr.pi e1 e817)
private abbrev e819 : Expr := (Expr.app e291 e286)
private abbrev e820 : Expr := (Expr.app e819 e169)
private abbrev e821 : Expr := (Expr.app e820 e132)
private abbrev e822 : Expr := (Expr.pi e818 e821)
private abbrev e823 : Expr := (Expr.pi e810 e822)
private abbrev e824 : Expr := (Expr.pi e804 e823)
private abbrev e825 : Expr := (Expr.pi e798 e824)
private abbrev e826 : Expr := (Expr.pi e99 e825)
private abbrev e827 : Expr := (Expr.pi e1 e826)
private abbrev e828 : Expr := (Expr.pi e1 e827)
private abbrev e829 : Expr := (Expr.pi e792 e828)
private abbrev e6792 : Expr := (Expr.fvar 3 e1)
private abbrev e6793 : Expr := (Expr.app e97 e6792)
private abbrev e6794 : Expr := (Expr.app e6793 e6602)
private abbrev e6801 : Expr := (Expr.app e6793 e5)
private abbrev e6802 : Expr := (Expr.pi e6801 e9)
private abbrev e6803 : Expr := (Expr.pi e1 e6802)
private abbrev e6795 : Expr := (Expr.app e6562 e6792)
private abbrev e6804 : Expr := (Expr.pi e6794 e9)
private abbrev e6796 : Expr := (Expr.app e6795 e6602)
private abbrev e6799 : Expr := (Expr.fvar 4 e6794)
private abbrev e6800 : Expr := (Expr.app e6796 e6799)
private abbrev e6797 : Expr := (Expr.app e6796 e5)
private abbrev e6798 : Expr := (Expr.pi e6794 e6797)
private abbrev e246 : Expr := (Expr.app e97 e5)
private abbrev e6710 : Expr := (Expr.app e246 e6602)
private abbrev e6661 : Expr := (Expr.app e6562 e7)
private abbrev e6711 : Expr := (Expr.app e6661 e6602)
private abbrev e6712 : Expr := (Expr.app e6711 e5)
private abbrev e6713 : Expr := (Expr.pi e6710 e6712)
private abbrev e6714 : Expr := (Expr.lam e1 e6713)
private abbrev e6805 : Expr := (Expr.app e6714 e612)
private abbrev e6806 : Expr := (Expr.app e6714 e76)
private abbrev e6807 : Expr := (Expr.pi e1 e6806)
private abbrev e6808 : Expr := (Expr.app e6714 e8)
private abbrev e6809 : Expr := (Expr.pi e6807 e6808)
private abbrev e6810 : Expr := (Expr.pi e6805 e6809)
private abbrev e6811 : Expr := (Expr.pi e1 e6810)
private abbrev e6715 : Expr := (Expr.app e645 e6714)
private abbrev e6812 : Expr := (Expr.app e6714 e4522)
private abbrev e6813 : Expr := (Expr.pi e6807 e6812)
private abbrev e6814 : Expr := (Expr.pi e6805 e6813)
private abbrev e6716 : Expr := (Expr.app e6715 e4522)
private abbrev e6717 : Expr := (Expr.app e793 e6602)
private abbrev e6817 : Expr := (Expr.app e793 e4522)
private abbrev e6823 : Expr := (Expr.pi e6817 e9)
private abbrev e6818 : Expr := (Expr.app e6563 e4522)
private abbrev e6821 : Expr := (Expr.fvar 2 e6817)
private abbrev e6822 : Expr := (Expr.app e6818 e6821)
private abbrev e6819 : Expr := (Expr.app e6818 e5)
private abbrev e6820 : Expr := (Expr.pi e6817 e6819)
private abbrev e6668 : Expr := (Expr.app e6563 e7)
private abbrev e6669 : Expr := (Expr.app e6668 e5)
private abbrev e6670 : Expr := (Expr.pi e839 e6669)
private abbrev e6671 : Expr := (Expr.lam e1 e6670)
private abbrev e6824 : Expr := (Expr.app e6671 e612)
private abbrev e6825 : Expr := (Expr.app e6671 e76)
private abbrev e6826 : Expr := (Expr.pi e1 e6825)
private abbrev e6827 : Expr := (Expr.app e6671 e8)
private abbrev e6828 : Expr := (Expr.pi e6826 e6827)
private abbrev e6829 : Expr := (Expr.pi e6824 e6828)
private abbrev e6830 : Expr := (Expr.pi e1 e6829)
private abbrev e6672 : Expr := (Expr.app e645 e6671)
private abbrev e6831 : Expr := (Expr.app e6671 e6602)
private abbrev e6832 : Expr := (Expr.pi e6826 e6831)
private abbrev e6833 : Expr := (Expr.pi e6824 e6832)
private abbrev e6718 : Expr := (Expr.app e6672 e6602)
private abbrev e6834 : Expr := (Expr.fvar 5 e794)
private abbrev e6836 : Expr := (Expr.app e6564 e6834)
private abbrev e6835 : Expr := (Expr.app e6622 e6834)
private abbrev e6743 : Expr := (Expr.app e6622 e5)
private abbrev e6744 : Expr := (Expr.lam e794 e6743)
private abbrev e6745 : Expr := (Expr.app e6718 e6744)
private abbrev e6837 : Expr := (Expr.fvar 6 e1)
private abbrev e6838 : Expr := (Expr.app e32 e6837)
private abbrev e6839 : Expr := (Expr.app e793 e6838)
private abbrev e6755 : Expr := (Expr.fvar 5 e6570)
private abbrev e6845 : Expr := (Expr.app e6563 e6838)
private abbrev e6846 : Expr := (Expr.app e6845 e5)
private abbrev e6847 : Expr := (Expr.pi e6839 e6846)
private abbrev e6840 : Expr := (Expr.app e6755 e6837)
private abbrev e6843 : Expr := (Expr.fvar 7 e6839)
private abbrev e6848 : Expr := (Expr.app e6845 e6843)
private abbrev e6844 : Expr := (Expr.app e6840 e6843)
private abbrev e6841 : Expr := (Expr.app e6840 e5)
private abbrev e6842 : Expr := (Expr.lam e6839 e6841)
private abbrev e6756 : Expr := (Expr.app e6755 e7)
private abbrev e6757 : Expr := (Expr.app e6756 e5)
private abbrev e6758 : Expr := (Expr.lam e799 e6757)
private abbrev e6759 : Expr := (Expr.lam e1 e6758)
private abbrev e6849 : Expr := (Expr.app e6671 e6099)
private abbrev e6760 : Expr := (Expr.app e6745 e6759)
private abbrev e6850 : Expr := (Expr.app e6563 e6602)
private abbrev e6851 : Expr := (Expr.app e6850 e5)
private abbrev e6852 : Expr := (Expr.pi e6717 e6851)
private abbrev e6815 : Expr := (Expr.fvar 6 e6717)
private abbrev e6853 : Expr := (Expr.app e6850 e6815)
private abbrev e6816 : Expr := (Expr.app e6760 e6815)
private abbrev e6761 : Expr := (Expr.app e6760 e5)
private abbrev e6762 : Expr := (Expr.lam e6717 e6761)
private abbrev e6763 : Expr := (Expr.app e6716 e6762)
private abbrev e6854 : Expr := (Expr.fvar 8 e1)
private abbrev e6855 : Expr := (Expr.app e32 e6854)
private abbrev e6856 : Expr := (Expr.app e97 e6855)
private abbrev e6857 : Expr := (Expr.app e6856 e6602)
private abbrev e6882 : Expr := (Expr.fvar 9 e1)
private abbrev e6883 : Expr := (Expr.app e6856 e6882)
private abbrev e6858 : Expr := (Expr.app e6856 e5)
private abbrev e6889 : Expr := (Expr.pi e6858 e9)
private abbrev e6890 : Expr := (Expr.pi e1 e6889)
private abbrev e6859 : Expr := (Expr.app e6562 e6855)
private abbrev e6891 : Expr := (Expr.pi e6883 e9)
private abbrev e6884 : Expr := (Expr.app e6859 e6882)
private abbrev e6887 : Expr := (Expr.fvar 10 e6883)
private abbrev e6888 : Expr := (Expr.app e6884 e6887)
private abbrev e6885 : Expr := (Expr.app e6884 e5)
private abbrev e6886 : Expr := (Expr.pi e6883 e6885)
private abbrev e6860 : Expr := (Expr.app e6859 e7)
private abbrev e6861 : Expr := (Expr.app e6860 e5)
private abbrev e6862 : Expr := (Expr.pi e6858 e6861)
private abbrev e6863 : Expr := (Expr.lam e1 e6862)
private abbrev e6892 : Expr := (Expr.app e6863 e612)
private abbrev e6893 : Expr := (Expr.app e6863 e76)
private abbrev e6894 : Expr := (Expr.pi e1 e6893)
private abbrev e6895 : Expr := (Expr.app e6863 e8)
private abbrev e6896 : Expr := (Expr.pi e6894 e6895)
private abbrev e6897 : Expr := (Expr.pi e6892 e6896)
private abbrev e6898 : Expr := (Expr.pi e1 e6897)
private abbrev e6864 : Expr := (Expr.app e645 e6863)
private abbrev e6899 : Expr := (Expr.app e6863 e6602)
private abbrev e6900 : Expr := (Expr.pi e6894 e6899)
private abbrev e6901 : Expr := (Expr.pi e6892 e6900)
private abbrev e6865 : Expr := (Expr.app e6864 e6602)
private abbrev e6866 : Expr := (Expr.app e6856 e612)
private abbrev e6768 : Expr := (Expr.fvar 6 e6575)
private abbrev e6904 : Expr := (Expr.app e6859 e612)
private abbrev e6905 : Expr := (Expr.app e6904 e5)
private abbrev e6906 : Expr := (Expr.pi e6866 e6905)
private abbrev e6867 : Expr := (Expr.app e6768 e6854)
private abbrev e6902 : Expr := (Expr.fvar 9 e6866)
private abbrev e6907 : Expr := (Expr.app e6904 e6902)
private abbrev e6903 : Expr := (Expr.app e6867 e6902)
private abbrev e6868 : Expr := (Expr.app e6867 e5)
private abbrev e6869 : Expr := (Expr.lam e6866 e6868)
private abbrev e6870 : Expr := (Expr.app e6865 e6869)
private abbrev e6908 : Expr := (Expr.app e32 e6882)
private abbrev e6909 : Expr := (Expr.app e6856 e6908)
private abbrev e6780 : Expr := (Expr.fvar 7 e6581)
private abbrev e6871 : Expr := (Expr.app e6856 e76)
private abbrev e6915 : Expr := (Expr.app e6859 e33)
private abbrev e6916 : Expr := (Expr.app e6915 e5)
private abbrev e6917 : Expr := (Expr.pi e6871 e6916)
private abbrev e6918 : Expr := (Expr.pi e1 e6917)
private abbrev e6872 : Expr := (Expr.app e6780 e6854)
private abbrev e6919 : Expr := (Expr.app e6859 e6908)
private abbrev e6920 : Expr := (Expr.app e6919 e5)
private abbrev e6921 : Expr := (Expr.pi e6909 e6920)
private abbrev e6910 : Expr := (Expr.app e6872 e6882)
private abbrev e6913 : Expr := (Expr.fvar 10 e6909)
private abbrev e6922 : Expr := (Expr.app e6919 e6913)
private abbrev e6914 : Expr := (Expr.app e6910 e6913)
private abbrev e6911 : Expr := (Expr.app e6910 e5)
private abbrev e6912 : Expr := (Expr.lam e6909 e6911)
private abbrev e6873 : Expr := (Expr.app e6872 e7)
private abbrev e6874 : Expr := (Expr.app e6873 e5)
private abbrev e6875 : Expr := (Expr.lam e6871 e6874)
private abbrev e6876 : Expr := (Expr.lam e1 e6875)
private abbrev e6923 : Expr := (Expr.app e6863 e6908)
private abbrev e6877 : Expr := (Expr.app e6870 e6876)
private abbrev e6924 : Expr := (Expr.app e6859 e6602)
private abbrev e6925 : Expr := (Expr.app e6924 e5)
private abbrev e6926 : Expr := (Expr.pi e6857 e6925)
private abbrev e6880 : Expr := (Expr.fvar 9 e6857)
private abbrev e6927 : Expr := (Expr.app e6924 e6880)
private abbrev e6881 : Expr := (Expr.app e6877 e6880)
private abbrev e6878 : Expr := (Expr.app e6877 e5)
private abbrev e6879 : Expr := (Expr.lam e6857 e6878)
private abbrev e6724 : Expr := (Expr.app e392 e6602)
private abbrev e6928 : Expr := (Expr.app e6571 e6602)
private abbrev e6929 : Expr := (Expr.app e6928 e5)
private abbrev e6930 : Expr := (Expr.pi e6724 e6929)
private abbrev e6931 : Expr := (Expr.pi e1 e6930)
private abbrev e101 : Expr := (Expr.app e97 e100)
private abbrev e859 : Expr := (Expr.app e101 e5)
private abbrev e253 : Expr := (Expr.app e32 e127)
private abbrev e6679 : Expr := (Expr.app e6562 e253)
private abbrev e6680 : Expr := (Expr.app e6679 e7)
private abbrev e6681 : Expr := (Expr.app e6680 e5)
private abbrev e6682 : Expr := (Expr.pi e859 e6681)
private abbrev e6683 : Expr := (Expr.lam e1 e6682)
private abbrev e6684 : Expr := (Expr.app e645 e6683)
private abbrev e6725 : Expr := (Expr.app e6684 e6602)
private abbrev e868 : Expr := (Expr.app e811 e612)
private abbrev e6769 : Expr := (Expr.app e6768 e8)
private abbrev e6770 : Expr := (Expr.app e6769 e5)
private abbrev e6771 : Expr := (Expr.lam e868 e6770)
private abbrev e6772 : Expr := (Expr.app e6725 e6771)
private abbrev e873 : Expr := (Expr.app e101 e76)
private abbrev e6781 : Expr := (Expr.app e6780 e127)
private abbrev e6782 : Expr := (Expr.app e6781 e7)
private abbrev e6783 : Expr := (Expr.app e6782 e5)
private abbrev e6784 : Expr := (Expr.lam e873 e6783)
private abbrev e6785 : Expr := (Expr.lam e1 e6784)
private abbrev e6786 : Expr := (Expr.app e6772 e6785)
private abbrev e6787 : Expr := (Expr.app e6786 e5)
private abbrev e6788 : Expr := (Expr.lam e6724 e6787)
private abbrev e6789 : Expr := (Expr.lam e1 e6788)
private abbrev e6932 : Expr := (Expr.app e32 e6792)
private abbrev e6933 : Expr := (Expr.app e97 e6932)
private abbrev e6934 : Expr := (Expr.app e6933 e6602)
private abbrev e6935 : Expr := (Expr.app e6562 e6932)
private abbrev e6936 : Expr := (Expr.app e6935 e6602)
private abbrev e6937 : Expr := (Expr.app e6936 e5)
private abbrev e6938 : Expr := (Expr.pi e6934 e6937)
private abbrev e6939 : Expr := (Expr.app e6714 e6932)
private abbrev e6790 : Expr := (Expr.app e6763 e6789)
private abbrev e6940 : Expr := (Expr.app e6604 e5)
private abbrev e6941 : Expr := (Expr.pi e6603 e6940)
private abbrev e6791 : Expr := (Expr.app e6790 e6611)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e874 : Expr := (Expr.app e137 e7)
private abbrev e875 : Expr := (Expr.app e874 e5)
private abbrev e876 : Expr := (Expr.lam e873 e875)
private abbrev e877 : Expr := (Expr.lam e1 e876)
private abbrev e6773 : Expr := (Expr.app e6772 e877)
private abbrev e6774 : Expr := (Expr.app e6773 e5)
private abbrev e6775 : Expr := (Expr.lam e6724 e6774)
private abbrev e6776 : Expr := (Expr.lam e1 e6775)
private abbrev e6777 : Expr := (Expr.app e6763 e6776)
private abbrev e6778 : Expr := (Expr.app e6777 e6611)
private abbrev e6779 : Expr := (Expr.lam e6581 e6778)
private abbrev e869 : Expr := (Expr.app e132 e8)
private abbrev e870 : Expr := (Expr.app e869 e5)
private abbrev e871 : Expr := (Expr.lam e868 e870)
private abbrev e6726 : Expr := (Expr.app e6725 e871)
private abbrev e6727 : Expr := (Expr.app e6726 e877)
private abbrev e6728 : Expr := (Expr.app e6727 e5)
private abbrev e6729 : Expr := (Expr.lam e6724 e6728)
private abbrev e6730 : Expr := (Expr.lam e1 e6729)
private abbrev e6764 : Expr := (Expr.app e6763 e6730)
private abbrev e6765 : Expr := (Expr.app e6764 e6611)
private abbrev e6766 : Expr := (Expr.lam e6581 e6765)
private abbrev e6767 : Expr := (Expr.lam e6575 e6766)
private abbrev e850 : Expr := (Expr.app e169 e7)
private abbrev e851 : Expr := (Expr.app e850 e5)
private abbrev e852 : Expr := (Expr.lam e799 e851)
private abbrev e853 : Expr := (Expr.lam e1 e852)
private abbrev e6746 : Expr := (Expr.app e6745 e853)
private abbrev e6747 : Expr := (Expr.app e6746 e5)
private abbrev e6748 : Expr := (Expr.lam e6717 e6747)
private abbrev e6749 : Expr := (Expr.app e6716 e6748)
private abbrev e6750 : Expr := (Expr.app e6749 e6730)
private abbrev e6751 : Expr := (Expr.app e6750 e6611)
private abbrev e6752 : Expr := (Expr.lam e6581 e6751)
private abbrev e6753 : Expr := (Expr.lam e6575 e6752)
private abbrev e6754 : Expr := (Expr.lam e6570 e6753)
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e848 : Expr := (Expr.lam e794 e170)
private abbrev e6719 : Expr := (Expr.app e6718 e848)
private abbrev e6720 : Expr := (Expr.app e6719 e853)
private abbrev e6721 : Expr := (Expr.app e6720 e5)
private abbrev e6722 : Expr := (Expr.lam e6717 e6721)
private abbrev e6723 : Expr := (Expr.app e6716 e6722)
private abbrev e6731 : Expr := (Expr.app e6723 e6730)
private abbrev e6738 : Expr := (Expr.app e6731 e6611)
private abbrev e6739 : Expr := (Expr.lam e6581 e6738)
private abbrev e6740 : Expr := (Expr.lam e6575 e6739)
private abbrev e6741 : Expr := (Expr.lam e6570 e6740)
private abbrev e6742 : Expr := (Expr.lam e6566 e6741)
private abbrev e6732 : Expr := (Expr.app e6731 e132)
private abbrev e6733 : Expr := (Expr.lam e6581 e6732)
private abbrev e6734 : Expr := (Expr.lam e6575 e6733)
private abbrev e6735 : Expr := (Expr.lam e6570 e6734)
private abbrev e6736 : Expr := (Expr.lam e6566 e6735)
private abbrev e6737 : Expr := (Expr.lam e6603 e6736)
private abbrev e830 : Expr := (Expr.app e246 e286)
private abbrev e6662 : Expr := (Expr.app e6661 e291)
private abbrev e6663 : Expr := (Expr.app e6662 e5)
private abbrev e6664 : Expr := (Expr.pi e830 e6663)
private abbrev e6665 : Expr := (Expr.lam e1 e6664)
private abbrev e6666 : Expr := (Expr.app e645 e6665)
private abbrev e6700 : Expr := (Expr.app e6666 e4522)
private abbrev e838 : Expr := (Expr.app e793 e169)
private abbrev e6673 : Expr := (Expr.app e6672 e286)
private abbrev e6674 : Expr := (Expr.app e6673 e848)
private abbrev e6675 : Expr := (Expr.app e6674 e853)
private abbrev e6676 : Expr := (Expr.app e6675 e5)
private abbrev e6677 : Expr := (Expr.lam e838 e6676)
private abbrev e6701 : Expr := (Expr.app e6700 e6677)
private abbrev e858 : Expr := (Expr.app e392 e286)
private abbrev e6685 : Expr := (Expr.app e6684 e291)
private abbrev e6686 : Expr := (Expr.app e6685 e871)
private abbrev e6687 : Expr := (Expr.app e6686 e877)
private abbrev e6688 : Expr := (Expr.app e6687 e5)
private abbrev e6689 : Expr := (Expr.lam e858 e6688)
private abbrev e6690 : Expr := (Expr.lam e1 e6689)
private abbrev e6702 : Expr := (Expr.app e6701 e6690)
private abbrev e6703 : Expr := (Expr.app e6702 e132)
private abbrev e6704 : Expr := (Expr.lam e6581 e6703)
private abbrev e6705 : Expr := (Expr.lam e6575 e6704)
private abbrev e6706 : Expr := (Expr.lam e6570 e6705)
private abbrev e6707 : Expr := (Expr.lam e6566 e6706)
private abbrev e6708 : Expr := (Expr.lam e6592 e6707)
private abbrev e6709 : Expr := (Expr.lam e1 e6708)
private abbrev e6667 : Expr := (Expr.app e6666 e286)
private abbrev e6678 : Expr := (Expr.app e6667 e6677)
private abbrev e6691 : Expr := (Expr.app e6678 e6690)
private abbrev e6692 : Expr := (Expr.app e6691 e132)
private abbrev e6693 : Expr := (Expr.lam e6581 e6692)
private abbrev e6694 : Expr := (Expr.lam e6575 e6693)
private abbrev e6695 : Expr := (Expr.lam e6570 e6694)
private abbrev e6696 : Expr := (Expr.lam e6566 e6695)
private abbrev e6697 : Expr := (Expr.lam e99 e6696)
private abbrev e6698 : Expr := (Expr.lam e1 e6697)
private abbrev e6699 : Expr := (Expr.lam e1 e6698)
private abbrev e831 : Expr := (Expr.app e298 e7)
private abbrev e832 : Expr := (Expr.app e831 e291)
private abbrev e833 : Expr := (Expr.app e832 e5)
private abbrev e834 : Expr := (Expr.pi e830 e833)
private abbrev e835 : Expr := (Expr.lam e1 e834)
private abbrev e836 : Expr := (Expr.app e645 e835)
private abbrev e837 : Expr := (Expr.app e836 e286)
private abbrev e840 : Expr := (Expr.bvar 10)
private abbrev e841 : Expr := (Expr.app e840 e612)
private abbrev e842 : Expr := (Expr.app e841 e7)
private abbrev e843 : Expr := (Expr.app e842 e5)
private abbrev e844 : Expr := (Expr.pi e839 e843)
private abbrev e845 : Expr := (Expr.lam e1 e844)
private abbrev e846 : Expr := (Expr.app e645 e845)
private abbrev e847 : Expr := (Expr.app e846 e286)
private abbrev e849 : Expr := (Expr.app e847 e848)
private abbrev e854 : Expr := (Expr.app e849 e853)
private abbrev e855 : Expr := (Expr.app e854 e5)
private abbrev e856 : Expr := (Expr.lam e838 e855)
private abbrev e857 : Expr := (Expr.app e837 e856)
private abbrev e860 : Expr := (Expr.bvar 11)
private abbrev e861 : Expr := (Expr.app e860 e253)
private abbrev e862 : Expr := (Expr.app e861 e7)
private abbrev e863 : Expr := (Expr.app e862 e5)
private abbrev e864 : Expr := (Expr.pi e859 e863)
private abbrev e865 : Expr := (Expr.lam e1 e864)
private abbrev e866 : Expr := (Expr.app e645 e865)
private abbrev e867 : Expr := (Expr.app e866 e291)
private abbrev e872 : Expr := (Expr.app e867 e871)
private abbrev e878 : Expr := (Expr.app e872 e877)
private abbrev e879 : Expr := (Expr.app e878 e5)
private abbrev e880 : Expr := (Expr.lam e858 e879)
private abbrev e881 : Expr := (Expr.lam e1 e880)
private abbrev e882 : Expr := (Expr.app e857 e881)
private abbrev e883 : Expr := (Expr.app e882 e132)
private abbrev e884 : Expr := (Expr.lam e818 e883)
private abbrev e885 : Expr := (Expr.lam e810 e884)
private abbrev e886 : Expr := (Expr.lam e804 e885)
private abbrev e887 : Expr := (Expr.lam e798 e886)
private abbrev e888 : Expr := (Expr.lam e99 e887)
private abbrev e889 : Expr := (Expr.lam e1 e888)
private abbrev e890 : Expr := (Expr.lam e1 e889)
private abbrev e891 : Expr := (Expr.lam e792 e890)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c8 : G.1.constType 2 0 e31 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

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

private theorem h661 (s : Reads G) : Core.Check G.1 G.2 e4523 e28 :=
  baseFull (.check_app e97 e4522 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2865 (s : Reads G) : Core.Check G.1 G.2 e5256 e28 :=
  baseFull (.check_app e97 e4352 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2867 (s : Reads G) : Core.Check G.1 G.2 e5281 e9 :=
  baseFull (.check_app e5256 e4522 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5123 (s : Reads G) : Core.Check G.1 G.2 e645 e6124 :=
  baseFull (.check_const 11 1 0 [Level.zero] e625 e6124 rfl s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h6506 (s : Reads G) : Core.Check G.1 G.2 e6561 e0 :=
  baseFull (.check_pi e5281 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6344] rfl e9 0 (by decide)) (h2867 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6507 (s : Reads G) : Core.Check G.1 G.2 e6560 e0 :=
  baseFull (.check_pi e1 e6559 e6561 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6559 0 (by decide)) (h1 s) (.inl rfl) (h6506 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6508 (s : Reads G) : Core.Check G.1 G.2 e792 e0 :=
  baseFull (.check_pi e1 e791 e6560 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e791 0 (by decide)) (h1 s) (.inl rfl) (h6507 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6604 (s : Reads G) : Core.Check G.1 G.2 e6602 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h6606 (s : Reads G) : Core.Check G.1 G.2 e6603 e9 :=
  baseFull (.check_app e4523 e6602 e28 e1 e9 e1 e9 (h661 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6620 (s : Reads G) : Core.Check G.1 G.2 e793 e28 :=
  baseFull (.check_app e97 e612 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6621 (s : Reads G) : Core.Check G.1 G.2 e794 e9 :=
  baseFull (.check_app e793 e612 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6626 (s : Reads G) : Core.Check G.1 G.2 e6562 e792 :=
  baseFull (.check_fvar 0 e792 ⟨by decide, by decide⟩)

private theorem h6636 (s : Reads G) : Core.Check G.1 G.2 e6563 e6620 :=
  baseFull (.check_app e6562 e612 e792 e1 e791 e1 e6620 (h6626 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6641 (s : Reads G) : Core.Check G.1 G.2 e6564 e6621 :=
  baseFull (.check_app e6563 e612 e6620 e1 e6619 e1 e6621 (h6636 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e6619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6642 (s : Reads G) : Core.Check G.1 G.2 e6617 e794 :=
  baseFull (.check_fvar 1 e794 ⟨by decide, by decide⟩)

private theorem h6644 (s : Reads G) : Core.Check G.1 G.2 e6618 e9 :=
  baseFull (.check_app e6564 e6617 e6621 e794 e9 e794 e9 (h6641 s) (.inl rfl) (h6642 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6617] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6645 (s : Reads G) : Core.Check G.1 G.2 e6566 e9 :=
  baseFull (.check_pi e794 e6565 e6618 e9 e9 1 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6617] rfl e6565 0 (by decide)) (h6621 s) (.inl rfl) (h6644 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6653 (s : Reads G) : Core.Check G.1 G.2 e6623 e9 :=
  baseFull (.check_app e793 e6099 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6662 (s : Reads G) : Core.Check G.1 G.2 e6624 e6629 :=
  baseFull (.check_app e6563 e6099 e6620 e1 e6619 e1 e6629 (h6636 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e6619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6663 (s : Reads G) : Core.Check G.1 G.2 e6627 e6623 :=
  baseFull (.check_fvar 2 e6623 ⟨by decide, by decide⟩)

private theorem h6665 (s : Reads G) : Core.Check G.1 G.2 e6628 e9 :=
  baseFull (.check_app e6624 e6627 e6629 e6623 e9 e6623 e9 (h6662 s) (.inl rfl) (h6663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6627] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6666 (s : Reads G) : Core.Check G.1 G.2 e6626 e9 :=
  baseFull (.check_pi e6623 e6625 e6628 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6627] rfl e6625 0 (by decide)) (h6653 s) (.inl rfl) (h6665 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6667 (s : Reads G) : Core.Check G.1 G.2 e6570 e9 :=
  baseFull (.check_pi e1 e6569 e6626 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6569 0 (by decide)) (h1 s) (.inl rfl) (h6666 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6679 (s : Reads G) : Core.Check G.1 G.2 e6631 e28 :=
  baseFull (.check_app e97 e6099 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6680 (s : Reads G) : Core.Check G.1 G.2 e6632 e9 :=
  baseFull (.check_app e6631 e612 e28 e1 e9 e1 e9 (h6679 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6694 (s : Reads G) : Core.Check G.1 G.2 e6633 e6641 :=
  baseFull (.check_app e6562 e6099 e792 e1 e791 e1 e6641 (h6626 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6698 (s : Reads G) : Core.Check G.1 G.2 e6634 e6642 :=
  baseFull (.check_app e6633 e612 e6641 e1 e6640 e1 e6642 (h6694 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e6640 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6699 (s : Reads G) : Core.Check G.1 G.2 e6637 e6632 :=
  baseFull (.check_fvar 2 e6632 ⟨by decide, by decide⟩)

private theorem h6701 (s : Reads G) : Core.Check G.1 G.2 e6638 e9 :=
  baseFull (.check_app e6634 e6637 e6642 e6632 e9 e6632 e9 (h6698 s) (.inl rfl) (h6699 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6637] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6702 (s : Reads G) : Core.Check G.1 G.2 e6636 e9 :=
  baseFull (.check_pi e6632 e6635 e6638 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6637] rfl e6635 0 (by decide)) (h6680 s) (.inl rfl) (h6701 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6703 (s : Reads G) : Core.Check G.1 G.2 e6575 e9 :=
  baseFull (.check_pi e1 e6574 e6636 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6574 0 (by decide)) (h1 s) (.inl rfl) (h6702 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6731 (s : Reads G) : Core.Check G.1 G.2 e6649 e1 :=
  baseFull (.check_app e32 e6602 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6733 (s : Reads G) : Core.Check G.1 G.2 e6650 e9 :=
  baseFull (.check_app e6631 e6649 e28 e1 e9 e1 e9 (h6679 s) (.inl rfl) (h6731 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6649] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6744 (s : Reads G) : Core.Check G.1 G.2 e6651 e6656 :=
  baseFull (.check_app e6633 e6649 e6641 e1 e6640 e1 e6656 (h6694 s) (.inl rfl) (h6731 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6649] rfl e6640 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6745 (s : Reads G) : Core.Check G.1 G.2 e6654 e6650 :=
  baseFull (.check_fvar 3 e6650 ⟨by decide, by decide⟩)

private theorem h6747 (s : Reads G) : Core.Check G.1 G.2 e6655 e9 :=
  baseFull (.check_app e6651 e6654 e6656 e6650 e9 e6650 e9 (h6744 s) (.inl rfl) (h6745 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6654] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6748 (s : Reads G) : Core.Check G.1 G.2 e6653 e9 :=
  baseFull (.check_pi e6650 e6652 e6655 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6654] rfl e6652 0 (by decide)) (h6733 s) (.inl rfl) (h6747 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6749 (s : Reads G) : Core.Check G.1 G.2 e6648 e9 :=
  baseFull (.check_pi e1 e6647 e6653 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e6647 0 (by decide)) (h1 s) (.inl rfl) (h6748 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6750 (s : Reads G) : Core.Check G.1 G.2 e6581 e9 :=
  baseFull (.check_pi e1 e6580 e6648 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6580 0 (by decide)) (h1 s) (.inl rfl) (h6749 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6755 (s : Reads G) : Core.Check G.1 G.2 e6593 e6659 :=
  baseFull (.check_app e6562 e4522 e792 e1 e791 e1 e6659 (h6626 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6758 (s : Reads G) : Core.Check G.1 G.2 e6604 e6660 :=
  baseFull (.check_app e6593 e6602 e6659 e1 e6658 e1 e6660 (h6755 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e6658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6759 (s : Reads G) : Core.Check G.1 G.2 e6611 e6603 :=
  baseFull (.check_fvar 3 e6603 ⟨by decide, by decide⟩)

private theorem h6761 (s : Reads G) : Core.Check G.1 G.2 e6612 e9 :=
  baseFull (.check_app e6604 e6611 e6660 e6603 e9 e6603 e9 (h6758 s) (.inl rfl) (h6759 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6611] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6762 (s : Reads G) : Core.Check G.1 G.2 e6613 e9 :=
  baseFull (.check_pi e6581 e6612 e6612 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6657] rfl e6612 0 (by decide)) (h6750 s) (.inl rfl) (h6761 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6763 (s : Reads G) : Core.Check G.1 G.2 e6614 e9 :=
  baseFull (.check_pi e6575 e6613 e6613 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6643] rfl e6613 0 (by decide)) (h6703 s) (.inl rfl) (h6762 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6764 (s : Reads G) : Core.Check G.1 G.2 e6615 e9 :=
  baseFull (.check_pi e6570 e6614 e6614 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6630] rfl e6614 0 (by decide)) (h6667 s) (.inl rfl) (h6763 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6765 (s : Reads G) : Core.Check G.1 G.2 e6616 e9 :=
  baseFull (.check_pi e6566 e6615 e6615 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6622] rfl e6615 0 (by decide)) (h6645 s) (.inl rfl) (h6764 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6766 (s : Reads G) : Core.Check G.1 G.2 e6610 e9 :=
  baseFull (.check_pi e6603 e6609 e6616 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6611] rfl e6609 0 (by decide)) (h6606 s) (.inl rfl) (h6765 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6767 (s : Reads G) : Core.Check G.1 G.2 e6601 e9 :=
  baseFull (.check_pi e1 e6600 e6610 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6602] rfl e6600 0 (by decide)) (h1 s) (.inl rfl) (h6766 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6768 (s : Reads G) : Core.Check G.1 G.2 e6591 e9 :=
  baseFull (.check_pi e1 e6590 e6601 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6590 0 (by decide)) (h1 s) (.inl rfl) (h6767 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6769 (s : Reads G) : Core.Check G.1 G.2 e829 e9 :=
  baseFull (.check_pi e792 e828 e6591 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6562] rfl e828 0 (by decide)) (h6508 s) (.inl rfl) (h6768 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7014 (s : Reads G) : Core.Check G.1 G.2 e6792 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h7016 (s : Reads G) : Core.Check G.1 G.2 e6793 e28 :=
  baseFull (.check_app e97 e6792 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7017 (s : Reads G) : Core.Check G.1 G.2 e6794 e9 :=
  baseFull (.check_app e6793 e6602 e28 e1 e9 e1 e9 (h7016 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7029 (s : Reads G) : Core.Check G.1 G.2 e6795 e6803 :=
  baseFull (.check_app e6562 e6792 e792 e1 e791 e1 e6803 (h6626 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7033 (s : Reads G) : Core.Check G.1 G.2 e6796 e6804 :=
  baseFull (.check_app e6795 e6602 e6803 e1 e6802 e1 e6804 (h7029 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e6802 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7034 (s : Reads G) : Core.Check G.1 G.2 e6799 e6794 :=
  baseFull (.check_fvar 4 e6794 ⟨by decide, by decide⟩)

private theorem h7036 (s : Reads G) : Core.Check G.1 G.2 e6800 e9 :=
  baseFull (.check_app e6796 e6799 e6804 e6794 e9 e6794 e9 (h7033 s) (.inl rfl) (h7034 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6799] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7037 (s : Reads G) : Core.Check G.1 G.2 e6798 e9 :=
  baseFull (.check_pi e6794 e6797 e6800 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6799] rfl e6797 0 (by decide)) (h7017 s) (.inl rfl) (h7036 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7039 (s : Reads G) : Core.Check G.1 G.2 e6714 e28 :=
  baseFull (.check_lam e1 e6713 e6798 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6792] rfl e6713 0 (by decide)) (h1 s) (.inl rfl) (h7037 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7055 (s : Reads G) : Core.Check G.1 G.2 e6715 e6811 :=
  baseFull (.check_app e645 e6714 e6124 e28 e624 e28 e6811 (h5123 s) (.inl rfl) (h7039 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6714] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7062 (s : Reads G) : Core.Check G.1 G.2 e6716 e6814 :=
  baseFull (.check_app e6715 e4522 e6811 e1 e6810 e1 e6814 (h7055 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6810 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7063 (s : Reads G) : Core.Check G.1 G.2 e6717 e9 :=
  baseFull (.check_app e793 e6602 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7072 (s : Reads G) : Core.Check G.1 G.2 e6817 e9 :=
  baseFull (.check_app e793 e4522 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7078 (s : Reads G) : Core.Check G.1 G.2 e6818 e6823 :=
  baseFull (.check_app e6563 e4522 e6620 e1 e6619 e1 e6823 (h6636 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7079 (s : Reads G) : Core.Check G.1 G.2 e6821 e6817 :=
  baseFull (.check_fvar 2 e6817 ⟨by decide, by decide⟩)

private theorem h7081 (s : Reads G) : Core.Check G.1 G.2 e6822 e9 :=
  baseFull (.check_app e6818 e6821 e6823 e6817 e9 e6817 e9 (h7078 s) (.inl rfl) (h7079 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6821] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7082 (s : Reads G) : Core.Check G.1 G.2 e6820 e9 :=
  baseFull (.check_pi e6817 e6819 e6822 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6821] rfl e6819 0 (by decide)) (h7072 s) (.inl rfl) (h7081 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7083 (s : Reads G) : Core.Check G.1 G.2 e6671 e28 :=
  baseFull (.check_lam e1 e6670 e6820 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6670 0 (by decide)) (h1 s) (.inl rfl) (h7082 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7099 (s : Reads G) : Core.Check G.1 G.2 e6672 e6830 :=
  baseFull (.check_app e645 e6671 e6124 e28 e624 e28 e6830 (h5123 s) (.inl rfl) (h7083 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6671] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7107 (s : Reads G) : Core.Check G.1 G.2 e6718 e6833 :=
  baseFull (.check_app e6672 e6602 e6830 e1 e6829 e1 e6833 (h7099 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e6829 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7112 (s : Reads G) : Core.Check G.1 G.2 e6622 e6566 :=
  baseFull (.check_fvar 4 e6566 ⟨by decide, by decide⟩)

private theorem h7113 (s : Reads G) : Core.Check G.1 G.2 e6834 e794 :=
  baseFull (.check_fvar 5 e794 ⟨by decide, by decide⟩)

private theorem h7116 (s : Reads G) : Core.Check G.1 G.2 e6835 e6836 :=
  baseFull (.check_app e6622 e6834 e6566 e794 e6565 e794 e6836 (h7112 s) (.inl rfl) (h7113 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6834] rfl e6565 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7120 (s : Reads G) : Core.Check G.1 G.2 e6744 e6566 :=
  baseFull (.check_lam e794 e6743 e6835 e6836 e6565 e9 5 Level.zero (by decide) (by exact plugCorrect [e6834] rfl e6743 0 (by decide)) (h6621 s) (.inl rfl) (h7116 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7125 (s : Reads G) : Core.Red G.1 G.2 e6824 e6566 :=
  baseFull (.red_beta e1 e6670 e612 e6566 (by exact plugCorrect [e612] rfl e6670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7128 (s : Reads G) : Core.DefEq G.1 G.2 e6824 e6566 true :=
  baseFull (.defeq_red e6824 e6566 e6566 true true false (h7125 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6566 [] (Spine.spine_head e6566 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7129 (s : Reads G) : Core.DefEq G.1 G.2 e6566 e6824 true :=
  baseFull (.defeq_symm e6566 e6824 true true (h7128 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7131 (s : Reads G) : Core.Check G.1 G.2 e6745 e6832 :=
  baseFull (.check_app e6718 e6744 e6833 e6824 e6832 e6566 e6832 (h7107 s) (.inl rfl) (h7120 s) (fun _ => h7129 s) (by exact plugCorrect [e6744] rfl e6832 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7144 (s : Reads G) : Core.Check G.1 G.2 e6837 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h7146 (s : Reads G) : Core.Check G.1 G.2 e6838 e1 :=
  baseFull (.check_app e32 e6837 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7148 (s : Reads G) : Core.Check G.1 G.2 e6839 e9 :=
  baseFull (.check_app e793 e6838 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h7146 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6838] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7153 (s : Reads G) : Core.Check G.1 G.2 e6755 e6570 :=
  baseFull (.check_fvar 5 e6570 ⟨by decide, by decide⟩)

private theorem h7160 (s : Reads G) : Core.Check G.1 G.2 e6840 e6847 :=
  baseFull (.check_app e6755 e6837 e6570 e1 e6569 e1 e6847 (h7153 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e6569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7161 (s : Reads G) : Core.Check G.1 G.2 e6843 e6839 :=
  baseFull (.check_fvar 7 e6839 ⟨by decide, by decide⟩)

private theorem h7164 (s : Reads G) : Core.Check G.1 G.2 e6844 e6848 :=
  baseFull (.check_app e6840 e6843 e6847 e6839 e6846 e6839 e6848 (h7160 s) (.inl rfl) (h7161 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6843] rfl e6846 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7168 (s : Reads G) : Core.Check G.1 G.2 e6842 e6847 :=
  baseFull (.check_lam e6839 e6841 e6844 e6848 e6846 e9 7 Level.zero (by decide) (by exact plugCorrect [e6843] rfl e6841 0 (by decide)) (h7148 s) (.inl rfl) (h7164 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7182 (s : Reads G) : Core.Check G.1 G.2 e6759 e6570 :=
  baseFull (.check_lam e1 e6758 e6842 e6847 e6569 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6837] rfl e6758 0 (by decide)) (h1 s) (.inl rfl) (h7168 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7189 (s : Reads G) : Core.Red G.1 G.2 e6849 e6626 :=
  baseFull (.red_beta e1 e6670 e6099 e6626 (by exact plugCorrect [e6099] rfl e6670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7192 (s : Reads G) : Core.DefEq G.1 G.2 e6849 e6626 true :=
  baseFull (.defeq_red e6849 e6626 e6626 true true false (h7189 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6626 [] (Spine.spine_head e6626 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7193 (s : Reads G) : Core.DefEq G.1 G.2 e6626 e6849 true :=
  baseFull (.defeq_symm e6626 e6849 true true (h7192 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7194 (s : Reads G) : Core.DefEq G.1 G.2 e6570 e6826 true :=
  baseFull (.defeq_pi e1 e1 e6569 e6825 e6626 e6849 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e6569 0 (by decide)) (by exact plugCorrect [e4522] rfl e6825 0 (by decide)) (fun _ => h7193 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7196 (s : Reads G) : Core.Check G.1 G.2 e6760 e6831 :=
  baseFull (.check_app e6745 e6759 e6832 e6826 e6831 e6570 e6831 (h7131 s) (.inl rfl) (h7182 s) (fun _ => h7194 s) (by exact plugCorrect [e6759] rfl e6831 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7203 (s : Reads G) : Core.Red G.1 G.2 e6831 e6852 :=
  baseFull (.red_beta e1 e6670 e6602 e6852 (by exact plugCorrect [e6602] rfl e6670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7204 (s : Reads G) : Core.Check G.1 G.2 e6815 e6717 :=
  baseFull (.check_fvar 6 e6717 ⟨by decide, by decide⟩)

private theorem h7207 (s : Reads G) : Core.Check G.1 G.2 e6816 e6853 :=
  baseFull (.check_app e6760 e6815 e6831 e6717 e6851 e6717 e6853 (h7196 s) (.inr (h7203 s)) (h7204 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6815] rfl e6851 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7211 (s : Reads G) : Core.Check G.1 G.2 e6762 e6852 :=
  baseFull (.check_lam e6717 e6761 e6816 e6853 e6851 e9 6 Level.zero (by decide) (by exact plugCorrect [e6815] rfl e6761 0 (by decide)) (h7063 s) (.inl rfl) (h7207 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7222 (s : Reads G) : Core.Red G.1 G.2 e6805 e6852 :=
  baseFull (.red_beta e1 e6713 e612 e6852 (by exact plugCorrect [e612] rfl e6713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7225 (s : Reads G) : Core.DefEq G.1 G.2 e6805 e6852 true :=
  baseFull (.defeq_red e6805 e6852 e6852 true true false (h7222 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6852 [] (Spine.spine_head e6852 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7226 (s : Reads G) : Core.DefEq G.1 G.2 e6852 e6805 true :=
  baseFull (.defeq_symm e6852 e6805 true true (h7225 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7228 (s : Reads G) : Core.Check G.1 G.2 e6763 e6813 :=
  baseFull (.check_app e6716 e6762 e6814 e6805 e6813 e6852 e6813 (h7062 s) (.inl rfl) (h7211 s) (fun _ => h7226 s) (by exact plugCorrect [e6762] rfl e6813 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7284 (s : Reads G) : Core.Check G.1 G.2 e6854 e1 :=
  baseFull (.check_fvar 8 e1 ⟨by decide, by decide⟩)

private theorem h7286 (s : Reads G) : Core.Check G.1 G.2 e6855 e1 :=
  baseFull (.check_app e32 e6854 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h7284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6854] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7288 (s : Reads G) : Core.Check G.1 G.2 e6856 e28 :=
  baseFull (.check_app e97 e6855 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h7286 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6855] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7289 (s : Reads G) : Core.Check G.1 G.2 e6857 e9 :=
  baseFull (.check_app e6856 e6602 e28 e1 e9 e1 e9 (h7288 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7304 (s : Reads G) : Core.Check G.1 G.2 e6882 e1 :=
  baseFull (.check_fvar 9 e1 ⟨by decide, by decide⟩)

private theorem h7306 (s : Reads G) : Core.Check G.1 G.2 e6883 e9 :=
  baseFull (.check_app e6856 e6882 e28 e1 e9 e1 e9 (h7288 s) (.inl rfl) (h7304 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6882] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7321 (s : Reads G) : Core.Check G.1 G.2 e6859 e6890 :=
  baseFull (.check_app e6562 e6855 e792 e1 e791 e1 e6890 (h6626 s) (.inl rfl) (h7286 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6855] rfl e791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7324 (s : Reads G) : Core.Check G.1 G.2 e6884 e6891 :=
  baseFull (.check_app e6859 e6882 e6890 e1 e6889 e1 e6891 (h7321 s) (.inl rfl) (h7304 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6882] rfl e6889 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7325 (s : Reads G) : Core.Check G.1 G.2 e6887 e6883 :=
  baseFull (.check_fvar 10 e6883 ⟨by decide, by decide⟩)

private theorem h7327 (s : Reads G) : Core.Check G.1 G.2 e6888 e9 :=
  baseFull (.check_app e6884 e6887 e6891 e6883 e9 e6883 e9 (h7324 s) (.inl rfl) (h7325 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6887] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7328 (s : Reads G) : Core.Check G.1 G.2 e6886 e9 :=
  baseFull (.check_pi e6883 e6885 e6888 e9 e9 10 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6887] rfl e6885 0 (by decide)) (h7306 s) (.inl rfl) (h7327 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h7330 (s : Reads G) : Core.Check G.1 G.2 e6863 e28 :=
  baseFull (.check_lam e1 e6862 e6886 e9 e9 e0 9 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6882] rfl e6862 0 (by decide)) (h1 s) (.inl rfl) (h7328 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7346 (s : Reads G) : Core.Check G.1 G.2 e6864 e6898 :=
  baseFull (.check_app e645 e6863 e6124 e28 e624 e28 e6898 (h5123 s) (.inl rfl) (h7330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6863] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7353 (s : Reads G) : Core.Check G.1 G.2 e6865 e6901 :=
  baseFull (.check_app e6864 e6602 e6898 e1 e6897 e1 e6901 (h7346 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e6897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7354 (s : Reads G) : Core.Check G.1 G.2 e6866 e9 :=
  baseFull (.check_app e6856 e612 e28 e1 e9 e1 e9 (h7288 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7359 (s : Reads G) : Core.Check G.1 G.2 e6768 e6575 :=
  baseFull (.check_fvar 6 e6575 ⟨by decide, by decide⟩)

private theorem h7367 (s : Reads G) : Core.Check G.1 G.2 e6867 e6906 :=
  baseFull (.check_app e6768 e6854 e6575 e1 e6574 e1 e6906 (h7359 s) (.inl rfl) (h7284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6854] rfl e6574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7368 (s : Reads G) : Core.Check G.1 G.2 e6902 e6866 :=
  baseFull (.check_fvar 9 e6866 ⟨by decide, by decide⟩)

private theorem h7371 (s : Reads G) : Core.Check G.1 G.2 e6903 e6907 :=
  baseFull (.check_app e6867 e6902 e6906 e6866 e6905 e6866 e6907 (h7367 s) (.inl rfl) (h7368 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6902] rfl e6905 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7375 (s : Reads G) : Core.Check G.1 G.2 e6869 e6906 :=
  baseFull (.check_lam e6866 e6868 e6903 e6907 e6905 e9 9 Level.zero (by decide) (by exact plugCorrect [e6902] rfl e6868 0 (by decide)) (h7354 s) (.inl rfl) (h7371 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7382 (s : Reads G) : Core.Red G.1 G.2 e6892 e6906 :=
  baseFull (.red_beta e1 e6862 e612 e6906 (by exact plugCorrect [e612] rfl e6862 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7385 (s : Reads G) : Core.DefEq G.1 G.2 e6892 e6906 true :=
  baseFull (.defeq_red e6892 e6906 e6906 true true false (h7382 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6906 [] (Spine.spine_head e6906 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7386 (s : Reads G) : Core.DefEq G.1 G.2 e6906 e6892 true :=
  baseFull (.defeq_symm e6906 e6892 true true (h7385 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7388 (s : Reads G) : Core.Check G.1 G.2 e6870 e6900 :=
  baseFull (.check_app e6865 e6869 e6901 e6892 e6900 e6906 e6900 (h7353 s) (.inl rfl) (h7375 s) (fun _ => h7386 s) (by exact plugCorrect [e6869] rfl e6900 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7397 (s : Reads G) : Core.Check G.1 G.2 e6908 e1 :=
  baseFull (.check_app e32 e6882 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h7304 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6882] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7399 (s : Reads G) : Core.Check G.1 G.2 e6909 e9 :=
  baseFull (.check_app e6856 e6908 e28 e1 e9 e1 e9 (h7288 s) (.inl rfl) (h7397 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6908] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7404 (s : Reads G) : Core.Check G.1 G.2 e6780 e6581 :=
  baseFull (.check_fvar 7 e6581 ⟨by decide, by decide⟩)

private theorem h7414 (s : Reads G) : Core.Check G.1 G.2 e6872 e6918 :=
  baseFull (.check_app e6780 e6854 e6581 e1 e6580 e1 e6918 (h7404 s) (.inl rfl) (h7284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6854] rfl e6580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7420 (s : Reads G) : Core.Check G.1 G.2 e6910 e6921 :=
  baseFull (.check_app e6872 e6882 e6918 e1 e6917 e1 e6921 (h7414 s) (.inl rfl) (h7304 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6882] rfl e6917 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7421 (s : Reads G) : Core.Check G.1 G.2 e6913 e6909 :=
  baseFull (.check_fvar 10 e6909 ⟨by decide, by decide⟩)

private theorem h7424 (s : Reads G) : Core.Check G.1 G.2 e6914 e6922 :=
  baseFull (.check_app e6910 e6913 e6921 e6909 e6920 e6909 e6922 (h7420 s) (.inl rfl) (h7421 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6913] rfl e6920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7428 (s : Reads G) : Core.Check G.1 G.2 e6912 e6921 :=
  baseFull (.check_lam e6909 e6911 e6914 e6922 e6920 e9 10 Level.zero (by decide) (by exact plugCorrect [e6913] rfl e6911 0 (by decide)) (h7399 s) (.inl rfl) (h7424 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7442 (s : Reads G) : Core.Check G.1 G.2 e6876 e6918 :=
  baseFull (.check_lam e1 e6875 e6912 e6921 e6917 e0 9 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6882] rfl e6875 0 (by decide)) (h1 s) (.inl rfl) (h7428 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7455 (s : Reads G) : Core.Red G.1 G.2 e6923 e6921 :=
  baseFull (.red_beta e1 e6862 e6908 e6921 (by exact plugCorrect [e6908] rfl e6862 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7458 (s : Reads G) : Core.DefEq G.1 G.2 e6923 e6921 true :=
  baseFull (.defeq_red e6923 e6921 e6921 true true false (h7455 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6921 [] (Spine.spine_head e6921 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7459 (s : Reads G) : Core.DefEq G.1 G.2 e6921 e6923 true :=
  baseFull (.defeq_symm e6921 e6923 true true (h7458 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7460 (s : Reads G) : Core.DefEq G.1 G.2 e6918 e6894 true :=
  baseFull (.defeq_pi e1 e1 e6917 e6893 e6921 e6923 9 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6882] rfl e6917 0 (by decide)) (by exact plugCorrect [e6882] rfl e6893 0 (by decide)) (fun _ => h7459 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7462 (s : Reads G) : Core.Check G.1 G.2 e6877 e6899 :=
  baseFull (.check_app e6870 e6876 e6900 e6894 e6899 e6918 e6899 (h7388 s) (.inl rfl) (h7442 s) (fun _ => h7460 s) (by exact plugCorrect [e6876] rfl e6899 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7469 (s : Reads G) : Core.Red G.1 G.2 e6899 e6926 :=
  baseFull (.red_beta e1 e6862 e6602 e6926 (by exact plugCorrect [e6602] rfl e6862 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7470 (s : Reads G) : Core.Check G.1 G.2 e6880 e6857 :=
  baseFull (.check_fvar 9 e6857 ⟨by decide, by decide⟩)

private theorem h7473 (s : Reads G) : Core.Check G.1 G.2 e6881 e6927 :=
  baseFull (.check_app e6877 e6880 e6899 e6857 e6925 e6857 e6927 (h7462 s) (.inr (h7469 s)) (h7470 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6880] rfl e6925 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7477 (s : Reads G) : Core.Check G.1 G.2 e6879 e6926 :=
  baseFull (.check_lam e6857 e6878 e6881 e6927 e6925 e9 9 Level.zero (by decide) (by exact plugCorrect [e6880] rfl e6878 0 (by decide)) (h7289 s) (.inl rfl) (h7473 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7495 (s : Reads G) : Core.Check G.1 G.2 e6789 e6931 :=
  baseFull (.check_lam e1 e6788 e6879 e6926 e6930 e0 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6854] rfl e6788 0 (by decide)) (h1 s) (.inl rfl) (h7477 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7522 (s : Reads G) : Core.Red G.1 G.2 e6939 e6938 :=
  baseFull (.red_beta e1 e6713 e6932 e6938 (by exact plugCorrect [e6932] rfl e6713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7525 (s : Reads G) : Core.DefEq G.1 G.2 e6939 e6938 true :=
  baseFull (.defeq_red e6939 e6938 e6938 true true false (h7522 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6938 [] (Spine.spine_head e6938 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7526 (s : Reads G) : Core.DefEq G.1 G.2 e6938 e6939 true :=
  baseFull (.defeq_symm e6938 e6939 true true (h7525 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7527 (s : Reads G) : Core.DefEq G.1 G.2 e6931 e6807 true :=
  baseFull (.defeq_pi e1 e1 e6930 e6806 e6938 e6939 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6792] rfl e6930 0 (by decide)) (by exact plugCorrect [e6792] rfl e6806 0 (by decide)) (fun _ => h7526 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7529 (s : Reads G) : Core.Check G.1 G.2 e6790 e6812 :=
  baseFull (.check_app e6763 e6789 e6813 e6807 e6812 e6931 e6812 (h7228 s) (.inl rfl) (h7495 s) (fun _ => h7527 s) (by exact plugCorrect [e6789] rfl e6812 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7537 (s : Reads G) : Core.Red G.1 G.2 e6812 e6941 :=
  baseFull (.red_beta e1 e6713 e4522 e6941 (by exact plugCorrect [e4522] rfl e6713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7541 (s : Reads G) : Core.Check G.1 G.2 e6791 e6612 :=
  baseFull (.check_app e6790 e6611 e6812 e6603 e6940 e6603 e6612 (h7529 s) (.inr (h7537 s)) (h6759 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6611] rfl e6940 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7543 (s : Reads G) : Core.Check G.1 G.2 e6779 e6613 :=
  baseFull (.check_lam e6581 e6778 e6791 e6612 e6612 e9 7 Level.zero (by decide) (by exact plugCorrect [e6780] rfl e6778 0 (by decide)) (h6750 s) (.inl rfl) (h7541 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7545 (s : Reads G) : Core.Check G.1 G.2 e6767 e6614 :=
  baseFull (.check_lam e6575 e6766 e6779 e6613 e6613 e9 6 Level.zero (by decide) (by exact plugCorrect [e6768] rfl e6766 0 (by decide)) (h6703 s) (.inl rfl) (h7543 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7547 (s : Reads G) : Core.Check G.1 G.2 e6754 e6615 :=
  baseFull (.check_lam e6570 e6753 e6767 e6614 e6614 e9 5 Level.zero (by decide) (by exact plugCorrect [e6755] rfl e6753 0 (by decide)) (h6667 s) (.inl rfl) (h7545 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7549 (s : Reads G) : Core.Check G.1 G.2 e6742 e6616 :=
  baseFull (.check_lam e6566 e6741 e6754 e6615 e6615 e9 4 Level.zero (by decide) (by exact plugCorrect [e6622] rfl e6741 0 (by decide)) (h6645 s) (.inl rfl) (h7547 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7561 (s : Reads G) : Core.Check G.1 G.2 e6737 e6610 :=
  baseFull (.check_lam e6603 e6736 e6742 e6616 e6609 e9 3 Level.zero (by decide) (by exact plugCorrect [e6611] rfl e6736 0 (by decide)) (h6606 s) (.inl rfl) (h7549 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7579 (s : Reads G) : Core.Check G.1 G.2 e6709 e6601 :=
  baseFull (.check_lam e1 e6708 e6737 e6610 e6600 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6602] rfl e6708 0 (by decide)) (h1 s) (.inl rfl) (h7561 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7600 (s : Reads G) : Core.Check G.1 G.2 e6699 e6591 :=
  baseFull (.check_lam e1 e6698 e6709 e6601 e6590 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6698 0 (by decide)) (h1 s) (.inl rfl) (h7579 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7660 (s : Reads G) : Core.Check G.1 G.2 e891 e829 :=
  baseFull (.check_lam e792 e890 e6699 e6591 e828 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6562] rfl e890 0 (by decide)) (h6508 s) (.inl rfl) (h7600 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e829
def declValue : Expr := e891
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "eq_or_lt_of_le") "match_1_3"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h6769 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h7660 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1126).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1126)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatEq_or_lt_of_leMatch_1_3
