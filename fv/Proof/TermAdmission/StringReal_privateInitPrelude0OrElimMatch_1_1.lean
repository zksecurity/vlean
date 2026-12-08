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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0OrElimMatch_1_1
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
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e470 : Expr := (Expr.pi e469 e9)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e471 : Expr := (Expr.app e467 e8)
private abbrev e472 : Expr := (Expr.app e471 e7)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e476 : Expr := (Expr.const 338 [])
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e477 : Expr := (Expr.app e476 e132)
private abbrev e478 : Expr := (Expr.app e477 e127)
private abbrev e479 : Expr := (Expr.app e478 e5)
private abbrev e480 : Expr := (Expr.app e8 e479)
private abbrev e481 : Expr := (Expr.pi e127 e480)
private abbrev e485 : Expr := (Expr.const 339 [])
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e486 : Expr := (Expr.app e485 e169)
private abbrev e487 : Expr := (Expr.app e486 e132)
private abbrev e488 : Expr := (Expr.app e487 e5)
private abbrev e489 : Expr := (Expr.app e127 e488)
private abbrev e490 : Expr := (Expr.pi e127 e489)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e491 : Expr := (Expr.pi e490 e147)
private abbrev e492 : Expr := (Expr.pi e481 e491)
private abbrev e493 : Expr := (Expr.pi e472 e492)
private abbrev e494 : Expr := (Expr.pi e470 e493)
private abbrev e495 : Expr := (Expr.pi e9 e494)
private abbrev e496 : Expr := (Expr.pi e9 e495)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e473 : Expr := (Expr.pi e7 e472)
private abbrev e474 : Expr := (Expr.pi e9 e473)
private abbrev e475 : Expr := (Expr.pi e9 e474)
private abbrev e482 : Expr := (Expr.pi e5 e472)
private abbrev e483 : Expr := (Expr.pi e9 e482)
private abbrev e484 : Expr := (Expr.pi e9 e483)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e4413 : Expr := (Expr.fvar 0 e9)
private abbrev e5679 : Expr := (Expr.app e467 e4413)
private abbrev e5698 : Expr := (Expr.fvar 1 e9)
private abbrev e5699 : Expr := (Expr.app e5679 e5698)
private abbrev e5700 : Expr := (Expr.pi e5699 e9)
private abbrev e5713 : Expr := (Expr.fvar 2 e5699)
private abbrev e5714 : Expr := (Expr.fvar 2 e5700)
private abbrev e5682 : Expr := (Expr.app e5679 e7)
private abbrev e5730 : Expr := (Expr.pi e4413 e5682)
private abbrev e5731 : Expr := (Expr.pi e9 e5730)
private abbrev e5683 : Expr := (Expr.app e476 e4413)
private abbrev e5732 : Expr := (Expr.pi e4413 e5699)
private abbrev e5701 : Expr := (Expr.app e5683 e5698)
private abbrev e5727 : Expr := (Expr.fvar 3 e4413)
private abbrev e5728 : Expr := (Expr.app e5701 e5727)
private abbrev e5729 : Expr := (Expr.app e5714 e5728)
private abbrev e5702 : Expr := (Expr.app e5701 e5)
private abbrev e5715 : Expr := (Expr.app e5714 e5702)
private abbrev e5716 : Expr := (Expr.pi e4413 e5715)
private abbrev e5737 : Expr := (Expr.pi e5 e5682)
private abbrev e5738 : Expr := (Expr.pi e9 e5737)
private abbrev e5688 : Expr := (Expr.app e485 e4413)
private abbrev e5739 : Expr := (Expr.pi e5698 e5699)
private abbrev e5705 : Expr := (Expr.app e5688 e5698)
private abbrev e5734 : Expr := (Expr.fvar 3 e5698)
private abbrev e5735 : Expr := (Expr.app e5705 e5734)
private abbrev e5736 : Expr := (Expr.app e5714 e5735)
private abbrev e5706 : Expr := (Expr.app e5705 e5)
private abbrev e5717 : Expr := (Expr.app e5714 e5706)
private abbrev e5718 : Expr := (Expr.pi e5698 e5717)
private abbrev e5723 : Expr := (Expr.fvar 3 e5699)
private abbrev e5724 : Expr := (Expr.app e5714 e5723)
private abbrev e5725 : Expr := (Expr.pi e5718 e5724)
private abbrev e5740 : Expr := (Expr.fvar 4 e5718)
private abbrev e5726 : Expr := (Expr.pi e5716 e5725)
private abbrev e5733 : Expr := (Expr.fvar 4 e5716)
private abbrev e5719 : Expr := (Expr.app e5714 e8)
private abbrev e5720 : Expr := (Expr.pi e5718 e5719)
private abbrev e5721 : Expr := (Expr.pi e5716 e5720)
private abbrev e5722 : Expr := (Expr.pi e5699 e5721)
private abbrev e5703 : Expr := (Expr.app e8 e5702)
private abbrev e5704 : Expr := (Expr.pi e4413 e5703)
private abbrev e5707 : Expr := (Expr.app e127 e5706)
private abbrev e5708 : Expr := (Expr.pi e5698 e5707)
private abbrev e5709 : Expr := (Expr.pi e5708 e147)
private abbrev e5710 : Expr := (Expr.pi e5704 e5709)
private abbrev e5711 : Expr := (Expr.pi e5699 e5710)
private abbrev e5712 : Expr := (Expr.pi e5700 e5711)
private abbrev e5680 : Expr := (Expr.app e5679 e5)
private abbrev e5681 : Expr := (Expr.pi e5680 e9)
private abbrev e5684 : Expr := (Expr.app e5683 e127)
private abbrev e5685 : Expr := (Expr.app e5684 e5)
private abbrev e5686 : Expr := (Expr.app e8 e5685)
private abbrev e5687 : Expr := (Expr.pi e4413 e5686)
private abbrev e5689 : Expr := (Expr.app e5688 e132)
private abbrev e5690 : Expr := (Expr.app e5689 e5)
private abbrev e5691 : Expr := (Expr.app e127 e5690)
private abbrev e5692 : Expr := (Expr.pi e127 e5691)
private abbrev e5693 : Expr := (Expr.pi e5692 e147)
private abbrev e5694 : Expr := (Expr.pi e5687 e5693)
private abbrev e5695 : Expr := (Expr.pi e5682 e5694)
private abbrev e5696 : Expr := (Expr.pi e5681 e5695)
private abbrev e5697 : Expr := (Expr.pi e9 e5696)
private abbrev e5810 : Expr := (Expr.fvar 5 e4413)
private abbrev e5812 : Expr := (Expr.app e5701 e5810)
private abbrev e5813 : Expr := (Expr.app e5714 e5812)
private abbrev e5811 : Expr := (Expr.app e5733 e5810)
private abbrev e5773 : Expr := (Expr.app e5733 e5)
private abbrev e5774 : Expr := (Expr.lam e4413 e5773)
private abbrev e5779 : Expr := (Expr.fvar 5 e5718)
private abbrev e5814 : Expr := (Expr.fvar 6 e5698)
private abbrev e5816 : Expr := (Expr.app e5705 e5814)
private abbrev e5817 : Expr := (Expr.app e5714 e5816)
private abbrev e5815 : Expr := (Expr.app e5779 e5814)
private abbrev e5780 : Expr := (Expr.app e5779 e5)
private abbrev e5781 : Expr := (Expr.lam e5698 e5780)
private abbrev e531 : Expr := (Expr.const 1115 [])
private abbrev e5818 : Expr := (Expr.app e531 e4413)
private abbrev e5831 : Expr := (Expr.app e5818 e5698)
private abbrev e5806 : Expr := (Expr.app e5714 e5)
private abbrev e5841 : Expr := (Expr.lam e5699 e5806)
private abbrev e5858 : Expr := (Expr.app e5841 e5702)
private abbrev e5859 : Expr := (Expr.pi e4413 e5858)
private abbrev e5860 : Expr := (Expr.app e5841 e5706)
private abbrev e5861 : Expr := (Expr.pi e5698 e5860)
private abbrev e5862 : Expr := (Expr.app e5841 e8)
private abbrev e5863 : Expr := (Expr.pi e5861 e5862)
private abbrev e5864 : Expr := (Expr.pi e5859 e5863)
private abbrev e5865 : Expr := (Expr.pi e5699 e5864)
private abbrev e5842 : Expr := (Expr.app e5831 e5841)
private abbrev e5866 : Expr := (Expr.app e5841 e5723)
private abbrev e5867 : Expr := (Expr.pi e5861 e5866)
private abbrev e5868 : Expr := (Expr.pi e5859 e5867)
private abbrev e5849 : Expr := (Expr.app e5842 e5723)
private abbrev e5869 : Expr := (Expr.app e5841 e5728)
private abbrev e5854 : Expr := (Expr.app e5849 e5774)
private abbrev e5870 : Expr := (Expr.app e5841 e5735)
private abbrev e5857 : Expr := (Expr.app e5854 e5781)
private abbrev e5871 : Expr := (Expr.pi e5718 e5866)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e5756 : Expr := (Expr.lam e5698 e521)
private abbrev e5855 : Expr := (Expr.app e5854 e5756)
private abbrev e5856 : Expr := (Expr.lam e5718 e5855)
private abbrev e5872 : Expr := (Expr.pi e5716 e5871)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e5744 : Expr := (Expr.lam e4413 e228)
private abbrev e5850 : Expr := (Expr.app e5849 e5744)
private abbrev e5851 : Expr := (Expr.app e5850 e5756)
private abbrev e5852 : Expr := (Expr.lam e5718 e5851)
private abbrev e5853 : Expr := (Expr.lam e5716 e5852)
private abbrev e5873 : Expr := (Expr.pi e5718 e5862)
private abbrev e5874 : Expr := (Expr.pi e5716 e5873)
private abbrev e5875 : Expr := (Expr.pi e5699 e5874)
private abbrev e5843 : Expr := (Expr.app e5842 e8)
private abbrev e5844 : Expr := (Expr.app e5843 e5744)
private abbrev e5845 : Expr := (Expr.app e5844 e5756)
private abbrev e5846 : Expr := (Expr.lam e5718 e5845)
private abbrev e5847 : Expr := (Expr.lam e5716 e5846)
private abbrev e5848 : Expr := (Expr.lam e5699 e5847)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e5832 : Expr := (Expr.lam e5699 e281)
private abbrev e5876 : Expr := (Expr.app e5832 e8)
private abbrev e5877 : Expr := (Expr.pi e5708 e5876)
private abbrev e5878 : Expr := (Expr.pi e5704 e5877)
private abbrev e5879 : Expr := (Expr.pi e5699 e5878)
private abbrev e5880 : Expr := (Expr.pi e5700 e5879)
private abbrev e5833 : Expr := (Expr.app e5831 e5832)
private abbrev e5834 : Expr := (Expr.app e5833 e8)
private abbrev e5835 : Expr := (Expr.app e5834 e5744)
private abbrev e5836 : Expr := (Expr.app e5835 e5756)
private abbrev e5837 : Expr := (Expr.lam e5708 e5836)
private abbrev e5838 : Expr := (Expr.lam e5704 e5837)
private abbrev e5839 : Expr := (Expr.lam e5699 e5838)
private abbrev e5840 : Expr := (Expr.lam e5700 e5839)
private abbrev e5820 : Expr := (Expr.app e5679 e132)
private abbrev e5821 : Expr := (Expr.lam e5820 e281)
private abbrev e5881 : Expr := (Expr.app e5821 e8)
private abbrev e5882 : Expr := (Expr.pi e5692 e5881)
private abbrev e5883 : Expr := (Expr.pi e5687 e5882)
private abbrev e5884 : Expr := (Expr.pi e5682 e5883)
private abbrev e5885 : Expr := (Expr.pi e5681 e5884)
private abbrev e5886 : Expr := (Expr.pi e9 e5885)
private abbrev e5819 : Expr := (Expr.app e5818 e132)
private abbrev e5822 : Expr := (Expr.app e5819 e5821)
private abbrev e5823 : Expr := (Expr.app e5822 e8)
private abbrev e5824 : Expr := (Expr.app e5823 e5744)
private abbrev e522 : Expr := (Expr.lam e132 e521)
private abbrev e5825 : Expr := (Expr.app e5824 e522)
private abbrev e5826 : Expr := (Expr.lam e5692 e5825)
private abbrev e5827 : Expr := (Expr.lam e5687 e5826)
private abbrev e5828 : Expr := (Expr.lam e5682 e5827)
private abbrev e5829 : Expr := (Expr.lam e5681 e5828)
private abbrev e5830 : Expr := (Expr.lam e9 e5829)
private abbrev e534 : Expr := (Expr.app e467 e169)
private abbrev e535 : Expr := (Expr.app e534 e132)
private abbrev e536 : Expr := (Expr.lam e535 e281)
private abbrev e5887 : Expr := (Expr.app e536 e8)
private abbrev e5888 : Expr := (Expr.pi e490 e5887)
private abbrev e5889 : Expr := (Expr.pi e481 e5888)
private abbrev e5890 : Expr := (Expr.pi e472 e5889)
private abbrev e5891 : Expr := (Expr.pi e470 e5890)
private abbrev e5892 : Expr := (Expr.pi e9 e5891)
private abbrev e5893 : Expr := (Expr.pi e9 e5892)
private abbrev e532 : Expr := (Expr.app e531 e169)
private abbrev e533 : Expr := (Expr.app e532 e132)
private abbrev e537 : Expr := (Expr.app e533 e536)
private abbrev e538 : Expr := (Expr.app e537 e8)
private abbrev e519 : Expr := (Expr.lam e169 e228)
private abbrev e539 : Expr := (Expr.app e538 e519)
private abbrev e540 : Expr := (Expr.app e539 e522)
private abbrev e541 : Expr := (Expr.lam e490 e540)
private abbrev e542 : Expr := (Expr.lam e481 e541)
private abbrev e543 : Expr := (Expr.lam e472 e542)
private abbrev e544 : Expr := (Expr.lam e470 e543)
private abbrev e545 : Expr := (Expr.lam e9 e544)
private abbrev e546 : Expr := (Expr.lam e9 e545)

structure Reads (G : Context) : Prop where
  c38 : G.1.constType 1115 0 e496 0
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h252 (s : Reads G) : Core.Check G.1 G.2 e4413 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h3973 (s : Reads G) : Core.Check G.1 G.2 e5679 e123 :=
  baseFull (.check_app e467 e4413 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3974 (s : Reads G) : Core.Check G.1 G.2 e5698 e9 :=
  baseFull (.check_fvar 1 e9 ⟨by decide, by decide⟩)

private theorem h3976 (s : Reads G) : Core.Check G.1 G.2 e5699 e9 :=
  baseFull (.check_app e5679 e5698 e123 e9 e9 e9 e9 (h3973 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3978 (s : Reads G) : Core.Check G.1 G.2 e5700 e0 :=
  baseFull (.check_pi e5699 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5713] rfl e9 0 (by decide)) (h3976 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4010 (s : Reads G) : Core.Check G.1 G.2 e5714 e5700 :=
  baseFull (.check_fvar 2 e5700 ⟨by decide, by decide⟩)

private theorem h4012 (s : Reads G) : Core.Check G.1 G.2 e476 e475 :=
  baseFull (.check_const 338 0 0 [] e475 e475 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h4015 (s : Reads G) : Core.Check G.1 G.2 e5683 e5731 :=
  baseFull (.check_app e476 e4413 e475 e9 e474 e9 e5731 (h4012 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4018 (s : Reads G) : Core.Check G.1 G.2 e5701 e5732 :=
  baseFull (.check_app e5683 e5698 e5731 e9 e5730 e9 e5732 (h4015 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e5730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4019 (s : Reads G) : Core.Check G.1 G.2 e5727 e4413 :=
  baseFull (.check_fvar 3 e4413 ⟨by decide, by decide⟩)

private theorem h4021 (s : Reads G) : Core.Check G.1 G.2 e5728 e5699 :=
  baseFull (.check_app e5701 e5727 e5732 e4413 e5699 e4413 e5699 (h4018 s) (.inl rfl) (h4019 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5727] rfl e5699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4023 (s : Reads G) : Core.Check G.1 G.2 e5729 e9 :=
  baseFull (.check_app e5714 e5728 e5700 e5699 e9 e5699 e9 (h4010 s) (.inl rfl) (h4021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5728] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4024 (s : Reads G) : Core.Check G.1 G.2 e5716 e9 :=
  baseFull (.check_pi e4413 e5715 e5729 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5727] rfl e5715 0 (by decide)) (h252 s) (.inl rfl) (h4023 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4033 (s : Reads G) : Core.Check G.1 G.2 e485 e484 :=
  baseFull (.check_const 339 0 0 [] e484 e484 rfl s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h4036 (s : Reads G) : Core.Check G.1 G.2 e5688 e5738 :=
  baseFull (.check_app e485 e4413 e484 e9 e483 e9 e5738 (h4033 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4038 (s : Reads G) : Core.Check G.1 G.2 e5705 e5739 :=
  baseFull (.check_app e5688 e5698 e5738 e9 e5737 e9 e5739 (h4036 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e5737 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4039 (s : Reads G) : Core.Check G.1 G.2 e5734 e5698 :=
  baseFull (.check_fvar 3 e5698 ⟨by decide, by decide⟩)

private theorem h4041 (s : Reads G) : Core.Check G.1 G.2 e5735 e5699 :=
  baseFull (.check_app e5705 e5734 e5739 e5698 e5699 e5698 e5699 (h4038 s) (.inl rfl) (h4039 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5734] rfl e5699 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4043 (s : Reads G) : Core.Check G.1 G.2 e5736 e9 :=
  baseFull (.check_app e5714 e5735 e5700 e5699 e9 e5699 e9 (h4010 s) (.inl rfl) (h4041 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5735] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4044 (s : Reads G) : Core.Check G.1 G.2 e5718 e9 :=
  baseFull (.check_pi e5698 e5717 e5736 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5734] rfl e5717 0 (by decide)) (h3974 s) (.inl rfl) (h4043 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4046 (s : Reads G) : Core.Check G.1 G.2 e5723 e5699 :=
  baseFull (.check_fvar 3 e5699 ⟨by decide, by decide⟩)

private theorem h4048 (s : Reads G) : Core.Check G.1 G.2 e5724 e9 :=
  baseFull (.check_app e5714 e5723 e5700 e5699 e9 e5699 e9 (h4010 s) (.inl rfl) (h4046 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5723] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4049 (s : Reads G) : Core.Check G.1 G.2 e5725 e9 :=
  baseFull (.check_pi e5718 e5724 e5724 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5740] rfl e5724 0 (by decide)) (h4044 s) (.inl rfl) (h4048 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4050 (s : Reads G) : Core.Check G.1 G.2 e5726 e9 :=
  baseFull (.check_pi e5716 e5725 e5725 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5733] rfl e5725 0 (by decide)) (h4024 s) (.inl rfl) (h4049 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4051 (s : Reads G) : Core.Check G.1 G.2 e5722 e9 :=
  baseFull (.check_pi e5699 e5721 e5726 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5721 0 (by decide)) (h3976 s) (.inl rfl) (h4050 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4052 (s : Reads G) : Core.Check G.1 G.2 e5712 e9 :=
  baseFull (.check_pi e5700 e5711 e5722 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5714] rfl e5711 0 (by decide)) (h3978 s) (.inl rfl) (h4051 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4053 (s : Reads G) : Core.Check G.1 G.2 e5697 e9 :=
  baseFull (.check_pi e9 e5696 e5712 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5698] rfl e5696 0 (by decide)) (h221 s) (.inl rfl) (h4052 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4054 (s : Reads G) : Core.Check G.1 G.2 e496 e9 :=
  baseFull (.check_pi e9 e495 e5697 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4413] rfl e495 0 (by decide)) (h221 s) (.inl rfl) (h4053 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4189 (s : Reads G) : Core.Check G.1 G.2 e5733 e5716 :=
  baseFull (.check_fvar 4 e5716 ⟨by decide, by decide⟩)

private theorem h4190 (s : Reads G) : Core.Check G.1 G.2 e5810 e4413 :=
  baseFull (.check_fvar 5 e4413 ⟨by decide, by decide⟩)

private theorem h4195 (s : Reads G) : Core.Check G.1 G.2 e5811 e5813 :=
  baseFull (.check_app e5733 e5810 e5716 e4413 e5715 e4413 e5813 (h4189 s) (.inl rfl) (h4190 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5810] rfl e5715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4201 (s : Reads G) : Core.Check G.1 G.2 e5774 e5716 :=
  baseFull (.check_lam e4413 e5773 e5811 e5813 e5715 e9 5 Level.zero (by decide) (by exact plugCorrect [e5810] rfl e5773 0 (by decide)) (h252 s) (.inl rfl) (h4195 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4208 (s : Reads G) : Core.Check G.1 G.2 e5779 e5718 :=
  baseFull (.check_fvar 5 e5718 ⟨by decide, by decide⟩)

private theorem h4209 (s : Reads G) : Core.Check G.1 G.2 e5814 e5698 :=
  baseFull (.check_fvar 6 e5698 ⟨by decide, by decide⟩)

private theorem h4214 (s : Reads G) : Core.Check G.1 G.2 e5815 e5817 :=
  baseFull (.check_app e5779 e5814 e5718 e5698 e5717 e5698 e5817 (h4208 s) (.inl rfl) (h4209 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5814] rfl e5717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4220 (s : Reads G) : Core.Check G.1 G.2 e5781 e5718 :=
  baseFull (.check_lam e5698 e5780 e5815 e5817 e5717 e9 6 Level.zero (by decide) (by exact plugCorrect [e5814] rfl e5780 0 (by decide)) (h3974 s) (.inl rfl) (h4214 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4383 (s : Reads G) : Core.Check G.1 G.2 e531 e496 :=
  baseFull (.check_const 1115 0 0 [] e496 e496 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h4384 (s : Reads G) : Core.Check G.1 G.2 e5818 e5697 :=
  baseFull (.check_app e531 e4413 e496 e9 e495 e9 e5697 (h4383 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4385 (s : Reads G) : Core.Check G.1 G.2 e5831 e5712 :=
  baseFull (.check_app e5818 e5698 e5697 e9 e5696 e9 e5712 (h4384 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e5696 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4387 (s : Reads G) : Core.Check G.1 G.2 e5841 e5700 :=
  baseFull (.check_lam e5699 e5806 e5724 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5806 0 (by decide)) (h3976 s) (.inl rfl) (h4048 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4405 (s : Reads G) : Core.Check G.1 G.2 e5842 e5865 :=
  baseFull (.check_app e5831 e5841 e5712 e5700 e5711 e5700 e5865 (h4385 s) (.inl rfl) (h4387 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5841] rfl e5711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4412 (s : Reads G) : Core.Check G.1 G.2 e5849 e5868 :=
  baseFull (.check_app e5842 e5723 e5865 e5699 e5864 e5699 e5868 (h4405 s) (.inl rfl) (h4046 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5723] rfl e5864 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4419 (s : Reads G) : Core.Red G.1 G.2 e5869 e5729 :=
  baseFull (.red_beta e5699 e5806 e5728 e5729 (by exact plugCorrect [e5728] rfl e5806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4423 (s : Reads G) : Core.DefEq G.1 G.2 e5869 e5729 true :=
  baseFull (.defeq_red e5869 e5729 e5729 true true false (h4419 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5714 [e5728] (Spine.spine_app _ e5728 _ [] (Spine.spine_head e5714 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4424 (s : Reads G) : Core.DefEq G.1 G.2 e5729 e5869 true :=
  baseFull (.defeq_symm e5729 e5869 true true (h4423 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4425 (s : Reads G) : Core.DefEq G.1 G.2 e5716 e5859 true :=
  baseFull (.defeq_pi e4413 e4413 e5715 e5858 e5729 e5869 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5727] rfl e5715 0 (by decide)) (by exact plugCorrect [e5727] rfl e5858 0 (by decide)) (fun _ => h4424 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4427 (s : Reads G) : Core.Check G.1 G.2 e5854 e5867 :=
  baseFull (.check_app e5849 e5774 e5868 e5859 e5867 e5716 e5867 (h4412 s) (.inl rfl) (h4201 s) (fun _ => h4425 s) (by exact plugCorrect [e5774] rfl e5867 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4434 (s : Reads G) : Core.Red G.1 G.2 e5870 e5736 :=
  baseFull (.red_beta e5699 e5806 e5735 e5736 (by exact plugCorrect [e5735] rfl e5806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4437 (s : Reads G) : Core.DefEq G.1 G.2 e5870 e5736 true :=
  baseFull (.defeq_red e5870 e5736 e5736 true true false (h4434 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5714 [e5735] (Spine.spine_app _ e5735 _ [] (Spine.spine_head e5714 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4438 (s : Reads G) : Core.DefEq G.1 G.2 e5736 e5870 true :=
  baseFull (.defeq_symm e5736 e5870 true true (h4437 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4439 (s : Reads G) : Core.DefEq G.1 G.2 e5718 e5861 true :=
  baseFull (.defeq_pi e5698 e5698 e5717 e5860 e5736 e5870 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5734] rfl e5717 0 (by decide)) (by exact plugCorrect [e5734] rfl e5860 0 (by decide)) (fun _ => h4438 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4441 (s : Reads G) : Core.Check G.1 G.2 e5857 e5866 :=
  baseFull (.check_app e5854 e5781 e5867 e5861 e5866 e5718 e5866 (h4427 s) (.inl rfl) (h4220 s) (fun _ => h4439 s) (by exact plugCorrect [e5781] rfl e5866 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4443 (s : Reads G) : Core.Check G.1 G.2 e5856 e5871 :=
  baseFull (.check_lam e5718 e5855 e5857 e5866 e5866 e9 5 Level.zero (by decide) (by exact plugCorrect [e5779] rfl e5855 0 (by decide)) (h4044 s) (.inl rfl) (h4441 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4445 (s : Reads G) : Core.Check G.1 G.2 e5853 e5872 :=
  baseFull (.check_lam e5716 e5852 e5856 e5871 e5871 e9 4 Level.zero (by decide) (by exact plugCorrect [e5733] rfl e5852 0 (by decide)) (h4024 s) (.inl rfl) (h4443 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4450 (s : Reads G) : Core.Check G.1 G.2 e5848 e5875 :=
  baseFull (.check_lam e5699 e5847 e5853 e5872 e5874 e9 3 Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5847 0 (by decide)) (h3976 s) (.inl rfl) (h4445 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4460 (s : Reads G) : Core.Check G.1 G.2 e5840 e5880 :=
  baseFull (.check_lam e5700 e5839 e5848 e5875 e5879 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5714] rfl e5839 0 (by decide)) (h3978 s) (.inl rfl) (h4450 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4471 (s : Reads G) : Core.Check G.1 G.2 e5830 e5886 :=
  baseFull (.check_lam e9 e5829 e5840 e5880 e5885 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5698] rfl e5829 0 (by decide)) (h221 s) (.inl rfl) (h4460 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4484 (s : Reads G) : Core.Check G.1 G.2 e546 e5893 :=
  baseFull (.check_lam e9 e545 e5830 e5886 e5892 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e545 0 (by decide)) (h221 s) (.inl rfl) (h4471 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4504 (s : Reads G) : Core.Red G.1 G.2 e5866 e5724 :=
  baseFull (.red_beta e5699 e5806 e5723 e5724 (by exact plugCorrect [e5723] rfl e5806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4507 (s : Reads G) : Core.DefEq G.1 G.2 e5866 e5724 true :=
  baseFull (.defeq_red e5866 e5724 e5724 true true false (h4504 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5714 [e5723] (Spine.spine_app _ e5723 _ [] (Spine.spine_head e5714 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4508 (s : Reads G) : Core.DefEq G.1 G.2 e5871 e5725 true :=
  baseFull (.defeq_pi e5718 e5718 e5866 e5724 e5866 e5724 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5740] rfl e5866 0 (by decide)) (by exact plugCorrect [e5740] rfl e5724 0 (by decide)) (fun _ => h4507 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4509 (s : Reads G) : Core.DefEq G.1 G.2 e5872 e5726 true :=
  baseFull (.defeq_pi e5716 e5716 e5871 e5725 e5871 e5725 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5733] rfl e5871 0 (by decide)) (by exact plugCorrect [e5733] rfl e5725 0 (by decide)) (fun _ => h4508 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4510 (s : Reads G) : Core.DefEq G.1 G.2 e5875 e5722 true :=
  baseFull (.defeq_pi e5699 e5699 e5874 e5721 e5872 e5726 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5723] rfl e5874 0 (by decide)) (by exact plugCorrect [e5723] rfl e5721 0 (by decide)) (fun _ => h4509 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4511 (s : Reads G) : Core.DefEq G.1 G.2 e5880 e5712 true :=
  baseFull (.defeq_pi e5700 e5700 e5879 e5711 e5875 e5722 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5714] rfl e5879 0 (by decide)) (by exact plugCorrect [e5714] rfl e5711 0 (by decide)) (fun _ => h4510 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4512 (s : Reads G) : Core.DefEq G.1 G.2 e5886 e5697 true :=
  baseFull (.defeq_pi e9 e9 e5885 e5696 e5880 e5712 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5698] rfl e5885 0 (by decide)) (by exact plugCorrect [e5698] rfl e5696 0 (by decide)) (fun _ => h4511 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h4513 (s : Reads G) : Core.DefEq G.1 G.2 e5893 e496 true :=
  baseFull (.defeq_pi e9 e9 e5892 e495 e5886 e5697 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4413] rfl e5892 0 (by decide)) (by exact plugCorrect [e4413] rfl e495 0 (by decide)) (fun _ => h4512 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e496
def declValue : Expr := e546
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Or") "elim") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h4054 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h4484 s,.inr (relax (h4513 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 1115 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "casesOn")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1118).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1118)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0OrElimMatch_1_1
