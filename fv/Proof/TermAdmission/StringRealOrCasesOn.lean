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

namespace VLean.TermAdmission.StringRealOrCasesOn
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
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e471 : Expr := (Expr.app e467 e8)
private abbrev e472 : Expr := (Expr.app e471 e7)
private abbrev e473 : Expr := (Expr.pi e7 e472)
private abbrev e474 : Expr := (Expr.pi e9 e473)
private abbrev e475 : Expr := (Expr.pi e9 e474)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e482 : Expr := (Expr.pi e5 e472)
private abbrev e483 : Expr := (Expr.pi e9 e482)
private abbrev e484 : Expr := (Expr.pi e9 e483)
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e470 : Expr := (Expr.pi e469 e9)
private abbrev e476 : Expr := (Expr.const 338 [])
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e497 : Expr := (Expr.app e476 e127)
private abbrev e498 : Expr := (Expr.app e497 e8)
private abbrev e499 : Expr := (Expr.app e498 e5)
private abbrev e500 : Expr := (Expr.app e7 e499)
private abbrev e501 : Expr := (Expr.pi e8 e500)
private abbrev e485 : Expr := (Expr.const 339 [])
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e502 : Expr := (Expr.app e485 e132)
private abbrev e503 : Expr := (Expr.app e502 e127)
private abbrev e504 : Expr := (Expr.app e503 e5)
private abbrev e505 : Expr := (Expr.app e8 e504)
private abbrev e506 : Expr := (Expr.pi e8 e505)
private abbrev e507 : Expr := (Expr.app e467 e132)
private abbrev e508 : Expr := (Expr.app e507 e127)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e509 : Expr := (Expr.pi e508 e154)
private abbrev e510 : Expr := (Expr.pi e506 e509)
private abbrev e511 : Expr := (Expr.pi e501 e510)
private abbrev e512 : Expr := (Expr.pi e470 e511)
private abbrev e513 : Expr := (Expr.pi e9 e512)
private abbrev e514 : Expr := (Expr.pi e9 e513)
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
private abbrev e147 : Expr := (Expr.app e127 e8)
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
private abbrev e477 : Expr := (Expr.app e476 e132)
private abbrev e478 : Expr := (Expr.app e477 e127)
private abbrev e479 : Expr := (Expr.app e478 e5)
private abbrev e480 : Expr := (Expr.app e8 e479)
private abbrev e481 : Expr := (Expr.pi e127 e480)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e486 : Expr := (Expr.app e485 e169)
private abbrev e487 : Expr := (Expr.app e486 e132)
private abbrev e488 : Expr := (Expr.app e487 e5)
private abbrev e489 : Expr := (Expr.app e127 e488)
private abbrev e490 : Expr := (Expr.pi e127 e489)
private abbrev e491 : Expr := (Expr.pi e490 e147)
private abbrev e492 : Expr := (Expr.pi e481 e491)
private abbrev e493 : Expr := (Expr.pi e472 e492)
private abbrev e494 : Expr := (Expr.pi e470 e493)
private abbrev e495 : Expr := (Expr.pi e9 e494)
private abbrev e496 : Expr := (Expr.pi e9 e495)
private abbrev e515 : Expr := (Expr.const 340 [])
private abbrev e5784 : Expr := (Expr.app e5683 e8)
private abbrev e5785 : Expr := (Expr.app e5784 e5)
private abbrev e5786 : Expr := (Expr.app e7 e5785)
private abbrev e5787 : Expr := (Expr.pi e4413 e5786)
private abbrev e5788 : Expr := (Expr.app e5688 e127)
private abbrev e5789 : Expr := (Expr.app e5788 e5)
private abbrev e5790 : Expr := (Expr.app e8 e5789)
private abbrev e5791 : Expr := (Expr.pi e8 e5790)
private abbrev e5792 : Expr := (Expr.app e5679 e127)
private abbrev e5793 : Expr := (Expr.pi e5792 e154)
private abbrev e5794 : Expr := (Expr.pi e5791 e5793)
private abbrev e5795 : Expr := (Expr.pi e5787 e5794)
private abbrev e5796 : Expr := (Expr.pi e5681 e5795)
private abbrev e5797 : Expr := (Expr.pi e9 e5796)
private abbrev e5741 : Expr := (Expr.app e515 e4413)
private abbrev e5798 : Expr := (Expr.app e7 e5702)
private abbrev e5799 : Expr := (Expr.pi e4413 e5798)
private abbrev e5800 : Expr := (Expr.app e8 e5706)
private abbrev e5801 : Expr := (Expr.pi e5698 e5800)
private abbrev e5802 : Expr := (Expr.pi e5699 e154)
private abbrev e5803 : Expr := (Expr.pi e5801 e5802)
private abbrev e5804 : Expr := (Expr.pi e5799 e5803)
private abbrev e5805 : Expr := (Expr.pi e5700 e5804)
private abbrev e5753 : Expr := (Expr.app e5741 e5698)
private abbrev e5806 : Expr := (Expr.app e5714 e5)
private abbrev e5807 : Expr := (Expr.pi e5699 e5806)
private abbrev e5808 : Expr := (Expr.pi e5718 e5807)
private abbrev e5809 : Expr := (Expr.pi e5716 e5808)
private abbrev e5763 : Expr := (Expr.app e5753 e5714)
private abbrev e5810 : Expr := (Expr.fvar 5 e4413)
private abbrev e5812 : Expr := (Expr.app e5701 e5810)
private abbrev e5813 : Expr := (Expr.app e5714 e5812)
private abbrev e5811 : Expr := (Expr.app e5733 e5810)
private abbrev e5773 : Expr := (Expr.app e5733 e5)
private abbrev e5774 : Expr := (Expr.lam e4413 e5773)
private abbrev e5775 : Expr := (Expr.app e5763 e5774)
private abbrev e5779 : Expr := (Expr.fvar 5 e5718)
private abbrev e5814 : Expr := (Expr.fvar 6 e5698)
private abbrev e5816 : Expr := (Expr.app e5705 e5814)
private abbrev e5817 : Expr := (Expr.app e5714 e5816)
private abbrev e5815 : Expr := (Expr.app e5779 e5814)
private abbrev e5780 : Expr := (Expr.app e5779 e5)
private abbrev e5781 : Expr := (Expr.lam e5698 e5780)
private abbrev e5782 : Expr := (Expr.app e5775 e5781)
private abbrev e5783 : Expr := (Expr.app e5782 e5723)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e5756 : Expr := (Expr.lam e5698 e521)
private abbrev e5776 : Expr := (Expr.app e5775 e5756)
private abbrev e5777 : Expr := (Expr.app e5776 e5723)
private abbrev e5778 : Expr := (Expr.lam e5718 e5777)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e5744 : Expr := (Expr.lam e4413 e228)
private abbrev e5764 : Expr := (Expr.app e5763 e5744)
private abbrev e5765 : Expr := (Expr.app e5764 e5756)
private abbrev e5770 : Expr := (Expr.app e5765 e5723)
private abbrev e5771 : Expr := (Expr.lam e5718 e5770)
private abbrev e5772 : Expr := (Expr.lam e5716 e5771)
private abbrev e5766 : Expr := (Expr.app e5765 e8)
private abbrev e5767 : Expr := (Expr.lam e5718 e5766)
private abbrev e5768 : Expr := (Expr.lam e5716 e5767)
private abbrev e5769 : Expr := (Expr.lam e5699 e5768)
private abbrev e5754 : Expr := (Expr.app e5753 e127)
private abbrev e5755 : Expr := (Expr.app e5754 e5744)
private abbrev e5757 : Expr := (Expr.app e5755 e5756)
private abbrev e5758 : Expr := (Expr.app e5757 e8)
private abbrev e5759 : Expr := (Expr.lam e5708 e5758)
private abbrev e5760 : Expr := (Expr.lam e5704 e5759)
private abbrev e5761 : Expr := (Expr.lam e5699 e5760)
private abbrev e5762 : Expr := (Expr.lam e5700 e5761)
private abbrev e5742 : Expr := (Expr.app e5741 e132)
private abbrev e5743 : Expr := (Expr.app e5742 e127)
private abbrev e5745 : Expr := (Expr.app e5743 e5744)
private abbrev e522 : Expr := (Expr.lam e132 e521)
private abbrev e5746 : Expr := (Expr.app e5745 e522)
private abbrev e5747 : Expr := (Expr.app e5746 e8)
private abbrev e5748 : Expr := (Expr.lam e5692 e5747)
private abbrev e5749 : Expr := (Expr.lam e5687 e5748)
private abbrev e5750 : Expr := (Expr.lam e5682 e5749)
private abbrev e5751 : Expr := (Expr.lam e5681 e5750)
private abbrev e5752 : Expr := (Expr.lam e9 e5751)
private abbrev e516 : Expr := (Expr.app e515 e169)
private abbrev e517 : Expr := (Expr.app e516 e132)
private abbrev e518 : Expr := (Expr.app e517 e127)
private abbrev e519 : Expr := (Expr.lam e169 e228)
private abbrev e520 : Expr := (Expr.app e518 e519)
private abbrev e523 : Expr := (Expr.app e520 e522)
private abbrev e524 : Expr := (Expr.app e523 e8)
private abbrev e525 : Expr := (Expr.lam e490 e524)
private abbrev e526 : Expr := (Expr.lam e481 e525)
private abbrev e527 : Expr := (Expr.lam e472 e526)
private abbrev e528 : Expr := (Expr.lam e470 e527)
private abbrev e529 : Expr := (Expr.lam e9 e528)
private abbrev e530 : Expr := (Expr.lam e9 e529)

structure Reads (G : Context) : Prop where
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0
  c42 : G.1.constType 340 0 e514 0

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

private theorem h4124 (s : Reads G) : Core.Check G.1 G.2 e515 e514 :=
  baseFull (.check_const 340 0 0 [] e514 e514 rfl s.c42 (by lv) ⟨by decide, by decide⟩)

private theorem h4146 (s : Reads G) : Core.Check G.1 G.2 e5741 e5797 :=
  baseFull (.check_app e515 e4413 e514 e9 e513 e9 e5797 (h4124 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e513 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4168 (s : Reads G) : Core.Check G.1 G.2 e5753 e5805 :=
  baseFull (.check_app e5741 e5698 e5797 e9 e5796 e9 e5805 (h4146 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e5796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4184 (s : Reads G) : Core.Check G.1 G.2 e5763 e5809 :=
  baseFull (.check_app e5753 e5714 e5805 e5700 e5804 e5700 e5809 (h4168 s) (.inl rfl) (h4010 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5714] rfl e5804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4189 (s : Reads G) : Core.Check G.1 G.2 e5733 e5716 :=
  baseFull (.check_fvar 4 e5716 ⟨by decide, by decide⟩)

private theorem h4190 (s : Reads G) : Core.Check G.1 G.2 e5810 e4413 :=
  baseFull (.check_fvar 5 e4413 ⟨by decide, by decide⟩)

private theorem h4195 (s : Reads G) : Core.Check G.1 G.2 e5811 e5813 :=
  baseFull (.check_app e5733 e5810 e5716 e4413 e5715 e4413 e5813 (h4189 s) (.inl rfl) (h4190 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5810] rfl e5715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4201 (s : Reads G) : Core.Check G.1 G.2 e5774 e5716 :=
  baseFull (.check_lam e4413 e5773 e5811 e5813 e5715 e9 5 Level.zero (by decide) (by exact plugCorrect [e5810] rfl e5773 0 (by decide)) (h252 s) (.inl rfl) (h4195 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4203 (s : Reads G) : Core.Check G.1 G.2 e5775 e5808 :=
  baseFull (.check_app e5763 e5774 e5809 e5716 e5808 e5716 e5808 (h4184 s) (.inl rfl) (h4201 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5774] rfl e5808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4208 (s : Reads G) : Core.Check G.1 G.2 e5779 e5718 :=
  baseFull (.check_fvar 5 e5718 ⟨by decide, by decide⟩)

private theorem h4209 (s : Reads G) : Core.Check G.1 G.2 e5814 e5698 :=
  baseFull (.check_fvar 6 e5698 ⟨by decide, by decide⟩)

private theorem h4214 (s : Reads G) : Core.Check G.1 G.2 e5815 e5817 :=
  baseFull (.check_app e5779 e5814 e5718 e5698 e5717 e5698 e5817 (h4208 s) (.inl rfl) (h4209 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5814] rfl e5717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4220 (s : Reads G) : Core.Check G.1 G.2 e5781 e5718 :=
  baseFull (.check_lam e5698 e5780 e5815 e5817 e5717 e9 6 Level.zero (by decide) (by exact plugCorrect [e5814] rfl e5780 0 (by decide)) (h3974 s) (.inl rfl) (h4214 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4222 (s : Reads G) : Core.Check G.1 G.2 e5782 e5807 :=
  baseFull (.check_app e5775 e5781 e5808 e5718 e5807 e5718 e5807 (h4203 s) (.inl rfl) (h4220 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5781] rfl e5807 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4226 (s : Reads G) : Core.Check G.1 G.2 e5783 e5724 :=
  baseFull (.check_app e5782 e5723 e5807 e5699 e5806 e5699 e5724 (h4222 s) (.inl rfl) (h4046 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5723] rfl e5806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4228 (s : Reads G) : Core.Check G.1 G.2 e5778 e5725 :=
  baseFull (.check_lam e5718 e5777 e5783 e5724 e5724 e9 5 Level.zero (by decide) (by exact plugCorrect [e5779] rfl e5777 0 (by decide)) (h4044 s) (.inl rfl) (h4226 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4230 (s : Reads G) : Core.Check G.1 G.2 e5772 e5726 :=
  baseFull (.check_lam e5716 e5771 e5778 e5725 e5725 e9 4 Level.zero (by decide) (by exact plugCorrect [e5733] rfl e5771 0 (by decide)) (h4024 s) (.inl rfl) (h4228 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4238 (s : Reads G) : Core.Check G.1 G.2 e5769 e5722 :=
  baseFull (.check_lam e5699 e5768 e5772 e5726 e5721 e9 3 Level.zero (by decide) (by exact plugCorrect [e5723] rfl e5768 0 (by decide)) (h3976 s) (.inl rfl) (h4230 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4255 (s : Reads G) : Core.Check G.1 G.2 e5762 e5712 :=
  baseFull (.check_lam e5700 e5761 e5769 e5722 e5711 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5714] rfl e5761 0 (by decide)) (h3978 s) (.inl rfl) (h4238 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4286 (s : Reads G) : Core.Check G.1 G.2 e5752 e5697 :=
  baseFull (.check_lam e9 e5751 e5762 e5712 e5696 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5698] rfl e5751 0 (by decide)) (h221 s) (.inl rfl) (h4255 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4322 (s : Reads G) : Core.Check G.1 G.2 e530 e496 :=
  baseFull (.check_lam e9 e529 e5752 e5697 e495 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e529 0 (by decide)) (h221 s) (.inl rfl) (h4286 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e496
def declValue : Expr := e530
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "casesOn"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h4054 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h4322 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | 340 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "rec")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1115).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1115)) := by decide

end VLean.TermAdmission.StringRealOrCasesOn
