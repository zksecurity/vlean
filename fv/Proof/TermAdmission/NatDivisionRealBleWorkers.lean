/- Boolean order comparisons in the exported division proof closure.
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

namespace VLean.TermAdmission.NatProof_privateInitPrelude0NatBle_eq_true_of_leMatch_1_7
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
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e56 : Expr := (Expr.app e30 e7)
private abbrev e57 : Expr := (Expr.app e56 e5)
private abbrev e58 : Expr := (Expr.pi e57 e9)
private abbrev e59 : Expr := (Expr.pi e1 e58)
private abbrev e60 : Expr := (Expr.app e30 e8)
private abbrev e61 : Expr := (Expr.app e60 e5)
private abbrev e64 : Expr := (Expr.pi e61 e9)
private abbrev e65 : Expr := (Expr.pi e1 e64)
private abbrev e66 : Expr := (Expr.pi e59 e65)
private abbrev e67 : Expr := (Expr.pi e1 e66)
private abbrev e132 : Expr := (Expr.app e30 e5)
private abbrev e133 : Expr := (Expr.app e132 e5)
private abbrev e134 : Expr := (Expr.pi e1 e133)
private abbrev e68 : Expr := (Expr.const 959 [])
private abbrev e138 : Expr := (Expr.app e68 e7)
private abbrev e139 : Expr := (Expr.app e138 e5)
private abbrev e140 : Expr := (Expr.app e139 e7)
private abbrev e135 : Expr := (Expr.const 66 [])
private abbrev e141 : Expr := (Expr.app e135 e7)
private abbrev e142 : Expr := (Expr.app e140 e141)
private abbrev e143 : Expr := (Expr.pi e59 e142)
private abbrev e144 : Expr := (Expr.pi e1 e143)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e175 : Expr := (Expr.app e60 e40)
private abbrev e176 : Expr := (Expr.pi e57 e175)
private abbrev e177 : Expr := (Expr.pi e1 e176)
private abbrev e178 : Expr := (Expr.pi e1 e177)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e111 : Expr := (Expr.app e68 e45)
private abbrev e185 : Expr := (Expr.app e111 e8)
private abbrev e186 : Expr := (Expr.app e185 e7)
private abbrev e187 : Expr := (Expr.app e186 e5)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e80 : Expr := (Expr.app e79 e7)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e70 : Expr := (Expr.app e68 e69)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e71 : Expr := (Expr.app e70 e50)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e188 : Expr := (Expr.app e71 e173)
private abbrev e179 : Expr := (Expr.const 67 [])
private abbrev e189 : Expr := (Expr.app e179 e69)
private abbrev e190 : Expr := (Expr.app e189 e45)
private abbrev e191 : Expr := (Expr.app e190 e8)
private abbrev e192 : Expr := (Expr.app e188 e191)
private abbrev e193 : Expr := (Expr.pi e80 e192)
private abbrev e194 : Expr := (Expr.pi e187 e193)
private abbrev e195 : Expr := (Expr.pi e61 e194)
private abbrev e196 : Expr := (Expr.pi e1 e195)
private abbrev e197 : Expr := (Expr.pi e59 e196)
private abbrev e198 : Expr := (Expr.pi e1 e197)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e783 : Expr := (Expr.pi e187 e9)
private abbrev e784 : Expr := (Expr.pi e61 e783)
private abbrev e785 : Expr := (Expr.pi e1 e784)
private abbrev e786 : Expr := (Expr.app e30 e45)
private abbrev e787 : Expr := (Expr.app e786 e5)
private abbrev e120 : Expr := (Expr.app e68 e50)
private abbrev e788 : Expr := (Expr.app e120 e45)
private abbrev e789 : Expr := (Expr.app e788 e7)
private abbrev e790 : Expr := (Expr.app e789 e5)
private abbrev e791 : Expr := (Expr.app e45 e69)
private abbrev e792 : Expr := (Expr.app e135 e69)
private abbrev e793 : Expr := (Expr.app e791 e792)
private abbrev e145 : Expr := (Expr.const 960 [])
private abbrev e794 : Expr := (Expr.app e145 e69)
private abbrev e795 : Expr := (Expr.app e794 e50)
private abbrev e796 : Expr := (Expr.app e793 e795)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e157 : Expr := (Expr.app e30 e147)
private abbrev e158 : Expr := (Expr.app e157 e5)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e160 : Expr := (Expr.app e68 e159)
private abbrev e797 : Expr := (Expr.app e160 e147)
private abbrev e798 : Expr := (Expr.app e797 e7)
private abbrev e799 : Expr := (Expr.app e798 e5)
private abbrev e171 : Expr := (Expr.app e159 e8)
private abbrev e172 : Expr := (Expr.app e171 e7)
private abbrev e174 : Expr := (Expr.app e159 e173)
private abbrev e180 : Expr := (Expr.bvar 10)
private abbrev e181 : Expr := (Expr.app e179 e180)
private abbrev e182 : Expr := (Expr.app e181 e45)
private abbrev e183 : Expr := (Expr.app e182 e8)
private abbrev e184 : Expr := (Expr.app e174 e183)
private abbrev e199 : Expr := (Expr.const 961 [])
private abbrev e200 : Expr := (Expr.app e199 e180)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e800 : Expr := (Expr.app e200 e161)
private abbrev e801 : Expr := (Expr.app e800 e45)
private abbrev e802 : Expr := (Expr.app e801 e8)
private abbrev e803 : Expr := (Expr.app e802 e7)
private abbrev e804 : Expr := (Expr.app e803 e5)
private abbrev e805 : Expr := (Expr.app e184 e804)
private abbrev e806 : Expr := (Expr.pi e172 e805)
private abbrev e807 : Expr := (Expr.pi e799 e806)
private abbrev e808 : Expr := (Expr.pi e158 e807)
private abbrev e809 : Expr := (Expr.pi e1 e808)
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e219 : Expr := (Expr.app e218 e45)
private abbrev e220 : Expr := (Expr.app e219 e8)
private abbrev e810 : Expr := (Expr.pi e809 e220)
private abbrev e811 : Expr := (Expr.pi e796 e810)
private abbrev e812 : Expr := (Expr.pi e790 e811)
private abbrev e813 : Expr := (Expr.pi e787 e812)
private abbrev e814 : Expr := (Expr.pi e1 e813)
private abbrev e815 : Expr := (Expr.pi e785 e814)
private abbrev e816 : Expr := (Expr.pi e59 e815)
private abbrev e817 : Expr := (Expr.pi e1 e816)
private abbrev e842 : Expr := (Expr.pi e5 e9)
private abbrev e843 : Expr := (Expr.pi e256 e842)
private abbrev e844 : Expr := (Expr.pi e5 e843)
private abbrev e845 : Expr := (Expr.pi e256 e844)
private abbrev e355 : Expr := (Expr.sort (Level.param 1))
private abbrev e887 : Expr := (Expr.pi e7 e256)
private abbrev e777 : Expr := (Expr.app e5 e7)
private abbrev e888 : Expr := (Expr.const 170 [(Level.param 1)])
private abbrev e889 : Expr := (Expr.app e888 e50)
private abbrev e890 : Expr := (Expr.app e889 e45)
private abbrev e891 : Expr := (Expr.app e890 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e892 : Expr := (Expr.pi e891 e360)
private abbrev e893 : Expr := (Expr.pi e45 e892)
private abbrev e894 : Expr := (Expr.pi e777 e893)
private abbrev e895 : Expr := (Expr.pi e887 e894)
private abbrev e896 : Expr := (Expr.pi e5 e895)
private abbrev e897 : Expr := (Expr.pi e355 e896)
private abbrev e130 : Expr := (Expr.const 22 [])
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1000 : Expr := (Expr.app e999 e8)
private abbrev e1001 : Expr := (Expr.app e1000 e7)
private abbrev e1002 : Expr := (Expr.app e1001 e5)
private abbrev e1003 : Expr := (Expr.app e999 e45)
private abbrev e1004 : Expr := (Expr.app e1003 e7)
private abbrev e1005 : Expr := (Expr.app e1004 e8)
private abbrev e1006 : Expr := (Expr.pi e1002 e1005)
private abbrev e1007 : Expr := (Expr.pi e7 e1006)
private abbrev e1008 : Expr := (Expr.pi e5 e1007)
private abbrev e1009 : Expr := (Expr.pi e256 e1008)
private abbrev e1014 : Expr := (Expr.const 173 [(Level.param 0)])
private abbrev e1015 : Expr := (Expr.app e1014 e8)
private abbrev e1016 : Expr := (Expr.app e1015 e7)
private abbrev e1017 : Expr := (Expr.app e1016 e8)
private abbrev e1018 : Expr := (Expr.app e1017 e5)
private abbrev e1019 : Expr := (Expr.app e1003 e8)
private abbrev e1020 : Expr := (Expr.app e1019 e7)
private abbrev e1021 : Expr := (Expr.pi e1018 e1020)
private abbrev e1022 : Expr := (Expr.pi e7 e1021)
private abbrev e1023 : Expr := (Expr.pi e5 e1022)
private abbrev e1024 : Expr := (Expr.pi e256 e1023)
private abbrev e1244 : Expr := (Expr.app e999 e7)
private abbrev e1245 : Expr := (Expr.app e1244 e5)
private abbrev e1246 : Expr := (Expr.app e1245 e5)
private abbrev e1247 : Expr := (Expr.pi e5 e1246)
private abbrev e1248 : Expr := (Expr.pi e256 e1247)
private abbrev e1253 : Expr := (Expr.app e1014 e7)
private abbrev e1254 : Expr := (Expr.app e1253 e5)
private abbrev e1255 : Expr := (Expr.app e1254 e7)
private abbrev e1256 : Expr := (Expr.app e1255 e5)
private abbrev e1257 : Expr := (Expr.pi e5 e1256)
private abbrev e1258 : Expr := (Expr.pi e256 e1257)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e5041 : Expr := (Expr.pi e4973 e9)
private abbrev e4981 : Expr := (Expr.fvar 2 e4973)
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e4982 : Expr := (Expr.pi e4966 e9)
private abbrev e4983 : Expr := (Expr.pi e1 e4982)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5095 : Expr := (Expr.app e5094 e4964)
private abbrev e5096 : Expr := (Expr.app e5095 e4972)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5100 : Expr := (Expr.app e5099 e4964)
private abbrev e5101 : Expr := (Expr.app e5100 e4972)
private abbrev e5016 : Expr := (Expr.app e30 e4964)
private abbrev e5089 : Expr := (Expr.app e5016 e4972)
private abbrev e5090 : Expr := (Expr.pi e5089 e9)
private abbrev e5017 : Expr := (Expr.app e5016 e5)
private abbrev e5073 : Expr := (Expr.pi e5017 e9)
private abbrev e5074 : Expr := (Expr.pi e1 e5073)
private abbrev e5131 : Expr := (Expr.pi e5074 e5074)
private abbrev e4992 : Expr := (Expr.app e68 e4964)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6610 : Expr := (Expr.app e4965 e5965)
private abbrev e6682 : Expr := (Expr.fvar 1 e4983)
private abbrev e6725 : Expr := (Expr.pi e6610 e9)
private abbrev e6721 : Expr := (Expr.app e6682 e5965)
private abbrev e6718 : Expr := (Expr.fvar 3 e6610)
private abbrev e6724 : Expr := (Expr.app e6721 e6718)
private abbrev e6722 : Expr := (Expr.app e6721 e5)
private abbrev e6723 : Expr := (Expr.lam e6610 e6722)
private abbrev e6683 : Expr := (Expr.app e6682 e7)
private abbrev e6684 : Expr := (Expr.app e6683 e5)
private abbrev e6685 : Expr := (Expr.lam e4966 e6684)
private abbrev e6686 : Expr := (Expr.lam e1 e6685)
private abbrev e6687 : Expr := (Expr.app e4992 e6686)
private abbrev e6726 : Expr := (Expr.app e5016 e5965)
private abbrev e6727 : Expr := (Expr.pi e6726 e9)
private abbrev e6714 : Expr := (Expr.app e6687 e5965)
private abbrev e6728 : Expr := (Expr.app e5095 e5965)
private abbrev e6729 : Expr := (Expr.app e5100 e5965)
private abbrev e6719 : Expr := (Expr.app e6714 e6718)
private abbrev e6720 : Expr := (Expr.pi e6719 e9)
private abbrev e6730 : Expr := (Expr.fvar 4 e6719)
private abbrev e6715 : Expr := (Expr.app e6714 e5)
private abbrev e6716 : Expr := (Expr.pi e6715 e9)
private abbrev e6717 : Expr := (Expr.pi e6610 e6716)
private abbrev e6688 : Expr := (Expr.app e6687 e7)
private abbrev e6689 : Expr := (Expr.app e6688 e5)
private abbrev e6690 : Expr := (Expr.pi e6689 e9)
private abbrev e6691 : Expr := (Expr.pi e4966 e6690)
private abbrev e6692 : Expr := (Expr.pi e1 e6691)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e6752 : Expr := (Expr.app e4965 e6751)
private abbrev e6769 : Expr := (Expr.app e5016 e6751)
private abbrev e6770 : Expr := (Expr.pi e6769 e9)
private abbrev e6753 : Expr := (Expr.app e6687 e6751)
private abbrev e6762 : Expr := (Expr.fvar 4 e6752)
private abbrev e6771 : Expr := (Expr.app e5095 e6751)
private abbrev e6772 : Expr := (Expr.app e5100 e6751)
private abbrev e6763 : Expr := (Expr.app e6753 e6762)
private abbrev e6731 : Expr := (Expr.fvar 2 e6692)
private abbrev e5246 : Expr := (Expr.app e4965 e4964)
private abbrev e6778 : Expr := (Expr.app e6687 e4964)
private abbrev e6779 : Expr := (Expr.app e6778 e5)
private abbrev e6780 : Expr := (Expr.pi e6779 e9)
private abbrev e6781 : Expr := (Expr.pi e5246 e6780)
private abbrev e6732 : Expr := (Expr.app e6731 e4964)
private abbrev e6782 : Expr := (Expr.app e5016 e4964)
private abbrev e5145 : Expr := (Expr.app e135 e4964)
private abbrev e6783 : Expr := (Expr.app e5095 e4964)
private abbrev e6784 : Expr := (Expr.app e5100 e4964)
private abbrev e6785 : Expr := (Expr.app e6778 e5145)
private abbrev e6786 : Expr := (Expr.pi e6785 e9)
private abbrev e6733 : Expr := (Expr.app e6732 e5145)
private abbrev e6787 : Expr := (Expr.app e4992 e5)
private abbrev e6788 : Expr := (Expr.app e6787 e4964)
private abbrev e6789 : Expr := (Expr.app e6788 e5145)
private abbrev e6790 : Expr := (Expr.pi e5074 e6789)
private abbrev e5147 : Expr := (Expr.app e145 e4964)
private abbrev e6693 : Expr := (Expr.app e5147 e6686)
private abbrev e6734 : Expr := (Expr.app e6733 e6693)
private abbrev e6735 : Expr := (Expr.pi e130 e6734)
private abbrev e6777 : Expr := (Expr.fvar 3 e130)
private abbrev e6807 : Expr := (Expr.fvar 4 e6769)
private abbrev e6808 : Expr := (Expr.app e6753 e6807)
private abbrev e6823 : Expr := (Expr.pi e6752 e9)
private abbrev e6792 : Expr := (Expr.app e6682 e6751)
private abbrev e6809 : Expr := (Expr.app e6792 e6807)
private abbrev e6794 : Expr := (Expr.app e37 e6751)
private abbrev e6827 : Expr := (Expr.app e4965 e6794)
private abbrev e6828 : Expr := (Expr.app e6687 e6794)
private abbrev e6829 : Expr := (Expr.app e6828 e5)
private abbrev e6830 : Expr := (Expr.pi e6829 e9)
private abbrev e6831 : Expr := (Expr.pi e6827 e6830)
private abbrev e6795 : Expr := (Expr.app e6731 e6794)
private abbrev e6832 : Expr := (Expr.app e5016 e40)
private abbrev e6833 : Expr := (Expr.pi e5017 e6832)
private abbrev e6834 : Expr := (Expr.pi e1 e6833)
private abbrev e5156 : Expr := (Expr.app e179 e4964)
private abbrev e6835 : Expr := (Expr.app e5016 e6794)
private abbrev e6836 : Expr := (Expr.pi e6769 e6835)
private abbrev e6796 : Expr := (Expr.app e5156 e6751)
private abbrev e6810 : Expr := (Expr.app e6796 e6807)
private abbrev e6837 : Expr := (Expr.app e5095 e6794)
private abbrev e6838 : Expr := (Expr.app e5100 e6794)
private abbrev e6839 : Expr := (Expr.app e6828 e6810)
private abbrev e6840 : Expr := (Expr.pi e6839 e9)
private abbrev e6811 : Expr := (Expr.app e6795 e6810)
private abbrev e6841 : Expr := (Expr.app e4992 e8)
private abbrev e6842 : Expr := (Expr.app e6841 e7)
private abbrev e6843 : Expr := (Expr.app e6842 e5)
private abbrev e5075 : Expr := (Expr.app e4992 e50)
private abbrev e6844 : Expr := (Expr.app e5075 e173)
private abbrev e5157 : Expr := (Expr.app e5156 e45)
private abbrev e5158 : Expr := (Expr.app e5157 e8)
private abbrev e6845 : Expr := (Expr.app e6844 e5158)
private abbrev e6846 : Expr := (Expr.pi e80 e6845)
private abbrev e6847 : Expr := (Expr.pi e6843 e6846)
private abbrev e6848 : Expr := (Expr.pi e5017 e6847)
private abbrev e6849 : Expr := (Expr.pi e1 e6848)
private abbrev e6850 : Expr := (Expr.pi e5074 e6849)
private abbrev e5160 : Expr := (Expr.app e199 e4964)
private abbrev e6851 : Expr := (Expr.app e6686 e8)
private abbrev e6852 : Expr := (Expr.app e6851 e7)
private abbrev e6853 : Expr := (Expr.app e6687 e173)
private abbrev e6854 : Expr := (Expr.app e6853 e5158)
private abbrev e6855 : Expr := (Expr.pi e6852 e6854)
private abbrev e6856 : Expr := (Expr.pi e6689 e6855)
private abbrev e6857 : Expr := (Expr.pi e5017 e6856)
private abbrev e6858 : Expr := (Expr.pi e1 e6857)
private abbrev e6698 : Expr := (Expr.app e5160 e6686)
private abbrev e6754 : Expr := (Expr.app e6753 e5)
private abbrev e6859 : Expr := (Expr.app e6686 e6751)
private abbrev e6860 : Expr := (Expr.app e6859 e7)
private abbrev e6797 : Expr := (Expr.app e6796 e8)
private abbrev e6861 : Expr := (Expr.app e6828 e6797)
private abbrev e6862 : Expr := (Expr.pi e6860 e6861)
private abbrev e6863 : Expr := (Expr.pi e6754 e6862)
private abbrev e6864 : Expr := (Expr.pi e6769 e6863)
private abbrev e6799 : Expr := (Expr.app e6698 e6751)
private abbrev e6865 : Expr := (Expr.app e6859 e6807)
private abbrev e6866 : Expr := (Expr.pi e6865 e6839)
private abbrev e6867 : Expr := (Expr.pi e6808 e6866)
private abbrev e6812 : Expr := (Expr.app e6799 e6807)
private abbrev e6818 : Expr := (Expr.fvar 5 e6808)
private abbrev e6819 : Expr := (Expr.app e6812 e6818)
private abbrev e6824 : Expr := (Expr.fvar 6 e6809)
private abbrev e6868 : Expr := (Expr.app e6792 e5)
private abbrev e6869 : Expr := (Expr.lam e6752 e6868)
private abbrev e6870 : Expr := (Expr.app e6869 e6807)
private abbrev e6825 : Expr := (Expr.app e6819 e6824)
private abbrev e6826 : Expr := (Expr.app e6811 e6825)
private abbrev e6820 : Expr := (Expr.app e6819 e5)
private abbrev e6821 : Expr := (Expr.app e6811 e6820)
private abbrev e6822 : Expr := (Expr.pi e6809 e6821)
private abbrev e6813 : Expr := (Expr.app e6812 e7)
private abbrev e6814 : Expr := (Expr.app e6813 e5)
private abbrev e6815 : Expr := (Expr.app e6811 e6814)
private abbrev e6816 : Expr := (Expr.pi e6809 e6815)
private abbrev e6817 : Expr := (Expr.pi e6808 e6816)
private abbrev e6793 : Expr := (Expr.app e6792 e7)
private abbrev e6798 : Expr := (Expr.app e6795 e6797)
private abbrev e6800 : Expr := (Expr.app e6799 e8)
private abbrev e6801 : Expr := (Expr.app e6800 e7)
private abbrev e6802 : Expr := (Expr.app e6801 e5)
private abbrev e6803 : Expr := (Expr.app e6798 e6802)
private abbrev e6804 : Expr := (Expr.pi e6793 e6803)
private abbrev e6805 : Expr := (Expr.pi e6754 e6804)
private abbrev e6806 : Expr := (Expr.pi e6769 e6805)
private abbrev e6696 : Expr := (Expr.app e6682 e8)
private abbrev e6697 : Expr := (Expr.app e6696 e7)
private abbrev e6736 : Expr := (Expr.app e6731 e173)
private abbrev e6737 : Expr := (Expr.app e6736 e5158)
private abbrev e6699 : Expr := (Expr.app e6698 e45)
private abbrev e6700 : Expr := (Expr.app e6699 e8)
private abbrev e6701 : Expr := (Expr.app e6700 e7)
private abbrev e6702 : Expr := (Expr.app e6701 e5)
private abbrev e6738 : Expr := (Expr.app e6737 e6702)
private abbrev e6739 : Expr := (Expr.pi e6697 e6738)
private abbrev e6740 : Expr := (Expr.pi e6689 e6739)
private abbrev e6741 : Expr := (Expr.pi e5017 e6740)
private abbrev e6742 : Expr := (Expr.pi e1 e6741)
private abbrev e6872 : Expr := (Expr.pi e6754 e9)
private abbrev e6873 : Expr := (Expr.pi e6752 e6872)
private abbrev e6755 : Expr := (Expr.app e6731 e6751)
private abbrev e6874 : Expr := (Expr.pi e6763 e9)
private abbrev e6764 : Expr := (Expr.app e6755 e6762)
private abbrev e6773 : Expr := (Expr.fvar 5 e6763)
private abbrev e6774 : Expr := (Expr.app e6764 e6773)
private abbrev e6775 : Expr := (Expr.pi e6742 e6774)
private abbrev e6871 : Expr := (Expr.fvar 6 e6742)
private abbrev e6776 : Expr := (Expr.pi e6735 e6775)
private abbrev e6791 : Expr := (Expr.fvar 6 e6735)
private abbrev e6765 : Expr := (Expr.app e6764 e8)
private abbrev e6766 : Expr := (Expr.pi e6742 e6765)
private abbrev e6767 : Expr := (Expr.pi e6735 e6766)
private abbrev e6768 : Expr := (Expr.pi e6763 e6767)
private abbrev e6756 : Expr := (Expr.app e6755 e45)
private abbrev e6757 : Expr := (Expr.app e6756 e8)
private abbrev e6758 : Expr := (Expr.pi e6742 e6757)
private abbrev e6759 : Expr := (Expr.pi e6735 e6758)
private abbrev e6760 : Expr := (Expr.pi e6754 e6759)
private abbrev e6761 : Expr := (Expr.pi e6752 e6760)
private abbrev e6743 : Expr := (Expr.app e6731 e50)
private abbrev e6744 : Expr := (Expr.app e6743 e45)
private abbrev e6745 : Expr := (Expr.app e6744 e8)
private abbrev e6746 : Expr := (Expr.pi e6742 e6745)
private abbrev e6747 : Expr := (Expr.pi e6735 e6746)
private abbrev e6748 : Expr := (Expr.pi e6689 e6747)
private abbrev e6749 : Expr := (Expr.pi e4966 e6748)
private abbrev e6750 : Expr := (Expr.pi e1 e6749)
private abbrev e5144 : Expr := (Expr.app e50 e4964)
private abbrev e5146 : Expr := (Expr.app e5144 e5145)
private abbrev e6694 : Expr := (Expr.app e5146 e6693)
private abbrev e6695 : Expr := (Expr.pi e130 e6694)
private abbrev e5159 : Expr := (Expr.app e174 e5158)
private abbrev e6703 : Expr := (Expr.app e5159 e6702)
private abbrev e6704 : Expr := (Expr.pi e6697 e6703)
private abbrev e6705 : Expr := (Expr.pi e6689 e6704)
private abbrev e6706 : Expr := (Expr.pi e5017 e6705)
private abbrev e6707 : Expr := (Expr.pi e1 e6706)
private abbrev e6708 : Expr := (Expr.pi e6707 e220)
private abbrev e6709 : Expr := (Expr.pi e6695 e6708)
private abbrev e6710 : Expr := (Expr.pi e6689 e6709)
private abbrev e6711 : Expr := (Expr.pi e4966 e6710)
private abbrev e6712 : Expr := (Expr.pi e1 e6711)
private abbrev e6713 : Expr := (Expr.pi e6692 e6712)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e101 : Expr := (Expr.app e100 e5)
private abbrev e4993 : Expr := (Expr.lam e4966 e101)
private abbrev e4994 : Expr := (Expr.lam e1 e4993)
private abbrev e4995 : Expr := (Expr.app e4992 e4994)
private abbrev e4996 : Expr := (Expr.app e4995 e7)
private abbrev e4997 : Expr := (Expr.app e4996 e5)
private abbrev e5136 : Expr := (Expr.pi e4997 e9)
private abbrev e5137 : Expr := (Expr.pi e4966 e5136)
private abbrev e5138 : Expr := (Expr.pi e1 e5137)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e124 : Expr := (Expr.app e123 e5)
private abbrev e5139 : Expr := (Expr.lam e4966 e124)
private abbrev e5140 : Expr := (Expr.lam e1 e5139)
private abbrev e5141 : Expr := (Expr.app e4992 e5140)
private abbrev e5142 : Expr := (Expr.app e5141 e7)
private abbrev e5143 : Expr := (Expr.app e5142 e5)
private abbrev e150 : Expr := (Expr.app e147 e7)
private abbrev e151 : Expr := (Expr.app e150 e5)
private abbrev e5000 : Expr := (Expr.lam e4966 e151)
private abbrev e5001 : Expr := (Expr.lam e1 e5000)
private abbrev e5148 : Expr := (Expr.app e5147 e5001)
private abbrev e5149 : Expr := (Expr.app e5146 e5148)
private abbrev e5150 : Expr := (Expr.pi e130 e5149)
private abbrev e164 : Expr := (Expr.app e161 e7)
private abbrev e165 : Expr := (Expr.app e164 e5)
private abbrev e5151 : Expr := (Expr.lam e4966 e165)
private abbrev e5152 : Expr := (Expr.lam e1 e5151)
private abbrev e5153 : Expr := (Expr.app e4992 e5152)
private abbrev e5154 : Expr := (Expr.app e5153 e7)
private abbrev e5155 : Expr := (Expr.app e5154 e5)
private abbrev e201 : Expr := (Expr.bvar 11)
private abbrev e204 : Expr := (Expr.app e201 e7)
private abbrev e205 : Expr := (Expr.app e204 e5)
private abbrev e5161 : Expr := (Expr.lam e4966 e205)
private abbrev e5162 : Expr := (Expr.lam e1 e5161)
private abbrev e5163 : Expr := (Expr.app e5160 e5162)
private abbrev e5164 : Expr := (Expr.app e5163 e45)
private abbrev e5165 : Expr := (Expr.app e5164 e8)
private abbrev e5166 : Expr := (Expr.app e5165 e7)
private abbrev e5167 : Expr := (Expr.app e5166 e5)
private abbrev e5168 : Expr := (Expr.app e5159 e5167)
private abbrev e5169 : Expr := (Expr.pi e172 e5168)
private abbrev e5170 : Expr := (Expr.pi e5155 e5169)
private abbrev e5171 : Expr := (Expr.pi e5017 e5170)
private abbrev e5172 : Expr := (Expr.pi e1 e5171)
private abbrev e5173 : Expr := (Expr.pi e5172 e220)
private abbrev e5174 : Expr := (Expr.pi e5150 e5173)
private abbrev e5175 : Expr := (Expr.pi e5143 e5174)
private abbrev e5176 : Expr := (Expr.pi e4966 e5175)
private abbrev e5177 : Expr := (Expr.pi e1 e5176)
private abbrev e5178 : Expr := (Expr.pi e5138 e5177)
private abbrev e5179 : Expr := (Expr.pi e4983 e5178)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e107 : Expr := (Expr.pi e35 e9)
private abbrev e108 : Expr := (Expr.pi e1 e107)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e110 : Expr := (Expr.app e109 e5)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e89 : Expr := (Expr.app e88 e5)
private abbrev e112 : Expr := (Expr.lam e89 e101)
private abbrev e113 : Expr := (Expr.lam e1 e112)
private abbrev e114 : Expr := (Expr.app e111 e113)
private abbrev e115 : Expr := (Expr.app e114 e7)
private abbrev e116 : Expr := (Expr.app e115 e5)
private abbrev e117 : Expr := (Expr.pi e116 e9)
private abbrev e118 : Expr := (Expr.pi e110 e117)
private abbrev e119 : Expr := (Expr.pi e1 e118)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e47 : Expr := (Expr.app e46 e5)
private abbrev e121 : Expr := (Expr.app e33 e69)
private abbrev e122 : Expr := (Expr.app e121 e5)
private abbrev e125 : Expr := (Expr.lam e122 e124)
private abbrev e126 : Expr := (Expr.lam e1 e125)
private abbrev e127 : Expr := (Expr.app e120 e126)
private abbrev e128 : Expr := (Expr.app e127 e7)
private abbrev e129 : Expr := (Expr.app e128 e5)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e131 : Expr := (Expr.app e50 e97)
private abbrev e136 : Expr := (Expr.app e135 e97)
private abbrev e137 : Expr := (Expr.app e131 e136)
private abbrev e146 : Expr := (Expr.app e145 e97)
private abbrev e148 : Expr := (Expr.app e33 e147)
private abbrev e149 : Expr := (Expr.app e148 e5)
private abbrev e152 : Expr := (Expr.lam e149 e151)
private abbrev e153 : Expr := (Expr.lam e1 e152)
private abbrev e154 : Expr := (Expr.app e146 e153)
private abbrev e155 : Expr := (Expr.app e137 e154)
private abbrev e156 : Expr := (Expr.pi e130 e155)
private abbrev e162 : Expr := (Expr.app e33 e161)
private abbrev e163 : Expr := (Expr.app e162 e5)
private abbrev e166 : Expr := (Expr.lam e163 e165)
private abbrev e167 : Expr := (Expr.lam e1 e166)
private abbrev e168 : Expr := (Expr.app e160 e167)
private abbrev e169 : Expr := (Expr.app e168 e7)
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e202 : Expr := (Expr.app e33 e201)
private abbrev e203 : Expr := (Expr.app e202 e5)
private abbrev e206 : Expr := (Expr.lam e203 e205)
private abbrev e207 : Expr := (Expr.lam e1 e206)
private abbrev e208 : Expr := (Expr.app e200 e207)
private abbrev e209 : Expr := (Expr.app e208 e45)
private abbrev e210 : Expr := (Expr.app e209 e8)
private abbrev e211 : Expr := (Expr.app e210 e7)
private abbrev e212 : Expr := (Expr.app e211 e5)
private abbrev e213 : Expr := (Expr.app e184 e212)
private abbrev e214 : Expr := (Expr.pi e172 e213)
private abbrev e215 : Expr := (Expr.pi e170 e214)
private abbrev e216 : Expr := (Expr.pi e158 e215)
private abbrev e217 : Expr := (Expr.pi e1 e216)
private abbrev e221 : Expr := (Expr.pi e217 e220)
private abbrev e222 : Expr := (Expr.pi e156 e221)
private abbrev e223 : Expr := (Expr.pi e129 e222)
private abbrev e224 : Expr := (Expr.pi e47 e223)
private abbrev e225 : Expr := (Expr.pi e1 e224)
private abbrev e226 : Expr := (Expr.pi e119 e225)
private abbrev e227 : Expr := (Expr.pi e108 e226)
private abbrev e228 : Expr := (Expr.pi e1 e227)
private abbrev e818 : Expr := (Expr.const 965 [])
private abbrev e7595 : Expr := (Expr.pi e6843 e9)
private abbrev e7596 : Expr := (Expr.pi e5017 e7595)
private abbrev e7597 : Expr := (Expr.pi e1 e7596)
private abbrev e7598 : Expr := (Expr.app e4992 e45)
private abbrev e7599 : Expr := (Expr.app e7598 e7)
private abbrev e7600 : Expr := (Expr.app e7599 e5)
private abbrev e7601 : Expr := (Expr.app e45 e4964)
private abbrev e7602 : Expr := (Expr.app e7601 e5145)
private abbrev e7603 : Expr := (Expr.app e5147 e50)
private abbrev e7604 : Expr := (Expr.app e7602 e7603)
private abbrev e7605 : Expr := (Expr.app e4992 e147)
private abbrev e7606 : Expr := (Expr.app e7605 e7)
private abbrev e7607 : Expr := (Expr.app e7606 e5)
private abbrev e7608 : Expr := (Expr.app e5160 e161)
private abbrev e7609 : Expr := (Expr.app e7608 e45)
private abbrev e7610 : Expr := (Expr.app e7609 e8)
private abbrev e7611 : Expr := (Expr.app e7610 e7)
private abbrev e7612 : Expr := (Expr.app e7611 e5)
private abbrev e7613 : Expr := (Expr.app e5159 e7612)
private abbrev e7614 : Expr := (Expr.pi e172 e7613)
private abbrev e7615 : Expr := (Expr.pi e7607 e7614)
private abbrev e7616 : Expr := (Expr.pi e5017 e7615)
private abbrev e7617 : Expr := (Expr.pi e1 e7616)
private abbrev e7618 : Expr := (Expr.pi e7617 e220)
private abbrev e7619 : Expr := (Expr.pi e7604 e7618)
private abbrev e7620 : Expr := (Expr.pi e7600 e7619)
private abbrev e7621 : Expr := (Expr.pi e5017 e7620)
private abbrev e7622 : Expr := (Expr.pi e1 e7621)
private abbrev e7623 : Expr := (Expr.pi e7597 e7622)
private abbrev e7624 : Expr := (Expr.pi e5074 e7623)
private abbrev e6875 : Expr := (Expr.app e818 e4964)
private abbrev e7625 : Expr := (Expr.pi e5017 e6690)
private abbrev e7626 : Expr := (Expr.pi e1 e7625)
private abbrev e7627 : Expr := (Expr.app e7602 e6693)
private abbrev e7628 : Expr := (Expr.pi e6852 e6703)
private abbrev e7629 : Expr := (Expr.pi e6689 e7628)
private abbrev e7630 : Expr := (Expr.pi e5017 e7629)
private abbrev e7631 : Expr := (Expr.pi e1 e7630)
private abbrev e7632 : Expr := (Expr.pi e7631 e220)
private abbrev e7633 : Expr := (Expr.pi e7627 e7632)
private abbrev e7634 : Expr := (Expr.pi e6689 e7633)
private abbrev e7635 : Expr := (Expr.pi e5017 e7634)
private abbrev e7636 : Expr := (Expr.pi e1 e7635)
private abbrev e7637 : Expr := (Expr.pi e7626 e7636)
private abbrev e7158 : Expr := (Expr.app e6875 e6686)
private abbrev e7638 : Expr := (Expr.fvar 6 e1)
private abbrev e7639 : Expr := (Expr.app e5016 e7638)
private abbrev e7662 : Expr := (Expr.pi e7639 e9)
private abbrev e7640 : Expr := (Expr.app e6687 e7638)
private abbrev e7653 : Expr := (Expr.fvar 7 e7639)
private abbrev e7654 : Expr := (Expr.app e7640 e7653)
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e7412 : Expr := (Expr.app e839 e6751)
private abbrev e7642 : Expr := (Expr.app e7412 e7638)
private abbrev e7669 : Expr := (Expr.pi e9 e842)
private abbrev e7670 : Expr := (Expr.pi e5 e7669)
private abbrev e7671 : Expr := (Expr.pi e9 e7670)
private abbrev e846 : Expr := (Expr.const 173 [Level.zero])
private abbrev e7672 : Expr := (Expr.pi e6752 e7669)
private abbrev e7414 : Expr := (Expr.app e846 e6752)
private abbrev e7471 : Expr := (Expr.app e7414 e6762)
private abbrev e7643 : Expr := (Expr.app e7471 e7639)
private abbrev e7655 : Expr := (Expr.app e7643 e7653)
private abbrev e7674 : Expr := (Expr.pi e6763 e7669)
private abbrev e7474 : Expr := (Expr.app e846 e6763)
private abbrev e7510 : Expr := (Expr.app e7474 e6773)
private abbrev e7675 : Expr := (Expr.pi e7654 e9)
private abbrev e7656 : Expr := (Expr.app e7510 e7654)
private abbrev e7663 : Expr := (Expr.fvar 8 e7654)
private abbrev e7664 : Expr := (Expr.app e7656 e7663)
private abbrev e7665 : Expr := (Expr.pi e7664 e6774)
private abbrev e7676 : Expr := (Expr.fvar 9 e7664)
private abbrev e7666 : Expr := (Expr.pi e7655 e7665)
private abbrev e7673 : Expr := (Expr.fvar 9 e7655)
private abbrev e7667 : Expr := (Expr.pi e7642 e7666)
private abbrev e7668 : Expr := (Expr.fvar 9 e7642)
private abbrev e7657 : Expr := (Expr.app e7656 e8)
private abbrev e7658 : Expr := (Expr.pi e7657 e6774)
private abbrev e7659 : Expr := (Expr.pi e7655 e7658)
private abbrev e7660 : Expr := (Expr.pi e7642 e7659)
private abbrev e7661 : Expr := (Expr.lam e7654 e7660)
private abbrev e7641 : Expr := (Expr.app e7640 e5)
private abbrev e7677 : Expr := (Expr.pi e7641 e9)
private abbrev e7678 : Expr := (Expr.pi e7639 e7677)
private abbrev e7644 : Expr := (Expr.app e7643 e8)
private abbrev e7645 : Expr := (Expr.app e7640 e45)
private abbrev e7646 : Expr := (Expr.app e7510 e7645)
private abbrev e7647 : Expr := (Expr.app e7646 e8)
private abbrev e7648 : Expr := (Expr.pi e7647 e6774)
private abbrev e7649 : Expr := (Expr.pi e7644 e7648)
private abbrev e7650 : Expr := (Expr.pi e7642 e7649)
private abbrev e7651 : Expr := (Expr.lam e7641 e7650)
private abbrev e7652 : Expr := (Expr.lam e7639 e7651)
private abbrev e7413 : Expr := (Expr.app e7412 e8)
private abbrev e6887 : Expr := (Expr.app e5016 e45)
private abbrev e7472 : Expr := (Expr.app e7471 e6887)
private abbrev e7473 : Expr := (Expr.app e7472 e8)
private abbrev e7163 : Expr := (Expr.app e6687 e50)
private abbrev e7164 : Expr := (Expr.app e7163 e45)
private abbrev e7511 : Expr := (Expr.app e7510 e7164)
private abbrev e7512 : Expr := (Expr.app e7511 e8)
private abbrev e7513 : Expr := (Expr.pi e7512 e6774)
private abbrev e7514 : Expr := (Expr.pi e7473 e7513)
private abbrev e7515 : Expr := (Expr.pi e7413 e7514)
private abbrev e7516 : Expr := (Expr.lam e6689 e7515)
private abbrev e7517 : Expr := (Expr.lam e5017 e7516)
private abbrev e7518 : Expr := (Expr.lam e1 e7517)
private abbrev e7679 : Expr := (Expr.app e7518 e4964)
private abbrev e7680 : Expr := (Expr.app e7679 e5145)
private abbrev e7681 : Expr := (Expr.app e7680 e6693)
private abbrev e7682 : Expr := (Expr.app e7518 e173)
private abbrev e7683 : Expr := (Expr.app e7682 e5158)
private abbrev e7684 : Expr := (Expr.app e7683 e6702)
private abbrev e7685 : Expr := (Expr.pi e6852 e7684)
private abbrev e7686 : Expr := (Expr.pi e6689 e7685)
private abbrev e7687 : Expr := (Expr.pi e5017 e7686)
private abbrev e7688 : Expr := (Expr.pi e1 e7687)
private abbrev e7689 : Expr := (Expr.app e7518 e50)
private abbrev e7690 : Expr := (Expr.app e7689 e45)
private abbrev e7691 : Expr := (Expr.app e7690 e8)
private abbrev e7692 : Expr := (Expr.pi e7688 e7691)
private abbrev e7693 : Expr := (Expr.pi e7681 e7692)
private abbrev e7694 : Expr := (Expr.pi e6689 e7693)
private abbrev e7695 : Expr := (Expr.pi e5017 e7694)
private abbrev e7696 : Expr := (Expr.pi e1 e7695)
private abbrev e7519 : Expr := (Expr.app e7158 e7518)
private abbrev e7697 : Expr := (Expr.app e7518 e6751)
private abbrev e7698 : Expr := (Expr.app e7697 e45)
private abbrev e7699 : Expr := (Expr.app e7698 e8)
private abbrev e7700 : Expr := (Expr.pi e7688 e7699)
private abbrev e7701 : Expr := (Expr.pi e7681 e7700)
private abbrev e7702 : Expr := (Expr.pi e6754 e7701)
private abbrev e7703 : Expr := (Expr.pi e6769 e7702)
private abbrev e7520 : Expr := (Expr.app e7519 e6751)
private abbrev e7704 : Expr := (Expr.app e7697 e6762)
private abbrev e7705 : Expr := (Expr.app e7704 e8)
private abbrev e7706 : Expr := (Expr.pi e7688 e7705)
private abbrev e7707 : Expr := (Expr.pi e7681 e7706)
private abbrev e7708 : Expr := (Expr.pi e6763 e7707)
private abbrev e7521 : Expr := (Expr.app e7520 e6762)
private abbrev e7709 : Expr := (Expr.app e7704 e6773)
private abbrev e7710 : Expr := (Expr.pi e7688 e7709)
private abbrev e7711 : Expr := (Expr.pi e7681 e7710)
private abbrev e7522 : Expr := (Expr.app e7521 e6773)
private abbrev e7435 : Expr := (Expr.app e7412 e4964)
private abbrev e7717 : Expr := (Expr.app e576 e50)
private abbrev e7718 : Expr := (Expr.app e7717 e45)
private abbrev e7719 : Expr := (Expr.app e7718 e5)
private abbrev e7720 : Expr := (Expr.pi e7719 e360)
private abbrev e7721 : Expr := (Expr.pi e45 e7720)
private abbrev e7722 : Expr := (Expr.pi e777 e7721)
private abbrev e7723 : Expr := (Expr.pi e21 e7722)
private abbrev e7724 : Expr := (Expr.pi e5 e7723)
private abbrev e7725 : Expr := (Expr.pi e0 e7724)
private abbrev e898 : Expr := (Expr.const 957 [Level.zero,(Level.succ Level.zero)])
private abbrev e4636 : Expr := (Expr.app e839 e45)
private abbrev e7726 : Expr := (Expr.app e4636 e5)
private abbrev e7727 : Expr := (Expr.pi e7726 e360)
private abbrev e7728 : Expr := (Expr.pi e1 e7727)
private abbrev e7729 : Expr := (Expr.pi e777 e7728)
private abbrev e7730 : Expr := (Expr.pi e28 e7729)
private abbrev e7731 : Expr := (Expr.pi e1 e7730)
private abbrev e899 : Expr := (Expr.app e898 e1)
private abbrev e7732 : Expr := (Expr.app e5 e4964)
private abbrev e7733 : Expr := (Expr.app e839 e4964)
private abbrev e7734 : Expr := (Expr.app e7733 e5)
private abbrev e7735 : Expr := (Expr.pi e7734 e360)
private abbrev e7736 : Expr := (Expr.pi e1 e7735)
private abbrev e7737 : Expr := (Expr.pi e7732 e7736)
private abbrev e7738 : Expr := (Expr.pi e28 e7737)
private abbrev e6912 : Expr := (Expr.app e899 e4964)
private abbrev e7763 : Expr := (Expr.pi e6782 e9)
private abbrev e7751 : Expr := (Expr.app e7471 e6782)
private abbrev e7752 : Expr := (Expr.app e7751 e5145)
private abbrev e7759 : Expr := (Expr.app e7510 e6785)
private abbrev e7760 : Expr := (Expr.app e7759 e6693)
private abbrev e7761 : Expr := (Expr.pi e7760 e6774)
private abbrev e7765 : Expr := (Expr.fvar 6 e7760)
private abbrev e7762 : Expr := (Expr.pi e7752 e7761)
private abbrev e7764 : Expr := (Expr.fvar 6 e7752)
private abbrev e7753 : Expr := (Expr.app e7474 e7)
private abbrev e7754 : Expr := (Expr.app e7753 e6785)
private abbrev e7755 : Expr := (Expr.app e7754 e6693)
private abbrev e7756 : Expr := (Expr.pi e7755 e6765)
private abbrev e7757 : Expr := (Expr.pi e7752 e7756)
private abbrev e7758 : Expr := (Expr.pi e6763 e7757)
private abbrev e7739 : Expr := (Expr.app e7414 e7)
private abbrev e7740 : Expr := (Expr.app e7739 e6782)
private abbrev e7741 : Expr := (Expr.app e7740 e5145)
private abbrev e7742 : Expr := (Expr.app e6753 e8)
private abbrev e7743 : Expr := (Expr.app e846 e7742)
private abbrev e7744 : Expr := (Expr.app e7743 e7)
private abbrev e7745 : Expr := (Expr.app e7744 e6785)
private abbrev e7746 : Expr := (Expr.app e7745 e6693)
private abbrev e7747 : Expr := (Expr.pi e7746 e6757)
private abbrev e7748 : Expr := (Expr.pi e7741 e7747)
private abbrev e7749 : Expr := (Expr.pi e6754 e7748)
private abbrev e7750 : Expr := (Expr.pi e6752 e7749)
private abbrev e5980 : Expr := (Expr.app e4965 e8)
private abbrev e6916 : Expr := (Expr.app e846 e5980)
private abbrev e6917 : Expr := (Expr.app e6916 e7)
private abbrev e6918 : Expr := (Expr.app e6917 e6782)
private abbrev e6919 : Expr := (Expr.app e6918 e5145)
private abbrev e7177 : Expr := (Expr.app e6687 e45)
private abbrev e7178 : Expr := (Expr.app e7177 e8)
private abbrev e7179 : Expr := (Expr.app e846 e7178)
private abbrev e7180 : Expr := (Expr.app e7179 e7)
private abbrev e7181 : Expr := (Expr.app e7180 e6785)
private abbrev e7182 : Expr := (Expr.app e7181 e6693)
private abbrev e7330 : Expr := (Expr.pi e7182 e6745)
private abbrev e7331 : Expr := (Expr.pi e6919 e7330)
private abbrev e7332 : Expr := (Expr.pi e6689 e7331)
private abbrev e7333 : Expr := (Expr.pi e4966 e7332)
private abbrev e7334 : Expr := (Expr.lam e1 e7333)
private abbrev e7766 : Expr := (Expr.app e7334 e4964)
private abbrev e7767 : Expr := (Expr.app e7334 e7)
private abbrev e7768 : Expr := (Expr.pi e7734 e7767)
private abbrev e7769 : Expr := (Expr.pi e1 e7768)
private abbrev e7770 : Expr := (Expr.pi e7766 e7769)
private abbrev e7335 : Expr := (Expr.app e6912 e7334)
private abbrev e7771 : Expr := (Expr.fvar 7 e5246)
private abbrev e7772 : Expr := (Expr.app e6778 e7771)
private abbrev e7790 : Expr := (Expr.pi e5246 e7669)
private abbrev e6937 : Expr := (Expr.app e846 e5246)
private abbrev e7773 : Expr := (Expr.app e6937 e7771)
private abbrev e7774 : Expr := (Expr.app e7773 e6782)
private abbrev e7775 : Expr := (Expr.app e7774 e5145)
private abbrev e7796 : Expr := (Expr.const 170 [Level.zero])
private abbrev e7797 : Expr := (Expr.app e7796 e50)
private abbrev e7798 : Expr := (Expr.app e7797 e45)
private abbrev e7799 : Expr := (Expr.app e7798 e5)
private abbrev e7800 : Expr := (Expr.pi e7799 e360)
private abbrev e7801 : Expr := (Expr.pi e45 e7800)
private abbrev e7802 : Expr := (Expr.pi e777 e7801)
private abbrev e7803 : Expr := (Expr.pi e21 e7802)
private abbrev e7804 : Expr := (Expr.pi e5 e7803)
private abbrev e7805 : Expr := (Expr.pi e9 e7804)
private abbrev e943 : Expr := (Expr.const 957 [Level.zero,Level.zero])
private abbrev e7806 : Expr := (Expr.pi e5246 e9)
private abbrev e7807 : Expr := (Expr.app e7796 e5246)
private abbrev e7808 : Expr := (Expr.app e7807 e45)
private abbrev e7809 : Expr := (Expr.app e7808 e5)
private abbrev e7810 : Expr := (Expr.pi e7809 e360)
private abbrev e7811 : Expr := (Expr.pi e5246 e7810)
private abbrev e7812 : Expr := (Expr.pi e777 e7811)
private abbrev e7813 : Expr := (Expr.pi e7806 e7812)
private abbrev e7814 : Expr := (Expr.pi e5246 e7813)
private abbrev e6941 : Expr := (Expr.app e943 e5246)
private abbrev e7815 : Expr := (Expr.app e5 e5145)
private abbrev e7816 : Expr := (Expr.app e7807 e5145)
private abbrev e7817 : Expr := (Expr.app e7816 e5)
private abbrev e7818 : Expr := (Expr.pi e7817 e360)
private abbrev e7819 : Expr := (Expr.pi e5246 e7818)
private abbrev e7820 : Expr := (Expr.pi e7815 e7819)
private abbrev e7821 : Expr := (Expr.pi e7806 e7820)
private abbrev e6942 : Expr := (Expr.app e6941 e5145)
private abbrev e7822 : Expr := (Expr.fvar 3 e5246)
private abbrev e7823 : Expr := (Expr.app e6778 e7822)
private abbrev e7838 : Expr := (Expr.pi e7823 e7669)
private abbrev e7824 : Expr := (Expr.app e846 e7823)
private abbrev e7832 : Expr := (Expr.fvar 4 e7823)
private abbrev e7833 : Expr := (Expr.app e7824 e7832)
private abbrev e7834 : Expr := (Expr.app e7833 e6785)
private abbrev e7835 : Expr := (Expr.app e7834 e6693)
private abbrev e7840 : Expr := (Expr.pi e7823 e9)
private abbrev e7828 : Expr := (Expr.app e6732 e7822)
private abbrev e7836 : Expr := (Expr.app e7828 e7832)
private abbrev e7837 : Expr := (Expr.pi e7835 e7836)
private abbrev e7839 : Expr := (Expr.fvar 5 e7835)
private abbrev e7825 : Expr := (Expr.app e7824 e5)
private abbrev e7826 : Expr := (Expr.app e7825 e6785)
private abbrev e7827 : Expr := (Expr.app e7826 e6693)
private abbrev e7829 : Expr := (Expr.app e7828 e7)
private abbrev e7830 : Expr := (Expr.pi e7827 e7829)
private abbrev e7831 : Expr := (Expr.pi e7823 e7830)
private abbrev e7189 : Expr := (Expr.app e6778 e7)
private abbrev e7190 : Expr := (Expr.app e846 e7189)
private abbrev e7191 : Expr := (Expr.app e7190 e5)
private abbrev e7192 : Expr := (Expr.app e7191 e6785)
private abbrev e7193 : Expr := (Expr.app e7192 e6693)
private abbrev e7336 : Expr := (Expr.app e6732 e8)
private abbrev e7337 : Expr := (Expr.app e7336 e7)
private abbrev e7338 : Expr := (Expr.pi e7193 e7337)
private abbrev e7339 : Expr := (Expr.pi e6779 e7338)
private abbrev e7340 : Expr := (Expr.lam e5246 e7339)
private abbrev e7841 : Expr := (Expr.app e7340 e5145)
private abbrev e7842 : Expr := (Expr.app e7340 e7)
private abbrev e7843 : Expr := (Expr.pi e7817 e7842)
private abbrev e7844 : Expr := (Expr.pi e5246 e7843)
private abbrev e7845 : Expr := (Expr.pi e7841 e7844)
private abbrev e7341 : Expr := (Expr.app e6942 e7340)
private abbrev e7859 : Expr := (Expr.pi e6785 e7669)
private abbrev e7198 : Expr := (Expr.app e846 e6785)
private abbrev e7846 : Expr := (Expr.fvar 7 e6785)
private abbrev e7847 : Expr := (Expr.app e7198 e7846)
private abbrev e7848 : Expr := (Expr.app e7847 e6785)
private abbrev e7849 : Expr := (Expr.app e7848 e6693)
private abbrev e7864 : Expr := (Expr.app e7796 e6785)
private abbrev e7865 : Expr := (Expr.app e7864 e45)
private abbrev e7866 : Expr := (Expr.app e7865 e5)
private abbrev e7867 : Expr := (Expr.pi e7866 e360)
private abbrev e7868 : Expr := (Expr.pi e6785 e7867)
private abbrev e7869 : Expr := (Expr.pi e777 e7868)
private abbrev e7870 : Expr := (Expr.pi e6786 e7869)
private abbrev e7871 : Expr := (Expr.pi e6785 e7870)
private abbrev e7202 : Expr := (Expr.app e943 e6785)
private abbrev e7872 : Expr := (Expr.app e5 e6693)
private abbrev e7873 : Expr := (Expr.app e7864 e6693)
private abbrev e7874 : Expr := (Expr.app e7873 e5)
private abbrev e7875 : Expr := (Expr.pi e7874 e360)
private abbrev e7876 : Expr := (Expr.pi e6785 e7875)
private abbrev e7877 : Expr := (Expr.pi e7872 e7876)
private abbrev e7878 : Expr := (Expr.pi e6786 e7877)
private abbrev e7203 : Expr := (Expr.app e7202 e6693)
private abbrev e7879 : Expr := (Expr.fvar 3 e6785)
private abbrev e7880 : Expr := (Expr.app e6733 e7879)
private abbrev e7342 : Expr := (Expr.app e6733 e5)
private abbrev e7343 : Expr := (Expr.lam e6785 e7342)
private abbrev e7881 : Expr := (Expr.app e7343 e6693)
private abbrev e7882 : Expr := (Expr.app e7343 e7)
private abbrev e7883 : Expr := (Expr.pi e7874 e7882)
private abbrev e7884 : Expr := (Expr.pi e6785 e7883)
private abbrev e7885 : Expr := (Expr.pi e7881 e7884)
private abbrev e7344 : Expr := (Expr.app e7203 e7343)
private abbrev e995 : Expr := (Expr.const 23 [])
private abbrev e7539 : Expr := (Expr.app e6791 e995)
private abbrev e7540 : Expr := (Expr.app e7344 e7539)
private abbrev e7886 : Expr := (Expr.app e7873 e7846)
private abbrev e7887 : Expr := (Expr.app e7343 e7846)
private abbrev e7888 : Expr := (Expr.pi e7886 e7887)
private abbrev e7850 : Expr := (Expr.app e7540 e7846)
private abbrev e7889 : Expr := (Expr.app e7796 e8)
private abbrev e7890 : Expr := (Expr.app e7889 e7)
private abbrev e7891 : Expr := (Expr.app e7890 e5)
private abbrev e7892 : Expr := (Expr.app e7796 e45)
private abbrev e7893 : Expr := (Expr.app e7892 e7)
private abbrev e7894 : Expr := (Expr.app e7893 e8)
private abbrev e7895 : Expr := (Expr.pi e7891 e7894)
private abbrev e7896 : Expr := (Expr.pi e7 e7895)
private abbrev e7897 : Expr := (Expr.pi e5 e7896)
private abbrev e7898 : Expr := (Expr.pi e9 e7897)
private abbrev e1010 : Expr := (Expr.const 964 [Level.zero])
private abbrev e7899 : Expr := (Expr.app e7864 e7)
private abbrev e7900 : Expr := (Expr.app e7899 e5)
private abbrev e7901 : Expr := (Expr.app e7899 e8)
private abbrev e7902 : Expr := (Expr.pi e7900 e7901)
private abbrev e7903 : Expr := (Expr.pi e6785 e7902)
private abbrev e7904 : Expr := (Expr.pi e6785 e7903)
private abbrev e7208 : Expr := (Expr.app e1010 e6785)
private abbrev e7905 : Expr := (Expr.app e7864 e7846)
private abbrev e7906 : Expr := (Expr.app e7905 e5)
private abbrev e7907 : Expr := (Expr.app e7899 e7846)
private abbrev e7908 : Expr := (Expr.pi e7906 e7907)
private abbrev e7909 : Expr := (Expr.pi e6785 e7908)
private abbrev e7851 : Expr := (Expr.app e7208 e7846)
private abbrev e7910 : Expr := (Expr.app e7905 e6693)
private abbrev e7911 : Expr := (Expr.pi e7910 e7886)
private abbrev e7852 : Expr := (Expr.app e7851 e6693)
private abbrev e7912 : Expr := (Expr.app e846 e8)
private abbrev e7913 : Expr := (Expr.app e7912 e7)
private abbrev e7914 : Expr := (Expr.app e7913 e8)
private abbrev e7915 : Expr := (Expr.app e7914 e5)
private abbrev e7916 : Expr := (Expr.app e7892 e8)
private abbrev e7917 : Expr := (Expr.app e7916 e7)
private abbrev e7918 : Expr := (Expr.pi e7915 e7917)
private abbrev e7919 : Expr := (Expr.pi e7 e7918)
private abbrev e7920 : Expr := (Expr.pi e5 e7919)
private abbrev e7921 : Expr := (Expr.pi e9 e7920)
private abbrev e1025 : Expr := (Expr.const 967 [Level.zero])
private abbrev e7922 : Expr := (Expr.app e7198 e7)
private abbrev e7923 : Expr := (Expr.app e7922 e6785)
private abbrev e7924 : Expr := (Expr.app e7923 e5)
private abbrev e7925 : Expr := (Expr.app e7864 e8)
private abbrev e7926 : Expr := (Expr.app e7925 e7)
private abbrev e7927 : Expr := (Expr.pi e7924 e7926)
private abbrev e7928 : Expr := (Expr.pi e6785 e7927)
private abbrev e7929 : Expr := (Expr.pi e6785 e7928)
private abbrev e7211 : Expr := (Expr.app e1025 e6785)
private abbrev e7930 : Expr := (Expr.app e7848 e5)
private abbrev e7931 : Expr := (Expr.app e7905 e7)
private abbrev e7932 : Expr := (Expr.pi e7930 e7931)
private abbrev e7933 : Expr := (Expr.pi e6785 e7932)
private abbrev e7853 : Expr := (Expr.app e7211 e7846)
private abbrev e7934 : Expr := (Expr.pi e7849 e7910)
private abbrev e7854 : Expr := (Expr.app e7853 e6693)
private abbrev e7860 : Expr := (Expr.fvar 8 e7849)
private abbrev e7861 : Expr := (Expr.app e7854 e7860)
private abbrev e7862 : Expr := (Expr.app e7852 e7861)
private abbrev e7863 : Expr := (Expr.app e7850 e7862)
private abbrev e7935 : Expr := (Expr.pi e7849 e7887)
private abbrev e7855 : Expr := (Expr.app e7854 e5)
private abbrev e7856 : Expr := (Expr.app e7852 e7855)
private abbrev e7857 : Expr := (Expr.app e7850 e7856)
private abbrev e7858 : Expr := (Expr.lam e7849 e7857)
private abbrev e7199 : Expr := (Expr.app e7198 e5)
private abbrev e7200 : Expr := (Expr.app e7199 e6785)
private abbrev e7201 : Expr := (Expr.app e7200 e6693)
private abbrev e7936 : Expr := (Expr.pi e7201 e7882)
private abbrev e7937 : Expr := (Expr.pi e6785 e7936)
private abbrev e7541 : Expr := (Expr.app e7540 e7)
private abbrev e7209 : Expr := (Expr.app e7208 e7)
private abbrev e7210 : Expr := (Expr.app e7209 e6693)
private abbrev e7212 : Expr := (Expr.app e7211 e7)
private abbrev e7213 : Expr := (Expr.app e7212 e6693)
private abbrev e7214 : Expr := (Expr.app e7213 e5)
private abbrev e7215 : Expr := (Expr.app e7210 e7214)
private abbrev e7542 : Expr := (Expr.app e7541 e7215)
private abbrev e7543 : Expr := (Expr.lam e7201 e7542)
private abbrev e7544 : Expr := (Expr.lam e6785 e7543)
private abbrev e7938 : Expr := (Expr.app e6733 e7)
private abbrev e7939 : Expr := (Expr.pi e7201 e7938)
private abbrev e7940 : Expr := (Expr.pi e6785 e7939)
private abbrev e7945 : Expr := (Expr.app e7343 e7879)
private abbrev e7941 : Expr := (Expr.app e7198 e7879)
private abbrev e7942 : Expr := (Expr.app e7941 e6785)
private abbrev e7943 : Expr := (Expr.app e7942 e6693)
private abbrev e7946 : Expr := (Expr.pi e7943 e7945)
private abbrev e7944 : Expr := (Expr.pi e7943 e7880)
private abbrev e7947 : Expr := (Expr.fvar 4 e7943)
private abbrev e7545 : Expr := (Expr.app e7341 e7544)
private abbrev e7948 : Expr := (Expr.app e7816 e7771)
private abbrev e7949 : Expr := (Expr.app e7340 e7771)
private abbrev e7950 : Expr := (Expr.pi e7948 e7949)
private abbrev e7776 : Expr := (Expr.app e7545 e7771)
private abbrev e7951 : Expr := (Expr.app e7807 e7)
private abbrev e7952 : Expr := (Expr.app e7951 e5)
private abbrev e7953 : Expr := (Expr.app e7951 e8)
private abbrev e7954 : Expr := (Expr.pi e7952 e7953)
private abbrev e7955 : Expr := (Expr.pi e5246 e7954)
private abbrev e7956 : Expr := (Expr.pi e5246 e7955)
private abbrev e6992 : Expr := (Expr.app e1010 e5246)
private abbrev e7957 : Expr := (Expr.app e7807 e7771)
private abbrev e7958 : Expr := (Expr.app e7957 e5)
private abbrev e7959 : Expr := (Expr.app e7951 e7771)
private abbrev e7960 : Expr := (Expr.pi e7958 e7959)
private abbrev e7961 : Expr := (Expr.pi e5246 e7960)
private abbrev e7777 : Expr := (Expr.app e6992 e7771)
private abbrev e7962 : Expr := (Expr.app e7957 e5145)
private abbrev e7963 : Expr := (Expr.pi e7962 e7948)
private abbrev e7778 : Expr := (Expr.app e7777 e5145)
private abbrev e6938 : Expr := (Expr.app e6937 e7)
private abbrev e7964 : Expr := (Expr.app e6938 e5246)
private abbrev e7965 : Expr := (Expr.app e7964 e5)
private abbrev e7966 : Expr := (Expr.app e7807 e8)
private abbrev e7967 : Expr := (Expr.app e7966 e7)
private abbrev e7968 : Expr := (Expr.pi e7965 e7967)
private abbrev e7969 : Expr := (Expr.pi e5246 e7968)
private abbrev e7970 : Expr := (Expr.pi e5246 e7969)
private abbrev e6995 : Expr := (Expr.app e1025 e5246)
private abbrev e7971 : Expr := (Expr.app e7773 e5246)
private abbrev e7972 : Expr := (Expr.app e7971 e5)
private abbrev e7973 : Expr := (Expr.app e7957 e7)
private abbrev e7974 : Expr := (Expr.pi e7972 e7973)
private abbrev e7975 : Expr := (Expr.pi e5246 e7974)
private abbrev e7779 : Expr := (Expr.app e6995 e7771)
private abbrev e7976 : Expr := (Expr.app e7971 e5145)
private abbrev e7977 : Expr := (Expr.pi e7976 e7962)
private abbrev e7780 : Expr := (Expr.app e7779 e5145)
private abbrev e7791 : Expr := (Expr.fvar 9 e7775)
private abbrev e7792 : Expr := (Expr.app e7780 e7791)
private abbrev e7793 : Expr := (Expr.app e7778 e7792)
private abbrev e7794 : Expr := (Expr.app e7776 e7793)
private abbrev e7978 : Expr := (Expr.app e846 e7772)
private abbrev e7979 : Expr := (Expr.app e7978 e5)
private abbrev e7980 : Expr := (Expr.app e7979 e6785)
private abbrev e7981 : Expr := (Expr.app e7980 e6693)
private abbrev e7982 : Expr := (Expr.app e6732 e7771)
private abbrev e7983 : Expr := (Expr.app e7982 e7)
private abbrev e7984 : Expr := (Expr.pi e7981 e7983)
private abbrev e7985 : Expr := (Expr.pi e7772 e7984)
private abbrev e7787 : Expr := (Expr.fvar 8 e7772)
private abbrev e7986 : Expr := (Expr.app e7978 e7787)
private abbrev e7987 : Expr := (Expr.app e7986 e6785)
private abbrev e7988 : Expr := (Expr.app e7987 e6693)
private abbrev e7989 : Expr := (Expr.app e7982 e7787)
private abbrev e7990 : Expr := (Expr.pi e7988 e7989)
private abbrev e7795 : Expr := (Expr.app e7794 e7787)
private abbrev e7991 : Expr := (Expr.pi e7775 e7990)
private abbrev e7781 : Expr := (Expr.app e7780 e5)
private abbrev e7782 : Expr := (Expr.app e7778 e7781)
private abbrev e7783 : Expr := (Expr.app e7776 e7782)
private abbrev e7788 : Expr := (Expr.app e7783 e7787)
private abbrev e7789 : Expr := (Expr.lam e7775 e7788)
private abbrev e7992 : Expr := (Expr.app e7978 e7)
private abbrev e7993 : Expr := (Expr.app e7992 e6785)
private abbrev e7994 : Expr := (Expr.app e7993 e6693)
private abbrev e7995 : Expr := (Expr.app e7982 e8)
private abbrev e7996 : Expr := (Expr.pi e7994 e7995)
private abbrev e7997 : Expr := (Expr.pi e7775 e7996)
private abbrev e7998 : Expr := (Expr.pi e7772 e7997)
private abbrev e7784 : Expr := (Expr.app e7783 e7)
private abbrev e7785 : Expr := (Expr.lam e7775 e7784)
private abbrev e7786 : Expr := (Expr.lam e7772 e7785)
private abbrev e6939 : Expr := (Expr.app e6938 e6782)
private abbrev e6940 : Expr := (Expr.app e6939 e5145)
private abbrev e7999 : Expr := (Expr.app e6778 e8)
private abbrev e8000 : Expr := (Expr.app e846 e7999)
private abbrev e8001 : Expr := (Expr.app e8000 e7)
private abbrev e8002 : Expr := (Expr.app e8001 e6785)
private abbrev e8003 : Expr := (Expr.app e8002 e6693)
private abbrev e8004 : Expr := (Expr.app e6732 e45)
private abbrev e8005 : Expr := (Expr.app e8004 e8)
private abbrev e8006 : Expr := (Expr.pi e8003 e8005)
private abbrev e8007 : Expr := (Expr.pi e6940 e8006)
private abbrev e8008 : Expr := (Expr.pi e6779 e8007)
private abbrev e8009 : Expr := (Expr.pi e5246 e8008)
private abbrev e7546 : Expr := (Expr.app e7545 e8)
private abbrev e6993 : Expr := (Expr.app e6992 e8)
private abbrev e6994 : Expr := (Expr.app e6993 e5145)
private abbrev e6996 : Expr := (Expr.app e6995 e8)
private abbrev e6997 : Expr := (Expr.app e6996 e5145)
private abbrev e6998 : Expr := (Expr.app e6997 e5)
private abbrev e6999 : Expr := (Expr.app e6994 e6998)
private abbrev e7547 : Expr := (Expr.app e7546 e6999)
private abbrev e7548 : Expr := (Expr.app e7547 e7)
private abbrev e7549 : Expr := (Expr.lam e6940 e7548)
private abbrev e7550 : Expr := (Expr.lam e6779 e7549)
private abbrev e7551 : Expr := (Expr.lam e5246 e7550)
private abbrev e7552 : Expr := (Expr.app e7335 e7551)
private abbrev e8010 : Expr := (Expr.app e7733 e6751)
private abbrev e8011 : Expr := (Expr.app e7334 e6751)
private abbrev e8012 : Expr := (Expr.pi e8010 e8011)
private abbrev e7553 : Expr := (Expr.app e7552 e6751)
private abbrev e8013 : Expr := (Expr.app e576 e8)
private abbrev e8014 : Expr := (Expr.app e8013 e7)
private abbrev e8015 : Expr := (Expr.app e8014 e5)
private abbrev e8016 : Expr := (Expr.app e576 e45)
private abbrev e8017 : Expr := (Expr.app e8016 e7)
private abbrev e8018 : Expr := (Expr.app e8017 e8)
private abbrev e8019 : Expr := (Expr.pi e8015 e8018)
private abbrev e8020 : Expr := (Expr.pi e7 e8019)
private abbrev e8021 : Expr := (Expr.pi e5 e8020)
private abbrev e8022 : Expr := (Expr.pi e0 e8021)
private abbrev e1051 : Expr := (Expr.const 964 [(Level.succ Level.zero)])
private abbrev e2974 : Expr := (Expr.app e839 e7)
private abbrev e2975 : Expr := (Expr.app e2974 e5)
private abbrev e8023 : Expr := (Expr.app e2974 e8)
private abbrev e8024 : Expr := (Expr.pi e2975 e8023)
private abbrev e8025 : Expr := (Expr.pi e1 e8024)
private abbrev e8026 : Expr := (Expr.pi e1 e8025)
private abbrev e1052 : Expr := (Expr.app e1051 e1)
private abbrev e8027 : Expr := (Expr.app e7412 e5)
private abbrev e8028 : Expr := (Expr.app e2974 e6751)
private abbrev e8029 : Expr := (Expr.pi e8027 e8028)
private abbrev e8030 : Expr := (Expr.pi e1 e8029)
private abbrev e7437 : Expr := (Expr.app e1052 e6751)
private abbrev e8031 : Expr := (Expr.pi e7435 e8010)
private abbrev e7438 : Expr := (Expr.app e7437 e4964)
private abbrev e7712 : Expr := (Expr.fvar 7 e7435)
private abbrev e7713 : Expr := (Expr.app e7438 e7712)
private abbrev e7714 : Expr := (Expr.app e7553 e7713)
private abbrev e7715 : Expr := (Expr.app e7714 e6762)
private abbrev e7716 : Expr := (Expr.app e7715 e6773)
private abbrev e8032 : Expr := (Expr.pi e7435 e7762)
private abbrev e7439 : Expr := (Expr.app e7438 e5)
private abbrev e7554 : Expr := (Expr.app e7553 e7439)
private abbrev e7555 : Expr := (Expr.app e7554 e6762)
private abbrev e7556 : Expr := (Expr.app e7555 e6773)
private abbrev e7557 : Expr := (Expr.lam e7435 e7556)
private abbrev e8033 : Expr := (Expr.app e7751 e8)
private abbrev e8034 : Expr := (Expr.app e6778 e45)
private abbrev e8035 : Expr := (Expr.app e7510 e8034)
private abbrev e8036 : Expr := (Expr.app e8035 e8)
private abbrev e8037 : Expr := (Expr.pi e8036 e6774)
private abbrev e8038 : Expr := (Expr.pi e8033 e8037)
private abbrev e8039 : Expr := (Expr.pi e7435 e8038)
private abbrev e8040 : Expr := (Expr.lam e6779 e8039)
private abbrev e8041 : Expr := (Expr.lam e6782 e8040)
private abbrev e8042 : Expr := (Expr.app e8041 e5145)
private abbrev e8043 : Expr := (Expr.app e7759 e8)
private abbrev e8044 : Expr := (Expr.pi e8043 e6774)
private abbrev e8045 : Expr := (Expr.pi e7752 e8044)
private abbrev e8046 : Expr := (Expr.pi e7435 e8045)
private abbrev e8047 : Expr := (Expr.lam e6785 e8046)
private abbrev e8048 : Expr := (Expr.app e8047 e6693)
private abbrev e7558 : Expr := (Expr.app e7522 e7557)
private abbrev e8049 : Expr := (Expr.fvar 8 e1)
private abbrev e8050 : Expr := (Expr.app e5016 e8049)
private abbrev e8231 : Expr := (Expr.pi e8050 e9)
private abbrev e8051 : Expr := (Expr.app e6687 e8049)
private abbrev e8159 : Expr := (Expr.fvar 9 e8050)
private abbrev e8160 : Expr := (Expr.app e8051 e8159)
private abbrev e8276 : Expr := (Expr.app e4965 e8049)
private abbrev e8277 : Expr := (Expr.pi e8276 e9)
private abbrev e8053 : Expr := (Expr.app e6682 e8049)
private abbrev e8278 : Expr := (Expr.app e5095 e8049)
private abbrev e8279 : Expr := (Expr.app e5100 e8049)
private abbrev e8161 : Expr := (Expr.app e8053 e8159)
private abbrev e8055 : Expr := (Expr.app e37 e8049)
private abbrev e8056 : Expr := (Expr.app e7412 e8055)
private abbrev e8325 : Expr := (Expr.app e5 e8055)
private abbrev e8326 : Expr := (Expr.app e839 e8055)
private abbrev e8327 : Expr := (Expr.app e8326 e5)
private abbrev e8328 : Expr := (Expr.pi e8327 e360)
private abbrev e8329 : Expr := (Expr.pi e1 e8328)
private abbrev e8330 : Expr := (Expr.pi e8325 e8329)
private abbrev e8331 : Expr := (Expr.pi e28 e8330)
private abbrev e8057 : Expr := (Expr.app e899 e8055)
private abbrev e8332 : Expr := (Expr.fvar 12 e1)
private abbrev e8333 : Expr := (Expr.app e4965 e8332)
private abbrev e8366 : Expr := (Expr.app e5016 e8332)
private abbrev e8367 : Expr := (Expr.pi e8366 e9)
private abbrev e8334 : Expr := (Expr.app e6687 e8332)
private abbrev e8352 : Expr := (Expr.fvar 13 e8333)
private abbrev e8368 : Expr := (Expr.app e5095 e8332)
private abbrev e8369 : Expr := (Expr.app e5100 e8332)
private abbrev e8353 : Expr := (Expr.app e8334 e8352)
private abbrev e8377 : Expr := (Expr.pi e8333 e7669)
private abbrev e8336 : Expr := (Expr.app e846 e8333)
private abbrev e8354 : Expr := (Expr.app e8336 e8352)
private abbrev e8058 : Expr := (Expr.app e5016 e8055)
private abbrev e8378 : Expr := (Expr.pi e8058 e9)
private abbrev e8355 : Expr := (Expr.app e8354 e8058)
private abbrev e8379 : Expr := (Expr.pi e8050 e8058)
private abbrev e8060 : Expr := (Expr.app e5156 e8049)
private abbrev e8162 : Expr := (Expr.app e8060 e8159)
private abbrev e8356 : Expr := (Expr.app e8355 e8162)
private abbrev e8381 : Expr := (Expr.pi e8353 e7669)
private abbrev e8357 : Expr := (Expr.app e846 e8353)
private abbrev e8370 : Expr := (Expr.fvar 14 e8353)
private abbrev e8371 : Expr := (Expr.app e8357 e8370)
private abbrev e8063 : Expr := (Expr.app e6687 e8055)
private abbrev e8164 : Expr := (Expr.app e8063 e8162)
private abbrev e8382 : Expr := (Expr.pi e8164 e9)
private abbrev e8372 : Expr := (Expr.app e8371 e8164)
private abbrev e8052 : Expr := (Expr.app e8051 e5)
private abbrev e8383 : Expr := (Expr.app e6686 e8049)
private abbrev e8384 : Expr := (Expr.app e8383 e7)
private abbrev e8385 : Expr := (Expr.app e8060 e8)
private abbrev e8386 : Expr := (Expr.app e8063 e8385)
private abbrev e8387 : Expr := (Expr.pi e8384 e8386)
private abbrev e8388 : Expr := (Expr.pi e8052 e8387)
private abbrev e8389 : Expr := (Expr.pi e8050 e8388)
private abbrev e8067 : Expr := (Expr.app e6698 e8049)
private abbrev e8390 : Expr := (Expr.app e8383 e8159)
private abbrev e8391 : Expr := (Expr.pi e8390 e8164)
private abbrev e8392 : Expr := (Expr.pi e8160 e8391)
private abbrev e8166 : Expr := (Expr.app e8067 e8159)
private abbrev e8232 : Expr := (Expr.fvar 10 e8160)
private abbrev e8233 : Expr := (Expr.app e8166 e8232)
private abbrev e8280 : Expr := (Expr.fvar 11 e8161)
private abbrev e8393 : Expr := (Expr.app e8053 e5)
private abbrev e8394 : Expr := (Expr.lam e8276 e8393)
private abbrev e8395 : Expr := (Expr.app e8394 e8159)
private abbrev e8281 : Expr := (Expr.app e8233 e8280)
private abbrev e8373 : Expr := (Expr.app e8372 e8281)
private abbrev e8335 : Expr := (Expr.app e8334 e5)
private abbrev e8397 : Expr := (Expr.pi e8335 e9)
private abbrev e8398 : Expr := (Expr.pi e8333 e8397)
private abbrev e8345 : Expr := (Expr.app e6731 e8332)
private abbrev e8399 : Expr := (Expr.pi e8353 e9)
private abbrev e8361 : Expr := (Expr.app e8345 e8352)
private abbrev e8374 : Expr := (Expr.app e8361 e8370)
private abbrev e8375 : Expr := (Expr.pi e8373 e8374)
private abbrev e8396 : Expr := (Expr.fvar 15 e8373)
private abbrev e8376 : Expr := (Expr.pi e8356 e8375)
private abbrev e8380 : Expr := (Expr.fvar 15 e8356)
private abbrev e8358 : Expr := (Expr.app e8357 e7)
private abbrev e8359 : Expr := (Expr.app e8358 e8164)
private abbrev e8360 : Expr := (Expr.app e8359 e8281)
private abbrev e8362 : Expr := (Expr.app e8361 e8)
private abbrev e8363 : Expr := (Expr.pi e8360 e8362)
private abbrev e8364 : Expr := (Expr.pi e8356 e8363)
private abbrev e8365 : Expr := (Expr.pi e8353 e8364)
private abbrev e8337 : Expr := (Expr.app e8336 e7)
private abbrev e8338 : Expr := (Expr.app e8337 e8058)
private abbrev e8339 : Expr := (Expr.app e8338 e8162)
private abbrev e8340 : Expr := (Expr.app e8334 e8)
private abbrev e8341 : Expr := (Expr.app e846 e8340)
private abbrev e8342 : Expr := (Expr.app e8341 e7)
private abbrev e8343 : Expr := (Expr.app e8342 e8164)
private abbrev e8344 : Expr := (Expr.app e8343 e8281)
private abbrev e8346 : Expr := (Expr.app e8345 e45)
private abbrev e8347 : Expr := (Expr.app e8346 e8)
private abbrev e8348 : Expr := (Expr.pi e8344 e8347)
private abbrev e8349 : Expr := (Expr.pi e8339 e8348)
private abbrev e8350 : Expr := (Expr.pi e8335 e8349)
private abbrev e8351 : Expr := (Expr.pi e8333 e8350)
private abbrev e8059 : Expr := (Expr.app e6917 e8058)
private abbrev e8163 : Expr := (Expr.app e8059 e8162)
private abbrev e8165 : Expr := (Expr.app e7180 e8164)
private abbrev e8282 : Expr := (Expr.app e8165 e8281)
private abbrev e8283 : Expr := (Expr.pi e8282 e6745)
private abbrev e8284 : Expr := (Expr.pi e8163 e8283)
private abbrev e8285 : Expr := (Expr.pi e6689 e8284)
private abbrev e8286 : Expr := (Expr.pi e4966 e8285)
private abbrev e8287 : Expr := (Expr.lam e1 e8286)
private abbrev e8400 : Expr := (Expr.app e8287 e8055)
private abbrev e8401 : Expr := (Expr.app e8287 e7)
private abbrev e8402 : Expr := (Expr.pi e8327 e8401)
private abbrev e8403 : Expr := (Expr.pi e1 e8402)
private abbrev e8404 : Expr := (Expr.pi e8400 e8403)
private abbrev e8288 : Expr := (Expr.app e8057 e8287)
private abbrev e8078 : Expr := (Expr.app e4965 e8055)
private abbrev e8405 : Expr := (Expr.fvar 12 e8078)
private abbrev e8421 : Expr := (Expr.app e5095 e8055)
private abbrev e8422 : Expr := (Expr.app e5100 e8055)
private abbrev e8406 : Expr := (Expr.app e8063 e8405)
private abbrev e8426 : Expr := (Expr.pi e8078 e7669)
private abbrev e8080 : Expr := (Expr.app e846 e8078)
private abbrev e8407 : Expr := (Expr.app e8080 e8405)
private abbrev e8408 : Expr := (Expr.app e8407 e8058)
private abbrev e8409 : Expr := (Expr.app e8408 e8162)
private abbrev e8432 : Expr := (Expr.pi e8078 e9)
private abbrev e8433 : Expr := (Expr.app e7796 e8078)
private abbrev e8434 : Expr := (Expr.app e8433 e45)
private abbrev e8435 : Expr := (Expr.app e8434 e5)
private abbrev e8436 : Expr := (Expr.pi e8435 e360)
private abbrev e8437 : Expr := (Expr.pi e8078 e8436)
private abbrev e8438 : Expr := (Expr.pi e777 e8437)
private abbrev e8439 : Expr := (Expr.pi e8432 e8438)
private abbrev e8440 : Expr := (Expr.pi e8078 e8439)
private abbrev e8085 : Expr := (Expr.app e943 e8078)
private abbrev e8441 : Expr := (Expr.app e5 e8162)
private abbrev e8442 : Expr := (Expr.app e8433 e8162)
private abbrev e8443 : Expr := (Expr.app e8442 e5)
private abbrev e8444 : Expr := (Expr.pi e8443 e360)
private abbrev e8445 : Expr := (Expr.pi e8078 e8444)
private abbrev e8446 : Expr := (Expr.pi e8441 e8445)
private abbrev e8447 : Expr := (Expr.pi e8432 e8446)
private abbrev e8177 : Expr := (Expr.app e8085 e8162)
private abbrev e8461 : Expr := (Expr.pi e8406 e7669)
private abbrev e8448 : Expr := (Expr.app e846 e8406)
private abbrev e8423 : Expr := (Expr.fvar 13 e8406)
private abbrev e8456 : Expr := (Expr.app e8448 e8423)
private abbrev e8457 : Expr := (Expr.app e8456 e8164)
private abbrev e8458 : Expr := (Expr.app e8457 e8281)
private abbrev e8079 : Expr := (Expr.app e8063 e5)
private abbrev e8463 : Expr := (Expr.pi e8079 e9)
private abbrev e8464 : Expr := (Expr.pi e8078 e8463)
private abbrev e8097 : Expr := (Expr.app e6731 e8055)
private abbrev e8465 : Expr := (Expr.pi e8406 e9)
private abbrev e8452 : Expr := (Expr.app e8097 e8405)
private abbrev e8459 : Expr := (Expr.app e8452 e8423)
private abbrev e8460 : Expr := (Expr.pi e8458 e8459)
private abbrev e8462 : Expr := (Expr.fvar 14 e8458)
private abbrev e8449 : Expr := (Expr.app e8448 e5)
private abbrev e8450 : Expr := (Expr.app e8449 e8164)
private abbrev e8451 : Expr := (Expr.app e8450 e8281)
private abbrev e8453 : Expr := (Expr.app e8452 e7)
private abbrev e8454 : Expr := (Expr.pi e8451 e8453)
private abbrev e8455 : Expr := (Expr.pi e8406 e8454)
private abbrev e8087 : Expr := (Expr.app e8063 e7)
private abbrev e8088 : Expr := (Expr.app e846 e8087)
private abbrev e8089 : Expr := (Expr.app e8088 e5)
private abbrev e8178 : Expr := (Expr.app e8089 e8164)
private abbrev e8289 : Expr := (Expr.app e8178 e8281)
private abbrev e8098 : Expr := (Expr.app e8097 e8)
private abbrev e8099 : Expr := (Expr.app e8098 e7)
private abbrev e8290 : Expr := (Expr.pi e8289 e8099)
private abbrev e8291 : Expr := (Expr.pi e8079 e8290)
private abbrev e8292 : Expr := (Expr.lam e8078 e8291)
private abbrev e8466 : Expr := (Expr.app e8292 e8162)
private abbrev e8467 : Expr := (Expr.app e8292 e7)
private abbrev e8468 : Expr := (Expr.pi e8443 e8467)
private abbrev e8469 : Expr := (Expr.pi e8078 e8468)
private abbrev e8470 : Expr := (Expr.pi e8466 e8469)
private abbrev e8293 : Expr := (Expr.app e8177 e8292)
private abbrev e8484 : Expr := (Expr.pi e8164 e7669)
private abbrev e8186 : Expr := (Expr.app e846 e8164)
private abbrev e8471 : Expr := (Expr.fvar 12 e8164)
private abbrev e8472 : Expr := (Expr.app e8186 e8471)
private abbrev e8473 : Expr := (Expr.app e8472 e8164)
private abbrev e8474 : Expr := (Expr.app e8473 e8281)
private abbrev e8489 : Expr := (Expr.app e7796 e8164)
private abbrev e8490 : Expr := (Expr.app e8489 e45)
private abbrev e8491 : Expr := (Expr.app e8490 e5)
private abbrev e8492 : Expr := (Expr.pi e8491 e360)
private abbrev e8493 : Expr := (Expr.pi e8164 e8492)
private abbrev e8494 : Expr := (Expr.pi e777 e8493)
private abbrev e8495 : Expr := (Expr.pi e8382 e8494)
private abbrev e8496 : Expr := (Expr.pi e8164 e8495)
private abbrev e8190 : Expr := (Expr.app e943 e8164)
private abbrev e8497 : Expr := (Expr.app e5 e8281)
private abbrev e8498 : Expr := (Expr.app e8489 e8281)
private abbrev e8499 : Expr := (Expr.app e8498 e5)
private abbrev e8500 : Expr := (Expr.pi e8499 e360)
private abbrev e8501 : Expr := (Expr.pi e8164 e8500)
private abbrev e8502 : Expr := (Expr.pi e8497 e8501)
private abbrev e8503 : Expr := (Expr.pi e8382 e8502)
private abbrev e8295 : Expr := (Expr.app e8190 e8281)
private abbrev e8192 : Expr := (Expr.app e8097 e8162)
private abbrev e8504 : Expr := (Expr.fvar 10 e8164)
private abbrev e8505 : Expr := (Expr.app e8192 e8504)
private abbrev e8193 : Expr := (Expr.app e8192 e5)
private abbrev e8194 : Expr := (Expr.lam e8164 e8193)
private abbrev e8506 : Expr := (Expr.app e8194 e8281)
private abbrev e8507 : Expr := (Expr.app e8194 e7)
private abbrev e8508 : Expr := (Expr.pi e8499 e8507)
private abbrev e8509 : Expr := (Expr.pi e8164 e8508)
private abbrev e8510 : Expr := (Expr.pi e8506 e8509)
private abbrev e8296 : Expr := (Expr.app e8295 e8194)
private abbrev e7564 : Expr := (Expr.fvar 7 e6742)
private abbrev e8054 : Expr := (Expr.app e8053 e7)
private abbrev e8511 : Expr := (Expr.app e8097 e8385)
private abbrev e8512 : Expr := (Expr.app e8067 e8)
private abbrev e8513 : Expr := (Expr.app e8512 e7)
private abbrev e8514 : Expr := (Expr.app e8513 e5)
private abbrev e8515 : Expr := (Expr.app e8511 e8514)
private abbrev e8516 : Expr := (Expr.pi e8054 e8515)
private abbrev e8517 : Expr := (Expr.pi e8052 e8516)
private abbrev e8518 : Expr := (Expr.pi e8050 e8517)
private abbrev e8116 : Expr := (Expr.app e7564 e8049)
private abbrev e8519 : Expr := (Expr.app e8166 e7)
private abbrev e8520 : Expr := (Expr.app e8519 e5)
private abbrev e8521 : Expr := (Expr.app e8192 e8520)
private abbrev e8522 : Expr := (Expr.pi e8161 e8521)
private abbrev e8523 : Expr := (Expr.pi e8160 e8522)
private abbrev e8196 : Expr := (Expr.app e8116 e8159)
private abbrev e8524 : Expr := (Expr.app e8233 e5)
private abbrev e8525 : Expr := (Expr.app e8192 e8524)
private abbrev e8526 : Expr := (Expr.pi e8161 e8525)
private abbrev e8251 : Expr := (Expr.app e8196 e8232)
private abbrev e8527 : Expr := (Expr.app e8192 e8281)
private abbrev e8297 : Expr := (Expr.app e8251 e8280)
private abbrev e8298 : Expr := (Expr.app e8296 e8297)
private abbrev e8528 : Expr := (Expr.app e8498 e8471)
private abbrev e8529 : Expr := (Expr.app e8194 e8471)
private abbrev e8530 : Expr := (Expr.pi e8528 e8529)
private abbrev e8475 : Expr := (Expr.app e8298 e8471)
private abbrev e8531 : Expr := (Expr.app e8489 e7)
private abbrev e8532 : Expr := (Expr.app e8531 e5)
private abbrev e8533 : Expr := (Expr.app e8531 e8)
private abbrev e8534 : Expr := (Expr.pi e8532 e8533)
private abbrev e8535 : Expr := (Expr.pi e8164 e8534)
private abbrev e8536 : Expr := (Expr.pi e8164 e8535)
private abbrev e8201 : Expr := (Expr.app e1010 e8164)
private abbrev e8537 : Expr := (Expr.app e8489 e8471)
private abbrev e8538 : Expr := (Expr.app e8537 e5)
private abbrev e8539 : Expr := (Expr.app e8531 e8471)
private abbrev e8540 : Expr := (Expr.pi e8538 e8539)
private abbrev e8541 : Expr := (Expr.pi e8164 e8540)
private abbrev e8476 : Expr := (Expr.app e8201 e8471)
private abbrev e8542 : Expr := (Expr.app e8537 e8281)
private abbrev e8543 : Expr := (Expr.pi e8542 e8528)
private abbrev e8477 : Expr := (Expr.app e8476 e8281)
private abbrev e8544 : Expr := (Expr.app e8186 e7)
private abbrev e8545 : Expr := (Expr.app e8544 e8164)
private abbrev e8546 : Expr := (Expr.app e8545 e5)
private abbrev e8547 : Expr := (Expr.app e8489 e8)
private abbrev e8548 : Expr := (Expr.app e8547 e7)
private abbrev e8549 : Expr := (Expr.pi e8546 e8548)
private abbrev e8550 : Expr := (Expr.pi e8164 e8549)
private abbrev e8551 : Expr := (Expr.pi e8164 e8550)
private abbrev e8204 : Expr := (Expr.app e1025 e8164)
private abbrev e8552 : Expr := (Expr.app e8473 e5)
private abbrev e8553 : Expr := (Expr.app e8537 e7)
private abbrev e8554 : Expr := (Expr.pi e8552 e8553)
private abbrev e8555 : Expr := (Expr.pi e8164 e8554)
private abbrev e8478 : Expr := (Expr.app e8204 e8471)
private abbrev e8556 : Expr := (Expr.pi e8474 e8542)
private abbrev e8479 : Expr := (Expr.app e8478 e8281)
private abbrev e8485 : Expr := (Expr.fvar 13 e8474)
private abbrev e8486 : Expr := (Expr.app e8479 e8485)
private abbrev e8487 : Expr := (Expr.app e8477 e8486)
private abbrev e8488 : Expr := (Expr.app e8475 e8487)
private abbrev e8557 : Expr := (Expr.pi e8474 e8529)
private abbrev e8480 : Expr := (Expr.app e8479 e5)
private abbrev e8481 : Expr := (Expr.app e8477 e8480)
private abbrev e8482 : Expr := (Expr.app e8475 e8481)
private abbrev e8483 : Expr := (Expr.lam e8474 e8482)
private abbrev e8187 : Expr := (Expr.app e8186 e5)
private abbrev e8188 : Expr := (Expr.app e8187 e8164)
private abbrev e8294 : Expr := (Expr.app e8188 e8281)
private abbrev e8558 : Expr := (Expr.pi e8294 e8507)
private abbrev e8559 : Expr := (Expr.pi e8164 e8558)
private abbrev e8299 : Expr := (Expr.app e8298 e7)
private abbrev e8202 : Expr := (Expr.app e8201 e7)
private abbrev e8300 : Expr := (Expr.app e8202 e8281)
private abbrev e8205 : Expr := (Expr.app e8204 e7)
private abbrev e8301 : Expr := (Expr.app e8205 e8281)
private abbrev e8302 : Expr := (Expr.app e8301 e5)
private abbrev e8303 : Expr := (Expr.app e8300 e8302)
private abbrev e8304 : Expr := (Expr.app e8299 e8303)
private abbrev e8305 : Expr := (Expr.lam e8294 e8304)
private abbrev e8306 : Expr := (Expr.lam e8164 e8305)
private abbrev e8560 : Expr := (Expr.app e8192 e7)
private abbrev e8561 : Expr := (Expr.pi e8294 e8560)
private abbrev e8562 : Expr := (Expr.pi e8164 e8561)
private abbrev e8563 : Expr := (Expr.app e8192 e8471)
private abbrev e8564 : Expr := (Expr.pi e8474 e8563)
private abbrev e8307 : Expr := (Expr.app e8293 e8306)
private abbrev e8565 : Expr := (Expr.app e8442 e8405)
private abbrev e8566 : Expr := (Expr.app e8292 e8405)
private abbrev e8567 : Expr := (Expr.pi e8565 e8566)
private abbrev e8410 : Expr := (Expr.app e8307 e8405)
private abbrev e8568 : Expr := (Expr.app e8433 e7)
private abbrev e8569 : Expr := (Expr.app e8568 e5)
private abbrev e8570 : Expr := (Expr.app e8568 e8)
private abbrev e8571 : Expr := (Expr.pi e8569 e8570)
private abbrev e8572 : Expr := (Expr.pi e8078 e8571)
private abbrev e8573 : Expr := (Expr.pi e8078 e8572)
private abbrev e8135 : Expr := (Expr.app e1010 e8078)
private abbrev e8574 : Expr := (Expr.app e8433 e8405)
private abbrev e8575 : Expr := (Expr.app e8574 e5)
private abbrev e8576 : Expr := (Expr.app e8568 e8405)
private abbrev e8577 : Expr := (Expr.pi e8575 e8576)
private abbrev e8578 : Expr := (Expr.pi e8078 e8577)
private abbrev e8411 : Expr := (Expr.app e8135 e8405)
private abbrev e8579 : Expr := (Expr.app e8574 e8162)
private abbrev e8580 : Expr := (Expr.pi e8579 e8565)
private abbrev e8412 : Expr := (Expr.app e8411 e8162)
private abbrev e8081 : Expr := (Expr.app e8080 e7)
private abbrev e8581 : Expr := (Expr.app e8081 e8078)
private abbrev e8582 : Expr := (Expr.app e8581 e5)
private abbrev e8583 : Expr := (Expr.app e8433 e8)
private abbrev e8584 : Expr := (Expr.app e8583 e7)
private abbrev e8585 : Expr := (Expr.pi e8582 e8584)
private abbrev e8586 : Expr := (Expr.pi e8078 e8585)
private abbrev e8587 : Expr := (Expr.pi e8078 e8586)
private abbrev e8138 : Expr := (Expr.app e1025 e8078)
private abbrev e8588 : Expr := (Expr.app e8407 e8078)
private abbrev e8589 : Expr := (Expr.app e8588 e5)
private abbrev e8590 : Expr := (Expr.app e8574 e7)
private abbrev e8591 : Expr := (Expr.pi e8589 e8590)
private abbrev e8592 : Expr := (Expr.pi e8078 e8591)
private abbrev e8413 : Expr := (Expr.app e8138 e8405)
private abbrev e8593 : Expr := (Expr.app e8588 e8162)
private abbrev e8594 : Expr := (Expr.pi e8593 e8579)
private abbrev e8414 : Expr := (Expr.app e8413 e8162)
private abbrev e8427 : Expr := (Expr.fvar 14 e8409)
private abbrev e8428 : Expr := (Expr.app e8414 e8427)
private abbrev e8429 : Expr := (Expr.app e8412 e8428)
private abbrev e8430 : Expr := (Expr.app e8410 e8429)
private abbrev e8431 : Expr := (Expr.app e8430 e8423)
private abbrev e8595 : Expr := (Expr.pi e8409 e8460)
private abbrev e8415 : Expr := (Expr.app e8414 e5)
private abbrev e8416 : Expr := (Expr.app e8412 e8415)
private abbrev e8417 : Expr := (Expr.app e8410 e8416)
private abbrev e8424 : Expr := (Expr.app e8417 e8423)
private abbrev e8425 : Expr := (Expr.lam e8409 e8424)
private abbrev e8596 : Expr := (Expr.app e8448 e7)
private abbrev e8597 : Expr := (Expr.app e8596 e8164)
private abbrev e8598 : Expr := (Expr.app e8597 e8281)
private abbrev e8599 : Expr := (Expr.app e8452 e8)
private abbrev e8600 : Expr := (Expr.pi e8598 e8599)
private abbrev e8601 : Expr := (Expr.pi e8409 e8600)
private abbrev e8602 : Expr := (Expr.pi e8406 e8601)
private abbrev e8418 : Expr := (Expr.app e8417 e7)
private abbrev e8419 : Expr := (Expr.lam e8409 e8418)
private abbrev e8420 : Expr := (Expr.lam e8406 e8419)
private abbrev e8082 : Expr := (Expr.app e8081 e8058)
private abbrev e8176 : Expr := (Expr.app e8082 e8162)
private abbrev e8603 : Expr := (Expr.app e8063 e8)
private abbrev e8604 : Expr := (Expr.app e846 e8603)
private abbrev e8605 : Expr := (Expr.app e8604 e7)
private abbrev e8606 : Expr := (Expr.app e8605 e8164)
private abbrev e8607 : Expr := (Expr.app e8606 e8281)
private abbrev e8608 : Expr := (Expr.app e8097 e45)
private abbrev e8609 : Expr := (Expr.app e8608 e8)
private abbrev e8610 : Expr := (Expr.pi e8607 e8609)
private abbrev e8611 : Expr := (Expr.pi e8176 e8610)
private abbrev e8612 : Expr := (Expr.pi e8079 e8611)
private abbrev e8613 : Expr := (Expr.pi e8078 e8612)
private abbrev e8308 : Expr := (Expr.app e8307 e8)
private abbrev e8136 : Expr := (Expr.app e8135 e8)
private abbrev e8214 : Expr := (Expr.app e8136 e8162)
private abbrev e8139 : Expr := (Expr.app e8138 e8)
private abbrev e8215 : Expr := (Expr.app e8139 e8162)
private abbrev e8216 : Expr := (Expr.app e8215 e5)
private abbrev e8217 : Expr := (Expr.app e8214 e8216)
private abbrev e8309 : Expr := (Expr.app e8308 e8217)
private abbrev e8310 : Expr := (Expr.app e8309 e7)
private abbrev e8311 : Expr := (Expr.lam e8176 e8310)
private abbrev e8312 : Expr := (Expr.lam e8079 e8311)
private abbrev e8313 : Expr := (Expr.lam e8078 e8312)
private abbrev e8314 : Expr := (Expr.app e8288 e8313)
private abbrev e8614 : Expr := (Expr.app e8326 e6751)
private abbrev e8615 : Expr := (Expr.app e8287 e6751)
private abbrev e8616 : Expr := (Expr.pi e8614 e8615)
private abbrev e8315 : Expr := (Expr.app e8314 e6751)
private abbrev e8617 : Expr := (Expr.pi e8056 e8614)
private abbrev e8150 : Expr := (Expr.app e7437 e8055)
private abbrev e8320 : Expr := (Expr.fvar 12 e8056)
private abbrev e8321 : Expr := (Expr.app e8150 e8320)
private abbrev e8322 : Expr := (Expr.app e8315 e8321)
private abbrev e8618 : Expr := (Expr.app e7739 e8058)
private abbrev e8619 : Expr := (Expr.app e8618 e8162)
private abbrev e8620 : Expr := (Expr.app e7744 e8164)
private abbrev e8621 : Expr := (Expr.app e8620 e8281)
private abbrev e8622 : Expr := (Expr.pi e8621 e6757)
private abbrev e8623 : Expr := (Expr.pi e8619 e8622)
private abbrev e8624 : Expr := (Expr.pi e6754 e8623)
private abbrev e8625 : Expr := (Expr.pi e6752 e8624)
private abbrev e8626 : Expr := (Expr.app e7471 e8058)
private abbrev e8627 : Expr := (Expr.app e8626 e8162)
private abbrev e8628 : Expr := (Expr.app e7753 e8164)
private abbrev e8629 : Expr := (Expr.app e8628 e8281)
private abbrev e8630 : Expr := (Expr.pi e8629 e6765)
private abbrev e8631 : Expr := (Expr.pi e8627 e8630)
private abbrev e8632 : Expr := (Expr.pi e6763 e8631)
private abbrev e8323 : Expr := (Expr.app e8322 e6762)
private abbrev e8633 : Expr := (Expr.app e7510 e8164)
private abbrev e8634 : Expr := (Expr.app e8633 e8281)
private abbrev e8635 : Expr := (Expr.pi e8634 e6774)
private abbrev e8636 : Expr := (Expr.pi e8627 e8635)
private abbrev e8324 : Expr := (Expr.app e8323 e6773)
private abbrev e8637 : Expr := (Expr.pi e8056 e8636)
private abbrev e8151 : Expr := (Expr.app e8150 e5)
private abbrev e8316 : Expr := (Expr.app e8315 e8151)
private abbrev e8317 : Expr := (Expr.app e8316 e6762)
private abbrev e8318 : Expr := (Expr.app e8317 e6773)
private abbrev e8319 : Expr := (Expr.lam e8056 e8318)
private abbrev e8638 : Expr := (Expr.app e8233 e8)
private abbrev e8639 : Expr := (Expr.app e8633 e8638)
private abbrev e8640 : Expr := (Expr.pi e8639 e6774)
private abbrev e8641 : Expr := (Expr.pi e8627 e8640)
private abbrev e8642 : Expr := (Expr.pi e8056 e8641)
private abbrev e8643 : Expr := (Expr.pi e8161 e8642)
private abbrev e8234 : Expr := (Expr.app e8233 e69)
private abbrev e8235 : Expr := (Expr.app e8165 e8234)
private abbrev e8236 : Expr := (Expr.pi e8235 e6745)
private abbrev e8237 : Expr := (Expr.pi e8163 e8236)
private abbrev e8238 : Expr := (Expr.pi e6689 e8237)
private abbrev e8239 : Expr := (Expr.pi e4966 e8238)
private abbrev e8240 : Expr := (Expr.lam e1 e8239)
private abbrev e8241 : Expr := (Expr.app e8057 e8240)
private abbrev e8242 : Expr := (Expr.app e8233 e97)
private abbrev e8243 : Expr := (Expr.app e8178 e8242)
private abbrev e8244 : Expr := (Expr.pi e8243 e8099)
private abbrev e8245 : Expr := (Expr.pi e8079 e8244)
private abbrev e8246 : Expr := (Expr.lam e8078 e8245)
private abbrev e8247 : Expr := (Expr.app e8177 e8246)
private abbrev e8248 : Expr := (Expr.app e8188 e8234)
private abbrev e8249 : Expr := (Expr.app e8190 e8242)
private abbrev e8250 : Expr := (Expr.app e8249 e8194)
private abbrev e8252 : Expr := (Expr.app e8251 e97)
private abbrev e8253 : Expr := (Expr.app e8250 e8252)
private abbrev e8254 : Expr := (Expr.app e8253 e7)
private abbrev e8255 : Expr := (Expr.app e8202 e8242)
private abbrev e8256 : Expr := (Expr.app e8205 e8242)
private abbrev e8257 : Expr := (Expr.app e8256 e5)
private abbrev e8258 : Expr := (Expr.app e8255 e8257)
private abbrev e8259 : Expr := (Expr.app e8254 e8258)
private abbrev e8260 : Expr := (Expr.lam e8248 e8259)
private abbrev e8261 : Expr := (Expr.lam e8164 e8260)
private abbrev e8262 : Expr := (Expr.app e8247 e8261)
private abbrev e8263 : Expr := (Expr.app e8262 e8)
private abbrev e8264 : Expr := (Expr.app e8263 e8217)
private abbrev e8265 : Expr := (Expr.app e8264 e7)
private abbrev e8266 : Expr := (Expr.lam e8176 e8265)
private abbrev e8267 : Expr := (Expr.lam e8079 e8266)
private abbrev e8268 : Expr := (Expr.lam e8078 e8267)
private abbrev e8269 : Expr := (Expr.app e8241 e8268)
private abbrev e8270 : Expr := (Expr.app e8269 e6751)
private abbrev e8271 : Expr := (Expr.app e8270 e8151)
private abbrev e8272 : Expr := (Expr.app e8271 e6762)
private abbrev e8273 : Expr := (Expr.app e8272 e6773)
private abbrev e8274 : Expr := (Expr.lam e8056 e8273)
private abbrev e8275 : Expr := (Expr.lam e8161 e8274)
private abbrev e8644 : Expr := (Expr.app e8166 e45)
private abbrev e8645 : Expr := (Expr.app e8644 e8)
private abbrev e8646 : Expr := (Expr.app e8633 e8645)
private abbrev e8647 : Expr := (Expr.pi e8646 e6774)
private abbrev e8648 : Expr := (Expr.pi e8627 e8647)
private abbrev e8649 : Expr := (Expr.pi e8056 e8648)
private abbrev e8650 : Expr := (Expr.pi e8161 e8649)
private abbrev e8651 : Expr := (Expr.pi e8160 e8650)
private abbrev e8167 : Expr := (Expr.app e8166 e97)
private abbrev e8168 : Expr := (Expr.app e8167 e69)
private abbrev e8169 : Expr := (Expr.app e8165 e8168)
private abbrev e8170 : Expr := (Expr.pi e8169 e6745)
private abbrev e8171 : Expr := (Expr.pi e8163 e8170)
private abbrev e8172 : Expr := (Expr.pi e6689 e8171)
private abbrev e8173 : Expr := (Expr.pi e4966 e8172)
private abbrev e8174 : Expr := (Expr.lam e1 e8173)
private abbrev e8175 : Expr := (Expr.app e8057 e8174)
private abbrev e8179 : Expr := (Expr.app e8166 e147)
private abbrev e8180 : Expr := (Expr.app e8179 e97)
private abbrev e8181 : Expr := (Expr.app e8178 e8180)
private abbrev e8182 : Expr := (Expr.pi e8181 e8099)
private abbrev e8183 : Expr := (Expr.pi e8079 e8182)
private abbrev e8184 : Expr := (Expr.lam e8078 e8183)
private abbrev e8185 : Expr := (Expr.app e8177 e8184)
private abbrev e8189 : Expr := (Expr.app e8188 e8168)
private abbrev e8191 : Expr := (Expr.app e8190 e8180)
private abbrev e8195 : Expr := (Expr.app e8191 e8194)
private abbrev e8197 : Expr := (Expr.app e8196 e147)
private abbrev e8198 : Expr := (Expr.app e8197 e97)
private abbrev e8199 : Expr := (Expr.app e8195 e8198)
private abbrev e8200 : Expr := (Expr.app e8199 e7)
private abbrev e8203 : Expr := (Expr.app e8202 e8180)
private abbrev e8206 : Expr := (Expr.app e8205 e8180)
private abbrev e8207 : Expr := (Expr.app e8206 e5)
private abbrev e8208 : Expr := (Expr.app e8203 e8207)
private abbrev e8209 : Expr := (Expr.app e8200 e8208)
private abbrev e8210 : Expr := (Expr.lam e8189 e8209)
private abbrev e8211 : Expr := (Expr.lam e8164 e8210)
private abbrev e8212 : Expr := (Expr.app e8185 e8211)
private abbrev e8213 : Expr := (Expr.app e8212 e8)
private abbrev e8218 : Expr := (Expr.app e8213 e8217)
private abbrev e8219 : Expr := (Expr.app e8218 e7)
private abbrev e8220 : Expr := (Expr.lam e8176 e8219)
private abbrev e8221 : Expr := (Expr.lam e8079 e8220)
private abbrev e8222 : Expr := (Expr.lam e8078 e8221)
private abbrev e8223 : Expr := (Expr.app e8175 e8222)
private abbrev e8224 : Expr := (Expr.app e8223 e6751)
private abbrev e8225 : Expr := (Expr.app e8224 e8151)
private abbrev e8226 : Expr := (Expr.app e8225 e6762)
private abbrev e8227 : Expr := (Expr.app e8226 e6773)
private abbrev e8228 : Expr := (Expr.lam e8056 e8227)
private abbrev e8229 : Expr := (Expr.lam e8161 e8228)
private abbrev e8230 : Expr := (Expr.lam e8160 e8229)
private abbrev e8652 : Expr := (Expr.app e8060 e45)
private abbrev e8653 : Expr := (Expr.app e8626 e8652)
private abbrev e8654 : Expr := (Expr.app e8060 e50)
private abbrev e8655 : Expr := (Expr.app e8063 e8654)
private abbrev e8656 : Expr := (Expr.app e7510 e8655)
private abbrev e8657 : Expr := (Expr.app e8067 e50)
private abbrev e8658 : Expr := (Expr.app e8657 e45)
private abbrev e8659 : Expr := (Expr.app e8658 e8)
private abbrev e8660 : Expr := (Expr.app e8656 e8659)
private abbrev e8661 : Expr := (Expr.pi e8660 e6774)
private abbrev e8662 : Expr := (Expr.pi e8653 e8661)
private abbrev e8663 : Expr := (Expr.pi e8056 e8662)
private abbrev e8664 : Expr := (Expr.pi e8054 e8663)
private abbrev e8665 : Expr := (Expr.pi e8052 e8664)
private abbrev e8666 : Expr := (Expr.pi e8050 e8665)
private abbrev e8061 : Expr := (Expr.app e8060 e97)
private abbrev e8062 : Expr := (Expr.app e8059 e8061)
private abbrev e8064 : Expr := (Expr.app e8060 e147)
private abbrev e8065 : Expr := (Expr.app e8063 e8064)
private abbrev e8066 : Expr := (Expr.app e7180 e8065)
private abbrev e8068 : Expr := (Expr.app e8067 e147)
private abbrev e8069 : Expr := (Expr.app e8068 e97)
private abbrev e8070 : Expr := (Expr.app e8069 e69)
private abbrev e8071 : Expr := (Expr.app e8066 e8070)
private abbrev e8072 : Expr := (Expr.pi e8071 e6745)
private abbrev e8073 : Expr := (Expr.pi e8062 e8072)
private abbrev e8074 : Expr := (Expr.pi e6689 e8073)
private abbrev e8075 : Expr := (Expr.pi e4966 e8074)
private abbrev e8076 : Expr := (Expr.lam e1 e8075)
private abbrev e8077 : Expr := (Expr.app e8057 e8076)
private abbrev e8083 : Expr := (Expr.app e8060 e69)
private abbrev e8084 : Expr := (Expr.app e8082 e8083)
private abbrev e8086 : Expr := (Expr.app e8085 e8061)
private abbrev e8090 : Expr := (Expr.app e8060 e159)
private abbrev e8091 : Expr := (Expr.app e8063 e8090)
private abbrev e8092 : Expr := (Expr.app e8089 e8091)
private abbrev e8093 : Expr := (Expr.app e8067 e159)
private abbrev e8094 : Expr := (Expr.app e8093 e147)
private abbrev e8095 : Expr := (Expr.app e8094 e97)
private abbrev e8096 : Expr := (Expr.app e8092 e8095)
private abbrev e8100 : Expr := (Expr.pi e8096 e8099)
private abbrev e8101 : Expr := (Expr.pi e8079 e8100)
private abbrev e8102 : Expr := (Expr.lam e8078 e8101)
private abbrev e8103 : Expr := (Expr.app e8086 e8102)
private abbrev e8104 : Expr := (Expr.app e8063 e8061)
private abbrev e8105 : Expr := (Expr.app e846 e8065)
private abbrev e8106 : Expr := (Expr.app e8105 e5)
private abbrev e8107 : Expr := (Expr.app e8106 e8065)
private abbrev e8108 : Expr := (Expr.app e8107 e8070)
private abbrev e8109 : Expr := (Expr.app e943 e8091)
private abbrev e8110 : Expr := (Expr.app e8109 e8095)
private abbrev e8111 : Expr := (Expr.app e8060 e161)
private abbrev e8112 : Expr := (Expr.app e8097 e8111)
private abbrev e8113 : Expr := (Expr.app e8112 e5)
private abbrev e8114 : Expr := (Expr.lam e8091 e8113)
private abbrev e8115 : Expr := (Expr.app e8110 e8114)
private abbrev e8117 : Expr := (Expr.app e8116 e159)
private abbrev e8118 : Expr := (Expr.app e8117 e147)
private abbrev e8119 : Expr := (Expr.app e8118 e97)
private abbrev e8120 : Expr := (Expr.app e8115 e8119)
private abbrev e8121 : Expr := (Expr.app e8120 e7)
private abbrev e8122 : Expr := (Expr.app e1010 e8091)
private abbrev e8123 : Expr := (Expr.app e8122 e7)
private abbrev e8124 : Expr := (Expr.app e8123 e8095)
private abbrev e8125 : Expr := (Expr.app e1025 e8091)
private abbrev e8126 : Expr := (Expr.app e8125 e7)
private abbrev e8127 : Expr := (Expr.app e8126 e8095)
private abbrev e8128 : Expr := (Expr.app e8127 e5)
private abbrev e8129 : Expr := (Expr.app e8124 e8128)
private abbrev e8130 : Expr := (Expr.app e8121 e8129)
private abbrev e8131 : Expr := (Expr.lam e8108 e8130)
private abbrev e8132 : Expr := (Expr.lam e8104 e8131)
private abbrev e8133 : Expr := (Expr.app e8103 e8132)
private abbrev e8134 : Expr := (Expr.app e8133 e8)
private abbrev e8137 : Expr := (Expr.app e8136 e8061)
private abbrev e8140 : Expr := (Expr.app e8139 e8061)
private abbrev e8141 : Expr := (Expr.app e8140 e5)
private abbrev e8142 : Expr := (Expr.app e8137 e8141)
private abbrev e8143 : Expr := (Expr.app e8134 e8142)
private abbrev e8144 : Expr := (Expr.app e8143 e7)
private abbrev e8145 : Expr := (Expr.lam e8084 e8144)
private abbrev e8146 : Expr := (Expr.lam e8079 e8145)
private abbrev e8147 : Expr := (Expr.lam e8078 e8146)
private abbrev e8148 : Expr := (Expr.app e8077 e8147)
private abbrev e8149 : Expr := (Expr.app e8148 e6751)
private abbrev e8152 : Expr := (Expr.app e8149 e8151)
private abbrev e8153 : Expr := (Expr.app e8152 e6762)
private abbrev e8154 : Expr := (Expr.app e8153 e6773)
private abbrev e8155 : Expr := (Expr.lam e8056 e8154)
private abbrev e8156 : Expr := (Expr.lam e8054 e8155)
private abbrev e8157 : Expr := (Expr.lam e8052 e8156)
private abbrev e8158 : Expr := (Expr.lam e8050 e8157)
private abbrev e7445 : Expr := (Expr.app e7412 e173)
private abbrev e51 : Expr := (Expr.app e37 e50)
private abbrev e8667 : Expr := (Expr.app e5016 e51)
private abbrev e8668 : Expr := (Expr.app e7471 e8667)
private abbrev e8669 : Expr := (Expr.app e5156 e50)
private abbrev e8670 : Expr := (Expr.app e8669 e45)
private abbrev e8671 : Expr := (Expr.app e8668 e8670)
private abbrev e1125 : Expr := (Expr.app e37 e69)
private abbrev e7247 : Expr := (Expr.app e6687 e1125)
private abbrev e8672 : Expr := (Expr.app e5156 e69)
private abbrev e8673 : Expr := (Expr.app e8672 e50)
private abbrev e8674 : Expr := (Expr.app e7247 e8673)
private abbrev e8675 : Expr := (Expr.app e7510 e8674)
private abbrev e8676 : Expr := (Expr.app e6698 e69)
private abbrev e8677 : Expr := (Expr.app e8676 e50)
private abbrev e8678 : Expr := (Expr.app e8677 e45)
private abbrev e8679 : Expr := (Expr.app e8678 e8)
private abbrev e8680 : Expr := (Expr.app e8675 e8679)
private abbrev e8681 : Expr := (Expr.pi e8680 e6774)
private abbrev e8682 : Expr := (Expr.pi e8671 e8681)
private abbrev e8683 : Expr := (Expr.pi e7445 e8682)
private abbrev e8684 : Expr := (Expr.pi e6697 e8683)
private abbrev e8685 : Expr := (Expr.pi e6689 e8684)
private abbrev e8686 : Expr := (Expr.pi e5017 e8685)
private abbrev e8687 : Expr := (Expr.pi e1 e8686)
private abbrev e1065 : Expr := (Expr.app e899 e51)
private abbrev e247 : Expr := (Expr.app e37 e147)
private abbrev e7019 : Expr := (Expr.app e5016 e247)
private abbrev e7020 : Expr := (Expr.app e6917 e7019)
private abbrev e7021 : Expr := (Expr.app e5156 e147)
private abbrev e7022 : Expr := (Expr.app e7021 e97)
private abbrev e7023 : Expr := (Expr.app e7020 e7022)
private abbrev e1101 : Expr := (Expr.app e37 e159)
private abbrev e7233 : Expr := (Expr.app e6687 e1101)
private abbrev e7032 : Expr := (Expr.app e5156 e159)
private abbrev e7033 : Expr := (Expr.app e7032 e147)
private abbrev e7234 : Expr := (Expr.app e7233 e7033)
private abbrev e7235 : Expr := (Expr.app e7180 e7234)
private abbrev e7236 : Expr := (Expr.app e6698 e159)
private abbrev e7237 : Expr := (Expr.app e7236 e147)
private abbrev e7238 : Expr := (Expr.app e7237 e97)
private abbrev e7239 : Expr := (Expr.app e7238 e69)
private abbrev e7240 : Expr := (Expr.app e7235 e7239)
private abbrev e7364 : Expr := (Expr.pi e7240 e6745)
private abbrev e7365 : Expr := (Expr.pi e7023 e7364)
private abbrev e7366 : Expr := (Expr.pi e6689 e7365)
private abbrev e7367 : Expr := (Expr.pi e4966 e7366)
private abbrev e7368 : Expr := (Expr.lam e1 e7367)
private abbrev e7369 : Expr := (Expr.app e1065 e7368)
private abbrev e7048 : Expr := (Expr.app e4965 e51)
private abbrev e7248 : Expr := (Expr.app e7247 e5)
private abbrev e1128 : Expr := (Expr.app e37 e97)
private abbrev e7051 : Expr := (Expr.app e4965 e1128)
private abbrev e7052 : Expr := (Expr.app e846 e7051)
private abbrev e7053 : Expr := (Expr.app e7052 e7)
private abbrev e7054 : Expr := (Expr.app e5016 e1128)
private abbrev e7055 : Expr := (Expr.app e7053 e7054)
private abbrev e7056 : Expr := (Expr.app e5156 e97)
private abbrev e7057 : Expr := (Expr.app e7056 e69)
private abbrev e7058 : Expr := (Expr.app e7055 e7057)
private abbrev e7059 : Expr := (Expr.app e4965 e247)
private abbrev e7060 : Expr := (Expr.app e943 e7059)
private abbrev e7061 : Expr := (Expr.app e7060 e7022)
private abbrev e7249 : Expr := (Expr.app e7233 e5)
private abbrev e237 : Expr := (Expr.app e37 e161)
private abbrev e7250 : Expr := (Expr.app e6687 e237)
private abbrev e7251 : Expr := (Expr.app e7250 e7)
private abbrev e7252 : Expr := (Expr.app e846 e7251)
private abbrev e7253 : Expr := (Expr.app e7252 e5)
private abbrev e7070 : Expr := (Expr.app e5156 e161)
private abbrev e7071 : Expr := (Expr.app e7070 e159)
private abbrev e7254 : Expr := (Expr.app e7250 e7071)
private abbrev e7255 : Expr := (Expr.app e7253 e7254)
private abbrev e7256 : Expr := (Expr.app e6698 e161)
private abbrev e7257 : Expr := (Expr.app e7256 e159)
private abbrev e7258 : Expr := (Expr.app e7257 e147)
private abbrev e7259 : Expr := (Expr.app e7258 e97)
private abbrev e7260 : Expr := (Expr.app e7255 e7259)
private abbrev e253 : Expr := (Expr.app e37 e180)
private abbrev e7370 : Expr := (Expr.app e6731 e253)
private abbrev e7371 : Expr := (Expr.app e7370 e8)
private abbrev e7372 : Expr := (Expr.app e7371 e7)
private abbrev e7373 : Expr := (Expr.pi e7260 e7372)
private abbrev e7374 : Expr := (Expr.pi e7249 e7373)
private abbrev e7375 : Expr := (Expr.lam e7059 e7374)
private abbrev e7376 : Expr := (Expr.app e7061 e7375)
private abbrev e7265 : Expr := (Expr.app e6687 e247)
private abbrev e7266 : Expr := (Expr.app e7265 e7022)
private abbrev e7267 : Expr := (Expr.app e846 e7234)
private abbrev e7268 : Expr := (Expr.app e7267 e5)
private abbrev e7269 : Expr := (Expr.app e7268 e7234)
private abbrev e7270 : Expr := (Expr.app e7269 e7239)
private abbrev e7271 : Expr := (Expr.app e943 e7254)
private abbrev e7272 : Expr := (Expr.app e7271 e7259)
private abbrev e7095 : Expr := (Expr.app e5156 e180)
private abbrev e7096 : Expr := (Expr.app e7095 e161)
private abbrev e7377 : Expr := (Expr.app e7370 e7096)
private abbrev e7378 : Expr := (Expr.app e7377 e5)
private abbrev e7379 : Expr := (Expr.lam e7254 e7378)
private abbrev e7380 : Expr := (Expr.app e7272 e7379)
private abbrev e7565 : Expr := (Expr.app e7564 e161)
private abbrev e7566 : Expr := (Expr.app e7565 e159)
private abbrev e7567 : Expr := (Expr.app e7566 e147)
private abbrev e7568 : Expr := (Expr.app e7567 e97)
private abbrev e7569 : Expr := (Expr.app e7380 e7568)
private abbrev e7570 : Expr := (Expr.app e7569 e7)
private abbrev e7277 : Expr := (Expr.app e1010 e7254)
private abbrev e7278 : Expr := (Expr.app e7277 e7)
private abbrev e7279 : Expr := (Expr.app e7278 e7259)
private abbrev e7280 : Expr := (Expr.app e1025 e7254)
private abbrev e7281 : Expr := (Expr.app e7280 e7)
private abbrev e7282 : Expr := (Expr.app e7281 e7259)
private abbrev e7283 : Expr := (Expr.app e7282 e5)
private abbrev e7284 : Expr := (Expr.app e7279 e7283)
private abbrev e7571 : Expr := (Expr.app e7570 e7284)
private abbrev e7572 : Expr := (Expr.lam e7270 e7571)
private abbrev e7573 : Expr := (Expr.lam e7266 e7572)
private abbrev e7574 : Expr := (Expr.app e7376 e7573)
private abbrev e7575 : Expr := (Expr.app e7574 e8)
private abbrev e7116 : Expr := (Expr.app e1010 e7059)
private abbrev e7117 : Expr := (Expr.app e7116 e8)
private abbrev e7118 : Expr := (Expr.app e7117 e7022)
private abbrev e7119 : Expr := (Expr.app e1025 e7059)
private abbrev e7120 : Expr := (Expr.app e7119 e8)
private abbrev e7121 : Expr := (Expr.app e7120 e7022)
private abbrev e7122 : Expr := (Expr.app e7121 e5)
private abbrev e7123 : Expr := (Expr.app e7118 e7122)
private abbrev e7576 : Expr := (Expr.app e7575 e7123)
private abbrev e7577 : Expr := (Expr.app e7576 e7)
private abbrev e7578 : Expr := (Expr.lam e7058 e7577)
private abbrev e7579 : Expr := (Expr.lam e7248 e7578)
private abbrev e7580 : Expr := (Expr.lam e7048 e7579)
private abbrev e7581 : Expr := (Expr.app e7369 e7580)
private abbrev e7582 : Expr := (Expr.app e7581 e6751)
private abbrev e7447 : Expr := (Expr.app e7437 e51)
private abbrev e7448 : Expr := (Expr.app e7447 e5)
private abbrev e7583 : Expr := (Expr.app e7582 e7448)
private abbrev e7584 : Expr := (Expr.app e7583 e6762)
private abbrev e7585 : Expr := (Expr.app e7584 e6773)
private abbrev e7586 : Expr := (Expr.lam e7445 e7585)
private abbrev e7587 : Expr := (Expr.lam e6697 e7586)
private abbrev e7588 : Expr := (Expr.lam e6689 e7587)
private abbrev e7589 : Expr := (Expr.lam e5017 e7588)
private abbrev e7590 : Expr := (Expr.lam e1 e7589)
private abbrev e8755 : Expr := (Expr.app e4965 e7638)
private abbrev e8688 : Expr := (Expr.app e6682 e7638)
private abbrev e8756 : Expr := (Expr.app e8688 e5)
private abbrev e8757 : Expr := (Expr.lam e8755 e8756)
private abbrev e8712 : Expr := (Expr.app e6686 e7638)
private abbrev e8758 : Expr := (Expr.app e8757 e7653)
private abbrev e8738 : Expr := (Expr.app e8712 e7653)
private abbrev e8724 : Expr := (Expr.app e8688 e7653)
private abbrev e8690 : Expr := (Expr.app e37 e7638)
private abbrev e8692 : Expr := (Expr.app e5016 e8690)
private abbrev e8697 : Expr := (Expr.app e6687 e8690)
private abbrev e8766 : Expr := (Expr.app e8697 e5)
private abbrev e8691 : Expr := (Expr.app e7412 e8690)
private abbrev e8693 : Expr := (Expr.app e7471 e8692)
private abbrev e8767 : Expr := (Expr.app e8693 e8)
private abbrev e8768 : Expr := (Expr.app e8697 e45)
private abbrev e8769 : Expr := (Expr.app e7510 e8768)
private abbrev e8770 : Expr := (Expr.app e8769 e8)
private abbrev e8771 : Expr := (Expr.pi e8770 e6774)
private abbrev e8772 : Expr := (Expr.pi e8767 e8771)
private abbrev e8773 : Expr := (Expr.pi e8691 e8772)
private abbrev e8774 : Expr := (Expr.lam e8766 e8773)
private abbrev e8775 : Expr := (Expr.lam e8692 e8774)
private abbrev e8714 : Expr := (Expr.app e7518 e8690)
private abbrev e8694 : Expr := (Expr.app e5156 e7638)
private abbrev e8725 : Expr := (Expr.app e8694 e7653)
private abbrev e8776 : Expr := (Expr.app e8775 e8725)
private abbrev e8739 : Expr := (Expr.app e8714 e8725)
private abbrev e8727 : Expr := (Expr.app e8697 e8725)
private abbrev e8726 : Expr := (Expr.app e8693 e8725)
private abbrev e8728 : Expr := (Expr.app e7510 e8727)
private abbrev e8777 : Expr := (Expr.app e8728 e8)
private abbrev e8778 : Expr := (Expr.pi e8777 e6774)
private abbrev e8779 : Expr := (Expr.pi e8726 e8778)
private abbrev e8780 : Expr := (Expr.pi e8691 e8779)
private abbrev e8781 : Expr := (Expr.lam e8727 e8780)
private abbrev e8701 : Expr := (Expr.app e6698 e7638)
private abbrev e8729 : Expr := (Expr.app e8701 e7653)
private abbrev e8745 : Expr := (Expr.app e8729 e7663)
private abbrev e8759 : Expr := (Expr.fvar 9 e8724)
private abbrev e8760 : Expr := (Expr.app e8745 e8759)
private abbrev e8782 : Expr := (Expr.app e8781 e8760)
private abbrev e8765 : Expr := (Expr.app e8739 e8760)
private abbrev e8761 : Expr := (Expr.app e8728 e8760)
private abbrev e8762 : Expr := (Expr.pi e8761 e6774)
private abbrev e8763 : Expr := (Expr.pi e8726 e8762)
private abbrev e8764 : Expr := (Expr.pi e8691 e8763)
private abbrev e8752 : Expr := (Expr.app e8745 e5)
private abbrev e8753 : Expr := (Expr.app e8739 e8752)
private abbrev e8754 : Expr := (Expr.pi e8738 e8753)
private abbrev e8746 : Expr := (Expr.app e8745 e8)
private abbrev e8747 : Expr := (Expr.app e8728 e8746)
private abbrev e8748 : Expr := (Expr.pi e8747 e6774)
private abbrev e8749 : Expr := (Expr.pi e8726 e8748)
private abbrev e8750 : Expr := (Expr.pi e8691 e8749)
private abbrev e8751 : Expr := (Expr.pi e8724 e8750)
private abbrev e8740 : Expr := (Expr.app e8729 e7)
private abbrev e8741 : Expr := (Expr.app e8740 e5)
private abbrev e8742 : Expr := (Expr.app e8739 e8741)
private abbrev e8743 : Expr := (Expr.pi e8738 e8742)
private abbrev e8744 : Expr := (Expr.pi e7654 e8743)
private abbrev e8730 : Expr := (Expr.app e8729 e45)
private abbrev e8731 : Expr := (Expr.app e8730 e8)
private abbrev e8732 : Expr := (Expr.app e8728 e8731)
private abbrev e8733 : Expr := (Expr.pi e8732 e6774)
private abbrev e8734 : Expr := (Expr.pi e8726 e8733)
private abbrev e8735 : Expr := (Expr.pi e8691 e8734)
private abbrev e8736 : Expr := (Expr.pi e8724 e8735)
private abbrev e8737 : Expr := (Expr.pi e7654 e8736)
private abbrev e8713 : Expr := (Expr.app e8712 e7)
private abbrev e8715 : Expr := (Expr.app e8694 e8)
private abbrev e8716 : Expr := (Expr.app e8714 e8715)
private abbrev e8717 : Expr := (Expr.app e8701 e8)
private abbrev e8718 : Expr := (Expr.app e8717 e7)
private abbrev e8719 : Expr := (Expr.app e8718 e5)
private abbrev e8720 : Expr := (Expr.app e8716 e8719)
private abbrev e8721 : Expr := (Expr.pi e8713 e8720)
private abbrev e8722 : Expr := (Expr.pi e7641 e8721)
private abbrev e8723 : Expr := (Expr.pi e7639 e8722)
private abbrev e8689 : Expr := (Expr.app e8688 e7)
private abbrev e8695 : Expr := (Expr.app e8694 e45)
private abbrev e8696 : Expr := (Expr.app e8693 e8695)
private abbrev e8698 : Expr := (Expr.app e8694 e50)
private abbrev e8699 : Expr := (Expr.app e8697 e8698)
private abbrev e8700 : Expr := (Expr.app e7510 e8699)
private abbrev e8702 : Expr := (Expr.app e8701 e50)
private abbrev e8703 : Expr := (Expr.app e8702 e45)
private abbrev e8704 : Expr := (Expr.app e8703 e8)
private abbrev e8705 : Expr := (Expr.app e8700 e8704)
private abbrev e8706 : Expr := (Expr.pi e8705 e6774)
private abbrev e8707 : Expr := (Expr.pi e8696 e8706)
private abbrev e8708 : Expr := (Expr.pi e8691 e8707)
private abbrev e8709 : Expr := (Expr.pi e8689 e8708)
private abbrev e8710 : Expr := (Expr.pi e7641 e8709)
private abbrev e8711 : Expr := (Expr.pi e7639 e8710)
private abbrev e7591 : Expr := (Expr.app e7558 e7590)
private abbrev e8783 : Expr := (Expr.app e7412 e6751)
private abbrev e8784 : Expr := (Expr.app e7471 e6769)
private abbrev e8785 : Expr := (Expr.app e8784 e8)
private abbrev e7463 : Expr := (Expr.app e6753 e45)
private abbrev e8786 : Expr := (Expr.app e7510 e7463)
private abbrev e8787 : Expr := (Expr.app e8786 e8)
private abbrev e8788 : Expr := (Expr.pi e8787 e6774)
private abbrev e8789 : Expr := (Expr.pi e8785 e8788)
private abbrev e8790 : Expr := (Expr.pi e8783 e8789)
private abbrev e8791 : Expr := (Expr.lam e6754 e8790)
private abbrev e8792 : Expr := (Expr.lam e6769 e8791)
private abbrev e8793 : Expr := (Expr.app e8792 e6762)
private abbrev e8794 : Expr := (Expr.app e8784 e6762)
private abbrev e8795 : Expr := (Expr.app e7510 e6763)
private abbrev e8796 : Expr := (Expr.app e8795 e8)
private abbrev e8797 : Expr := (Expr.pi e8796 e6774)
private abbrev e8798 : Expr := (Expr.pi e8794 e8797)
private abbrev e8799 : Expr := (Expr.pi e8783 e8798)
private abbrev e8800 : Expr := (Expr.lam e6763 e8799)
private abbrev e8801 : Expr := (Expr.app e8800 e6773)
private abbrev e8802 : Expr := (Expr.app e8795 e6773)
private abbrev e8803 : Expr := (Expr.pi e8802 e6774)
private abbrev e8804 : Expr := (Expr.pi e8794 e8803)
private abbrev e8805 : Expr := (Expr.pi e8783 e8804)
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1249 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e3006 : Expr := (Expr.app e839 e5)
private abbrev e3007 : Expr := (Expr.app e3006 e5)
private abbrev e8811 : Expr := (Expr.pi e1 e3007)
private abbrev e1250 : Expr := (Expr.app e1249 e1)
private abbrev e7458 : Expr := (Expr.app e1250 e6751)
private abbrev e7592 : Expr := (Expr.app e7591 e7458)
private abbrev e8812 : Expr := (Expr.app e846 e7)
private abbrev e8813 : Expr := (Expr.app e8812 e5)
private abbrev e8814 : Expr := (Expr.app e8813 e7)
private abbrev e8815 : Expr := (Expr.app e8814 e5)
private abbrev e8816 : Expr := (Expr.pi e5 e8815)
private abbrev e8817 : Expr := (Expr.pi e9 e8816)
private abbrev e1259 : Expr := (Expr.const 174 [Level.zero])
private abbrev e8818 : Expr := (Expr.app e7414 e5)
private abbrev e8819 : Expr := (Expr.app e8818 e6752)
private abbrev e8820 : Expr := (Expr.app e8819 e5)
private abbrev e8821 : Expr := (Expr.pi e6752 e8820)
private abbrev e7460 : Expr := (Expr.app e1259 e6752)
private abbrev e8822 : Expr := (Expr.app e7471 e6752)
private abbrev e8823 : Expr := (Expr.app e8822 e6762)
private abbrev e7502 : Expr := (Expr.app e7460 e6762)
private abbrev e7593 : Expr := (Expr.app e7592 e7502)
private abbrev e8824 : Expr := (Expr.app e7474 e5)
private abbrev e8825 : Expr := (Expr.app e8824 e6763)
private abbrev e8826 : Expr := (Expr.app e8825 e5)
private abbrev e8827 : Expr := (Expr.pi e6763 e8826)
private abbrev e7504 : Expr := (Expr.app e1259 e6763)
private abbrev e7535 : Expr := (Expr.app e7504 e6773)
private abbrev e7594 : Expr := (Expr.app e7593 e7535)
private abbrev e1198 : Expr := (Expr.app e180 e161)
private abbrev e1199 : Expr := (Expr.app e1198 e159)
private abbrev e1200 : Expr := (Expr.app e1199 e147)
private abbrev e1201 : Expr := (Expr.app e1200 e97)
private abbrev e7381 : Expr := (Expr.app e7380 e1201)
private abbrev e7382 : Expr := (Expr.app e7381 e7)
private abbrev e7383 : Expr := (Expr.app e7382 e7284)
private abbrev e7384 : Expr := (Expr.lam e7270 e7383)
private abbrev e7385 : Expr := (Expr.lam e7266 e7384)
private abbrev e7386 : Expr := (Expr.app e7376 e7385)
private abbrev e7387 : Expr := (Expr.app e7386 e8)
private abbrev e7388 : Expr := (Expr.app e7387 e7123)
private abbrev e7389 : Expr := (Expr.app e7388 e7)
private abbrev e7390 : Expr := (Expr.lam e7058 e7389)
private abbrev e7391 : Expr := (Expr.lam e7248 e7390)
private abbrev e7392 : Expr := (Expr.lam e7048 e7391)
private abbrev e7393 : Expr := (Expr.app e7369 e7392)
private abbrev e7446 : Expr := (Expr.app e7393 e6751)
private abbrev e7449 : Expr := (Expr.app e7446 e7448)
private abbrev e7493 : Expr := (Expr.app e7449 e6762)
private abbrev e7526 : Expr := (Expr.app e7493 e6773)
private abbrev e7527 : Expr := (Expr.lam e7445 e7526)
private abbrev e7528 : Expr := (Expr.lam e6697 e7527)
private abbrev e7529 : Expr := (Expr.lam e6689 e7528)
private abbrev e7530 : Expr := (Expr.lam e5017 e7529)
private abbrev e7531 : Expr := (Expr.lam e1 e7530)
private abbrev e7559 : Expr := (Expr.app e7558 e7531)
private abbrev e7560 : Expr := (Expr.app e7559 e7458)
private abbrev e7561 : Expr := (Expr.app e7560 e7502)
private abbrev e7562 : Expr := (Expr.app e7561 e7535)
private abbrev e7563 : Expr := (Expr.lam e6742 e7562)
private abbrev e996 : Expr := (Expr.app e147 e995)
private abbrev e7345 : Expr := (Expr.app e7344 e996)
private abbrev e7346 : Expr := (Expr.app e7345 e7)
private abbrev e7347 : Expr := (Expr.app e7346 e7215)
private abbrev e7348 : Expr := (Expr.lam e7201 e7347)
private abbrev e7349 : Expr := (Expr.lam e6785 e7348)
private abbrev e7350 : Expr := (Expr.app e7341 e7349)
private abbrev e7351 : Expr := (Expr.app e7350 e8)
private abbrev e7352 : Expr := (Expr.app e7351 e6999)
private abbrev e7353 : Expr := (Expr.app e7352 e7)
private abbrev e7354 : Expr := (Expr.lam e6940 e7353)
private abbrev e7355 : Expr := (Expr.lam e6779 e7354)
private abbrev e7356 : Expr := (Expr.lam e5246 e7355)
private abbrev e7357 : Expr := (Expr.app e7335 e7356)
private abbrev e7436 : Expr := (Expr.app e7357 e6751)
private abbrev e7440 : Expr := (Expr.app e7436 e7439)
private abbrev e7489 : Expr := (Expr.app e7440 e6762)
private abbrev e7523 : Expr := (Expr.app e7489 e6773)
private abbrev e7524 : Expr := (Expr.lam e7435 e7523)
private abbrev e7525 : Expr := (Expr.app e7522 e7524)
private abbrev e7532 : Expr := (Expr.app e7525 e7531)
private abbrev e7533 : Expr := (Expr.app e7532 e7458)
private abbrev e7534 : Expr := (Expr.app e7533 e7502)
private abbrev e7536 : Expr := (Expr.app e7534 e7535)
private abbrev e7537 : Expr := (Expr.lam e6742 e7536)
private abbrev e7538 : Expr := (Expr.lam e6735 e7537)
private abbrev e7475 : Expr := (Expr.app e7474 e147)
private abbrev e7476 : Expr := (Expr.app e7475 e7164)
private abbrev e7477 : Expr := (Expr.app e7476 e8)
private abbrev e7478 : Expr := (Expr.app e6764 e159)
private abbrev e7479 : Expr := (Expr.pi e7477 e7478)
private abbrev e7480 : Expr := (Expr.pi e7473 e7479)
private abbrev e7481 : Expr := (Expr.pi e7413 e7480)
private abbrev e7482 : Expr := (Expr.lam e6689 e7481)
private abbrev e7483 : Expr := (Expr.lam e5017 e7482)
private abbrev e7484 : Expr := (Expr.lam e1 e7483)
private abbrev e7485 : Expr := (Expr.app e7158 e7484)
private abbrev e7486 : Expr := (Expr.app e7485 e6751)
private abbrev e7487 : Expr := (Expr.app e7486 e6762)
private abbrev e7488 : Expr := (Expr.app e7487 e8)
private abbrev e7490 : Expr := (Expr.app e7489 e45)
private abbrev e7491 : Expr := (Expr.lam e7435 e7490)
private abbrev e7492 : Expr := (Expr.app e7488 e7491)
private abbrev e7494 : Expr := (Expr.app e7493 e147)
private abbrev e7495 : Expr := (Expr.lam e7445 e7494)
private abbrev e7496 : Expr := (Expr.lam e6697 e7495)
private abbrev e7497 : Expr := (Expr.lam e6689 e7496)
private abbrev e7498 : Expr := (Expr.lam e5017 e7497)
private abbrev e7499 : Expr := (Expr.lam e1 e7498)
private abbrev e7500 : Expr := (Expr.app e7492 e7499)
private abbrev e7501 : Expr := (Expr.app e7500 e7458)
private abbrev e7503 : Expr := (Expr.app e7501 e7502)
private abbrev e7505 : Expr := (Expr.app e7504 e8)
private abbrev e7506 : Expr := (Expr.app e7503 e7505)
private abbrev e7507 : Expr := (Expr.lam e6742 e7506)
private abbrev e7508 : Expr := (Expr.lam e6735 e7507)
private abbrev e7509 : Expr := (Expr.lam e6763 e7508)
private abbrev e7415 : Expr := (Expr.app e7414 e147)
private abbrev e7416 : Expr := (Expr.app e7415 e6887)
private abbrev e7417 : Expr := (Expr.app e7416 e8)
private abbrev e7418 : Expr := (Expr.app e6753 e159)
private abbrev e7419 : Expr := (Expr.app e846 e7418)
private abbrev e7420 : Expr := (Expr.app e7419 e147)
private abbrev e7421 : Expr := (Expr.app e7420 e7164)
private abbrev e7422 : Expr := (Expr.app e7421 e8)
private abbrev e7423 : Expr := (Expr.app e6755 e161)
private abbrev e7424 : Expr := (Expr.app e7423 e159)
private abbrev e7425 : Expr := (Expr.pi e7422 e7424)
private abbrev e7426 : Expr := (Expr.pi e7417 e7425)
private abbrev e7427 : Expr := (Expr.pi e7413 e7426)
private abbrev e7428 : Expr := (Expr.lam e6689 e7427)
private abbrev e7429 : Expr := (Expr.lam e5017 e7428)
private abbrev e7430 : Expr := (Expr.lam e1 e7429)
private abbrev e7431 : Expr := (Expr.app e7158 e7430)
private abbrev e7432 : Expr := (Expr.app e7431 e6751)
private abbrev e7433 : Expr := (Expr.app e7432 e45)
private abbrev e7434 : Expr := (Expr.app e7433 e8)
private abbrev e7441 : Expr := (Expr.app e7440 e50)
private abbrev e7442 : Expr := (Expr.app e7441 e45)
private abbrev e7443 : Expr := (Expr.lam e7435 e7442)
private abbrev e7444 : Expr := (Expr.app e7434 e7443)
private abbrev e7450 : Expr := (Expr.app e7449 e159)
private abbrev e7451 : Expr := (Expr.app e7450 e147)
private abbrev e7452 : Expr := (Expr.lam e7445 e7451)
private abbrev e7453 : Expr := (Expr.lam e6697 e7452)
private abbrev e7454 : Expr := (Expr.lam e6689 e7453)
private abbrev e7455 : Expr := (Expr.lam e5017 e7454)
private abbrev e7456 : Expr := (Expr.lam e1 e7455)
private abbrev e7457 : Expr := (Expr.app e7444 e7456)
private abbrev e7459 : Expr := (Expr.app e7457 e7458)
private abbrev e7461 : Expr := (Expr.app e7460 e45)
private abbrev e7462 : Expr := (Expr.app e7459 e7461)
private abbrev e7464 : Expr := (Expr.app e1259 e7463)
private abbrev e7465 : Expr := (Expr.app e7464 e8)
private abbrev e7466 : Expr := (Expr.app e7462 e7465)
private abbrev e7467 : Expr := (Expr.lam e6742 e7466)
private abbrev e7468 : Expr := (Expr.lam e6735 e7467)
private abbrev e7469 : Expr := (Expr.lam e6754 e7468)
private abbrev e7470 : Expr := (Expr.lam e6752 e7469)
private abbrev e840 : Expr := (Expr.app e839 e147)
private abbrev e841 : Expr := (Expr.app e840 e8)
private abbrev e6884 : Expr := (Expr.app e4965 e159)
private abbrev e6885 : Expr := (Expr.app e846 e6884)
private abbrev e6886 : Expr := (Expr.app e6885 e147)
private abbrev e6888 : Expr := (Expr.app e6886 e6887)
private abbrev e6889 : Expr := (Expr.app e6888 e8)
private abbrev e7159 : Expr := (Expr.app e6687 e161)
private abbrev e7160 : Expr := (Expr.app e7159 e159)
private abbrev e7161 : Expr := (Expr.app e846 e7160)
private abbrev e7162 : Expr := (Expr.app e7161 e147)
private abbrev e7165 : Expr := (Expr.app e7162 e7164)
private abbrev e7166 : Expr := (Expr.app e7165 e8)
private abbrev e7317 : Expr := (Expr.app e6731 e180)
private abbrev e7318 : Expr := (Expr.app e7317 e161)
private abbrev e7319 : Expr := (Expr.app e7318 e159)
private abbrev e7320 : Expr := (Expr.pi e7166 e7319)
private abbrev e7321 : Expr := (Expr.pi e6889 e7320)
private abbrev e7322 : Expr := (Expr.pi e841 e7321)
private abbrev e7323 : Expr := (Expr.lam e6689 e7322)
private abbrev e7324 : Expr := (Expr.lam e5017 e7323)
private abbrev e7325 : Expr := (Expr.lam e1 e7324)
private abbrev e7326 : Expr := (Expr.app e7158 e7325)
private abbrev e7327 : Expr := (Expr.app e7326 e50)
private abbrev e7328 : Expr := (Expr.app e7327 e45)
private abbrev e7329 : Expr := (Expr.app e7328 e8)
private abbrev e885 : Expr := (Expr.app e839 e50)
private abbrev e6911 : Expr := (Expr.app e885 e4964)
private abbrev e7358 : Expr := (Expr.app e7357 e69)
private abbrev e1053 : Expr := (Expr.app e1052 e69)
private abbrev e7007 : Expr := (Expr.app e1053 e4964)
private abbrev e7008 : Expr := (Expr.app e7007 e5)
private abbrev e7359 : Expr := (Expr.app e7358 e7008)
private abbrev e7360 : Expr := (Expr.app e7359 e50)
private abbrev e7361 : Expr := (Expr.app e7360 e45)
private abbrev e7362 : Expr := (Expr.lam e6911 e7361)
private abbrev e7363 : Expr := (Expr.app e7329 e7362)
private abbrev e1063 : Expr := (Expr.app e839 e159)
private abbrev e1064 : Expr := (Expr.app e1063 e173)
private abbrev e7394 : Expr := (Expr.app e7393 e161)
private abbrev e1232 : Expr := (Expr.app e1052 e161)
private abbrev e1233 : Expr := (Expr.app e1232 e51)
private abbrev e1234 : Expr := (Expr.app e1233 e5)
private abbrev e7395 : Expr := (Expr.app e7394 e1234)
private abbrev e7396 : Expr := (Expr.app e7395 e159)
private abbrev e7397 : Expr := (Expr.app e7396 e147)
private abbrev e7398 : Expr := (Expr.lam e1064 e7397)
private abbrev e7399 : Expr := (Expr.lam e6697 e7398)
private abbrev e7400 : Expr := (Expr.lam e6689 e7399)
private abbrev e7401 : Expr := (Expr.lam e5017 e7400)
private abbrev e7402 : Expr := (Expr.lam e1 e7401)
private abbrev e7403 : Expr := (Expr.app e7363 e7402)
private abbrev e1251 : Expr := (Expr.app e1250 e50)
private abbrev e7404 : Expr := (Expr.app e7403 e1251)
private abbrev e7141 : Expr := (Expr.app e4965 e50)
private abbrev e7142 : Expr := (Expr.app e1259 e7141)
private abbrev e7143 : Expr := (Expr.app e7142 e45)
private abbrev e7405 : Expr := (Expr.app e7404 e7143)
private abbrev e7308 : Expr := (Expr.app e1259 e7164)
private abbrev e7309 : Expr := (Expr.app e7308 e8)
private abbrev e7406 : Expr := (Expr.app e7405 e7309)
private abbrev e7407 : Expr := (Expr.lam e6742 e7406)
private abbrev e7408 : Expr := (Expr.lam e6735 e7407)
private abbrev e7409 : Expr := (Expr.lam e6689 e7408)
private abbrev e7410 : Expr := (Expr.lam e4966 e7409)
private abbrev e7411 : Expr := (Expr.lam e1 e7410)
private abbrev e872 : Expr := (Expr.app e201 e180)
private abbrev e873 : Expr := (Expr.app e872 e161)
private abbrev e874 : Expr := (Expr.app e873 e159)
private abbrev e7167 : Expr := (Expr.pi e7166 e874)
private abbrev e7168 : Expr := (Expr.pi e6889 e7167)
private abbrev e7169 : Expr := (Expr.pi e841 e7168)
private abbrev e7170 : Expr := (Expr.lam e6689 e7169)
private abbrev e7171 : Expr := (Expr.lam e5017 e7170)
private abbrev e7172 : Expr := (Expr.lam e1 e7171)
private abbrev e7173 : Expr := (Expr.app e7158 e7172)
private abbrev e7174 : Expr := (Expr.app e7173 e50)
private abbrev e7175 : Expr := (Expr.app e7174 e45)
private abbrev e7176 : Expr := (Expr.app e7175 e8)
private abbrev e923 : Expr := (Expr.app e201 e50)
private abbrev e924 : Expr := (Expr.app e923 e45)
private abbrev e925 : Expr := (Expr.app e924 e8)
private abbrev e7183 : Expr := (Expr.pi e7182 e925)
private abbrev e7184 : Expr := (Expr.pi e6919 e7183)
private abbrev e7185 : Expr := (Expr.pi e6689 e7184)
private abbrev e7186 : Expr := (Expr.pi e4966 e7185)
private abbrev e7187 : Expr := (Expr.lam e1 e7186)
private abbrev e7188 : Expr := (Expr.app e6912 e7187)
private abbrev e854 : Expr := (Expr.bvar 12)
private abbrev e6955 : Expr := (Expr.app e854 e4964)
private abbrev e6956 : Expr := (Expr.app e6955 e8)
private abbrev e6957 : Expr := (Expr.app e6956 e7)
private abbrev e7194 : Expr := (Expr.pi e7193 e6957)
private abbrev e7195 : Expr := (Expr.pi e6779 e7194)
private abbrev e7196 : Expr := (Expr.lam e5246 e7195)
private abbrev e7197 : Expr := (Expr.app e6942 e7196)
private abbrev e6973 : Expr := (Expr.app e6955 e5145)
private abbrev e6974 : Expr := (Expr.app e6973 e5)
private abbrev e7204 : Expr := (Expr.lam e6785 e6974)
private abbrev e7205 : Expr := (Expr.app e7203 e7204)
private abbrev e7206 : Expr := (Expr.app e7205 e996)
private abbrev e7207 : Expr := (Expr.app e7206 e7)
private abbrev e7216 : Expr := (Expr.app e7207 e7215)
private abbrev e7217 : Expr := (Expr.lam e7201 e7216)
private abbrev e7218 : Expr := (Expr.lam e6785 e7217)
private abbrev e7219 : Expr := (Expr.app e7197 e7218)
private abbrev e7220 : Expr := (Expr.app e7219 e8)
private abbrev e7221 : Expr := (Expr.app e7220 e6999)
private abbrev e7222 : Expr := (Expr.app e7221 e7)
private abbrev e7223 : Expr := (Expr.lam e6940 e7222)
private abbrev e7224 : Expr := (Expr.lam e6779 e7223)
private abbrev e7225 : Expr := (Expr.lam e5246 e7224)
private abbrev e7226 : Expr := (Expr.app e7188 e7225)
private abbrev e7227 : Expr := (Expr.app e7226 e69)
private abbrev e7228 : Expr := (Expr.app e7227 e7008)
private abbrev e7229 : Expr := (Expr.app e7228 e50)
private abbrev e7230 : Expr := (Expr.app e7229 e45)
private abbrev e7231 : Expr := (Expr.lam e6911 e7230)
private abbrev e7232 : Expr := (Expr.app e7176 e7231)
private abbrev e1067 : Expr := (Expr.bvar 15)
private abbrev e1115 : Expr := (Expr.app e1067 e50)
private abbrev e1116 : Expr := (Expr.app e1115 e45)
private abbrev e1117 : Expr := (Expr.app e1116 e8)
private abbrev e7241 : Expr := (Expr.pi e7240 e1117)
private abbrev e7242 : Expr := (Expr.pi e7023 e7241)
private abbrev e7243 : Expr := (Expr.pi e6689 e7242)
private abbrev e7244 : Expr := (Expr.pi e4966 e7243)
private abbrev e7245 : Expr := (Expr.lam e1 e7244)
private abbrev e7246 : Expr := (Expr.app e1065 e7245)
private abbrev e1087 : Expr := (Expr.bvar 16)
private abbrev e1168 : Expr := (Expr.app e1087 e253)
private abbrev e1169 : Expr := (Expr.app e1168 e8)
private abbrev e1170 : Expr := (Expr.app e1169 e7)
private abbrev e7261 : Expr := (Expr.pi e7260 e1170)
private abbrev e7262 : Expr := (Expr.pi e7249 e7261)
private abbrev e7263 : Expr := (Expr.lam e7059 e7262)
private abbrev e7264 : Expr := (Expr.app e7061 e7263)
private abbrev e7097 : Expr := (Expr.app e1168 e7096)
private abbrev e7098 : Expr := (Expr.app e7097 e5)
private abbrev e7273 : Expr := (Expr.lam e7254 e7098)
private abbrev e7274 : Expr := (Expr.app e7272 e7273)
private abbrev e7275 : Expr := (Expr.app e7274 e1201)
private abbrev e7276 : Expr := (Expr.app e7275 e7)
private abbrev e7285 : Expr := (Expr.app e7276 e7284)
private abbrev e7286 : Expr := (Expr.lam e7270 e7285)
private abbrev e7287 : Expr := (Expr.lam e7266 e7286)
private abbrev e7288 : Expr := (Expr.app e7264 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e8)
private abbrev e7290 : Expr := (Expr.app e7289 e7123)
private abbrev e7291 : Expr := (Expr.app e7290 e7)
private abbrev e7292 : Expr := (Expr.lam e7058 e7291)
private abbrev e7293 : Expr := (Expr.lam e7248 e7292)
private abbrev e7294 : Expr := (Expr.lam e7048 e7293)
private abbrev e7295 : Expr := (Expr.app e7246 e7294)
private abbrev e7296 : Expr := (Expr.app e7295 e161)
private abbrev e7297 : Expr := (Expr.app e7296 e1234)
private abbrev e7298 : Expr := (Expr.app e7297 e159)
private abbrev e7299 : Expr := (Expr.app e7298 e147)
private abbrev e7300 : Expr := (Expr.lam e1064 e7299)
private abbrev e7301 : Expr := (Expr.lam e6697 e7300)
private abbrev e7302 : Expr := (Expr.lam e6689 e7301)
private abbrev e7303 : Expr := (Expr.lam e5017 e7302)
private abbrev e7304 : Expr := (Expr.lam e1 e7303)
private abbrev e7305 : Expr := (Expr.app e7232 e7304)
private abbrev e7306 : Expr := (Expr.app e7305 e1251)
private abbrev e7307 : Expr := (Expr.app e7306 e7143)
private abbrev e7310 : Expr := (Expr.app e7307 e7309)
private abbrev e7311 : Expr := (Expr.lam e6707 e7310)
private abbrev e7312 : Expr := (Expr.lam e6695 e7311)
private abbrev e7313 : Expr := (Expr.lam e6689 e7312)
private abbrev e7314 : Expr := (Expr.lam e4966 e7313)
private abbrev e7315 : Expr := (Expr.lam e1 e7314)
private abbrev e7316 : Expr := (Expr.lam e6692 e7315)
private abbrev e822 : Expr := (Expr.app e159 e7)
private abbrev e823 : Expr := (Expr.app e822 e5)
private abbrev e6876 : Expr := (Expr.lam e4966 e823)
private abbrev e6877 : Expr := (Expr.lam e1 e6876)
private abbrev e6878 : Expr := (Expr.app e6875 e6877)
private abbrev e832 : Expr := (Expr.app e180 e7)
private abbrev e833 : Expr := (Expr.app e832 e5)
private abbrev e6879 : Expr := (Expr.lam e4966 e833)
private abbrev e6880 : Expr := (Expr.lam e1 e6879)
private abbrev e6881 : Expr := (Expr.app e4992 e6880)
private abbrev e6882 : Expr := (Expr.app e6881 e7)
private abbrev e6883 : Expr := (Expr.app e6882 e5)
private abbrev e856 : Expr := (Expr.bvar 13)
private abbrev e859 : Expr := (Expr.app e856 e7)
private abbrev e860 : Expr := (Expr.app e859 e5)
private abbrev e6890 : Expr := (Expr.lam e4966 e860)
private abbrev e6891 : Expr := (Expr.lam e1 e6890)
private abbrev e6892 : Expr := (Expr.app e4992 e6891)
private abbrev e6893 : Expr := (Expr.app e6892 e161)
private abbrev e6894 : Expr := (Expr.app e6893 e159)
private abbrev e6895 : Expr := (Expr.app e846 e6894)
private abbrev e6896 : Expr := (Expr.app e6895 e147)
private abbrev e6897 : Expr := (Expr.app e6892 e50)
private abbrev e6898 : Expr := (Expr.app e6897 e45)
private abbrev e6899 : Expr := (Expr.app e6896 e6898)
private abbrev e6900 : Expr := (Expr.app e6899 e8)
private abbrev e6901 : Expr := (Expr.pi e6900 e874)
private abbrev e6902 : Expr := (Expr.pi e6889 e6901)
private abbrev e6903 : Expr := (Expr.pi e841 e6902)
private abbrev e6904 : Expr := (Expr.lam e6883 e6903)
private abbrev e6905 : Expr := (Expr.lam e5017 e6904)
private abbrev e6906 : Expr := (Expr.lam e1 e6905)
private abbrev e6907 : Expr := (Expr.app e6878 e6906)
private abbrev e6908 : Expr := (Expr.app e6907 e50)
private abbrev e6909 : Expr := (Expr.app e6908 e45)
private abbrev e6910 : Expr := (Expr.app e6909 e8)
private abbrev e6913 : Expr := (Expr.app e4992 e5162)
private abbrev e6914 : Expr := (Expr.app e6913 e7)
private abbrev e6915 : Expr := (Expr.app e6914 e5)
private abbrev e6920 : Expr := (Expr.app e6892 e45)
private abbrev e6921 : Expr := (Expr.app e6920 e8)
private abbrev e6922 : Expr := (Expr.app e846 e6921)
private abbrev e6923 : Expr := (Expr.app e6922 e7)
private abbrev e6924 : Expr := (Expr.app e6892 e4964)
private abbrev e6925 : Expr := (Expr.app e6924 e5145)
private abbrev e6926 : Expr := (Expr.app e6923 e6925)
private abbrev e6927 : Expr := (Expr.app e5147 e6891)
private abbrev e6928 : Expr := (Expr.app e6926 e6927)
private abbrev e6929 : Expr := (Expr.pi e6928 e925)
private abbrev e6930 : Expr := (Expr.pi e6919 e6929)
private abbrev e6931 : Expr := (Expr.pi e6915 e6930)
private abbrev e6932 : Expr := (Expr.pi e4966 e6931)
private abbrev e6933 : Expr := (Expr.lam e1 e6932)
private abbrev e6934 : Expr := (Expr.app e6912 e6933)
private abbrev e6935 : Expr := (Expr.app e6881 e4964)
private abbrev e6936 : Expr := (Expr.app e6935 e5)
private abbrev e6943 : Expr := (Expr.app e6924 e5)
private abbrev e949 : Expr := (Expr.bvar 14)
private abbrev e952 : Expr := (Expr.app e949 e7)
private abbrev e953 : Expr := (Expr.app e952 e5)
private abbrev e6944 : Expr := (Expr.lam e4966 e953)
private abbrev e6945 : Expr := (Expr.lam e1 e6944)
private abbrev e6946 : Expr := (Expr.app e4992 e6945)
private abbrev e6947 : Expr := (Expr.app e6946 e4964)
private abbrev e6948 : Expr := (Expr.app e6947 e7)
private abbrev e6949 : Expr := (Expr.app e846 e6948)
private abbrev e6950 : Expr := (Expr.app e6949 e5)
private abbrev e6951 : Expr := (Expr.app e6947 e5145)
private abbrev e6952 : Expr := (Expr.app e6950 e6951)
private abbrev e6953 : Expr := (Expr.app e5147 e6945)
private abbrev e6954 : Expr := (Expr.app e6952 e6953)
private abbrev e6958 : Expr := (Expr.pi e6954 e6957)
private abbrev e6959 : Expr := (Expr.pi e6943 e6958)
private abbrev e6960 : Expr := (Expr.lam e5246 e6959)
private abbrev e6961 : Expr := (Expr.app e6942 e6960)
private abbrev e977 : Expr := (Expr.app e854 e7)
private abbrev e978 : Expr := (Expr.app e977 e5)
private abbrev e6962 : Expr := (Expr.lam e4966 e978)
private abbrev e6963 : Expr := (Expr.lam e1 e6962)
private abbrev e6964 : Expr := (Expr.app e4992 e6963)
private abbrev e6965 : Expr := (Expr.app e6964 e4964)
private abbrev e6966 : Expr := (Expr.app e6965 e5145)
private abbrev e6967 : Expr := (Expr.app e846 e6925)
private abbrev e6968 : Expr := (Expr.app e6967 e5)
private abbrev e6969 : Expr := (Expr.app e6968 e6925)
private abbrev e6970 : Expr := (Expr.app e6969 e6927)
private abbrev e6971 : Expr := (Expr.app e943 e6951)
private abbrev e6972 : Expr := (Expr.app e6971 e6953)
private abbrev e6975 : Expr := (Expr.lam e6951 e6974)
private abbrev e6976 : Expr := (Expr.app e6972 e6975)
private abbrev e6977 : Expr := (Expr.app e6976 e996)
private abbrev e6978 : Expr := (Expr.app e6977 e7)
private abbrev e6979 : Expr := (Expr.app e1010 e6951)
private abbrev e6980 : Expr := (Expr.app e6979 e7)
private abbrev e6981 : Expr := (Expr.app e6980 e6953)
private abbrev e6982 : Expr := (Expr.app e1025 e6951)
private abbrev e6983 : Expr := (Expr.app e6982 e7)
private abbrev e6984 : Expr := (Expr.app e6983 e6953)
private abbrev e6985 : Expr := (Expr.app e6984 e5)
private abbrev e6986 : Expr := (Expr.app e6981 e6985)
private abbrev e6987 : Expr := (Expr.app e6978 e6986)
private abbrev e6988 : Expr := (Expr.lam e6970 e6987)
private abbrev e6989 : Expr := (Expr.lam e6966 e6988)
private abbrev e6990 : Expr := (Expr.app e6961 e6989)
private abbrev e6991 : Expr := (Expr.app e6990 e8)
private abbrev e7000 : Expr := (Expr.app e6991 e6999)
private abbrev e7001 : Expr := (Expr.app e7000 e7)
private abbrev e7002 : Expr := (Expr.lam e6940 e7001)
private abbrev e7003 : Expr := (Expr.lam e6936 e7002)
private abbrev e7004 : Expr := (Expr.lam e5246 e7003)
private abbrev e7005 : Expr := (Expr.app e6934 e7004)
private abbrev e7006 : Expr := (Expr.app e7005 e69)
private abbrev e7009 : Expr := (Expr.app e7006 e7008)
private abbrev e7010 : Expr := (Expr.app e7009 e50)
private abbrev e7011 : Expr := (Expr.app e7010 e45)
private abbrev e7012 : Expr := (Expr.lam e6911 e7011)
private abbrev e7013 : Expr := (Expr.app e6910 e7012)
private abbrev e1061 : Expr := (Expr.app e161 e8)
private abbrev e1062 : Expr := (Expr.app e1061 e7)
private abbrev e1070 : Expr := (Expr.app e1067 e7)
private abbrev e1071 : Expr := (Expr.app e1070 e5)
private abbrev e7014 : Expr := (Expr.lam e4966 e1071)
private abbrev e7015 : Expr := (Expr.lam e1 e7014)
private abbrev e7016 : Expr := (Expr.app e4992 e7015)
private abbrev e7017 : Expr := (Expr.app e7016 e7)
private abbrev e7018 : Expr := (Expr.app e7017 e5)
private abbrev e1089 : Expr := (Expr.bvar 17)
private abbrev e1092 : Expr := (Expr.app e1089 e7)
private abbrev e1093 : Expr := (Expr.app e1092 e5)
private abbrev e7024 : Expr := (Expr.lam e4966 e1093)
private abbrev e7025 : Expr := (Expr.lam e1 e7024)
private abbrev e7026 : Expr := (Expr.app e4992 e7025)
private abbrev e7027 : Expr := (Expr.app e7026 e45)
private abbrev e7028 : Expr := (Expr.app e7027 e8)
private abbrev e7029 : Expr := (Expr.app e846 e7028)
private abbrev e7030 : Expr := (Expr.app e7029 e7)
private abbrev e7031 : Expr := (Expr.app e7026 e1101)
private abbrev e7034 : Expr := (Expr.app e7031 e7033)
private abbrev e7035 : Expr := (Expr.app e7030 e7034)
private abbrev e7036 : Expr := (Expr.app e5160 e7025)
private abbrev e7037 : Expr := (Expr.app e7036 e159)
private abbrev e7038 : Expr := (Expr.app e7037 e147)
private abbrev e7039 : Expr := (Expr.app e7038 e97)
private abbrev e7040 : Expr := (Expr.app e7039 e69)
private abbrev e7041 : Expr := (Expr.app e7035 e7040)
private abbrev e7042 : Expr := (Expr.pi e7041 e1117)
private abbrev e7043 : Expr := (Expr.pi e7023 e7042)
private abbrev e7044 : Expr := (Expr.pi e7018 e7043)
private abbrev e7045 : Expr := (Expr.pi e4966 e7044)
private abbrev e7046 : Expr := (Expr.lam e1 e7045)
private abbrev e7047 : Expr := (Expr.app e1065 e7046)
private abbrev e7049 : Expr := (Expr.app e6946 e1125)
private abbrev e7050 : Expr := (Expr.app e7049 e5)
private abbrev e7062 : Expr := (Expr.app e7031 e5)
private abbrev e1144 : Expr := (Expr.bvar 18)
private abbrev e1147 : Expr := (Expr.app e1144 e7)
private abbrev e1148 : Expr := (Expr.app e1147 e5)
private abbrev e7063 : Expr := (Expr.lam e4966 e1148)
private abbrev e7064 : Expr := (Expr.lam e1 e7063)
private abbrev e7065 : Expr := (Expr.app e4992 e7064)
private abbrev e7066 : Expr := (Expr.app e7065 e237)
private abbrev e7067 : Expr := (Expr.app e7066 e7)
private abbrev e7068 : Expr := (Expr.app e846 e7067)
private abbrev e7069 : Expr := (Expr.app e7068 e5)
private abbrev e7072 : Expr := (Expr.app e7066 e7071)
private abbrev e7073 : Expr := (Expr.app e7069 e7072)
private abbrev e7074 : Expr := (Expr.app e5160 e7064)
private abbrev e7075 : Expr := (Expr.app e7074 e161)
private abbrev e7076 : Expr := (Expr.app e7075 e159)
private abbrev e7077 : Expr := (Expr.app e7076 e147)
private abbrev e7078 : Expr := (Expr.app e7077 e97)
private abbrev e7079 : Expr := (Expr.app e7073 e7078)
private abbrev e7080 : Expr := (Expr.pi e7079 e1170)
private abbrev e7081 : Expr := (Expr.pi e7062 e7080)
private abbrev e7082 : Expr := (Expr.lam e7059 e7081)
private abbrev e7083 : Expr := (Expr.app e7061 e7082)
private abbrev e1178 : Expr := (Expr.app e1087 e7)
private abbrev e1179 : Expr := (Expr.app e1178 e5)
private abbrev e7084 : Expr := (Expr.lam e4966 e1179)
private abbrev e7085 : Expr := (Expr.lam e1 e7084)
private abbrev e7086 : Expr := (Expr.app e4992 e7085)
private abbrev e7087 : Expr := (Expr.app e7086 e247)
private abbrev e7088 : Expr := (Expr.app e7087 e7022)
private abbrev e7089 : Expr := (Expr.app e846 e7034)
private abbrev e7090 : Expr := (Expr.app e7089 e5)
private abbrev e7091 : Expr := (Expr.app e7090 e7034)
private abbrev e7092 : Expr := (Expr.app e7091 e7040)
private abbrev e7093 : Expr := (Expr.app e943 e7072)
private abbrev e7094 : Expr := (Expr.app e7093 e7078)
private abbrev e7099 : Expr := (Expr.lam e7072 e7098)
private abbrev e7100 : Expr := (Expr.app e7094 e7099)
private abbrev e7101 : Expr := (Expr.app e7100 e1201)
private abbrev e7102 : Expr := (Expr.app e7101 e7)
private abbrev e7103 : Expr := (Expr.app e1010 e7072)
private abbrev e7104 : Expr := (Expr.app e7103 e7)
private abbrev e7105 : Expr := (Expr.app e7104 e7078)
private abbrev e7106 : Expr := (Expr.app e1025 e7072)
private abbrev e7107 : Expr := (Expr.app e7106 e7)
private abbrev e7108 : Expr := (Expr.app e7107 e7078)
private abbrev e7109 : Expr := (Expr.app e7108 e5)
private abbrev e7110 : Expr := (Expr.app e7105 e7109)
private abbrev e7111 : Expr := (Expr.app e7102 e7110)
private abbrev e7112 : Expr := (Expr.lam e7092 e7111)
private abbrev e7113 : Expr := (Expr.lam e7088 e7112)
private abbrev e7114 : Expr := (Expr.app e7083 e7113)
private abbrev e7115 : Expr := (Expr.app e7114 e8)
private abbrev e7124 : Expr := (Expr.app e7115 e7123)
private abbrev e7125 : Expr := (Expr.app e7124 e7)
private abbrev e7126 : Expr := (Expr.lam e7058 e7125)
private abbrev e7127 : Expr := (Expr.lam e7050 e7126)
private abbrev e7128 : Expr := (Expr.lam e7048 e7127)
private abbrev e7129 : Expr := (Expr.app e7047 e7128)
private abbrev e7130 : Expr := (Expr.app e7129 e161)
private abbrev e7131 : Expr := (Expr.app e7130 e1234)
private abbrev e7132 : Expr := (Expr.app e7131 e159)
private abbrev e7133 : Expr := (Expr.app e7132 e147)
private abbrev e7134 : Expr := (Expr.lam e1064 e7133)
private abbrev e7135 : Expr := (Expr.lam e1062 e7134)
private abbrev e7136 : Expr := (Expr.lam e6883 e7135)
private abbrev e7137 : Expr := (Expr.lam e5017 e7136)
private abbrev e7138 : Expr := (Expr.lam e1 e7137)
private abbrev e7139 : Expr := (Expr.app e7013 e7138)
private abbrev e7140 : Expr := (Expr.app e7139 e1251)
private abbrev e7144 : Expr := (Expr.app e7140 e7143)
private abbrev e7145 : Expr := (Expr.app e4992 e6877)
private abbrev e7146 : Expr := (Expr.app e7145 e50)
private abbrev e7147 : Expr := (Expr.app e7146 e45)
private abbrev e7148 : Expr := (Expr.app e1259 e7147)
private abbrev e7149 : Expr := (Expr.app e7148 e8)
private abbrev e7150 : Expr := (Expr.app e7144 e7149)
private abbrev e7151 : Expr := (Expr.lam e5172 e7150)
private abbrev e7152 : Expr := (Expr.lam e5150 e7151)
private abbrev e7153 : Expr := (Expr.lam e5143 e7152)
private abbrev e7154 : Expr := (Expr.lam e4966 e7153)
private abbrev e7155 : Expr := (Expr.lam e1 e7154)
private abbrev e7156 : Expr := (Expr.lam e5138 e7155)
private abbrev e7157 : Expr := (Expr.lam e4983 e7156)
private abbrev e819 : Expr := (Expr.app e818 e147)
private abbrev e820 : Expr := (Expr.app e33 e159)
private abbrev e821 : Expr := (Expr.app e820 e5)
private abbrev e824 : Expr := (Expr.lam e821 e823)
private abbrev e825 : Expr := (Expr.lam e1 e824)
private abbrev e826 : Expr := (Expr.app e819 e825)
private abbrev e827 : Expr := (Expr.app e30 e159)
private abbrev e828 : Expr := (Expr.app e827 e5)
private abbrev e829 : Expr := (Expr.app e68 e161)
private abbrev e830 : Expr := (Expr.app e33 e180)
private abbrev e831 : Expr := (Expr.app e830 e5)
private abbrev e834 : Expr := (Expr.lam e831 e833)
private abbrev e835 : Expr := (Expr.lam e1 e834)
private abbrev e836 : Expr := (Expr.app e829 e835)
private abbrev e837 : Expr := (Expr.app e836 e7)
private abbrev e838 : Expr := (Expr.app e837 e5)
private abbrev e847 : Expr := (Expr.app e202 e159)
private abbrev e848 : Expr := (Expr.app e846 e847)
private abbrev e849 : Expr := (Expr.app e848 e147)
private abbrev e850 : Expr := (Expr.app e30 e201)
private abbrev e851 : Expr := (Expr.app e850 e45)
private abbrev e852 : Expr := (Expr.app e849 e851)
private abbrev e853 : Expr := (Expr.app e852 e8)
private abbrev e855 : Expr := (Expr.app e68 e854)
private abbrev e857 : Expr := (Expr.app e33 e856)
private abbrev e858 : Expr := (Expr.app e857 e5)
private abbrev e861 : Expr := (Expr.lam e858 e860)
private abbrev e862 : Expr := (Expr.lam e1 e861)
private abbrev e863 : Expr := (Expr.app e855 e862)
private abbrev e864 : Expr := (Expr.app e863 e161)
private abbrev e865 : Expr := (Expr.app e864 e159)
private abbrev e866 : Expr := (Expr.app e846 e865)
private abbrev e867 : Expr := (Expr.app e866 e147)
private abbrev e868 : Expr := (Expr.app e863 e50)
private abbrev e869 : Expr := (Expr.app e868 e45)
private abbrev e870 : Expr := (Expr.app e867 e869)
private abbrev e871 : Expr := (Expr.app e870 e8)
private abbrev e875 : Expr := (Expr.pi e871 e874)
private abbrev e876 : Expr := (Expr.pi e853 e875)
private abbrev e877 : Expr := (Expr.pi e841 e876)
private abbrev e878 : Expr := (Expr.lam e838 e877)
private abbrev e879 : Expr := (Expr.lam e828 e878)
private abbrev e880 : Expr := (Expr.lam e1 e879)
private abbrev e881 : Expr := (Expr.app e826 e880)
private abbrev e882 : Expr := (Expr.app e881 e50)
private abbrev e883 : Expr := (Expr.app e882 e45)
private abbrev e884 : Expr := (Expr.app e883 e8)
private abbrev e886 : Expr := (Expr.app e885 e147)
private abbrev e900 : Expr := (Expr.app e899 e159)
private abbrev e901 : Expr := (Expr.app e68 e180)
private abbrev e902 : Expr := (Expr.app e901 e207)
private abbrev e903 : Expr := (Expr.app e902 e7)
private abbrev e904 : Expr := (Expr.app e903 e5)
private abbrev e905 : Expr := (Expr.app e202 e8)
private abbrev e906 : Expr := (Expr.app e846 e905)
private abbrev e907 : Expr := (Expr.app e906 e7)
private abbrev e908 : Expr := (Expr.app e850 e201)
private abbrev e909 : Expr := (Expr.app e907 e908)
private abbrev e910 : Expr := (Expr.app e135 e201)
private abbrev e911 : Expr := (Expr.app e909 e910)
private abbrev e912 : Expr := (Expr.app e863 e45)
private abbrev e913 : Expr := (Expr.app e912 e8)
private abbrev e914 : Expr := (Expr.app e846 e913)
private abbrev e915 : Expr := (Expr.app e914 e7)
private abbrev e916 : Expr := (Expr.app e863 e854)
private abbrev e917 : Expr := (Expr.app e135 e854)
private abbrev e918 : Expr := (Expr.app e916 e917)
private abbrev e919 : Expr := (Expr.app e915 e918)
private abbrev e920 : Expr := (Expr.app e145 e854)
private abbrev e921 : Expr := (Expr.app e920 e862)
private abbrev e922 : Expr := (Expr.app e919 e921)
private abbrev e926 : Expr := (Expr.pi e922 e925)
private abbrev e927 : Expr := (Expr.pi e911 e926)
private abbrev e928 : Expr := (Expr.pi e904 e927)
private abbrev e929 : Expr := (Expr.pi e163 e928)
private abbrev e930 : Expr := (Expr.lam e1 e929)
private abbrev e931 : Expr := (Expr.app e900 e930)
private abbrev e932 : Expr := (Expr.app e820 e159)
private abbrev e933 : Expr := (Expr.app e836 e161)
private abbrev e934 : Expr := (Expr.app e933 e5)
private abbrev e935 : Expr := (Expr.app e830 e180)
private abbrev e936 : Expr := (Expr.app e846 e935)
private abbrev e937 : Expr := (Expr.app e936 e7)
private abbrev e938 : Expr := (Expr.app e30 e180)
private abbrev e939 : Expr := (Expr.app e938 e180)
private abbrev e940 : Expr := (Expr.app e937 e939)
private abbrev e941 : Expr := (Expr.app e135 e180)
private abbrev e942 : Expr := (Expr.app e940 e941)
private abbrev e944 : Expr := (Expr.app e202 e201)
private abbrev e945 : Expr := (Expr.app e943 e944)
private abbrev e946 : Expr := (Expr.app e945 e910)
private abbrev e947 : Expr := (Expr.app e916 e5)
private abbrev e948 : Expr := (Expr.app e68 e856)
private abbrev e950 : Expr := (Expr.app e33 e949)
private abbrev e951 : Expr := (Expr.app e950 e5)
private abbrev e954 : Expr := (Expr.lam e951 e953)
private abbrev e955 : Expr := (Expr.lam e1 e954)
private abbrev e956 : Expr := (Expr.app e948 e955)
private abbrev e957 : Expr := (Expr.app e956 e856)
private abbrev e958 : Expr := (Expr.app e957 e7)
private abbrev e959 : Expr := (Expr.app e846 e958)
private abbrev e960 : Expr := (Expr.app e959 e5)
private abbrev e961 : Expr := (Expr.app e135 e856)
private abbrev e962 : Expr := (Expr.app e957 e961)
private abbrev e963 : Expr := (Expr.app e960 e962)
private abbrev e964 : Expr := (Expr.app e145 e856)
private abbrev e965 : Expr := (Expr.app e964 e955)
private abbrev e966 : Expr := (Expr.app e963 e965)
private abbrev e967 : Expr := (Expr.app e854 e949)
private abbrev e968 : Expr := (Expr.app e967 e8)
private abbrev e969 : Expr := (Expr.app e968 e7)
private abbrev e970 : Expr := (Expr.pi e966 e969)
private abbrev e971 : Expr := (Expr.pi e947 e970)
private abbrev e972 : Expr := (Expr.lam e944 e971)
private abbrev e973 : Expr := (Expr.app e946 e972)
private abbrev e974 : Expr := (Expr.app e68 e201)
private abbrev e975 : Expr := (Expr.app e33 e854)
private abbrev e976 : Expr := (Expr.app e975 e5)
private abbrev e979 : Expr := (Expr.lam e976 e978)
private abbrev e980 : Expr := (Expr.lam e1 e979)
private abbrev e981 : Expr := (Expr.app e974 e980)
private abbrev e982 : Expr := (Expr.app e981 e201)
private abbrev e983 : Expr := (Expr.app e982 e910)
private abbrev e984 : Expr := (Expr.app e846 e918)
private abbrev e985 : Expr := (Expr.app e984 e5)
private abbrev e986 : Expr := (Expr.app e985 e918)
private abbrev e987 : Expr := (Expr.app e986 e921)
private abbrev e988 : Expr := (Expr.app e943 e962)
private abbrev e989 : Expr := (Expr.app e988 e965)
private abbrev e990 : Expr := (Expr.app e135 e949)
private abbrev e991 : Expr := (Expr.app e967 e990)
private abbrev e992 : Expr := (Expr.app e991 e5)
private abbrev e993 : Expr := (Expr.lam e962 e992)
private abbrev e994 : Expr := (Expr.app e989 e993)
private abbrev e997 : Expr := (Expr.app e994 e996)
private abbrev e998 : Expr := (Expr.app e997 e7)
private abbrev e1011 : Expr := (Expr.app e1010 e962)
private abbrev e1012 : Expr := (Expr.app e1011 e7)
private abbrev e1013 : Expr := (Expr.app e1012 e965)
private abbrev e1026 : Expr := (Expr.app e1025 e962)
private abbrev e1027 : Expr := (Expr.app e1026 e7)
private abbrev e1028 : Expr := (Expr.app e1027 e965)
private abbrev e1029 : Expr := (Expr.app e1028 e5)
private abbrev e1030 : Expr := (Expr.app e1013 e1029)
private abbrev e1031 : Expr := (Expr.app e998 e1030)
private abbrev e1032 : Expr := (Expr.lam e987 e1031)
private abbrev e1033 : Expr := (Expr.lam e983 e1032)
private abbrev e1034 : Expr := (Expr.app e973 e1033)
private abbrev e1035 : Expr := (Expr.app e1034 e8)
private abbrev e1036 : Expr := (Expr.app e1010 e944)
private abbrev e1037 : Expr := (Expr.app e1036 e8)
private abbrev e1038 : Expr := (Expr.app e1037 e910)
private abbrev e1039 : Expr := (Expr.app e1025 e944)
private abbrev e1040 : Expr := (Expr.app e1039 e8)
private abbrev e1041 : Expr := (Expr.app e1040 e910)
private abbrev e1042 : Expr := (Expr.app e1041 e5)
private abbrev e1043 : Expr := (Expr.app e1038 e1042)
private abbrev e1044 : Expr := (Expr.app e1035 e1043)
private abbrev e1045 : Expr := (Expr.app e1044 e7)
private abbrev e1046 : Expr := (Expr.lam e942 e1045)
private abbrev e1047 : Expr := (Expr.lam e934 e1046)
private abbrev e1048 : Expr := (Expr.lam e932 e1047)
private abbrev e1049 : Expr := (Expr.app e931 e1048)
private abbrev e1050 : Expr := (Expr.app e1049 e69)
private abbrev e1054 : Expr := (Expr.app e1053 e159)
private abbrev e1055 : Expr := (Expr.app e1054 e5)
private abbrev e1056 : Expr := (Expr.app e1050 e1055)
private abbrev e1057 : Expr := (Expr.app e1056 e50)
private abbrev e1058 : Expr := (Expr.app e1057 e45)
private abbrev e1059 : Expr := (Expr.lam e886 e1058)
private abbrev e1060 : Expr := (Expr.app e884 e1059)
private abbrev e1066 : Expr := (Expr.app e68 e949)
private abbrev e1068 : Expr := (Expr.app e33 e1067)
private abbrev e1069 : Expr := (Expr.app e1068 e5)
private abbrev e1072 : Expr := (Expr.lam e1069 e1071)
private abbrev e1073 : Expr := (Expr.lam e1 e1072)
private abbrev e1074 : Expr := (Expr.app e1066 e1073)
private abbrev e1075 : Expr := (Expr.app e1074 e7)
private abbrev e1076 : Expr := (Expr.app e1075 e5)
private abbrev e1077 : Expr := (Expr.app e1068 e8)
private abbrev e1078 : Expr := (Expr.app e846 e1077)
private abbrev e1079 : Expr := (Expr.app e1078 e7)
private abbrev e1080 : Expr := (Expr.app e30 e1067)
private abbrev e1081 : Expr := (Expr.app e1080 e247)
private abbrev e1082 : Expr := (Expr.app e1079 e1081)
private abbrev e1083 : Expr := (Expr.app e179 e1067)
private abbrev e1084 : Expr := (Expr.app e1083 e147)
private abbrev e1085 : Expr := (Expr.app e1084 e97)
private abbrev e1086 : Expr := (Expr.app e1082 e1085)
private abbrev e1088 : Expr := (Expr.app e68 e1087)
private abbrev e1090 : Expr := (Expr.app e33 e1089)
private abbrev e1091 : Expr := (Expr.app e1090 e5)
private abbrev e1094 : Expr := (Expr.lam e1091 e1093)
private abbrev e1095 : Expr := (Expr.lam e1 e1094)
private abbrev e1096 : Expr := (Expr.app e1088 e1095)
private abbrev e1097 : Expr := (Expr.app e1096 e45)
private abbrev e1098 : Expr := (Expr.app e1097 e8)
private abbrev e1099 : Expr := (Expr.app e846 e1098)
private abbrev e1100 : Expr := (Expr.app e1099 e7)
private abbrev e1102 : Expr := (Expr.app e1096 e1101)
private abbrev e1103 : Expr := (Expr.app e179 e1087)
private abbrev e1104 : Expr := (Expr.app e1103 e159)
private abbrev e1105 : Expr := (Expr.app e1104 e147)
private abbrev e1106 : Expr := (Expr.app e1102 e1105)
private abbrev e1107 : Expr := (Expr.app e1100 e1106)
private abbrev e1108 : Expr := (Expr.app e199 e1087)
private abbrev e1109 : Expr := (Expr.app e1108 e1095)
private abbrev e1110 : Expr := (Expr.app e1109 e159)
private abbrev e1111 : Expr := (Expr.app e1110 e147)
private abbrev e1112 : Expr := (Expr.app e1111 e97)
private abbrev e1113 : Expr := (Expr.app e1112 e69)
private abbrev e1114 : Expr := (Expr.app e1107 e1113)
private abbrev e1118 : Expr := (Expr.pi e1114 e1117)
private abbrev e1119 : Expr := (Expr.pi e1086 e1118)
private abbrev e1120 : Expr := (Expr.pi e1076 e1119)
private abbrev e1121 : Expr := (Expr.pi e858 e1120)
private abbrev e1122 : Expr := (Expr.lam e1 e1121)
private abbrev e1123 : Expr := (Expr.app e1065 e1122)
private abbrev e1124 : Expr := (Expr.app e975 e51)
private abbrev e1126 : Expr := (Expr.app e956 e1125)
private abbrev e1127 : Expr := (Expr.app e1126 e5)
private abbrev e1129 : Expr := (Expr.app e950 e1128)
private abbrev e1130 : Expr := (Expr.app e846 e1129)
private abbrev e1131 : Expr := (Expr.app e1130 e7)
private abbrev e1132 : Expr := (Expr.app e30 e949)
private abbrev e1133 : Expr := (Expr.app e1132 e1128)
private abbrev e1134 : Expr := (Expr.app e1131 e1133)
private abbrev e1135 : Expr := (Expr.app e179 e949)
private abbrev e1136 : Expr := (Expr.app e1135 e97)
private abbrev e1137 : Expr := (Expr.app e1136 e69)
private abbrev e1138 : Expr := (Expr.app e1134 e1137)
private abbrev e1139 : Expr := (Expr.app e1068 e247)
private abbrev e1140 : Expr := (Expr.app e943 e1139)
private abbrev e1141 : Expr := (Expr.app e1140 e1085)
private abbrev e1142 : Expr := (Expr.app e1102 e5)
private abbrev e1143 : Expr := (Expr.app e68 e1089)
private abbrev e1145 : Expr := (Expr.app e33 e1144)
private abbrev e1146 : Expr := (Expr.app e1145 e5)
private abbrev e1149 : Expr := (Expr.lam e1146 e1148)
private abbrev e1150 : Expr := (Expr.lam e1 e1149)
private abbrev e1151 : Expr := (Expr.app e1143 e1150)
private abbrev e1152 : Expr := (Expr.app e1151 e237)
private abbrev e1153 : Expr := (Expr.app e1152 e7)
private abbrev e1154 : Expr := (Expr.app e846 e1153)
private abbrev e1155 : Expr := (Expr.app e1154 e5)
private abbrev e1156 : Expr := (Expr.app e179 e1089)
private abbrev e1157 : Expr := (Expr.app e1156 e161)
private abbrev e1158 : Expr := (Expr.app e1157 e159)
private abbrev e1159 : Expr := (Expr.app e1152 e1158)
private abbrev e1160 : Expr := (Expr.app e1155 e1159)
private abbrev e1161 : Expr := (Expr.app e199 e1089)
private abbrev e1162 : Expr := (Expr.app e1161 e1150)
private abbrev e1163 : Expr := (Expr.app e1162 e161)
private abbrev e1164 : Expr := (Expr.app e1163 e159)
private abbrev e1165 : Expr := (Expr.app e1164 e147)
private abbrev e1166 : Expr := (Expr.app e1165 e97)
private abbrev e1167 : Expr := (Expr.app e1160 e1166)
private abbrev e1171 : Expr := (Expr.pi e1167 e1170)
private abbrev e1172 : Expr := (Expr.pi e1142 e1171)
private abbrev e1173 : Expr := (Expr.lam e1139 e1172)
private abbrev e1174 : Expr := (Expr.app e1141 e1173)
private abbrev e1175 : Expr := (Expr.app e68 e1067)
private abbrev e1176 : Expr := (Expr.app e33 e1087)
private abbrev e1177 : Expr := (Expr.app e1176 e5)
private abbrev e1180 : Expr := (Expr.lam e1177 e1179)
private abbrev e1181 : Expr := (Expr.lam e1 e1180)
private abbrev e1182 : Expr := (Expr.app e1175 e1181)
private abbrev e1183 : Expr := (Expr.app e1182 e247)
private abbrev e1184 : Expr := (Expr.app e1183 e1085)
private abbrev e1185 : Expr := (Expr.app e846 e1106)
private abbrev e1186 : Expr := (Expr.app e1185 e5)
private abbrev e1187 : Expr := (Expr.app e1186 e1106)
private abbrev e1188 : Expr := (Expr.app e1187 e1113)
private abbrev e1189 : Expr := (Expr.app e943 e1159)
private abbrev e1190 : Expr := (Expr.app e1189 e1166)
private abbrev e1191 : Expr := (Expr.app e179 e1144)
private abbrev e1192 : Expr := (Expr.app e1191 e180)
private abbrev e1193 : Expr := (Expr.app e1192 e161)
private abbrev e1194 : Expr := (Expr.app e1168 e1193)
private abbrev e1195 : Expr := (Expr.app e1194 e5)
private abbrev e1196 : Expr := (Expr.lam e1159 e1195)
private abbrev e1197 : Expr := (Expr.app e1190 e1196)
private abbrev e1202 : Expr := (Expr.app e1197 e1201)
private abbrev e1203 : Expr := (Expr.app e1202 e7)
private abbrev e1204 : Expr := (Expr.app e1010 e1159)
private abbrev e1205 : Expr := (Expr.app e1204 e7)
private abbrev e1206 : Expr := (Expr.app e1205 e1166)
private abbrev e1207 : Expr := (Expr.app e1025 e1159)
private abbrev e1208 : Expr := (Expr.app e1207 e7)
private abbrev e1209 : Expr := (Expr.app e1208 e1166)
private abbrev e1210 : Expr := (Expr.app e1209 e5)
private abbrev e1211 : Expr := (Expr.app e1206 e1210)
private abbrev e1212 : Expr := (Expr.app e1203 e1211)
private abbrev e1213 : Expr := (Expr.lam e1188 e1212)
private abbrev e1214 : Expr := (Expr.lam e1184 e1213)
private abbrev e1215 : Expr := (Expr.app e1174 e1214)
private abbrev e1216 : Expr := (Expr.app e1215 e8)
private abbrev e1217 : Expr := (Expr.app e1010 e1139)
private abbrev e1218 : Expr := (Expr.app e1217 e8)
private abbrev e1219 : Expr := (Expr.app e1218 e1085)
private abbrev e1220 : Expr := (Expr.app e1025 e1139)
private abbrev e1221 : Expr := (Expr.app e1220 e8)
private abbrev e1222 : Expr := (Expr.app e1221 e1085)
private abbrev e1223 : Expr := (Expr.app e1222 e5)
private abbrev e1224 : Expr := (Expr.app e1219 e1223)
private abbrev e1225 : Expr := (Expr.app e1216 e1224)
private abbrev e1226 : Expr := (Expr.app e1225 e7)
private abbrev e1227 : Expr := (Expr.lam e1138 e1226)
private abbrev e1228 : Expr := (Expr.lam e1127 e1227)
private abbrev e1229 : Expr := (Expr.lam e1124 e1228)
private abbrev e1230 : Expr := (Expr.app e1123 e1229)
private abbrev e1231 : Expr := (Expr.app e1230 e161)
private abbrev e1235 : Expr := (Expr.app e1231 e1234)
private abbrev e1236 : Expr := (Expr.app e1235 e159)
private abbrev e1237 : Expr := (Expr.app e1236 e147)
private abbrev e1238 : Expr := (Expr.lam e1064 e1237)
private abbrev e1239 : Expr := (Expr.lam e1062 e1238)
private abbrev e1240 : Expr := (Expr.lam e838 e1239)
private abbrev e1241 : Expr := (Expr.lam e828 e1240)
private abbrev e1242 : Expr := (Expr.lam e1 e1241)
private abbrev e1243 : Expr := (Expr.app e1060 e1242)
private abbrev e1252 : Expr := (Expr.app e1243 e1251)
private abbrev e1260 : Expr := (Expr.app e148 e50)
private abbrev e1261 : Expr := (Expr.app e1259 e1260)
private abbrev e1262 : Expr := (Expr.app e1261 e45)
private abbrev e1263 : Expr := (Expr.app e1252 e1262)
private abbrev e1264 : Expr := (Expr.app e68 e147)
private abbrev e1265 : Expr := (Expr.app e1264 e825)
private abbrev e1266 : Expr := (Expr.app e1265 e50)
private abbrev e1267 : Expr := (Expr.app e1266 e45)
private abbrev e1268 : Expr := (Expr.app e1259 e1267)
private abbrev e1269 : Expr := (Expr.app e1268 e8)
private abbrev e1270 : Expr := (Expr.app e1263 e1269)
private abbrev e1271 : Expr := (Expr.lam e217 e1270)
private abbrev e1272 : Expr := (Expr.lam e156 e1271)
private abbrev e1273 : Expr := (Expr.lam e129 e1272)
private abbrev e1274 : Expr := (Expr.lam e47 e1273)
private abbrev e1275 : Expr := (Expr.lam e1 e1274)
private abbrev e1276 : Expr := (Expr.lam e119 e1275)
private abbrev e1277 : Expr := (Expr.lam e108 e1276)
private abbrev e1278 : Expr := (Expr.lam e1 e1277)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c6 : G.1.constType 65 0 e29 0
  c7 : G.1.constType 2 0 e36 0
  c9 : G.1.constType 959 0 e67 0
  c11 : G.1.constType 22 0 e0 0
  c12 : G.1.constType 66 0 e134 0
  c13 : G.1.constType 960 0 e144 0
  c14 : G.1.constType 67 0 e178 0
  c15 : G.1.constType 961 0 e198 0
  c43 : G.1.constType 170 1 e575 0
  c58 : G.1.constType 965 0 e817 0
  c59 : G.1.constType 173 1 e845 0
  c60 : G.1.constType 957 2 e897 0
  c61 : G.1.constType 23 0 e130 0
  c62 : G.1.constType 964 1 e1009 0
  c63 : G.1.constType 967 1 e1024 0
  c64 : G.1.constType 171 1 e1248 0
  c65 : G.1.constType 174 1 e1258 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain59 : G.1.natOpClass 173 = 0
  elim59 : G.1.eliminator 173 = false
  le : NatWitnessLE.Slots G
  class59 : G.1.natOpClass 173 = 0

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

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h227 (s : Reads G) : Core.Check G.1 G.2 e5041 e0 :=
  baseFull (.check_pi e4973 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) (h61 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h230 (s : Reads G) : Core.Check G.1 G.2 e4983 e0 :=
  baseFull (.check_pi e1 e4982 e5041 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e4982 0 (by decide)) (h1 s) (.inl rfl) (h227 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h369 (s : Reads G) : Core.Red G.1 G.2 e4965 e5095 :=
  baseFull (.red_app e33 e5094 e4964 (h368 s) ⟨by decide, by decide⟩)

private theorem h370 (s : Reads G) : Core.Red G.1 G.2 e4973 e5096 :=
  baseFull (.red_app e4965 e5095 e4972 (h369 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h380 (s : Reads G) : Core.Red G.1 G.2 e5095 e5100 :=
  baseFull (.red_app e5094 e5099 e4964 (h379 s) ⟨by decide, by decide⟩)

private theorem h381 (s : Reads G) : Core.Red G.1 G.2 e5096 e5101 :=
  baseFull (.red_app e5095 e5100 e4972 (h380 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h390 (s : Reads G) : Core.Red G.1 G.2 e5100 e5016 :=
  baseFull (.red_app e5099 e30 e4964 (h389 s) ⟨by decide, by decide⟩)

private theorem h391 (s : Reads G) : Core.Red G.1 G.2 e5101 e5089 :=
  baseFull (.red_app e5100 e5016 e4972 (h390 s) ⟨by decide, by decide⟩)

private theorem h396 (s : Reads G) : Core.DefEq G.1 G.2 e5101 e5089 true :=
  baseFull (.defeq_red e5101 e5089 e5089 true true false (h391 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e4972]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h397 (s : Reads G) : Core.DefEq G.1 G.2 e5096 e5089 true :=
  baseFull (.defeq_red e5096 e5101 e5089 true true true (h381 s) (fun _ => h396 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h398 (s : Reads G) : Core.DefEq G.1 G.2 e4973 e5089 true :=
  baseFull (.defeq_red e4973 e5096 e5089 true true true (h370 s) (fun _ => h397 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h399 (s : Reads G) : Core.DefEq G.1 G.2 e5041 e5090 true :=
  baseFull (.defeq_pi e4973 e5089 e9 e9 e9 e9 2 true true (fun _ => h398 s) (by decide) (by decide) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) (by exact plugCorrect [e4981] rfl e9 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h400 (s : Reads G) : Core.DefEq G.1 G.2 e4983 e5074 true :=
  baseFull (.defeq_pi e1 e1 e4982 e5073 e5041 e5090 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e4982 0 (by decide)) (by exact plugCorrect [e4972] rfl e5073 0 (by decide)) (fun _ => h399 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h468 (s : Reads G) : Core.Check G.1 G.2 e68 e67 :=
  baseFull (.check_const 959 0 0 [] e67 e67 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h473 (s : Reads G) : Core.Check G.1 G.2 e4992 e5131 :=
  baseFull (.check_app e68 e4964 e67 e1 e66 e1 e5131 (h468 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e66 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h747 (s : Reads G) : Core.Check G.1 G.2 e130 e0 :=
  baseFull (.check_const 22 0 0 [] e0 e0 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h750 (s : Reads G) : Core.Check G.1 G.2 e135 e134 :=
  baseFull (.check_const 66 0 0 [] e134 e134 rfl s.c12 (by lv) ⟨by decide, by decide⟩)

private theorem h818 (s : Reads G) : Core.Check G.1 G.2 e30 e29 :=
  baseFull (.check_const 65 0 0 [] e29 e29 rfl s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h819 (s : Reads G) : Core.Check G.1 G.2 e5016 e28 :=
  baseFull (.check_app e30 e4964 e29 e1 e28 e1 e28 (h818 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h842 (s : Reads G) : Core.Check G.1 G.2 e179 e178 :=
  baseFull (.check_const 67 0 0 [] e178 e178 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h4528 (s : Reads G) : Core.Check G.1 G.2 e6610 e9 :=
  baseFull (.check_app e4965 e5965 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4541 (s : Reads G) : Core.Check G.1 G.2 e6682 e4983 :=
  baseFull (.check_fvar 1 e4983 ⟨by decide, by decide⟩)

private theorem h4544 (s : Reads G) : Core.Check G.1 G.2 e6721 e6725 :=
  baseFull (.check_app e6682 e5965 e4983 e1 e4982 e1 e6725 (h4541 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e4982 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4545 (s : Reads G) : Core.Check G.1 G.2 e6718 e6610 :=
  baseFull (.check_fvar 3 e6610 ⟨by decide, by decide⟩)

private theorem h4547 (s : Reads G) : Core.Check G.1 G.2 e6724 e9 :=
  baseFull (.check_app e6721 e6718 e6725 e6610 e9 e6610 e9 (h4544 s) (.inl rfl) (h4545 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6718] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4549 (s : Reads G) : Core.Check G.1 G.2 e6723 e6725 :=
  baseFull (.check_lam e6610 e6722 e6724 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e6718] rfl e6722 0 (by decide)) (h4528 s) (.inl rfl) (h4547 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4554 (s : Reads G) : Core.Check G.1 G.2 e6686 e4983 :=
  baseFull (.check_lam e1 e6685 e6723 e6725 e4982 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e6685 0 (by decide)) (h1 s) (.inl rfl) (h4549 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4556 (s : Reads G) : Core.Check G.1 G.2 e6687 e5074 :=
  baseFull (.check_app e4992 e6686 e5131 e5074 e5074 e4983 e5074 (h473 s) (.inl rfl) (h4554 s) (fun _ => h400 s) (by exact plugCorrect [e6686] rfl e5074 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4560 (s : Reads G) : Core.Check G.1 G.2 e6714 e6727 :=
  baseFull (.check_app e6687 e5965 e5074 e1 e5073 e1 e6727 (h4556 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4561 (s : Reads G) : Core.Red G.1 G.2 e6610 e6728 :=
  baseFull (.red_app e4965 e5095 e5965 (h369 s) ⟨by decide, by decide⟩)

private theorem h4562 (s : Reads G) : Core.Red G.1 G.2 e6728 e6729 :=
  baseFull (.red_app e5095 e5100 e5965 (h380 s) ⟨by decide, by decide⟩)

private theorem h4563 (s : Reads G) : Core.Red G.1 G.2 e6729 e6726 :=
  baseFull (.red_app e5100 e5016 e5965 (h390 s) ⟨by decide, by decide⟩)

private theorem h4566 (s : Reads G) : Core.DefEq G.1 G.2 e6729 e6726 true :=
  baseFull (.defeq_red e6729 e6726 e6726 true true false (h4563 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e5965]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4567 (s : Reads G) : Core.DefEq G.1 G.2 e6728 e6726 true :=
  baseFull (.defeq_red e6728 e6729 e6726 true true true (h4562 s) (fun _ => h4566 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4568 (s : Reads G) : Core.DefEq G.1 G.2 e6610 e6726 true :=
  baseFull (.defeq_red e6610 e6728 e6726 true true true (h4561 s) (fun _ => h4567 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4569 (s : Reads G) : Core.Check G.1 G.2 e6719 e9 :=
  baseFull (.check_app e6714 e6718 e6727 e6726 e9 e6610 e9 (h4560 s) (.inl rfl) (h4545 s) (fun _ => h4568 s) (by exact plugCorrect [e6718] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4571 (s : Reads G) : Core.Check G.1 G.2 e6720 e0 :=
  baseFull (.check_pi e6719 e9 e9 e9 e0 4 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6730] rfl e9 0 (by decide)) (h4569 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4572 (s : Reads G) : Core.Check G.1 G.2 e6717 e0 :=
  baseFull (.check_pi e6610 e6716 e6720 e9 e0 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6718] rfl e6716 0 (by decide)) (h4528 s) (.inl rfl) (h4571 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4573 (s : Reads G) : Core.Check G.1 G.2 e6692 e0 :=
  baseFull (.check_pi e1 e6691 e6717 e0 e0 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e6691 0 (by decide)) (h1 s) (.inl rfl) (h4572 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h4638 (s : Reads G) : Core.Check G.1 G.2 e6752 e9 :=
  baseFull (.check_app e4965 e6751 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4657 (s : Reads G) : Core.Check G.1 G.2 e6753 e6770 :=
  baseFull (.check_app e6687 e6751 e5074 e1 e5073 e1 e6770 (h4556 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4658 (s : Reads G) : Core.Check G.1 G.2 e6762 e6752 :=
  baseFull (.check_fvar 4 e6752 ⟨by decide, by decide⟩)

private theorem h4659 (s : Reads G) : Core.Red G.1 G.2 e6752 e6771 :=
  baseFull (.red_app e4965 e5095 e6751 (h369 s) ⟨by decide, by decide⟩)

private theorem h4660 (s : Reads G) : Core.Red G.1 G.2 e6771 e6772 :=
  baseFull (.red_app e5095 e5100 e6751 (h380 s) ⟨by decide, by decide⟩)

private theorem h4661 (s : Reads G) : Core.Red G.1 G.2 e6772 e6769 :=
  baseFull (.red_app e5100 e5016 e6751 (h390 s) ⟨by decide, by decide⟩)

private theorem h4664 (s : Reads G) : Core.DefEq G.1 G.2 e6772 e6769 true :=
  baseFull (.defeq_red e6772 e6769 e6769 true true false (h4661 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e6751]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4665 (s : Reads G) : Core.DefEq G.1 G.2 e6771 e6769 true :=
  baseFull (.defeq_red e6771 e6772 e6769 true true true (h4660 s) (fun _ => h4664 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4666 (s : Reads G) : Core.DefEq G.1 G.2 e6752 e6769 true :=
  baseFull (.defeq_red e6752 e6771 e6769 true true true (h4659 s) (fun _ => h4665 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4668 (s : Reads G) : Core.Check G.1 G.2 e6763 e9 :=
  baseFull (.check_app e6753 e6762 e6770 e6769 e9 e6752 e9 (h4657 s) (.inl rfl) (h4658 s) (fun _ => h4666 s) (by exact plugCorrect [e6762] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4678 (s : Reads G) : Core.Check G.1 G.2 e6731 e6692 :=
  baseFull (.check_fvar 2 e6692 ⟨by decide, by decide⟩)

private theorem h4684 (s : Reads G) : Core.Check G.1 G.2 e6732 e6781 :=
  baseFull (.check_app e6731 e4964 e6692 e1 e6691 e1 e6781 (h4678 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e6691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4688 (s : Reads G) : Core.Check G.1 G.2 e5145 e6782 :=
  baseFull (.check_app e135 e4964 e134 e1 e133 e1 e6782 (h750 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4689 (s : Reads G) : Core.Red G.1 G.2 e5246 e6783 :=
  baseFull (.red_app e4965 e5095 e4964 (h369 s) ⟨by decide, by decide⟩)

private theorem h4690 (s : Reads G) : Core.Red G.1 G.2 e6783 e6784 :=
  baseFull (.red_app e5095 e5100 e4964 (h380 s) ⟨by decide, by decide⟩)

private theorem h4691 (s : Reads G) : Core.Red G.1 G.2 e6784 e6782 :=
  baseFull (.red_app e5100 e5016 e4964 (h390 s) ⟨by decide, by decide⟩)

private theorem h4694 (s : Reads G) : Core.DefEq G.1 G.2 e6784 e6782 true :=
  baseFull (.defeq_red e6784 e6782 e6782 true true false (h4691 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e4964]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4695 (s : Reads G) : Core.DefEq G.1 G.2 e6783 e6782 true :=
  baseFull (.defeq_red e6783 e6784 e6782 true true true (h4690 s) (fun _ => h4694 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4696 (s : Reads G) : Core.DefEq G.1 G.2 e5246 e6782 true :=
  baseFull (.defeq_red e5246 e6783 e6782 true true true (h4689 s) (fun _ => h4695 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4697 (s : Reads G) : Core.DefEq G.1 G.2 e6782 e5246 true :=
  baseFull (.defeq_symm e6782 e5246 true true (h4696 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4702 (s : Reads G) : Core.Check G.1 G.2 e6733 e6786 :=
  baseFull (.check_app e6732 e5145 e6781 e5246 e6780 e6782 e6786 (h4684 s) (.inl rfl) (h4688 s) (fun _ => h4697 s) (by exact plugCorrect [e5145] rfl e6780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4704 (s : Reads G) : Core.Check G.1 G.2 e145 e144 :=
  baseFull (.check_const 960 0 0 [] e144 e144 rfl s.c13 (by lv) ⟨by decide, by decide⟩)

private theorem h4713 (s : Reads G) : Core.Check G.1 G.2 e5147 e6790 :=
  baseFull (.check_app e145 e4964 e144 e1 e143 e1 e6790 (h4704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e143 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4722 (s : Reads G) : Core.Check G.1 G.2 e6693 e6785 :=
  baseFull (.check_app e5147 e6686 e6790 e5074 e6789 e4983 e6785 (h4713 s) (.inl rfl) (h4554 s) (fun _ => h400 s) (by exact plugCorrect [e6686] rfl e6789 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4724 (s : Reads G) : Core.Check G.1 G.2 e6734 e9 :=
  baseFull (.check_app e6733 e6693 e6786 e6785 e9 e6785 e9 (h4702 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4725 (s : Reads G) : Core.Check G.1 G.2 e6735 e9 :=
  baseFull (.check_pi e130 e6734 e6734 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6777] rfl e6734 0 (by decide)) (h747 s) (.inl rfl) (h4724 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4753 (s : Reads G) : Core.Check G.1 G.2 e6769 e9 :=
  baseFull (.check_app e5016 e6751 e28 e1 e9 e1 e9 (h819 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4775 (s : Reads G) : Core.Check G.1 G.2 e6807 e6769 :=
  baseFull (.check_fvar 4 e6769 ⟨by decide, by decide⟩)

private theorem h4777 (s : Reads G) : Core.Check G.1 G.2 e6808 e9 :=
  baseFull (.check_app e6753 e6807 e6770 e6769 e9 e6769 e9 (h4657 s) (.inl rfl) (h4775 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6807] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4789 (s : Reads G) : Core.Check G.1 G.2 e6792 e6823 :=
  baseFull (.check_app e6682 e6751 e4983 e1 e4982 e1 e6823 (h4541 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e4982 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4790 (s : Reads G) : Core.DefEq G.1 G.2 e6769 e6752 true :=
  baseFull (.defeq_symm e6769 e6752 true true (h4666 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4791 (s : Reads G) : Core.Check G.1 G.2 e6809 e9 :=
  baseFull (.check_app e6792 e6807 e6823 e6752 e9 e6769 e9 (h4789 s) (.inl rfl) (h4775 s) (fun _ => h4790 s) (by exact plugCorrect [e6807] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4799 (s : Reads G) : Core.Check G.1 G.2 e6794 e1 :=
  baseFull (.check_app e37 e6751 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4812 (s : Reads G) : Core.Check G.1 G.2 e6795 e6831 :=
  baseFull (.check_app e6731 e6794 e6692 e1 e6691 e1 e6831 (h4678 s) (.inl rfl) (h4799 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6794] rfl e6691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4816 (s : Reads G) : Core.Check G.1 G.2 e5156 e6834 :=
  baseFull (.check_app e179 e4964 e178 e1 e177 e1 e6834 (h842 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4822 (s : Reads G) : Core.Check G.1 G.2 e6796 e6836 :=
  baseFull (.check_app e5156 e6751 e6834 e1 e6833 e1 e6836 (h4816 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e6833 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4824 (s : Reads G) : Core.Check G.1 G.2 e6810 e6835 :=
  baseFull (.check_app e6796 e6807 e6836 e6769 e6835 e6769 e6835 (h4822 s) (.inl rfl) (h4775 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6807] rfl e6835 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4825 (s : Reads G) : Core.Red G.1 G.2 e6827 e6837 :=
  baseFull (.red_app e4965 e5095 e6794 (h369 s) ⟨by decide, by decide⟩)

private theorem h4826 (s : Reads G) : Core.Red G.1 G.2 e6837 e6838 :=
  baseFull (.red_app e5095 e5100 e6794 (h380 s) ⟨by decide, by decide⟩)

private theorem h4827 (s : Reads G) : Core.Red G.1 G.2 e6838 e6835 :=
  baseFull (.red_app e5100 e5016 e6794 (h390 s) ⟨by decide, by decide⟩)

private theorem h4830 (s : Reads G) : Core.DefEq G.1 G.2 e6838 e6835 true :=
  baseFull (.defeq_red e6838 e6835 e6835 true true false (h4827 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e6794]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4831 (s : Reads G) : Core.DefEq G.1 G.2 e6837 e6835 true :=
  baseFull (.defeq_red e6837 e6838 e6835 true true true (h4826 s) (fun _ => h4830 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4832 (s : Reads G) : Core.DefEq G.1 G.2 e6827 e6835 true :=
  baseFull (.defeq_red e6827 e6837 e6835 true true true (h4825 s) (fun _ => h4831 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4833 (s : Reads G) : Core.DefEq G.1 G.2 e6835 e6827 true :=
  baseFull (.defeq_symm e6835 e6827 true true (h4832 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4840 (s : Reads G) : Core.Check G.1 G.2 e6811 e6840 :=
  baseFull (.check_app e6795 e6810 e6831 e6827 e6830 e6835 e6840 (h4812 s) (.inl rfl) (h4824 s) (fun _ => h4833 s) (by exact plugCorrect [e6810] rfl e6830 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4842 (s : Reads G) : Core.Check G.1 G.2 e199 e198 :=
  baseFull (.check_const 961 0 0 [] e198 e198 rfl s.c15 (by lv) ⟨by decide, by decide⟩)

private theorem h4860 (s : Reads G) : Core.Check G.1 G.2 e5160 e6850 :=
  baseFull (.check_app e199 e4964 e198 e1 e197 e1 e6850 (h4842 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e197 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4886 (s : Reads G) : Core.Check G.1 G.2 e6698 e6858 :=
  baseFull (.check_app e5160 e6686 e6850 e5074 e6849 e4983 e6858 (h4860 s) (.inl rfl) (h4554 s) (fun _ => h400 s) (by exact plugCorrect [e6686] rfl e6849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4896 (s : Reads G) : Core.Check G.1 G.2 e6799 e6864 :=
  baseFull (.check_app e6698 e6751 e6858 e1 e6857 e1 e6864 (h4886 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e6857 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4903 (s : Reads G) : Core.Check G.1 G.2 e6812 e6867 :=
  baseFull (.check_app e6799 e6807 e6864 e6769 e6863 e6769 e6867 (h4896 s) (.inl rfl) (h4775 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6807] rfl e6863 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4904 (s : Reads G) : Core.Check G.1 G.2 e6818 e6808 :=
  baseFull (.check_fvar 5 e6808 ⟨by decide, by decide⟩)

private theorem h4906 (s : Reads G) : Core.Check G.1 G.2 e6819 e6866 :=
  baseFull (.check_app e6812 e6818 e6867 e6808 e6866 e6808 e6866 (h4903 s) (.inl rfl) (h4904 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6818] rfl e6866 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4907 (s : Reads G) : Core.Check G.1 G.2 e6824 e6809 :=
  baseFull (.check_fvar 6 e6809 ⟨by decide, by decide⟩)

private theorem h4912 (s : Reads G) : Core.Red G.1 G.2 e6859 e6869 :=
  baseFull (.red_beta e1 e6685 e6751 e6869 (by exact plugCorrect [e6751] rfl e6685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4913 (s : Reads G) : Core.Red G.1 G.2 e6865 e6870 :=
  baseFull (.red_app e6859 e6869 e6807 (h4912 s) ⟨by decide, by decide⟩)

private theorem h4916 (s : Reads G) : Core.Red G.1 G.2 e6870 e6809 :=
  baseFull (.red_beta e6752 e6868 e6807 e6809 (by exact plugCorrect [e6807] rfl e6868 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4917 (s : Reads G) : Core.Red G.1 G.2 e6865 e6809 :=
  baseFull (.red_trans e6865 e6870 e6809 (h4913 s) (h4916 s) ⟨by decide, by decide⟩)

private theorem h4922 (s : Reads G) : Core.DefEq G.1 G.2 e6865 e6809 true :=
  baseFull (.defeq_red e6865 e6809 e6809 true true false (h4917 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6682 [e6751,e6807] (Spine.spine_app _ e6807 _ [e6751] (Spine.spine_app _ e6751 _ [] (Spine.spine_head e6682 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4923 (s : Reads G) : Core.DefEq G.1 G.2 e6809 e6865 true :=
  baseFull (.defeq_symm e6809 e6865 true true (h4922 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4925 (s : Reads G) : Core.Check G.1 G.2 e6825 e6839 :=
  baseFull (.check_app e6819 e6824 e6866 e6865 e6839 e6809 e6839 (h4906 s) (.inl rfl) (h4907 s) (fun _ => h4923 s) (by exact plugCorrect [e6824] rfl e6839 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4927 (s : Reads G) : Core.Check G.1 G.2 e6826 e9 :=
  baseFull (.check_app e6811 e6825 e6840 e6839 e9 e6839 e9 (h4840 s) (.inl rfl) (h4925 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6825] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4928 (s : Reads G) : Core.Check G.1 G.2 e6822 e9 :=
  baseFull (.check_pi e6809 e6821 e6826 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6824] rfl e6821 0 (by decide)) (h4791 s) (.inl rfl) (h4927 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4929 (s : Reads G) : Core.Check G.1 G.2 e6817 e9 :=
  baseFull (.check_pi e6808 e6816 e6822 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6818] rfl e6816 0 (by decide)) (h4777 s) (.inl rfl) (h4928 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4930 (s : Reads G) : Core.Check G.1 G.2 e6806 e9 :=
  baseFull (.check_pi e6769 e6805 e6817 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6807] rfl e6805 0 (by decide)) (h4753 s) (.inl rfl) (h4929 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4931 (s : Reads G) : Core.Check G.1 G.2 e6742 e9 :=
  baseFull (.check_pi e1 e6741 e6806 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6751] rfl e6741 0 (by decide)) (h1 s) (.inl rfl) (h4930 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4936 (s : Reads G) : Core.Check G.1 G.2 e6755 e6873 :=
  baseFull (.check_app e6731 e6751 e6692 e1 e6691 e1 e6873 (h4678 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e6691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4939 (s : Reads G) : Core.Check G.1 G.2 e6764 e6874 :=
  baseFull (.check_app e6755 e6762 e6873 e6752 e6872 e6752 e6874 (h4936 s) (.inl rfl) (h4658 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6762] rfl e6872 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4940 (s : Reads G) : Core.Check G.1 G.2 e6773 e6763 :=
  baseFull (.check_fvar 5 e6763 ⟨by decide, by decide⟩)

private theorem h4942 (s : Reads G) : Core.Check G.1 G.2 e6774 e9 :=
  baseFull (.check_app e6764 e6773 e6874 e6763 e9 e6763 e9 (h4939 s) (.inl rfl) (h4940 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6773] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4943 (s : Reads G) : Core.Check G.1 G.2 e6775 e9 :=
  baseFull (.check_pi e6742 e6774 e6774 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6871] rfl e6774 0 (by decide)) (h4931 s) (.inl rfl) (h4942 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4944 (s : Reads G) : Core.Check G.1 G.2 e6776 e9 :=
  baseFull (.check_pi e6735 e6775 e6775 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6791] rfl e6775 0 (by decide)) (h4725 s) (.inl rfl) (h4943 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4945 (s : Reads G) : Core.Check G.1 G.2 e6768 e9 :=
  baseFull (.check_pi e6763 e6767 e6776 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6773] rfl e6767 0 (by decide)) (h4668 s) (.inl rfl) (h4944 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4946 (s : Reads G) : Core.Check G.1 G.2 e6761 e9 :=
  baseFull (.check_pi e6752 e6760 e6768 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6762] rfl e6760 0 (by decide)) (h4638 s) (.inl rfl) (h4945 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4947 (s : Reads G) : Core.Check G.1 G.2 e6750 e9 :=
  baseFull (.check_pi e1 e6749 e6761 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6751] rfl e6749 0 (by decide)) (h1 s) (.inl rfl) (h4946 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4948 (s : Reads G) : Core.Check G.1 G.2 e6713 e9 :=
  baseFull (.check_pi e6692 e6712 e6750 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6731] rfl e6712 0 (by decide)) (h4573 s) (.inl rfl) (h4947 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4949 (s : Reads G) : Core.Check G.1 G.2 e5179 e9 :=
  baseFull (.check_pi e4983 e5178 e6713 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6682] rfl e5178 0 (by decide)) (h230 s) (.inl rfl) (h4948 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4950 (s : Reads G) : Core.Check G.1 G.2 e228 e9 :=
  baseFull (.check_pi e1 e227 e5179 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e227 0 (by decide)) (h1 s) (.inl rfl) (h4949 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6363 (s : Reads G) : Core.Check G.1 G.2 e818 e817 :=
  baseFull (.check_const 965 0 0 [] e817 e817 rfl s.c58 (by lv) ⟨by decide, by decide⟩)

private theorem h6403 (s : Reads G) : Core.Check G.1 G.2 e6875 e7624 :=
  baseFull (.check_app e818 e4964 e817 e1 e816 e1 e7624 (h6363 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6457 (s : Reads G) : Core.Check G.1 G.2 e7158 e7637 :=
  baseFull (.check_app e6875 e6686 e7624 e5074 e7623 e4983 e7637 (h6403 s) (.inl rfl) (h4554 s) (fun _ => h400 s) (by exact plugCorrect [e6686] rfl e7623 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6492 (s : Reads G) : Core.Check G.1 G.2 e7638 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h6494 (s : Reads G) : Core.Check G.1 G.2 e7639 e9 :=
  baseFull (.check_app e5016 e7638 e28 e1 e9 e1 e9 (h819 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6517 (s : Reads G) : Core.Check G.1 G.2 e7640 e7662 :=
  baseFull (.check_app e6687 e7638 e5074 e1 e5073 e1 e7662 (h4556 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6518 (s : Reads G) : Core.Check G.1 G.2 e7653 e7639 :=
  baseFull (.check_fvar 7 e7639 ⟨by decide, by decide⟩)

private theorem h6520 (s : Reads G) : Core.Check G.1 G.2 e7654 e9 :=
  baseFull (.check_app e7640 e7653 e7662 e7639 e9 e7639 e9 (h6517 s) (.inl rfl) (h6518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7653] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6536 (s : Reads G) : Core.Check G.1 G.2 e7412 e28 :=
  baseFull (.check_app e839 e6751 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6537 (s : Reads G) : Core.Check G.1 G.2 e7642 e9 :=
  baseFull (.check_app e7412 e7638 e28 e1 e9 e1 e9 (h6536 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6543 (s : Reads G) : Core.Check G.1 G.2 e846 e7671 :=
  baseFull (.check_const 173 1 0 [Level.zero] e845 e7671 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6548 (s : Reads G) : Core.Check G.1 G.2 e7414 e7672 :=
  baseFull (.check_app e846 e6752 e7671 e9 e7670 e9 e7672 (h6543 s) (.inl rfl) (h4638 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6752] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6550 (s : Reads G) : Core.Check G.1 G.2 e7471 e7669 :=
  baseFull (.check_app e7414 e6762 e7672 e6752 e7669 e6752 e7669 (h6548 s) (.inl rfl) (h4658 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6762] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6555 (s : Reads G) : Core.Check G.1 G.2 e7643 e7662 :=
  baseFull (.check_app e7471 e7639 e7669 e9 e842 e9 e7662 (h6550 s) (.inl rfl) (h6494 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7639] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6556 (s : Reads G) : Core.Check G.1 G.2 e7655 e9 :=
  baseFull (.check_app e7643 e7653 e7662 e7639 e9 e7639 e9 (h6555 s) (.inl rfl) (h6518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7653] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6562 (s : Reads G) : Core.Check G.1 G.2 e7474 e7674 :=
  baseFull (.check_app e846 e6763 e7671 e9 e7670 e9 e7674 (h6543 s) (.inl rfl) (h4668 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6763] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6564 (s : Reads G) : Core.Check G.1 G.2 e7510 e7669 :=
  baseFull (.check_app e7474 e6773 e7674 e6763 e7669 e6763 e7669 (h6562 s) (.inl rfl) (h4940 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6773] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6569 (s : Reads G) : Core.Check G.1 G.2 e7656 e7675 :=
  baseFull (.check_app e7510 e7654 e7669 e9 e842 e9 e7675 (h6564 s) (.inl rfl) (h6520 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7654] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6570 (s : Reads G) : Core.Check G.1 G.2 e7663 e7654 :=
  baseFull (.check_fvar 8 e7654 ⟨by decide, by decide⟩)

private theorem h6572 (s : Reads G) : Core.Check G.1 G.2 e7664 e9 :=
  baseFull (.check_app e7656 e7663 e7675 e7654 e9 e7654 e9 (h6569 s) (.inl rfl) (h6570 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7663] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6574 (s : Reads G) : Core.Check G.1 G.2 e7665 e9 :=
  baseFull (.check_pi e7664 e6774 e6774 e9 e9 9 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7676] rfl e6774 0 (by decide)) (h6572 s) (.inl rfl) (h4942 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6575 (s : Reads G) : Core.Check G.1 G.2 e7666 e9 :=
  baseFull (.check_pi e7655 e7665 e7665 e9 e9 9 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7673] rfl e7665 0 (by decide)) (h6556 s) (.inl rfl) (h6574 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6576 (s : Reads G) : Core.Check G.1 G.2 e7667 e9 :=
  baseFull (.check_pi e7642 e7666 e7666 e9 e9 9 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7668] rfl e7666 0 (by decide)) (h6537 s) (.inl rfl) (h6575 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6578 (s : Reads G) : Core.Check G.1 G.2 e7661 e7675 :=
  baseFull (.check_lam e7654 e7660 e7667 e9 e9 e9 8 Level.zero (by decide) (by exact plugCorrect [e7663] rfl e7660 0 (by decide)) (h6520 s) (.inl rfl) (h6576 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6584 (s : Reads G) : Core.Check G.1 G.2 e7652 e7678 :=
  baseFull (.check_lam e7639 e7651 e7661 e7675 e7677 e9 7 Level.zero (by decide) (by exact plugCorrect [e7653] rfl e7651 0 (by decide)) (h6494 s) (.inl rfl) (h6578 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6596 (s : Reads G) : Core.Check G.1 G.2 e7518 e7626 :=
  baseFull (.check_lam e1 e7517 e7652 e7678 e7625 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7638] rfl e7517 0 (by decide)) (h1 s) (.inl rfl) (h6584 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6635 (s : Reads G) : Core.Check G.1 G.2 e7519 e7696 :=
  baseFull (.check_app e7158 e7518 e7637 e7626 e7636 e7626 e7696 (h6457 s) (.inl rfl) (h6596 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7518] rfl e7636 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6646 (s : Reads G) : Core.Check G.1 G.2 e7520 e7703 :=
  baseFull (.check_app e7519 e6751 e7696 e1 e7695 e1 e7703 (h6635 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e7695 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6655 (s : Reads G) : Core.Check G.1 G.2 e7521 e7708 :=
  baseFull (.check_app e7520 e6762 e7703 e6769 e7702 e6752 e7708 (h6646 s) (.inl rfl) (h4658 s) (fun _ => h4666 s) (by exact plugCorrect [e6762] rfl e7702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6662 (s : Reads G) : Core.Check G.1 G.2 e7522 e7711 :=
  baseFull (.check_app e7521 e6773 e7708 e6763 e7707 e6763 e7711 (h6655 s) (.inl rfl) (h4940 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6773] rfl e7707 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6664 (s : Reads G) : Core.Check G.1 G.2 e7435 e9 :=
  baseFull (.check_app e7412 e4964 e28 e1 e9 e1 e9 (h6536 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6691 (s : Reads G) : Core.Check G.1 G.2 e898 e7725 :=
  baseFull (.check_const 957 2 0 [Level.zero,(Level.succ Level.zero)] e897 e7725 rfl s.c60 (by lv) ⟨by decide, by decide⟩)

private theorem h6705 (s : Reads G) : Core.Check G.1 G.2 e899 e7731 :=
  baseFull (.check_app e898 e1 e7725 e0 e7724 e0 e7731 (h6691 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6715 (s : Reads G) : Core.Check G.1 G.2 e6912 e7738 :=
  baseFull (.check_app e899 e4964 e7731 e1 e7730 e1 e7738 (h6705 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6769 (s : Reads G) : Core.Check G.1 G.2 e6782 e9 :=
  baseFull (.check_app e5016 e4964 e28 e1 e9 e1 e9 (h819 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6774 (s : Reads G) : Core.Check G.1 G.2 e7751 e7763 :=
  baseFull (.check_app e7471 e6782 e7669 e9 e842 e9 e7763 (h6550 s) (.inl rfl) (h6769 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6782] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6776 (s : Reads G) : Core.Check G.1 G.2 e7752 e9 :=
  baseFull (.check_app e7751 e5145 e7763 e6782 e9 e6782 e9 (h6774 s) (.inl rfl) (h4688 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5145] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6782 (s : Reads G) : Core.Check G.1 G.2 e6778 e7763 :=
  baseFull (.check_app e6687 e4964 e5074 e1 e5073 e1 e7763 (h4556 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6783 (s : Reads G) : Core.Check G.1 G.2 e6785 e9 :=
  baseFull (.check_app e6778 e5145 e7763 e6782 e9 e6782 e9 (h6782 s) (.inl rfl) (h4688 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5145] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6788 (s : Reads G) : Core.Check G.1 G.2 e7759 e6786 :=
  baseFull (.check_app e7510 e6785 e7669 e9 e842 e9 e6786 (h6564 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6789 (s : Reads G) : Core.Check G.1 G.2 e7760 e9 :=
  baseFull (.check_app e7759 e6693 e6786 e6785 e9 e6785 e9 (h6788 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6791 (s : Reads G) : Core.Check G.1 G.2 e7761 e9 :=
  baseFull (.check_pi e7760 e6774 e6774 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7765] rfl e6774 0 (by decide)) (h6789 s) (.inl rfl) (h4942 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6792 (s : Reads G) : Core.Check G.1 G.2 e7762 e9 :=
  baseFull (.check_pi e7752 e7761 e7761 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7764] rfl e7761 0 (by decide)) (h6776 s) (.inl rfl) (h6791 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6793 (s : Reads G) : Core.Check G.1 G.2 e7758 e9 :=
  baseFull (.check_pi e6763 e7757 e7762 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6773] rfl e7757 0 (by decide)) (h4668 s) (.inl rfl) (h6792 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6794 (s : Reads G) : Core.Check G.1 G.2 e7750 e9 :=
  baseFull (.check_pi e6752 e7749 e7758 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6762] rfl e7749 0 (by decide)) (h4638 s) (.inl rfl) (h6793 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6796 (s : Reads G) : Core.Check G.1 G.2 e7334 e28 :=
  baseFull (.check_lam e1 e7333 e7750 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e7333 0 (by decide)) (h1 s) (.inl rfl) (h6794 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6809 (s : Reads G) : Core.Check G.1 G.2 e7335 e7770 :=
  baseFull (.check_app e6912 e7334 e7738 e28 e7737 e28 e7770 (h6715 s) (.inl rfl) (h6796 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7334] rfl e7737 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6810 (s : Reads G) : Core.Check G.1 G.2 e5246 e9 :=
  baseFull (.check_app e4965 e4964 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6840 (s : Reads G) : Core.Check G.1 G.2 e7771 e5246 :=
  baseFull (.check_fvar 7 e5246 ⟨by decide, by decide⟩)

private theorem h6842 (s : Reads G) : Core.Check G.1 G.2 e7772 e9 :=
  baseFull (.check_app e6778 e7771 e7763 e6782 e9 e5246 e9 (h6782 s) (.inl rfl) (h6840 s) (fun _ => h4696 s) (by exact plugCorrect [e7771] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6853 (s : Reads G) : Core.Check G.1 G.2 e6937 e7790 :=
  baseFull (.check_app e846 e5246 e7671 e9 e7670 e9 e7790 (h6543 s) (.inl rfl) (h6810 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5246] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6855 (s : Reads G) : Core.Check G.1 G.2 e7773 e7669 :=
  baseFull (.check_app e6937 e7771 e7790 e5246 e7669 e5246 e7669 (h6853 s) (.inl rfl) (h6840 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7771] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6856 (s : Reads G) : Core.Check G.1 G.2 e7774 e7763 :=
  baseFull (.check_app e7773 e6782 e7669 e9 e842 e9 e7763 (h6855 s) (.inl rfl) (h6769 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6782] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6857 (s : Reads G) : Core.Check G.1 G.2 e7775 e9 :=
  baseFull (.check_app e7774 e5145 e7763 e6782 e9 e6782 e9 (h6856 s) (.inl rfl) (h4688 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5145] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6891 (s : Reads G) : Core.Check G.1 G.2 e943 e7805 :=
  baseFull (.check_const 957 2 0 [Level.zero,Level.zero] e897 e7805 rfl s.c60 (by lv) ⟨by decide, by decide⟩)

private theorem h6910 (s : Reads G) : Core.Check G.1 G.2 e6941 e7814 :=
  baseFull (.check_app e943 e5246 e7805 e9 e7804 e9 e7814 (h6891 s) (.inl rfl) (h6810 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5246] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6926 (s : Reads G) : Core.Check G.1 G.2 e6942 e7821 :=
  baseFull (.check_app e6941 e5145 e7814 e5246 e7813 e6782 e7821 (h6910 s) (.inl rfl) (h4688 s) (fun _ => h4697 s) (by exact plugCorrect [e5145] rfl e7813 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6949 (s : Reads G) : Core.Check G.1 G.2 e7822 e5246 :=
  baseFull (.check_fvar 3 e5246 ⟨by decide, by decide⟩)

private theorem h6951 (s : Reads G) : Core.Check G.1 G.2 e7823 e9 :=
  baseFull (.check_app e6778 e7822 e7763 e6782 e9 e5246 e9 (h6782 s) (.inl rfl) (h6949 s) (fun _ => h4696 s) (by exact plugCorrect [e7822] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6968 (s : Reads G) : Core.Check G.1 G.2 e7824 e7838 :=
  baseFull (.check_app e846 e7823 e7671 e9 e7670 e9 e7838 (h6543 s) (.inl rfl) (h6951 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7823] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6969 (s : Reads G) : Core.Check G.1 G.2 e7832 e7823 :=
  baseFull (.check_fvar 4 e7823 ⟨by decide, by decide⟩)

private theorem h6971 (s : Reads G) : Core.Check G.1 G.2 e7833 e7669 :=
  baseFull (.check_app e7824 e7832 e7838 e7823 e7669 e7823 e7669 (h6968 s) (.inl rfl) (h6969 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7832] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6972 (s : Reads G) : Core.Check G.1 G.2 e7834 e6786 :=
  baseFull (.check_app e7833 e6785 e7669 e9 e842 e9 e6786 (h6971 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6973 (s : Reads G) : Core.Check G.1 G.2 e7835 e9 :=
  baseFull (.check_app e7834 e6693 e6786 e6785 e9 e6785 e9 (h6972 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6977 (s : Reads G) : Core.Check G.1 G.2 e7828 e7840 :=
  baseFull (.check_app e6732 e7822 e6781 e5246 e6780 e5246 e7840 (h4684 s) (.inl rfl) (h6949 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7822] rfl e6780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6979 (s : Reads G) : Core.Check G.1 G.2 e7836 e9 :=
  baseFull (.check_app e7828 e7832 e7840 e7823 e9 e7823 e9 (h6977 s) (.inl rfl) (h6969 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7832] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6980 (s : Reads G) : Core.Check G.1 G.2 e7837 e9 :=
  baseFull (.check_pi e7835 e7836 e7836 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7839] rfl e7836 0 (by decide)) (h6973 s) (.inl rfl) (h6979 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6981 (s : Reads G) : Core.Check G.1 G.2 e7831 e9 :=
  baseFull (.check_pi e7823 e7830 e7837 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e7832] rfl e7830 0 (by decide)) (h6951 s) (.inl rfl) (h6980 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h6983 (s : Reads G) : Core.Check G.1 G.2 e7340 e7806 :=
  baseFull (.check_lam e5246 e7339 e7831 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e7822] rfl e7339 0 (by decide)) (h6810 s) (.inl rfl) (h6981 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h6996 (s : Reads G) : Core.Check G.1 G.2 e7341 e7845 :=
  baseFull (.check_app e6942 e7340 e7821 e7806 e7820 e7806 e7845 (h6926 s) (.inl rfl) (h6983 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7340] rfl e7820 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7022 (s : Reads G) : Core.Check G.1 G.2 e7198 e7859 :=
  baseFull (.check_app e846 e6785 e7671 e9 e7670 e9 e7859 (h6543 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7023 (s : Reads G) : Core.Check G.1 G.2 e7846 e6785 :=
  baseFull (.check_fvar 7 e6785 ⟨by decide, by decide⟩)

private theorem h7025 (s : Reads G) : Core.Check G.1 G.2 e7847 e7669 :=
  baseFull (.check_app e7198 e7846 e7859 e6785 e7669 e6785 e7669 (h7022 s) (.inl rfl) (h7023 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7846] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7026 (s : Reads G) : Core.Check G.1 G.2 e7848 e6786 :=
  baseFull (.check_app e7847 e6785 e7669 e9 e842 e9 e6786 (h7025 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7027 (s : Reads G) : Core.Check G.1 G.2 e7849 e9 :=
  baseFull (.check_app e7848 e6693 e6786 e6785 e9 e6785 e9 (h7026 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7054 (s : Reads G) : Core.Check G.1 G.2 e7202 e7871 :=
  baseFull (.check_app e943 e6785 e7805 e9 e7804 e9 e7871 (h6891 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7071 (s : Reads G) : Core.Check G.1 G.2 e7203 e7878 :=
  baseFull (.check_app e7202 e6693 e7871 e6785 e7870 e6785 e7878 (h7054 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e7870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7076 (s : Reads G) : Core.Check G.1 G.2 e7879 e6785 :=
  baseFull (.check_fvar 3 e6785 ⟨by decide, by decide⟩)

private theorem h7078 (s : Reads G) : Core.Check G.1 G.2 e7880 e9 :=
  baseFull (.check_app e6733 e7879 e6786 e6785 e9 e6785 e9 (h4702 s) (.inl rfl) (h7076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7879] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7080 (s : Reads G) : Core.Check G.1 G.2 e7343 e6786 :=
  baseFull (.check_lam e6785 e7342 e7880 e9 e9 e9 3 Level.zero (by decide) (by exact plugCorrect [e7879] rfl e7342 0 (by decide)) (h6783 s) (.inl rfl) (h7078 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7093 (s : Reads G) : Core.Check G.1 G.2 e7344 e7885 :=
  baseFull (.check_app e7203 e7343 e7878 e6786 e7877 e6786 e7885 (h7071 s) (.inl rfl) (h7080 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7343] rfl e7877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7094 (s : Reads G) : Core.Check G.1 G.2 e6791 e6735 :=
  baseFull (.check_fvar 6 e6735 ⟨by decide, by decide⟩)

private theorem h7096 (s : Reads G) : Core.Check G.1 G.2 e995 e130 :=
  baseFull (.check_const 23 0 0 [] e130 e130 rfl s.c61 (by lv) ⟨by decide, by decide⟩)

private theorem h7098 (s : Reads G) : Core.Check G.1 G.2 e7539 e6734 :=
  baseFull (.check_app e6791 e995 e6735 e130 e6734 e130 e6734 (h7094 s) (.inl rfl) (h7096 s) (fun h => (h rfl).elim) (by exact plugCorrect [e995] rfl e6734 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7102 (s : Reads G) : Core.Red G.1 G.2 e7881 e6734 :=
  baseFull (.red_beta e6785 e7342 e6693 e6734 (by exact plugCorrect [e6693] rfl e7342 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7108 (s : Reads G) : Core.DefEq G.1 G.2 e7881 e6734 true :=
  baseFull (.defeq_red e7881 e6734 e6734 true true false (h7102 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6731 [e4964,e5145,e6693] (Spine.spine_app _ e6693 _ [e4964,e5145] (Spine.spine_app _ e5145 _ [e4964] (Spine.spine_app _ e4964 _ [] (Spine.spine_head e6731 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7109 (s : Reads G) : Core.DefEq G.1 G.2 e6734 e7881 true :=
  baseFull (.defeq_symm e6734 e7881 true true (h7108 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7111 (s : Reads G) : Core.Check G.1 G.2 e7540 e7884 :=
  baseFull (.check_app e7344 e7539 e7885 e7881 e7884 e6734 e7884 (h7093 s) (.inl rfl) (h7098 s) (fun _ => h7109 s) (by exact plugCorrect [e7539] rfl e7884 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7117 (s : Reads G) : Core.Check G.1 G.2 e7850 e7888 :=
  baseFull (.check_app e7540 e7846 e7884 e6785 e7883 e6785 e7888 (h7111 s) (.inl rfl) (h7023 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7846] rfl e7883 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7129 (s : Reads G) : Core.Check G.1 G.2 e1010 e7898 :=
  baseFull (.check_const 964 1 0 [Level.zero] e1009 e7898 rfl s.c62 (by lv) ⟨by decide, by decide⟩)

private theorem h7146 (s : Reads G) : Core.Check G.1 G.2 e7208 e7904 :=
  baseFull (.check_app e1010 e6785 e7898 e9 e7897 e9 e7904 (h7129 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7155 (s : Reads G) : Core.Check G.1 G.2 e7851 e7909 :=
  baseFull (.check_app e7208 e7846 e7904 e6785 e7903 e6785 e7909 (h7146 s) (.inl rfl) (h7023 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7846] rfl e7903 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7163 (s : Reads G) : Core.Check G.1 G.2 e7852 e7911 :=
  baseFull (.check_app e7851 e6693 e7909 e6785 e7908 e6785 e7911 (h7155 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e7908 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7175 (s : Reads G) : Core.Check G.1 G.2 e1025 e7921 :=
  baseFull (.check_const 967 1 0 [Level.zero] e1024 e7921 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h7186 (s : Reads G) : Core.Check G.1 G.2 e7211 e7929 :=
  baseFull (.check_app e1025 e6785 e7921 e9 e7920 e9 e7929 (h7175 s) (.inl rfl) (h6783 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6785] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7198 (s : Reads G) : Core.Check G.1 G.2 e7853 e7933 :=
  baseFull (.check_app e7211 e7846 e7929 e6785 e7928 e6785 e7933 (h7186 s) (.inl rfl) (h7023 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7846] rfl e7928 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7204 (s : Reads G) : Core.Check G.1 G.2 e7854 e7934 :=
  baseFull (.check_app e7853 e6693 e7933 e6785 e7932 e6785 e7934 (h7198 s) (.inl rfl) (h4722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6693] rfl e7932 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7205 (s : Reads G) : Core.Check G.1 G.2 e7860 e7849 :=
  baseFull (.check_fvar 8 e7849 ⟨by decide, by decide⟩)

private theorem h7207 (s : Reads G) : Core.Check G.1 G.2 e7861 e7910 :=
  baseFull (.check_app e7854 e7860 e7934 e7849 e7910 e7849 e7910 (h7204 s) (.inl rfl) (h7205 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7860] rfl e7910 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7209 (s : Reads G) : Core.Check G.1 G.2 e7862 e7886 :=
  baseFull (.check_app e7852 e7861 e7911 e7910 e7886 e7910 e7886 (h7163 s) (.inl rfl) (h7207 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7861] rfl e7886 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7211 (s : Reads G) : Core.Check G.1 G.2 e7863 e7887 :=
  baseFull (.check_app e7850 e7862 e7888 e7886 e7887 e7886 e7887 (h7117 s) (.inl rfl) (h7209 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7862] rfl e7887 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7213 (s : Reads G) : Core.Check G.1 G.2 e7858 e7935 :=
  baseFull (.check_lam e7849 e7857 e7863 e7887 e7887 e9 8 Level.zero (by decide) (by exact plugCorrect [e7860] rfl e7857 0 (by decide)) (h7027 s) (.inl rfl) (h7211 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7225 (s : Reads G) : Core.Check G.1 G.2 e7544 e7937 :=
  baseFull (.check_lam e6785 e7543 e7858 e7935 e7936 e9 7 Level.zero (by decide) (by exact plugCorrect [e7846] rfl e7543 0 (by decide)) (h6783 s) (.inl rfl) (h7213 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7242 (s : Reads G) : Core.Red G.1 G.2 e7841 e7940 :=
  baseFull (.red_beta e5246 e7339 e5145 e7940 (by exact plugCorrect [e5145] rfl e7339 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7258 (s : Reads G) : Core.Red G.1 G.2 e7945 e7880 :=
  baseFull (.red_beta e6785 e7342 e7879 e7880 (by exact plugCorrect [e7879] rfl e7342 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7261 (s : Reads G) : Core.DefEq G.1 G.2 e7945 e7880 true :=
  baseFull (.defeq_red e7945 e7880 e7880 true true false (h7258 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6731 [e4964,e5145,e7879] (Spine.spine_app _ e7879 _ [e4964,e5145] (Spine.spine_app _ e5145 _ [e4964] (Spine.spine_app _ e4964 _ [] (Spine.spine_head e6731 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7262 (s : Reads G) : Core.DefEq G.1 G.2 e7880 e7945 true :=
  baseFull (.defeq_symm e7880 e7945 true true (h7261 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7263 (s : Reads G) : Core.DefEq G.1 G.2 e7944 e7946 true :=
  baseFull (.defeq_pi e7943 e7943 e7880 e7945 e7880 e7945 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7947] rfl e7880 0 (by decide)) (by exact plugCorrect [e7947] rfl e7945 0 (by decide)) (fun _ => h7262 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7264 (s : Reads G) : Core.DefEq G.1 G.2 e7940 e7937 true :=
  baseFull (.defeq_pi e6785 e6785 e7939 e7936 e7944 e7946 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7879] rfl e7939 0 (by decide)) (by exact plugCorrect [e7879] rfl e7936 0 (by decide)) (fun _ => h7263 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7265 (s : Reads G) : Core.DefEq G.1 G.2 e7841 e7937 true :=
  baseFull (.defeq_red e7841 e7940 e7937 true true true (h7242 s) (fun _ => h7264 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7266 (s : Reads G) : Core.DefEq G.1 G.2 e7937 e7841 true :=
  baseFull (.defeq_symm e7937 e7841 true true (h7265 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7268 (s : Reads G) : Core.Check G.1 G.2 e7545 e7844 :=
  baseFull (.check_app e7341 e7544 e7845 e7841 e7844 e7937 e7844 (h6996 s) (.inl rfl) (h7225 s) (fun _ => h7266 s) (by exact plugCorrect [e7544] rfl e7844 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7274 (s : Reads G) : Core.Check G.1 G.2 e7776 e7950 :=
  baseFull (.check_app e7545 e7771 e7844 e5246 e7843 e5246 e7950 (h7268 s) (.inl rfl) (h6840 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7771] rfl e7843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7291 (s : Reads G) : Core.Check G.1 G.2 e6992 e7956 :=
  baseFull (.check_app e1010 e5246 e7898 e9 e7897 e9 e7956 (h7129 s) (.inl rfl) (h6810 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5246] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7301 (s : Reads G) : Core.Check G.1 G.2 e7777 e7961 :=
  baseFull (.check_app e6992 e7771 e7956 e5246 e7955 e5246 e7961 (h7291 s) (.inl rfl) (h6840 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7771] rfl e7955 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7309 (s : Reads G) : Core.Check G.1 G.2 e7778 e7963 :=
  baseFull (.check_app e7777 e5145 e7961 e5246 e7960 e6782 e7963 (h7301 s) (.inl rfl) (h4688 s) (fun _ => h4697 s) (by exact plugCorrect [e5145] rfl e7960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7320 (s : Reads G) : Core.Check G.1 G.2 e6995 e7970 :=
  baseFull (.check_app e1025 e5246 e7921 e9 e7920 e9 e7970 (h7175 s) (.inl rfl) (h6810 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5246] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7329 (s : Reads G) : Core.Check G.1 G.2 e7779 e7975 :=
  baseFull (.check_app e6995 e7771 e7970 e5246 e7969 e5246 e7975 (h7320 s) (.inl rfl) (h6840 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7771] rfl e7969 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7335 (s : Reads G) : Core.Check G.1 G.2 e7780 e7977 :=
  baseFull (.check_app e7779 e5145 e7975 e5246 e7974 e6782 e7977 (h7329 s) (.inl rfl) (h4688 s) (fun _ => h4697 s) (by exact plugCorrect [e5145] rfl e7974 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7336 (s : Reads G) : Core.Check G.1 G.2 e7791 e7775 :=
  baseFull (.check_fvar 9 e7775 ⟨by decide, by decide⟩)

private theorem h7344 (s : Reads G) : Core.DefEq G.1 G.2 e7774 e7971 true :=
  baseFull (.defeq_app e7773 e6782 e7773 e5246 true true (fun h => (h rfl).elim) (fun _ => h4697 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e5246,e7771,e6782]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e5246,e7771,e5246]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7349 (s : Reads G) : Core.DefEq G.1 G.2 e7775 e7976 true :=
  baseFull (.defeq_app e7774 e5145 e7971 e5145 true true (fun _ => h7344 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e5246,e7771,e6782,e5145]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e5246,e7771,e5246,e5145]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h7351 (s : Reads G) : Core.Check G.1 G.2 e7792 e7962 :=
  baseFull (.check_app e7780 e7791 e7977 e7976 e7962 e7775 e7962 (h7335 s) (.inl rfl) (h7336 s) (fun _ => h7349 s) (by exact plugCorrect [e7791] rfl e7962 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7353 (s : Reads G) : Core.Check G.1 G.2 e7793 e7948 :=
  baseFull (.check_app e7778 e7792 e7963 e7962 e7948 e7962 e7948 (h7309 s) (.inl rfl) (h7351 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7792] rfl e7948 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7355 (s : Reads G) : Core.Check G.1 G.2 e7794 e7949 :=
  baseFull (.check_app e7776 e7793 e7950 e7948 e7949 e7948 e7949 (h7274 s) (.inl rfl) (h7353 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7793] rfl e7949 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7370 (s : Reads G) : Core.Red G.1 G.2 e7949 e7985 :=
  baseFull (.red_beta e5246 e7339 e7771 e7985 (by exact plugCorrect [e7771] rfl e7339 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7371 (s : Reads G) : Core.Check G.1 G.2 e7787 e7772 :=
  baseFull (.check_fvar 8 e7772 ⟨by decide, by decide⟩)

private theorem h7382 (s : Reads G) : Core.Check G.1 G.2 e7795 e7990 :=
  baseFull (.check_app e7794 e7787 e7949 e7772 e7984 e7772 e7990 (h7355 s) (.inr (h7370 s)) (h7371 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7787] rfl e7984 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7384 (s : Reads G) : Core.Check G.1 G.2 e7789 e7991 :=
  baseFull (.check_lam e7775 e7788 e7795 e7990 e7990 e9 9 Level.zero (by decide) (by exact plugCorrect [e7791] rfl e7788 0 (by decide)) (h6857 s) (.inl rfl) (h7382 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7398 (s : Reads G) : Core.Check G.1 G.2 e7786 e7998 :=
  baseFull (.check_lam e7772 e7785 e7789 e7991 e7997 e9 8 Level.zero (by decide) (by exact plugCorrect [e7787] rfl e7785 0 (by decide)) (h6842 s) (.inl rfl) (h7384 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7428 (s : Reads G) : Core.Check G.1 G.2 e7551 e8009 :=
  baseFull (.check_lam e5246 e7550 e7786 e7998 e8008 e9 7 Level.zero (by decide) (by exact plugCorrect [e7771] rfl e7550 0 (by decide)) (h6810 s) (.inl rfl) (h7398 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7456 (s : Reads G) : Core.Red G.1 G.2 e7766 e8009 :=
  baseFull (.red_beta e1 e7333 e4964 e8009 (by exact plugCorrect [e4964] rfl e7333 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7459 (s : Reads G) : Core.DefEq G.1 G.2 e7766 e8009 true :=
  baseFull (.defeq_red e7766 e8009 e8009 true true false (h7456 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8009 [] (Spine.spine_head e8009 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7460 (s : Reads G) : Core.DefEq G.1 G.2 e8009 e7766 true :=
  baseFull (.defeq_symm e8009 e7766 true true (h7459 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7462 (s : Reads G) : Core.Check G.1 G.2 e7552 e7769 :=
  baseFull (.check_app e7335 e7551 e7770 e7766 e7769 e8009 e7769 (h6809 s) (.inl rfl) (h7428 s) (fun _ => h7460 s) (by exact plugCorrect [e7551] rfl e7769 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7468 (s : Reads G) : Core.Check G.1 G.2 e7553 e8012 :=
  baseFull (.check_app e7552 e6751 e7769 e1 e7768 e1 e8012 (h7462 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e7768 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7480 (s : Reads G) : Core.Check G.1 G.2 e1051 e8022 :=
  baseFull (.check_const 964 1 0 [(Level.succ Level.zero)] e1009 e8022 rfl s.c62 (by lv) ⟨by decide, by decide⟩)

private theorem h7492 (s : Reads G) : Core.Check G.1 G.2 e1052 e8026 :=
  baseFull (.check_app e1051 e1 e8022 e0 e8021 e0 e8026 (h7480 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8021 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7500 (s : Reads G) : Core.Check G.1 G.2 e7437 e8030 :=
  baseFull (.check_app e1052 e6751 e8026 e1 e8025 e1 e8030 (h7492 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e8025 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7508 (s : Reads G) : Core.Check G.1 G.2 e7438 e8031 :=
  baseFull (.check_app e7437 e4964 e8030 e1 e8029 e1 e8031 (h7500 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e8029 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7509 (s : Reads G) : Core.Check G.1 G.2 e7712 e7435 :=
  baseFull (.check_fvar 7 e7435 ⟨by decide, by decide⟩)

private theorem h7511 (s : Reads G) : Core.Check G.1 G.2 e7713 e8010 :=
  baseFull (.check_app e7438 e7712 e8031 e7435 e8010 e7435 e8010 (h7508 s) (.inl rfl) (h7509 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7712] rfl e8010 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7513 (s : Reads G) : Core.Check G.1 G.2 e7714 e8011 :=
  baseFull (.check_app e7553 e7713 e8012 e8010 e8011 e8010 e8011 (h7468 s) (.inl rfl) (h7511 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7713] rfl e8011 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7514 (s : Reads G) : Core.Red G.1 G.2 e8011 e7750 :=
  baseFull (.red_beta e1 e7333 e6751 e7750 (by exact plugCorrect [e6751] rfl e7333 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7515 (s : Reads G) : Core.Check G.1 G.2 e7715 e7758 :=
  baseFull (.check_app e7714 e6762 e8011 e6752 e7749 e6752 e7758 (h7513 s) (.inr (h7514 s)) (h4658 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6762] rfl e7749 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7516 (s : Reads G) : Core.Check G.1 G.2 e7716 e7762 :=
  baseFull (.check_app e7715 e6773 e7758 e6763 e7757 e6763 e7762 (h7515 s) (.inl rfl) (h4940 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6773] rfl e7757 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7518 (s : Reads G) : Core.Check G.1 G.2 e7557 e8032 :=
  baseFull (.check_lam e7435 e7556 e7716 e7762 e7762 e9 7 Level.zero (by decide) (by exact plugCorrect [e7712] rfl e7556 0 (by decide)) (h6664 s) (.inl rfl) (h7516 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h7538 (s : Reads G) : Core.Red G.1 G.2 e7679 e8041 :=
  baseFull (.red_beta e1 e7517 e4964 e8041 (by exact plugCorrect [e4964] rfl e7517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7539 (s : Reads G) : Core.Red G.1 G.2 e7680 e8042 :=
  baseFull (.red_app e7679 e8041 e5145 (h7538 s) ⟨by decide, by decide⟩)

private theorem h7554 (s : Reads G) : Core.Red G.1 G.2 e8042 e8047 :=
  baseFull (.red_beta e6782 e8040 e5145 e8047 (by exact plugCorrect [e5145] rfl e8040 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7555 (s : Reads G) : Core.Red G.1 G.2 e7680 e8047 :=
  baseFull (.red_trans e7680 e8042 e8047 (h7539 s) (h7554 s) ⟨by decide, by decide⟩)

private theorem h7556 (s : Reads G) : Core.Red G.1 G.2 e7681 e8048 :=
  baseFull (.red_app e7680 e8047 e6693 (h7555 s) ⟨by decide, by decide⟩)

private theorem h7566 (s : Reads G) : Core.Red G.1 G.2 e8048 e8032 :=
  baseFull (.red_beta e6785 e8046 e6693 e8032 (by exact plugCorrect [e6693] rfl e8046 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7567 (s : Reads G) : Core.Red G.1 G.2 e7681 e8032 :=
  baseFull (.red_trans e7681 e8048 e8032 (h7556 s) (h7566 s) ⟨by decide, by decide⟩)

private theorem h7570 (s : Reads G) : Core.DefEq G.1 G.2 e7681 e8032 true :=
  baseFull (.defeq_red e7681 e8032 e8032 true true false (h7567 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8032 [] (Spine.spine_head e8032 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7571 (s : Reads G) : Core.DefEq G.1 G.2 e8032 e7681 true :=
  baseFull (.defeq_symm e8032 e7681 true true (h7570 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h7573 (s : Reads G) : Core.Check G.1 G.2 e7558 e7710 :=
  baseFull (.check_app e7522 e7557 e7711 e7681 e7710 e8032 e7710 (h6662 s) (.inl rfl) (h7518 s) (fun _ => h7571 s) (by exact plugCorrect [e7557] rfl e7710 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7787 (s : Reads G) : Core.Check G.1 G.2 e8049 e1 :=
  baseFull (.check_fvar 8 e1 ⟨by decide, by decide⟩)

private theorem h7789 (s : Reads G) : Core.Check G.1 G.2 e8050 e9 :=
  baseFull (.check_app e5016 e8049 e28 e1 e9 e1 e9 (h819 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7929 (s : Reads G) : Core.Check G.1 G.2 e8051 e8231 :=
  baseFull (.check_app e6687 e8049 e5074 e1 e5073 e1 e8231 (h4556 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7930 (s : Reads G) : Core.Check G.1 G.2 e8159 e8050 :=
  baseFull (.check_fvar 9 e8050 ⟨by decide, by decide⟩)

private theorem h7932 (s : Reads G) : Core.Check G.1 G.2 e8160 e9 :=
  baseFull (.check_app e8051 e8159 e8231 e8050 e9 e8050 e9 (h7929 s) (.inl rfl) (h7930 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8020 (s : Reads G) : Core.Check G.1 G.2 e8053 e8277 :=
  baseFull (.check_app e6682 e8049 e4983 e1 e4982 e1 e8277 (h4541 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e4982 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8021 (s : Reads G) : Core.Red G.1 G.2 e8276 e8278 :=
  baseFull (.red_app e4965 e5095 e8049 (h369 s) ⟨by decide, by decide⟩)

private theorem h8022 (s : Reads G) : Core.Red G.1 G.2 e8278 e8279 :=
  baseFull (.red_app e5095 e5100 e8049 (h380 s) ⟨by decide, by decide⟩)

private theorem h8023 (s : Reads G) : Core.Red G.1 G.2 e8279 e8050 :=
  baseFull (.red_app e5100 e5016 e8049 (h390 s) ⟨by decide, by decide⟩)

private theorem h8026 (s : Reads G) : Core.DefEq G.1 G.2 e8279 e8050 true :=
  baseFull (.defeq_red e8279 e8050 e8050 true true false (h8023 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e8049]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8027 (s : Reads G) : Core.DefEq G.1 G.2 e8278 e8050 true :=
  baseFull (.defeq_red e8278 e8279 e8050 true true true (h8022 s) (fun _ => h8026 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8028 (s : Reads G) : Core.DefEq G.1 G.2 e8276 e8050 true :=
  baseFull (.defeq_red e8276 e8278 e8050 true true true (h8021 s) (fun _ => h8027 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8029 (s : Reads G) : Core.DefEq G.1 G.2 e8050 e8276 true :=
  baseFull (.defeq_symm e8050 e8276 true true (h8028 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8030 (s : Reads G) : Core.Check G.1 G.2 e8161 e9 :=
  baseFull (.check_app e8053 e8159 e8277 e8276 e9 e8050 e9 (h8020 s) (.inl rfl) (h7930 s) (fun _ => h8029 s) (by exact plugCorrect [e8159] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8109 (s : Reads G) : Core.Check G.1 G.2 e8055 e1 :=
  baseFull (.check_app e37 e8049 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8111 (s : Reads G) : Core.Check G.1 G.2 e8056 e9 :=
  baseFull (.check_app e7412 e8055 e28 e1 e9 e1 e9 (h6536 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8138 (s : Reads G) : Core.Check G.1 G.2 e8057 e8331 :=
  baseFull (.check_app e899 e8055 e7731 e1 e7730 e1 e8331 (h6705 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8183 (s : Reads G) : Core.Check G.1 G.2 e8332 e1 :=
  baseFull (.check_fvar 12 e1 ⟨by decide, by decide⟩)

private theorem h8185 (s : Reads G) : Core.Check G.1 G.2 e8333 e9 :=
  baseFull (.check_app e4965 e8332 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h8183 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8332] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8220 (s : Reads G) : Core.Check G.1 G.2 e8334 e8367 :=
  baseFull (.check_app e6687 e8332 e5074 e1 e5073 e1 e8367 (h4556 s) (.inl rfl) (h8183 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8332] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8221 (s : Reads G) : Core.Check G.1 G.2 e8352 e8333 :=
  baseFull (.check_fvar 13 e8333 ⟨by decide, by decide⟩)

private theorem h8222 (s : Reads G) : Core.Red G.1 G.2 e8333 e8368 :=
  baseFull (.red_app e4965 e5095 e8332 (h369 s) ⟨by decide, by decide⟩)

private theorem h8223 (s : Reads G) : Core.Red G.1 G.2 e8368 e8369 :=
  baseFull (.red_app e5095 e5100 e8332 (h380 s) ⟨by decide, by decide⟩)

private theorem h8224 (s : Reads G) : Core.Red G.1 G.2 e8369 e8366 :=
  baseFull (.red_app e5100 e5016 e8332 (h390 s) ⟨by decide, by decide⟩)

private theorem h8227 (s : Reads G) : Core.DefEq G.1 G.2 e8369 e8366 true :=
  baseFull (.defeq_red e8369 e8366 e8366 true true false (h8224 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e8332]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8228 (s : Reads G) : Core.DefEq G.1 G.2 e8368 e8366 true :=
  baseFull (.defeq_red e8368 e8369 e8366 true true true (h8223 s) (fun _ => h8227 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8229 (s : Reads G) : Core.DefEq G.1 G.2 e8333 e8366 true :=
  baseFull (.defeq_red e8333 e8368 e8366 true true true (h8222 s) (fun _ => h8228 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8231 (s : Reads G) : Core.Check G.1 G.2 e8353 e9 :=
  baseFull (.check_app e8334 e8352 e8367 e8366 e9 e8333 e9 (h8220 s) (.inl rfl) (h8221 s) (fun _ => h8229 s) (by exact plugCorrect [e8352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8250 (s : Reads G) : Core.Check G.1 G.2 e8336 e8377 :=
  baseFull (.check_app e846 e8333 e7671 e9 e7670 e9 e8377 (h6543 s) (.inl rfl) (h8185 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8333] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8252 (s : Reads G) : Core.Check G.1 G.2 e8354 e7669 :=
  baseFull (.check_app e8336 e8352 e8377 e8333 e7669 e8333 e7669 (h8250 s) (.inl rfl) (h8221 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8352] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8253 (s : Reads G) : Core.Check G.1 G.2 e8058 e9 :=
  baseFull (.check_app e5016 e8055 e28 e1 e9 e1 e9 (h819 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8258 (s : Reads G) : Core.Check G.1 G.2 e8355 e8378 :=
  baseFull (.check_app e8354 e8058 e7669 e9 e842 e9 e8378 (h8252 s) (.inl rfl) (h8253 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8058] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8264 (s : Reads G) : Core.Check G.1 G.2 e8060 e8379 :=
  baseFull (.check_app e5156 e8049 e6834 e1 e6833 e1 e8379 (h4816 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e6833 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8266 (s : Reads G) : Core.Check G.1 G.2 e8162 e8058 :=
  baseFull (.check_app e8060 e8159 e8379 e8050 e8058 e8050 e8058 (h8264 s) (.inl rfl) (h7930 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8268 (s : Reads G) : Core.Check G.1 G.2 e8356 e9 :=
  baseFull (.check_app e8355 e8162 e8378 e8058 e9 e8058 e9 (h8258 s) (.inl rfl) (h8266 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8162] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8274 (s : Reads G) : Core.Check G.1 G.2 e8357 e8381 :=
  baseFull (.check_app e846 e8353 e7671 e9 e7670 e9 e8381 (h6543 s) (.inl rfl) (h8231 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8353] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8275 (s : Reads G) : Core.Check G.1 G.2 e8370 e8353 :=
  baseFull (.check_fvar 14 e8353 ⟨by decide, by decide⟩)

private theorem h8277 (s : Reads G) : Core.Check G.1 G.2 e8371 e7669 :=
  baseFull (.check_app e8357 e8370 e8381 e8353 e7669 e8353 e7669 (h8274 s) (.inl rfl) (h8275 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8370] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8283 (s : Reads G) : Core.Check G.1 G.2 e8063 e8378 :=
  baseFull (.check_app e6687 e8055 e5074 e1 e5073 e1 e8378 (h4556 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e5073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8284 (s : Reads G) : Core.Check G.1 G.2 e8164 e9 :=
  baseFull (.check_app e8063 e8162 e8378 e8058 e9 e8058 e9 (h8283 s) (.inl rfl) (h8266 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8162] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8289 (s : Reads G) : Core.Check G.1 G.2 e8372 e8382 :=
  baseFull (.check_app e8371 e8164 e7669 e9 e842 e9 e8382 (h8277 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8303 (s : Reads G) : Core.Check G.1 G.2 e8067 e8389 :=
  baseFull (.check_app e6698 e8049 e6858 e1 e6857 e1 e8389 (h4886 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e6857 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8313 (s : Reads G) : Core.Check G.1 G.2 e8166 e8392 :=
  baseFull (.check_app e8067 e8159 e8389 e8050 e8388 e8050 e8392 (h8303 s) (.inl rfl) (h7930 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8314 (s : Reads G) : Core.Check G.1 G.2 e8232 e8160 :=
  baseFull (.check_fvar 10 e8160 ⟨by decide, by decide⟩)

private theorem h8316 (s : Reads G) : Core.Check G.1 G.2 e8233 e8391 :=
  baseFull (.check_app e8166 e8232 e8392 e8160 e8391 e8160 e8391 (h8313 s) (.inl rfl) (h8314 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8232] rfl e8391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8317 (s : Reads G) : Core.Check G.1 G.2 e8280 e8161 :=
  baseFull (.check_fvar 11 e8161 ⟨by decide, by decide⟩)

private theorem h8322 (s : Reads G) : Core.Red G.1 G.2 e8383 e8394 :=
  baseFull (.red_beta e1 e6685 e8049 e8394 (by exact plugCorrect [e8049] rfl e6685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8323 (s : Reads G) : Core.Red G.1 G.2 e8390 e8395 :=
  baseFull (.red_app e8383 e8394 e8159 (h8322 s) ⟨by decide, by decide⟩)

private theorem h8326 (s : Reads G) : Core.Red G.1 G.2 e8395 e8161 :=
  baseFull (.red_beta e8276 e8393 e8159 e8161 (by exact plugCorrect [e8159] rfl e8393 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8327 (s : Reads G) : Core.Red G.1 G.2 e8390 e8161 :=
  baseFull (.red_trans e8390 e8395 e8161 (h8323 s) (h8326 s) ⟨by decide, by decide⟩)

private theorem h8331 (s : Reads G) : Core.DefEq G.1 G.2 e8390 e8161 true :=
  baseFull (.defeq_red e8390 e8161 e8161 true true false (h8327 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6682 [e8049,e8159] (Spine.spine_app _ e8159 _ [e8049] (Spine.spine_app _ e8049 _ [] (Spine.spine_head e6682 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8332 (s : Reads G) : Core.DefEq G.1 G.2 e8161 e8390 true :=
  baseFull (.defeq_symm e8161 e8390 true true (h8331 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8334 (s : Reads G) : Core.Check G.1 G.2 e8281 e8164 :=
  baseFull (.check_app e8233 e8280 e8391 e8390 e8164 e8161 e8164 (h8316 s) (.inl rfl) (h8317 s) (fun _ => h8332 s) (by exact plugCorrect [e8280] rfl e8164 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8336 (s : Reads G) : Core.Check G.1 G.2 e8373 e9 :=
  baseFull (.check_app e8372 e8281 e8382 e8164 e9 e8164 e9 (h8289 s) (.inl rfl) (h8334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8341 (s : Reads G) : Core.Check G.1 G.2 e8345 e8398 :=
  baseFull (.check_app e6731 e8332 e6692 e1 e6691 e1 e8398 (h4678 s) (.inl rfl) (h8183 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8332] rfl e6691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8344 (s : Reads G) : Core.Check G.1 G.2 e8361 e8399 :=
  baseFull (.check_app e8345 e8352 e8398 e8333 e8397 e8333 e8399 (h8341 s) (.inl rfl) (h8221 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8352] rfl e8397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8346 (s : Reads G) : Core.Check G.1 G.2 e8374 e9 :=
  baseFull (.check_app e8361 e8370 e8399 e8353 e9 e8353 e9 (h8344 s) (.inl rfl) (h8275 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8370] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8347 (s : Reads G) : Core.Check G.1 G.2 e8375 e9 :=
  baseFull (.check_pi e8373 e8374 e8374 e9 e9 15 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8396] rfl e8374 0 (by decide)) (h8336 s) (.inl rfl) (h8346 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8348 (s : Reads G) : Core.Check G.1 G.2 e8376 e9 :=
  baseFull (.check_pi e8356 e8375 e8375 e9 e9 15 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8380] rfl e8375 0 (by decide)) (h8268 s) (.inl rfl) (h8347 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8349 (s : Reads G) : Core.Check G.1 G.2 e8365 e9 :=
  baseFull (.check_pi e8353 e8364 e8376 e9 e9 14 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8370] rfl e8364 0 (by decide)) (h8231 s) (.inl rfl) (h8348 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8350 (s : Reads G) : Core.Check G.1 G.2 e8351 e9 :=
  baseFull (.check_pi e8333 e8350 e8365 e9 e9 13 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8352] rfl e8350 0 (by decide)) (h8185 s) (.inl rfl) (h8349 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8352 (s : Reads G) : Core.Check G.1 G.2 e8287 e28 :=
  baseFull (.check_lam e1 e8286 e8351 e9 e9 e0 12 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8332] rfl e8286 0 (by decide)) (h1 s) (.inl rfl) (h8350 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8365 (s : Reads G) : Core.Check G.1 G.2 e8288 e8404 :=
  baseFull (.check_app e8057 e8287 e8331 e28 e8330 e28 e8404 (h8138 s) (.inl rfl) (h8352 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8287] rfl e8330 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8366 (s : Reads G) : Core.Check G.1 G.2 e8078 e9 :=
  baseFull (.check_app e4965 e8055 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8396 (s : Reads G) : Core.Check G.1 G.2 e8405 e8078 :=
  baseFull (.check_fvar 12 e8078 ⟨by decide, by decide⟩)

private theorem h8397 (s : Reads G) : Core.Red G.1 G.2 e8078 e8421 :=
  baseFull (.red_app e4965 e5095 e8055 (h369 s) ⟨by decide, by decide⟩)

private theorem h8398 (s : Reads G) : Core.Red G.1 G.2 e8421 e8422 :=
  baseFull (.red_app e5095 e5100 e8055 (h380 s) ⟨by decide, by decide⟩)

private theorem h8399 (s : Reads G) : Core.Red G.1 G.2 e8422 e8058 :=
  baseFull (.red_app e5100 e5016 e8055 (h390 s) ⟨by decide, by decide⟩)

private theorem h8402 (s : Reads G) : Core.DefEq G.1 G.2 e8422 e8058 true :=
  baseFull (.defeq_red e8422 e8058 e8058 true true false (h8399 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e8055]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8403 (s : Reads G) : Core.DefEq G.1 G.2 e8421 e8058 true :=
  baseFull (.defeq_red e8421 e8422 e8058 true true true (h8398 s) (fun _ => h8402 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8404 (s : Reads G) : Core.DefEq G.1 G.2 e8078 e8058 true :=
  baseFull (.defeq_red e8078 e8421 e8058 true true true (h8397 s) (fun _ => h8403 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8406 (s : Reads G) : Core.Check G.1 G.2 e8406 e9 :=
  baseFull (.check_app e8063 e8405 e8378 e8058 e9 e8078 e9 (h8283 s) (.inl rfl) (h8396 s) (fun _ => h8404 s) (by exact plugCorrect [e8405] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8417 (s : Reads G) : Core.Check G.1 G.2 e8080 e8426 :=
  baseFull (.check_app e846 e8078 e7671 e9 e7670 e9 e8426 (h6543 s) (.inl rfl) (h8366 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8078] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8419 (s : Reads G) : Core.Check G.1 G.2 e8407 e7669 :=
  baseFull (.check_app e8080 e8405 e8426 e8078 e7669 e8078 e7669 (h8417 s) (.inl rfl) (h8396 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8405] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8420 (s : Reads G) : Core.Check G.1 G.2 e8408 e8378 :=
  baseFull (.check_app e8407 e8058 e7669 e9 e842 e9 e8378 (h8419 s) (.inl rfl) (h8253 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8058] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8421 (s : Reads G) : Core.Check G.1 G.2 e8409 e9 :=
  baseFull (.check_app e8408 e8162 e8378 e8058 e9 e8058 e9 (h8420 s) (.inl rfl) (h8266 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8162] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8450 (s : Reads G) : Core.Check G.1 G.2 e8085 e8440 :=
  baseFull (.check_app e943 e8078 e7805 e9 e7804 e9 e8440 (h6891 s) (.inl rfl) (h8366 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8078] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8451 (s : Reads G) : Core.DefEq G.1 G.2 e8058 e8078 true :=
  baseFull (.defeq_symm e8058 e8078 true true (h8404 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8468 (s : Reads G) : Core.Check G.1 G.2 e8177 e8447 :=
  baseFull (.check_app e8085 e8162 e8440 e8078 e8439 e8058 e8447 (h8450 s) (.inl rfl) (h8266 s) (fun _ => h8451 s) (by exact plugCorrect [e8162] rfl e8439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8498 (s : Reads G) : Core.Check G.1 G.2 e8448 e8461 :=
  baseFull (.check_app e846 e8406 e7671 e9 e7670 e9 e8461 (h6543 s) (.inl rfl) (h8406 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8406] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8499 (s : Reads G) : Core.Check G.1 G.2 e8423 e8406 :=
  baseFull (.check_fvar 13 e8406 ⟨by decide, by decide⟩)

private theorem h8501 (s : Reads G) : Core.Check G.1 G.2 e8456 e7669 :=
  baseFull (.check_app e8448 e8423 e8461 e8406 e7669 e8406 e7669 (h8498 s) (.inl rfl) (h8499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8423] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8502 (s : Reads G) : Core.Check G.1 G.2 e8457 e8382 :=
  baseFull (.check_app e8456 e8164 e7669 e9 e842 e9 e8382 (h8501 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8503 (s : Reads G) : Core.Check G.1 G.2 e8458 e9 :=
  baseFull (.check_app e8457 e8281 e8382 e8164 e9 e8164 e9 (h8502 s) (.inl rfl) (h8334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8513 (s : Reads G) : Core.Check G.1 G.2 e8097 e8464 :=
  baseFull (.check_app e6731 e8055 e6692 e1 e6691 e1 e8464 (h4678 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e6691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8516 (s : Reads G) : Core.Check G.1 G.2 e8452 e8465 :=
  baseFull (.check_app e8097 e8405 e8464 e8078 e8463 e8078 e8465 (h8513 s) (.inl rfl) (h8396 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8405] rfl e8463 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8518 (s : Reads G) : Core.Check G.1 G.2 e8459 e9 :=
  baseFull (.check_app e8452 e8423 e8465 e8406 e9 e8406 e9 (h8516 s) (.inl rfl) (h8499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8423] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8519 (s : Reads G) : Core.Check G.1 G.2 e8460 e9 :=
  baseFull (.check_pi e8458 e8459 e8459 e9 e9 14 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8462] rfl e8459 0 (by decide)) (h8503 s) (.inl rfl) (h8518 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8520 (s : Reads G) : Core.Check G.1 G.2 e8455 e9 :=
  baseFull (.check_pi e8406 e8454 e8460 e9 e9 13 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8423] rfl e8454 0 (by decide)) (h8406 s) (.inl rfl) (h8519 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8522 (s : Reads G) : Core.Check G.1 G.2 e8292 e8432 :=
  baseFull (.check_lam e8078 e8291 e8455 e9 e9 e9 12 Level.zero (by decide) (by exact plugCorrect [e8405] rfl e8291 0 (by decide)) (h8366 s) (.inl rfl) (h8520 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8535 (s : Reads G) : Core.Check G.1 G.2 e8293 e8470 :=
  baseFull (.check_app e8177 e8292 e8447 e8432 e8446 e8432 e8470 (h8468 s) (.inl rfl) (h8522 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8292] rfl e8446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8561 (s : Reads G) : Core.Check G.1 G.2 e8186 e8484 :=
  baseFull (.check_app e846 e8164 e7671 e9 e7670 e9 e8484 (h6543 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8562 (s : Reads G) : Core.Check G.1 G.2 e8471 e8164 :=
  baseFull (.check_fvar 12 e8164 ⟨by decide, by decide⟩)

private theorem h8564 (s : Reads G) : Core.Check G.1 G.2 e8472 e7669 :=
  baseFull (.check_app e8186 e8471 e8484 e8164 e7669 e8164 e7669 (h8561 s) (.inl rfl) (h8562 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8471] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8565 (s : Reads G) : Core.Check G.1 G.2 e8473 e8382 :=
  baseFull (.check_app e8472 e8164 e7669 e9 e842 e9 e8382 (h8564 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8566 (s : Reads G) : Core.Check G.1 G.2 e8474 e9 :=
  baseFull (.check_app e8473 e8281 e8382 e8164 e9 e8164 e9 (h8565 s) (.inl rfl) (h8334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8593 (s : Reads G) : Core.Check G.1 G.2 e8190 e8496 :=
  baseFull (.check_app e943 e8164 e7805 e9 e7804 e9 e8496 (h6891 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8610 (s : Reads G) : Core.Check G.1 G.2 e8295 e8503 :=
  baseFull (.check_app e8190 e8281 e8496 e8164 e8495 e8164 e8503 (h8593 s) (.inl rfl) (h8334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8281] rfl e8495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8620 (s : Reads G) : Core.Check G.1 G.2 e8192 e8382 :=
  baseFull (.check_app e8097 e8162 e8464 e8078 e8463 e8058 e8382 (h8513 s) (.inl rfl) (h8266 s) (fun _ => h8451 s) (by exact plugCorrect [e8162] rfl e8463 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8621 (s : Reads G) : Core.Check G.1 G.2 e8504 e8164 :=
  baseFull (.check_fvar 10 e8164 ⟨by decide, by decide⟩)

private theorem h8623 (s : Reads G) : Core.Check G.1 G.2 e8505 e9 :=
  baseFull (.check_app e8192 e8504 e8382 e8164 e9 e8164 e9 (h8620 s) (.inl rfl) (h8621 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8504] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8625 (s : Reads G) : Core.Check G.1 G.2 e8194 e8382 :=
  baseFull (.check_lam e8164 e8193 e8505 e9 e9 e9 10 Level.zero (by decide) (by exact plugCorrect [e8504] rfl e8193 0 (by decide)) (h8284 s) (.inl rfl) (h8623 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8638 (s : Reads G) : Core.Check G.1 G.2 e8296 e8510 :=
  baseFull (.check_app e8295 e8194 e8503 e8382 e8502 e8382 e8510 (h8610 s) (.inl rfl) (h8625 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8194] rfl e8502 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8639 (s : Reads G) : Core.Check G.1 G.2 e7564 e6742 :=
  baseFull (.check_fvar 7 e6742 ⟨by decide, by decide⟩)

private theorem h8654 (s : Reads G) : Core.Check G.1 G.2 e8116 e8518 :=
  baseFull (.check_app e7564 e8049 e6742 e1 e6741 e1 e8518 (h8639 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e6741 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8666 (s : Reads G) : Core.Check G.1 G.2 e8196 e8523 :=
  baseFull (.check_app e8116 e8159 e8518 e8050 e8517 e8050 e8523 (h8654 s) (.inl rfl) (h7930 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8159] rfl e8517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8675 (s : Reads G) : Core.Check G.1 G.2 e8251 e8526 :=
  baseFull (.check_app e8196 e8232 e8523 e8160 e8522 e8160 e8526 (h8666 s) (.inl rfl) (h8314 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8232] rfl e8522 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8681 (s : Reads G) : Core.Check G.1 G.2 e8297 e8527 :=
  baseFull (.check_app e8251 e8280 e8526 e8161 e8525 e8161 e8527 (h8675 s) (.inl rfl) (h8317 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8280] rfl e8525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8685 (s : Reads G) : Core.Red G.1 G.2 e8506 e8527 :=
  baseFull (.red_beta e8164 e8193 e8281 e8527 (by exact plugCorrect [e8281] rfl e8193 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8690 (s : Reads G) : Core.DefEq G.1 G.2 e8506 e8527 true :=
  baseFull (.defeq_red e8506 e8527 e8527 true true false (h8685 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6731 [e8055,e8162,e8281] (Spine.spine_app _ e8281 _ [e8055,e8162] (Spine.spine_app _ e8162 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e6731 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8691 (s : Reads G) : Core.DefEq G.1 G.2 e8527 e8506 true :=
  baseFull (.defeq_symm e8527 e8506 true true (h8690 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8693 (s : Reads G) : Core.Check G.1 G.2 e8298 e8509 :=
  baseFull (.check_app e8296 e8297 e8510 e8506 e8509 e8527 e8509 (h8638 s) (.inl rfl) (h8681 s) (fun _ => h8691 s) (by exact plugCorrect [e8297] rfl e8509 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8699 (s : Reads G) : Core.Check G.1 G.2 e8475 e8530 :=
  baseFull (.check_app e8298 e8471 e8509 e8164 e8508 e8164 e8530 (h8693 s) (.inl rfl) (h8562 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8471] rfl e8508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8716 (s : Reads G) : Core.Check G.1 G.2 e8201 e8536 :=
  baseFull (.check_app e1010 e8164 e7898 e9 e7897 e9 e8536 (h7129 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8725 (s : Reads G) : Core.Check G.1 G.2 e8476 e8541 :=
  baseFull (.check_app e8201 e8471 e8536 e8164 e8535 e8164 e8541 (h8716 s) (.inl rfl) (h8562 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8471] rfl e8535 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8733 (s : Reads G) : Core.Check G.1 G.2 e8477 e8543 :=
  baseFull (.check_app e8476 e8281 e8541 e8164 e8540 e8164 e8543 (h8725 s) (.inl rfl) (h8334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8281] rfl e8540 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8744 (s : Reads G) : Core.Check G.1 G.2 e8204 e8551 :=
  baseFull (.check_app e1025 e8164 e7921 e9 e7920 e9 e8551 (h7175 s) (.inl rfl) (h8284 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8164] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8756 (s : Reads G) : Core.Check G.1 G.2 e8478 e8555 :=
  baseFull (.check_app e8204 e8471 e8551 e8164 e8550 e8164 e8555 (h8744 s) (.inl rfl) (h8562 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8471] rfl e8550 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8762 (s : Reads G) : Core.Check G.1 G.2 e8479 e8556 :=
  baseFull (.check_app e8478 e8281 e8555 e8164 e8554 e8164 e8556 (h8756 s) (.inl rfl) (h8334 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8281] rfl e8554 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8763 (s : Reads G) : Core.Check G.1 G.2 e8485 e8474 :=
  baseFull (.check_fvar 13 e8474 ⟨by decide, by decide⟩)

private theorem h8765 (s : Reads G) : Core.Check G.1 G.2 e8486 e8542 :=
  baseFull (.check_app e8479 e8485 e8556 e8474 e8542 e8474 e8542 (h8762 s) (.inl rfl) (h8763 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8485] rfl e8542 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8767 (s : Reads G) : Core.Check G.1 G.2 e8487 e8528 :=
  baseFull (.check_app e8477 e8486 e8543 e8542 e8528 e8542 e8528 (h8733 s) (.inl rfl) (h8765 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8486] rfl e8528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8769 (s : Reads G) : Core.Check G.1 G.2 e8488 e8529 :=
  baseFull (.check_app e8475 e8487 e8530 e8528 e8529 e8528 e8529 (h8699 s) (.inl rfl) (h8767 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8487] rfl e8529 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8771 (s : Reads G) : Core.Check G.1 G.2 e8483 e8557 :=
  baseFull (.check_lam e8474 e8482 e8488 e8529 e8529 e9 13 Level.zero (by decide) (by exact plugCorrect [e8485] rfl e8482 0 (by decide)) (h8566 s) (.inl rfl) (h8769 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8783 (s : Reads G) : Core.Check G.1 G.2 e8306 e8559 :=
  baseFull (.check_lam e8164 e8305 e8483 e8557 e8558 e9 12 Level.zero (by decide) (by exact plugCorrect [e8471] rfl e8305 0 (by decide)) (h8284 s) (.inl rfl) (h8771 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8800 (s : Reads G) : Core.Red G.1 G.2 e8466 e8562 :=
  baseFull (.red_beta e8078 e8291 e8162 e8562 (by exact plugCorrect [e8162] rfl e8291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8809 (s : Reads G) : Core.Red G.1 G.2 e8529 e8563 :=
  baseFull (.red_beta e8164 e8193 e8471 e8563 (by exact plugCorrect [e8471] rfl e8193 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8812 (s : Reads G) : Core.DefEq G.1 G.2 e8529 e8563 true :=
  baseFull (.defeq_red e8529 e8563 e8563 true true false (h8809 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6731 [e8055,e8162,e8471] (Spine.spine_app _ e8471 _ [e8055,e8162] (Spine.spine_app _ e8162 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e6731 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8813 (s : Reads G) : Core.DefEq G.1 G.2 e8563 e8529 true :=
  baseFull (.defeq_symm e8563 e8529 true true (h8812 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8814 (s : Reads G) : Core.DefEq G.1 G.2 e8564 e8557 true :=
  baseFull (.defeq_pi e8474 e8474 e8563 e8529 e8563 e8529 13 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8485] rfl e8563 0 (by decide)) (by exact plugCorrect [e8485] rfl e8529 0 (by decide)) (fun _ => h8813 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8815 (s : Reads G) : Core.DefEq G.1 G.2 e8562 e8559 true :=
  baseFull (.defeq_pi e8164 e8164 e8561 e8558 e8564 e8557 12 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8471] rfl e8561 0 (by decide)) (by exact plugCorrect [e8471] rfl e8558 0 (by decide)) (fun _ => h8814 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8816 (s : Reads G) : Core.DefEq G.1 G.2 e8466 e8559 true :=
  baseFull (.defeq_red e8466 e8562 e8559 true true true (h8800 s) (fun _ => h8815 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8817 (s : Reads G) : Core.DefEq G.1 G.2 e8559 e8466 true :=
  baseFull (.defeq_symm e8559 e8466 true true (h8816 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8819 (s : Reads G) : Core.Check G.1 G.2 e8307 e8469 :=
  baseFull (.check_app e8293 e8306 e8470 e8466 e8469 e8559 e8469 (h8535 s) (.inl rfl) (h8783 s) (fun _ => h8817 s) (by exact plugCorrect [e8306] rfl e8469 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8825 (s : Reads G) : Core.Check G.1 G.2 e8410 e8567 :=
  baseFull (.check_app e8307 e8405 e8469 e8078 e8468 e8078 e8567 (h8819 s) (.inl rfl) (h8396 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8405] rfl e8468 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8842 (s : Reads G) : Core.Check G.1 G.2 e8135 e8573 :=
  baseFull (.check_app e1010 e8078 e7898 e9 e7897 e9 e8573 (h7129 s) (.inl rfl) (h8366 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8078] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8851 (s : Reads G) : Core.Check G.1 G.2 e8411 e8578 :=
  baseFull (.check_app e8135 e8405 e8573 e8078 e8572 e8078 e8578 (h8842 s) (.inl rfl) (h8396 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8405] rfl e8572 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8859 (s : Reads G) : Core.Check G.1 G.2 e8412 e8580 :=
  baseFull (.check_app e8411 e8162 e8578 e8078 e8577 e8058 e8580 (h8851 s) (.inl rfl) (h8266 s) (fun _ => h8451 s) (by exact plugCorrect [e8162] rfl e8577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8870 (s : Reads G) : Core.Check G.1 G.2 e8138 e8587 :=
  baseFull (.check_app e1025 e8078 e7921 e9 e7920 e9 e8587 (h7175 s) (.inl rfl) (h8366 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8078] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8879 (s : Reads G) : Core.Check G.1 G.2 e8413 e8592 :=
  baseFull (.check_app e8138 e8405 e8587 e8078 e8586 e8078 e8592 (h8870 s) (.inl rfl) (h8396 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8405] rfl e8586 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8885 (s : Reads G) : Core.Check G.1 G.2 e8414 e8594 :=
  baseFull (.check_app e8413 e8162 e8592 e8078 e8591 e8058 e8594 (h8879 s) (.inl rfl) (h8266 s) (fun _ => h8451 s) (by exact plugCorrect [e8162] rfl e8591 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8886 (s : Reads G) : Core.Check G.1 G.2 e8427 e8409 :=
  baseFull (.check_fvar 14 e8409 ⟨by decide, by decide⟩)

private theorem h8893 (s : Reads G) : Core.DefEq G.1 G.2 e8408 e8588 true :=
  baseFull (.defeq_app e8407 e8058 e8407 e8078 true true (fun h => (h rfl).elim) (fun _ => h8451 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e8078,e8405,e8058]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e8078,e8405,e8078]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8898 (s : Reads G) : Core.DefEq G.1 G.2 e8409 e8593 true :=
  baseFull (.defeq_app e8408 e8162 e8588 e8162 true true (fun _ => h8893 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e8078,e8405,e8058,e8162]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e8078,e8405,e8078,e8162]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8900 (s : Reads G) : Core.Check G.1 G.2 e8428 e8579 :=
  baseFull (.check_app e8414 e8427 e8594 e8593 e8579 e8409 e8579 (h8885 s) (.inl rfl) (h8886 s) (fun _ => h8898 s) (by exact plugCorrect [e8427] rfl e8579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8902 (s : Reads G) : Core.Check G.1 G.2 e8429 e8565 :=
  baseFull (.check_app e8412 e8428 e8580 e8579 e8565 e8579 e8565 (h8859 s) (.inl rfl) (h8900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8428] rfl e8565 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8904 (s : Reads G) : Core.Check G.1 G.2 e8430 e8566 :=
  baseFull (.check_app e8410 e8429 e8567 e8565 e8566 e8565 e8566 (h8825 s) (.inl rfl) (h8902 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8429] rfl e8566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8905 (s : Reads G) : Core.Red G.1 G.2 e8566 e8455 :=
  baseFull (.red_beta e8078 e8291 e8405 e8455 (by exact plugCorrect [e8405] rfl e8291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8906 (s : Reads G) : Core.Check G.1 G.2 e8431 e8460 :=
  baseFull (.check_app e8430 e8423 e8566 e8406 e8454 e8406 e8460 (h8904 s) (.inr (h8905 s)) (h8499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8423] rfl e8454 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8908 (s : Reads G) : Core.Check G.1 G.2 e8425 e8595 :=
  baseFull (.check_lam e8409 e8424 e8431 e8460 e8460 e9 14 Level.zero (by decide) (by exact plugCorrect [e8427] rfl e8424 0 (by decide)) (h8421 s) (.inl rfl) (h8906 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8922 (s : Reads G) : Core.Check G.1 G.2 e8420 e8602 :=
  baseFull (.check_lam e8406 e8419 e8425 e8595 e8601 e9 13 Level.zero (by decide) (by exact plugCorrect [e8423] rfl e8419 0 (by decide)) (h8406 s) (.inl rfl) (h8908 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8952 (s : Reads G) : Core.Check G.1 G.2 e8313 e8613 :=
  baseFull (.check_lam e8078 e8312 e8420 e8602 e8612 e9 12 Level.zero (by decide) (by exact plugCorrect [e8405] rfl e8312 0 (by decide)) (h8366 s) (.inl rfl) (h8922 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8987 (s : Reads G) : Core.Red G.1 G.2 e8400 e8613 :=
  baseFull (.red_beta e1 e8286 e8055 e8613 (by exact plugCorrect [e8055] rfl e8286 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8990 (s : Reads G) : Core.DefEq G.1 G.2 e8400 e8613 true :=
  baseFull (.defeq_red e8400 e8613 e8613 true true false (h8987 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8613 [] (Spine.spine_head e8613 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8991 (s : Reads G) : Core.DefEq G.1 G.2 e8613 e8400 true :=
  baseFull (.defeq_symm e8613 e8400 true true (h8990 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8993 (s : Reads G) : Core.Check G.1 G.2 e8314 e8403 :=
  baseFull (.check_app e8288 e8313 e8404 e8400 e8403 e8613 e8403 (h8365 s) (.inl rfl) (h8952 s) (fun _ => h8991 s) (by exact plugCorrect [e8313] rfl e8403 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8999 (s : Reads G) : Core.Check G.1 G.2 e8315 e8616 :=
  baseFull (.check_app e8314 e6751 e8403 e1 e8402 e1 e8616 (h8993 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e8402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9007 (s : Reads G) : Core.Check G.1 G.2 e8150 e8617 :=
  baseFull (.check_app e7437 e8055 e8030 e1 e8029 e1 e8617 (h7500 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e8029 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9008 (s : Reads G) : Core.Check G.1 G.2 e8320 e8056 :=
  baseFull (.check_fvar 12 e8056 ⟨by decide, by decide⟩)

private theorem h9010 (s : Reads G) : Core.Check G.1 G.2 e8321 e8614 :=
  baseFull (.check_app e8150 e8320 e8617 e8056 e8614 e8056 e8614 (h9007 s) (.inl rfl) (h9008 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8320] rfl e8614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9012 (s : Reads G) : Core.Check G.1 G.2 e8322 e8615 :=
  baseFull (.check_app e8315 e8321 e8616 e8614 e8615 e8614 e8615 (h8999 s) (.inl rfl) (h9010 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8321] rfl e8615 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9025 (s : Reads G) : Core.Red G.1 G.2 e8615 e8625 :=
  baseFull (.red_beta e1 e8286 e6751 e8625 (by exact plugCorrect [e6751] rfl e8286 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9037 (s : Reads G) : Core.Check G.1 G.2 e8323 e8632 :=
  baseFull (.check_app e8322 e6762 e8615 e6752 e8624 e6752 e8632 (h9012 s) (.inr (h9025 s)) (h4658 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6762] rfl e8624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9045 (s : Reads G) : Core.Check G.1 G.2 e8324 e8636 :=
  baseFull (.check_app e8323 e6773 e8632 e6763 e8631 e6763 e8636 (h9037 s) (.inl rfl) (h4940 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6773] rfl e8631 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9047 (s : Reads G) : Core.Check G.1 G.2 e8319 e8637 :=
  baseFull (.check_lam e8056 e8318 e8324 e8636 e8636 e9 12 Level.zero (by decide) (by exact plugCorrect [e8320] rfl e8318 0 (by decide)) (h8111 s) (.inl rfl) (h9045 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9059 (s : Reads G) : Core.Check G.1 G.2 e8275 e8643 :=
  baseFull (.check_lam e8161 e8274 e8319 e8637 e8642 e9 11 Level.zero (by decide) (by exact plugCorrect [e8280] rfl e8274 0 (by decide)) (h8030 s) (.inl rfl) (h9047 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9075 (s : Reads G) : Core.Check G.1 G.2 e8230 e8651 :=
  baseFull (.check_lam e8160 e8229 e8275 e8643 e8650 e9 10 Level.zero (by decide) (by exact plugCorrect [e8232] rfl e8229 0 (by decide)) (h7932 s) (.inl rfl) (h9059 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9108 (s : Reads G) : Core.Check G.1 G.2 e8158 e8666 :=
  baseFull (.check_lam e8050 e8157 e8230 e8651 e8665 e9 9 Level.zero (by decide) (by exact plugCorrect [e8159] rfl e8157 0 (by decide)) (h7789 s) (.inl rfl) (h9075 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9166 (s : Reads G) : Core.Check G.1 G.2 e7590 e8687 :=
  baseFull (.check_lam e1 e7589 e8158 e8666 e8686 e0 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8049] rfl e7589 0 (by decide)) (h1 s) (.inl rfl) (h9108 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9305 (s : Reads G) : Core.Red G.1 G.2 e8712 e8757 :=
  baseFull (.red_beta e1 e6685 e7638 e8757 (by exact plugCorrect [e7638] rfl e6685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9306 (s : Reads G) : Core.Red G.1 G.2 e8738 e8758 :=
  baseFull (.red_app e8712 e8757 e7653 (h9305 s) ⟨by decide, by decide⟩)

private theorem h9309 (s : Reads G) : Core.Red G.1 G.2 e8758 e8724 :=
  baseFull (.red_beta e8755 e8756 e7653 e8724 (by exact plugCorrect [e7653] rfl e8756 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9310 (s : Reads G) : Core.Red G.1 G.2 e8738 e8724 :=
  baseFull (.red_trans e8738 e8758 e8724 (h9306 s) (h9309 s) ⟨by decide, by decide⟩)

private theorem h9314 (s : Reads G) : Core.DefEq G.1 G.2 e8738 e8724 true :=
  baseFull (.defeq_red e8738 e8724 e8724 true true false (h9310 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6682 [e7638,e7653] (Spine.spine_app _ e7653 _ [e7638] (Spine.spine_app _ e7638 _ [] (Spine.spine_head e6682 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9315 (s : Reads G) : Core.DefEq G.1 G.2 e8724 e8738 true :=
  baseFull (.defeq_symm e8724 e8738 true true (h9314 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9367 (s : Reads G) : Core.Red G.1 G.2 e8714 e8775 :=
  baseFull (.red_beta e1 e7517 e8690 e8775 (by exact plugCorrect [e8690] rfl e7517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9368 (s : Reads G) : Core.Red G.1 G.2 e8739 e8776 :=
  baseFull (.red_app e8714 e8775 e8725 (h9367 s) ⟨by decide, by decide⟩)

private theorem h9389 (s : Reads G) : Core.Red G.1 G.2 e8776 e8781 :=
  baseFull (.red_beta e8692 e8774 e8725 e8781 (by exact plugCorrect [e8725] rfl e8774 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9390 (s : Reads G) : Core.Red G.1 G.2 e8739 e8781 :=
  baseFull (.red_trans e8739 e8776 e8781 (h9368 s) (h9389 s) ⟨by decide, by decide⟩)

private theorem h9391 (s : Reads G) : Core.Red G.1 G.2 e8765 e8782 :=
  baseFull (.red_app e8739 e8781 e8760 (h9390 s) ⟨by decide, by decide⟩)

private theorem h9402 (s : Reads G) : Core.Red G.1 G.2 e8782 e8764 :=
  baseFull (.red_beta e8727 e8780 e8760 e8764 (by exact plugCorrect [e8760] rfl e8780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9403 (s : Reads G) : Core.Red G.1 G.2 e8765 e8764 :=
  baseFull (.red_trans e8765 e8782 e8764 (h9391 s) (h9402 s) ⟨by decide, by decide⟩)

private theorem h9406 (s : Reads G) : Core.DefEq G.1 G.2 e8765 e8764 true :=
  baseFull (.defeq_red e8765 e8764 e8764 true true false (h9403 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8764 [] (Spine.spine_head e8764 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9407 (s : Reads G) : Core.DefEq G.1 G.2 e8764 e8765 true :=
  baseFull (.defeq_symm e8764 e8765 true true (h9406 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9408 (s : Reads G) : Core.DefEq G.1 G.2 e8751 e8754 true :=
  baseFull (.defeq_pi e8724 e8738 e8750 e8753 e8764 e8765 9 true true (fun _ => h9315 s) (by decide) (by decide) (by exact plugCorrect [e8759] rfl e8750 0 (by decide)) (by exact plugCorrect [e8759] rfl e8753 0 (by decide)) (fun _ => h9407 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9409 (s : Reads G) : Core.DefEq G.1 G.2 e8737 e8744 true :=
  baseFull (.defeq_pi e7654 e7654 e8736 e8743 e8751 e8754 8 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7663] rfl e8736 0 (by decide)) (by exact plugCorrect [e7663] rfl e8743 0 (by decide)) (fun _ => h9408 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9410 (s : Reads G) : Core.DefEq G.1 G.2 e8711 e8723 true :=
  baseFull (.defeq_pi e7639 e7639 e8710 e8722 e8737 e8744 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7653] rfl e8710 0 (by decide)) (by exact plugCorrect [e7653] rfl e8722 0 (by decide)) (fun _ => h9409 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9411 (s : Reads G) : Core.DefEq G.1 G.2 e8687 e7688 true :=
  baseFull (.defeq_pi e1 e1 e8686 e7687 e8711 e8723 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7638] rfl e8686 0 (by decide)) (by exact plugCorrect [e7638] rfl e7687 0 (by decide)) (fun _ => h9410 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9413 (s : Reads G) : Core.Check G.1 G.2 e7591 e7709 :=
  baseFull (.check_app e7558 e7590 e7710 e7688 e7709 e8687 e7709 (h7573 s) (.inl rfl) (h9166 s) (fun _ => h9411 s) (by exact plugCorrect [e7590] rfl e7709 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9430 (s : Reads G) : Core.Red G.1 G.2 e7697 e8792 :=
  baseFull (.red_beta e1 e7517 e6751 e8792 (by exact plugCorrect [e6751] rfl e7517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9431 (s : Reads G) : Core.Red G.1 G.2 e7704 e8793 :=
  baseFull (.red_app e7697 e8792 e6762 (h9430 s) ⟨by decide, by decide⟩)

private theorem h9443 (s : Reads G) : Core.Red G.1 G.2 e8793 e8800 :=
  baseFull (.red_beta e6769 e8791 e6762 e8800 (by exact plugCorrect [e6762] rfl e8791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9444 (s : Reads G) : Core.Red G.1 G.2 e7704 e8800 :=
  baseFull (.red_trans e7704 e8793 e8800 (h9431 s) (h9443 s) ⟨by decide, by decide⟩)

private theorem h9445 (s : Reads G) : Core.Red G.1 G.2 e7709 e8801 :=
  baseFull (.red_app e7704 e8800 e6773 (h9444 s) ⟨by decide, by decide⟩)

private theorem h9454 (s : Reads G) : Core.Red G.1 G.2 e8801 e8805 :=
  baseFull (.red_beta e6763 e8799 e6773 e8805 (by exact plugCorrect [e6773] rfl e8799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9455 (s : Reads G) : Core.Red G.1 G.2 e7709 e8805 :=
  baseFull (.red_trans e7709 e8801 e8805 (h9445 s) (h9454 s) ⟨by decide, by decide⟩)

private theorem h9461 (s : Reads G) : Core.Check G.1 G.2 e1249 e8810 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9467 (s : Reads G) : Core.Check G.1 G.2 e1250 e8811 :=
  baseFull (.check_app e1249 e1 e8810 e0 e8809 e0 e8811 (h9461 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9471 (s : Reads G) : Core.Check G.1 G.2 e7458 e8783 :=
  baseFull (.check_app e1250 e6751 e8811 e1 e3007 e1 e8783 (h9467 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e3007 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9473 (s : Reads G) : Core.Check G.1 G.2 e7592 e8804 :=
  baseFull (.check_app e7591 e7458 e7709 e8783 e8804 e8783 e8804 (h9413 s) (.inr (h9455 s)) (h9471 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7458] rfl e8804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9480 (s : Reads G) : Core.Check G.1 G.2 e1259 e8817 :=
  baseFull (.check_const 174 1 0 [Level.zero] e1258 e8817 rfl s.c65 (by lv) ⟨by decide, by decide⟩)

private theorem h9489 (s : Reads G) : Core.Check G.1 G.2 e7460 e8821 :=
  baseFull (.check_app e1259 e6752 e8817 e9 e8816 e9 e8821 (h9480 s) (.inl rfl) (h4638 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6752] rfl e8816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9495 (s : Reads G) : Core.Check G.1 G.2 e7502 e8823 :=
  baseFull (.check_app e7460 e6762 e8821 e6752 e8820 e6752 e8823 (h9489 s) (.inl rfl) (h4658 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6762] rfl e8820 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9502 (s : Reads G) : Core.DefEq G.1 G.2 e8822 e8784 true :=
  baseFull (.defeq_app e7471 e6752 e7471 e6769 true true (fun h => (h rfl).elim) (fun _ => h4666 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e6752,e6762,e6752]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e6752,e6762,e6769]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9507 (s : Reads G) : Core.DefEq G.1 G.2 e8823 e8794 true :=
  baseFull (.defeq_app e8822 e6762 e8784 e6762 true true (fun _ => h9502 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e6752,e6762,e6752,e6762]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e6752,e6762,e6769,e6762]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9509 (s : Reads G) : Core.Check G.1 G.2 e7593 e8803 :=
  baseFull (.check_app e7592 e7502 e8804 e8794 e8803 e8823 e8803 (h9473 s) (.inl rfl) (h9495 s) (fun _ => h9507 s) (by exact plugCorrect [e7502] rfl e8803 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9518 (s : Reads G) : Core.Check G.1 G.2 e7504 e8827 :=
  baseFull (.check_app e1259 e6763 e8817 e9 e8816 e9 e8827 (h9480 s) (.inl rfl) (h4668 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6763] rfl e8816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9525 (s : Reads G) : Core.Check G.1 G.2 e7535 e8802 :=
  baseFull (.check_app e7504 e6773 e8827 e6763 e8826 e6763 e8802 (h9518 s) (.inl rfl) (h4940 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6773] rfl e8826 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9527 (s : Reads G) : Core.Check G.1 G.2 e7594 e6774 :=
  baseFull (.check_app e7593 e7535 e8803 e8802 e6774 e8802 e6774 (h9509 s) (.inl rfl) (h9525 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7535] rfl e6774 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9529 (s : Reads G) : Core.Check G.1 G.2 e7563 e6775 :=
  baseFull (.check_lam e6742 e7562 e7594 e6774 e6774 e9 7 Level.zero (by decide) (by exact plugCorrect [e7564] rfl e7562 0 (by decide)) (h4931 s) (.inl rfl) (h9527 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9531 (s : Reads G) : Core.Check G.1 G.2 e7538 e6776 :=
  baseFull (.check_lam e6735 e7537 e7563 e6775 e6775 e9 6 Level.zero (by decide) (by exact plugCorrect [e6791] rfl e7537 0 (by decide)) (h4725 s) (.inl rfl) (h9529 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9539 (s : Reads G) : Core.Check G.1 G.2 e7509 e6768 :=
  baseFull (.check_lam e6763 e7508 e7538 e6776 e6767 e9 5 Level.zero (by decide) (by exact plugCorrect [e6773] rfl e7508 0 (by decide)) (h4668 s) (.inl rfl) (h9531 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9553 (s : Reads G) : Core.Check G.1 G.2 e7470 e6761 :=
  baseFull (.check_lam e6752 e7469 e7509 e6768 e6760 e9 4 Level.zero (by decide) (by exact plugCorrect [e6762] rfl e7469 0 (by decide)) (h4638 s) (.inl rfl) (h9539 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9575 (s : Reads G) : Core.Check G.1 G.2 e7411 e6750 :=
  baseFull (.check_lam e1 e7410 e7470 e6761 e6749 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e7410 0 (by decide)) (h1 s) (.inl rfl) (h9553 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9615 (s : Reads G) : Core.Check G.1 G.2 e7316 e6713 :=
  baseFull (.check_lam e6692 e7315 e7411 e6750 e6712 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6731] rfl e7315 0 (by decide)) (h4573 s) (.inl rfl) (h9575 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9718 (s : Reads G) : Core.Check G.1 G.2 e7157 e5179 :=
  baseFull (.check_lam e4983 e7156 e7316 e6713 e5178 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6682] rfl e7156 0 (by decide)) (h230 s) (.inl rfl) (h9615 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9828 (s : Reads G) : Core.Check G.1 G.2 e1278 e228 :=
  baseFull (.check_lam e1 e1277 e7157 e5179 e227 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1277 0 (by decide)) (h1 s) (.inl rfl) (h9718 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e228
def declValue : Expr := e1278
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "ble_eq_true_of_le") "match_1_7"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h4950 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h9828 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 957 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "ndrec")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | 964 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "symm")
  | 173 => (ConLeche.Name.str .anonymous "HEq")
  | 174 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HEq") "refl")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 959 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below")
  | 965 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "casesOn")
  | 960 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "refl")
  | 961 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "below") "step")
  | 66 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "refl")
  | 67 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "step")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 22 => (ConLeche.Name.str .anonymous "Unit")
  | 23 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Unit") "unit")
  | 967 => (ConLeche.Name.str .anonymous "eq_of_heq")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 977).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 977)) := by decide

end VLean.TermAdmission.NatProof_privateInitPrelude0NatBle_eq_true_of_leMatch_1_7

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProof_privateInitPrelude0NatBle_self_eq_trueMatch_1_1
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
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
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
private abbrev e130 : Expr := (Expr.const 22 [])
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e995 : Expr := (Expr.const 23 [])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e8828 : Expr := (Expr.fvar 0 e28)
private abbrev e8829 : Expr := (Expr.app e8828 e686)
private abbrev e8830 : Expr := (Expr.pi e130 e8829)
private abbrev e5242 : Expr := (Expr.fvar 1 e130)
private abbrev e8841 : Expr := (Expr.app e8828 e4974)
private abbrev e8831 : Expr := (Expr.app e8828 e445)
private abbrev e8832 : Expr := (Expr.pi e1 e8831)
private abbrev e8837 : Expr := (Expr.app e8828 e4972)
private abbrev e8838 : Expr := (Expr.pi e8832 e8837)
private abbrev e8842 : Expr := (Expr.fvar 2 e8832)
private abbrev e8839 : Expr := (Expr.pi e8830 e8838)
private abbrev e8840 : Expr := (Expr.fvar 2 e8830)
private abbrev e8833 : Expr := (Expr.app e8828 e8)
private abbrev e8834 : Expr := (Expr.pi e8832 e8833)
private abbrev e8835 : Expr := (Expr.pi e8830 e8834)
private abbrev e8836 : Expr := (Expr.pi e1 e8835)
private abbrev e1279 : Expr := (Expr.app e8 e686)
private abbrev e1280 : Expr := (Expr.pi e130 e1279)
private abbrev e1281 : Expr := (Expr.pi e1280 e459)
private abbrev e1282 : Expr := (Expr.pi e1 e1281)
private abbrev e1283 : Expr := (Expr.pi e28 e1282)
private abbrev e8865 : Expr := (Expr.pi e28 e461)
private abbrev e1284 : Expr := (Expr.const 11 [Level.zero])
private abbrev e8843 : Expr := (Expr.app e8828 e5)
private abbrev e8844 : Expr := (Expr.lam e1 e8843)
private abbrev e8866 : Expr := (Expr.app e8844 e339)
private abbrev e8867 : Expr := (Expr.app e8844 e445)
private abbrev e8868 : Expr := (Expr.pi e1 e8867)
private abbrev e8869 : Expr := (Expr.app e8844 e8)
private abbrev e8870 : Expr := (Expr.pi e8868 e8869)
private abbrev e8871 : Expr := (Expr.pi e8866 e8870)
private abbrev e8872 : Expr := (Expr.pi e1 e8871)
private abbrev e8845 : Expr := (Expr.app e1284 e8844)
private abbrev e8873 : Expr := (Expr.app e8844 e4972)
private abbrev e8874 : Expr := (Expr.pi e8868 e8873)
private abbrev e8875 : Expr := (Expr.pi e8866 e8874)
private abbrev e8852 : Expr := (Expr.app e8845 e4972)
private abbrev e8857 : Expr := (Expr.app e8840 e995)
private abbrev e8876 : Expr := (Expr.app e8828 e339)
private abbrev e8877 : Expr := (Expr.app e5530 e683)
private abbrev e8878 : Expr := (Expr.app e8877 e685)
private abbrev e8879 : Expr := (Expr.app e5534 e683)
private abbrev e8880 : Expr := (Expr.lam e6030 e533)
private abbrev e8881 : Expr := (Expr.app e8880 e685)
private abbrev e8882 : Expr := (Expr.proj 28 0 e685)
private abbrev e8883 : Expr := (Expr.app e554 e683)
private abbrev e8884 : Expr := (Expr.app e551 e683)
private abbrev e8885 : Expr := (Expr.app e8884 e683)
private abbrev e8858 : Expr := (Expr.app e8852 e8857)
private abbrev e8861 : Expr := (Expr.fvar 3 e8832)
private abbrev e8886 : Expr := (Expr.fvar 4 e1)
private abbrev e8888 : Expr := (Expr.app e37 e8886)
private abbrev e8889 : Expr := (Expr.app e8828 e8888)
private abbrev e8887 : Expr := (Expr.app e8861 e8886)
private abbrev e8862 : Expr := (Expr.app e8861 e5)
private abbrev e8863 : Expr := (Expr.lam e1 e8862)
private abbrev e8890 : Expr := (Expr.app e8844 e4974)
private abbrev e8864 : Expr := (Expr.app e8858 e8863)
private abbrev e8891 : Expr := (Expr.pi e8832 e8873)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e1290 : Expr := (Expr.lam e1 e771)
private abbrev e8859 : Expr := (Expr.app e8858 e1290)
private abbrev e8860 : Expr := (Expr.lam e8832 e8859)
private abbrev e8892 : Expr := (Expr.pi e8830 e8891)
private abbrev e1288 : Expr := (Expr.app e7 e995)
private abbrev e8853 : Expr := (Expr.app e8852 e1288)
private abbrev e8854 : Expr := (Expr.app e8853 e1290)
private abbrev e8855 : Expr := (Expr.lam e8832 e8854)
private abbrev e8856 : Expr := (Expr.lam e8830 e8855)
private abbrev e8893 : Expr := (Expr.pi e8832 e8869)
private abbrev e8894 : Expr := (Expr.pi e8830 e8893)
private abbrev e8895 : Expr := (Expr.pi e1 e8894)
private abbrev e8846 : Expr := (Expr.app e8845 e8)
private abbrev e8847 : Expr := (Expr.app e8846 e1288)
private abbrev e8848 : Expr := (Expr.app e8847 e1290)
private abbrev e8849 : Expr := (Expr.lam e8832 e8848)
private abbrev e8850 : Expr := (Expr.lam e8830 e8849)
private abbrev e8851 : Expr := (Expr.lam e1 e8850)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e1285 : Expr := (Expr.lam e1 e466)
private abbrev e8896 : Expr := (Expr.app e1285 e8)
private abbrev e8897 : Expr := (Expr.pi e458 e8896)
private abbrev e8898 : Expr := (Expr.pi e1280 e8897)
private abbrev e8899 : Expr := (Expr.pi e1 e8898)
private abbrev e8900 : Expr := (Expr.pi e28 e8899)
private abbrev e1286 : Expr := (Expr.app e1284 e1285)
private abbrev e1287 : Expr := (Expr.app e1286 e8)
private abbrev e1289 : Expr := (Expr.app e1287 e1288)
private abbrev e1291 : Expr := (Expr.app e1289 e1290)
private abbrev e1292 : Expr := (Expr.lam e458 e1291)
private abbrev e1293 : Expr := (Expr.lam e1280 e1292)
private abbrev e1294 : Expr := (Expr.lam e1 e1293)
private abbrev e1295 : Expr := (Expr.lam e28 e1294)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c11 : G.1.constType 22 0 e0 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c61 : G.1.constType 23 0 e130 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  plain29 : G.1.natOpClass 1 = 0
  elim29 : G.1.eliminator 1 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  ofnat : NatWitnessOfNat.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h747 (s : Reads G) : Core.Check G.1 G.2 e130 e0 :=
  baseFull (.check_const 22 0 0 [] e0 e0 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7096 (s : Reads G) : Core.Check G.1 G.2 e995 e130 :=
  baseFull (.check_const 23 0 0 [] e130 e130 rfl s.c61 (by lv) ⟨by decide, by decide⟩)

private theorem h9830 (s : Reads G) : Core.Check G.1 G.2 e28 e0 :=
  baseFull (.check_pi e1 e9 e9 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) (h1 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9855 (s : Reads G) : Core.Check G.1 G.2 e8828 e28 :=
  baseFull (.check_fvar 0 e28 ⟨by decide, by decide⟩)

private theorem h9857 (s : Reads G) : Core.Check G.1 G.2 e8829 e9 :=
  baseFull (.check_app e8828 e686 e28 e1 e9 e1 e9 (h9855 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9858 (s : Reads G) : Core.Check G.1 G.2 e8830 e9 :=
  baseFull (.check_pi e130 e8829 e8829 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5242] rfl e8829 0 (by decide)) (h747 s) (.inl rfl) (h9857 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9862 (s : Reads G) : Core.Check G.1 G.2 e8841 e9 :=
  baseFull (.check_app e8828 e4974 e28 e1 e9 e1 e9 (h9855 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9863 (s : Reads G) : Core.Check G.1 G.2 e8832 e9 :=
  baseFull (.check_pi e1 e8831 e8841 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e8831 0 (by decide)) (h1 s) (.inl rfl) (h9862 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9865 (s : Reads G) : Core.Check G.1 G.2 e8837 e9 :=
  baseFull (.check_app e8828 e4972 e28 e1 e9 e1 e9 (h9855 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9866 (s : Reads G) : Core.Check G.1 G.2 e8838 e9 :=
  baseFull (.check_pi e8832 e8837 e8837 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8842] rfl e8837 0 (by decide)) (h9863 s) (.inl rfl) (h9865 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9867 (s : Reads G) : Core.Check G.1 G.2 e8839 e9 :=
  baseFull (.check_pi e8830 e8838 e8838 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8840] rfl e8838 0 (by decide)) (h9858 s) (.inl rfl) (h9866 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9868 (s : Reads G) : Core.Check G.1 G.2 e8836 e9 :=
  baseFull (.check_pi e1 e8835 e8839 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e8835 0 (by decide)) (h1 s) (.inl rfl) (h9867 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9869 (s : Reads G) : Core.Check G.1 G.2 e1283 e9 :=
  baseFull (.check_pi e28 e1282 e8836 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e8828] rfl e1282 0 (by decide)) (h9830 s) (.inl rfl) (h9868 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h9913 (s : Reads G) : Core.Check G.1 G.2 e1284 e8865 :=
  baseFull (.check_const 11 1 0 [Level.zero] e462 e8865 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h9916 (s : Reads G) : Core.Check G.1 G.2 e8844 e28 :=
  baseFull (.check_lam e1 e8843 e8837 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e8843 0 (by decide)) (h1 s) (.inl rfl) (h9865 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9932 (s : Reads G) : Core.Check G.1 G.2 e8845 e8872 :=
  baseFull (.check_app e1284 e8844 e8865 e28 e461 e28 e8872 (h9913 s) (.inl rfl) (h9916 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8844] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9939 (s : Reads G) : Core.Check G.1 G.2 e8852 e8875 :=
  baseFull (.check_app e8845 e4972 e8872 e1 e8871 e1 e8875 (h9932 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e8871 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9940 (s : Reads G) : Core.Check G.1 G.2 e8840 e8830 :=
  baseFull (.check_fvar 2 e8830 ⟨by decide, by decide⟩)

private theorem h9942 (s : Reads G) : Core.Check G.1 G.2 e8857 e8829 :=
  baseFull (.check_app e8840 e995 e8830 e130 e8829 e130 e8829 (h9940 s) (.inl rfl) (h7096 s) (fun h => (h rfl).elim) (by exact plugCorrect [e995] rfl e8829 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9945 (s : Reads G) : Core.Red G.1 G.2 e8866 e8876 :=
  baseFull (.red_beta e1 e8843 e339 e8876 (by exact plugCorrect [e339] rfl e8843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e684 e8877 :=
  baseFull (.red_app e538 e5530 e683 (h1383 s) ⟨by decide, by decide⟩)

private theorem h9947 (s : Reads G) : Core.Red G.1 G.2 e686 e8878 :=
  baseFull (.red_app e684 e8877 e685 (h9946 s) ⟨by decide, by decide⟩)

private theorem h9948 (s : Reads G) : Core.Red G.1 G.2 e8877 e8879 :=
  baseFull (.red_app e5530 e5534 e683 (h1389 s) ⟨by decide, by decide⟩)

private theorem h9951 (s : Reads G) : Core.Red G.1 G.2 e8879 e8880 :=
  baseFull (.red_beta e1 e5533 e683 e8880 (by exact plugCorrect [e683] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9952 (s : Reads G) : Core.Red G.1 G.2 e8877 e8880 :=
  baseFull (.red_trans e8877 e8879 e8880 (h9948 s) (h9951 s) ⟨by decide, by decide⟩)

private theorem h9953 (s : Reads G) : Core.Red G.1 G.2 e8878 e8881 :=
  baseFull (.red_app e8877 e8880 e685 (h9952 s) ⟨by decide, by decide⟩)

private theorem h9957 (s : Reads G) : Core.Red G.1 G.2 e8881 e8882 :=
  baseFull (.red_beta e6030 e533 e685 e8882 (by exact plugCorrect [e685] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9958 (s : Reads G) : Core.Red G.1 G.2 e8878 e8882 :=
  baseFull (.red_trans e8878 e8881 e8882 (h9953 s) (h9957 s) ⟨by decide, by decide⟩)

private theorem h9959 (s : Reads G) : Core.Red G.1 G.2 e685 e8883 :=
  baseFull (.red_app e555 e554 e683 (h1401 s) ⟨by decide, by decide⟩)

private theorem h9963 (s : Reads G) : Core.Red G.1 G.2 e8883 e8885 :=
  baseFull (.red_beta e1 e553 e683 e8885 (by exact plugCorrect [e683] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9964 (s : Reads G) : Core.Red G.1 G.2 e685 e8885 :=
  baseFull (.red_trans e685 e8883 e8885 (h9959 s) (h9963 s) ⟨by decide, by decide⟩)

private theorem h9968 (s : Reads G) : Core.Red G.1 G.2 e8882 e683 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e685 e8885 e683 (.inr (h9964 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e683,e683],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e683,e683],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h9970 (s : Reads G) : Core.DefEq G.1 G.2 e683 e339 true :=
  baseFull (.defeq_red e683 e339 e339 true true false (h1948 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 1 [] []) s.elim29 s.plain29) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9971 (s : Reads G) : Core.DefEq G.1 G.2 e8882 e339 true :=
  baseFull (.defeq_red e8882 e683 e339 true true true (h9968 s) (fun _ => h9970 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9972 (s : Reads G) : Core.DefEq G.1 G.2 e8878 e339 true :=
  baseFull (.defeq_red e8878 e8882 e339 true true true (h9958 s) (fun _ => h9971 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9973 (s : Reads G) : Core.DefEq G.1 G.2 e686 e339 true :=
  baseFull (.defeq_red e686 e8878 e339 true true true (h9947 s) (fun _ => h9972 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9974 (s : Reads G) : Core.DefEq G.1 G.2 e339 e686 true :=
  baseFull (.defeq_symm e339 e686 true true (h9973 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9980 (s : Reads G) : Core.DefEq G.1 G.2 e8876 e8829 true :=
  baseFull (.defeq_app e8828 e339 e8828 e686 true true (fun h => (h rfl).elim) (fun _ => h9974 s) (.shape_other _ e8828 [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e8828 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e8828 [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e8828 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9981 (s : Reads G) : Core.DefEq G.1 G.2 e8866 e8829 true :=
  baseFull (.defeq_red e8866 e8876 e8829 true true true (h9945 s) (fun _ => h9980 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9982 (s : Reads G) : Core.DefEq G.1 G.2 e8829 e8866 true :=
  baseFull (.defeq_symm e8829 e8866 true true (h9981 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9984 (s : Reads G) : Core.Check G.1 G.2 e8858 e8874 :=
  baseFull (.check_app e8852 e8857 e8875 e8866 e8874 e8829 e8874 (h9939 s) (.inl rfl) (h9942 s) (fun _ => h9982 s) (by exact plugCorrect [e8857] rfl e8874 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9989 (s : Reads G) : Core.Check G.1 G.2 e8861 e8832 :=
  baseFull (.check_fvar 3 e8832 ⟨by decide, by decide⟩)

private theorem h9990 (s : Reads G) : Core.Check G.1 G.2 e8886 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h9995 (s : Reads G) : Core.Check G.1 G.2 e8887 e8889 :=
  baseFull (.check_app e8861 e8886 e8832 e1 e8831 e1 e8889 (h9989 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e8831 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10001 (s : Reads G) : Core.Check G.1 G.2 e8863 e8832 :=
  baseFull (.check_lam e1 e8862 e8887 e8889 e8831 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8886] rfl e8862 0 (by decide)) (h1 s) (.inl rfl) (h9995 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10006 (s : Reads G) : Core.Red G.1 G.2 e8890 e8841 :=
  baseFull (.red_beta e1 e8843 e4974 e8841 (by exact plugCorrect [e4974] rfl e8843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10009 (s : Reads G) : Core.DefEq G.1 G.2 e8890 e8841 true :=
  baseFull (.defeq_red e8890 e8841 e8841 true true false (h10006 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8828 [e4974] (Spine.spine_app _ e4974 _ [] (Spine.spine_head e8828 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10010 (s : Reads G) : Core.DefEq G.1 G.2 e8841 e8890 true :=
  baseFull (.defeq_symm e8841 e8890 true true (h10009 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10011 (s : Reads G) : Core.DefEq G.1 G.2 e8832 e8868 true :=
  baseFull (.defeq_pi e1 e1 e8831 e8867 e8841 e8890 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e8831 0 (by decide)) (by exact plugCorrect [e4972] rfl e8867 0 (by decide)) (fun _ => h10010 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10013 (s : Reads G) : Core.Check G.1 G.2 e8864 e8873 :=
  baseFull (.check_app e8858 e8863 e8874 e8868 e8873 e8832 e8873 (h9984 s) (.inl rfl) (h10001 s) (fun _ => h10011 s) (by exact plugCorrect [e8863] rfl e8873 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10015 (s : Reads G) : Core.Check G.1 G.2 e8860 e8891 :=
  baseFull (.check_lam e8832 e8859 e8864 e8873 e8873 e9 3 Level.zero (by decide) (by exact plugCorrect [e8861] rfl e8859 0 (by decide)) (h9863 s) (.inl rfl) (h10013 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10017 (s : Reads G) : Core.Check G.1 G.2 e8856 e8892 :=
  baseFull (.check_lam e8830 e8855 e8860 e8891 e8891 e9 2 Level.zero (by decide) (by exact plugCorrect [e8840] rfl e8855 0 (by decide)) (h9858 s) (.inl rfl) (h10015 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10024 (s : Reads G) : Core.Check G.1 G.2 e8851 e8895 :=
  baseFull (.check_lam e1 e8850 e8856 e8892 e8894 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e8850 0 (by decide)) (h1 s) (.inl rfl) (h10017 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10046 (s : Reads G) : Core.Check G.1 G.2 e1295 e8900 :=
  baseFull (.check_lam e28 e1294 e8851 e8895 e8899 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8828] rfl e1294 0 (by decide)) (h9830 s) (.inl rfl) (h10024 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10055 (s : Reads G) : Core.Red G.1 G.2 e8873 e8837 :=
  baseFull (.red_beta e1 e8843 e4972 e8837 (by exact plugCorrect [e4972] rfl e8843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10058 (s : Reads G) : Core.DefEq G.1 G.2 e8873 e8837 true :=
  baseFull (.defeq_red e8873 e8837 e8837 true true false (h10055 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8828 [e4972] (Spine.spine_app _ e4972 _ [] (Spine.spine_head e8828 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10059 (s : Reads G) : Core.DefEq G.1 G.2 e8891 e8838 true :=
  baseFull (.defeq_pi e8832 e8832 e8873 e8837 e8873 e8837 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8842] rfl e8873 0 (by decide)) (by exact plugCorrect [e8842] rfl e8837 0 (by decide)) (fun _ => h10058 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10060 (s : Reads G) : Core.DefEq G.1 G.2 e8892 e8839 true :=
  baseFull (.defeq_pi e8830 e8830 e8891 e8838 e8891 e8838 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8840] rfl e8891 0 (by decide)) (by exact plugCorrect [e8840] rfl e8838 0 (by decide)) (fun _ => h10059 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10061 (s : Reads G) : Core.DefEq G.1 G.2 e8895 e8836 true :=
  baseFull (.defeq_pi e1 e1 e8894 e8835 e8892 e8839 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e8894 0 (by decide)) (by exact plugCorrect [e4972] rfl e8835 0 (by decide)) (fun _ => h10060 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10062 (s : Reads G) : Core.DefEq G.1 G.2 e8900 e1283 true :=
  baseFull (.defeq_pi e28 e28 e8899 e1282 e8895 e8836 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8828] rfl e8899 0 (by decide)) (by exact plugCorrect [e8828] rfl e1282 0 (by decide)) (fun _ => h10061 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1283
def declValue : Expr := e1295
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "ble_self_eq_true") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h9869 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h10046 s,.inr (relax (h10062 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 22 => (ConLeche.Name.str .anonymous "Unit")
  | 23 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Unit") "unit")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 973).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 973)) := by decide

end VLean.TermAdmission.NatProof_privateInitPrelude0NatBle_self_eq_trueMatch_1_1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatBle_self_eq_true_f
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
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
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
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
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
private abbrev e40 : Expr := (Expr.app e37 e7)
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
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e130 : Expr := (Expr.const 22 [])
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e1279 : Expr := (Expr.app e8 e686)
private abbrev e1280 : Expr := (Expr.pi e130 e1279)
private abbrev e1281 : Expr := (Expr.pi e1280 e459)
private abbrev e1282 : Expr := (Expr.pi e1 e1281)
private abbrev e1283 : Expr := (Expr.pi e28 e1282)
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1244 : Expr := (Expr.app e999 e7)
private abbrev e1245 : Expr := (Expr.app e1244 e5)
private abbrev e1246 : Expr := (Expr.app e1245 e5)
private abbrev e1247 : Expr := (Expr.pi e5 e1246)
private abbrev e1248 : Expr := (Expr.pi e256 e1247)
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
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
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
private abbrev e636 : Expr := (Expr.const 17 [])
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
private abbrev e147 : Expr := (Expr.bvar 7)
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
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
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
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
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
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e578 : Expr := (Expr.app e576 e577)
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e687 : Expr := (Expr.app e660 e686)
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
private abbrev e6117 : Expr := (Expr.app e6079 e339)
private abbrev e6118 : Expr := (Expr.app e6079 e5)
private abbrev e6119 : Expr := (Expr.app e6079 e40)
private abbrev e6120 : Expr := (Expr.pi e6118 e6119)
private abbrev e6121 : Expr := (Expr.pi e1 e6120)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e6122 : Expr := (Expr.app e6080 e8)
private abbrev e6123 : Expr := (Expr.app e6122 e7)
private abbrev e6124 : Expr := (Expr.app e6123 e5)
private abbrev e6125 : Expr := (Expr.app e771 e6124)
private abbrev e6126 : Expr := (Expr.lam e1 e6125)
private abbrev e6127 : Expr := (Expr.lam e6121 e6126)
private abbrev e6128 : Expr := (Expr.lam e6117 e6127)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e6103 : Expr := (Expr.pi e1 e5303)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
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
private abbrev e6129 : Expr := (Expr.app e6128 e5460)
private abbrev e6114 : Expr := (Expr.app e6113 e5460)
private abbrev e6130 : Expr := (Expr.app e6081 e7)
private abbrev e6131 : Expr := (Expr.app e6130 e5)
private abbrev e6132 : Expr := (Expr.app e771 e6131)
private abbrev e6133 : Expr := (Expr.lam e1 e6132)
private abbrev e6134 : Expr := (Expr.lam e6121 e6133)
private abbrev e6165 : Expr := (Expr.app e582 e4967)
private abbrev e6166 : Expr := (Expr.app e6165 e655)
private abbrev e6167 : Expr := (Expr.app e6166 e5)
private abbrev e6168 : Expr := (Expr.lam e1 e6167)
private abbrev e6163 : Expr := (Expr.app e659 e4967)
private abbrev e6171 : Expr := (Expr.app e5427 e581)
private abbrev e6172 : Expr := (Expr.app e6171 e4967)
private abbrev e6173 : Expr := (Expr.app e6172 e655)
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
private abbrev e6285 : Expr := (Expr.app e654 e4967)
private abbrev e6286 : Expr := (Expr.app e6285 e6266)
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
private abbrev e6467 : Expr := (Expr.app e631 e4967)
private abbrev e6468 : Expr := (Expr.app e6467 e5)
private abbrev e6469 : Expr := (Expr.lam e1 e6468)
private abbrev e6479 : Expr := (Expr.app e5698 e6469)
private abbrev e6470 : Expr := (Expr.app e1971 e6469)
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
private abbrev e6512 : Expr := (Expr.app e5559 e6469)
private abbrev e6472 : Expr := (Expr.app e643 e4964)
private abbrev e6526 : Expr := (Expr.app e6525 e6472)
private abbrev e6513 : Expr := (Expr.app e6512 e6472)
private abbrev e6502 : Expr := (Expr.app e6487 e6472)
private abbrev e6527 : Expr := (Expr.app e6502 e7)
private abbrev e6528 : Expr := (Expr.app e6527 e5)
private abbrev e6529 : Expr := (Expr.app e771 e6528)
private abbrev e6530 : Expr := (Expr.lam e1 e6529)
private abbrev e6531 : Expr := (Expr.lam e6518 e6530)
private abbrev e6474 : Expr := (Expr.app e649 e4964)
private abbrev e6475 : Expr := (Expr.app e6474 e5)
private abbrev e6476 : Expr := (Expr.lam e1 e6475)
private abbrev e6507 : Expr := (Expr.app e6476 e7)
private abbrev e6508 : Expr := (Expr.lam e6489 e6507)
private abbrev e6509 : Expr := (Expr.lam e1 e6508)
private abbrev e6532 : Expr := (Expr.app e6531 e6509)
private abbrev e6514 : Expr := (Expr.app e6513 e6509)
private abbrev e6533 : Expr := (Expr.app e6509 e5)
private abbrev e6510 : Expr := (Expr.app e6502 e6509)
private abbrev e6534 : Expr := (Expr.app e6510 e5)
private abbrev e6535 : Expr := (Expr.app e6533 e6534)
private abbrev e6536 : Expr := (Expr.lam e1 e6535)
private abbrev e6546 : Expr := (Expr.lam e6288 e646)
private abbrev e6547 : Expr := (Expr.lam e1 e6546)
private abbrev e6555 : Expr := (Expr.app e582 e4964)
private abbrev e6556 : Expr := (Expr.app e6555 e655)
private abbrev e6557 : Expr := (Expr.app e6556 e5)
private abbrev e6558 : Expr := (Expr.lam e1 e6557)
private abbrev e6553 : Expr := (Expr.app e659 e4964)
private abbrev e6561 : Expr := (Expr.app e6171 e4964)
private abbrev e6562 : Expr := (Expr.app e6561 e655)
private abbrev e6564 : Expr := (Expr.app e6183 e4964)
private abbrev e6565 : Expr := (Expr.app e6178 e4964)
private abbrev e6566 : Expr := (Expr.app e6565 e5)
private abbrev e6567 : Expr := (Expr.proj 7 0 e6566)
private abbrev e6568 : Expr := (Expr.lam e6177 e6567)
private abbrev e6569 : Expr := (Expr.app e6568 e655)
private abbrev e6570 : Expr := (Expr.app e6565 e655)
private abbrev e6571 : Expr := (Expr.proj 7 0 e6570)
private abbrev e6573 : Expr := (Expr.app e6193 e4964)
private abbrev e6574 : Expr := (Expr.app e6573 e655)
private abbrev e6575 : Expr := (Expr.app e6219 e4964)
private abbrev e6576 : Expr := (Expr.app e6216 e4964)
private abbrev e6577 : Expr := (Expr.lam e6177 e6576)
private abbrev e6578 : Expr := (Expr.app e6577 e655)
private abbrev e6551 : Expr := (Expr.proj 7 0 e6266)
private abbrev e8877 : Expr := (Expr.app e5530 e683)
private abbrev e8878 : Expr := (Expr.app e8877 e685)
private abbrev e8879 : Expr := (Expr.app e5534 e683)
private abbrev e8880 : Expr := (Expr.lam e6030 e533)
private abbrev e8881 : Expr := (Expr.app e8880 e685)
private abbrev e8882 : Expr := (Expr.proj 28 0 e685)
private abbrev e8883 : Expr := (Expr.app e554 e683)
private abbrev e8884 : Expr := (Expr.app e551 e683)
private abbrev e8885 : Expr := (Expr.app e8884 e683)
private abbrev e8902 : Expr := (Expr.app e5937 e4964)
private abbrev e8903 : Expr := (Expr.app e578 e8902)
private abbrev e8904 : Expr := (Expr.app e8903 e636)
private abbrev e1296 : Expr := (Expr.app e660 e5)
private abbrev e1297 : Expr := (Expr.app e1296 e5)
private abbrev e1298 : Expr := (Expr.app e578 e1297)
private abbrev e1299 : Expr := (Expr.app e1298 e636)
private abbrev e1300 : Expr := (Expr.lam e1 e1299)
private abbrev e1301 : Expr := (Expr.app e574 e1300)
private abbrev e8901 : Expr := (Expr.app e1301 e4964)
private abbrev e8905 : Expr := (Expr.pi e8901 e8904)
private abbrev e8906 : Expr := (Expr.fvar 1 e8901)
private abbrev e1302 : Expr := (Expr.app e1301 e5)
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e1303 : Expr := (Expr.app e661 e7)
private abbrev e1304 : Expr := (Expr.app e578 e1303)
private abbrev e1305 : Expr := (Expr.app e1304 e636)
private abbrev e1306 : Expr := (Expr.pi e1302 e1305)
private abbrev e1307 : Expr := (Expr.pi e1 e1306)
private abbrev e1308 : Expr := (Expr.const 973 [])
private abbrev e1309 : Expr := (Expr.lam e1 e1306)
private abbrev e8913 : Expr := (Expr.app e1309 e686)
private abbrev e8914 : Expr := (Expr.pi e130 e8913)
private abbrev e8915 : Expr := (Expr.app e1309 e445)
private abbrev e8916 : Expr := (Expr.pi e1 e8915)
private abbrev e8917 : Expr := (Expr.app e1309 e8)
private abbrev e8918 : Expr := (Expr.pi e8916 e8917)
private abbrev e8919 : Expr := (Expr.pi e8914 e8918)
private abbrev e8920 : Expr := (Expr.pi e1 e8919)
private abbrev e1310 : Expr := (Expr.app e1308 e1309)
private abbrev e8921 : Expr := (Expr.app e1309 e4964)
private abbrev e8922 : Expr := (Expr.pi e8916 e8921)
private abbrev e8923 : Expr := (Expr.pi e8914 e8922)
private abbrev e8907 : Expr := (Expr.app e1310 e4964)
private abbrev e1312 : Expr := (Expr.app e1301 e686)
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1313 : Expr := (Expr.const 397 [(Level.succ Level.zero)])
private abbrev e1809 : Expr := (Expr.app e578 e5)
private abbrev e8926 : Expr := (Expr.app e1809 e5)
private abbrev e8927 : Expr := (Expr.pi e577 e8926)
private abbrev e1314 : Expr := (Expr.app e1313 e577)
private abbrev e1315 : Expr := (Expr.app e687 e686)
private abbrev e8928 : Expr := (Expr.app e578 e1315)
private abbrev e8929 : Expr := (Expr.app e8928 e1315)
private abbrev e1316 : Expr := (Expr.app e1314 e1315)
private abbrev e8930 : Expr := (Expr.pi e1312 e8929)
private abbrev e1317 : Expr := (Expr.lam e1312 e1316)
private abbrev e8925 : Expr := (Expr.fvar 0 e1312)
private abbrev e8931 : Expr := (Expr.pi e130 e8930)
private abbrev e1318 : Expr := (Expr.lam e130 e1317)
private abbrev e8924 : Expr := (Expr.fvar 0 e130)
private abbrev e8932 : Expr := (Expr.app e8928 e636)
private abbrev e8933 : Expr := (Expr.pi e1312 e8932)
private abbrev e8908 : Expr := (Expr.app e8907 e1318)
private abbrev e8934 : Expr := (Expr.app e1301 e4967)
private abbrev e8936 : Expr := (Expr.fvar 1 e8934)
private abbrev e8938 : Expr := (Expr.app e6090 e1300)
private abbrev e8939 : Expr := (Expr.app e8938 e4967)
private abbrev e8940 : Expr := (Expr.app e1300 e7)
private abbrev e8941 : Expr := (Expr.app e6082 e8940)
private abbrev e8942 : Expr := (Expr.app e8941 e5)
private abbrev e8943 : Expr := (Expr.lam e0 e8942)
private abbrev e8944 : Expr := (Expr.lam e1 e8943)
private abbrev e8945 : Expr := (Expr.app e6081 e8944)
private abbrev e8946 : Expr := (Expr.app e8945 e5)
private abbrev e8947 : Expr := (Expr.lam e1 e8946)
private abbrev e8948 : Expr := (Expr.app e8947 e4967)
private abbrev e8949 : Expr := (Expr.app e8945 e4967)
private abbrev e8950 : Expr := (Expr.app e6114 e8944)
private abbrev e8951 : Expr := (Expr.app e8950 e4964)
private abbrev e8952 : Expr := (Expr.app e6134 e8944)
private abbrev e8953 : Expr := (Expr.app e8944 e5)
private abbrev e8954 : Expr := (Expr.app e8953 e8946)
private abbrev e8955 : Expr := (Expr.lam e1 e8954)
private abbrev e8956 : Expr := (Expr.app e8955 e4964)
private abbrev e8957 : Expr := (Expr.app e8944 e4964)
private abbrev e8958 : Expr := (Expr.app e8945 e4964)
private abbrev e8959 : Expr := (Expr.app e8957 e8958)
private abbrev e8960 : Expr := (Expr.app e1300 e4964)
private abbrev e8961 : Expr := (Expr.app e6082 e8960)
private abbrev e8962 : Expr := (Expr.app e8961 e5)
private abbrev e8963 : Expr := (Expr.lam e0 e8962)
private abbrev e8964 : Expr := (Expr.app e8963 e8958)
private abbrev e8965 : Expr := (Expr.app e8961 e8958)
private abbrev e8937 : Expr := (Expr.proj 7 0 e8936)
private abbrev e8972 : Expr := (Expr.pi e8934 e8960)
private abbrev e8935 : Expr := (Expr.lam e8934 e503)
private abbrev e1320 : Expr := (Expr.app e1301 e445)
private abbrev e8973 : Expr := (Expr.pi e1320 e8940)
private abbrev e8974 : Expr := (Expr.pi e1 e8973)
private abbrev e1321 : Expr := (Expr.lam e1320 e503)
private abbrev e1322 : Expr := (Expr.lam e1 e1321)
private abbrev e6050 : Expr := (Expr.app e660 e4967)
private abbrev e8976 : Expr := (Expr.app e6050 e4967)
private abbrev e8977 : Expr := (Expr.app e578 e8976)
private abbrev e8978 : Expr := (Expr.app e8977 e636)
private abbrev e8979 : Expr := (Expr.pi e8934 e8978)
private abbrev e8975 : Expr := (Expr.app e1309 e4967)
private abbrev e8981 : Expr := (Expr.app e6558 e4964)
private abbrev e8980 : Expr := (Expr.app e6553 e4964)
private abbrev e8982 : Expr := (Expr.app e6556 e4964)
private abbrev e8983 : Expr := (Expr.app e6562 e4964)
private abbrev e8984 : Expr := (Expr.app e6571 e4964)
private abbrev e8986 : Expr := (Expr.app e6168 e4967)
private abbrev e8985 : Expr := (Expr.app e6163 e4967)
private abbrev e8987 : Expr := (Expr.app e6166 e4967)
private abbrev e8988 : Expr := (Expr.app e6173 e4967)
private abbrev e8989 : Expr := (Expr.app e6191 e4967)
private abbrev e8990 : Expr := (Expr.app e6281 e4967)
private abbrev e8991 : Expr := (Expr.app e6286 e4967)
private abbrev e8992 : Expr := (Expr.app e6299 e4967)
private abbrev e8993 : Expr := (Expr.app e6289 e4967)
private abbrev e8994 : Expr := (Expr.app e8993 e638)
private abbrev e8995 : Expr := (Expr.app e8994 e643)
private abbrev e8996 : Expr := (Expr.app e8995 e649)
private abbrev e8997 : Expr := (Expr.app e8996 e6266)
private abbrev e8998 : Expr := (Expr.app e6322 e4967)
private abbrev e8999 : Expr := (Expr.app e8998 e638)
private abbrev e9000 : Expr := (Expr.app e8999 e643)
private abbrev e9001 : Expr := (Expr.app e9000 e649)
private abbrev e9002 : Expr := (Expr.app e9001 e6266)
private abbrev e9003 : Expr := (Expr.app e6364 e4967)
private abbrev e9004 : Expr := (Expr.app e6338 e4967)
private abbrev e9005 : Expr := (Expr.lam e1 e9004)
private abbrev e9006 : Expr := (Expr.app e1971 e9005)
private abbrev e9007 : Expr := (Expr.app e9006 e4967)
private abbrev e9008 : Expr := (Expr.app e8 e4967)
private abbrev e9009 : Expr := (Expr.app e9007 e9008)
private abbrev e9010 : Expr := (Expr.app e6346 e4967)
private abbrev e9011 : Expr := (Expr.app e9010 e341)
private abbrev e9012 : Expr := (Expr.app e9011 e617)
private abbrev e9013 : Expr := (Expr.lam e1 e9012)
private abbrev e9014 : Expr := (Expr.app e9009 e9013)
private abbrev e9015 : Expr := (Expr.lam e6337 e9014)
private abbrev e9016 : Expr := (Expr.lam e6333 e9015)
private abbrev e9017 : Expr := (Expr.lam e6330 e9016)
private abbrev e9018 : Expr := (Expr.app e9017 e638)
private abbrev e9019 : Expr := (Expr.app e638 e4967)
private abbrev e9020 : Expr := (Expr.app e9007 e9019)
private abbrev e9021 : Expr := (Expr.app e9020 e9013)
private abbrev e9022 : Expr := (Expr.lam e6337 e9021)
private abbrev e9023 : Expr := (Expr.lam e6333 e9022)
private abbrev e9024 : Expr := (Expr.app e9023 e643)
private abbrev e6387 : Expr := (Expr.app e643 e5)
private abbrev e9025 : Expr := (Expr.app e9010 e6387)
private abbrev e9026 : Expr := (Expr.app e9025 e617)
private abbrev e9027 : Expr := (Expr.lam e1 e9026)
private abbrev e9028 : Expr := (Expr.app e9020 e9027)
private abbrev e9029 : Expr := (Expr.lam e6337 e9028)
private abbrev e9030 : Expr := (Expr.app e9029 e649)
private abbrev e6394 : Expr := (Expr.app e649 e7)
private abbrev e6395 : Expr := (Expr.app e6394 e5)
private abbrev e6396 : Expr := (Expr.lam e1 e6395)
private abbrev e9031 : Expr := (Expr.app e9025 e6396)
private abbrev e9032 : Expr := (Expr.lam e1 e9031)
private abbrev e9033 : Expr := (Expr.app e9020 e9032)
private abbrev e9034 : Expr := (Expr.app e9033 e6266)
private abbrev e9035 : Expr := (Expr.app e5698 e9005)
private abbrev e9036 : Expr := (Expr.app e9035 e4967)
private abbrev e9037 : Expr := (Expr.app e9036 e9019)
private abbrev e9038 : Expr := (Expr.app e9037 e9032)
private abbrev e9039 : Expr := (Expr.app e9038 e6266)
private abbrev e9040 : Expr := (Expr.app e9005 e339)
private abbrev e9041 : Expr := (Expr.app e9005 e445)
private abbrev e9042 : Expr := (Expr.pi e1 e9041)
private abbrev e9043 : Expr := (Expr.app e5450 e9005)
private abbrev e9044 : Expr := (Expr.app e9043 e7)
private abbrev e9045 : Expr := (Expr.app e9005 e5)
private abbrev e9046 : Expr := (Expr.lam e9045 e90)
private abbrev e9047 : Expr := (Expr.lam e1 e9046)
private abbrev e9048 : Expr := (Expr.app e9044 e9047)
private abbrev e9049 : Expr := (Expr.app e9048 e8)
private abbrev e9050 : Expr := (Expr.lam e9042 e9049)
private abbrev e9051 : Expr := (Expr.lam e9040 e9050)
private abbrev e9052 : Expr := (Expr.lam e1 e9051)
private abbrev e9053 : Expr := (Expr.app e9052 e4967)
private abbrev e9054 : Expr := (Expr.app e9048 e4967)
private abbrev e9055 : Expr := (Expr.lam e9042 e9054)
private abbrev e9056 : Expr := (Expr.lam e9040 e9055)
private abbrev e9057 : Expr := (Expr.app e9056 e9019)
private abbrev e9058 : Expr := (Expr.app e9043 e9019)
private abbrev e9059 : Expr := (Expr.app e9058 e9047)
private abbrev e9060 : Expr := (Expr.app e9059 e4967)
private abbrev e9061 : Expr := (Expr.lam e9042 e9060)
private abbrev e9062 : Expr := (Expr.app e9061 e9032)
private abbrev e9063 : Expr := (Expr.app e9032 e7)
private abbrev e9064 : Expr := (Expr.lam e9045 e9063)
private abbrev e9065 : Expr := (Expr.lam e1 e9064)
private abbrev e9066 : Expr := (Expr.app e9058 e9065)
private abbrev e9067 : Expr := (Expr.app e9066 e4967)
private abbrev e9068 : Expr := (Expr.app e5559 e9005)
private abbrev e9069 : Expr := (Expr.app e9068 e9019)
private abbrev e9070 : Expr := (Expr.app e9069 e9065)
private abbrev e9071 : Expr := (Expr.app e9070 e4964)
private abbrev e9072 : Expr := (Expr.app e9005 e40)
private abbrev e9073 : Expr := (Expr.pi e9045 e9072)
private abbrev e9074 : Expr := (Expr.pi e1 e9073)
private abbrev e9075 : Expr := (Expr.app e9043 e8)
private abbrev e9076 : Expr := (Expr.app e9075 e7)
private abbrev e9077 : Expr := (Expr.app e9076 e5)
private abbrev e9078 : Expr := (Expr.app e771 e9077)
private abbrev e9079 : Expr := (Expr.lam e1 e9078)
private abbrev e9080 : Expr := (Expr.lam e9074 e9079)
private abbrev e9081 : Expr := (Expr.lam e9040 e9080)
private abbrev e9082 : Expr := (Expr.app e9081 e9019)
private abbrev e9083 : Expr := (Expr.app e9058 e7)
private abbrev e9084 : Expr := (Expr.app e9083 e5)
private abbrev e9085 : Expr := (Expr.app e771 e9084)
private abbrev e9086 : Expr := (Expr.lam e1 e9085)
private abbrev e9087 : Expr := (Expr.lam e9074 e9086)
private abbrev e9088 : Expr := (Expr.app e9087 e9065)
private abbrev e9089 : Expr := (Expr.app e9065 e5)
private abbrev e9090 : Expr := (Expr.app e9066 e5)
private abbrev e9091 : Expr := (Expr.app e9089 e9090)
private abbrev e9092 : Expr := (Expr.lam e1 e9091)
private abbrev e9093 : Expr := (Expr.app e9092 e4964)
private abbrev e9094 : Expr := (Expr.app e9065 e4964)
private abbrev e9095 : Expr := (Expr.app e9066 e4964)
private abbrev e9096 : Expr := (Expr.app e9094 e9095)
private abbrev e9097 : Expr := (Expr.app e9005 e4964)
private abbrev e9098 : Expr := (Expr.app e9032 e4964)
private abbrev e9099 : Expr := (Expr.lam e9097 e9098)
private abbrev e9100 : Expr := (Expr.app e9099 e9095)
private abbrev e9101 : Expr := (Expr.app e6470 e4967)
private abbrev e9102 : Expr := (Expr.app e9101 e6472)
private abbrev e9103 : Expr := (Expr.app e9102 e6476)
private abbrev e9104 : Expr := (Expr.app e9103 e6266)
private abbrev e9105 : Expr := (Expr.app e6479 e4967)
private abbrev e9106 : Expr := (Expr.app e9105 e6472)
private abbrev e9107 : Expr := (Expr.app e9106 e6476)
private abbrev e9108 : Expr := (Expr.app e9107 e6266)
private abbrev e9109 : Expr := (Expr.app e6496 e4967)
private abbrev e9110 : Expr := (Expr.app e6492 e4967)
private abbrev e9111 : Expr := (Expr.lam e6486 e9110)
private abbrev e9112 : Expr := (Expr.lam e6484 e9111)
private abbrev e9113 : Expr := (Expr.app e9112 e6472)
private abbrev e6503 : Expr := (Expr.app e6502 e6491)
private abbrev e9114 : Expr := (Expr.app e6503 e4967)
private abbrev e9115 : Expr := (Expr.lam e6486 e9114)
private abbrev e9116 : Expr := (Expr.app e9115 e6476)
private abbrev e9117 : Expr := (Expr.app e6510 e4967)
private abbrev e9118 : Expr := (Expr.app e6514 e4964)
private abbrev e9119 : Expr := (Expr.app e6536 e4964)
private abbrev e9120 : Expr := (Expr.app e6509 e4964)
private abbrev e9121 : Expr := (Expr.app e6510 e4964)
private abbrev e9122 : Expr := (Expr.app e9120 e9121)
private abbrev e9123 : Expr := (Expr.app e6469 e4964)
private abbrev e9124 : Expr := (Expr.app e6476 e4964)
private abbrev e9125 : Expr := (Expr.lam e9123 e9124)
private abbrev e9126 : Expr := (Expr.app e9125 e9121)
private abbrev e9127 : Expr := (Expr.app e6474 e4964)
private abbrev e9128 : Expr := (Expr.app e6547 e4964)
private abbrev e9129 : Expr := (Expr.app e503 e4964)
private abbrev e9130 : Expr := (Expr.lam e6288 e9129)
private abbrev e9131 : Expr := (Expr.app e9130 e6266)
private abbrev e9132 : Expr := (Expr.app e6551 e4964)
private abbrev e8909 : Expr := (Expr.app e8908 e1322)
private abbrev e8912 : Expr := (Expr.app e8909 e8906)
private abbrev e8910 : Expr := (Expr.app e8909 e5)
private abbrev e8911 : Expr := (Expr.lam e8901 e8910)
private abbrev e1311 : Expr := (Expr.app e1310 e7)
private abbrev e1319 : Expr := (Expr.app e1311 e1318)
private abbrev e1323 : Expr := (Expr.app e1319 e1322)
private abbrev e1324 : Expr := (Expr.app e1323 e5)
private abbrev e1325 : Expr := (Expr.lam e1302 e1324)
private abbrev e1326 : Expr := (Expr.lam e1 e1325)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c11 : G.1.constType 22 0 e0 0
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
  c66 : G.1.constType 973 0 e1283 0
  c68 : G.1.constType 397 1 e1248 0
  v26 : G.1.constValue 14 e432 0
  v27 : G.1.constValue 10 e368 0
  v32 : G.1.constValue 13 e424 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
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
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  plain46 : G.1.natOpClass 20 = 0
  elim46 : G.1.eliminator 20 = false
  plain47 : G.1.natOpClass 19 = 0
  elim47 : G.1.eliminator 19 = false
  plain48 : G.1.natOpClass 17 = 0
  elim48 : G.1.eliminator 17 = false
  ofnat : NatWitnessOfNat.Slots G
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
  boolTrue : G.1.constType 17 0 BoolWitness.choice 0
  boolAddrTrue : G.1.boolCtorAddress 17 = some true
  elimSucc : G.1.eliminator 2 = false
  notCtor3988 : G.1.kind 13 ≠ .ctorSlot
  notCtor3991 : G.1.kind 3 ≠ .ctorSlot

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h747 (s : Reads G) : Core.Check G.1 G.2 e130 e0 :=
  baseFull (.check_const 22 0 0 [] e0 e0 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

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

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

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

private theorem h2485 (s : Reads G) : Core.Check G.1 G.2 e636 e577 :=
  baseFull (.check_const 17 0 0 [] e577 e577 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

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

private theorem h2850 (s : Reads G) : Core.Red G.1 G.2 e574 e6090 :=
  baseFull (.red_delta 10 1 0 [Level.zero] e368 e338 e6090 rfl s.plain27 s.elim27 s.v27 s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h2913 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4964 true :=
  baseFull (.stuck_fvar e4964 e1 0 [] (by decide) (Spine.spine_head e4964 (fun _ _ h => nomatch h)))

private theorem h2914 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4967 false :=
  baseFull (.stuck_succ 2 e4964 e4964 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h2913 s))

private theorem h2915 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4967 e4964 :=
  baseFull (.nat_safe_stuck e37 e4964 (h2914 s) ⟨by decide, by decide⟩)

private theorem h2944 (s : Reads G) : Core.Red G.1 G.2 e6113 e6128 :=
  baseFull (.red_beta e6103 e6111 e6079 e6128 (by exact plugCorrect [e6079] rfl e6111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2945 (s : Reads G) : Core.Red G.1 G.2 e6114 e6129 :=
  baseFull (.red_app e6113 e6128 e5460 (h2944 s) ⟨by decide, by decide⟩)

private theorem h2960 (s : Reads G) : Core.Red G.1 G.2 e6129 e6134 :=
  baseFull (.red_beta e6117 e6127 e5460 e6134 (by exact plugCorrect [e5460] rfl e6127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2961 (s : Reads G) : Core.Red G.1 G.2 e6114 e6134 :=
  baseFull (.red_trans e6114 e6129 e6134 (h2945 s) (h2960 s) ⟨by decide, by decide⟩)

private theorem h3080 (s : Reads G) : Core.Red G.1 G.2 e6163 e6168 :=
  baseFull (.red_beta e1 e658 e4967 e6168 (by exact plugCorrect [e4967] rfl e658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3086 (s : Reads G) : Core.Red G.1 G.2 e582 e6171 :=
  baseFull (.red_app e433 e5427 e581 (h1203 s) ⟨by decide, by decide⟩)

private theorem h3087 (s : Reads G) : Core.Red G.1 G.2 e6165 e6172 :=
  baseFull (.red_app e582 e6171 e4967 (h3086 s) ⟨by decide, by decide⟩)

private theorem h3088 (s : Reads G) : Core.Red G.1 G.2 e6166 e6173 :=
  baseFull (.red_app e6165 e6172 e655 (h3087 s) ⟨by decide, by decide⟩)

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

private theorem h3341 (s : Reads G) : Core.Red G.1 G.2 e655 e654 :=
  baseFull (.red_delta 20 0 0 [] e654 e587 e654 rfl s.plain46 s.elim46 s.v46 s.c46 (by lv) ⟨by decide, by decide⟩)

private theorem h3342 (s : Reads G) : Core.Red G.1 G.2 e6275 e6285 :=
  baseFull (.red_app e655 e654 e4967 (h3341 s) ⟨by decide, by decide⟩)

private theorem h3343 (s : Reads G) : Core.Red G.1 G.2 e6281 e6286 :=
  baseFull (.red_app e6275 e6285 e6266 (h3342 s) ⟨by decide, by decide⟩)

private theorem h3362 (s : Reads G) : Core.Red G.1 G.2 e6285 e6296 :=
  baseFull (.red_beta e1 e653 e4967 e6296 (by exact plugCorrect [e4967] rfl e653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3363 (s : Reads G) : Core.Red G.1 G.2 e6286 e6297 :=
  baseFull (.red_app e6285 e6296 e6266 (h3362 s) ⟨by decide, by decide⟩)

private theorem h3369 (s : Reads G) : Core.Red G.1 G.2 e6297 e6299 :=
  baseFull (.red_beta e6288 e6295 e6266 e6299 (by exact plugCorrect [e6266] rfl e6295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3370 (s : Reads G) : Core.Red G.1 G.2 e6286 e6299 :=
  baseFull (.red_trans e6286 e6297 e6299 (h3363 s) (h3369 s) ⟨by decide, by decide⟩)

private theorem h3407 (s : Reads G) : Core.Red G.1 G.2 e627 e6320 :=
  baseFull (.red_delta 19 1 0 [(Level.succ Level.zero)] e626 e603 e6320 rfl s.plain47 s.elim47 s.v47 s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h3408 (s : Reads G) : Core.Red G.1 G.2 e632 e6321 :=
  baseFull (.red_app e627 e6320 e631 (h3407 s) ⟨by decide, by decide⟩)

private theorem h3409 (s : Reads G) : Core.Red G.1 G.2 e6289 e6322 :=
  baseFull (.red_app e632 e6321 e4967 (h3408 s) ⟨by decide, by decide⟩)

private theorem h3473 (s : Reads G) : Core.Red G.1 G.2 e6321 e6356 :=
  baseFull (.red_beta e5627 e6319 e631 e6356 (by exact plugCorrect [e631] rfl e6319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3474 (s : Reads G) : Core.Red G.1 G.2 e6322 e6357 :=
  baseFull (.red_app e6321 e6356 e4967 (h3473 s) ⟨by decide, by decide⟩)

private theorem h3489 (s : Reads G) : Core.Red G.1 G.2 e6357 e6364 :=
  baseFull (.red_beta e1 e6355 e4967 e6364 (by exact plugCorrect [e4967] rfl e6355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3490 (s : Reads G) : Core.Red G.1 G.2 e6322 e6364 :=
  baseFull (.red_trans e6322 e6357 e6364 (h3474 s) (h3489 s) ⟨by decide, by decide⟩)

private theorem h3744 (s : Reads G) : Core.Red G.1 G.2 e6470 e6479 :=
  baseFull (.red_app e1971 e5698 e6469 (h1765 s) ⟨by decide, by decide⟩)

private theorem h3776 (s : Reads G) : Core.Red G.1 G.2 e6479 e6496 :=
  baseFull (.red_beta e5415 e5697 e6469 e6496 (by exact plugCorrect [e6469] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h3904 (s : Reads G) : Core.Red G.1 G.2 e6474 e6547 :=
  baseFull (.red_beta e1 e648 e4964 e6547 (by exact plugCorrect [e4964] rfl e648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3935 (s : Reads G) : Core.Red G.1 G.2 e6553 e6558 :=
  baseFull (.red_beta e1 e658 e4964 e6558 (by exact plugCorrect [e4964] rfl e658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3941 (s : Reads G) : Core.Red G.1 G.2 e6555 e6561 :=
  baseFull (.red_app e582 e6171 e4964 (h3086 s) ⟨by decide, by decide⟩)

private theorem h3942 (s : Reads G) : Core.Red G.1 G.2 e6556 e6562 :=
  baseFull (.red_app e6555 e6561 e655 (h3941 s) ⟨by decide, by decide⟩)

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
  baseFull (.defeq_red_ev e6574 e6266 e6266 e6266 e6266 e6266 e6266 e6266 Level.zero true true false false (h3972 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class45, s.class43, s.class7, s.class28, s.class32,positiveLiteral,Expr.fvb]⟩) (fun _ => h3978 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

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

private theorem h3993 (s : Reads G) : Core.Red G.1 G.2 e6570 e6266 :=
  baseFull (.red_trans e6570 e6574 e6266 (h3961 s) (h3972 s) ⟨by decide, by decide⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e684 e8877 :=
  baseFull (.red_app e538 e5530 e683 (h1383 s) ⟨by decide, by decide⟩)

private theorem h9947 (s : Reads G) : Core.Red G.1 G.2 e686 e8878 :=
  baseFull (.red_app e684 e8877 e685 (h9946 s) ⟨by decide, by decide⟩)

private theorem h9948 (s : Reads G) : Core.Red G.1 G.2 e8877 e8879 :=
  baseFull (.red_app e5530 e5534 e683 (h1389 s) ⟨by decide, by decide⟩)

private theorem h9951 (s : Reads G) : Core.Red G.1 G.2 e8879 e8880 :=
  baseFull (.red_beta e1 e5533 e683 e8880 (by exact plugCorrect [e683] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9952 (s : Reads G) : Core.Red G.1 G.2 e8877 e8880 :=
  baseFull (.red_trans e8877 e8879 e8880 (h9948 s) (h9951 s) ⟨by decide, by decide⟩)

private theorem h9953 (s : Reads G) : Core.Red G.1 G.2 e8878 e8881 :=
  baseFull (.red_app e8877 e8880 e685 (h9952 s) ⟨by decide, by decide⟩)

private theorem h9957 (s : Reads G) : Core.Red G.1 G.2 e8881 e8882 :=
  baseFull (.red_beta e6030 e533 e685 e8882 (by exact plugCorrect [e685] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9959 (s : Reads G) : Core.Red G.1 G.2 e685 e8883 :=
  baseFull (.red_app e555 e554 e683 (h1401 s) ⟨by decide, by decide⟩)

private theorem h9963 (s : Reads G) : Core.Red G.1 G.2 e8883 e8885 :=
  baseFull (.red_beta e1 e553 e683 e8885 (by exact plugCorrect [e683] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9964 (s : Reads G) : Core.Red G.1 G.2 e685 e8885 :=
  baseFull (.red_trans e685 e8883 e8885 (h9959 s) (h9963 s) ⟨by decide, by decide⟩)

private theorem h9968 (s : Reads G) : Core.Red G.1 G.2 e8882 e683 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e685 e8885 e683 (.inr (h9964 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e683,e683],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e683,e683],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h10075 (s : Reads G) : Core.Check G.1 G.2 e8902 e577 :=
  baseFull (.check_app e5937 e4964 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10077 (s : Reads G) : Core.Check G.1 G.2 e8903 e1808 :=
  baseFull (.check_app e578 e8902 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h10075 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8902] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10078 (s : Reads G) : Core.Check G.1 G.2 e8904 e9 :=
  baseFull (.check_app e8903 e636 e1808 e577 e9 e577 e9 (h10077 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10079 (s : Reads G) : Core.Check G.1 G.2 e1300 e28 :=
  baseFull (.check_lam e1 e1299 e8904 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) (h1 s) (.inl rfl) (h10078 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10081 (s : Reads G) : Core.Check G.1 G.2 e1301 e5415 :=
  baseFull (.check_app e574 e1300 e5945 e28 e5415 e28 e5415 (h2445 s) (.inl rfl) (h10079 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1300] rfl e5415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10082 (s : Reads G) : Core.Check G.1 G.2 e8901 e0 :=
  baseFull (.check_app e1301 e4964 e5415 e1 e0 e1 e0 (h10081 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10084 (s : Reads G) : Core.Check G.1 G.2 e8905 e9 :=
  baseFull (.check_pi e8901 e8904 e8904 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e8906] rfl e8904 0 (by decide)) (h10082 s) (.inl rfl) (h10078 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10085 (s : Reads G) : Core.Check G.1 G.2 e1307 e9 :=
  baseFull (.check_pi e1 e1306 e8905 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1306 0 (by decide)) (h1 s) (.inl rfl) (h10084 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h10099 (s : Reads G) : Core.Check G.1 G.2 e1308 e1283 :=
  baseFull (.check_const 973 0 0 [] e1283 e1283 rfl s.c66 (by lv) ⟨by decide, by decide⟩)

private theorem h10100 (s : Reads G) : Core.Check G.1 G.2 e1309 e28 :=
  baseFull (.check_lam e1 e1306 e8905 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1306 0 (by decide)) (h1 s) (.inl rfl) (h10084 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10118 (s : Reads G) : Core.Check G.1 G.2 e1310 e8920 :=
  baseFull (.check_app e1308 e1309 e1283 e28 e1282 e28 e8920 (h10099 s) (.inl rfl) (h10100 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1309] rfl e1282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10125 (s : Reads G) : Core.Check G.1 G.2 e8907 e8923 :=
  baseFull (.check_app e1310 e4964 e8920 e1 e8919 e1 e8923 (h10118 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e8919 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10127 (s : Reads G) : Core.Check G.1 G.2 e1312 e0 :=
  baseFull (.check_app e1301 e686 e5415 e1 e0 e1 e0 (h10081 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10129 (s : Reads G) : Core.Check G.1 G.2 e1313 e8810 :=
  baseFull (.check_const 397 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c68 (by lv) ⟨by decide, by decide⟩)

private theorem h10136 (s : Reads G) : Core.Check G.1 G.2 e1314 e8927 :=
  baseFull (.check_app e1313 e577 e8810 e0 e8809 e0 e8927 (h10129 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10138 (s : Reads G) : Core.Check G.1 G.2 e1315 e577 :=
  baseFull (.check_app e687 e686 e579 e1 e577 e1 e577 (h2687 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10144 (s : Reads G) : Core.Check G.1 G.2 e1316 e8929 :=
  baseFull (.check_app e1314 e1315 e8927 e577 e8926 e577 e8929 (h10136 s) (.inl rfl) (h10138 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1315] rfl e8926 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10146 (s : Reads G) : Core.Check G.1 G.2 e1317 e8930 :=
  baseFull (.check_lam e1312 e1316 e1316 e8929 e8929 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8925] rfl e1316 0 (by decide)) (h10127 s) (.inl rfl) (h10144 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10148 (s : Reads G) : Core.Check G.1 G.2 e1318 e8931 :=
  baseFull (.check_lam e130 e1317 e1317 e8930 e8930 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8924] rfl e1317 0 (by decide)) (h747 s) (.inl rfl) (h10146 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10158 (s : Reads G) : Core.Red G.1 G.2 e8913 e8933 :=
  baseFull (.red_beta e1 e1306 e686 e8933 (by exact plugCorrect [e686] rfl e1306 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10161 (s : Reads G) : Core.Red G.1 G.2 e8881 e683 :=
  baseFull (.red_trans e8881 e8882 e683 (h9957 s) (h9968 s) ⟨by decide, by decide⟩)

private theorem h10162 (s : Reads G) : Core.Red G.1 G.2 e8878 e683 :=
  baseFull (.red_trans e8878 e8881 e683 (h9953 s) (h10161 s) ⟨by decide, by decide⟩)

private theorem h10163 (s : Reads G) : Core.Red G.1 G.2 e686 e683 :=
  baseFull (.red_trans e686 e8878 e683 (h9947 s) (h10162 s) ⟨by decide, by decide⟩)

private theorem h10165 (s : Reads G) : Core.Red G.1 G.2 e1315 e636 :=
  baseFull (.red_nat_ble_true 21 0 e580 e686 e686 e683 e683 (⟨[],by decide⟩ : Core.Primitive.Literal) (⟨[],by decide⟩ : Core.Primitive.Literal) s.class45 s.c45 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h10163 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h10163 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 17 0 BoolWitness.choice s.boolAddrTrue s.boolTrue (⟨[],by decide⟩ : Core.Primitive.Literal)  (by unfold Core.Primitive.Sum; exact .nat_add_nil) ⟨by decide, by decide⟩)

private theorem h10168 (s : Reads G) : Core.DefEq G.1 G.2 e1315 e636 true :=
  baseFull (.defeq_red e1315 e636 e636 true true false (h10165 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 17 [] []) s.elim48 s.plain48) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10169 (s : Reads G) : Core.DefEq G.1 G.2 e636 e1315 true :=
  baseFull (.defeq_symm e636 e1315 true true (h10168 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10175 (s : Reads G) : Core.DefEq G.1 G.2 e8932 e8929 true :=
  baseFull (.defeq_app e8928 e636 e8928 e1315 true true (fun h => (h rfl).elim) (fun _ => h10169 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e1315,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e1315,e1315]) s.elim43 s.plain43) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10176 (s : Reads G) : Core.DefEq G.1 G.2 e8933 e8930 true :=
  baseFull (.defeq_pi e1312 e1312 e8932 e8929 e8932 e8929 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8925] rfl e8932 0 (by decide)) (by exact plugCorrect [e8925] rfl e8929 0 (by decide)) (fun _ => h10175 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10177 (s : Reads G) : Core.DefEq G.1 G.2 e8913 e8930 true :=
  baseFull (.defeq_red e8913 e8933 e8930 true true true (h10158 s) (fun _ => h10176 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10178 (s : Reads G) : Core.DefEq G.1 G.2 e8930 e8913 true :=
  baseFull (.defeq_symm e8930 e8913 true true (h10177 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10179 (s : Reads G) : Core.DefEq G.1 G.2 e8931 e8914 true :=
  baseFull (.defeq_pi e130 e130 e8930 e8913 e8930 e8913 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8924] rfl e8930 0 (by decide)) (by exact plugCorrect [e8924] rfl e8913 0 (by decide)) (fun _ => h10178 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10181 (s : Reads G) : Core.Check G.1 G.2 e8908 e8922 :=
  baseFull (.check_app e8907 e1318 e8923 e8914 e8922 e8931 e8922 (h10125 s) (.inl rfl) (h10148 s) (fun _ => h10179 s) (by exact plugCorrect [e1318] rfl e8922 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10187 (s : Reads G) : Core.Check G.1 G.2 e8934 e0 :=
  baseFull (.check_app e1301 e4967 e5415 e1 e0 e1 e0 (h10081 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10191 (s : Reads G) : Core.Check G.1 G.2 e8936 e8934 :=
  baseFull (.check_fvar 1 e8934 ⟨by decide, by decide⟩)

private theorem h10192 (s : Reads G) : Core.Red G.1 G.2 e1301 e8938 :=
  baseFull (.red_app e574 e6090 e1300 (h2850 s) ⟨by decide, by decide⟩)

private theorem h10193 (s : Reads G) : Core.Red G.1 G.2 e8934 e8939 :=
  baseFull (.red_app e1301 e8938 e4967 (h10192 s) ⟨by decide, by decide⟩)

private theorem h10212 (s : Reads G) : Core.Red G.1 G.2 e8938 e8947 :=
  baseFull (.red_beta e28 e6089 e1300 e8947 (by exact plugCorrect [e1300] rfl e6089 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10213 (s : Reads G) : Core.Red G.1 G.2 e8939 e8948 :=
  baseFull (.red_app e8938 e8947 e4967 (h10212 s) ⟨by decide, by decide⟩)

private theorem h10216 (s : Reads G) : Core.Red G.1 G.2 e8948 e8949 :=
  baseFull (.red_beta e1 e8946 e4967 e8949 (by exact plugCorrect [e4967] rfl e8946 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10225 (s : Reads G) : Core.Red G.1 G.2 e8949 e8951 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e6079) (z := e5460) (s := e8944) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h10226 (s : Reads G) : Core.Red G.1 G.2 e8950 e8952 :=
  baseFull (.red_app e6114 e6134 e8944 (h2961 s) ⟨by decide, by decide⟩)

private theorem h10237 (s : Reads G) : Core.Red G.1 G.2 e8952 e8955 :=
  baseFull (.red_beta e6121 e6133 e8944 e8955 (by exact plugCorrect [e8944] rfl e6133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10238 (s : Reads G) : Core.Red G.1 G.2 e8950 e8955 :=
  baseFull (.red_trans e8950 e8952 e8955 (h10226 s) (h10237 s) ⟨by decide, by decide⟩)

private theorem h10239 (s : Reads G) : Core.Red G.1 G.2 e8951 e8956 :=
  baseFull (.red_app e8950 e8955 e4964 (h10238 s) ⟨by decide, by decide⟩)

private theorem h10245 (s : Reads G) : Core.Red G.1 G.2 e8956 e8959 :=
  baseFull (.red_beta e1 e8954 e4964 e8959 (by exact plugCorrect [e4964] rfl e8954 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10251 (s : Reads G) : Core.Red G.1 G.2 e8957 e8963 :=
  baseFull (.red_beta e1 e8943 e4964 e8963 (by exact plugCorrect [e4964] rfl e8943 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10252 (s : Reads G) : Core.Red G.1 G.2 e8959 e8964 :=
  baseFull (.red_app e8957 e8963 e8958 (h10251 s) ⟨by decide, by decide⟩)

private theorem h10257 (s : Reads G) : Core.Red G.1 G.2 e8964 e8965 :=
  baseFull (.red_beta e0 e8962 e8958 e8965 (by exact plugCorrect [e8958] rfl e8962 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10258 (s : Reads G) : Core.Red G.1 G.2 e8959 e8965 :=
  baseFull (.red_trans e8959 e8964 e8965 (h10252 s) (h10257 s) ⟨by decide, by decide⟩)

private theorem h10259 (s : Reads G) : Core.Red G.1 G.2 e8956 e8965 :=
  baseFull (.red_trans e8956 e8959 e8965 (h10245 s) (h10258 s) ⟨by decide, by decide⟩)

private theorem h10260 (s : Reads G) : Core.Red G.1 G.2 e8951 e8965 :=
  baseFull (.red_trans e8951 e8956 e8965 (h10239 s) (h10259 s) ⟨by decide, by decide⟩)

private theorem h10261 (s : Reads G) : Core.Red G.1 G.2 e8949 e8965 :=
  baseFull (.red_trans e8949 e8951 e8965 (h10225 s) (h10260 s) ⟨by decide, by decide⟩)

private theorem h10262 (s : Reads G) : Core.Red G.1 G.2 e8948 e8965 :=
  baseFull (.red_trans e8948 e8949 e8965 (h10216 s) (h10261 s) ⟨by decide, by decide⟩)

private theorem h10263 (s : Reads G) : Core.Red G.1 G.2 e8939 e8965 :=
  baseFull (.red_trans e8939 e8948 e8965 (h10213 s) (h10262 s) ⟨by decide, by decide⟩)

private theorem h10264 (s : Reads G) : Core.Red G.1 G.2 e8934 e8965 :=
  baseFull (.red_trans e8934 e8939 e8965 (h10193 s) (h10263 s) ⟨by decide, by decide⟩)

private theorem h10295 (s : Reads G) : Core.Check G.1 G.2 e8937 e8960 :=
  StringListBelowAt.firstField s.proj Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_zero_r _) (.lmax_same _) rfl (a := e8960) (b := e8958) (h10191 s) (.inr (h10264 s)) rfl rfl rfl

private theorem h10297 (s : Reads G) : Core.Check G.1 G.2 e8935 e8972 :=
  baseFull (.check_lam e8934 e503 e8937 e8960 e8960 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8936] rfl e503 0 (by decide)) (h10187 s) (.inl rfl) (h10295 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10305 (s : Reads G) : Core.Check G.1 G.2 e1322 e8974 :=
  baseFull (.check_lam e1 e1321 e8935 e8972 e8973 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1321 0 (by decide)) (h1 s) (.inl rfl) (h10297 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10315 (s : Reads G) : Core.Red G.1 G.2 e8975 e8979 :=
  baseFull (.red_beta e1 e1306 e4967 e8979 (by exact plugCorrect [e4967] rfl e1306 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10318 (s : Reads G) : Core.Red G.1 G.2 e8960 e8904 :=
  baseFull (.red_beta e1 e1299 e4964 e8904 (by exact plugCorrect [e4964] rfl e1299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10321 (s : Reads G) : Core.Red G.1 G.2 e8980 e8981 :=
  baseFull (.red_app e6553 e6558 e4964 (h3935 s) ⟨by decide, by decide⟩)

private theorem h10324 (s : Reads G) : Core.Red G.1 G.2 e8981 e8982 :=
  baseFull (.red_beta e1 e6557 e4964 e8982 (by exact plugCorrect [e4964] rfl e6557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10325 (s : Reads G) : Core.Red G.1 G.2 e8980 e8982 :=
  baseFull (.red_trans e8980 e8981 e8982 (h10321 s) (h10324 s) ⟨by decide, by decide⟩)

private theorem h10326 (s : Reads G) : Core.Red G.1 G.2 e8982 e8983 :=
  baseFull (.red_app e6556 e6562 e4964 (h3942 s) ⟨by decide, by decide⟩)

private theorem h10327 (s : Reads G) : Core.Red G.1 G.2 e8983 e8984 :=
  baseFull (.red_app e6562 e6571 e4964 (h3958 s) ⟨by decide, by decide⟩)

private theorem h10330 (s : Reads G) : Core.Red G.1 G.2 e8985 e8986 :=
  baseFull (.red_app e6163 e6168 e4967 (h3080 s) ⟨by decide, by decide⟩)

private theorem h10333 (s : Reads G) : Core.Red G.1 G.2 e8986 e8987 :=
  baseFull (.red_beta e1 e6167 e4967 e8987 (by exact plugCorrect [e4967] rfl e6167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10334 (s : Reads G) : Core.Red G.1 G.2 e8985 e8987 :=
  baseFull (.red_trans e8985 e8986 e8987 (h10330 s) (h10333 s) ⟨by decide, by decide⟩)

private theorem h10335 (s : Reads G) : Core.Red G.1 G.2 e8987 e8988 :=
  baseFull (.red_app e6166 e6173 e4967 (h3088 s) ⟨by decide, by decide⟩)

private theorem h10336 (s : Reads G) : Core.Red G.1 G.2 e8988 e8989 :=
  baseFull (.red_app e6173 e6191 e4967 (h3128 s) ⟨by decide, by decide⟩)

private theorem h10337 (s : Reads G) : Core.Red G.1 G.2 e8989 e8990 :=
  baseFull (.red_app e6191 e6281 e4967 (h3338 s) ⟨by decide, by decide⟩)

private theorem h10338 (s : Reads G) : Core.Red G.1 G.2 e8990 e8991 :=
  baseFull (.red_app e6281 e6286 e4967 (h3343 s) ⟨by decide, by decide⟩)

private theorem h10339 (s : Reads G) : Core.Red G.1 G.2 e8991 e8992 :=
  baseFull (.red_app e6286 e6299 e4967 (h3370 s) ⟨by decide, by decide⟩)

private theorem h10350 (s : Reads G) : Core.Red G.1 G.2 e8992 e8997 :=
  baseFull (.red_beta e1 e6298 e4967 e8997 (by exact plugCorrect [e4967] rfl e6298 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10351 (s : Reads G) : Core.Red G.1 G.2 e8991 e8997 :=
  baseFull (.red_trans e8991 e8992 e8997 (h10339 s) (h10350 s) ⟨by decide, by decide⟩)

private theorem h10352 (s : Reads G) : Core.Red G.1 G.2 e8993 e8998 :=
  baseFull (.red_app e6289 e6322 e4967 (h3409 s) ⟨by decide, by decide⟩)

private theorem h10353 (s : Reads G) : Core.Red G.1 G.2 e8994 e8999 :=
  baseFull (.red_app e8993 e8998 e638 (h10352 s) ⟨by decide, by decide⟩)

private theorem h10354 (s : Reads G) : Core.Red G.1 G.2 e8995 e9000 :=
  baseFull (.red_app e8994 e8999 e643 (h10353 s) ⟨by decide, by decide⟩)

private theorem h10355 (s : Reads G) : Core.Red G.1 G.2 e8996 e9001 :=
  baseFull (.red_app e8995 e9000 e649 (h10354 s) ⟨by decide, by decide⟩)

private theorem h10356 (s : Reads G) : Core.Red G.1 G.2 e8997 e9002 :=
  baseFull (.red_app e8996 e9001 e6266 (h10355 s) ⟨by decide, by decide⟩)

private theorem h10357 (s : Reads G) : Core.Red G.1 G.2 e8998 e9003 :=
  baseFull (.red_app e6322 e6364 e4967 (h3490 s) ⟨by decide, by decide⟩)

private theorem h10382 (s : Reads G) : Core.Red G.1 G.2 e9003 e9017 :=
  baseFull (.red_beta e1 e6363 e4967 e9017 (by exact plugCorrect [e4967] rfl e6363 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10383 (s : Reads G) : Core.Red G.1 G.2 e8998 e9017 :=
  baseFull (.red_trans e8998 e9003 e9017 (h10357 s) (h10382 s) ⟨by decide, by decide⟩)

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e8999 e9018 :=
  baseFull (.red_app e8998 e9017 e638 (h10383 s) ⟨by decide, by decide⟩)

private theorem h10393 (s : Reads G) : Core.Red G.1 G.2 e9018 e9023 :=
  baseFull (.red_beta e6330 e9016 e638 e9023 (by exact plugCorrect [e638] rfl e9016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10394 (s : Reads G) : Core.Red G.1 G.2 e8999 e9023 :=
  baseFull (.red_trans e8999 e9018 e9023 (h10384 s) (h10393 s) ⟨by decide, by decide⟩)

private theorem h10395 (s : Reads G) : Core.Red G.1 G.2 e9000 e9024 :=
  baseFull (.red_app e8999 e9023 e643 (h10394 s) ⟨by decide, by decide⟩)

private theorem h10403 (s : Reads G) : Core.Red G.1 G.2 e9024 e9029 :=
  baseFull (.red_beta e6333 e9022 e643 e9029 (by exact plugCorrect [e643] rfl e9022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10404 (s : Reads G) : Core.Red G.1 G.2 e9000 e9029 :=
  baseFull (.red_trans e9000 e9024 e9029 (h10395 s) (h10403 s) ⟨by decide, by decide⟩)

private theorem h10405 (s : Reads G) : Core.Red G.1 G.2 e9001 e9030 :=
  baseFull (.red_app e9000 e9029 e649 (h10404 s) ⟨by decide, by decide⟩)

private theorem h10411 (s : Reads G) : Core.Red G.1 G.2 e9030 e9033 :=
  baseFull (.red_beta e6337 e9028 e649 e9033 (by exact plugCorrect [e649] rfl e9028 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10412 (s : Reads G) : Core.Red G.1 G.2 e9001 e9033 :=
  baseFull (.red_trans e9001 e9030 e9033 (h10405 s) (h10411 s) ⟨by decide, by decide⟩)

private theorem h10413 (s : Reads G) : Core.Red G.1 G.2 e9002 e9034 :=
  baseFull (.red_app e9001 e9033 e6266 (h10412 s) ⟨by decide, by decide⟩)

private theorem h10414 (s : Reads G) : Core.Red G.1 G.2 e9006 e9035 :=
  baseFull (.red_app e1971 e5698 e9005 (h1765 s) ⟨by decide, by decide⟩)

private theorem h10415 (s : Reads G) : Core.Red G.1 G.2 e9007 e9036 :=
  baseFull (.red_app e9006 e9035 e4967 (h10414 s) ⟨by decide, by decide⟩)

private theorem h10416 (s : Reads G) : Core.Red G.1 G.2 e9020 e9037 :=
  baseFull (.red_app e9007 e9036 e9019 (h10415 s) ⟨by decide, by decide⟩)

private theorem h10417 (s : Reads G) : Core.Red G.1 G.2 e9033 e9038 :=
  baseFull (.red_app e9020 e9037 e9032 (h10416 s) ⟨by decide, by decide⟩)

private theorem h10418 (s : Reads G) : Core.Red G.1 G.2 e9034 e9039 :=
  baseFull (.red_app e9033 e9038 e6266 (h10417 s) ⟨by decide, by decide⟩)

private theorem h10446 (s : Reads G) : Core.Red G.1 G.2 e9035 e9052 :=
  baseFull (.red_beta e5415 e5697 e9005 e9052 (by exact plugCorrect [e9005] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10447 (s : Reads G) : Core.Red G.1 G.2 e9036 e9053 :=
  baseFull (.red_app e9035 e9052 e4967 (h10446 s) ⟨by decide, by decide⟩)

private theorem h10454 (s : Reads G) : Core.Red G.1 G.2 e9053 e9056 :=
  baseFull (.red_beta e1 e9051 e4967 e9056 (by exact plugCorrect [e4967] rfl e9051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10455 (s : Reads G) : Core.Red G.1 G.2 e9036 e9056 :=
  baseFull (.red_trans e9036 e9053 e9056 (h10447 s) (h10454 s) ⟨by decide, by decide⟩)

private theorem h10456 (s : Reads G) : Core.Red G.1 G.2 e9037 e9057 :=
  baseFull (.red_app e9036 e9056 e9019 (h10455 s) ⟨by decide, by decide⟩)

private theorem h10467 (s : Reads G) : Core.Red G.1 G.2 e9057 e9061 :=
  baseFull (.red_beta e9040 e9055 e9019 e9061 (by exact plugCorrect [e9019] rfl e9055 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10468 (s : Reads G) : Core.Red G.1 G.2 e9037 e9061 :=
  baseFull (.red_trans e9037 e9057 e9061 (h10456 s) (h10467 s) ⟨by decide, by decide⟩)

private theorem h10469 (s : Reads G) : Core.Red G.1 G.2 e9038 e9062 :=
  baseFull (.red_app e9037 e9061 e9032 (h10468 s) ⟨by decide, by decide⟩)

private theorem h10482 (s : Reads G) : Core.Red G.1 G.2 e9062 e9067 :=
  baseFull (.red_beta e9042 e9060 e9032 e9067 (by exact plugCorrect [e9032] rfl e9060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10495 (s : Reads G) : Core.Red G.1 G.2 e9067 e9071 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e9005) (z := e9019) (s := e9065) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h10516 (s : Reads G) : Core.Red G.1 G.2 e9068 e9081 :=
  baseFull (.red_beta e5415 e5557 e9005 e9081 (by exact plugCorrect [e9005] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10517 (s : Reads G) : Core.Red G.1 G.2 e9069 e9082 :=
  baseFull (.red_app e9068 e9081 e9019 (h10516 s) ⟨by decide, by decide⟩)

private theorem h10531 (s : Reads G) : Core.Red G.1 G.2 e9082 e9087 :=
  baseFull (.red_beta e9040 e9080 e9019 e9087 (by exact plugCorrect [e9019] rfl e9080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10532 (s : Reads G) : Core.Red G.1 G.2 e9069 e9087 :=
  baseFull (.red_trans e9069 e9082 e9087 (h10517 s) (h10531 s) ⟨by decide, by decide⟩)

private theorem h10533 (s : Reads G) : Core.Red G.1 G.2 e9070 e9088 :=
  baseFull (.red_app e9069 e9087 e9065 (h10532 s) ⟨by decide, by decide⟩)

private theorem h10544 (s : Reads G) : Core.Red G.1 G.2 e9088 e9092 :=
  baseFull (.red_beta e9074 e9086 e9065 e9092 (by exact plugCorrect [e9065] rfl e9086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10545 (s : Reads G) : Core.Red G.1 G.2 e9070 e9092 :=
  baseFull (.red_trans e9070 e9088 e9092 (h10533 s) (h10544 s) ⟨by decide, by decide⟩)

private theorem h10546 (s : Reads G) : Core.Red G.1 G.2 e9071 e9093 :=
  baseFull (.red_app e9070 e9092 e4964 (h10545 s) ⟨by decide, by decide⟩)

private theorem h10552 (s : Reads G) : Core.Red G.1 G.2 e9093 e9096 :=
  baseFull (.red_beta e1 e9091 e4964 e9096 (by exact plugCorrect [e4964] rfl e9091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10558 (s : Reads G) : Core.Red G.1 G.2 e9094 e9099 :=
  baseFull (.red_beta e1 e9064 e4964 e9099 (by exact plugCorrect [e4964] rfl e9064 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10559 (s : Reads G) : Core.Red G.1 G.2 e9096 e9100 :=
  baseFull (.red_app e9094 e9099 e9095 (h10558 s) ⟨by decide, by decide⟩)

private theorem h10561 (s : Reads G) : Core.Red G.1 G.2 e9100 e9098 :=
  baseFull (.red_beta e9097 e9098 e9095 e9098 (by exact plugCorrect [e9095] rfl e9098 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10566 (s : Reads G) : Core.Red G.1 G.2 e9098 e9103 :=
  baseFull (.red_beta e1 e9031 e4964 e9103 (by exact plugCorrect [e4964] rfl e9031 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10567 (s : Reads G) : Core.Red G.1 G.2 e9100 e9103 :=
  baseFull (.red_trans e9100 e9098 e9103 (h10561 s) (h10566 s) ⟨by decide, by decide⟩)

private theorem h10568 (s : Reads G) : Core.Red G.1 G.2 e9096 e9103 :=
  baseFull (.red_trans e9096 e9100 e9103 (h10559 s) (h10567 s) ⟨by decide, by decide⟩)

private theorem h10569 (s : Reads G) : Core.Red G.1 G.2 e9093 e9103 :=
  baseFull (.red_trans e9093 e9096 e9103 (h10552 s) (h10568 s) ⟨by decide, by decide⟩)

private theorem h10570 (s : Reads G) : Core.Red G.1 G.2 e9071 e9103 :=
  baseFull (.red_trans e9071 e9093 e9103 (h10546 s) (h10569 s) ⟨by decide, by decide⟩)

private theorem h10571 (s : Reads G) : Core.Red G.1 G.2 e9067 e9103 :=
  baseFull (.red_trans e9067 e9071 e9103 (h10495 s) (h10570 s) ⟨by decide, by decide⟩)

private theorem h10572 (s : Reads G) : Core.Red G.1 G.2 e9062 e9103 :=
  baseFull (.red_trans e9062 e9067 e9103 (h10482 s) (h10571 s) ⟨by decide, by decide⟩)

private theorem h10573 (s : Reads G) : Core.Red G.1 G.2 e9038 e9103 :=
  baseFull (.red_trans e9038 e9062 e9103 (h10469 s) (h10572 s) ⟨by decide, by decide⟩)

private theorem h10574 (s : Reads G) : Core.Red G.1 G.2 e9039 e9104 :=
  baseFull (.red_app e9038 e9103 e6266 (h10573 s) ⟨by decide, by decide⟩)

private theorem h10575 (s : Reads G) : Core.Red G.1 G.2 e9101 e9105 :=
  baseFull (.red_app e6470 e6479 e4967 (h3744 s) ⟨by decide, by decide⟩)

private theorem h10576 (s : Reads G) : Core.Red G.1 G.2 e9102 e9106 :=
  baseFull (.red_app e9101 e9105 e6472 (h10575 s) ⟨by decide, by decide⟩)

private theorem h10577 (s : Reads G) : Core.Red G.1 G.2 e9103 e9107 :=
  baseFull (.red_app e9102 e9106 e6476 (h10576 s) ⟨by decide, by decide⟩)

private theorem h10578 (s : Reads G) : Core.Red G.1 G.2 e9104 e9108 :=
  baseFull (.red_app e9103 e9107 e6266 (h10577 s) ⟨by decide, by decide⟩)

private theorem h10579 (s : Reads G) : Core.Red G.1 G.2 e9105 e9109 :=
  baseFull (.red_app e6479 e6496 e4967 (h3776 s) ⟨by decide, by decide⟩)

private theorem h10586 (s : Reads G) : Core.Red G.1 G.2 e9109 e9112 :=
  baseFull (.red_beta e1 e6495 e4967 e9112 (by exact plugCorrect [e4967] rfl e6495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10587 (s : Reads G) : Core.Red G.1 G.2 e9105 e9112 :=
  baseFull (.red_trans e9105 e9109 e9112 (h10579 s) (h10586 s) ⟨by decide, by decide⟩)

private theorem h10588 (s : Reads G) : Core.Red G.1 G.2 e9106 e9113 :=
  baseFull (.red_app e9105 e9112 e6472 (h10587 s) ⟨by decide, by decide⟩)

private theorem h10592 (s : Reads G) : Core.Red G.1 G.2 e9113 e9115 :=
  baseFull (.red_beta e6484 e9111 e6472 e9115 (by exact plugCorrect [e6472] rfl e9111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10593 (s : Reads G) : Core.Red G.1 G.2 e9106 e9115 :=
  baseFull (.red_trans e9106 e9113 e9115 (h10588 s) (h10592 s) ⟨by decide, by decide⟩)

private theorem h10594 (s : Reads G) : Core.Red G.1 G.2 e9107 e9116 :=
  baseFull (.red_app e9106 e9115 e6476 (h10593 s) ⟨by decide, by decide⟩)

private theorem h10597 (s : Reads G) : Core.Red G.1 G.2 e9116 e9117 :=
  baseFull (.red_beta e6486 e9114 e6476 e9117 (by exact plugCorrect [e6476] rfl e9114 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10602 (s : Reads G) : Core.Red G.1 G.2 e9117 e9118 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e6469) (z := e6472) (s := e6509) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h10603 (s : Reads G) : Core.Red G.1 G.2 e9118 e9119 :=
  baseFull (.red_app e6514 e6536 e4964 (h3880 s) ⟨by decide, by decide⟩)

private theorem h10609 (s : Reads G) : Core.Red G.1 G.2 e9119 e9122 :=
  baseFull (.red_beta e1 e6535 e4964 e9122 (by exact plugCorrect [e4964] rfl e6535 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10615 (s : Reads G) : Core.Red G.1 G.2 e9120 e9125 :=
  baseFull (.red_beta e1 e6508 e4964 e9125 (by exact plugCorrect [e4964] rfl e6508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10616 (s : Reads G) : Core.Red G.1 G.2 e9122 e9126 :=
  baseFull (.red_app e9120 e9125 e9121 (h10615 s) ⟨by decide, by decide⟩)

private theorem h10618 (s : Reads G) : Core.Red G.1 G.2 e9126 e9124 :=
  baseFull (.red_beta e9123 e9124 e9121 e9124 (by exact plugCorrect [e9121] rfl e9124 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10621 (s : Reads G) : Core.Red G.1 G.2 e9124 e9127 :=
  baseFull (.red_beta e1 e6475 e4964 e9127 (by exact plugCorrect [e4964] rfl e6475 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10622 (s : Reads G) : Core.Red G.1 G.2 e9127 e9128 :=
  baseFull (.red_app e6474 e6547 e4964 (h3904 s) ⟨by decide, by decide⟩)

private theorem h10626 (s : Reads G) : Core.Red G.1 G.2 e9128 e9130 :=
  baseFull (.red_beta e1 e6546 e4964 e9130 (by exact plugCorrect [e4964] rfl e6546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10627 (s : Reads G) : Core.Red G.1 G.2 e9127 e9130 :=
  baseFull (.red_trans e9127 e9128 e9130 (h10622 s) (h10626 s) ⟨by decide, by decide⟩)

private theorem h10628 (s : Reads G) : Core.Red G.1 G.2 e9124 e9130 :=
  baseFull (.red_trans e9124 e9127 e9130 (h10621 s) (h10627 s) ⟨by decide, by decide⟩)

private theorem h10629 (s : Reads G) : Core.Red G.1 G.2 e9126 e9130 :=
  baseFull (.red_trans e9126 e9124 e9130 (h10618 s) (h10628 s) ⟨by decide, by decide⟩)

private theorem h10630 (s : Reads G) : Core.Red G.1 G.2 e9122 e9130 :=
  baseFull (.red_trans e9122 e9126 e9130 (h10616 s) (h10629 s) ⟨by decide, by decide⟩)

private theorem h10631 (s : Reads G) : Core.Red G.1 G.2 e9119 e9130 :=
  baseFull (.red_trans e9119 e9122 e9130 (h10609 s) (h10630 s) ⟨by decide, by decide⟩)

private theorem h10632 (s : Reads G) : Core.Red G.1 G.2 e9118 e9130 :=
  baseFull (.red_trans e9118 e9119 e9130 (h10603 s) (h10631 s) ⟨by decide, by decide⟩)

private theorem h10633 (s : Reads G) : Core.Red G.1 G.2 e9117 e9130 :=
  baseFull (.red_trans e9117 e9118 e9130 (h10602 s) (h10632 s) ⟨by decide, by decide⟩)

private theorem h10634 (s : Reads G) : Core.Red G.1 G.2 e9116 e9130 :=
  baseFull (.red_trans e9116 e9117 e9130 (h10597 s) (h10633 s) ⟨by decide, by decide⟩)

private theorem h10635 (s : Reads G) : Core.Red G.1 G.2 e9107 e9130 :=
  baseFull (.red_trans e9107 e9116 e9130 (h10594 s) (h10634 s) ⟨by decide, by decide⟩)

private theorem h10636 (s : Reads G) : Core.Red G.1 G.2 e9108 e9131 :=
  baseFull (.red_app e9107 e9130 e6266 (h10635 s) ⟨by decide, by decide⟩)

private theorem h10639 (s : Reads G) : Core.Red G.1 G.2 e9131 e9132 :=
  baseFull (.red_beta e6288 e9129 e6266 e9132 (by exact plugCorrect [e6266] rfl e9129 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10640 (s : Reads G) : Core.Red G.1 G.2 e9108 e9132 :=
  baseFull (.red_trans e9108 e9131 e9132 (h10636 s) (h10639 s) ⟨by decide, by decide⟩)

private theorem h10641 (s : Reads G) : Core.DefEq G.1 G.2 e6266 e6570 true :=
  baseFull (.defeq_symm e6266 e6570 true true (h3980 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10642 (s : Reads G) : Core.DefEq G.1 G.2 e6551 e6571 true :=
  baseFull (.defeq_proj 7 0 e6266 e6570 true true (fun _ => h10641 s) (h3991 s) (h3988 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10644 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e9132 true :=
  baseFull (.stuck_proj e9132 e6266 e6266 7 0 [e4964] (by decide) (Spine.spine_app _ e4964 _ [] (Spine.spine_head e6551 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3977 s))

private theorem h10645 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9132 2 :=
  baseFull (.normal_stuck e9132 2 true (.inr rfl) (h10644 s))

private theorem h10647 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e8984 true :=
  baseFull (.stuck_proj e8984 e6570 e6266 7 0 [e4964] (by decide) (Spine.spine_app _ e4964 _ [] (Spine.spine_head e6571 (fun _ _ h => nomatch h))) true (fun _ => h3993 s) (by intro h; first | rfl | cases h) (h3977 s))

private theorem h10648 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e8984 2 :=
  baseFull (.normal_stuck e8984 2 true (.inr rfl) (h10647 s))

private theorem h10649 (s : Reads G) : Core.DefEq G.1 G.2 e9132 e8984 true :=
  baseFull (.defeq_app_ev e6551 e4964 e6571 e4964 e9132 e8984 true true (fun _ => h10642 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class45, s.class43, s.class7, s.class28, s.class32,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class45, s.class43, s.class7, s.class28, s.class32,Expr.fvb]⟩, (fun _ => h10645 s), (fun _ => h10648 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h10650 (s : Reads G) : Core.DefEq G.1 G.2 e9108 e8984 true :=
  baseFull (.defeq_red e9108 e9132 e8984 true true true (h10640 s) (fun _ => h10649 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10651 (s : Reads G) : Core.DefEq G.1 G.2 e9104 e8984 true :=
  baseFull (.defeq_red e9104 e9108 e8984 true true true (h10578 s) (fun _ => h10650 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10652 (s : Reads G) : Core.DefEq G.1 G.2 e9039 e8984 true :=
  baseFull (.defeq_red e9039 e9104 e8984 true true true (h10574 s) (fun _ => h10651 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10653 (s : Reads G) : Core.DefEq G.1 G.2 e9034 e8984 true :=
  baseFull (.defeq_red e9034 e9039 e8984 true true true (h10418 s) (fun _ => h10652 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10654 (s : Reads G) : Core.DefEq G.1 G.2 e9002 e8984 true :=
  baseFull (.defeq_red e9002 e9034 e8984 true true true (h10413 s) (fun _ => h10653 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10655 (s : Reads G) : Core.DefEq G.1 G.2 e8997 e8984 true :=
  baseFull (.defeq_red e8997 e9002 e8984 true true true (h10356 s) (fun _ => h10654 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10656 (s : Reads G) : Core.DefEq G.1 G.2 e8991 e8984 true :=
  baseFull (.defeq_red e8991 e8997 e8984 true true true (h10351 s) (fun _ => h10655 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10657 (s : Reads G) : Core.DefEq G.1 G.2 e8990 e8984 true :=
  baseFull (.defeq_red e8990 e8991 e8984 true true true (h10338 s) (fun _ => h10656 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10658 (s : Reads G) : Core.DefEq G.1 G.2 e8989 e8984 true :=
  baseFull (.defeq_red e8989 e8990 e8984 true true true (h10337 s) (fun _ => h10657 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10659 (s : Reads G) : Core.DefEq G.1 G.2 e8988 e8984 true :=
  baseFull (.defeq_red e8988 e8989 e8984 true true true (h10336 s) (fun _ => h10658 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10660 (s : Reads G) : Core.DefEq G.1 G.2 e8987 e8984 true :=
  baseFull (.defeq_red e8987 e8988 e8984 true true true (h10335 s) (fun _ => h10659 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10661 (s : Reads G) : Core.DefEq G.1 G.2 e8985 e8984 true :=
  baseFull (.defeq_red e8985 e8987 e8984 true true true (h10334 s) (fun _ => h10660 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10662 (s : Reads G) : Core.DefEq G.1 G.2 e8976 e8984 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e8976 e8984 e8984 e8984 [e4967,e4967] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => relax (h10661 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class45, s.class43, s.class7, s.class28, s.class32,Expr.fvb]) (fun _ => h10648 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10663 (s : Reads G) : Core.DefEq G.1 G.2 e8984 e8976 false :=
  baseFull (.defeq_symm e8984 e8976 false false (h10662 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10664 (s : Reads G) : Core.DefEq G.1 G.2 e8983 e8976 false :=
  baseFull (.defeq_red e8983 e8984 e8976 false false true (h10327 s) (fun _ => h10663 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10665 (s : Reads G) : Core.DefEq G.1 G.2 e8982 e8976 false :=
  baseFull (.defeq_red e8982 e8983 e8976 false false true (h10326 s) (fun _ => h10664 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10666 (s : Reads G) : Core.DefEq G.1 G.2 e8980 e8976 false :=
  baseFull (.defeq_red e8980 e8982 e8976 false false true (h10325 s) (fun _ => h10665 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10667 (s : Reads G) : Core.DefEq G.1 G.2 e8902 e8976 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e8902 e8976 e8976 e8976 [e4964,e4964] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => h10666 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class45, s.class43, s.class7, s.class28, s.class32,Expr.fvb]) (by simp [primitiveClass,s.class45, s.class43, s.class7, s.class28, s.class32]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10672 (s : Reads G) : Core.DefEq G.1 G.2 e8903 e8977 false :=
  baseFull (.defeq_app e578 e8902 e578 e8976 false false (fun h => (h rfl).elim) (fun _ => h10667 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e8902]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e8976]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10677 (s : Reads G) : Core.DefEq G.1 G.2 e8904 e8978 false :=
  baseFull (.defeq_app e8903 e636 e8977 e636 false false (fun _ => h10672 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e8902,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e8976,e636]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10678 (s : Reads G) : Core.DefEq G.1 G.2 e8960 e8978 false :=
  baseFull (.defeq_red e8960 e8904 e8978 false false true (h10318 s) (fun _ => h10677 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10679 (s : Reads G) : Core.DefEq G.1 G.2 e8978 e8960 false :=
  baseFull (.defeq_symm e8978 e8960 false false (h10678 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10680 (s : Reads G) : Core.DefEq G.1 G.2 e8979 e8972 false :=
  baseFull (.defeq_pi e8934 e8934 e8978 e8960 e8978 e8960 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8936] rfl e8978 0 (by decide)) (by exact plugCorrect [e8936] rfl e8960 0 (by decide)) (fun _ => h10679 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10681 (s : Reads G) : Core.DefEq G.1 G.2 e8975 e8972 false :=
  baseFull (.defeq_red e8975 e8979 e8972 false false true (h10315 s) (fun _ => h10680 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10682 (s : Reads G) : Core.DefEq G.1 G.2 e8972 e8975 false :=
  baseFull (.defeq_symm e8972 e8975 false false (h10681 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10683 (s : Reads G) : Core.DefEq G.1 G.2 e8974 e8916 false :=
  baseFull (.defeq_pi e1 e1 e8973 e8915 e8972 e8975 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e8973 0 (by decide)) (by exact plugCorrect [e4964] rfl e8915 0 (by decide)) (fun _ => h10682 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10685 (s : Reads G) : Core.Check G.1 G.2 e8909 e8921 :=
  baseFull (.check_app_open e8908 e1322 e8922 e8916 e8921 e8974 e8921 (h10181 s) (.inl rfl) (h10305 s) (fun _ => h10683 s) trivial (by exact plugCorrect [e1322] rfl e8921 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10686 (s : Reads G) : Core.Red G.1 G.2 e8921 e8905 :=
  baseFull (.red_beta e1 e1306 e4964 e8905 (by exact plugCorrect [e4964] rfl e1306 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10687 (s : Reads G) : Core.Check G.1 G.2 e8906 e8901 :=
  baseFull (.check_fvar 1 e8901 ⟨by decide, by decide⟩)

private theorem h10688 (s : Reads G) : Core.Check G.1 G.2 e8912 e8904 :=
  baseFull (.check_app e8909 e8906 e8921 e8901 e8904 e8901 e8904 (h10685 s) (.inr (h10686 s)) (h10687 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8906] rfl e8904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10690 (s : Reads G) : Core.Check G.1 G.2 e8911 e8905 :=
  baseFull (.check_lam e8901 e8910 e8912 e8904 e8904 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8906] rfl e8910 0 (by decide)) (h10082 s) (.inl rfl) (h10688 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10696 (s : Reads G) : Core.Check G.1 G.2 e1326 e1307 :=
  baseFull (.check_lam e1 e1325 e8911 e8905 e1306 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1325 0 (by decide)) (h1 s) (.inl rfl) (h10690 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1307
def declValue : Expr := e1326
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_self_eq_true") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h10085 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h10696 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 22 => (ConLeche.Name.str .anonymous "Unit")
  | 973 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "ble_self_eq_true") "match_1_1")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 397 => (ConLeche.Name.str .anonymous "rfl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 972).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 972)) := by decide

end VLean.TermAdmission.NatProofNatBle_self_eq_true_f

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatBle_succ_eq_true_f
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
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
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
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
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
private abbrev e40 : Expr := (Expr.app e37 e7)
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
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1244 : Expr := (Expr.app e999 e7)
private abbrev e1245 : Expr := (Expr.app e1244 e5)
private abbrev e1246 : Expr := (Expr.app e1245 e5)
private abbrev e1247 : Expr := (Expr.pi e5 e1246)
private abbrev e1248 : Expr := (Expr.pi e256 e1247)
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
private abbrev e38 : Expr := (Expr.app e37 e8)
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
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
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
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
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
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e5945 : Expr := (Expr.pi e28 e5415)
private abbrev e574 : Expr := (Expr.const 10 [Level.zero])
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e1808 : Expr := (Expr.pi e577 e9)
private abbrev e4145 : Expr := (Expr.pi e577 e1808)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e5947 : Expr := (Expr.app e578 e5946)
private abbrev e5948 : Expr := (Expr.app e5947 e636)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e5966 : Expr := (Expr.app e5937 e5965)
private abbrev e5967 : Expr := (Expr.app e578 e5966)
private abbrev e5968 : Expr := (Expr.app e5967 e636)
private abbrev e5975 : Expr := (Expr.fvar 3 e5968)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e6024 : Expr := (Expr.app e687 e4964)
private abbrev e6025 : Expr := (Expr.app e578 e6024)
private abbrev e6026 : Expr := (Expr.app e6025 e636)
private abbrev e6050 : Expr := (Expr.app e660 e4967)
private abbrev e6061 : Expr := (Expr.app e6050 e4974)
private abbrev e6062 : Expr := (Expr.app e578 e6061)
private abbrev e6063 : Expr := (Expr.app e6062 e636)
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
private abbrev e6117 : Expr := (Expr.app e6079 e339)
private abbrev e6118 : Expr := (Expr.app e6079 e5)
private abbrev e6119 : Expr := (Expr.app e6079 e40)
private abbrev e6120 : Expr := (Expr.pi e6118 e6119)
private abbrev e6121 : Expr := (Expr.pi e1 e6120)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e6122 : Expr := (Expr.app e6080 e8)
private abbrev e6123 : Expr := (Expr.app e6122 e7)
private abbrev e6124 : Expr := (Expr.app e6123 e5)
private abbrev e6125 : Expr := (Expr.app e771 e6124)
private abbrev e6126 : Expr := (Expr.lam e1 e6125)
private abbrev e6127 : Expr := (Expr.lam e6121 e6126)
private abbrev e6128 : Expr := (Expr.lam e6117 e6127)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e6103 : Expr := (Expr.pi e1 e5303)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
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
private abbrev e6129 : Expr := (Expr.app e6128 e5460)
private abbrev e6114 : Expr := (Expr.app e6113 e5460)
private abbrev e6130 : Expr := (Expr.app e6081 e7)
private abbrev e6131 : Expr := (Expr.app e6130 e5)
private abbrev e6132 : Expr := (Expr.app e771 e6131)
private abbrev e6133 : Expr := (Expr.lam e1 e6132)
private abbrev e6134 : Expr := (Expr.lam e6121 e6133)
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
private abbrev e8877 : Expr := (Expr.app e5530 e683)
private abbrev e8878 : Expr := (Expr.app e8877 e685)
private abbrev e8879 : Expr := (Expr.app e5534 e683)
private abbrev e8880 : Expr := (Expr.lam e6030 e533)
private abbrev e8881 : Expr := (Expr.app e8880 e685)
private abbrev e8882 : Expr := (Expr.proj 28 0 e685)
private abbrev e8883 : Expr := (Expr.app e554 e683)
private abbrev e8884 : Expr := (Expr.app e551 e683)
private abbrev e8885 : Expr := (Expr.app e8884 e683)
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1313 : Expr := (Expr.const 397 [(Level.succ Level.zero)])
private abbrev e1809 : Expr := (Expr.app e578 e5)
private abbrev e8926 : Expr := (Expr.app e1809 e5)
private abbrev e8927 : Expr := (Expr.pi e577 e8926)
private abbrev e1314 : Expr := (Expr.app e1313 e577)
private abbrev e9004 : Expr := (Expr.app e6338 e4967)
private abbrev e9005 : Expr := (Expr.lam e1 e9004)
private abbrev e9035 : Expr := (Expr.app e5698 e9005)
private abbrev e9006 : Expr := (Expr.app e1971 e9005)
private abbrev e9040 : Expr := (Expr.app e9005 e339)
private abbrev e9041 : Expr := (Expr.app e9005 e445)
private abbrev e9042 : Expr := (Expr.pi e1 e9041)
private abbrev e9043 : Expr := (Expr.app e5450 e9005)
private abbrev e9044 : Expr := (Expr.app e9043 e7)
private abbrev e9045 : Expr := (Expr.app e9005 e5)
private abbrev e9046 : Expr := (Expr.lam e9045 e90)
private abbrev e9047 : Expr := (Expr.lam e1 e9046)
private abbrev e9048 : Expr := (Expr.app e9044 e9047)
private abbrev e9049 : Expr := (Expr.app e9048 e8)
private abbrev e9050 : Expr := (Expr.lam e9042 e9049)
private abbrev e9051 : Expr := (Expr.lam e9040 e9050)
private abbrev e9052 : Expr := (Expr.lam e1 e9051)
private abbrev e9964 : Expr := (Expr.app e5937 e4974)
private abbrev e9965 : Expr := (Expr.app e578 e9964)
private abbrev e9966 : Expr := (Expr.app e9965 e636)
private abbrev e9967 : Expr := (Expr.pi e5948 e9966)
private abbrev e5951 : Expr := (Expr.fvar 2 e5948)
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e5939 : Expr := (Expr.app e578 e5938)
private abbrev e5940 : Expr := (Expr.app e5939 e636)
private abbrev e9958 : Expr := (Expr.app e5937 e40)
private abbrev e9959 : Expr := (Expr.app e578 e9958)
private abbrev e9960 : Expr := (Expr.app e9959 e636)
private abbrev e9961 : Expr := (Expr.pi e5940 e9960)
private abbrev e9962 : Expr := (Expr.pi e1 e9961)
private abbrev e671 : Expr := (Expr.app e660 e8)
private abbrev e1587 : Expr := (Expr.app e671 e40)
private abbrev e1588 : Expr := (Expr.app e578 e1587)
private abbrev e1589 : Expr := (Expr.app e1588 e636)
private abbrev e1590 : Expr := (Expr.pi e664 e1589)
private abbrev e1591 : Expr := (Expr.pi e1 e1590)
private abbrev e1592 : Expr := (Expr.lam e1 e1591)
private abbrev e1593 : Expr := (Expr.app e574 e1592)
private abbrev e9957 : Expr := (Expr.app e1593 e4964)
private abbrev e9963 : Expr := (Expr.pi e9957 e9962)
private abbrev e9968 : Expr := (Expr.fvar 1 e9957)
private abbrev e1594 : Expr := (Expr.app e1593 e5)
private abbrev e672 : Expr := (Expr.app e671 e5)
private abbrev e673 : Expr := (Expr.app e578 e672)
private abbrev e674 : Expr := (Expr.app e673 e636)
private abbrev e1595 : Expr := (Expr.app e660 e45)
private abbrev e1596 : Expr := (Expr.app e1595 e40)
private abbrev e1597 : Expr := (Expr.app e578 e1596)
private abbrev e1598 : Expr := (Expr.app e1597 e636)
private abbrev e1599 : Expr := (Expr.pi e674 e1598)
private abbrev e1600 : Expr := (Expr.pi e1 e1599)
private abbrev e1601 : Expr := (Expr.pi e1594 e1600)
private abbrev e1602 : Expr := (Expr.pi e1 e1601)
private abbrev e1603 : Expr := (Expr.const 976 [])
private abbrev e9997 : Expr := (Expr.pi e9957 e9966)
private abbrev e9999 : Expr := (Expr.fvar 2 e9957)
private abbrev e5987 : Expr := (Expr.pi e5948 e9)
private abbrev e9998 : Expr := (Expr.lam e5948 e9997)
private abbrev e5988 : Expr := (Expr.pi e5940 e9)
private abbrev e5989 : Expr := (Expr.pi e1 e5988)
private abbrev e9991 : Expr := (Expr.app e5937 e38)
private abbrev e9992 : Expr := (Expr.app e578 e9991)
private abbrev e9993 : Expr := (Expr.app e9992 e636)
private abbrev e9994 : Expr := (Expr.pi e9957 e9993)
private abbrev e9995 : Expr := (Expr.lam e5940 e9994)
private abbrev e9996 : Expr := (Expr.lam e1 e9995)
private abbrev e1604 : Expr := (Expr.app e1593 e8)
private abbrev e1605 : Expr := (Expr.app e1595 e38)
private abbrev e1606 : Expr := (Expr.app e578 e1605)
private abbrev e1607 : Expr := (Expr.app e1606 e636)
private abbrev e1608 : Expr := (Expr.pi e1604 e1607)
private abbrev e1609 : Expr := (Expr.lam e664 e1608)
private abbrev e1610 : Expr := (Expr.lam e1 e1609)
private abbrev e1611 : Expr := (Expr.lam e1 e1610)
private abbrev e10000 : Expr := (Expr.app e1611 e686)
private abbrev e10001 : Expr := (Expr.app e10000 e7)
private abbrev e10002 : Expr := (Expr.app e10001 e5)
private abbrev e10003 : Expr := (Expr.pi e690 e10002)
private abbrev e10004 : Expr := (Expr.pi e1 e10003)
private abbrev e10005 : Expr := (Expr.app e1611 e38)
private abbrev e10006 : Expr := (Expr.app e10005 e40)
private abbrev e10007 : Expr := (Expr.app e10006 e5)
private abbrev e10008 : Expr := (Expr.pi e699 e10007)
private abbrev e10009 : Expr := (Expr.pi e1 e10008)
private abbrev e10010 : Expr := (Expr.pi e1 e10009)
private abbrev e10011 : Expr := (Expr.app e1611 e50)
private abbrev e10012 : Expr := (Expr.app e10011 e45)
private abbrev e10013 : Expr := (Expr.app e10012 e8)
private abbrev e10014 : Expr := (Expr.pi e10010 e10013)
private abbrev e10015 : Expr := (Expr.pi e10004 e10014)
private abbrev e10016 : Expr := (Expr.pi e664 e10015)
private abbrev e10017 : Expr := (Expr.pi e1 e10016)
private abbrev e10018 : Expr := (Expr.pi e1 e10017)
private abbrev e1612 : Expr := (Expr.app e1603 e1611)
private abbrev e10019 : Expr := (Expr.app e1611 e4964)
private abbrev e10020 : Expr := (Expr.app e10019 e45)
private abbrev e10021 : Expr := (Expr.app e10020 e8)
private abbrev e10022 : Expr := (Expr.pi e10010 e10021)
private abbrev e10023 : Expr := (Expr.pi e10004 e10022)
private abbrev e10024 : Expr := (Expr.pi e5940 e10023)
private abbrev e10025 : Expr := (Expr.pi e1 e10024)
private abbrev e9969 : Expr := (Expr.app e1612 e4964)
private abbrev e10026 : Expr := (Expr.app e10019 e5965)
private abbrev e10027 : Expr := (Expr.app e10026 e8)
private abbrev e10028 : Expr := (Expr.pi e10010 e10027)
private abbrev e10029 : Expr := (Expr.pi e10004 e10028)
private abbrev e10030 : Expr := (Expr.pi e5968 e10029)
private abbrev e9981 : Expr := (Expr.app e9969 e5965)
private abbrev e10031 : Expr := (Expr.app e10026 e5975)
private abbrev e10032 : Expr := (Expr.pi e10010 e10031)
private abbrev e10033 : Expr := (Expr.pi e10004 e10032)
private abbrev e9987 : Expr := (Expr.app e9981 e5975)
private abbrev e1616 : Expr := (Expr.app e1593 e686)
private abbrev e10034 : Expr := (Expr.app e687 e4967)
private abbrev e10039 : Expr := (Expr.app e578 e10034)
private abbrev e10040 : Expr := (Expr.app e10039 e10034)
private abbrev e10035 : Expr := (Expr.app e1314 e10034)
private abbrev e10041 : Expr := (Expr.pi e1616 e10040)
private abbrev e10036 : Expr := (Expr.lam e1616 e10035)
private abbrev e10038 : Expr := (Expr.fvar 1 e1616)
private abbrev e10042 : Expr := (Expr.pi e6026 e10041)
private abbrev e10037 : Expr := (Expr.lam e6026 e10036)
private abbrev e6032 : Expr := (Expr.fvar 1 e6026)
private abbrev e1617 : Expr := (Expr.app e687 e38)
private abbrev e10043 : Expr := (Expr.app e578 e1617)
private abbrev e10044 : Expr := (Expr.app e10043 e1617)
private abbrev e10045 : Expr := (Expr.pi e1616 e10044)
private abbrev e10046 : Expr := (Expr.pi e690 e10045)
private abbrev e10047 : Expr := (Expr.pi e1 e10046)
private abbrev e1618 : Expr := (Expr.app e1314 e1617)
private abbrev e1619 : Expr := (Expr.lam e1616 e1618)
private abbrev e1620 : Expr := (Expr.lam e690 e1619)
private abbrev e1621 : Expr := (Expr.lam e1 e1620)
private abbrev e10052 : Expr := (Expr.app e10043 e636)
private abbrev e10053 : Expr := (Expr.pi e1616 e10052)
private abbrev e10054 : Expr := (Expr.lam e690 e10053)
private abbrev e10055 : Expr := (Expr.lam e1 e10054)
private abbrev e10056 : Expr := (Expr.app e10055 e4964)
private abbrev e10048 : Expr := (Expr.app e10000 e4964)
private abbrev e10057 : Expr := (Expr.app e10039 e636)
private abbrev e10058 : Expr := (Expr.pi e1616 e10057)
private abbrev e10059 : Expr := (Expr.lam e6026 e10058)
private abbrev e10060 : Expr := (Expr.app e10059 e6032)
private abbrev e10051 : Expr := (Expr.app e10048 e6032)
private abbrev e10063 : Expr := (Expr.app e582 e686)
private abbrev e10064 : Expr := (Expr.app e10063 e655)
private abbrev e10065 : Expr := (Expr.app e10064 e5)
private abbrev e10066 : Expr := (Expr.lam e1 e10065)
private abbrev e10061 : Expr := (Expr.app e659 e686)
private abbrev e10067 : Expr := (Expr.app e10066 e4967)
private abbrev e10062 : Expr := (Expr.app e10061 e4967)
private abbrev e10068 : Expr := (Expr.app e10064 e4967)
private abbrev e10069 : Expr := (Expr.app e6171 e686)
private abbrev e10070 : Expr := (Expr.app e10069 e655)
private abbrev e10071 : Expr := (Expr.app e10070 e4967)
private abbrev e10072 : Expr := (Expr.app e6183 e686)
private abbrev e10073 : Expr := (Expr.app e6178 e686)
private abbrev e10074 : Expr := (Expr.app e10073 e5)
private abbrev e10075 : Expr := (Expr.proj 7 0 e10074)
private abbrev e10076 : Expr := (Expr.lam e6177 e10075)
private abbrev e10077 : Expr := (Expr.app e10076 e655)
private abbrev e10078 : Expr := (Expr.app e10073 e655)
private abbrev e10079 : Expr := (Expr.proj 7 0 e10078)
private abbrev e10080 : Expr := (Expr.app e10079 e4967)
private abbrev e10081 : Expr := (Expr.app e6193 e686)
private abbrev e10082 : Expr := (Expr.app e10081 e655)
private abbrev e10083 : Expr := (Expr.app e6219 e686)
private abbrev e10084 : Expr := (Expr.app e6216 e686)
private abbrev e10085 : Expr := (Expr.lam e6177 e10084)
private abbrev e10086 : Expr := (Expr.app e10085 e655)
private abbrev e10087 : Expr := (Expr.app e6235 e686)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e10088 : Expr := (Expr.app e5779 e6199)
private abbrev e10089 : Expr := (Expr.app e10088 e6227)
private abbrev e10090 : Expr := (Expr.app e10089 e6234)
private abbrev e10091 : Expr := (Expr.lam e6245 e7)
private abbrev e10092 : Expr := (Expr.lam e6241 e10091)
private abbrev e10093 : Expr := (Expr.app e10092 e6227)
private abbrev e10094 : Expr := (Expr.lam e6245 e6227)
private abbrev e10095 : Expr := (Expr.app e10094 e6234)
private abbrev e10096 : Expr := (Expr.app e6225 e4967)
private abbrev e10097 : Expr := (Expr.app e654 e339)
private abbrev e10098 : Expr := (Expr.app e10097 e5462)
private abbrev e10099 : Expr := (Expr.app e10098 e4967)
private abbrev e10100 : Expr := (Expr.app e632 e339)
private abbrev e10101 : Expr := (Expr.app e10100 e5)
private abbrev e10102 : Expr := (Expr.app e10101 e638)
private abbrev e10103 : Expr := (Expr.app e10102 e643)
private abbrev e10104 : Expr := (Expr.app e10103 e649)
private abbrev e10105 : Expr := (Expr.app e10104 e7)
private abbrev e10106 : Expr := (Expr.lam e1 e10105)
private abbrev e10107 : Expr := (Expr.lam e635 e10106)
private abbrev e10108 : Expr := (Expr.app e10107 e5462)
private abbrev e10109 : Expr := (Expr.app e10104 e5462)
private abbrev e10110 : Expr := (Expr.lam e1 e10109)
private abbrev e10111 : Expr := (Expr.app e10110 e4967)
private abbrev e10112 : Expr := (Expr.app e10100 e4967)
private abbrev e10113 : Expr := (Expr.app e10112 e638)
private abbrev e10114 : Expr := (Expr.app e10113 e643)
private abbrev e10115 : Expr := (Expr.app e10114 e649)
private abbrev e10116 : Expr := (Expr.app e10115 e5462)
private abbrev e10117 : Expr := (Expr.app e6321 e339)
private abbrev e10118 : Expr := (Expr.app e10117 e4967)
private abbrev e10119 : Expr := (Expr.app e10118 e638)
private abbrev e10120 : Expr := (Expr.app e10119 e643)
private abbrev e10121 : Expr := (Expr.app e10120 e649)
private abbrev e10122 : Expr := (Expr.app e10121 e5462)
private abbrev e10123 : Expr := (Expr.app e6356 e339)
private abbrev e10124 : Expr := (Expr.app e6341 e339)
private abbrev e10125 : Expr := (Expr.app e10124 e609)
private abbrev e10126 : Expr := (Expr.app e10125 e6350)
private abbrev e10127 : Expr := (Expr.lam e6337 e10126)
private abbrev e10128 : Expr := (Expr.lam e6333 e10127)
private abbrev e10129 : Expr := (Expr.lam e6330 e10128)
private abbrev e10130 : Expr := (Expr.lam e1 e10129)
private abbrev e10131 : Expr := (Expr.app e10130 e4967)
private abbrev e10132 : Expr := (Expr.app e9006 e339)
private abbrev e9008 : Expr := (Expr.app e8 e4967)
private abbrev e10133 : Expr := (Expr.app e10132 e9008)
private abbrev e9010 : Expr := (Expr.app e6346 e4967)
private abbrev e9011 : Expr := (Expr.app e9010 e341)
private abbrev e9012 : Expr := (Expr.app e9011 e617)
private abbrev e9013 : Expr := (Expr.lam e1 e9012)
private abbrev e10134 : Expr := (Expr.app e10133 e9013)
private abbrev e10135 : Expr := (Expr.lam e6337 e10134)
private abbrev e10136 : Expr := (Expr.lam e6333 e10135)
private abbrev e10137 : Expr := (Expr.lam e6330 e10136)
private abbrev e10138 : Expr := (Expr.app e10137 e638)
private abbrev e9019 : Expr := (Expr.app e638 e4967)
private abbrev e10139 : Expr := (Expr.app e10132 e9019)
private abbrev e10140 : Expr := (Expr.app e10139 e9013)
private abbrev e10141 : Expr := (Expr.lam e6337 e10140)
private abbrev e10142 : Expr := (Expr.lam e6333 e10141)
private abbrev e10143 : Expr := (Expr.app e10142 e643)
private abbrev e9025 : Expr := (Expr.app e9010 e6387)
private abbrev e9026 : Expr := (Expr.app e9025 e617)
private abbrev e9027 : Expr := (Expr.lam e1 e9026)
private abbrev e10144 : Expr := (Expr.app e10139 e9027)
private abbrev e10145 : Expr := (Expr.lam e6337 e10144)
private abbrev e10146 : Expr := (Expr.app e10145 e649)
private abbrev e9031 : Expr := (Expr.app e9025 e6396)
private abbrev e9032 : Expr := (Expr.lam e1 e9031)
private abbrev e10147 : Expr := (Expr.app e10139 e9032)
private abbrev e10148 : Expr := (Expr.app e10147 e5462)
private abbrev e10149 : Expr := (Expr.app e9035 e339)
private abbrev e10150 : Expr := (Expr.app e10149 e9019)
private abbrev e10151 : Expr := (Expr.app e10150 e9032)
private abbrev e10152 : Expr := (Expr.app e10151 e5462)
private abbrev e10153 : Expr := (Expr.app e9052 e339)
private abbrev e10154 : Expr := (Expr.app e9048 e339)
private abbrev e10155 : Expr := (Expr.lam e9042 e10154)
private abbrev e10156 : Expr := (Expr.lam e9040 e10155)
private abbrev e10157 : Expr := (Expr.app e10156 e9019)
private abbrev e9058 : Expr := (Expr.app e9043 e9019)
private abbrev e9059 : Expr := (Expr.app e9058 e9047)
private abbrev e10158 : Expr := (Expr.app e9059 e339)
private abbrev e10159 : Expr := (Expr.lam e9042 e10158)
private abbrev e10160 : Expr := (Expr.app e10159 e9032)
private abbrev e9063 : Expr := (Expr.app e9032 e7)
private abbrev e9064 : Expr := (Expr.lam e9045 e9063)
private abbrev e9065 : Expr := (Expr.lam e1 e9064)
private abbrev e9066 : Expr := (Expr.app e9058 e9065)
private abbrev e10161 : Expr := (Expr.app e9066 e339)
private abbrev e10162 : Expr := (Expr.app e5779 e9005)
private abbrev e10163 : Expr := (Expr.app e10162 e9019)
private abbrev e10164 : Expr := (Expr.app e10163 e9065)
private abbrev e9072 : Expr := (Expr.app e9005 e40)
private abbrev e9073 : Expr := (Expr.pi e9045 e9072)
private abbrev e9074 : Expr := (Expr.pi e1 e9073)
private abbrev e10165 : Expr := (Expr.lam e9074 e7)
private abbrev e10166 : Expr := (Expr.lam e9040 e10165)
private abbrev e10167 : Expr := (Expr.app e10166 e9019)
private abbrev e10168 : Expr := (Expr.lam e9074 e9019)
private abbrev e10169 : Expr := (Expr.app e10168 e9065)
private abbrev e10170 : Expr := (Expr.app e637 e5462)
private abbrev e10049 : Expr := (Expr.app e10048 e5)
private abbrev e10050 : Expr := (Expr.pi e6026 e10049)
private abbrev e9988 : Expr := (Expr.app e9987 e1621)
private abbrev e10171 : Expr := (Expr.app e1593 e4967)
private abbrev e10178 : Expr := (Expr.fvar 3 e10171)
private abbrev e10182 : Expr := (Expr.app e6090 e1592)
private abbrev e10183 : Expr := (Expr.app e10182 e4967)
private abbrev e10184 : Expr := (Expr.app e1592 e7)
private abbrev e10185 : Expr := (Expr.app e6082 e10184)
private abbrev e10186 : Expr := (Expr.app e10185 e5)
private abbrev e10187 : Expr := (Expr.lam e0 e10186)
private abbrev e10188 : Expr := (Expr.lam e1 e10187)
private abbrev e10189 : Expr := (Expr.app e6081 e10188)
private abbrev e10190 : Expr := (Expr.app e10189 e5)
private abbrev e10191 : Expr := (Expr.lam e1 e10190)
private abbrev e10192 : Expr := (Expr.app e10191 e4967)
private abbrev e10193 : Expr := (Expr.app e10189 e4967)
private abbrev e10194 : Expr := (Expr.app e6114 e10188)
private abbrev e10195 : Expr := (Expr.app e10194 e4964)
private abbrev e10196 : Expr := (Expr.app e6134 e10188)
private abbrev e10197 : Expr := (Expr.app e10188 e5)
private abbrev e10198 : Expr := (Expr.app e10197 e10190)
private abbrev e10199 : Expr := (Expr.lam e1 e10198)
private abbrev e10200 : Expr := (Expr.app e10199 e4964)
private abbrev e10201 : Expr := (Expr.app e10188 e4964)
private abbrev e10202 : Expr := (Expr.app e10189 e4964)
private abbrev e10203 : Expr := (Expr.app e10201 e10202)
private abbrev e10204 : Expr := (Expr.app e1592 e4964)
private abbrev e10205 : Expr := (Expr.app e6082 e10204)
private abbrev e10206 : Expr := (Expr.app e10205 e5)
private abbrev e10207 : Expr := (Expr.lam e0 e10206)
private abbrev e10208 : Expr := (Expr.app e10207 e10202)
private abbrev e10209 : Expr := (Expr.app e10205 e10202)
private abbrev e10179 : Expr := (Expr.proj 7 0 e10178)
private abbrev e10180 : Expr := (Expr.app e10179 e4972)
private abbrev e10181 : Expr := (Expr.app e10180 e6069)
private abbrev e10216 : Expr := (Expr.pi e10171 e9966)
private abbrev e6070 : Expr := (Expr.app e5766 e6069)
private abbrev e10177 : Expr := (Expr.lam e10171 e6070)
private abbrev e10217 : Expr := (Expr.pi e6063 e10216)
private abbrev e6065 : Expr := (Expr.app e5766 e7)
private abbrev e10175 : Expr := (Expr.lam e10171 e6065)
private abbrev e10176 : Expr := (Expr.lam e6063 e10175)
private abbrev e6051 : Expr := (Expr.app e6050 e445)
private abbrev e6052 : Expr := (Expr.app e578 e6051)
private abbrev e6053 : Expr := (Expr.app e6052 e636)
private abbrev e10218 : Expr := (Expr.pi e10171 e9993)
private abbrev e10219 : Expr := (Expr.pi e6053 e10218)
private abbrev e10220 : Expr := (Expr.pi e1 e10219)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e737 : Expr := (Expr.app e504 e7)
private abbrev e10172 : Expr := (Expr.lam e10171 e737)
private abbrev e10173 : Expr := (Expr.lam e6053 e10172)
private abbrev e10174 : Expr := (Expr.lam e1 e10173)
private abbrev e1623 : Expr := (Expr.app e1593 e38)
private abbrev e10221 : Expr := (Expr.pi e1623 e1607)
private abbrev e10222 : Expr := (Expr.pi e699 e10221)
private abbrev e10223 : Expr := (Expr.pi e1 e10222)
private abbrev e10224 : Expr := (Expr.pi e1 e10223)
private abbrev e1624 : Expr := (Expr.lam e1623 e737)
private abbrev e1625 : Expr := (Expr.lam e699 e1624)
private abbrev e1626 : Expr := (Expr.lam e1 e1625)
private abbrev e1627 : Expr := (Expr.lam e1 e1626)
private abbrev e6599 : Expr := (Expr.app e6050 e5)
private abbrev e6600 : Expr := (Expr.app e578 e6599)
private abbrev e6601 : Expr := (Expr.app e6600 e636)
private abbrev e10234 : Expr := (Expr.app e6050 e38)
private abbrev e10235 : Expr := (Expr.app e578 e10234)
private abbrev e10236 : Expr := (Expr.app e10235 e636)
private abbrev e10237 : Expr := (Expr.pi e10171 e10236)
private abbrev e10238 : Expr := (Expr.lam e6601 e10237)
private abbrev e10239 : Expr := (Expr.lam e1 e10238)
private abbrev e10225 : Expr := (Expr.app e1611 e4967)
private abbrev e10240 : Expr := (Expr.app e10239 e4974)
private abbrev e10230 : Expr := (Expr.app e10225 e4974)
private abbrev e5887 : Expr := (Expr.app e37 e4974)
private abbrev e10241 : Expr := (Expr.app e6050 e5887)
private abbrev e10242 : Expr := (Expr.app e578 e10241)
private abbrev e10243 : Expr := (Expr.app e10242 e636)
private abbrev e10244 : Expr := (Expr.pi e10171 e10243)
private abbrev e10245 : Expr := (Expr.lam e6063 e10244)
private abbrev e10246 : Expr := (Expr.app e10245 e6069)
private abbrev e10233 : Expr := (Expr.app e10230 e6069)
private abbrev e10249 : Expr := (Expr.app e6168 e5887)
private abbrev e10248 : Expr := (Expr.app e6163 e5887)
private abbrev e10250 : Expr := (Expr.app e6166 e5887)
private abbrev e10251 : Expr := (Expr.app e6173 e5887)
private abbrev e10252 : Expr := (Expr.app e6191 e5887)
private abbrev e10253 : Expr := (Expr.app e6281 e5887)
private abbrev e10254 : Expr := (Expr.app e6286 e5887)
private abbrev e10255 : Expr := (Expr.app e6299 e5887)
private abbrev e10256 : Expr := (Expr.app e6289 e5887)
private abbrev e10257 : Expr := (Expr.app e10256 e638)
private abbrev e10258 : Expr := (Expr.app e10257 e643)
private abbrev e10259 : Expr := (Expr.app e10258 e649)
private abbrev e10260 : Expr := (Expr.app e10259 e6266)
private abbrev e10261 : Expr := (Expr.app e6322 e5887)
private abbrev e10262 : Expr := (Expr.app e10261 e638)
private abbrev e10263 : Expr := (Expr.app e10262 e643)
private abbrev e10264 : Expr := (Expr.app e10263 e649)
private abbrev e10265 : Expr := (Expr.app e10264 e6266)
private abbrev e10266 : Expr := (Expr.app e6364 e5887)
private abbrev e10267 : Expr := (Expr.app e6338 e5887)
private abbrev e10268 : Expr := (Expr.lam e1 e10267)
private abbrev e10269 : Expr := (Expr.app e1971 e10268)
private abbrev e10270 : Expr := (Expr.app e10269 e4967)
private abbrev e10271 : Expr := (Expr.app e8 e5887)
private abbrev e10272 : Expr := (Expr.app e10270 e10271)
private abbrev e10273 : Expr := (Expr.app e6346 e5887)
private abbrev e10274 : Expr := (Expr.app e10273 e341)
private abbrev e10275 : Expr := (Expr.app e10274 e617)
private abbrev e10276 : Expr := (Expr.lam e1 e10275)
private abbrev e10277 : Expr := (Expr.app e10272 e10276)
private abbrev e10278 : Expr := (Expr.lam e6337 e10277)
private abbrev e10279 : Expr := (Expr.lam e6333 e10278)
private abbrev e10280 : Expr := (Expr.lam e6330 e10279)
private abbrev e10281 : Expr := (Expr.app e10280 e638)
private abbrev e10282 : Expr := (Expr.app e638 e5887)
private abbrev e10283 : Expr := (Expr.app e10270 e10282)
private abbrev e10284 : Expr := (Expr.app e10283 e10276)
private abbrev e10285 : Expr := (Expr.lam e6337 e10284)
private abbrev e10286 : Expr := (Expr.lam e6333 e10285)
private abbrev e10287 : Expr := (Expr.app e10286 e643)
private abbrev e10288 : Expr := (Expr.app e10273 e6387)
private abbrev e10289 : Expr := (Expr.app e10288 e617)
private abbrev e10290 : Expr := (Expr.lam e1 e10289)
private abbrev e10291 : Expr := (Expr.app e10283 e10290)
private abbrev e10292 : Expr := (Expr.lam e6337 e10291)
private abbrev e10293 : Expr := (Expr.app e10292 e649)
private abbrev e10294 : Expr := (Expr.app e10288 e6396)
private abbrev e10295 : Expr := (Expr.lam e1 e10294)
private abbrev e10296 : Expr := (Expr.app e10283 e10295)
private abbrev e10297 : Expr := (Expr.app e10296 e6266)
private abbrev e10298 : Expr := (Expr.app e5698 e10268)
private abbrev e10299 : Expr := (Expr.app e10298 e4967)
private abbrev e10300 : Expr := (Expr.app e10299 e10282)
private abbrev e10301 : Expr := (Expr.app e10300 e10295)
private abbrev e10302 : Expr := (Expr.app e10301 e6266)
private abbrev e10303 : Expr := (Expr.app e10268 e339)
private abbrev e10304 : Expr := (Expr.app e10268 e445)
private abbrev e10305 : Expr := (Expr.pi e1 e10304)
private abbrev e10306 : Expr := (Expr.app e5450 e10268)
private abbrev e10307 : Expr := (Expr.app e10306 e7)
private abbrev e10308 : Expr := (Expr.app e10268 e5)
private abbrev e10309 : Expr := (Expr.lam e10308 e90)
private abbrev e10310 : Expr := (Expr.lam e1 e10309)
private abbrev e10311 : Expr := (Expr.app e10307 e10310)
private abbrev e10312 : Expr := (Expr.app e10311 e8)
private abbrev e10313 : Expr := (Expr.lam e10305 e10312)
private abbrev e10314 : Expr := (Expr.lam e10303 e10313)
private abbrev e10315 : Expr := (Expr.lam e1 e10314)
private abbrev e10316 : Expr := (Expr.app e10315 e4967)
private abbrev e10317 : Expr := (Expr.app e10311 e4967)
private abbrev e10318 : Expr := (Expr.lam e10305 e10317)
private abbrev e10319 : Expr := (Expr.lam e10303 e10318)
private abbrev e10320 : Expr := (Expr.app e10319 e10282)
private abbrev e10321 : Expr := (Expr.app e10306 e10282)
private abbrev e10322 : Expr := (Expr.app e10321 e10310)
private abbrev e10323 : Expr := (Expr.app e10322 e4967)
private abbrev e10324 : Expr := (Expr.lam e10305 e10323)
private abbrev e10325 : Expr := (Expr.app e10324 e10295)
private abbrev e10326 : Expr := (Expr.app e10295 e7)
private abbrev e10327 : Expr := (Expr.lam e10308 e10326)
private abbrev e10328 : Expr := (Expr.lam e1 e10327)
private abbrev e10329 : Expr := (Expr.app e10321 e10328)
private abbrev e10330 : Expr := (Expr.app e10329 e4967)
private abbrev e10331 : Expr := (Expr.app e5559 e10268)
private abbrev e10332 : Expr := (Expr.app e10331 e10282)
private abbrev e10333 : Expr := (Expr.app e10332 e10328)
private abbrev e10334 : Expr := (Expr.app e10333 e4964)
private abbrev e10335 : Expr := (Expr.app e10268 e40)
private abbrev e10336 : Expr := (Expr.pi e10308 e10335)
private abbrev e10337 : Expr := (Expr.pi e1 e10336)
private abbrev e10338 : Expr := (Expr.app e10306 e8)
private abbrev e10339 : Expr := (Expr.app e10338 e7)
private abbrev e10340 : Expr := (Expr.app e10339 e5)
private abbrev e10341 : Expr := (Expr.app e771 e10340)
private abbrev e10342 : Expr := (Expr.lam e1 e10341)
private abbrev e10343 : Expr := (Expr.lam e10337 e10342)
private abbrev e10344 : Expr := (Expr.lam e10303 e10343)
private abbrev e10345 : Expr := (Expr.app e10344 e10282)
private abbrev e10346 : Expr := (Expr.app e10321 e7)
private abbrev e10347 : Expr := (Expr.app e10346 e5)
private abbrev e10348 : Expr := (Expr.app e771 e10347)
private abbrev e10349 : Expr := (Expr.lam e1 e10348)
private abbrev e10350 : Expr := (Expr.lam e10337 e10349)
private abbrev e10351 : Expr := (Expr.app e10350 e10328)
private abbrev e10352 : Expr := (Expr.app e10328 e5)
private abbrev e10353 : Expr := (Expr.app e10329 e5)
private abbrev e10354 : Expr := (Expr.app e10352 e10353)
private abbrev e10355 : Expr := (Expr.lam e1 e10354)
private abbrev e10356 : Expr := (Expr.app e10355 e4964)
private abbrev e10357 : Expr := (Expr.app e10328 e4964)
private abbrev e10358 : Expr := (Expr.app e10329 e4964)
private abbrev e10359 : Expr := (Expr.app e10357 e10358)
private abbrev e10360 : Expr := (Expr.app e10268 e4964)
private abbrev e10361 : Expr := (Expr.app e10295 e4964)
private abbrev e10362 : Expr := (Expr.lam e10360 e10361)
private abbrev e10363 : Expr := (Expr.app e10362 e10358)
private abbrev e10364 : Expr := (Expr.app e6470 e5887)
private abbrev e10365 : Expr := (Expr.app e10364 e6472)
private abbrev e10366 : Expr := (Expr.app e10365 e6476)
private abbrev e10367 : Expr := (Expr.app e10366 e6266)
private abbrev e10368 : Expr := (Expr.app e6479 e5887)
private abbrev e10369 : Expr := (Expr.app e10368 e6472)
private abbrev e10370 : Expr := (Expr.app e10369 e6476)
private abbrev e10371 : Expr := (Expr.app e10370 e6266)
private abbrev e10372 : Expr := (Expr.app e6496 e5887)
private abbrev e10373 : Expr := (Expr.app e6492 e5887)
private abbrev e10374 : Expr := (Expr.lam e6486 e10373)
private abbrev e10375 : Expr := (Expr.lam e6484 e10374)
private abbrev e10376 : Expr := (Expr.app e10375 e6472)
private abbrev e10377 : Expr := (Expr.app e6503 e5887)
private abbrev e10378 : Expr := (Expr.lam e6486 e10377)
private abbrev e10379 : Expr := (Expr.app e10378 e6476)
private abbrev e10380 : Expr := (Expr.app e6510 e5887)
private abbrev e10381 : Expr := (Expr.app e6514 e4974)
private abbrev e10382 : Expr := (Expr.app e6536 e4974)
private abbrev e10383 : Expr := (Expr.app e6509 e4974)
private abbrev e10384 : Expr := (Expr.app e10383 e6511)
private abbrev e10385 : Expr := (Expr.app e6469 e4974)
private abbrev e10386 : Expr := (Expr.app e6476 e4974)
private abbrev e10387 : Expr := (Expr.lam e10385 e10386)
private abbrev e10388 : Expr := (Expr.app e10387 e6511)
private abbrev e10389 : Expr := (Expr.app e6474 e4974)
private abbrev e10390 : Expr := (Expr.app e6547 e4974)
private abbrev e10391 : Expr := (Expr.app e503 e4974)
private abbrev e10392 : Expr := (Expr.lam e6288 e10391)
private abbrev e10393 : Expr := (Expr.app e10392 e6266)
private abbrev e10394 : Expr := (Expr.app e6551 e4974)
private abbrev e10396 : Expr := (Expr.app e6558 e4974)
private abbrev e10395 : Expr := (Expr.app e6553 e4974)
private abbrev e10397 : Expr := (Expr.app e6556 e4974)
private abbrev e10398 : Expr := (Expr.app e6562 e4974)
private abbrev e10399 : Expr := (Expr.app e6571 e4974)
private abbrev e10247 : Expr := (Expr.fvar 2 e10171)
private abbrev e10231 : Expr := (Expr.app e10230 e5)
private abbrev e10232 : Expr := (Expr.pi e6063 e10231)
private abbrev e10226 : Expr := (Expr.app e10225 e40)
private abbrev e10227 : Expr := (Expr.app e10226 e5)
private abbrev e10228 : Expr := (Expr.pi e6053 e10227)
private abbrev e10229 : Expr := (Expr.pi e1 e10228)
private abbrev e9989 : Expr := (Expr.app e9988 e1627)
private abbrev e10400 : Expr := (Expr.app e9996 e5965)
private abbrev e9207 : Expr := (Expr.app e37 e5965)
private abbrev e10401 : Expr := (Expr.app e5937 e9207)
private abbrev e10402 : Expr := (Expr.app e578 e10401)
private abbrev e10403 : Expr := (Expr.app e10402 e636)
private abbrev e10404 : Expr := (Expr.pi e9957 e10403)
private abbrev e10405 : Expr := (Expr.lam e5968 e10404)
private abbrev e10406 : Expr := (Expr.app e10405 e5975)
private abbrev e9990 : Expr := (Expr.app e9989 e9968)
private abbrev e10407 : Expr := (Expr.pi e5968 e10403)
private abbrev e9982 : Expr := (Expr.app e9981 e5)
private abbrev e9983 : Expr := (Expr.app e9982 e1621)
private abbrev e9984 : Expr := (Expr.app e9983 e1627)
private abbrev e9985 : Expr := (Expr.app e9984 e9968)
private abbrev e9986 : Expr := (Expr.lam e5968 e9985)
private abbrev e9970 : Expr := (Expr.app e9969 e7)
private abbrev e9971 : Expr := (Expr.app e9970 e5)
private abbrev e9972 : Expr := (Expr.app e9971 e1621)
private abbrev e9973 : Expr := (Expr.app e9972 e1627)
private abbrev e9978 : Expr := (Expr.app e9973 e9968)
private abbrev e9979 : Expr := (Expr.lam e5940 e9978)
private abbrev e9980 : Expr := (Expr.lam e1 e9979)
private abbrev e9974 : Expr := (Expr.app e9973 e8)
private abbrev e9975 : Expr := (Expr.lam e5940 e9974)
private abbrev e9976 : Expr := (Expr.lam e1 e9975)
private abbrev e9977 : Expr := (Expr.lam e9957 e9976)
private abbrev e1613 : Expr := (Expr.app e1612 e45)
private abbrev e1614 : Expr := (Expr.app e1613 e7)
private abbrev e1615 : Expr := (Expr.app e1614 e5)
private abbrev e1622 : Expr := (Expr.app e1615 e1621)
private abbrev e1628 : Expr := (Expr.app e1622 e1627)
private abbrev e1629 : Expr := (Expr.app e1628 e8)
private abbrev e1630 : Expr := (Expr.lam e674 e1629)
private abbrev e1631 : Expr := (Expr.lam e1 e1630)
private abbrev e1632 : Expr := (Expr.lam e1594 e1631)
private abbrev e1633 : Expr := (Expr.lam e1 e1632)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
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
  c68 : G.1.constType 397 1 e1248 0
  c70 : G.1.constType 976 0 e711 0
  v26 : G.1.constValue 14 e432 0
  v27 : G.1.constValue 10 e368 0
  v32 : G.1.constValue 13 e424 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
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
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain43 : G.1.natOpClass 170 = 0
  elim43 : G.1.eliminator 170 = false
  plain46 : G.1.natOpClass 20 = 0
  elim46 : G.1.eliminator 20 = false
  plain47 : G.1.natOpClass 19 = 0
  elim47 : G.1.eliminator 19 = false
  plain48 : G.1.natOpClass 17 = 0
  elim48 : G.1.eliminator 17 = false
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 2 = 15
  class28 : G.1.natOpClass 3 = 0
  class32 : G.1.natOpClass 13 = 0
  class43 : G.1.natOpClass 170 = 0
  class45 : G.1.natOpClass 21 = 9
  class48 : G.1.natOpClass 17 = 0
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

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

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

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2542 (s : Reads G) : Core.Check G.1 G.2 e5966 e577 :=
  baseFull (.check_app e5937 e5965 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2544 (s : Reads G) : Core.Check G.1 G.2 e5967 e1808 :=
  baseFull (.check_app e578 e5966 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2542 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5966] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2545 (s : Reads G) : Core.Check G.1 G.2 e5968 e9 :=
  baseFull (.check_app e5967 e636 e1808 e577 e9 e577 e9 (h2544 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2657 (s : Reads G) : Core.Check G.1 G.2 e5975 e5968 :=
  baseFull (.check_fvar 3 e5968 ⟨by decide, by decide⟩)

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

private theorem h2801 (s : Reads G) : Core.Check G.1 G.2 e6050 e579 :=
  baseFull (.check_app e660 e4967 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2803 (s : Reads G) : Core.Check G.1 G.2 e6061 e577 :=
  baseFull (.check_app e6050 e4974 e579 e1 e577 e1 e577 (h2801 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2805 (s : Reads G) : Core.Check G.1 G.2 e6062 e1808 :=
  baseFull (.check_app e578 e6061 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h2803 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6061] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2806 (s : Reads G) : Core.Check G.1 G.2 e6063 e9 :=
  baseFull (.check_app e6062 e636 e1808 e577 e9 e577 e9 (h2805 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2850 (s : Reads G) : Core.Red G.1 G.2 e574 e6090 :=
  baseFull (.red_delta 10 1 0 [Level.zero] e368 e338 e6090 rfl s.plain27 s.elim27 s.v27 s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h2913 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4964 true :=
  baseFull (.stuck_fvar e4964 e1 0 [] (by decide) (Spine.spine_head e4964 (fun _ _ h => nomatch h)))

private theorem h2914 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4967 false :=
  baseFull (.stuck_succ 2 e4964 e4964 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h2913 s))

private theorem h2915 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4967 e4964 :=
  baseFull (.nat_safe_stuck e37 e4964 (h2914 s) ⟨by decide, by decide⟩)

private theorem h2944 (s : Reads G) : Core.Red G.1 G.2 e6113 e6128 :=
  baseFull (.red_beta e6103 e6111 e6079 e6128 (by exact plugCorrect [e6079] rfl e6111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2945 (s : Reads G) : Core.Red G.1 G.2 e6114 e6129 :=
  baseFull (.red_app e6113 e6128 e5460 (h2944 s) ⟨by decide, by decide⟩)

private theorem h2960 (s : Reads G) : Core.Red G.1 G.2 e6129 e6134 :=
  baseFull (.red_beta e6117 e6127 e5460 e6134 (by exact plugCorrect [e5460] rfl e6127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2961 (s : Reads G) : Core.Red G.1 G.2 e6114 e6134 :=
  baseFull (.red_trans e6114 e6129 e6134 (h2945 s) (h2960 s) ⟨by decide, by decide⟩)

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
  baseFull (.defeq_red_ev e6574 e6266 e6266 e6266 e6266 e6266 e6266 e6266 Level.zero true true false false (h3972 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,positiveLiteral,Expr.fvb]⟩) (fun _ => h3978 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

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
  baseFull (.defeq_app_ev e6571 e4972 e6551 e4972 e6572 e6552 true true (fun _ => h3992 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]⟩, (fun _ => h3996 s), (fun _ => h3999 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h4001 (s : Reads G) : Core.DefEq G.1 G.2 e6563 e6552 true :=
  baseFull (.defeq_red e6563 e6572 e6552 true true true (h3959 s) (fun _ => h4000 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4002 (s : Reads G) : Core.DefEq G.1 G.2 e6560 e6552 true :=
  baseFull (.defeq_red e6560 e6563 e6552 true true true (h3943 s) (fun _ => h4001 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4003 (s : Reads G) : Core.DefEq G.1 G.2 e6554 e6552 true :=
  baseFull (.defeq_red e6554 e6560 e6552 true true true (h3940 s) (fun _ => h4002 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4004 (s : Reads G) : Core.DefEq G.1 G.2 e5946 e6552 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e5946 e6552 e6552 e6552 [e4964,e4972] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => relax (h4003 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]) (fun _ => h3999 s) ⟨by decide,by decide,.inl rfl⟩)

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
  baseFull (.defeq_delta_nat 21 0 e659 e580 e6061 e5946 e5946 e5946 [e4967,e4974] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => h4017 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h4025 (s : Reads G) : Core.DefEq G.1 G.2 e6062 e5947 false :=
  baseFull (.defeq_app e578 e6061 e578 e5946 false false (fun h => (h rfl).elim) (fun _ => h4018 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e6061]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h4030 (s : Reads G) : Core.DefEq G.1 G.2 e6063 e5948 false :=
  baseFull (.defeq_app e6062 e636 e5947 e636 false false (fun _ => h4025 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e6061,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e5946,e636]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e684 e8877 :=
  baseFull (.red_app e538 e5530 e683 (h1383 s) ⟨by decide, by decide⟩)

private theorem h9947 (s : Reads G) : Core.Red G.1 G.2 e686 e8878 :=
  baseFull (.red_app e684 e8877 e685 (h9946 s) ⟨by decide, by decide⟩)

private theorem h9948 (s : Reads G) : Core.Red G.1 G.2 e8877 e8879 :=
  baseFull (.red_app e5530 e5534 e683 (h1389 s) ⟨by decide, by decide⟩)

private theorem h9951 (s : Reads G) : Core.Red G.1 G.2 e8879 e8880 :=
  baseFull (.red_beta e1 e5533 e683 e8880 (by exact plugCorrect [e683] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9952 (s : Reads G) : Core.Red G.1 G.2 e8877 e8880 :=
  baseFull (.red_trans e8877 e8879 e8880 (h9948 s) (h9951 s) ⟨by decide, by decide⟩)

private theorem h9953 (s : Reads G) : Core.Red G.1 G.2 e8878 e8881 :=
  baseFull (.red_app e8877 e8880 e685 (h9952 s) ⟨by decide, by decide⟩)

private theorem h9957 (s : Reads G) : Core.Red G.1 G.2 e8881 e8882 :=
  baseFull (.red_beta e6030 e533 e685 e8882 (by exact plugCorrect [e685] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9959 (s : Reads G) : Core.Red G.1 G.2 e685 e8883 :=
  baseFull (.red_app e555 e554 e683 (h1401 s) ⟨by decide, by decide⟩)

private theorem h9963 (s : Reads G) : Core.Red G.1 G.2 e8883 e8885 :=
  baseFull (.red_beta e1 e553 e683 e8885 (by exact plugCorrect [e683] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9964 (s : Reads G) : Core.Red G.1 G.2 e685 e8885 :=
  baseFull (.red_trans e685 e8883 e8885 (h9959 s) (h9963 s) ⟨by decide, by decide⟩)

private theorem h9968 (s : Reads G) : Core.Red G.1 G.2 e8882 e683 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e685 e8885 e683 (.inr (h9964 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e683,e683],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e683,e683],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h10129 (s : Reads G) : Core.Check G.1 G.2 e1313 e8810 :=
  baseFull (.check_const 397 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c68 (by lv) ⟨by decide, by decide⟩)

private theorem h10136 (s : Reads G) : Core.Check G.1 G.2 e1314 e8927 :=
  baseFull (.check_app e1313 e577 e8810 e0 e8809 e0 e8927 (h10129 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e577] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10161 (s : Reads G) : Core.Red G.1 G.2 e8881 e683 :=
  baseFull (.red_trans e8881 e8882 e683 (h9957 s) (h9968 s) ⟨by decide, by decide⟩)

private theorem h10162 (s : Reads G) : Core.Red G.1 G.2 e8878 e683 :=
  baseFull (.red_trans e8878 e8881 e683 (h9953 s) (h10161 s) ⟨by decide, by decide⟩)

private theorem h10163 (s : Reads G) : Core.Red G.1 G.2 e686 e683 :=
  baseFull (.red_trans e686 e8878 e683 (h9947 s) (h10162 s) ⟨by decide, by decide⟩)

private theorem h10414 (s : Reads G) : Core.Red G.1 G.2 e9006 e9035 :=
  baseFull (.red_app e1971 e5698 e9005 (h1765 s) ⟨by decide, by decide⟩)

private theorem h10446 (s : Reads G) : Core.Red G.1 G.2 e9035 e9052 :=
  baseFull (.red_beta e5415 e5697 e9005 e9052 (by exact plugCorrect [e9005] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12954 (s : Reads G) : Core.Check G.1 G.2 e9964 e577 :=
  baseFull (.check_app e5937 e4974 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12956 (s : Reads G) : Core.Check G.1 G.2 e9965 e1808 :=
  baseFull (.check_app e578 e9964 e4145 e577 e1808 e577 e1808 (h2475 s) (.inl rfl) (h12954 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9964] rfl e1808 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12957 (s : Reads G) : Core.Check G.1 G.2 e9966 e9 :=
  baseFull (.check_app e9965 e636 e1808 e577 e9 e577 e9 (h12956 s) (.inl rfl) (h2485 s) (fun h => (h rfl).elim) (by exact plugCorrect [e636] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12958 (s : Reads G) : Core.Check G.1 G.2 e9967 e9 :=
  baseFull (.check_pi e5948 e9966 e9966 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5951] rfl e9966 0 (by decide)) (h2487 s) (.inl rfl) (h12957 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12959 (s : Reads G) : Core.Check G.1 G.2 e9962 e9 :=
  baseFull (.check_pi e1 e9961 e9967 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e9961 0 (by decide)) (h1 s) (.inl rfl) (h12958 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12960 (s : Reads G) : Core.Check G.1 G.2 e1592 e28 :=
  baseFull (.check_lam e1 e1591 e9962 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1591 0 (by decide)) (h1 s) (.inl rfl) (h12959 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12962 (s : Reads G) : Core.Check G.1 G.2 e1593 e5415 :=
  baseFull (.check_app e574 e1592 e5945 e28 e5415 e28 e5415 (h2445 s) (.inl rfl) (h12960 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1592] rfl e5415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12963 (s : Reads G) : Core.Check G.1 G.2 e9957 e0 :=
  baseFull (.check_app e1593 e4964 e5415 e1 e0 e1 e0 (h12962 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12965 (s : Reads G) : Core.Check G.1 G.2 e9963 e9 :=
  baseFull (.check_pi e9957 e9962 e9962 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e9968] rfl e9962 0 (by decide)) (h12963 s) (.inl rfl) (h12959 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12966 (s : Reads G) : Core.Check G.1 G.2 e1602 e9 :=
  baseFull (.check_pi e1 e1601 e9963 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e1601 0 (by decide)) (h1 s) (.inl rfl) (h12965 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h13005 (s : Reads G) : Core.Check G.1 G.2 e1603 e711 :=
  baseFull (.check_const 976 0 0 [] e711 e711 rfl s.c70 (by lv) ⟨by decide, by decide⟩)

private theorem h13025 (s : Reads G) : Core.Check G.1 G.2 e9997 e9 :=
  baseFull (.check_pi e9957 e9966 e9966 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e9999] rfl e9966 0 (by decide)) (h12963 s) (.inl rfl) (h12957 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h13026 (s : Reads G) : Core.Check G.1 G.2 e9998 e5987 :=
  baseFull (.check_lam e5948 e9997 e9997 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e5951] rfl e9997 0 (by decide)) (h2487 s) (.inl rfl) (h13025 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13027 (s : Reads G) : Core.Check G.1 G.2 e9996 e5989 :=
  baseFull (.check_lam e1 e9995 e9998 e5987 e5988 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e9995 0 (by decide)) (h1 s) (.inl rfl) (h13026 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13028 (s : Reads G) : Core.Check G.1 G.2 e1611 e682 :=
  baseFull (.check_lam e1 e1610 e9996 e5989 e681 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1610 0 (by decide)) (h1 s) (.inl rfl) (h13027 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13068 (s : Reads G) : Core.Check G.1 G.2 e1612 e10018 :=
  baseFull (.check_app e1603 e1611 e711 e682 e710 e682 e10018 (h13005 s) (.inl rfl) (h13028 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1611] rfl e710 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13079 (s : Reads G) : Core.Check G.1 G.2 e9969 e10025 :=
  baseFull (.check_app e1612 e4964 e10018 e1 e10017 e1 e10025 (h13068 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e10017 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13088 (s : Reads G) : Core.Check G.1 G.2 e9981 e10030 :=
  baseFull (.check_app e9969 e5965 e10025 e1 e10024 e1 e10030 (h13079 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e10024 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13095 (s : Reads G) : Core.Check G.1 G.2 e9987 e10033 :=
  baseFull (.check_app e9981 e5975 e10030 e5968 e10029 e5968 e10033 (h13088 s) (.inl rfl) (h2657 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5975] rfl e10029 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13104 (s : Reads G) : Core.Check G.1 G.2 e1616 e0 :=
  baseFull (.check_app e1593 e686 e5415 e1 e0 e1 e0 (h12962 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13107 (s : Reads G) : Core.Check G.1 G.2 e10034 e577 :=
  baseFull (.check_app e687 e4967 e579 e1 e577 e1 e577 (h2687 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13113 (s : Reads G) : Core.Check G.1 G.2 e10035 e10040 :=
  baseFull (.check_app e1314 e10034 e8927 e577 e8926 e577 e10040 (h10136 s) (.inl rfl) (h13107 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10034] rfl e8926 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13115 (s : Reads G) : Core.Check G.1 G.2 e10036 e10041 :=
  baseFull (.check_lam e1616 e10035 e10035 e10040 e10040 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10038] rfl e10035 0 (by decide)) (h13104 s) (.inl rfl) (h13113 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13117 (s : Reads G) : Core.Check G.1 G.2 e10037 e10042 :=
  baseFull (.check_lam e6026 e10036 e10036 e10041 e10041 e9 1 Level.zero (by decide) (by exact plugCorrect [e6032] rfl e10036 0 (by decide)) (h2692 s) (.inl rfl) (h13115 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13125 (s : Reads G) : Core.Check G.1 G.2 e1621 e10047 :=
  baseFull (.check_lam e1 e1620 e10037 e10042 e10046 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1620 0 (by decide)) (h1 s) (.inl rfl) (h13117 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13150 (s : Reads G) : Core.Red G.1 G.2 e10000 e10055 :=
  baseFull (.red_beta e1 e1610 e686 e10055 (by exact plugCorrect [e686] rfl e1610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13151 (s : Reads G) : Core.Red G.1 G.2 e10048 e10056 :=
  baseFull (.red_app e10000 e10055 e4964 (h13150 s) ⟨by decide, by decide⟩)

private theorem h13155 (s : Reads G) : Core.Red G.1 G.2 e10056 e10059 :=
  baseFull (.red_beta e1 e10054 e4964 e10059 (by exact plugCorrect [e4964] rfl e10054 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13156 (s : Reads G) : Core.Red G.1 G.2 e10048 e10059 :=
  baseFull (.red_trans e10048 e10056 e10059 (h13151 s) (h13155 s) ⟨by decide, by decide⟩)

private theorem h13157 (s : Reads G) : Core.Red G.1 G.2 e10051 e10060 :=
  baseFull (.red_app e10048 e10059 e6032 (h13156 s) ⟨by decide, by decide⟩)

private theorem h13159 (s : Reads G) : Core.Red G.1 G.2 e10060 e10058 :=
  baseFull (.red_beta e6026 e10058 e6032 e10058 (by exact plugCorrect [e6032] rfl e10058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13160 (s : Reads G) : Core.Red G.1 G.2 e10051 e10058 :=
  baseFull (.red_trans e10051 e10060 e10058 (h13157 s) (h13159 s) ⟨by decide, by decide⟩)

private theorem h13173 (s : Reads G) : Core.Red G.1 G.2 e10061 e10066 :=
  baseFull (.red_beta e1 e658 e686 e10066 (by exact plugCorrect [e686] rfl e658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13174 (s : Reads G) : Core.Red G.1 G.2 e10062 e10067 :=
  baseFull (.red_app e10061 e10066 e4967 (h13173 s) ⟨by decide, by decide⟩)

private theorem h13177 (s : Reads G) : Core.Red G.1 G.2 e10067 e10068 :=
  baseFull (.red_beta e1 e10065 e4967 e10068 (by exact plugCorrect [e4967] rfl e10065 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13178 (s : Reads G) : Core.Red G.1 G.2 e10062 e10068 :=
  baseFull (.red_trans e10062 e10067 e10068 (h13174 s) (h13177 s) ⟨by decide, by decide⟩)

private theorem h13179 (s : Reads G) : Core.Red G.1 G.2 e10063 e10069 :=
  baseFull (.red_app e582 e6171 e686 (h3086 s) ⟨by decide, by decide⟩)

private theorem h13180 (s : Reads G) : Core.Red G.1 G.2 e10064 e10070 :=
  baseFull (.red_app e10063 e10069 e655 (h13179 s) ⟨by decide, by decide⟩)

private theorem h13181 (s : Reads G) : Core.Red G.1 G.2 e10068 e10071 :=
  baseFull (.red_app e10064 e10070 e4967 (h13180 s) ⟨by decide, by decide⟩)

private theorem h13182 (s : Reads G) : Core.Red G.1 G.2 e10069 e10072 :=
  baseFull (.red_app e6171 e6183 e686 (h3111 s) ⟨by decide, by decide⟩)

private theorem h13189 (s : Reads G) : Core.Red G.1 G.2 e10072 e10076 :=
  baseFull (.red_beta e1 e6182 e686 e10076 (by exact plugCorrect [e686] rfl e6182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13190 (s : Reads G) : Core.Red G.1 G.2 e10069 e10076 :=
  baseFull (.red_trans e10069 e10072 e10076 (h13182 s) (h13189 s) ⟨by decide, by decide⟩)

private theorem h13191 (s : Reads G) : Core.Red G.1 G.2 e10070 e10077 :=
  baseFull (.red_app e10069 e10076 e655 (h13190 s) ⟨by decide, by decide⟩)

private theorem h13195 (s : Reads G) : Core.Red G.1 G.2 e10077 e10079 :=
  baseFull (.red_beta e6177 e10075 e655 e10079 (by exact plugCorrect [e655] rfl e10075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13196 (s : Reads G) : Core.Red G.1 G.2 e10070 e10079 :=
  baseFull (.red_trans e10070 e10077 e10079 (h13191 s) (h13195 s) ⟨by decide, by decide⟩)

private theorem h13197 (s : Reads G) : Core.Red G.1 G.2 e10071 e10080 :=
  baseFull (.red_app e10070 e10079 e4967 (h13196 s) ⟨by decide, by decide⟩)

private theorem h13198 (s : Reads G) : Core.Red G.1 G.2 e10073 e10081 :=
  baseFull (.red_app e6178 e6193 e686 (h3130 s) ⟨by decide, by decide⟩)

private theorem h13199 (s : Reads G) : Core.Red G.1 G.2 e10078 e10082 :=
  baseFull (.red_app e10073 e10081 e655 (h13198 s) ⟨by decide, by decide⟩)

private theorem h13200 (s : Reads G) : Core.Red G.1 G.2 e10081 e10083 :=
  baseFull (.red_app e6193 e6219 e686 (h3180 s) ⟨by decide, by decide⟩)

private theorem h13204 (s : Reads G) : Core.Red G.1 G.2 e10083 e10085 :=
  baseFull (.red_beta e1 e6218 e686 e10085 (by exact plugCorrect [e686] rfl e6218 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13205 (s : Reads G) : Core.Red G.1 G.2 e10081 e10085 :=
  baseFull (.red_trans e10081 e10083 e10085 (h13200 s) (h13204 s) ⟨by decide, by decide⟩)

private theorem h13206 (s : Reads G) : Core.Red G.1 G.2 e10082 e10086 :=
  baseFull (.red_app e10081 e10085 e655 (h13205 s) ⟨by decide, by decide⟩)

private theorem h13209 (s : Reads G) : Core.Red G.1 G.2 e10086 e10087 :=
  baseFull (.red_beta e6177 e10084 e655 e10087 (by exact plugCorrect [e655] rfl e10084 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13210 (s : Reads G) : Core.Red G.1 G.2 e686 e339 :=
  baseFull (.red_trans e686 e683 e339 (h10163 s) (h1948 s) ⟨by decide, by decide⟩)

private theorem h13217 (s : Reads G) : Core.Red G.1 G.2 e10087 e10090 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e6199) (z := e6227) (s := e6234) (mj := e686) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h13210 s))

private theorem h13221 (s : Reads G) : Core.Red G.1 G.2 e10088 e10092 :=
  baseFull (.red_beta e5415 e5777 e6199 e10092 (by exact plugCorrect [e6199] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13222 (s : Reads G) : Core.Red G.1 G.2 e10089 e10093 :=
  baseFull (.red_app e10088 e10092 e6227 (h13221 s) ⟨by decide, by decide⟩)

private theorem h13225 (s : Reads G) : Core.Red G.1 G.2 e10093 e10094 :=
  baseFull (.red_beta e6241 e10091 e6227 e10094 (by exact plugCorrect [e6227] rfl e10091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13226 (s : Reads G) : Core.Red G.1 G.2 e10089 e10094 :=
  baseFull (.red_trans e10089 e10093 e10094 (h13222 s) (h13225 s) ⟨by decide, by decide⟩)

private theorem h13227 (s : Reads G) : Core.Red G.1 G.2 e10090 e10095 :=
  baseFull (.red_app e10089 e10094 e6234 (h13226 s) ⟨by decide, by decide⟩)

private theorem h13229 (s : Reads G) : Core.Red G.1 G.2 e10095 e6227 :=
  baseFull (.red_beta e6245 e6227 e6234 e6227 (by exact plugCorrect [e6234] rfl e6227 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13230 (s : Reads G) : Core.Red G.1 G.2 e10090 e6227 :=
  baseFull (.red_trans e10090 e10095 e6227 (h13227 s) (h13229 s) ⟨by decide, by decide⟩)

private theorem h13231 (s : Reads G) : Core.Red G.1 G.2 e10087 e6227 :=
  baseFull (.red_trans e10087 e10090 e6227 (h13217 s) (h13230 s) ⟨by decide, by decide⟩)

private theorem h13232 (s : Reads G) : Core.Red G.1 G.2 e10086 e6227 :=
  baseFull (.red_trans e10086 e10087 e6227 (h13209 s) (h13231 s) ⟨by decide, by decide⟩)

private theorem h13233 (s : Reads G) : Core.Red G.1 G.2 e10082 e6227 :=
  baseFull (.red_trans e10082 e10086 e6227 (h13206 s) (h13232 s) ⟨by decide, by decide⟩)

private theorem h13234 (s : Reads G) : Core.Red G.1 G.2 e10078 e6227 :=
  baseFull (.red_trans e10078 e10082 e6227 (h13199 s) (h13233 s) ⟨by decide, by decide⟩)

private theorem h13241 (s : Reads G) : Core.Red G.1 G.2 e10079 e6225 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e10078 e6227 e6225 (.inr (h13234 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e6201,e5460,e6225,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e6201,e5460,e6225,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h13242 (s : Reads G) : Core.Red G.1 G.2 e10080 e10096 :=
  baseFull (.red_app e10079 e6225 e4967 (h13241 s) ⟨by decide, by decide⟩)

private theorem h13243 (s : Reads G) : Core.Red G.1 G.2 e6224 e10097 :=
  baseFull (.red_app e655 e654 e339 (h3341 s) ⟨by decide, by decide⟩)

private theorem h13244 (s : Reads G) : Core.Red G.1 G.2 e6225 e10098 :=
  baseFull (.red_app e6224 e10097 e5462 (h13243 s) ⟨by decide, by decide⟩)

private theorem h13245 (s : Reads G) : Core.Red G.1 G.2 e10096 e10099 :=
  baseFull (.red_app e6225 e10098 e4967 (h13244 s) ⟨by decide, by decide⟩)

private theorem h13261 (s : Reads G) : Core.Red G.1 G.2 e10097 e10107 :=
  baseFull (.red_beta e1 e653 e339 e10107 (by exact plugCorrect [e339] rfl e653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13262 (s : Reads G) : Core.Red G.1 G.2 e10098 e10108 :=
  baseFull (.red_app e10097 e10107 e5462 (h13261 s) ⟨by decide, by decide⟩)

private theorem h13266 (s : Reads G) : Core.Red G.1 G.2 e10108 e10110 :=
  baseFull (.red_beta e635 e10106 e5462 e10110 (by exact plugCorrect [e5462] rfl e10106 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13267 (s : Reads G) : Core.Red G.1 G.2 e10098 e10110 :=
  baseFull (.red_trans e10098 e10108 e10110 (h13262 s) (h13266 s) ⟨by decide, by decide⟩)

private theorem h13268 (s : Reads G) : Core.Red G.1 G.2 e10099 e10111 :=
  baseFull (.red_app e10098 e10110 e4967 (h13267 s) ⟨by decide, by decide⟩)

private theorem h13276 (s : Reads G) : Core.Red G.1 G.2 e10111 e10116 :=
  baseFull (.red_beta e1 e10109 e4967 e10116 (by exact plugCorrect [e4967] rfl e10109 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13277 (s : Reads G) : Core.Red G.1 G.2 e10099 e10116 :=
  baseFull (.red_trans e10099 e10111 e10116 (h13268 s) (h13276 s) ⟨by decide, by decide⟩)

private theorem h13278 (s : Reads G) : Core.Red G.1 G.2 e10100 e10117 :=
  baseFull (.red_app e632 e6321 e339 (h3408 s) ⟨by decide, by decide⟩)

private theorem h13279 (s : Reads G) : Core.Red G.1 G.2 e10112 e10118 :=
  baseFull (.red_app e10100 e10117 e4967 (h13278 s) ⟨by decide, by decide⟩)

private theorem h13280 (s : Reads G) : Core.Red G.1 G.2 e10113 e10119 :=
  baseFull (.red_app e10112 e10118 e638 (h13279 s) ⟨by decide, by decide⟩)

private theorem h13281 (s : Reads G) : Core.Red G.1 G.2 e10114 e10120 :=
  baseFull (.red_app e10113 e10119 e643 (h13280 s) ⟨by decide, by decide⟩)

private theorem h13282 (s : Reads G) : Core.Red G.1 G.2 e10115 e10121 :=
  baseFull (.red_app e10114 e10120 e649 (h13281 s) ⟨by decide, by decide⟩)

private theorem h13283 (s : Reads G) : Core.Red G.1 G.2 e10116 e10122 :=
  baseFull (.red_app e10115 e10121 e5462 (h13282 s) ⟨by decide, by decide⟩)

private theorem h13284 (s : Reads G) : Core.Red G.1 G.2 e10117 e10123 :=
  baseFull (.red_app e6321 e6356 e339 (h3473 s) ⟨by decide, by decide⟩)

private theorem h13299 (s : Reads G) : Core.Red G.1 G.2 e10123 e10130 :=
  baseFull (.red_beta e1 e6355 e339 e10130 (by exact plugCorrect [e339] rfl e6355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13300 (s : Reads G) : Core.Red G.1 G.2 e10117 e10130 :=
  baseFull (.red_trans e10117 e10123 e10130 (h13284 s) (h13299 s) ⟨by decide, by decide⟩)

private theorem h13301 (s : Reads G) : Core.Red G.1 G.2 e10118 e10131 :=
  baseFull (.red_app e10117 e10130 e4967 (h13300 s) ⟨by decide, by decide⟩)

private theorem h13309 (s : Reads G) : Core.Red G.1 G.2 e10131 e10137 :=
  baseFull (.red_beta e1 e10129 e4967 e10137 (by exact plugCorrect [e4967] rfl e10129 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13310 (s : Reads G) : Core.Red G.1 G.2 e10118 e10137 :=
  baseFull (.red_trans e10118 e10131 e10137 (h13301 s) (h13309 s) ⟨by decide, by decide⟩)

private theorem h13311 (s : Reads G) : Core.Red G.1 G.2 e10119 e10138 :=
  baseFull (.red_app e10118 e10137 e638 (h13310 s) ⟨by decide, by decide⟩)

private theorem h13317 (s : Reads G) : Core.Red G.1 G.2 e10138 e10142 :=
  baseFull (.red_beta e6330 e10136 e638 e10142 (by exact plugCorrect [e638] rfl e10136 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13318 (s : Reads G) : Core.Red G.1 G.2 e10119 e10142 :=
  baseFull (.red_trans e10119 e10138 e10142 (h13311 s) (h13317 s) ⟨by decide, by decide⟩)

private theorem h13319 (s : Reads G) : Core.Red G.1 G.2 e10120 e10143 :=
  baseFull (.red_app e10119 e10142 e643 (h13318 s) ⟨by decide, by decide⟩)

private theorem h13323 (s : Reads G) : Core.Red G.1 G.2 e10143 e10145 :=
  baseFull (.red_beta e6333 e10141 e643 e10145 (by exact plugCorrect [e643] rfl e10141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13324 (s : Reads G) : Core.Red G.1 G.2 e10120 e10145 :=
  baseFull (.red_trans e10120 e10143 e10145 (h13319 s) (h13323 s) ⟨by decide, by decide⟩)

private theorem h13325 (s : Reads G) : Core.Red G.1 G.2 e10121 e10146 :=
  baseFull (.red_app e10120 e10145 e649 (h13324 s) ⟨by decide, by decide⟩)

private theorem h13328 (s : Reads G) : Core.Red G.1 G.2 e10146 e10147 :=
  baseFull (.red_beta e6337 e10144 e649 e10147 (by exact plugCorrect [e649] rfl e10144 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13329 (s : Reads G) : Core.Red G.1 G.2 e10121 e10147 :=
  baseFull (.red_trans e10121 e10146 e10147 (h13325 s) (h13328 s) ⟨by decide, by decide⟩)

private theorem h13330 (s : Reads G) : Core.Red G.1 G.2 e10122 e10148 :=
  baseFull (.red_app e10121 e10147 e5462 (h13329 s) ⟨by decide, by decide⟩)

private theorem h13331 (s : Reads G) : Core.Red G.1 G.2 e10132 e10149 :=
  baseFull (.red_app e9006 e9035 e339 (h10414 s) ⟨by decide, by decide⟩)

private theorem h13332 (s : Reads G) : Core.Red G.1 G.2 e10139 e10150 :=
  baseFull (.red_app e10132 e10149 e9019 (h13331 s) ⟨by decide, by decide⟩)

private theorem h13333 (s : Reads G) : Core.Red G.1 G.2 e10147 e10151 :=
  baseFull (.red_app e10139 e10150 e9032 (h13332 s) ⟨by decide, by decide⟩)

private theorem h13334 (s : Reads G) : Core.Red G.1 G.2 e10148 e10152 :=
  baseFull (.red_app e10147 e10151 e5462 (h13333 s) ⟨by decide, by decide⟩)

private theorem h13335 (s : Reads G) : Core.Red G.1 G.2 e10149 e10153 :=
  baseFull (.red_app e9035 e9052 e339 (h10446 s) ⟨by decide, by decide⟩)

private theorem h13342 (s : Reads G) : Core.Red G.1 G.2 e10153 e10156 :=
  baseFull (.red_beta e1 e9051 e339 e10156 (by exact plugCorrect [e339] rfl e9051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13343 (s : Reads G) : Core.Red G.1 G.2 e10149 e10156 :=
  baseFull (.red_trans e10149 e10153 e10156 (h13335 s) (h13342 s) ⟨by decide, by decide⟩)

private theorem h13344 (s : Reads G) : Core.Red G.1 G.2 e10150 e10157 :=
  baseFull (.red_app e10149 e10156 e9019 (h13343 s) ⟨by decide, by decide⟩)

private theorem h13348 (s : Reads G) : Core.Red G.1 G.2 e10157 e10159 :=
  baseFull (.red_beta e9040 e10155 e9019 e10159 (by exact plugCorrect [e9019] rfl e10155 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13349 (s : Reads G) : Core.Red G.1 G.2 e10150 e10159 :=
  baseFull (.red_trans e10150 e10157 e10159 (h13344 s) (h13348 s) ⟨by decide, by decide⟩)

private theorem h13350 (s : Reads G) : Core.Red G.1 G.2 e10151 e10160 :=
  baseFull (.red_app e10150 e10159 e9032 (h13349 s) ⟨by decide, by decide⟩)

private theorem h13353 (s : Reads G) : Core.Red G.1 G.2 e10160 e10161 :=
  baseFull (.red_beta e9042 e10158 e9032 e10161 (by exact plugCorrect [e9032] rfl e10158 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13360 (s : Reads G) : Core.Red G.1 G.2 e10161 e10164 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e9005) (z := e9019) (s := e9065) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h13364 (s : Reads G) : Core.Red G.1 G.2 e10162 e10166 :=
  baseFull (.red_beta e5415 e5777 e9005 e10166 (by exact plugCorrect [e9005] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13365 (s : Reads G) : Core.Red G.1 G.2 e10163 e10167 :=
  baseFull (.red_app e10162 e10166 e9019 (h13364 s) ⟨by decide, by decide⟩)

private theorem h13367 (s : Reads G) : Core.Red G.1 G.2 e10167 e10168 :=
  baseFull (.red_beta e9040 e10165 e9019 e10168 (by exact plugCorrect [e9019] rfl e10165 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13368 (s : Reads G) : Core.Red G.1 G.2 e10163 e10168 :=
  baseFull (.red_trans e10163 e10167 e10168 (h13365 s) (h13367 s) ⟨by decide, by decide⟩)

private theorem h13369 (s : Reads G) : Core.Red G.1 G.2 e10164 e10169 :=
  baseFull (.red_app e10163 e10168 e9065 (h13368 s) ⟨by decide, by decide⟩)

private theorem h13371 (s : Reads G) : Core.Red G.1 G.2 e10169 e9019 :=
  baseFull (.red_beta e9074 e9019 e9065 e9019 (by exact plugCorrect [e9065] rfl e9019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13373 (s : Reads G) : Core.Red G.1 G.2 e9019 e637 :=
  baseFull (.red_beta e1 e637 e4967 e637 (by exact plugCorrect [e4967] rfl e637 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13374 (s : Reads G) : Core.Red G.1 G.2 e10169 e637 :=
  baseFull (.red_trans e10169 e9019 e637 (h13371 s) (h13373 s) ⟨by decide, by decide⟩)

private theorem h13375 (s : Reads G) : Core.Red G.1 G.2 e10164 e637 :=
  baseFull (.red_trans e10164 e10169 e637 (h13369 s) (h13374 s) ⟨by decide, by decide⟩)

private theorem h13376 (s : Reads G) : Core.Red G.1 G.2 e10161 e637 :=
  baseFull (.red_trans e10161 e10164 e637 (h13360 s) (h13375 s) ⟨by decide, by decide⟩)

private theorem h13377 (s : Reads G) : Core.Red G.1 G.2 e10160 e637 :=
  baseFull (.red_trans e10160 e10161 e637 (h13353 s) (h13376 s) ⟨by decide, by decide⟩)

private theorem h13378 (s : Reads G) : Core.Red G.1 G.2 e10151 e637 :=
  baseFull (.red_trans e10151 e10160 e637 (h13350 s) (h13377 s) ⟨by decide, by decide⟩)

private theorem h13379 (s : Reads G) : Core.Red G.1 G.2 e10152 e10170 :=
  baseFull (.red_app e10151 e637 e5462 (h13378 s) ⟨by decide, by decide⟩)

private theorem h13381 (s : Reads G) : Core.Red G.1 G.2 e10170 e636 :=
  baseFull (.red_beta e635 e636 e5462 e636 (by exact plugCorrect [e5462] rfl e636 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13382 (s : Reads G) : Core.Red G.1 G.2 e10152 e636 :=
  baseFull (.red_trans e10152 e10170 e636 (h13379 s) (h13381 s) ⟨by decide, by decide⟩)

private theorem h13383 (s : Reads G) : Core.DefEq G.1 G.2 e10152 e636 true :=
  baseFull (.defeq_red e10152 e636 e636 true true false (h13382 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 17 [] []) s.elim48 s.plain48) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13384 (s : Reads G) : Core.DefEq G.1 G.2 e10148 e636 true :=
  baseFull (.defeq_red e10148 e10152 e636 true true true (h13334 s) (fun _ => h13383 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13385 (s : Reads G) : Core.DefEq G.1 G.2 e10122 e636 true :=
  baseFull (.defeq_red e10122 e10148 e636 true true true (h13330 s) (fun _ => h13384 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13386 (s : Reads G) : Core.DefEq G.1 G.2 e10116 e636 true :=
  baseFull (.defeq_red e10116 e10122 e636 true true true (h13283 s) (fun _ => h13385 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13387 (s : Reads G) : Core.DefEq G.1 G.2 e10099 e636 true :=
  baseFull (.defeq_red e10099 e10116 e636 true true true (h13277 s) (fun _ => h13386 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13388 (s : Reads G) : Core.DefEq G.1 G.2 e10096 e636 true :=
  baseFull (.defeq_red e10096 e10099 e636 true true true (h13245 s) (fun _ => h13387 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13389 (s : Reads G) : Core.DefEq G.1 G.2 e10080 e636 true :=
  baseFull (.defeq_red e10080 e10096 e636 true true true (h13242 s) (fun _ => h13388 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13390 (s : Reads G) : Core.DefEq G.1 G.2 e10071 e636 true :=
  baseFull (.defeq_red e10071 e10080 e636 true true true (h13197 s) (fun _ => h13389 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13391 (s : Reads G) : Core.DefEq G.1 G.2 e10068 e636 true :=
  baseFull (.defeq_red e10068 e10071 e636 true true true (h13181 s) (fun _ => h13390 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13392 (s : Reads G) : Core.DefEq G.1 G.2 e10062 e636 true :=
  baseFull (.defeq_red e10062 e10068 e636 true true true (h13178 s) (fun _ => h13391 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13393 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e636 2 :=
  baseFull (.normal_shape e636 2 (.inr rfl) (NatAddGo.shapeConst (IotaWitness.spine 17 [] []) s.elim48 s.plain48))

private theorem h13394 (s : Reads G) : Core.DefEq G.1 G.2 e10034 e636 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e10034 e636 e636 e636 [e686,e4967] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => relax (h13392 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]) (fun _ => h13393 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13395 (s : Reads G) : Core.DefEq G.1 G.2 e636 e10034 false :=
  baseFull (.defeq_symm e636 e10034 false false (h13394 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13401 (s : Reads G) : Core.DefEq G.1 G.2 e10057 e10040 false :=
  baseFull (.defeq_app e10039 e636 e10039 e10034 false false (fun h => (h rfl).elim) (fun _ => h13395 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e10034,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e10034,e10034]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13402 (s : Reads G) : Core.DefEq G.1 G.2 e10058 e10041 false :=
  baseFull (.defeq_pi e1616 e1616 e10057 e10040 e10057 e10040 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10038] rfl e10057 0 (by decide)) (by exact plugCorrect [e10038] rfl e10040 0 (by decide)) (fun _ => h13401 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13403 (s : Reads G) : Core.DefEq G.1 G.2 e10051 e10041 false :=
  baseFull (.defeq_red e10051 e10058 e10041 false false true (h13160 s) (fun _ => h13402 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13404 (s : Reads G) : Core.DefEq G.1 G.2 e10041 e10051 false :=
  baseFull (.defeq_symm e10041 e10051 false false (h13403 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13405 (s : Reads G) : Core.DefEq G.1 G.2 e10042 e10050 false :=
  baseFull (.defeq_pi e6026 e6026 e10041 e10049 e10041 e10051 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6032] rfl e10041 0 (by decide)) (by exact plugCorrect [e6032] rfl e10049 0 (by decide)) (fun _ => h13404 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13406 (s : Reads G) : Core.DefEq G.1 G.2 e10047 e10004 false :=
  baseFull (.defeq_pi e1 e1 e10046 e10003 e10042 e10050 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e10046 0 (by decide)) (by exact plugCorrect [e4964] rfl e10003 0 (by decide)) (fun _ => h13405 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13408 (s : Reads G) : Core.Check G.1 G.2 e9988 e10032 :=
  baseFull (.check_app_open e9987 e1621 e10033 e10004 e10032 e10047 e10032 (h13095 s) (.inl rfl) (h13125 s) (fun _ => h13406 s) trivial (by exact plugCorrect [e1621] rfl e10032 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13418 (s : Reads G) : Core.Check G.1 G.2 e10171 e0 :=
  baseFull (.check_app e1593 e4967 e5415 e1 e0 e1 e0 (h12962 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13426 (s : Reads G) : Core.Check G.1 G.2 e10178 e10171 :=
  baseFull (.check_fvar 3 e10171 ⟨by decide, by decide⟩)

private theorem h13427 (s : Reads G) : Core.Red G.1 G.2 e1593 e10182 :=
  baseFull (.red_app e574 e6090 e1592 (h2850 s) ⟨by decide, by decide⟩)

private theorem h13428 (s : Reads G) : Core.Red G.1 G.2 e10171 e10183 :=
  baseFull (.red_app e1593 e10182 e4967 (h13427 s) ⟨by decide, by decide⟩)

private theorem h13447 (s : Reads G) : Core.Red G.1 G.2 e10182 e10191 :=
  baseFull (.red_beta e28 e6089 e1592 e10191 (by exact plugCorrect [e1592] rfl e6089 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13448 (s : Reads G) : Core.Red G.1 G.2 e10183 e10192 :=
  baseFull (.red_app e10182 e10191 e4967 (h13447 s) ⟨by decide, by decide⟩)

private theorem h13451 (s : Reads G) : Core.Red G.1 G.2 e10192 e10193 :=
  baseFull (.red_beta e1 e10190 e4967 e10193 (by exact plugCorrect [e4967] rfl e10190 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13460 (s : Reads G) : Core.Red G.1 G.2 e10193 e10195 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e6079) (z := e5460) (s := e10188) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h13461 (s : Reads G) : Core.Red G.1 G.2 e10194 e10196 :=
  baseFull (.red_app e6114 e6134 e10188 (h2961 s) ⟨by decide, by decide⟩)

private theorem h13472 (s : Reads G) : Core.Red G.1 G.2 e10196 e10199 :=
  baseFull (.red_beta e6121 e6133 e10188 e10199 (by exact plugCorrect [e10188] rfl e6133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13473 (s : Reads G) : Core.Red G.1 G.2 e10194 e10199 :=
  baseFull (.red_trans e10194 e10196 e10199 (h13461 s) (h13472 s) ⟨by decide, by decide⟩)

private theorem h13474 (s : Reads G) : Core.Red G.1 G.2 e10195 e10200 :=
  baseFull (.red_app e10194 e10199 e4964 (h13473 s) ⟨by decide, by decide⟩)

private theorem h13480 (s : Reads G) : Core.Red G.1 G.2 e10200 e10203 :=
  baseFull (.red_beta e1 e10198 e4964 e10203 (by exact plugCorrect [e4964] rfl e10198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13486 (s : Reads G) : Core.Red G.1 G.2 e10201 e10207 :=
  baseFull (.red_beta e1 e10187 e4964 e10207 (by exact plugCorrect [e4964] rfl e10187 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13487 (s : Reads G) : Core.Red G.1 G.2 e10203 e10208 :=
  baseFull (.red_app e10201 e10207 e10202 (h13486 s) ⟨by decide, by decide⟩)

private theorem h13492 (s : Reads G) : Core.Red G.1 G.2 e10208 e10209 :=
  baseFull (.red_beta e0 e10206 e10202 e10209 (by exact plugCorrect [e10202] rfl e10206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13493 (s : Reads G) : Core.Red G.1 G.2 e10203 e10209 :=
  baseFull (.red_trans e10203 e10208 e10209 (h13487 s) (h13492 s) ⟨by decide, by decide⟩)

private theorem h13494 (s : Reads G) : Core.Red G.1 G.2 e10200 e10209 :=
  baseFull (.red_trans e10200 e10203 e10209 (h13480 s) (h13493 s) ⟨by decide, by decide⟩)

private theorem h13495 (s : Reads G) : Core.Red G.1 G.2 e10195 e10209 :=
  baseFull (.red_trans e10195 e10200 e10209 (h13474 s) (h13494 s) ⟨by decide, by decide⟩)

private theorem h13496 (s : Reads G) : Core.Red G.1 G.2 e10193 e10209 :=
  baseFull (.red_trans e10193 e10195 e10209 (h13460 s) (h13495 s) ⟨by decide, by decide⟩)

private theorem h13497 (s : Reads G) : Core.Red G.1 G.2 e10192 e10209 :=
  baseFull (.red_trans e10192 e10193 e10209 (h13451 s) (h13496 s) ⟨by decide, by decide⟩)

private theorem h13498 (s : Reads G) : Core.Red G.1 G.2 e10183 e10209 :=
  baseFull (.red_trans e10183 e10192 e10209 (h13448 s) (h13497 s) ⟨by decide, by decide⟩)

private theorem h13499 (s : Reads G) : Core.Red G.1 G.2 e10171 e10209 :=
  baseFull (.red_trans e10171 e10183 e10209 (h13428 s) (h13498 s) ⟨by decide, by decide⟩)

private theorem h13530 (s : Reads G) : Core.Check G.1 G.2 e10179 e10204 :=
  StringListBelowAt.firstField s.proj Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_zero_r _) (.lmax_same _) rfl (a := e10204) (b := e10202) (h13426 s) (.inr (h13499 s)) rfl rfl rfl

private theorem h13531 (s : Reads G) : Core.Red G.1 G.2 e10204 e9962 :=
  baseFull (.red_beta e1 e1591 e4964 e9962 (by exact plugCorrect [e4964] rfl e1591 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13532 (s : Reads G) : Core.Check G.1 G.2 e10180 e9967 :=
  baseFull (.check_app e10179 e4972 e10204 e1 e9961 e1 e9967 (h13530 s) (.inr (h13531 s)) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9961 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13534 (s : Reads G) : Core.Check G.1 G.2 e10181 e9966 :=
  baseFull (.check_app_open e10180 e6069 e9967 e5948 e9966 e6063 e9966 (h13532 s) (.inl rfl) (h3066 s) (fun _ => h4030 s) trivial (by exact plugCorrect [e6069] rfl e9966 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13536 (s : Reads G) : Core.Check G.1 G.2 e10177 e10216 :=
  baseFull (.check_lam e10171 e6070 e10181 e9966 e9966 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10178] rfl e6070 0 (by decide)) (h13418 s) (.inl rfl) (h13534 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13538 (s : Reads G) : Core.Check G.1 G.2 e10176 e10217 :=
  baseFull (.check_lam e6063 e10175 e10177 e10216 e10216 e9 2 Level.zero (by decide) (by exact plugCorrect [e6069] rfl e10175 0 (by decide)) (h2806 s) (.inl rfl) (h13536 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13548 (s : Reads G) : Core.Check G.1 G.2 e10174 e10220 :=
  baseFull (.check_lam e1 e10173 e10176 e10217 e10219 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e10173 0 (by decide)) (h1 s) (.inl rfl) (h13538 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13561 (s : Reads G) : Core.Check G.1 G.2 e1627 e10224 :=
  baseFull (.check_lam e1 e1626 e10174 e10220 e10223 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1626 0 (by decide)) (h1 s) (.inl rfl) (h13548 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13593 (s : Reads G) : Core.Red G.1 G.2 e10225 e10239 :=
  baseFull (.red_beta e1 e1610 e4967 e10239 (by exact plugCorrect [e4967] rfl e1610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13594 (s : Reads G) : Core.Red G.1 G.2 e10230 e10240 :=
  baseFull (.red_app e10225 e10239 e4974 (h13593 s) ⟨by decide, by decide⟩)

private theorem h13604 (s : Reads G) : Core.Red G.1 G.2 e10240 e10245 :=
  baseFull (.red_beta e1 e10238 e4974 e10245 (by exact plugCorrect [e4974] rfl e10238 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13605 (s : Reads G) : Core.Red G.1 G.2 e10230 e10245 :=
  baseFull (.red_trans e10230 e10240 e10245 (h13594 s) (h13604 s) ⟨by decide, by decide⟩)

private theorem h13606 (s : Reads G) : Core.Red G.1 G.2 e10233 e10246 :=
  baseFull (.red_app e10230 e10245 e6069 (h13605 s) ⟨by decide, by decide⟩)

private theorem h13608 (s : Reads G) : Core.Red G.1 G.2 e10246 e10244 :=
  baseFull (.red_beta e6063 e10244 e6069 e10244 (by exact plugCorrect [e6069] rfl e10244 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13609 (s : Reads G) : Core.Red G.1 G.2 e10233 e10244 :=
  baseFull (.red_trans e10233 e10246 e10244 (h13606 s) (h13608 s) ⟨by decide, by decide⟩)

private theorem h13614 (s : Reads G) : Core.Red G.1 G.2 e10248 e10249 :=
  baseFull (.red_app e6163 e6168 e5887 (h3080 s) ⟨by decide, by decide⟩)

private theorem h13619 (s : Reads G) : Core.Red G.1 G.2 e10249 e10250 :=
  baseFull (.red_beta e1 e6167 e5887 e10250 (by exact plugCorrect [e5887] rfl e6167 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13620 (s : Reads G) : Core.Red G.1 G.2 e10248 e10250 :=
  baseFull (.red_trans e10248 e10249 e10250 (h13614 s) (h13619 s) ⟨by decide, by decide⟩)

private theorem h13621 (s : Reads G) : Core.Red G.1 G.2 e10250 e10251 :=
  baseFull (.red_app e6166 e6173 e5887 (h3088 s) ⟨by decide, by decide⟩)

private theorem h13622 (s : Reads G) : Core.Red G.1 G.2 e10251 e10252 :=
  baseFull (.red_app e6173 e6191 e5887 (h3128 s) ⟨by decide, by decide⟩)

private theorem h13623 (s : Reads G) : Core.Red G.1 G.2 e10252 e10253 :=
  baseFull (.red_app e6191 e6281 e5887 (h3338 s) ⟨by decide, by decide⟩)

private theorem h13624 (s : Reads G) : Core.Red G.1 G.2 e10253 e10254 :=
  baseFull (.red_app e6281 e6286 e5887 (h3343 s) ⟨by decide, by decide⟩)

private theorem h13625 (s : Reads G) : Core.Red G.1 G.2 e10254 e10255 :=
  baseFull (.red_app e6286 e6299 e5887 (h3370 s) ⟨by decide, by decide⟩)

private theorem h13636 (s : Reads G) : Core.Red G.1 G.2 e10255 e10260 :=
  baseFull (.red_beta e1 e6298 e5887 e10260 (by exact plugCorrect [e5887] rfl e6298 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13637 (s : Reads G) : Core.Red G.1 G.2 e10254 e10260 :=
  baseFull (.red_trans e10254 e10255 e10260 (h13625 s) (h13636 s) ⟨by decide, by decide⟩)

private theorem h13638 (s : Reads G) : Core.Red G.1 G.2 e10256 e10261 :=
  baseFull (.red_app e6289 e6322 e5887 (h3409 s) ⟨by decide, by decide⟩)

private theorem h13639 (s : Reads G) : Core.Red G.1 G.2 e10257 e10262 :=
  baseFull (.red_app e10256 e10261 e638 (h13638 s) ⟨by decide, by decide⟩)

private theorem h13640 (s : Reads G) : Core.Red G.1 G.2 e10258 e10263 :=
  baseFull (.red_app e10257 e10262 e643 (h13639 s) ⟨by decide, by decide⟩)

private theorem h13641 (s : Reads G) : Core.Red G.1 G.2 e10259 e10264 :=
  baseFull (.red_app e10258 e10263 e649 (h13640 s) ⟨by decide, by decide⟩)

private theorem h13642 (s : Reads G) : Core.Red G.1 G.2 e10260 e10265 :=
  baseFull (.red_app e10259 e10264 e6266 (h13641 s) ⟨by decide, by decide⟩)

private theorem h13643 (s : Reads G) : Core.Red G.1 G.2 e10261 e10266 :=
  baseFull (.red_app e6322 e6364 e5887 (h3490 s) ⟨by decide, by decide⟩)

private theorem h13671 (s : Reads G) : Core.Red G.1 G.2 e10266 e10280 :=
  baseFull (.red_beta e1 e6363 e5887 e10280 (by exact plugCorrect [e5887] rfl e6363 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13672 (s : Reads G) : Core.Red G.1 G.2 e10261 e10280 :=
  baseFull (.red_trans e10261 e10266 e10280 (h13643 s) (h13671 s) ⟨by decide, by decide⟩)

private theorem h13673 (s : Reads G) : Core.Red G.1 G.2 e10262 e10281 :=
  baseFull (.red_app e10261 e10280 e638 (h13672 s) ⟨by decide, by decide⟩)

private theorem h13682 (s : Reads G) : Core.Red G.1 G.2 e10281 e10286 :=
  baseFull (.red_beta e6330 e10279 e638 e10286 (by exact plugCorrect [e638] rfl e10279 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13683 (s : Reads G) : Core.Red G.1 G.2 e10262 e10286 :=
  baseFull (.red_trans e10262 e10281 e10286 (h13673 s) (h13682 s) ⟨by decide, by decide⟩)

private theorem h13684 (s : Reads G) : Core.Red G.1 G.2 e10263 e10287 :=
  baseFull (.red_app e10262 e10286 e643 (h13683 s) ⟨by decide, by decide⟩)

private theorem h13692 (s : Reads G) : Core.Red G.1 G.2 e10287 e10292 :=
  baseFull (.red_beta e6333 e10285 e643 e10292 (by exact plugCorrect [e643] rfl e10285 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13693 (s : Reads G) : Core.Red G.1 G.2 e10263 e10292 :=
  baseFull (.red_trans e10263 e10287 e10292 (h13684 s) (h13692 s) ⟨by decide, by decide⟩)

private theorem h13694 (s : Reads G) : Core.Red G.1 G.2 e10264 e10293 :=
  baseFull (.red_app e10263 e10292 e649 (h13693 s) ⟨by decide, by decide⟩)

private theorem h13700 (s : Reads G) : Core.Red G.1 G.2 e10293 e10296 :=
  baseFull (.red_beta e6337 e10291 e649 e10296 (by exact plugCorrect [e649] rfl e10291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13701 (s : Reads G) : Core.Red G.1 G.2 e10264 e10296 :=
  baseFull (.red_trans e10264 e10293 e10296 (h13694 s) (h13700 s) ⟨by decide, by decide⟩)

private theorem h13702 (s : Reads G) : Core.Red G.1 G.2 e10265 e10297 :=
  baseFull (.red_app e10264 e10296 e6266 (h13701 s) ⟨by decide, by decide⟩)

private theorem h13703 (s : Reads G) : Core.Red G.1 G.2 e10269 e10298 :=
  baseFull (.red_app e1971 e5698 e10268 (h1765 s) ⟨by decide, by decide⟩)

private theorem h13704 (s : Reads G) : Core.Red G.1 G.2 e10270 e10299 :=
  baseFull (.red_app e10269 e10298 e4967 (h13703 s) ⟨by decide, by decide⟩)

private theorem h13705 (s : Reads G) : Core.Red G.1 G.2 e10283 e10300 :=
  baseFull (.red_app e10270 e10299 e10282 (h13704 s) ⟨by decide, by decide⟩)

private theorem h13706 (s : Reads G) : Core.Red G.1 G.2 e10296 e10301 :=
  baseFull (.red_app e10283 e10300 e10295 (h13705 s) ⟨by decide, by decide⟩)

private theorem h13707 (s : Reads G) : Core.Red G.1 G.2 e10297 e10302 :=
  baseFull (.red_app e10296 e10301 e6266 (h13706 s) ⟨by decide, by decide⟩)

private theorem h13735 (s : Reads G) : Core.Red G.1 G.2 e10298 e10315 :=
  baseFull (.red_beta e5415 e5697 e10268 e10315 (by exact plugCorrect [e10268] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13736 (s : Reads G) : Core.Red G.1 G.2 e10299 e10316 :=
  baseFull (.red_app e10298 e10315 e4967 (h13735 s) ⟨by decide, by decide⟩)

private theorem h13743 (s : Reads G) : Core.Red G.1 G.2 e10316 e10319 :=
  baseFull (.red_beta e1 e10314 e4967 e10319 (by exact plugCorrect [e4967] rfl e10314 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13744 (s : Reads G) : Core.Red G.1 G.2 e10299 e10319 :=
  baseFull (.red_trans e10299 e10316 e10319 (h13736 s) (h13743 s) ⟨by decide, by decide⟩)

private theorem h13745 (s : Reads G) : Core.Red G.1 G.2 e10300 e10320 :=
  baseFull (.red_app e10299 e10319 e10282 (h13744 s) ⟨by decide, by decide⟩)

private theorem h13756 (s : Reads G) : Core.Red G.1 G.2 e10320 e10324 :=
  baseFull (.red_beta e10303 e10318 e10282 e10324 (by exact plugCorrect [e10282] rfl e10318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13757 (s : Reads G) : Core.Red G.1 G.2 e10300 e10324 :=
  baseFull (.red_trans e10300 e10320 e10324 (h13745 s) (h13756 s) ⟨by decide, by decide⟩)

private theorem h13758 (s : Reads G) : Core.Red G.1 G.2 e10301 e10325 :=
  baseFull (.red_app e10300 e10324 e10295 (h13757 s) ⟨by decide, by decide⟩)

private theorem h13771 (s : Reads G) : Core.Red G.1 G.2 e10325 e10330 :=
  baseFull (.red_beta e10305 e10323 e10295 e10330 (by exact plugCorrect [e10295] rfl e10323 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13784 (s : Reads G) : Core.Red G.1 G.2 e10330 e10334 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e10268) (z := e10282) (s := e10328) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h13805 (s : Reads G) : Core.Red G.1 G.2 e10331 e10344 :=
  baseFull (.red_beta e5415 e5557 e10268 e10344 (by exact plugCorrect [e10268] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13806 (s : Reads G) : Core.Red G.1 G.2 e10332 e10345 :=
  baseFull (.red_app e10331 e10344 e10282 (h13805 s) ⟨by decide, by decide⟩)

private theorem h13820 (s : Reads G) : Core.Red G.1 G.2 e10345 e10350 :=
  baseFull (.red_beta e10303 e10343 e10282 e10350 (by exact plugCorrect [e10282] rfl e10343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13821 (s : Reads G) : Core.Red G.1 G.2 e10332 e10350 :=
  baseFull (.red_trans e10332 e10345 e10350 (h13806 s) (h13820 s) ⟨by decide, by decide⟩)

private theorem h13822 (s : Reads G) : Core.Red G.1 G.2 e10333 e10351 :=
  baseFull (.red_app e10332 e10350 e10328 (h13821 s) ⟨by decide, by decide⟩)

private theorem h13833 (s : Reads G) : Core.Red G.1 G.2 e10351 e10355 :=
  baseFull (.red_beta e10337 e10349 e10328 e10355 (by exact plugCorrect [e10328] rfl e10349 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13834 (s : Reads G) : Core.Red G.1 G.2 e10333 e10355 :=
  baseFull (.red_trans e10333 e10351 e10355 (h13822 s) (h13833 s) ⟨by decide, by decide⟩)

private theorem h13835 (s : Reads G) : Core.Red G.1 G.2 e10334 e10356 :=
  baseFull (.red_app e10333 e10355 e4964 (h13834 s) ⟨by decide, by decide⟩)

private theorem h13841 (s : Reads G) : Core.Red G.1 G.2 e10356 e10359 :=
  baseFull (.red_beta e1 e10354 e4964 e10359 (by exact plugCorrect [e4964] rfl e10354 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13847 (s : Reads G) : Core.Red G.1 G.2 e10357 e10362 :=
  baseFull (.red_beta e1 e10327 e4964 e10362 (by exact plugCorrect [e4964] rfl e10327 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13848 (s : Reads G) : Core.Red G.1 G.2 e10359 e10363 :=
  baseFull (.red_app e10357 e10362 e10358 (h13847 s) ⟨by decide, by decide⟩)

private theorem h13850 (s : Reads G) : Core.Red G.1 G.2 e10363 e10361 :=
  baseFull (.red_beta e10360 e10361 e10358 e10361 (by exact plugCorrect [e10358] rfl e10361 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13855 (s : Reads G) : Core.Red G.1 G.2 e10361 e10366 :=
  baseFull (.red_beta e1 e10294 e4964 e10366 (by exact plugCorrect [e4964] rfl e10294 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13856 (s : Reads G) : Core.Red G.1 G.2 e10363 e10366 :=
  baseFull (.red_trans e10363 e10361 e10366 (h13850 s) (h13855 s) ⟨by decide, by decide⟩)

private theorem h13857 (s : Reads G) : Core.Red G.1 G.2 e10359 e10366 :=
  baseFull (.red_trans e10359 e10363 e10366 (h13848 s) (h13856 s) ⟨by decide, by decide⟩)

private theorem h13858 (s : Reads G) : Core.Red G.1 G.2 e10356 e10366 :=
  baseFull (.red_trans e10356 e10359 e10366 (h13841 s) (h13857 s) ⟨by decide, by decide⟩)

private theorem h13859 (s : Reads G) : Core.Red G.1 G.2 e10334 e10366 :=
  baseFull (.red_trans e10334 e10356 e10366 (h13835 s) (h13858 s) ⟨by decide, by decide⟩)

private theorem h13860 (s : Reads G) : Core.Red G.1 G.2 e10330 e10366 :=
  baseFull (.red_trans e10330 e10334 e10366 (h13784 s) (h13859 s) ⟨by decide, by decide⟩)

private theorem h13861 (s : Reads G) : Core.Red G.1 G.2 e10325 e10366 :=
  baseFull (.red_trans e10325 e10330 e10366 (h13771 s) (h13860 s) ⟨by decide, by decide⟩)

private theorem h13862 (s : Reads G) : Core.Red G.1 G.2 e10301 e10366 :=
  baseFull (.red_trans e10301 e10325 e10366 (h13758 s) (h13861 s) ⟨by decide, by decide⟩)

private theorem h13863 (s : Reads G) : Core.Red G.1 G.2 e10302 e10367 :=
  baseFull (.red_app e10301 e10366 e6266 (h13862 s) ⟨by decide, by decide⟩)

private theorem h13864 (s : Reads G) : Core.Red G.1 G.2 e10364 e10368 :=
  baseFull (.red_app e6470 e6479 e5887 (h3744 s) ⟨by decide, by decide⟩)

private theorem h13865 (s : Reads G) : Core.Red G.1 G.2 e10365 e10369 :=
  baseFull (.red_app e10364 e10368 e6472 (h13864 s) ⟨by decide, by decide⟩)

private theorem h13866 (s : Reads G) : Core.Red G.1 G.2 e10366 e10370 :=
  baseFull (.red_app e10365 e10369 e6476 (h13865 s) ⟨by decide, by decide⟩)

private theorem h13867 (s : Reads G) : Core.Red G.1 G.2 e10367 e10371 :=
  baseFull (.red_app e10366 e10370 e6266 (h13866 s) ⟨by decide, by decide⟩)

private theorem h13868 (s : Reads G) : Core.Red G.1 G.2 e10368 e10372 :=
  baseFull (.red_app e6479 e6496 e5887 (h3776 s) ⟨by decide, by decide⟩)

private theorem h13876 (s : Reads G) : Core.Red G.1 G.2 e10372 e10375 :=
  baseFull (.red_beta e1 e6495 e5887 e10375 (by exact plugCorrect [e5887] rfl e6495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13877 (s : Reads G) : Core.Red G.1 G.2 e10368 e10375 :=
  baseFull (.red_trans e10368 e10372 e10375 (h13868 s) (h13876 s) ⟨by decide, by decide⟩)

private theorem h13878 (s : Reads G) : Core.Red G.1 G.2 e10369 e10376 :=
  baseFull (.red_app e10368 e10375 e6472 (h13877 s) ⟨by decide, by decide⟩)

private theorem h13882 (s : Reads G) : Core.Red G.1 G.2 e10376 e10378 :=
  baseFull (.red_beta e6484 e10374 e6472 e10378 (by exact plugCorrect [e6472] rfl e10374 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13883 (s : Reads G) : Core.Red G.1 G.2 e10369 e10378 :=
  baseFull (.red_trans e10369 e10376 e10378 (h13878 s) (h13882 s) ⟨by decide, by decide⟩)

private theorem h13884 (s : Reads G) : Core.Red G.1 G.2 e10370 e10379 :=
  baseFull (.red_app e10369 e10378 e6476 (h13883 s) ⟨by decide, by decide⟩)

private theorem h13887 (s : Reads G) : Core.Red G.1 G.2 e10379 e10380 :=
  baseFull (.red_beta e6486 e10377 e6476 e10380 (by exact plugCorrect [e6476] rfl e10377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13894 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e5887 false :=
  baseFull (.stuck_succ 2 e4974 e4974 false (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3828 s))

private theorem h13895 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5887 e4974 :=
  baseFull (.nat_safe_stuck e37 e4974 (h13894 s) ⟨by decide, by decide⟩)

private theorem h13896 (s : Reads G) : Core.Red G.1 G.2 e10380 e10381 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e6469) (z := e6472) (s := e6509) (mj := e5887) (ts := []) (x := e4974) (safe := e4974) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h13895 s)

private theorem h13897 (s : Reads G) : Core.Red G.1 G.2 e10381 e10382 :=
  baseFull (.red_app e6514 e6536 e4974 (h3880 s) ⟨by decide, by decide⟩)

private theorem h13903 (s : Reads G) : Core.Red G.1 G.2 e10382 e10384 :=
  baseFull (.red_beta e1 e6535 e4974 e10384 (by exact plugCorrect [e4974] rfl e6535 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13909 (s : Reads G) : Core.Red G.1 G.2 e10383 e10387 :=
  baseFull (.red_beta e1 e6508 e4974 e10387 (by exact plugCorrect [e4974] rfl e6508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13910 (s : Reads G) : Core.Red G.1 G.2 e10384 e10388 :=
  baseFull (.red_app e10383 e10387 e6511 (h13909 s) ⟨by decide, by decide⟩)

private theorem h13912 (s : Reads G) : Core.Red G.1 G.2 e10388 e10386 :=
  baseFull (.red_beta e10385 e10386 e6511 e10386 (by exact plugCorrect [e6511] rfl e10386 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13915 (s : Reads G) : Core.Red G.1 G.2 e10386 e10389 :=
  baseFull (.red_beta e1 e6475 e4974 e10389 (by exact plugCorrect [e4974] rfl e6475 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13916 (s : Reads G) : Core.Red G.1 G.2 e10389 e10390 :=
  baseFull (.red_app e6474 e6547 e4974 (h3904 s) ⟨by decide, by decide⟩)

private theorem h13921 (s : Reads G) : Core.Red G.1 G.2 e10390 e10392 :=
  baseFull (.red_beta e1 e6546 e4974 e10392 (by exact plugCorrect [e4974] rfl e6546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13922 (s : Reads G) : Core.Red G.1 G.2 e10389 e10392 :=
  baseFull (.red_trans e10389 e10390 e10392 (h13916 s) (h13921 s) ⟨by decide, by decide⟩)

private theorem h13923 (s : Reads G) : Core.Red G.1 G.2 e10386 e10392 :=
  baseFull (.red_trans e10386 e10389 e10392 (h13915 s) (h13922 s) ⟨by decide, by decide⟩)

private theorem h13924 (s : Reads G) : Core.Red G.1 G.2 e10388 e10392 :=
  baseFull (.red_trans e10388 e10386 e10392 (h13912 s) (h13923 s) ⟨by decide, by decide⟩)

private theorem h13925 (s : Reads G) : Core.Red G.1 G.2 e10384 e10392 :=
  baseFull (.red_trans e10384 e10388 e10392 (h13910 s) (h13924 s) ⟨by decide, by decide⟩)

private theorem h13926 (s : Reads G) : Core.Red G.1 G.2 e10382 e10392 :=
  baseFull (.red_trans e10382 e10384 e10392 (h13903 s) (h13925 s) ⟨by decide, by decide⟩)

private theorem h13927 (s : Reads G) : Core.Red G.1 G.2 e10381 e10392 :=
  baseFull (.red_trans e10381 e10382 e10392 (h13897 s) (h13926 s) ⟨by decide, by decide⟩)

private theorem h13928 (s : Reads G) : Core.Red G.1 G.2 e10380 e10392 :=
  baseFull (.red_trans e10380 e10381 e10392 (h13896 s) (h13927 s) ⟨by decide, by decide⟩)

private theorem h13929 (s : Reads G) : Core.Red G.1 G.2 e10379 e10392 :=
  baseFull (.red_trans e10379 e10380 e10392 (h13887 s) (h13928 s) ⟨by decide, by decide⟩)

private theorem h13930 (s : Reads G) : Core.Red G.1 G.2 e10370 e10392 :=
  baseFull (.red_trans e10370 e10379 e10392 (h13884 s) (h13929 s) ⟨by decide, by decide⟩)

private theorem h13931 (s : Reads G) : Core.Red G.1 G.2 e10371 e10393 :=
  baseFull (.red_app e10370 e10392 e6266 (h13930 s) ⟨by decide, by decide⟩)

private theorem h13934 (s : Reads G) : Core.Red G.1 G.2 e10393 e10394 :=
  baseFull (.red_beta e6288 e10391 e6266 e10394 (by exact plugCorrect [e6266] rfl e10391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13935 (s : Reads G) : Core.Red G.1 G.2 e10371 e10394 :=
  baseFull (.red_trans e10371 e10393 e10394 (h13931 s) (h13934 s) ⟨by decide, by decide⟩)

private theorem h13938 (s : Reads G) : Core.Red G.1 G.2 e10395 e10396 :=
  baseFull (.red_app e6553 e6558 e4974 (h3935 s) ⟨by decide, by decide⟩)

private theorem h13941 (s : Reads G) : Core.Red G.1 G.2 e10396 e10397 :=
  baseFull (.red_beta e1 e6557 e4974 e10397 (by exact plugCorrect [e4974] rfl e6557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13942 (s : Reads G) : Core.Red G.1 G.2 e10395 e10397 :=
  baseFull (.red_trans e10395 e10396 e10397 (h13938 s) (h13941 s) ⟨by decide, by decide⟩)

private theorem h13943 (s : Reads G) : Core.Red G.1 G.2 e10397 e10398 :=
  baseFull (.red_app e6556 e6562 e4974 (h3942 s) ⟨by decide, by decide⟩)

private theorem h13944 (s : Reads G) : Core.Red G.1 G.2 e10398 e10399 :=
  baseFull (.red_app e6562 e6571 e4974 (h3958 s) ⟨by decide, by decide⟩)

private theorem h13946 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10399 true :=
  baseFull (.stuck_proj e10399 e6570 e6266 7 0 [e4974] (by decide) (Spine.spine_app _ e4974 _ [] (Spine.spine_head e6571 (fun _ _ h => nomatch h))) true (fun _ => h3993 s) (by intro h; first | rfl | cases h) (h3977 s))

private theorem h13947 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10399 2 :=
  baseFull (.normal_stuck e10399 2 true (.inr rfl) (h13946 s))

private theorem h13949 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10394 true :=
  baseFull (.stuck_proj e10394 e6266 e6266 7 0 [e4974] (by decide) (Spine.spine_app _ e4974 _ [] (Spine.spine_head e6551 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h3977 s))

private theorem h13950 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10394 2 :=
  baseFull (.normal_stuck e10394 2 true (.inr rfl) (h13949 s))

private theorem h13951 (s : Reads G) : Core.DefEq G.1 G.2 e10399 e10394 true :=
  baseFull (.defeq_app_ev e6571 e4974 e6551 e4974 e10399 e10394 true true (fun _ => h3992 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]⟩, (fun _ => h13947 s), (fun _ => h13950 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h13952 (s : Reads G) : Core.DefEq G.1 G.2 e10398 e10394 true :=
  baseFull (.defeq_red e10398 e10399 e10394 true true true (h13944 s) (fun _ => h13951 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13953 (s : Reads G) : Core.DefEq G.1 G.2 e10397 e10394 true :=
  baseFull (.defeq_red e10397 e10398 e10394 true true true (h13943 s) (fun _ => h13952 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13954 (s : Reads G) : Core.DefEq G.1 G.2 e10395 e10394 true :=
  baseFull (.defeq_red e10395 e10397 e10394 true true true (h13942 s) (fun _ => h13953 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13955 (s : Reads G) : Core.DefEq G.1 G.2 e9964 e10394 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e9964 e10394 e10394 e10394 [e4964,e4974] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => relax (h13954 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]) (fun _ => h13950 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13956 (s : Reads G) : Core.DefEq G.1 G.2 e10394 e9964 false :=
  baseFull (.defeq_symm e10394 e9964 false false (h13955 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13957 (s : Reads G) : Core.DefEq G.1 G.2 e10371 e9964 false :=
  baseFull (.defeq_red e10371 e10394 e9964 false false true (h13935 s) (fun _ => h13956 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13958 (s : Reads G) : Core.DefEq G.1 G.2 e10367 e9964 false :=
  baseFull (.defeq_red e10367 e10371 e9964 false false true (h13867 s) (fun _ => h13957 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13959 (s : Reads G) : Core.DefEq G.1 G.2 e10302 e9964 false :=
  baseFull (.defeq_red e10302 e10367 e9964 false false true (h13863 s) (fun _ => h13958 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13960 (s : Reads G) : Core.DefEq G.1 G.2 e10297 e9964 false :=
  baseFull (.defeq_red e10297 e10302 e9964 false false true (h13707 s) (fun _ => h13959 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13961 (s : Reads G) : Core.DefEq G.1 G.2 e10265 e9964 false :=
  baseFull (.defeq_red e10265 e10297 e9964 false false true (h13702 s) (fun _ => h13960 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13962 (s : Reads G) : Core.DefEq G.1 G.2 e10260 e9964 false :=
  baseFull (.defeq_red e10260 e10265 e9964 false false true (h13642 s) (fun _ => h13961 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13963 (s : Reads G) : Core.DefEq G.1 G.2 e10254 e9964 false :=
  baseFull (.defeq_red e10254 e10260 e9964 false false true (h13637 s) (fun _ => h13962 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13964 (s : Reads G) : Core.DefEq G.1 G.2 e10253 e9964 false :=
  baseFull (.defeq_red e10253 e10254 e9964 false false true (h13624 s) (fun _ => h13963 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13965 (s : Reads G) : Core.DefEq G.1 G.2 e10252 e9964 false :=
  baseFull (.defeq_red e10252 e10253 e9964 false false true (h13623 s) (fun _ => h13964 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13966 (s : Reads G) : Core.DefEq G.1 G.2 e10251 e9964 false :=
  baseFull (.defeq_red e10251 e10252 e9964 false false true (h13622 s) (fun _ => h13965 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13967 (s : Reads G) : Core.DefEq G.1 G.2 e10250 e9964 false :=
  baseFull (.defeq_red e10250 e10251 e9964 false false true (h13621 s) (fun _ => h13966 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13968 (s : Reads G) : Core.DefEq G.1 G.2 e10248 e9964 false :=
  baseFull (.defeq_red e10248 e10250 e9964 false false true (h13620 s) (fun _ => h13967 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13969 (s : Reads G) : Core.DefEq G.1 G.2 e10241 e9964 false :=
  baseFull (.defeq_delta_nat 21 0 e659 e580 e10241 e9964 e9964 e9964 [e4967,e5887] false false (by rw [s.class45]; decide) (by rw [s.class45]; decide) s.v45 s.c45 (by lv) rfl (by decide) (fun _ => h13968 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class48, s.class45, s.class43, s.class28, s.class32]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13974 (s : Reads G) : Core.DefEq G.1 G.2 e10242 e9965 false :=
  baseFull (.defeq_app e578 e10241 e578 e9964 false false (fun h => (h rfl).elim) (fun _ => h13969 s) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e10241]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9964]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13979 (s : Reads G) : Core.DefEq G.1 G.2 e10243 e9966 false :=
  baseFull (.defeq_app e10242 e636 e9965 e636 false false (fun _ => h13974 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e10241,e636]) s.elim43 s.plain43) (NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e577,e9964,e636]) s.elim43 s.plain43) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13980 (s : Reads G) : Core.DefEq G.1 G.2 e10244 e10216 false :=
  baseFull (.defeq_pi e10171 e10171 e10243 e9966 e10243 e9966 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10247] rfl e10243 0 (by decide)) (by exact plugCorrect [e10247] rfl e9966 0 (by decide)) (fun _ => h13979 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13981 (s : Reads G) : Core.DefEq G.1 G.2 e10233 e10216 false :=
  baseFull (.defeq_red e10233 e10244 e10216 false false true (h13609 s) (fun _ => h13980 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13982 (s : Reads G) : Core.DefEq G.1 G.2 e10216 e10233 false :=
  baseFull (.defeq_symm e10216 e10233 false false (h13981 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13983 (s : Reads G) : Core.DefEq G.1 G.2 e10217 e10232 false :=
  baseFull (.defeq_pi e6063 e6063 e10216 e10231 e10216 e10233 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6069] rfl e10216 0 (by decide)) (by exact plugCorrect [e6069] rfl e10231 0 (by decide)) (fun _ => h13982 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13984 (s : Reads G) : Core.DefEq G.1 G.2 e10220 e10229 false :=
  baseFull (.defeq_pi e1 e1 e10219 e10228 e10217 e10232 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e10219 0 (by decide)) (by exact plugCorrect [e4972] rfl e10228 0 (by decide)) (fun _ => h13983 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13985 (s : Reads G) : Core.DefEq G.1 G.2 e10224 e10010 false :=
  baseFull (.defeq_pi e1 e1 e10223 e10009 e10220 e10229 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e10223 0 (by decide)) (by exact plugCorrect [e4964] rfl e10009 0 (by decide)) (fun _ => h13984 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13987 (s : Reads G) : Core.Check G.1 G.2 e9989 e10031 :=
  baseFull (.check_app_open e9988 e1627 e10032 e10010 e10031 e10224 e10031 (h13408 s) (.inl rfl) (h13561 s) (fun _ => h13985 s) trivial (by exact plugCorrect [e1627] rfl e10031 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13988 (s : Reads G) : Core.Red G.1 G.2 e10019 e9996 :=
  baseFull (.red_beta e1 e1610 e4964 e9996 (by exact plugCorrect [e4964] rfl e1610 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13989 (s : Reads G) : Core.Red G.1 G.2 e10026 e10400 :=
  baseFull (.red_app e10019 e9996 e5965 (h13988 s) ⟨by decide, by decide⟩)

private theorem h14001 (s : Reads G) : Core.Red G.1 G.2 e10400 e10405 :=
  baseFull (.red_beta e1 e9995 e5965 e10405 (by exact plugCorrect [e5965] rfl e9995 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14002 (s : Reads G) : Core.Red G.1 G.2 e10026 e10405 :=
  baseFull (.red_trans e10026 e10400 e10405 (h13989 s) (h14001 s) ⟨by decide, by decide⟩)

private theorem h14003 (s : Reads G) : Core.Red G.1 G.2 e10031 e10406 :=
  baseFull (.red_app e10026 e10405 e5975 (h14002 s) ⟨by decide, by decide⟩)

private theorem h14005 (s : Reads G) : Core.Red G.1 G.2 e10406 e10404 :=
  baseFull (.red_beta e5968 e10404 e5975 e10404 (by exact plugCorrect [e5975] rfl e10404 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14006 (s : Reads G) : Core.Red G.1 G.2 e10031 e10404 :=
  baseFull (.red_trans e10031 e10406 e10404 (h14003 s) (h14005 s) ⟨by decide, by decide⟩)

private theorem h14007 (s : Reads G) : Core.Check G.1 G.2 e9968 e9957 :=
  baseFull (.check_fvar 1 e9957 ⟨by decide, by decide⟩)

private theorem h14009 (s : Reads G) : Core.Check G.1 G.2 e9990 e10403 :=
  baseFull (.check_app e9989 e9968 e10031 e9957 e10403 e9957 e10403 (h13987 s) (.inr (h14006 s)) (h14007 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9968] rfl e10403 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14011 (s : Reads G) : Core.Check G.1 G.2 e9986 e10407 :=
  baseFull (.check_lam e5968 e9985 e9990 e10403 e10403 e9 3 Level.zero (by decide) (by exact plugCorrect [e5975] rfl e9985 0 (by decide)) (h2545 s) (.inl rfl) (h14009 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14021 (s : Reads G) : Core.Check G.1 G.2 e9980 e9962 :=
  baseFull (.check_lam e1 e9979 e9986 e10407 e9961 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e9979 0 (by decide)) (h1 s) (.inl rfl) (h14011 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14023 (s : Reads G) : Core.Check G.1 G.2 e9977 e9963 :=
  baseFull (.check_lam e9957 e9976 e9980 e9962 e9962 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9968] rfl e9976 0 (by decide)) (h12963 s) (.inl rfl) (h14021 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14033 (s : Reads G) : Core.Check G.1 G.2 e1633 e1602 :=
  baseFull (.check_lam e1 e1632 e9977 e9963 e1601 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1632 0 (by decide)) (h1 s) (.inl rfl) (h14023 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1602
def declValue : Expr := e1633
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble_succ_eq_true") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h12966 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h14033 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 976 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "ble_succ_eq_true") "match_1_1")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 397 => (ConLeche.Name.str .anonymous "rfl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 975).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 975)) := by decide

end VLean.TermAdmission.NatProofNatBle_succ_eq_true_f
