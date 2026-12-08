/- Transitivity and strict inequalities in the exported division proof closure.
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

namespace VLean.TermAdmission.NatProof_privateInitPrelude0NatLe_transMatch_1_10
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
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e818 : Expr := (Expr.const 965 [])
private abbrev e7638 : Expr := (Expr.fvar 6 e1)
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e7669 : Expr := (Expr.pi e9 e842)
private abbrev e7670 : Expr := (Expr.pi e5 e7669)
private abbrev e7671 : Expr := (Expr.pi e9 e7670)
private abbrev e846 : Expr := (Expr.const 173 [Level.zero])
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
private abbrev e8049 : Expr := (Expr.fvar 8 e1)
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
private abbrev e8812 : Expr := (Expr.app e846 e7)
private abbrev e8813 : Expr := (Expr.app e8812 e5)
private abbrev e8814 : Expr := (Expr.app e8813 e7)
private abbrev e8815 : Expr := (Expr.app e8814 e5)
private abbrev e8816 : Expr := (Expr.pi e5 e8815)
private abbrev e8817 : Expr := (Expr.pi e9 e8816)
private abbrev e1259 : Expr := (Expr.const 174 [Level.zero])
private abbrev e8886 : Expr := (Expr.fvar 4 e1)
private abbrev e12067 : Expr := (Expr.fvar 5 e1)
private abbrev e12068 : Expr := (Expr.app e37 e12067)
private abbrev e12559 : Expr := (Expr.app e33 e4972)
private abbrev e12629 : Expr := (Expr.app e12559 e5965)
private abbrev e12630 : Expr := (Expr.pi e12629 e9)
private abbrev e12632 : Expr := (Expr.fvar 3 e12629)
private abbrev e12631 : Expr := (Expr.pi e4973 e12630)
private abbrev e10732 : Expr := (Expr.fvar 3 e4973)
private abbrev e12560 : Expr := (Expr.app e12559 e7)
private abbrev e12561 : Expr := (Expr.pi e12560 e9)
private abbrev e12562 : Expr := (Expr.pi e4973 e12561)
private abbrev e12563 : Expr := (Expr.pi e1 e12562)
private abbrev e12674 : Expr := (Expr.app e12559 e6751)
private abbrev e12593 : Expr := (Expr.app e30 e4972)
private abbrev e12594 : Expr := (Expr.app e12593 e5)
private abbrev e12684 : Expr := (Expr.pi e12594 e9)
private abbrev e12685 : Expr := (Expr.pi e1 e12684)
private abbrev e12686 : Expr := (Expr.pi e12685 e12685)
private abbrev e12564 : Expr := (Expr.app e68 e4972)
private abbrev e12633 : Expr := (Expr.fvar 2 e12563)
private abbrev e12697 : Expr := (Expr.pi e12674 e9)
private abbrev e12698 : Expr := (Expr.pi e4973 e12697)
private abbrev e12687 : Expr := (Expr.app e12633 e6751)
private abbrev e12694 : Expr := (Expr.fvar 5 e4973)
private abbrev e12695 : Expr := (Expr.app e12687 e12694)
private abbrev e12681 : Expr := (Expr.fvar 4 e12674)
private abbrev e12696 : Expr := (Expr.app e12695 e12681)
private abbrev e12688 : Expr := (Expr.app e12687 e5)
private abbrev e12692 : Expr := (Expr.app e12688 e12681)
private abbrev e12693 : Expr := (Expr.pi e4973 e12692)
private abbrev e12689 : Expr := (Expr.app e12688 e7)
private abbrev e12690 : Expr := (Expr.pi e4973 e12689)
private abbrev e12691 : Expr := (Expr.lam e12674 e12690)
private abbrev e12565 : Expr := (Expr.app e12559 e5)
private abbrev e12699 : Expr := (Expr.pi e12565 e9)
private abbrev e12700 : Expr := (Expr.pi e1 e12699)
private abbrev e12634 : Expr := (Expr.app e12633 e8)
private abbrev e12635 : Expr := (Expr.app e12634 e5)
private abbrev e12636 : Expr := (Expr.app e12635 e7)
private abbrev e12637 : Expr := (Expr.pi e4973 e12636)
private abbrev e12638 : Expr := (Expr.lam e12565 e12637)
private abbrev e12639 : Expr := (Expr.lam e1 e12638)
private abbrev e12703 : Expr := (Expr.app e5094 e4972)
private abbrev e12704 : Expr := (Expr.app e12703 e5965)
private abbrev e12705 : Expr := (Expr.app e5099 e4972)
private abbrev e12706 : Expr := (Expr.app e12705 e5965)
private abbrev e12701 : Expr := (Expr.app e12593 e5965)
private abbrev e12702 : Expr := (Expr.pi e12701 e9)
private abbrev e12640 : Expr := (Expr.app e12564 e12639)
private abbrev e12707 : Expr := (Expr.app e12593 e6751)
private abbrev e12708 : Expr := (Expr.pi e12707 e9)
private abbrev e12675 : Expr := (Expr.app e12640 e6751)
private abbrev e12709 : Expr := (Expr.app e12703 e6751)
private abbrev e12710 : Expr := (Expr.app e12705 e6751)
private abbrev e12682 : Expr := (Expr.app e12675 e12681)
private abbrev e12683 : Expr := (Expr.pi e12682 e9)
private abbrev e12711 : Expr := (Expr.fvar 5 e12682)
private abbrev e12676 : Expr := (Expr.app e12675 e5)
private abbrev e12677 : Expr := (Expr.pi e12676 e9)
private abbrev e12678 : Expr := (Expr.pi e12674 e12677)
private abbrev e12679 : Expr := (Expr.pi e4973 e12678)
private abbrev e12680 : Expr := (Expr.fvar 4 e4973)
private abbrev e12641 : Expr := (Expr.app e12640 e8)
private abbrev e12642 : Expr := (Expr.app e12641 e5)
private abbrev e12643 : Expr := (Expr.pi e12642 e9)
private abbrev e12644 : Expr := (Expr.pi e12560 e12643)
private abbrev e12645 : Expr := (Expr.pi e4973 e12644)
private abbrev e12646 : Expr := (Expr.pi e1 e12645)
private abbrev e12737 : Expr := (Expr.app e12559 e8886)
private abbrev e12763 : Expr := (Expr.app e12593 e8886)
private abbrev e12764 : Expr := (Expr.pi e12763 e9)
private abbrev e12738 : Expr := (Expr.app e12640 e8886)
private abbrev e12756 : Expr := (Expr.fvar 6 e12737)
private abbrev e12765 : Expr := (Expr.app e12703 e8886)
private abbrev e12766 : Expr := (Expr.app e12705 e8886)
private abbrev e12757 : Expr := (Expr.app e12738 e12756)
private abbrev e12712 : Expr := (Expr.fvar 3 e12646)
private abbrev e12774 : Expr := (Expr.app e12559 e4972)
private abbrev e12775 : Expr := (Expr.app e12640 e4972)
private abbrev e12776 : Expr := (Expr.app e12775 e5)
private abbrev e12777 : Expr := (Expr.pi e12776 e9)
private abbrev e12778 : Expr := (Expr.pi e12774 e12777)
private abbrev e12779 : Expr := (Expr.pi e4973 e12778)
private abbrev e12713 : Expr := (Expr.app e12712 e4972)
private abbrev e12771 : Expr := (Expr.app e12713 e12680)
private abbrev e12780 : Expr := (Expr.app e12593 e4972)
private abbrev e12584 : Expr := (Expr.app e135 e4972)
private abbrev e12781 : Expr := (Expr.app e12703 e4972)
private abbrev e12782 : Expr := (Expr.app e12705 e4972)
private abbrev e12783 : Expr := (Expr.app e12775 e12584)
private abbrev e12784 : Expr := (Expr.pi e12783 e9)
private abbrev e12772 : Expr := (Expr.app e12771 e12584)
private abbrev e12785 : Expr := (Expr.app e12564 e5)
private abbrev e12786 : Expr := (Expr.app e12785 e4972)
private abbrev e12787 : Expr := (Expr.app e12786 e12584)
private abbrev e12788 : Expr := (Expr.pi e12685 e12787)
private abbrev e12586 : Expr := (Expr.app e145 e4972)
private abbrev e12647 : Expr := (Expr.app e12586 e12639)
private abbrev e12773 : Expr := (Expr.app e12772 e12647)
private abbrev e12714 : Expr := (Expr.app e12713 e5)
private abbrev e12715 : Expr := (Expr.app e12714 e12584)
private abbrev e12716 : Expr := (Expr.app e12715 e12647)
private abbrev e12717 : Expr := (Expr.pi e4973 e12716)
private abbrev e12797 : Expr := (Expr.app e12593 e12067)
private abbrev e12829 : Expr := (Expr.pi e12797 e9)
private abbrev e12798 : Expr := (Expr.app e12640 e12067)
private abbrev e12817 : Expr := (Expr.fvar 6 e12797)
private abbrev e12818 : Expr := (Expr.app e12798 e12817)
private abbrev e12838 : Expr := (Expr.app e12559 e12067)
private abbrev e12839 : Expr := (Expr.pi e12838 e9)
private abbrev e12840 : Expr := (Expr.pi e4973 e12839)
private abbrev e12800 : Expr := (Expr.app e12633 e12067)
private abbrev e12835 : Expr := (Expr.fvar 7 e4973)
private abbrev e12836 : Expr := (Expr.app e12800 e12835)
private abbrev e12841 : Expr := (Expr.app e12703 e12067)
private abbrev e12842 : Expr := (Expr.app e12705 e12067)
private abbrev e12837 : Expr := (Expr.app e12836 e12817)
private abbrev e12801 : Expr := (Expr.app e12800 e5)
private abbrev e12819 : Expr := (Expr.app e12801 e12817)
private abbrev e12820 : Expr := (Expr.pi e4973 e12819)
private abbrev e12846 : Expr := (Expr.app e12559 e12068)
private abbrev e12847 : Expr := (Expr.app e12640 e12068)
private abbrev e12848 : Expr := (Expr.app e12847 e5)
private abbrev e12849 : Expr := (Expr.pi e12848 e9)
private abbrev e12850 : Expr := (Expr.pi e12846 e12849)
private abbrev e12851 : Expr := (Expr.pi e4973 e12850)
private abbrev e12804 : Expr := (Expr.app e12712 e12068)
private abbrev e12805 : Expr := (Expr.app e12804 e12680)
private abbrev e12852 : Expr := (Expr.app e12593 e40)
private abbrev e12853 : Expr := (Expr.pi e12594 e12852)
private abbrev e12854 : Expr := (Expr.pi e1 e12853)
private abbrev e12602 : Expr := (Expr.app e179 e4972)
private abbrev e12855 : Expr := (Expr.app e12593 e12068)
private abbrev e12856 : Expr := (Expr.pi e12797 e12855)
private abbrev e12806 : Expr := (Expr.app e12602 e12067)
private abbrev e12821 : Expr := (Expr.app e12806 e12817)
private abbrev e12857 : Expr := (Expr.app e12703 e12068)
private abbrev e12858 : Expr := (Expr.app e12705 e12068)
private abbrev e12859 : Expr := (Expr.app e12847 e12821)
private abbrev e12860 : Expr := (Expr.pi e12859 e9)
private abbrev e12822 : Expr := (Expr.app e12805 e12821)
private abbrev e12861 : Expr := (Expr.app e12564 e8)
private abbrev e12862 : Expr := (Expr.app e12861 e7)
private abbrev e12863 : Expr := (Expr.app e12862 e5)
private abbrev e12864 : Expr := (Expr.app e12564 e50)
private abbrev e12865 : Expr := (Expr.app e12864 e173)
private abbrev e12603 : Expr := (Expr.app e12602 e45)
private abbrev e12604 : Expr := (Expr.app e12603 e8)
private abbrev e12866 : Expr := (Expr.app e12865 e12604)
private abbrev e12867 : Expr := (Expr.pi e80 e12866)
private abbrev e12868 : Expr := (Expr.pi e12863 e12867)
private abbrev e12869 : Expr := (Expr.pi e12594 e12868)
private abbrev e12870 : Expr := (Expr.pi e1 e12869)
private abbrev e12871 : Expr := (Expr.pi e12685 e12870)
private abbrev e12606 : Expr := (Expr.app e199 e4972)
private abbrev e12650 : Expr := (Expr.app e12640 e7)
private abbrev e12651 : Expr := (Expr.app e12650 e5)
private abbrev e12872 : Expr := (Expr.app e12639 e8)
private abbrev e12873 : Expr := (Expr.app e12872 e7)
private abbrev e12874 : Expr := (Expr.app e12640 e173)
private abbrev e12875 : Expr := (Expr.app e12874 e12604)
private abbrev e12876 : Expr := (Expr.pi e12873 e12875)
private abbrev e12877 : Expr := (Expr.pi e12651 e12876)
private abbrev e12878 : Expr := (Expr.pi e12594 e12877)
private abbrev e12879 : Expr := (Expr.pi e1 e12878)
private abbrev e12656 : Expr := (Expr.app e12606 e12639)
private abbrev e12799 : Expr := (Expr.app e12798 e5)
private abbrev e12880 : Expr := (Expr.app e12639 e12067)
private abbrev e12881 : Expr := (Expr.app e12880 e7)
private abbrev e12807 : Expr := (Expr.app e12806 e8)
private abbrev e12882 : Expr := (Expr.app e12847 e12807)
private abbrev e12883 : Expr := (Expr.pi e12881 e12882)
private abbrev e12884 : Expr := (Expr.pi e12799 e12883)
private abbrev e12885 : Expr := (Expr.pi e12797 e12884)
private abbrev e12809 : Expr := (Expr.app e12656 e12067)
private abbrev e12886 : Expr := (Expr.app e12880 e12817)
private abbrev e12887 : Expr := (Expr.pi e12886 e12859)
private abbrev e12888 : Expr := (Expr.pi e12818 e12887)
private abbrev e12823 : Expr := (Expr.app e12809 e12817)
private abbrev e12830 : Expr := (Expr.fvar 7 e12818)
private abbrev e12831 : Expr := (Expr.app e12823 e12830)
private abbrev e12843 : Expr := (Expr.fvar 8 e12820)
private abbrev e12889 : Expr := (Expr.app e12801 e7)
private abbrev e12890 : Expr := (Expr.pi e4973 e12889)
private abbrev e12891 : Expr := (Expr.lam e12838 e12890)
private abbrev e12892 : Expr := (Expr.app e12891 e12817)
private abbrev e12844 : Expr := (Expr.app e12831 e12843)
private abbrev e12845 : Expr := (Expr.app e12822 e12844)
private abbrev e12832 : Expr := (Expr.app e12831 e5)
private abbrev e12833 : Expr := (Expr.app e12822 e12832)
private abbrev e12834 : Expr := (Expr.pi e12820 e12833)
private abbrev e12824 : Expr := (Expr.app e12823 e7)
private abbrev e12825 : Expr := (Expr.app e12824 e5)
private abbrev e12826 : Expr := (Expr.app e12822 e12825)
private abbrev e12827 : Expr := (Expr.pi e12820 e12826)
private abbrev e12828 : Expr := (Expr.pi e12818 e12827)
private abbrev e12802 : Expr := (Expr.app e12801 e8)
private abbrev e12803 : Expr := (Expr.pi e4973 e12802)
private abbrev e12808 : Expr := (Expr.app e12805 e12807)
private abbrev e12810 : Expr := (Expr.app e12809 e8)
private abbrev e12811 : Expr := (Expr.app e12810 e7)
private abbrev e12812 : Expr := (Expr.app e12811 e5)
private abbrev e12813 : Expr := (Expr.app e12808 e12812)
private abbrev e12814 : Expr := (Expr.pi e12803 e12813)
private abbrev e12815 : Expr := (Expr.pi e12799 e12814)
private abbrev e12816 : Expr := (Expr.pi e12797 e12815)
private abbrev e12652 : Expr := (Expr.app e12633 e45)
private abbrev e12653 : Expr := (Expr.app e12652 e5)
private abbrev e12654 : Expr := (Expr.app e12653 e8)
private abbrev e12655 : Expr := (Expr.pi e4973 e12654)
private abbrev e12718 : Expr := (Expr.app e12712 e173)
private abbrev e12790 : Expr := (Expr.app e12718 e12680)
private abbrev e12791 : Expr := (Expr.app e12790 e12604)
private abbrev e12657 : Expr := (Expr.app e12656 e45)
private abbrev e12658 : Expr := (Expr.app e12657 e8)
private abbrev e12659 : Expr := (Expr.app e12658 e7)
private abbrev e12660 : Expr := (Expr.app e12659 e5)
private abbrev e12792 : Expr := (Expr.app e12791 e12660)
private abbrev e12793 : Expr := (Expr.pi e12655 e12792)
private abbrev e12794 : Expr := (Expr.pi e12651 e12793)
private abbrev e12795 : Expr := (Expr.pi e12594 e12794)
private abbrev e12796 : Expr := (Expr.pi e1 e12795)
private abbrev e12719 : Expr := (Expr.app e12718 e50)
private abbrev e12720 : Expr := (Expr.app e12719 e12604)
private abbrev e12721 : Expr := (Expr.app e12720 e12660)
private abbrev e12722 : Expr := (Expr.pi e12655 e12721)
private abbrev e12723 : Expr := (Expr.pi e12651 e12722)
private abbrev e12724 : Expr := (Expr.pi e12594 e12723)
private abbrev e12725 : Expr := (Expr.pi e1 e12724)
private abbrev e12726 : Expr := (Expr.pi e4973 e12725)
private abbrev e12739 : Expr := (Expr.app e12738 e5)
private abbrev e12894 : Expr := (Expr.pi e12739 e9)
private abbrev e12895 : Expr := (Expr.pi e12737 e12894)
private abbrev e12896 : Expr := (Expr.pi e4973 e12895)
private abbrev e12740 : Expr := (Expr.app e12712 e8886)
private abbrev e12749 : Expr := (Expr.app e12740 e12694)
private abbrev e12897 : Expr := (Expr.pi e12757 e9)
private abbrev e12758 : Expr := (Expr.app e12749 e12756)
private abbrev e12767 : Expr := (Expr.fvar 7 e12757)
private abbrev e12768 : Expr := (Expr.app e12758 e12767)
private abbrev e12769 : Expr := (Expr.pi e12726 e12768)
private abbrev e12893 : Expr := (Expr.fvar 8 e12726)
private abbrev e12770 : Expr := (Expr.pi e12717 e12769)
private abbrev e12789 : Expr := (Expr.fvar 8 e12717)
private abbrev e12759 : Expr := (Expr.app e12758 e8)
private abbrev e12760 : Expr := (Expr.pi e12726 e12759)
private abbrev e12761 : Expr := (Expr.pi e12717 e12760)
private abbrev e12762 : Expr := (Expr.pi e12757 e12761)
private abbrev e12750 : Expr := (Expr.app e12749 e45)
private abbrev e12751 : Expr := (Expr.app e12750 e8)
private abbrev e12752 : Expr := (Expr.pi e12726 e12751)
private abbrev e12753 : Expr := (Expr.pi e12717 e12752)
private abbrev e12754 : Expr := (Expr.pi e12739 e12753)
private abbrev e12755 : Expr := (Expr.pi e12737 e12754)
private abbrev e12741 : Expr := (Expr.app e12740 e50)
private abbrev e12742 : Expr := (Expr.app e12741 e45)
private abbrev e12743 : Expr := (Expr.app e12742 e8)
private abbrev e12744 : Expr := (Expr.pi e12726 e12743)
private abbrev e12745 : Expr := (Expr.pi e12717 e12744)
private abbrev e12746 : Expr := (Expr.pi e12739 e12745)
private abbrev e12747 : Expr := (Expr.pi e12737 e12746)
private abbrev e12748 : Expr := (Expr.pi e4973 e12747)
private abbrev e12727 : Expr := (Expr.app e12712 e69)
private abbrev e12728 : Expr := (Expr.app e12727 e50)
private abbrev e12729 : Expr := (Expr.app e12728 e45)
private abbrev e12730 : Expr := (Expr.app e12729 e8)
private abbrev e12731 : Expr := (Expr.pi e12726 e12730)
private abbrev e12732 : Expr := (Expr.pi e12717 e12731)
private abbrev e12733 : Expr := (Expr.pi e12642 e12732)
private abbrev e12734 : Expr := (Expr.pi e12560 e12733)
private abbrev e12735 : Expr := (Expr.pi e4973 e12734)
private abbrev e12736 : Expr := (Expr.pi e1 e12735)
private abbrev e12582 : Expr := (Expr.app e69 e4972)
private abbrev e12583 : Expr := (Expr.app e12582 e5)
private abbrev e12585 : Expr := (Expr.app e12583 e12584)
private abbrev e12648 : Expr := (Expr.app e12585 e12647)
private abbrev e12649 : Expr := (Expr.pi e4973 e12648)
private abbrev e2279 : Expr := (Expr.app e180 e173)
private abbrev e2280 : Expr := (Expr.app e2279 e50)
private abbrev e12605 : Expr := (Expr.app e2280 e12604)
private abbrev e12661 : Expr := (Expr.app e12605 e12660)
private abbrev e12662 : Expr := (Expr.pi e12655 e12661)
private abbrev e12663 : Expr := (Expr.pi e12651 e12662)
private abbrev e12664 : Expr := (Expr.pi e12594 e12663)
private abbrev e12665 : Expr := (Expr.pi e1 e12664)
private abbrev e12666 : Expr := (Expr.pi e4973 e12665)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e1456 : Expr := (Expr.app e97 e69)
private abbrev e1457 : Expr := (Expr.app e1456 e50)
private abbrev e2304 : Expr := (Expr.app e1457 e45)
private abbrev e2305 : Expr := (Expr.app e2304 e8)
private abbrev e12667 : Expr := (Expr.pi e12666 e2305)
private abbrev e12668 : Expr := (Expr.pi e12649 e12667)
private abbrev e12669 : Expr := (Expr.pi e12642 e12668)
private abbrev e12670 : Expr := (Expr.pi e12560 e12669)
private abbrev e12671 : Expr := (Expr.pi e4973 e12670)
private abbrev e12672 : Expr := (Expr.pi e1 e12671)
private abbrev e12673 : Expr := (Expr.pi e12646 e12672)
private abbrev e251 : Expr := (Expr.app e97 e8)
private abbrev e2224 : Expr := (Expr.app e251 e5)
private abbrev e2225 : Expr := (Expr.app e2224 e7)
private abbrev e12566 : Expr := (Expr.pi e4973 e2225)
private abbrev e12567 : Expr := (Expr.lam e12565 e12566)
private abbrev e12568 : Expr := (Expr.lam e1 e12567)
private abbrev e12569 : Expr := (Expr.app e12564 e12568)
private abbrev e12570 : Expr := (Expr.app e12569 e8)
private abbrev e12571 : Expr := (Expr.app e12570 e5)
private abbrev e12572 : Expr := (Expr.pi e12571 e9)
private abbrev e12573 : Expr := (Expr.pi e12560 e12572)
private abbrev e12574 : Expr := (Expr.pi e4973 e12573)
private abbrev e12575 : Expr := (Expr.pi e1 e12574)
private abbrev e2239 : Expr := (Expr.app e147 e8)
private abbrev e2240 : Expr := (Expr.app e2239 e5)
private abbrev e2241 : Expr := (Expr.app e2240 e7)
private abbrev e12576 : Expr := (Expr.pi e4973 e2241)
private abbrev e12577 : Expr := (Expr.lam e12565 e12576)
private abbrev e12578 : Expr := (Expr.lam e1 e12577)
private abbrev e12579 : Expr := (Expr.app e12564 e12578)
private abbrev e12580 : Expr := (Expr.app e12579 e8)
private abbrev e12581 : Expr := (Expr.app e12580 e5)
private abbrev e1061 : Expr := (Expr.app e161 e8)
private abbrev e2254 : Expr := (Expr.app e1061 e5)
private abbrev e2255 : Expr := (Expr.app e2254 e7)
private abbrev e12587 : Expr := (Expr.pi e4973 e2255)
private abbrev e12588 : Expr := (Expr.lam e12565 e12587)
private abbrev e12589 : Expr := (Expr.lam e1 e12588)
private abbrev e12590 : Expr := (Expr.app e12586 e12589)
private abbrev e12591 : Expr := (Expr.app e12585 e12590)
private abbrev e12592 : Expr := (Expr.pi e4973 e12591)
private abbrev e854 : Expr := (Expr.bvar 12)
private abbrev e2265 : Expr := (Expr.app e854 e8)
private abbrev e2266 : Expr := (Expr.app e2265 e5)
private abbrev e2267 : Expr := (Expr.app e2266 e7)
private abbrev e12595 : Expr := (Expr.pi e4973 e2267)
private abbrev e12596 : Expr := (Expr.lam e12565 e12595)
private abbrev e12597 : Expr := (Expr.lam e1 e12596)
private abbrev e12598 : Expr := (Expr.app e12564 e12597)
private abbrev e12599 : Expr := (Expr.app e12598 e7)
private abbrev e12600 : Expr := (Expr.app e12599 e5)
private abbrev e201 : Expr := (Expr.bvar 11)
private abbrev e2275 : Expr := (Expr.app e201 e45)
private abbrev e2276 : Expr := (Expr.app e2275 e5)
private abbrev e2277 : Expr := (Expr.app e2276 e8)
private abbrev e12601 : Expr := (Expr.pi e4973 e2277)
private abbrev e949 : Expr := (Expr.bvar 14)
private abbrev e2287 : Expr := (Expr.app e949 e8)
private abbrev e2288 : Expr := (Expr.app e2287 e5)
private abbrev e2289 : Expr := (Expr.app e2288 e7)
private abbrev e12607 : Expr := (Expr.pi e4973 e2289)
private abbrev e12608 : Expr := (Expr.lam e12565 e12607)
private abbrev e12609 : Expr := (Expr.lam e1 e12608)
private abbrev e12610 : Expr := (Expr.app e12606 e12609)
private abbrev e12611 : Expr := (Expr.app e12610 e45)
private abbrev e12612 : Expr := (Expr.app e12611 e8)
private abbrev e12613 : Expr := (Expr.app e12612 e7)
private abbrev e12614 : Expr := (Expr.app e12613 e5)
private abbrev e12615 : Expr := (Expr.app e12605 e12614)
private abbrev e12616 : Expr := (Expr.pi e12601 e12615)
private abbrev e12617 : Expr := (Expr.pi e12600 e12616)
private abbrev e12618 : Expr := (Expr.pi e12594 e12617)
private abbrev e12619 : Expr := (Expr.pi e1 e12618)
private abbrev e12620 : Expr := (Expr.pi e4973 e12619)
private abbrev e12621 : Expr := (Expr.pi e12620 e2305)
private abbrev e12622 : Expr := (Expr.pi e12592 e12621)
private abbrev e12623 : Expr := (Expr.pi e12581 e12622)
private abbrev e12624 : Expr := (Expr.pi e12560 e12623)
private abbrev e12625 : Expr := (Expr.pi e4973 e12624)
private abbrev e12626 : Expr := (Expr.pi e1 e12625)
private abbrev e12627 : Expr := (Expr.pi e12575 e12626)
private abbrev e12628 : Expr := (Expr.pi e12563 e12627)
private abbrev e5941 : Expr := (Expr.app e4965 e7)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e665 : Expr := (Expr.app e109 e7)
private abbrev e2220 : Expr := (Expr.pi e665 e9)
private abbrev e12498 : Expr := (Expr.pi e5941 e2220)
private abbrev e12499 : Expr := (Expr.pi e1 e12498)
private abbrev e5980 : Expr := (Expr.app e4965 e8)
private abbrev e46 : Expr := (Expr.app e33 e45)
private abbrev e675 : Expr := (Expr.app e46 e7)
private abbrev e121 : Expr := (Expr.app e33 e69)
private abbrev e122 : Expr := (Expr.app e121 e5)
private abbrev e12500 : Expr := (Expr.app e4965 e97)
private abbrev e12501 : Expr := (Expr.pi e12500 e2225)
private abbrev e12502 : Expr := (Expr.lam e122 e12501)
private abbrev e12503 : Expr := (Expr.lam e1 e12502)
private abbrev e12504 : Expr := (Expr.app e120 e12503)
private abbrev e12505 : Expr := (Expr.app e12504 e8)
private abbrev e12506 : Expr := (Expr.app e12505 e5)
private abbrev e12507 : Expr := (Expr.pi e12506 e9)
private abbrev e12508 : Expr := (Expr.pi e675 e12507)
private abbrev e12509 : Expr := (Expr.pi e5980 e12508)
private abbrev e12510 : Expr := (Expr.pi e1 e12509)
private abbrev e12511 : Expr := (Expr.app e4965 e45)
private abbrev e88 : Expr := (Expr.app e33 e50)
private abbrev e2237 : Expr := (Expr.app e88 e7)
private abbrev e98 : Expr := (Expr.app e33 e97)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e12512 : Expr := (Expr.app e4965 e147)
private abbrev e12513 : Expr := (Expr.pi e12512 e2241)
private abbrev e12514 : Expr := (Expr.lam e99 e12513)
private abbrev e12515 : Expr := (Expr.lam e1 e12514)
private abbrev e12516 : Expr := (Expr.app e70 e12515)
private abbrev e12517 : Expr := (Expr.app e12516 e8)
private abbrev e12518 : Expr := (Expr.app e12517 e5)
private abbrev e2248 : Expr := (Expr.app e69 e147)
private abbrev e2249 : Expr := (Expr.app e2248 e5)
private abbrev e2250 : Expr := (Expr.app e135 e147)
private abbrev e2251 : Expr := (Expr.app e2249 e2250)
private abbrev e2252 : Expr := (Expr.app e145 e147)
private abbrev e820 : Expr := (Expr.app e33 e159)
private abbrev e821 : Expr := (Expr.app e820 e5)
private abbrev e12519 : Expr := (Expr.app e4965 e161)
private abbrev e12520 : Expr := (Expr.pi e12519 e2255)
private abbrev e12521 : Expr := (Expr.lam e821 e12520)
private abbrev e12522 : Expr := (Expr.lam e1 e12521)
private abbrev e12523 : Expr := (Expr.app e2252 e12522)
private abbrev e12524 : Expr := (Expr.app e2251 e12523)
private abbrev e12525 : Expr := (Expr.pi e12500 e12524)
private abbrev e2262 : Expr := (Expr.app e30 e161)
private abbrev e2263 : Expr := (Expr.app e2262 e5)
private abbrev e901 : Expr := (Expr.app e68 e180)
private abbrev e202 : Expr := (Expr.app e33 e201)
private abbrev e203 : Expr := (Expr.app e202 e5)
private abbrev e12526 : Expr := (Expr.app e4965 e854)
private abbrev e12527 : Expr := (Expr.pi e12526 e2267)
private abbrev e12528 : Expr := (Expr.lam e203 e12527)
private abbrev e12529 : Expr := (Expr.lam e1 e12528)
private abbrev e12530 : Expr := (Expr.app e901 e12529)
private abbrev e12531 : Expr := (Expr.app e12530 e7)
private abbrev e12532 : Expr := (Expr.app e12531 e5)
private abbrev e12533 : Expr := (Expr.app e4965 e201)
private abbrev e12534 : Expr := (Expr.pi e12533 e2277)
private abbrev e2281 : Expr := (Expr.app e179 e854)
private abbrev e2282 : Expr := (Expr.app e2281 e45)
private abbrev e2283 : Expr := (Expr.app e2282 e8)
private abbrev e2284 : Expr := (Expr.app e2280 e2283)
private abbrev e2285 : Expr := (Expr.app e199 e854)
private abbrev e856 : Expr := (Expr.bvar 13)
private abbrev e857 : Expr := (Expr.app e33 e856)
private abbrev e858 : Expr := (Expr.app e857 e5)
private abbrev e12535 : Expr := (Expr.app e4965 e949)
private abbrev e12536 : Expr := (Expr.pi e12535 e2289)
private abbrev e12537 : Expr := (Expr.lam e858 e12536)
private abbrev e12538 : Expr := (Expr.lam e1 e12537)
private abbrev e12539 : Expr := (Expr.app e2285 e12538)
private abbrev e12540 : Expr := (Expr.app e12539 e45)
private abbrev e12541 : Expr := (Expr.app e12540 e8)
private abbrev e12542 : Expr := (Expr.app e12541 e7)
private abbrev e12543 : Expr := (Expr.app e12542 e5)
private abbrev e12544 : Expr := (Expr.app e2284 e12543)
private abbrev e12545 : Expr := (Expr.pi e12534 e12544)
private abbrev e12546 : Expr := (Expr.pi e12532 e12545)
private abbrev e12547 : Expr := (Expr.pi e2263 e12546)
private abbrev e12548 : Expr := (Expr.pi e1 e12547)
private abbrev e12549 : Expr := (Expr.pi e12512 e12548)
private abbrev e12550 : Expr := (Expr.pi e12549 e2305)
private abbrev e12551 : Expr := (Expr.pi e12525 e12550)
private abbrev e12552 : Expr := (Expr.pi e12518 e12551)
private abbrev e12553 : Expr := (Expr.pi e2237 e12552)
private abbrev e12554 : Expr := (Expr.pi e12511 e12553)
private abbrev e12555 : Expr := (Expr.pi e1 e12554)
private abbrev e12556 : Expr := (Expr.pi e12510 e12555)
private abbrev e12557 : Expr := (Expr.pi e12499 e12556)
private abbrev e12558 : Expr := (Expr.pi e1 e12557)
private abbrev e2221 : Expr := (Expr.pi e665 e2220)
private abbrev e2222 : Expr := (Expr.pi e1 e2221)
private abbrev e714 : Expr := (Expr.app e46 e8)
private abbrev e148 : Expr := (Expr.app e33 e147)
private abbrev e2223 : Expr := (Expr.app e148 e97)
private abbrev e2226 : Expr := (Expr.pi e2223 e2225)
private abbrev e2227 : Expr := (Expr.lam e122 e2226)
private abbrev e2228 : Expr := (Expr.lam e1 e2227)
private abbrev e2229 : Expr := (Expr.app e120 e2228)
private abbrev e2230 : Expr := (Expr.app e2229 e8)
private abbrev e2231 : Expr := (Expr.app e2230 e5)
private abbrev e2232 : Expr := (Expr.pi e2231 e9)
private abbrev e2233 : Expr := (Expr.pi e675 e2232)
private abbrev e2234 : Expr := (Expr.pi e714 e2233)
private abbrev e2235 : Expr := (Expr.pi e1 e2234)
private abbrev e2236 : Expr := (Expr.app e88 e45)
private abbrev e2238 : Expr := (Expr.app e820 e147)
private abbrev e2242 : Expr := (Expr.pi e2238 e2241)
private abbrev e2243 : Expr := (Expr.lam e99 e2242)
private abbrev e2244 : Expr := (Expr.lam e1 e2243)
private abbrev e2245 : Expr := (Expr.app e70 e2244)
private abbrev e2246 : Expr := (Expr.app e2245 e8)
private abbrev e2247 : Expr := (Expr.app e2246 e5)
private abbrev e830 : Expr := (Expr.app e33 e180)
private abbrev e2253 : Expr := (Expr.app e830 e161)
private abbrev e2256 : Expr := (Expr.pi e2253 e2255)
private abbrev e2257 : Expr := (Expr.lam e821 e2256)
private abbrev e2258 : Expr := (Expr.lam e1 e2257)
private abbrev e2259 : Expr := (Expr.app e2252 e2258)
private abbrev e2260 : Expr := (Expr.app e2251 e2259)
private abbrev e2261 : Expr := (Expr.pi e2223 e2260)
private abbrev e2264 : Expr := (Expr.app e857 e854)
private abbrev e2268 : Expr := (Expr.pi e2264 e2267)
private abbrev e2269 : Expr := (Expr.lam e203 e2268)
private abbrev e2270 : Expr := (Expr.lam e1 e2269)
private abbrev e2271 : Expr := (Expr.app e901 e2270)
private abbrev e2272 : Expr := (Expr.app e2271 e7)
private abbrev e2273 : Expr := (Expr.app e2272 e5)
private abbrev e975 : Expr := (Expr.app e33 e854)
private abbrev e2274 : Expr := (Expr.app e975 e201)
private abbrev e2278 : Expr := (Expr.pi e2274 e2277)
private abbrev e1067 : Expr := (Expr.bvar 15)
private abbrev e1068 : Expr := (Expr.app e33 e1067)
private abbrev e2286 : Expr := (Expr.app e1068 e949)
private abbrev e2290 : Expr := (Expr.pi e2286 e2289)
private abbrev e2291 : Expr := (Expr.lam e858 e2290)
private abbrev e2292 : Expr := (Expr.lam e1 e2291)
private abbrev e2293 : Expr := (Expr.app e2285 e2292)
private abbrev e2294 : Expr := (Expr.app e2293 e45)
private abbrev e2295 : Expr := (Expr.app e2294 e8)
private abbrev e2296 : Expr := (Expr.app e2295 e7)
private abbrev e2297 : Expr := (Expr.app e2296 e5)
private abbrev e2298 : Expr := (Expr.app e2284 e2297)
private abbrev e2299 : Expr := (Expr.pi e2278 e2298)
private abbrev e2300 : Expr := (Expr.pi e2273 e2299)
private abbrev e2301 : Expr := (Expr.pi e2263 e2300)
private abbrev e2302 : Expr := (Expr.pi e1 e2301)
private abbrev e2303 : Expr := (Expr.pi e2238 e2302)
private abbrev e2306 : Expr := (Expr.pi e2303 e2305)
private abbrev e2307 : Expr := (Expr.pi e2261 e2306)
private abbrev e2308 : Expr := (Expr.pi e2247 e2307)
private abbrev e2309 : Expr := (Expr.pi e2237 e2308)
private abbrev e2310 : Expr := (Expr.pi e2236 e2309)
private abbrev e2311 : Expr := (Expr.pi e1 e2310)
private abbrev e2312 : Expr := (Expr.pi e2235 e2311)
private abbrev e2313 : Expr := (Expr.pi e2222 e2312)
private abbrev e2314 : Expr := (Expr.pi e1 e2313)
private abbrev e2315 : Expr := (Expr.pi e1 e2314)
private abbrev e13972 : Expr := (Expr.pi e12863 e9)
private abbrev e13973 : Expr := (Expr.pi e12594 e13972)
private abbrev e13974 : Expr := (Expr.pi e1 e13973)
private abbrev e13975 : Expr := (Expr.app e12564 e45)
private abbrev e13976 : Expr := (Expr.app e13975 e7)
private abbrev e13977 : Expr := (Expr.app e13976 e5)
private abbrev e13978 : Expr := (Expr.app e45 e4972)
private abbrev e13979 : Expr := (Expr.app e13978 e12584)
private abbrev e13980 : Expr := (Expr.app e12586 e50)
private abbrev e13981 : Expr := (Expr.app e13979 e13980)
private abbrev e13982 : Expr := (Expr.app e12564 e147)
private abbrev e13983 : Expr := (Expr.app e13982 e7)
private abbrev e13984 : Expr := (Expr.app e13983 e5)
private abbrev e13985 : Expr := (Expr.app e174 e12604)
private abbrev e13986 : Expr := (Expr.app e12606 e161)
private abbrev e13987 : Expr := (Expr.app e13986 e45)
private abbrev e13988 : Expr := (Expr.app e13987 e8)
private abbrev e13989 : Expr := (Expr.app e13988 e7)
private abbrev e13990 : Expr := (Expr.app e13989 e5)
private abbrev e13991 : Expr := (Expr.app e13985 e13990)
private abbrev e13992 : Expr := (Expr.pi e172 e13991)
private abbrev e13993 : Expr := (Expr.pi e13984 e13992)
private abbrev e13994 : Expr := (Expr.pi e12594 e13993)
private abbrev e13995 : Expr := (Expr.pi e1 e13994)
private abbrev e13996 : Expr := (Expr.pi e13995 e220)
private abbrev e13997 : Expr := (Expr.pi e13981 e13996)
private abbrev e13998 : Expr := (Expr.pi e13977 e13997)
private abbrev e13999 : Expr := (Expr.pi e12594 e13998)
private abbrev e14000 : Expr := (Expr.pi e1 e13999)
private abbrev e14001 : Expr := (Expr.pi e13974 e14000)
private abbrev e14002 : Expr := (Expr.pi e12685 e14001)
private abbrev e13124 : Expr := (Expr.app e818 e4972)
private abbrev e14003 : Expr := (Expr.pi e12651 e9)
private abbrev e14004 : Expr := (Expr.pi e12594 e14003)
private abbrev e14005 : Expr := (Expr.pi e1 e14004)
private abbrev e14006 : Expr := (Expr.app e13979 e12647)
private abbrev e14007 : Expr := (Expr.app e13985 e12660)
private abbrev e14008 : Expr := (Expr.pi e12873 e14007)
private abbrev e14009 : Expr := (Expr.pi e12651 e14008)
private abbrev e14010 : Expr := (Expr.pi e12594 e14009)
private abbrev e14011 : Expr := (Expr.pi e1 e14010)
private abbrev e14012 : Expr := (Expr.pi e14011 e220)
private abbrev e14013 : Expr := (Expr.pi e14006 e14012)
private abbrev e14014 : Expr := (Expr.pi e12651 e14013)
private abbrev e14015 : Expr := (Expr.pi e12594 e14014)
private abbrev e14016 : Expr := (Expr.pi e1 e14015)
private abbrev e14017 : Expr := (Expr.pi e14005 e14016)
private abbrev e13413 : Expr := (Expr.app e13124 e12639)
private abbrev e14018 : Expr := (Expr.app e12593 e8049)
private abbrev e14041 : Expr := (Expr.pi e14018 e9)
private abbrev e14019 : Expr := (Expr.app e12640 e8049)
private abbrev e14032 : Expr := (Expr.fvar 9 e14018)
private abbrev e14033 : Expr := (Expr.app e14019 e14032)
private abbrev e13682 : Expr := (Expr.app e839 e8886)
private abbrev e14021 : Expr := (Expr.app e13682 e8049)
private abbrev e14048 : Expr := (Expr.pi e12737 e7669)
private abbrev e13684 : Expr := (Expr.app e846 e12737)
private abbrev e13847 : Expr := (Expr.app e13684 e12756)
private abbrev e14022 : Expr := (Expr.app e13847 e14018)
private abbrev e14034 : Expr := (Expr.app e14022 e14032)
private abbrev e14050 : Expr := (Expr.pi e12757 e7669)
private abbrev e13850 : Expr := (Expr.app e846 e12757)
private abbrev e13886 : Expr := (Expr.app e13850 e12767)
private abbrev e14051 : Expr := (Expr.pi e14033 e9)
private abbrev e14035 : Expr := (Expr.app e13886 e14033)
private abbrev e14042 : Expr := (Expr.fvar 10 e14033)
private abbrev e14043 : Expr := (Expr.app e14035 e14042)
private abbrev e14044 : Expr := (Expr.pi e14043 e12768)
private abbrev e14052 : Expr := (Expr.fvar 11 e14043)
private abbrev e14045 : Expr := (Expr.pi e14034 e14044)
private abbrev e14049 : Expr := (Expr.fvar 11 e14034)
private abbrev e14046 : Expr := (Expr.pi e14021 e14045)
private abbrev e14047 : Expr := (Expr.fvar 11 e14021)
private abbrev e14036 : Expr := (Expr.app e14035 e8)
private abbrev e14037 : Expr := (Expr.pi e14036 e12768)
private abbrev e14038 : Expr := (Expr.pi e14034 e14037)
private abbrev e14039 : Expr := (Expr.pi e14021 e14038)
private abbrev e14040 : Expr := (Expr.lam e14033 e14039)
private abbrev e14020 : Expr := (Expr.app e14019 e5)
private abbrev e14053 : Expr := (Expr.pi e14020 e9)
private abbrev e14054 : Expr := (Expr.pi e14018 e14053)
private abbrev e14023 : Expr := (Expr.app e14022 e8)
private abbrev e14024 : Expr := (Expr.app e14019 e45)
private abbrev e14025 : Expr := (Expr.app e13886 e14024)
private abbrev e14026 : Expr := (Expr.app e14025 e8)
private abbrev e14027 : Expr := (Expr.pi e14026 e12768)
private abbrev e14028 : Expr := (Expr.pi e14023 e14027)
private abbrev e14029 : Expr := (Expr.pi e14021 e14028)
private abbrev e14030 : Expr := (Expr.lam e14020 e14029)
private abbrev e14031 : Expr := (Expr.lam e14018 e14030)
private abbrev e13683 : Expr := (Expr.app e13682 e8)
private abbrev e13132 : Expr := (Expr.app e12593 e45)
private abbrev e13848 : Expr := (Expr.app e13847 e13132)
private abbrev e13849 : Expr := (Expr.app e13848 e8)
private abbrev e13418 : Expr := (Expr.app e12640 e50)
private abbrev e13419 : Expr := (Expr.app e13418 e45)
private abbrev e13887 : Expr := (Expr.app e13886 e13419)
private abbrev e13888 : Expr := (Expr.app e13887 e8)
private abbrev e13889 : Expr := (Expr.pi e13888 e12768)
private abbrev e13890 : Expr := (Expr.pi e13849 e13889)
private abbrev e13891 : Expr := (Expr.pi e13683 e13890)
private abbrev e13892 : Expr := (Expr.lam e12651 e13891)
private abbrev e13893 : Expr := (Expr.lam e12594 e13892)
private abbrev e13894 : Expr := (Expr.lam e1 e13893)
private abbrev e14055 : Expr := (Expr.app e13894 e4972)
private abbrev e14056 : Expr := (Expr.app e14055 e12584)
private abbrev e14057 : Expr := (Expr.app e14056 e12647)
private abbrev e14058 : Expr := (Expr.app e13894 e173)
private abbrev e14059 : Expr := (Expr.app e14058 e12604)
private abbrev e14060 : Expr := (Expr.app e14059 e12660)
private abbrev e14061 : Expr := (Expr.pi e12873 e14060)
private abbrev e14062 : Expr := (Expr.pi e12651 e14061)
private abbrev e14063 : Expr := (Expr.pi e12594 e14062)
private abbrev e14064 : Expr := (Expr.pi e1 e14063)
private abbrev e14065 : Expr := (Expr.app e13894 e50)
private abbrev e14066 : Expr := (Expr.app e14065 e45)
private abbrev e14067 : Expr := (Expr.app e14066 e8)
private abbrev e14068 : Expr := (Expr.pi e14064 e14067)
private abbrev e14069 : Expr := (Expr.pi e14057 e14068)
private abbrev e14070 : Expr := (Expr.pi e12651 e14069)
private abbrev e14071 : Expr := (Expr.pi e12594 e14070)
private abbrev e14072 : Expr := (Expr.pi e1 e14071)
private abbrev e13895 : Expr := (Expr.app e13413 e13894)
private abbrev e14073 : Expr := (Expr.app e13894 e8886)
private abbrev e14074 : Expr := (Expr.app e14073 e45)
private abbrev e14075 : Expr := (Expr.app e14074 e8)
private abbrev e14076 : Expr := (Expr.pi e14064 e14075)
private abbrev e14077 : Expr := (Expr.pi e14057 e14076)
private abbrev e14078 : Expr := (Expr.pi e12739 e14077)
private abbrev e14079 : Expr := (Expr.pi e12763 e14078)
private abbrev e13896 : Expr := (Expr.app e13895 e8886)
private abbrev e14080 : Expr := (Expr.app e14073 e12756)
private abbrev e14081 : Expr := (Expr.app e14080 e8)
private abbrev e14082 : Expr := (Expr.pi e14064 e14081)
private abbrev e14083 : Expr := (Expr.pi e14057 e14082)
private abbrev e14084 : Expr := (Expr.pi e12757 e14083)
private abbrev e13897 : Expr := (Expr.app e13896 e12756)
private abbrev e14085 : Expr := (Expr.app e14080 e12767)
private abbrev e14086 : Expr := (Expr.pi e14064 e14085)
private abbrev e14087 : Expr := (Expr.pi e14057 e14086)
private abbrev e13898 : Expr := (Expr.app e13897 e12767)
private abbrev e13706 : Expr := (Expr.app e13682 e4972)
private abbrev e14093 : Expr := (Expr.app e5 e4972)
private abbrev e14094 : Expr := (Expr.app e839 e4972)
private abbrev e14095 : Expr := (Expr.app e14094 e5)
private abbrev e14096 : Expr := (Expr.pi e14095 e360)
private abbrev e14097 : Expr := (Expr.pi e1 e14096)
private abbrev e14098 : Expr := (Expr.pi e14093 e14097)
private abbrev e14099 : Expr := (Expr.pi e28 e14098)
private abbrev e13158 : Expr := (Expr.app e899 e4972)
private abbrev e14100 : Expr := (Expr.app e12559 e7638)
private abbrev e14134 : Expr := (Expr.app e12593 e7638)
private abbrev e14135 : Expr := (Expr.pi e14134 e9)
private abbrev e14101 : Expr := (Expr.app e12640 e7638)
private abbrev e14120 : Expr := (Expr.fvar 7 e14100)
private abbrev e14136 : Expr := (Expr.app e12703 e7638)
private abbrev e14137 : Expr := (Expr.app e12705 e7638)
private abbrev e14121 : Expr := (Expr.app e14101 e14120)
private abbrev e14145 : Expr := (Expr.pi e14100 e7669)
private abbrev e14103 : Expr := (Expr.app e846 e14100)
private abbrev e14122 : Expr := (Expr.app e14103 e14120)
private abbrev e14146 : Expr := (Expr.pi e12780 e9)
private abbrev e14123 : Expr := (Expr.app e14122 e12780)
private abbrev e14124 : Expr := (Expr.app e14123 e12584)
private abbrev e14148 : Expr := (Expr.pi e14121 e7669)
private abbrev e14125 : Expr := (Expr.app e846 e14121)
private abbrev e14138 : Expr := (Expr.fvar 8 e14121)
private abbrev e14139 : Expr := (Expr.app e14125 e14138)
private abbrev e14140 : Expr := (Expr.app e14139 e12783)
private abbrev e14141 : Expr := (Expr.app e14140 e12647)
private abbrev e14102 : Expr := (Expr.app e14101 e5)
private abbrev e14150 : Expr := (Expr.pi e14102 e9)
private abbrev e14151 : Expr := (Expr.pi e14100 e14150)
private abbrev e14152 : Expr := (Expr.pi e4973 e14151)
private abbrev e14112 : Expr := (Expr.app e12712 e7638)
private abbrev e14113 : Expr := (Expr.app e14112 e12694)
private abbrev e14153 : Expr := (Expr.pi e14121 e9)
private abbrev e14129 : Expr := (Expr.app e14113 e14120)
private abbrev e14142 : Expr := (Expr.app e14129 e14138)
private abbrev e14143 : Expr := (Expr.pi e14141 e14142)
private abbrev e14149 : Expr := (Expr.fvar 9 e14141)
private abbrev e14144 : Expr := (Expr.pi e14124 e14143)
private abbrev e14147 : Expr := (Expr.fvar 9 e14124)
private abbrev e14126 : Expr := (Expr.app e14125 e7)
private abbrev e14127 : Expr := (Expr.app e14126 e12783)
private abbrev e14128 : Expr := (Expr.app e14127 e12647)
private abbrev e14130 : Expr := (Expr.app e14129 e8)
private abbrev e14131 : Expr := (Expr.pi e14128 e14130)
private abbrev e14132 : Expr := (Expr.pi e14124 e14131)
private abbrev e14133 : Expr := (Expr.pi e14121 e14132)
private abbrev e14104 : Expr := (Expr.app e14103 e7)
private abbrev e14105 : Expr := (Expr.app e14104 e12780)
private abbrev e14106 : Expr := (Expr.app e14105 e12584)
private abbrev e14107 : Expr := (Expr.app e14101 e8)
private abbrev e14108 : Expr := (Expr.app e846 e14107)
private abbrev e14109 : Expr := (Expr.app e14108 e7)
private abbrev e14110 : Expr := (Expr.app e14109 e12783)
private abbrev e14111 : Expr := (Expr.app e14110 e12647)
private abbrev e14114 : Expr := (Expr.app e14113 e45)
private abbrev e14115 : Expr := (Expr.app e14114 e8)
private abbrev e14116 : Expr := (Expr.pi e14111 e14115)
private abbrev e14117 : Expr := (Expr.pi e14106 e14116)
private abbrev e14118 : Expr := (Expr.pi e14102 e14117)
private abbrev e14119 : Expr := (Expr.pi e14100 e14118)
private abbrev e13165 : Expr := (Expr.app e12559 e8)
private abbrev e13166 : Expr := (Expr.app e846 e13165)
private abbrev e13167 : Expr := (Expr.app e13166 e7)
private abbrev e13168 : Expr := (Expr.app e13167 e12780)
private abbrev e13169 : Expr := (Expr.app e13168 e12584)
private abbrev e13432 : Expr := (Expr.app e12640 e45)
private abbrev e13433 : Expr := (Expr.app e13432 e8)
private abbrev e13434 : Expr := (Expr.app e846 e13433)
private abbrev e13435 : Expr := (Expr.app e13434 e7)
private abbrev e13436 : Expr := (Expr.app e13435 e12783)
private abbrev e13437 : Expr := (Expr.app e13436 e12647)
private abbrev e13589 : Expr := (Expr.app e12712 e50)
private abbrev e13755 : Expr := (Expr.app e13589 e12694)
private abbrev e13756 : Expr := (Expr.app e13755 e45)
private abbrev e13757 : Expr := (Expr.app e13756 e8)
private abbrev e13758 : Expr := (Expr.pi e13437 e13757)
private abbrev e13759 : Expr := (Expr.pi e13169 e13758)
private abbrev e13760 : Expr := (Expr.pi e12651 e13759)
private abbrev e13761 : Expr := (Expr.pi e12565 e13760)
private abbrev e13762 : Expr := (Expr.lam e1 e13761)
private abbrev e14154 : Expr := (Expr.app e13762 e4972)
private abbrev e14155 : Expr := (Expr.app e13762 e7)
private abbrev e14156 : Expr := (Expr.pi e14095 e14155)
private abbrev e14157 : Expr := (Expr.pi e1 e14156)
private abbrev e14158 : Expr := (Expr.pi e14154 e14157)
private abbrev e13763 : Expr := (Expr.app e13158 e13762)
private abbrev e14159 : Expr := (Expr.fvar 9 e12774)
private abbrev e14160 : Expr := (Expr.app e12775 e14159)
private abbrev e14178 : Expr := (Expr.pi e12774 e7669)
private abbrev e13187 : Expr := (Expr.app e846 e12774)
private abbrev e14161 : Expr := (Expr.app e13187 e14159)
private abbrev e14162 : Expr := (Expr.app e14161 e12780)
private abbrev e14163 : Expr := (Expr.app e14162 e12584)
private abbrev e14184 : Expr := (Expr.pi e12774 e9)
private abbrev e14185 : Expr := (Expr.app e7796 e12774)
private abbrev e14186 : Expr := (Expr.app e14185 e45)
private abbrev e14187 : Expr := (Expr.app e14186 e5)
private abbrev e14188 : Expr := (Expr.pi e14187 e360)
private abbrev e14189 : Expr := (Expr.pi e12774 e14188)
private abbrev e14190 : Expr := (Expr.pi e777 e14189)
private abbrev e14191 : Expr := (Expr.pi e14184 e14190)
private abbrev e14192 : Expr := (Expr.pi e12774 e14191)
private abbrev e13191 : Expr := (Expr.app e943 e12774)
private abbrev e14193 : Expr := (Expr.app e5 e12584)
private abbrev e14194 : Expr := (Expr.app e14185 e12584)
private abbrev e14195 : Expr := (Expr.app e14194 e5)
private abbrev e14196 : Expr := (Expr.pi e14195 e360)
private abbrev e14197 : Expr := (Expr.pi e12774 e14196)
private abbrev e14198 : Expr := (Expr.pi e14193 e14197)
private abbrev e14199 : Expr := (Expr.pi e14184 e14198)
private abbrev e13192 : Expr := (Expr.app e13191 e12584)
private abbrev e14200 : Expr := (Expr.fvar 6 e12774)
private abbrev e14201 : Expr := (Expr.app e12775 e14200)
private abbrev e14216 : Expr := (Expr.pi e14201 e7669)
private abbrev e14202 : Expr := (Expr.app e846 e14201)
private abbrev e14210 : Expr := (Expr.fvar 7 e14201)
private abbrev e14211 : Expr := (Expr.app e14202 e14210)
private abbrev e14212 : Expr := (Expr.app e14211 e12783)
private abbrev e14213 : Expr := (Expr.app e14212 e12647)
private abbrev e13764 : Expr := (Expr.app e12713 e12694)
private abbrev e14218 : Expr := (Expr.pi e14201 e9)
private abbrev e14206 : Expr := (Expr.app e13764 e14200)
private abbrev e14214 : Expr := (Expr.app e14206 e14210)
private abbrev e14215 : Expr := (Expr.pi e14213 e14214)
private abbrev e14217 : Expr := (Expr.fvar 8 e14213)
private abbrev e14203 : Expr := (Expr.app e14202 e5)
private abbrev e14204 : Expr := (Expr.app e14203 e12783)
private abbrev e14205 : Expr := (Expr.app e14204 e12647)
private abbrev e14207 : Expr := (Expr.app e14206 e7)
private abbrev e14208 : Expr := (Expr.pi e14205 e14207)
private abbrev e14209 : Expr := (Expr.pi e14201 e14208)
private abbrev e13444 : Expr := (Expr.app e12775 e7)
private abbrev e13445 : Expr := (Expr.app e846 e13444)
private abbrev e13446 : Expr := (Expr.app e13445 e5)
private abbrev e13447 : Expr := (Expr.app e13446 e12783)
private abbrev e13448 : Expr := (Expr.app e13447 e12647)
private abbrev e13765 : Expr := (Expr.app e13764 e8)
private abbrev e13766 : Expr := (Expr.app e13765 e7)
private abbrev e13767 : Expr := (Expr.pi e13448 e13766)
private abbrev e13768 : Expr := (Expr.pi e12776 e13767)
private abbrev e13769 : Expr := (Expr.lam e12774 e13768)
private abbrev e14219 : Expr := (Expr.app e13769 e12584)
private abbrev e14220 : Expr := (Expr.app e13769 e7)
private abbrev e14221 : Expr := (Expr.pi e14195 e14220)
private abbrev e14222 : Expr := (Expr.pi e12774 e14221)
private abbrev e14223 : Expr := (Expr.pi e14219 e14222)
private abbrev e13770 : Expr := (Expr.app e13192 e13769)
private abbrev e14237 : Expr := (Expr.pi e12783 e7669)
private abbrev e13453 : Expr := (Expr.app e846 e12783)
private abbrev e14224 : Expr := (Expr.fvar 9 e12783)
private abbrev e14225 : Expr := (Expr.app e13453 e14224)
private abbrev e14226 : Expr := (Expr.app e14225 e12783)
private abbrev e14227 : Expr := (Expr.app e14226 e12647)
private abbrev e14242 : Expr := (Expr.app e7796 e12783)
private abbrev e14243 : Expr := (Expr.app e14242 e45)
private abbrev e14244 : Expr := (Expr.app e14243 e5)
private abbrev e14245 : Expr := (Expr.pi e14244 e360)
private abbrev e14246 : Expr := (Expr.pi e12783 e14245)
private abbrev e14247 : Expr := (Expr.pi e777 e14246)
private abbrev e14248 : Expr := (Expr.pi e12784 e14247)
private abbrev e14249 : Expr := (Expr.pi e12783 e14248)
private abbrev e13457 : Expr := (Expr.app e943 e12783)
private abbrev e14250 : Expr := (Expr.app e5 e12647)
private abbrev e14251 : Expr := (Expr.app e14242 e12647)
private abbrev e14252 : Expr := (Expr.app e14251 e5)
private abbrev e14253 : Expr := (Expr.pi e14252 e360)
private abbrev e14254 : Expr := (Expr.pi e12783 e14253)
private abbrev e14255 : Expr := (Expr.pi e14250 e14254)
private abbrev e14256 : Expr := (Expr.pi e12784 e14255)
private abbrev e13458 : Expr := (Expr.app e13457 e12647)
private abbrev e13771 : Expr := (Expr.app e13764 e12584)
private abbrev e14257 : Expr := (Expr.fvar 6 e12783)
private abbrev e14258 : Expr := (Expr.app e13771 e14257)
private abbrev e13772 : Expr := (Expr.app e13771 e5)
private abbrev e13773 : Expr := (Expr.lam e12783 e13772)
private abbrev e14259 : Expr := (Expr.app e13773 e12647)
private abbrev e14260 : Expr := (Expr.app e13773 e7)
private abbrev e14261 : Expr := (Expr.pi e14252 e14260)
private abbrev e14262 : Expr := (Expr.pi e12783 e14261)
private abbrev e14263 : Expr := (Expr.pi e14259 e14262)
private abbrev e13774 : Expr := (Expr.app e13458 e13773)
private abbrev e14264 : Expr := (Expr.app e13771 e12647)
private abbrev e13915 : Expr := (Expr.app e12789 e12694)
private abbrev e13916 : Expr := (Expr.app e13774 e13915)
private abbrev e14265 : Expr := (Expr.app e14251 e14224)
private abbrev e14266 : Expr := (Expr.app e13773 e14224)
private abbrev e14267 : Expr := (Expr.pi e14265 e14266)
private abbrev e14228 : Expr := (Expr.app e13916 e14224)
private abbrev e14268 : Expr := (Expr.app e14242 e7)
private abbrev e14269 : Expr := (Expr.app e14268 e5)
private abbrev e14270 : Expr := (Expr.app e14268 e8)
private abbrev e14271 : Expr := (Expr.pi e14269 e14270)
private abbrev e14272 : Expr := (Expr.pi e12783 e14271)
private abbrev e14273 : Expr := (Expr.pi e12783 e14272)
private abbrev e13463 : Expr := (Expr.app e1010 e12783)
private abbrev e14274 : Expr := (Expr.app e14242 e14224)
private abbrev e14275 : Expr := (Expr.app e14274 e5)
private abbrev e14276 : Expr := (Expr.app e14268 e14224)
private abbrev e14277 : Expr := (Expr.pi e14275 e14276)
private abbrev e14278 : Expr := (Expr.pi e12783 e14277)
private abbrev e14229 : Expr := (Expr.app e13463 e14224)
private abbrev e14279 : Expr := (Expr.app e14274 e12647)
private abbrev e14280 : Expr := (Expr.pi e14279 e14265)
private abbrev e14230 : Expr := (Expr.app e14229 e12647)
private abbrev e14281 : Expr := (Expr.app e13453 e7)
private abbrev e14282 : Expr := (Expr.app e14281 e12783)
private abbrev e14283 : Expr := (Expr.app e14282 e5)
private abbrev e14284 : Expr := (Expr.app e14242 e8)
private abbrev e14285 : Expr := (Expr.app e14284 e7)
private abbrev e14286 : Expr := (Expr.pi e14283 e14285)
private abbrev e14287 : Expr := (Expr.pi e12783 e14286)
private abbrev e14288 : Expr := (Expr.pi e12783 e14287)
private abbrev e13466 : Expr := (Expr.app e1025 e12783)
private abbrev e14289 : Expr := (Expr.app e14226 e5)
private abbrev e14290 : Expr := (Expr.app e14274 e7)
private abbrev e14291 : Expr := (Expr.pi e14289 e14290)
private abbrev e14292 : Expr := (Expr.pi e12783 e14291)
private abbrev e14231 : Expr := (Expr.app e13466 e14224)
private abbrev e14293 : Expr := (Expr.pi e14227 e14279)
private abbrev e14232 : Expr := (Expr.app e14231 e12647)
private abbrev e14238 : Expr := (Expr.fvar 10 e14227)
private abbrev e14239 : Expr := (Expr.app e14232 e14238)
private abbrev e14240 : Expr := (Expr.app e14230 e14239)
private abbrev e14241 : Expr := (Expr.app e14228 e14240)
private abbrev e14294 : Expr := (Expr.pi e14227 e14266)
private abbrev e14233 : Expr := (Expr.app e14232 e5)
private abbrev e14234 : Expr := (Expr.app e14230 e14233)
private abbrev e14235 : Expr := (Expr.app e14228 e14234)
private abbrev e14236 : Expr := (Expr.lam e14227 e14235)
private abbrev e13454 : Expr := (Expr.app e13453 e5)
private abbrev e13455 : Expr := (Expr.app e13454 e12783)
private abbrev e13456 : Expr := (Expr.app e13455 e12647)
private abbrev e14295 : Expr := (Expr.pi e13456 e14260)
private abbrev e14296 : Expr := (Expr.pi e12783 e14295)
private abbrev e13917 : Expr := (Expr.app e13916 e7)
private abbrev e13464 : Expr := (Expr.app e13463 e7)
private abbrev e13465 : Expr := (Expr.app e13464 e12647)
private abbrev e13467 : Expr := (Expr.app e13466 e7)
private abbrev e13468 : Expr := (Expr.app e13467 e12647)
private abbrev e13469 : Expr := (Expr.app e13468 e5)
private abbrev e13470 : Expr := (Expr.app e13465 e13469)
private abbrev e13918 : Expr := (Expr.app e13917 e13470)
private abbrev e13919 : Expr := (Expr.lam e13456 e13918)
private abbrev e13920 : Expr := (Expr.lam e12783 e13919)
private abbrev e14297 : Expr := (Expr.app e13771 e7)
private abbrev e14298 : Expr := (Expr.pi e13456 e14297)
private abbrev e14299 : Expr := (Expr.pi e12783 e14298)
private abbrev e14304 : Expr := (Expr.app e13773 e14257)
private abbrev e14300 : Expr := (Expr.app e13453 e14257)
private abbrev e14301 : Expr := (Expr.app e14300 e12783)
private abbrev e14302 : Expr := (Expr.app e14301 e12647)
private abbrev e14305 : Expr := (Expr.pi e14302 e14304)
private abbrev e14303 : Expr := (Expr.pi e14302 e14258)
private abbrev e14306 : Expr := (Expr.fvar 7 e14302)
private abbrev e13921 : Expr := (Expr.app e13770 e13920)
private abbrev e14307 : Expr := (Expr.app e14194 e14159)
private abbrev e14308 : Expr := (Expr.app e13769 e14159)
private abbrev e14309 : Expr := (Expr.pi e14307 e14308)
private abbrev e14164 : Expr := (Expr.app e13921 e14159)
private abbrev e14310 : Expr := (Expr.app e14185 e7)
private abbrev e14311 : Expr := (Expr.app e14310 e5)
private abbrev e14312 : Expr := (Expr.app e14310 e8)
private abbrev e14313 : Expr := (Expr.pi e14311 e14312)
private abbrev e14314 : Expr := (Expr.pi e12774 e14313)
private abbrev e14315 : Expr := (Expr.pi e12774 e14314)
private abbrev e13242 : Expr := (Expr.app e1010 e12774)
private abbrev e14316 : Expr := (Expr.app e14185 e14159)
private abbrev e14317 : Expr := (Expr.app e14316 e5)
private abbrev e14318 : Expr := (Expr.app e14310 e14159)
private abbrev e14319 : Expr := (Expr.pi e14317 e14318)
private abbrev e14320 : Expr := (Expr.pi e12774 e14319)
private abbrev e14165 : Expr := (Expr.app e13242 e14159)
private abbrev e14321 : Expr := (Expr.app e14316 e12584)
private abbrev e14322 : Expr := (Expr.pi e14321 e14307)
private abbrev e14166 : Expr := (Expr.app e14165 e12584)
private abbrev e13188 : Expr := (Expr.app e13187 e7)
private abbrev e14323 : Expr := (Expr.app e13188 e12774)
private abbrev e14324 : Expr := (Expr.app e14323 e5)
private abbrev e14325 : Expr := (Expr.app e14185 e8)
private abbrev e14326 : Expr := (Expr.app e14325 e7)
private abbrev e14327 : Expr := (Expr.pi e14324 e14326)
private abbrev e14328 : Expr := (Expr.pi e12774 e14327)
private abbrev e14329 : Expr := (Expr.pi e12774 e14328)
private abbrev e13245 : Expr := (Expr.app e1025 e12774)
private abbrev e14330 : Expr := (Expr.app e14161 e12774)
private abbrev e14331 : Expr := (Expr.app e14330 e5)
private abbrev e14332 : Expr := (Expr.app e14316 e7)
private abbrev e14333 : Expr := (Expr.pi e14331 e14332)
private abbrev e14334 : Expr := (Expr.pi e12774 e14333)
private abbrev e14167 : Expr := (Expr.app e13245 e14159)
private abbrev e14335 : Expr := (Expr.app e14330 e12584)
private abbrev e14336 : Expr := (Expr.pi e14335 e14321)
private abbrev e14168 : Expr := (Expr.app e14167 e12584)
private abbrev e14179 : Expr := (Expr.fvar 11 e14163)
private abbrev e14180 : Expr := (Expr.app e14168 e14179)
private abbrev e14181 : Expr := (Expr.app e14166 e14180)
private abbrev e14182 : Expr := (Expr.app e14164 e14181)
private abbrev e14337 : Expr := (Expr.app e846 e14160)
private abbrev e14338 : Expr := (Expr.app e14337 e5)
private abbrev e14339 : Expr := (Expr.app e14338 e12783)
private abbrev e14340 : Expr := (Expr.app e14339 e12647)
private abbrev e14341 : Expr := (Expr.app e13764 e14159)
private abbrev e14342 : Expr := (Expr.app e14341 e7)
private abbrev e14343 : Expr := (Expr.pi e14340 e14342)
private abbrev e14344 : Expr := (Expr.pi e14160 e14343)
private abbrev e14175 : Expr := (Expr.fvar 10 e14160)
private abbrev e14345 : Expr := (Expr.app e14337 e14175)
private abbrev e14346 : Expr := (Expr.app e14345 e12783)
private abbrev e14347 : Expr := (Expr.app e14346 e12647)
private abbrev e14348 : Expr := (Expr.app e14341 e14175)
private abbrev e14349 : Expr := (Expr.pi e14347 e14348)
private abbrev e14183 : Expr := (Expr.app e14182 e14175)
private abbrev e14350 : Expr := (Expr.pi e14163 e14349)
private abbrev e14169 : Expr := (Expr.app e14168 e5)
private abbrev e14170 : Expr := (Expr.app e14166 e14169)
private abbrev e14171 : Expr := (Expr.app e14164 e14170)
private abbrev e14176 : Expr := (Expr.app e14171 e14175)
private abbrev e14177 : Expr := (Expr.lam e14163 e14176)
private abbrev e14351 : Expr := (Expr.app e14337 e7)
private abbrev e14352 : Expr := (Expr.app e14351 e12783)
private abbrev e14353 : Expr := (Expr.app e14352 e12647)
private abbrev e14354 : Expr := (Expr.app e14341 e8)
private abbrev e14355 : Expr := (Expr.pi e14353 e14354)
private abbrev e14356 : Expr := (Expr.pi e14163 e14355)
private abbrev e14357 : Expr := (Expr.pi e14160 e14356)
private abbrev e14172 : Expr := (Expr.app e14171 e7)
private abbrev e14173 : Expr := (Expr.lam e14163 e14172)
private abbrev e14174 : Expr := (Expr.lam e14160 e14173)
private abbrev e13189 : Expr := (Expr.app e13188 e12780)
private abbrev e13190 : Expr := (Expr.app e13189 e12584)
private abbrev e14358 : Expr := (Expr.app e12775 e8)
private abbrev e14359 : Expr := (Expr.app e846 e14358)
private abbrev e14360 : Expr := (Expr.app e14359 e7)
private abbrev e14361 : Expr := (Expr.app e14360 e12783)
private abbrev e14362 : Expr := (Expr.app e14361 e12647)
private abbrev e14363 : Expr := (Expr.app e13764 e45)
private abbrev e14364 : Expr := (Expr.app e14363 e8)
private abbrev e14365 : Expr := (Expr.pi e14362 e14364)
private abbrev e14366 : Expr := (Expr.pi e13190 e14365)
private abbrev e14367 : Expr := (Expr.pi e12776 e14366)
private abbrev e14368 : Expr := (Expr.pi e12774 e14367)
private abbrev e13922 : Expr := (Expr.app e13921 e8)
private abbrev e13243 : Expr := (Expr.app e13242 e8)
private abbrev e13244 : Expr := (Expr.app e13243 e12584)
private abbrev e13246 : Expr := (Expr.app e13245 e8)
private abbrev e13247 : Expr := (Expr.app e13246 e12584)
private abbrev e13248 : Expr := (Expr.app e13247 e5)
private abbrev e13249 : Expr := (Expr.app e13244 e13248)
private abbrev e13923 : Expr := (Expr.app e13922 e13249)
private abbrev e13924 : Expr := (Expr.app e13923 e7)
private abbrev e13925 : Expr := (Expr.lam e13190 e13924)
private abbrev e13926 : Expr := (Expr.lam e12776 e13925)
private abbrev e13927 : Expr := (Expr.lam e12774 e13926)
private abbrev e13928 : Expr := (Expr.app e13763 e13927)
private abbrev e14369 : Expr := (Expr.app e14094 e8886)
private abbrev e14370 : Expr := (Expr.app e13762 e8886)
private abbrev e14371 : Expr := (Expr.pi e14369 e14370)
private abbrev e13929 : Expr := (Expr.app e13928 e8886)
private abbrev e14372 : Expr := (Expr.app e13682 e5)
private abbrev e14373 : Expr := (Expr.app e2974 e8886)
private abbrev e14374 : Expr := (Expr.pi e14372 e14373)
private abbrev e14375 : Expr := (Expr.pi e1 e14374)
private abbrev e13708 : Expr := (Expr.app e1052 e8886)
private abbrev e14376 : Expr := (Expr.pi e13706 e14369)
private abbrev e13709 : Expr := (Expr.app e13708 e4972)
private abbrev e14088 : Expr := (Expr.fvar 9 e13706)
private abbrev e14089 : Expr := (Expr.app e13709 e14088)
private abbrev e14090 : Expr := (Expr.app e13929 e14089)
private abbrev e14377 : Expr := (Expr.app e13684 e7)
private abbrev e14378 : Expr := (Expr.app e14377 e12780)
private abbrev e14379 : Expr := (Expr.app e14378 e12584)
private abbrev e14380 : Expr := (Expr.app e12738 e8)
private abbrev e14381 : Expr := (Expr.app e846 e14380)
private abbrev e14382 : Expr := (Expr.app e14381 e7)
private abbrev e14383 : Expr := (Expr.app e14382 e12783)
private abbrev e14384 : Expr := (Expr.app e14383 e12647)
private abbrev e14385 : Expr := (Expr.pi e14384 e12751)
private abbrev e14386 : Expr := (Expr.pi e14379 e14385)
private abbrev e14387 : Expr := (Expr.pi e12739 e14386)
private abbrev e14388 : Expr := (Expr.pi e12737 e14387)
private abbrev e14389 : Expr := (Expr.app e13847 e12780)
private abbrev e14390 : Expr := (Expr.app e14389 e12584)
private abbrev e14391 : Expr := (Expr.app e13850 e7)
private abbrev e14392 : Expr := (Expr.app e14391 e12783)
private abbrev e14393 : Expr := (Expr.app e14392 e12647)
private abbrev e14394 : Expr := (Expr.pi e14393 e12759)
private abbrev e14395 : Expr := (Expr.pi e14390 e14394)
private abbrev e14396 : Expr := (Expr.pi e12757 e14395)
private abbrev e14091 : Expr := (Expr.app e14090 e12756)
private abbrev e14397 : Expr := (Expr.app e13886 e12783)
private abbrev e14398 : Expr := (Expr.app e14397 e12647)
private abbrev e14399 : Expr := (Expr.pi e14398 e12768)
private abbrev e14400 : Expr := (Expr.pi e14390 e14399)
private abbrev e14092 : Expr := (Expr.app e14091 e12767)
private abbrev e14401 : Expr := (Expr.pi e13706 e14400)
private abbrev e13710 : Expr := (Expr.app e13709 e5)
private abbrev e13930 : Expr := (Expr.app e13929 e13710)
private abbrev e13931 : Expr := (Expr.app e13930 e12756)
private abbrev e13932 : Expr := (Expr.app e13931 e12767)
private abbrev e13933 : Expr := (Expr.lam e13706 e13932)
private abbrev e14402 : Expr := (Expr.app e14389 e8)
private abbrev e14403 : Expr := (Expr.app e12775 e45)
private abbrev e14404 : Expr := (Expr.app e13886 e14403)
private abbrev e14405 : Expr := (Expr.app e14404 e8)
private abbrev e14406 : Expr := (Expr.pi e14405 e12768)
private abbrev e14407 : Expr := (Expr.pi e14402 e14406)
private abbrev e14408 : Expr := (Expr.pi e13706 e14407)
private abbrev e14409 : Expr := (Expr.lam e12776 e14408)
private abbrev e14410 : Expr := (Expr.lam e12780 e14409)
private abbrev e14411 : Expr := (Expr.app e14410 e12584)
private abbrev e14412 : Expr := (Expr.app e14397 e8)
private abbrev e14413 : Expr := (Expr.pi e14412 e12768)
private abbrev e14414 : Expr := (Expr.pi e14390 e14413)
private abbrev e14415 : Expr := (Expr.pi e13706 e14414)
private abbrev e14416 : Expr := (Expr.lam e12783 e14415)
private abbrev e14417 : Expr := (Expr.app e14416 e12647)
private abbrev e13934 : Expr := (Expr.app e13898 e13933)
private abbrev e14418 : Expr := (Expr.fvar 10 e1)
private abbrev e14419 : Expr := (Expr.app e12593 e14418)
private abbrev e14604 : Expr := (Expr.pi e14419 e9)
private abbrev e14420 : Expr := (Expr.app e12640 e14418)
private abbrev e14531 : Expr := (Expr.fvar 11 e14419)
private abbrev e14532 : Expr := (Expr.app e14420 e14531)
private abbrev e14652 : Expr := (Expr.app e12559 e14418)
private abbrev e14653 : Expr := (Expr.pi e14652 e9)
private abbrev e14654 : Expr := (Expr.pi e4973 e14653)
private abbrev e14422 : Expr := (Expr.app e12633 e14418)
private abbrev e14649 : Expr := (Expr.fvar 12 e4973)
private abbrev e14650 : Expr := (Expr.app e14422 e14649)
private abbrev e14655 : Expr := (Expr.app e12703 e14418)
private abbrev e14656 : Expr := (Expr.app e12705 e14418)
private abbrev e14651 : Expr := (Expr.app e14650 e14531)
private abbrev e14423 : Expr := (Expr.app e14422 e5)
private abbrev e14533 : Expr := (Expr.app e14423 e14531)
private abbrev e14534 : Expr := (Expr.pi e4973 e14533)
private abbrev e14426 : Expr := (Expr.app e37 e14418)
private abbrev e14427 : Expr := (Expr.app e13682 e14426)
private abbrev e14702 : Expr := (Expr.app e5 e14426)
private abbrev e14703 : Expr := (Expr.app e839 e14426)
private abbrev e14704 : Expr := (Expr.app e14703 e5)
private abbrev e14705 : Expr := (Expr.pi e14704 e360)
private abbrev e14706 : Expr := (Expr.pi e1 e14705)
private abbrev e14707 : Expr := (Expr.pi e14702 e14706)
private abbrev e14708 : Expr := (Expr.pi e28 e14707)
private abbrev e14428 : Expr := (Expr.app e899 e14426)
private abbrev e14709 : Expr := (Expr.fvar 14 e1)
private abbrev e14710 : Expr := (Expr.app e12559 e14709)
private abbrev e14744 : Expr := (Expr.app e12593 e14709)
private abbrev e14745 : Expr := (Expr.pi e14744 e9)
private abbrev e14711 : Expr := (Expr.app e12640 e14709)
private abbrev e14730 : Expr := (Expr.fvar 15 e14710)
private abbrev e14746 : Expr := (Expr.app e12703 e14709)
private abbrev e14747 : Expr := (Expr.app e12705 e14709)
private abbrev e14731 : Expr := (Expr.app e14711 e14730)
private abbrev e14755 : Expr := (Expr.pi e14710 e7669)
private abbrev e14713 : Expr := (Expr.app e846 e14710)
private abbrev e14732 : Expr := (Expr.app e14713 e14730)
private abbrev e14429 : Expr := (Expr.app e12593 e14426)
private abbrev e14756 : Expr := (Expr.pi e14429 e9)
private abbrev e14733 : Expr := (Expr.app e14732 e14429)
private abbrev e14757 : Expr := (Expr.pi e14419 e14429)
private abbrev e14431 : Expr := (Expr.app e12602 e14418)
private abbrev e14535 : Expr := (Expr.app e14431 e14531)
private abbrev e14734 : Expr := (Expr.app e14733 e14535)
private abbrev e14759 : Expr := (Expr.pi e14731 e7669)
private abbrev e14735 : Expr := (Expr.app e846 e14731)
private abbrev e14748 : Expr := (Expr.fvar 16 e14731)
private abbrev e14749 : Expr := (Expr.app e14735 e14748)
private abbrev e14434 : Expr := (Expr.app e12640 e14426)
private abbrev e14537 : Expr := (Expr.app e14434 e14535)
private abbrev e14760 : Expr := (Expr.pi e14537 e9)
private abbrev e14750 : Expr := (Expr.app e14749 e14537)
private abbrev e14421 : Expr := (Expr.app e14420 e5)
private abbrev e14761 : Expr := (Expr.app e12639 e14418)
private abbrev e14762 : Expr := (Expr.app e14761 e7)
private abbrev e14763 : Expr := (Expr.app e14431 e8)
private abbrev e14764 : Expr := (Expr.app e14434 e14763)
private abbrev e14765 : Expr := (Expr.pi e14762 e14764)
private abbrev e14766 : Expr := (Expr.pi e14421 e14765)
private abbrev e14767 : Expr := (Expr.pi e14419 e14766)
private abbrev e14438 : Expr := (Expr.app e12656 e14418)
private abbrev e14768 : Expr := (Expr.app e14761 e14531)
private abbrev e14769 : Expr := (Expr.pi e14768 e14537)
private abbrev e14770 : Expr := (Expr.pi e14532 e14769)
private abbrev e14539 : Expr := (Expr.app e14438 e14531)
private abbrev e14605 : Expr := (Expr.fvar 12 e14532)
private abbrev e14606 : Expr := (Expr.app e14539 e14605)
private abbrev e14657 : Expr := (Expr.fvar 13 e14534)
private abbrev e14771 : Expr := (Expr.app e14423 e7)
private abbrev e14772 : Expr := (Expr.pi e4973 e14771)
private abbrev e14773 : Expr := (Expr.lam e14652 e14772)
private abbrev e14774 : Expr := (Expr.app e14773 e14531)
private abbrev e14658 : Expr := (Expr.app e14606 e14657)
private abbrev e14751 : Expr := (Expr.app e14750 e14658)
private abbrev e14712 : Expr := (Expr.app e14711 e5)
private abbrev e14776 : Expr := (Expr.pi e14712 e9)
private abbrev e14777 : Expr := (Expr.pi e14710 e14776)
private abbrev e14778 : Expr := (Expr.pi e4973 e14777)
private abbrev e14722 : Expr := (Expr.app e12712 e14709)
private abbrev e14723 : Expr := (Expr.app e14722 e12694)
private abbrev e14779 : Expr := (Expr.pi e14731 e9)
private abbrev e14739 : Expr := (Expr.app e14723 e14730)
private abbrev e14752 : Expr := (Expr.app e14739 e14748)
private abbrev e14753 : Expr := (Expr.pi e14751 e14752)
private abbrev e14775 : Expr := (Expr.fvar 17 e14751)
private abbrev e14754 : Expr := (Expr.pi e14734 e14753)
private abbrev e14758 : Expr := (Expr.fvar 17 e14734)
private abbrev e14736 : Expr := (Expr.app e14735 e7)
private abbrev e14737 : Expr := (Expr.app e14736 e14537)
private abbrev e14738 : Expr := (Expr.app e14737 e14658)
private abbrev e14740 : Expr := (Expr.app e14739 e8)
private abbrev e14741 : Expr := (Expr.pi e14738 e14740)
private abbrev e14742 : Expr := (Expr.pi e14734 e14741)
private abbrev e14743 : Expr := (Expr.pi e14731 e14742)
private abbrev e14714 : Expr := (Expr.app e14713 e7)
private abbrev e14715 : Expr := (Expr.app e14714 e14429)
private abbrev e14716 : Expr := (Expr.app e14715 e14535)
private abbrev e14717 : Expr := (Expr.app e14711 e8)
private abbrev e14718 : Expr := (Expr.app e846 e14717)
private abbrev e14719 : Expr := (Expr.app e14718 e7)
private abbrev e14720 : Expr := (Expr.app e14719 e14537)
private abbrev e14721 : Expr := (Expr.app e14720 e14658)
private abbrev e14724 : Expr := (Expr.app e14723 e45)
private abbrev e14725 : Expr := (Expr.app e14724 e8)
private abbrev e14726 : Expr := (Expr.pi e14721 e14725)
private abbrev e14727 : Expr := (Expr.pi e14716 e14726)
private abbrev e14728 : Expr := (Expr.pi e14712 e14727)
private abbrev e14729 : Expr := (Expr.pi e14710 e14728)
private abbrev e14430 : Expr := (Expr.app e13167 e14429)
private abbrev e14536 : Expr := (Expr.app e14430 e14535)
private abbrev e14538 : Expr := (Expr.app e13435 e14537)
private abbrev e14659 : Expr := (Expr.app e14538 e14658)
private abbrev e14660 : Expr := (Expr.pi e14659 e13757)
private abbrev e14661 : Expr := (Expr.pi e14536 e14660)
private abbrev e14662 : Expr := (Expr.pi e12651 e14661)
private abbrev e14663 : Expr := (Expr.pi e12565 e14662)
private abbrev e14664 : Expr := (Expr.lam e1 e14663)
private abbrev e14780 : Expr := (Expr.app e14664 e14426)
private abbrev e14781 : Expr := (Expr.app e14664 e7)
private abbrev e14782 : Expr := (Expr.pi e14704 e14781)
private abbrev e14783 : Expr := (Expr.pi e1 e14782)
private abbrev e14784 : Expr := (Expr.pi e14780 e14783)
private abbrev e14665 : Expr := (Expr.app e14428 e14664)
private abbrev e14449 : Expr := (Expr.app e12559 e14426)
private abbrev e14785 : Expr := (Expr.fvar 14 e14449)
private abbrev e14801 : Expr := (Expr.app e12703 e14426)
private abbrev e14802 : Expr := (Expr.app e12705 e14426)
private abbrev e14786 : Expr := (Expr.app e14434 e14785)
private abbrev e14806 : Expr := (Expr.pi e14449 e7669)
private abbrev e14451 : Expr := (Expr.app e846 e14449)
private abbrev e14787 : Expr := (Expr.app e14451 e14785)
private abbrev e14788 : Expr := (Expr.app e14787 e14429)
private abbrev e14789 : Expr := (Expr.app e14788 e14535)
private abbrev e14812 : Expr := (Expr.pi e14449 e9)
private abbrev e14813 : Expr := (Expr.app e7796 e14449)
private abbrev e14814 : Expr := (Expr.app e14813 e45)
private abbrev e14815 : Expr := (Expr.app e14814 e5)
private abbrev e14816 : Expr := (Expr.pi e14815 e360)
private abbrev e14817 : Expr := (Expr.pi e14449 e14816)
private abbrev e14818 : Expr := (Expr.pi e777 e14817)
private abbrev e14819 : Expr := (Expr.pi e14812 e14818)
private abbrev e14820 : Expr := (Expr.pi e14449 e14819)
private abbrev e14456 : Expr := (Expr.app e943 e14449)
private abbrev e14821 : Expr := (Expr.app e5 e14535)
private abbrev e14822 : Expr := (Expr.app e14813 e14535)
private abbrev e14823 : Expr := (Expr.app e14822 e5)
private abbrev e14824 : Expr := (Expr.pi e14823 e360)
private abbrev e14825 : Expr := (Expr.pi e14449 e14824)
private abbrev e14826 : Expr := (Expr.pi e14821 e14825)
private abbrev e14827 : Expr := (Expr.pi e14812 e14826)
private abbrev e14550 : Expr := (Expr.app e14456 e14535)
private abbrev e14841 : Expr := (Expr.pi e14786 e7669)
private abbrev e14828 : Expr := (Expr.app e846 e14786)
private abbrev e14803 : Expr := (Expr.fvar 15 e14786)
private abbrev e14836 : Expr := (Expr.app e14828 e14803)
private abbrev e14837 : Expr := (Expr.app e14836 e14537)
private abbrev e14838 : Expr := (Expr.app e14837 e14658)
private abbrev e14450 : Expr := (Expr.app e14434 e5)
private abbrev e14843 : Expr := (Expr.pi e14450 e9)
private abbrev e14844 : Expr := (Expr.pi e14449 e14843)
private abbrev e14845 : Expr := (Expr.pi e4973 e14844)
private abbrev e14468 : Expr := (Expr.app e12712 e14426)
private abbrev e14469 : Expr := (Expr.app e14468 e12694)
private abbrev e14846 : Expr := (Expr.pi e14786 e9)
private abbrev e14832 : Expr := (Expr.app e14469 e14785)
private abbrev e14839 : Expr := (Expr.app e14832 e14803)
private abbrev e14840 : Expr := (Expr.pi e14838 e14839)
private abbrev e14842 : Expr := (Expr.fvar 16 e14838)
private abbrev e14829 : Expr := (Expr.app e14828 e5)
private abbrev e14830 : Expr := (Expr.app e14829 e14537)
private abbrev e14831 : Expr := (Expr.app e14830 e14658)
private abbrev e14833 : Expr := (Expr.app e14832 e7)
private abbrev e14834 : Expr := (Expr.pi e14831 e14833)
private abbrev e14835 : Expr := (Expr.pi e14786 e14834)
private abbrev e14458 : Expr := (Expr.app e14434 e7)
private abbrev e14459 : Expr := (Expr.app e846 e14458)
private abbrev e14460 : Expr := (Expr.app e14459 e5)
private abbrev e14551 : Expr := (Expr.app e14460 e14537)
private abbrev e14666 : Expr := (Expr.app e14551 e14658)
private abbrev e14470 : Expr := (Expr.app e14469 e8)
private abbrev e14471 : Expr := (Expr.app e14470 e7)
private abbrev e14667 : Expr := (Expr.pi e14666 e14471)
private abbrev e14668 : Expr := (Expr.pi e14450 e14667)
private abbrev e14669 : Expr := (Expr.lam e14449 e14668)
private abbrev e14847 : Expr := (Expr.app e14669 e14535)
private abbrev e14848 : Expr := (Expr.app e14669 e7)
private abbrev e14849 : Expr := (Expr.pi e14823 e14848)
private abbrev e14850 : Expr := (Expr.pi e14449 e14849)
private abbrev e14851 : Expr := (Expr.pi e14847 e14850)
private abbrev e14670 : Expr := (Expr.app e14550 e14669)
private abbrev e14865 : Expr := (Expr.pi e14537 e7669)
private abbrev e14559 : Expr := (Expr.app e846 e14537)
private abbrev e14852 : Expr := (Expr.fvar 14 e14537)
private abbrev e14853 : Expr := (Expr.app e14559 e14852)
private abbrev e14854 : Expr := (Expr.app e14853 e14537)
private abbrev e14855 : Expr := (Expr.app e14854 e14658)
private abbrev e14870 : Expr := (Expr.app e7796 e14537)
private abbrev e14871 : Expr := (Expr.app e14870 e45)
private abbrev e14872 : Expr := (Expr.app e14871 e5)
private abbrev e14873 : Expr := (Expr.pi e14872 e360)
private abbrev e14874 : Expr := (Expr.pi e14537 e14873)
private abbrev e14875 : Expr := (Expr.pi e777 e14874)
private abbrev e14876 : Expr := (Expr.pi e14760 e14875)
private abbrev e14877 : Expr := (Expr.pi e14537 e14876)
private abbrev e14563 : Expr := (Expr.app e943 e14537)
private abbrev e14878 : Expr := (Expr.app e5 e14658)
private abbrev e14879 : Expr := (Expr.app e14870 e14658)
private abbrev e14880 : Expr := (Expr.app e14879 e5)
private abbrev e14881 : Expr := (Expr.pi e14880 e360)
private abbrev e14882 : Expr := (Expr.pi e14537 e14881)
private abbrev e14883 : Expr := (Expr.pi e14878 e14882)
private abbrev e14884 : Expr := (Expr.pi e14760 e14883)
private abbrev e14672 : Expr := (Expr.app e14563 e14658)
private abbrev e14565 : Expr := (Expr.app e14469 e14535)
private abbrev e14885 : Expr := (Expr.fvar 12 e14537)
private abbrev e14886 : Expr := (Expr.app e14565 e14885)
private abbrev e14566 : Expr := (Expr.app e14565 e5)
private abbrev e14567 : Expr := (Expr.lam e14537 e14566)
private abbrev e14887 : Expr := (Expr.app e14567 e14658)
private abbrev e14888 : Expr := (Expr.app e14567 e7)
private abbrev e14889 : Expr := (Expr.pi e14880 e14888)
private abbrev e14890 : Expr := (Expr.pi e14537 e14889)
private abbrev e14891 : Expr := (Expr.pi e14887 e14890)
private abbrev e14673 : Expr := (Expr.app e14672 e14567)
private abbrev e13940 : Expr := (Expr.fvar 9 e12726)
private abbrev e14892 : Expr := (Expr.app e12718 e12694)
private abbrev e14893 : Expr := (Expr.app e14892 e12604)
private abbrev e14894 : Expr := (Expr.app e14893 e12660)
private abbrev e14895 : Expr := (Expr.pi e12655 e14894)
private abbrev e14896 : Expr := (Expr.pi e12651 e14895)
private abbrev e14897 : Expr := (Expr.pi e12594 e14896)
private abbrev e14898 : Expr := (Expr.pi e1 e14897)
private abbrev e13941 : Expr := (Expr.app e13940 e12694)
private abbrev e14424 : Expr := (Expr.app e14423 e8)
private abbrev e14425 : Expr := (Expr.pi e4973 e14424)
private abbrev e14899 : Expr := (Expr.app e14469 e14763)
private abbrev e14900 : Expr := (Expr.app e14438 e8)
private abbrev e14901 : Expr := (Expr.app e14900 e7)
private abbrev e14902 : Expr := (Expr.app e14901 e5)
private abbrev e14903 : Expr := (Expr.app e14899 e14902)
private abbrev e14904 : Expr := (Expr.pi e14425 e14903)
private abbrev e14905 : Expr := (Expr.pi e14421 e14904)
private abbrev e14906 : Expr := (Expr.pi e14419 e14905)
private abbrev e14488 : Expr := (Expr.app e13941 e14418)
private abbrev e14907 : Expr := (Expr.app e14539 e7)
private abbrev e14908 : Expr := (Expr.app e14907 e5)
private abbrev e14909 : Expr := (Expr.app e14565 e14908)
private abbrev e14910 : Expr := (Expr.pi e14534 e14909)
private abbrev e14911 : Expr := (Expr.pi e14532 e14910)
private abbrev e14569 : Expr := (Expr.app e14488 e14531)
private abbrev e14912 : Expr := (Expr.app e14606 e5)
private abbrev e14913 : Expr := (Expr.app e14565 e14912)
private abbrev e14914 : Expr := (Expr.pi e14534 e14913)
private abbrev e14624 : Expr := (Expr.app e14569 e14605)
private abbrev e14915 : Expr := (Expr.app e14565 e14658)
private abbrev e14674 : Expr := (Expr.app e14624 e14657)
private abbrev e14675 : Expr := (Expr.app e14673 e14674)
private abbrev e14916 : Expr := (Expr.app e14879 e14852)
private abbrev e14917 : Expr := (Expr.app e14567 e14852)
private abbrev e14918 : Expr := (Expr.pi e14916 e14917)
private abbrev e14856 : Expr := (Expr.app e14675 e14852)
private abbrev e14919 : Expr := (Expr.app e14870 e7)
private abbrev e14920 : Expr := (Expr.app e14919 e5)
private abbrev e14921 : Expr := (Expr.app e14919 e8)
private abbrev e14922 : Expr := (Expr.pi e14920 e14921)
private abbrev e14923 : Expr := (Expr.pi e14537 e14922)
private abbrev e14924 : Expr := (Expr.pi e14537 e14923)
private abbrev e14574 : Expr := (Expr.app e1010 e14537)
private abbrev e14925 : Expr := (Expr.app e14870 e14852)
private abbrev e14926 : Expr := (Expr.app e14925 e5)
private abbrev e14927 : Expr := (Expr.app e14919 e14852)
private abbrev e14928 : Expr := (Expr.pi e14926 e14927)
private abbrev e14929 : Expr := (Expr.pi e14537 e14928)
private abbrev e14857 : Expr := (Expr.app e14574 e14852)
private abbrev e14930 : Expr := (Expr.app e14925 e14658)
private abbrev e14931 : Expr := (Expr.pi e14930 e14916)
private abbrev e14858 : Expr := (Expr.app e14857 e14658)
private abbrev e14932 : Expr := (Expr.app e14559 e7)
private abbrev e14933 : Expr := (Expr.app e14932 e14537)
private abbrev e14934 : Expr := (Expr.app e14933 e5)
private abbrev e14935 : Expr := (Expr.app e14870 e8)
private abbrev e14936 : Expr := (Expr.app e14935 e7)
private abbrev e14937 : Expr := (Expr.pi e14934 e14936)
private abbrev e14938 : Expr := (Expr.pi e14537 e14937)
private abbrev e14939 : Expr := (Expr.pi e14537 e14938)
private abbrev e14577 : Expr := (Expr.app e1025 e14537)
private abbrev e14940 : Expr := (Expr.app e14854 e5)
private abbrev e14941 : Expr := (Expr.app e14925 e7)
private abbrev e14942 : Expr := (Expr.pi e14940 e14941)
private abbrev e14943 : Expr := (Expr.pi e14537 e14942)
private abbrev e14859 : Expr := (Expr.app e14577 e14852)
private abbrev e14944 : Expr := (Expr.pi e14855 e14930)
private abbrev e14860 : Expr := (Expr.app e14859 e14658)
private abbrev e14866 : Expr := (Expr.fvar 15 e14855)
private abbrev e14867 : Expr := (Expr.app e14860 e14866)
private abbrev e14868 : Expr := (Expr.app e14858 e14867)
private abbrev e14869 : Expr := (Expr.app e14856 e14868)
private abbrev e14945 : Expr := (Expr.pi e14855 e14917)
private abbrev e14861 : Expr := (Expr.app e14860 e5)
private abbrev e14862 : Expr := (Expr.app e14858 e14861)
private abbrev e14863 : Expr := (Expr.app e14856 e14862)
private abbrev e14864 : Expr := (Expr.lam e14855 e14863)
private abbrev e14560 : Expr := (Expr.app e14559 e5)
private abbrev e14561 : Expr := (Expr.app e14560 e14537)
private abbrev e14671 : Expr := (Expr.app e14561 e14658)
private abbrev e14946 : Expr := (Expr.pi e14671 e14888)
private abbrev e14947 : Expr := (Expr.pi e14537 e14946)
private abbrev e14676 : Expr := (Expr.app e14675 e7)
private abbrev e14575 : Expr := (Expr.app e14574 e7)
private abbrev e14677 : Expr := (Expr.app e14575 e14658)
private abbrev e14578 : Expr := (Expr.app e14577 e7)
private abbrev e14678 : Expr := (Expr.app e14578 e14658)
private abbrev e14679 : Expr := (Expr.app e14678 e5)
private abbrev e14680 : Expr := (Expr.app e14677 e14679)
private abbrev e14681 : Expr := (Expr.app e14676 e14680)
private abbrev e14682 : Expr := (Expr.lam e14671 e14681)
private abbrev e14683 : Expr := (Expr.lam e14537 e14682)
private abbrev e14948 : Expr := (Expr.app e14565 e7)
private abbrev e14949 : Expr := (Expr.pi e14671 e14948)
private abbrev e14950 : Expr := (Expr.pi e14537 e14949)
private abbrev e14951 : Expr := (Expr.app e14565 e14852)
private abbrev e14952 : Expr := (Expr.pi e14855 e14951)
private abbrev e14684 : Expr := (Expr.app e14670 e14683)
private abbrev e14953 : Expr := (Expr.app e14822 e14785)
private abbrev e14954 : Expr := (Expr.app e14669 e14785)
private abbrev e14955 : Expr := (Expr.pi e14953 e14954)
private abbrev e14790 : Expr := (Expr.app e14684 e14785)
private abbrev e14956 : Expr := (Expr.app e14813 e7)
private abbrev e14957 : Expr := (Expr.app e14956 e5)
private abbrev e14958 : Expr := (Expr.app e14956 e8)
private abbrev e14959 : Expr := (Expr.pi e14957 e14958)
private abbrev e14960 : Expr := (Expr.pi e14449 e14959)
private abbrev e14961 : Expr := (Expr.pi e14449 e14960)
private abbrev e14507 : Expr := (Expr.app e1010 e14449)
private abbrev e14962 : Expr := (Expr.app e14813 e14785)
private abbrev e14963 : Expr := (Expr.app e14962 e5)
private abbrev e14964 : Expr := (Expr.app e14956 e14785)
private abbrev e14965 : Expr := (Expr.pi e14963 e14964)
private abbrev e14966 : Expr := (Expr.pi e14449 e14965)
private abbrev e14791 : Expr := (Expr.app e14507 e14785)
private abbrev e14967 : Expr := (Expr.app e14962 e14535)
private abbrev e14968 : Expr := (Expr.pi e14967 e14953)
private abbrev e14792 : Expr := (Expr.app e14791 e14535)
private abbrev e14452 : Expr := (Expr.app e14451 e7)
private abbrev e14969 : Expr := (Expr.app e14452 e14449)
private abbrev e14970 : Expr := (Expr.app e14969 e5)
private abbrev e14971 : Expr := (Expr.app e14813 e8)
private abbrev e14972 : Expr := (Expr.app e14971 e7)
private abbrev e14973 : Expr := (Expr.pi e14970 e14972)
private abbrev e14974 : Expr := (Expr.pi e14449 e14973)
private abbrev e14975 : Expr := (Expr.pi e14449 e14974)
private abbrev e14510 : Expr := (Expr.app e1025 e14449)
private abbrev e14976 : Expr := (Expr.app e14787 e14449)
private abbrev e14977 : Expr := (Expr.app e14976 e5)
private abbrev e14978 : Expr := (Expr.app e14962 e7)
private abbrev e14979 : Expr := (Expr.pi e14977 e14978)
private abbrev e14980 : Expr := (Expr.pi e14449 e14979)
private abbrev e14793 : Expr := (Expr.app e14510 e14785)
private abbrev e14981 : Expr := (Expr.app e14976 e14535)
private abbrev e14982 : Expr := (Expr.pi e14981 e14967)
private abbrev e14794 : Expr := (Expr.app e14793 e14535)
private abbrev e14807 : Expr := (Expr.fvar 16 e14789)
private abbrev e14808 : Expr := (Expr.app e14794 e14807)
private abbrev e14809 : Expr := (Expr.app e14792 e14808)
private abbrev e14810 : Expr := (Expr.app e14790 e14809)
private abbrev e14811 : Expr := (Expr.app e14810 e14803)
private abbrev e14983 : Expr := (Expr.pi e14789 e14840)
private abbrev e14795 : Expr := (Expr.app e14794 e5)
private abbrev e14796 : Expr := (Expr.app e14792 e14795)
private abbrev e14797 : Expr := (Expr.app e14790 e14796)
private abbrev e14804 : Expr := (Expr.app e14797 e14803)
private abbrev e14805 : Expr := (Expr.lam e14789 e14804)
private abbrev e14984 : Expr := (Expr.app e14828 e7)
private abbrev e14985 : Expr := (Expr.app e14984 e14537)
private abbrev e14986 : Expr := (Expr.app e14985 e14658)
private abbrev e14987 : Expr := (Expr.app e14832 e8)
private abbrev e14988 : Expr := (Expr.pi e14986 e14987)
private abbrev e14989 : Expr := (Expr.pi e14789 e14988)
private abbrev e14990 : Expr := (Expr.pi e14786 e14989)
private abbrev e14798 : Expr := (Expr.app e14797 e7)
private abbrev e14799 : Expr := (Expr.lam e14789 e14798)
private abbrev e14800 : Expr := (Expr.lam e14786 e14799)
private abbrev e14453 : Expr := (Expr.app e14452 e14429)
private abbrev e14549 : Expr := (Expr.app e14453 e14535)
private abbrev e14991 : Expr := (Expr.app e14434 e8)
private abbrev e14992 : Expr := (Expr.app e846 e14991)
private abbrev e14993 : Expr := (Expr.app e14992 e7)
private abbrev e14994 : Expr := (Expr.app e14993 e14537)
private abbrev e14995 : Expr := (Expr.app e14994 e14658)
private abbrev e14996 : Expr := (Expr.app e14469 e45)
private abbrev e14997 : Expr := (Expr.app e14996 e8)
private abbrev e14998 : Expr := (Expr.pi e14995 e14997)
private abbrev e14999 : Expr := (Expr.pi e14549 e14998)
private abbrev e15000 : Expr := (Expr.pi e14450 e14999)
private abbrev e15001 : Expr := (Expr.pi e14449 e15000)
private abbrev e14685 : Expr := (Expr.app e14684 e8)
private abbrev e14508 : Expr := (Expr.app e14507 e8)
private abbrev e14587 : Expr := (Expr.app e14508 e14535)
private abbrev e14511 : Expr := (Expr.app e14510 e8)
private abbrev e14588 : Expr := (Expr.app e14511 e14535)
private abbrev e14589 : Expr := (Expr.app e14588 e5)
private abbrev e14590 : Expr := (Expr.app e14587 e14589)
private abbrev e14686 : Expr := (Expr.app e14685 e14590)
private abbrev e14687 : Expr := (Expr.app e14686 e7)
private abbrev e14688 : Expr := (Expr.lam e14549 e14687)
private abbrev e14689 : Expr := (Expr.lam e14450 e14688)
private abbrev e14690 : Expr := (Expr.lam e14449 e14689)
private abbrev e14691 : Expr := (Expr.app e14665 e14690)
private abbrev e15002 : Expr := (Expr.app e14703 e8886)
private abbrev e15003 : Expr := (Expr.app e14664 e8886)
private abbrev e15004 : Expr := (Expr.pi e15002 e15003)
private abbrev e14692 : Expr := (Expr.app e14691 e8886)
private abbrev e15005 : Expr := (Expr.pi e14427 e15002)
private abbrev e14522 : Expr := (Expr.app e13708 e14426)
private abbrev e14697 : Expr := (Expr.fvar 14 e14427)
private abbrev e14698 : Expr := (Expr.app e14522 e14697)
private abbrev e14699 : Expr := (Expr.app e14692 e14698)
private abbrev e15006 : Expr := (Expr.app e14377 e14429)
private abbrev e15007 : Expr := (Expr.app e15006 e14535)
private abbrev e15008 : Expr := (Expr.app e14382 e14537)
private abbrev e15009 : Expr := (Expr.app e15008 e14658)
private abbrev e15010 : Expr := (Expr.pi e15009 e12751)
private abbrev e15011 : Expr := (Expr.pi e15007 e15010)
private abbrev e15012 : Expr := (Expr.pi e12739 e15011)
private abbrev e15013 : Expr := (Expr.pi e12737 e15012)
private abbrev e15014 : Expr := (Expr.app e13847 e14429)
private abbrev e15015 : Expr := (Expr.app e15014 e14535)
private abbrev e15016 : Expr := (Expr.app e14391 e14537)
private abbrev e15017 : Expr := (Expr.app e15016 e14658)
private abbrev e15018 : Expr := (Expr.pi e15017 e12759)
private abbrev e15019 : Expr := (Expr.pi e15015 e15018)
private abbrev e15020 : Expr := (Expr.pi e12757 e15019)
private abbrev e14700 : Expr := (Expr.app e14699 e12756)
private abbrev e15021 : Expr := (Expr.app e13886 e14537)
private abbrev e15022 : Expr := (Expr.app e15021 e14658)
private abbrev e15023 : Expr := (Expr.pi e15022 e12768)
private abbrev e15024 : Expr := (Expr.pi e15015 e15023)
private abbrev e14701 : Expr := (Expr.app e14700 e12767)
private abbrev e15025 : Expr := (Expr.pi e14427 e15024)
private abbrev e14523 : Expr := (Expr.app e14522 e5)
private abbrev e14693 : Expr := (Expr.app e14692 e14523)
private abbrev e14694 : Expr := (Expr.app e14693 e12756)
private abbrev e14695 : Expr := (Expr.app e14694 e12767)
private abbrev e14696 : Expr := (Expr.lam e14427 e14695)
private abbrev e15026 : Expr := (Expr.app e14606 e8)
private abbrev e15027 : Expr := (Expr.app e15021 e15026)
private abbrev e15028 : Expr := (Expr.pi e15027 e12768)
private abbrev e15029 : Expr := (Expr.pi e15015 e15028)
private abbrev e15030 : Expr := (Expr.pi e14427 e15029)
private abbrev e15031 : Expr := (Expr.pi e14534 e15030)
private abbrev e14607 : Expr := (Expr.app e14606 e69)
private abbrev e14608 : Expr := (Expr.app e14538 e14607)
private abbrev e14609 : Expr := (Expr.pi e14608 e13757)
private abbrev e14610 : Expr := (Expr.pi e14536 e14609)
private abbrev e14611 : Expr := (Expr.pi e12651 e14610)
private abbrev e14612 : Expr := (Expr.pi e12565 e14611)
private abbrev e14613 : Expr := (Expr.lam e1 e14612)
private abbrev e14614 : Expr := (Expr.app e14428 e14613)
private abbrev e14615 : Expr := (Expr.app e14606 e97)
private abbrev e14616 : Expr := (Expr.app e14551 e14615)
private abbrev e14617 : Expr := (Expr.pi e14616 e14471)
private abbrev e14618 : Expr := (Expr.pi e14450 e14617)
private abbrev e14619 : Expr := (Expr.lam e14449 e14618)
private abbrev e14620 : Expr := (Expr.app e14550 e14619)
private abbrev e14621 : Expr := (Expr.app e14561 e14607)
private abbrev e14622 : Expr := (Expr.app e14563 e14615)
private abbrev e14623 : Expr := (Expr.app e14622 e14567)
private abbrev e14625 : Expr := (Expr.app e14624 e97)
private abbrev e14626 : Expr := (Expr.app e14623 e14625)
private abbrev e14627 : Expr := (Expr.app e14626 e7)
private abbrev e14628 : Expr := (Expr.app e14575 e14615)
private abbrev e14629 : Expr := (Expr.app e14578 e14615)
private abbrev e14630 : Expr := (Expr.app e14629 e5)
private abbrev e14631 : Expr := (Expr.app e14628 e14630)
private abbrev e14632 : Expr := (Expr.app e14627 e14631)
private abbrev e14633 : Expr := (Expr.lam e14621 e14632)
private abbrev e14634 : Expr := (Expr.lam e14537 e14633)
private abbrev e14635 : Expr := (Expr.app e14620 e14634)
private abbrev e14636 : Expr := (Expr.app e14635 e8)
private abbrev e14637 : Expr := (Expr.app e14636 e14590)
private abbrev e14638 : Expr := (Expr.app e14637 e7)
private abbrev e14639 : Expr := (Expr.lam e14549 e14638)
private abbrev e14640 : Expr := (Expr.lam e14450 e14639)
private abbrev e14641 : Expr := (Expr.lam e14449 e14640)
private abbrev e14642 : Expr := (Expr.app e14614 e14641)
private abbrev e14643 : Expr := (Expr.app e14642 e8886)
private abbrev e14644 : Expr := (Expr.app e14643 e14523)
private abbrev e14645 : Expr := (Expr.app e14644 e12756)
private abbrev e14646 : Expr := (Expr.app e14645 e12767)
private abbrev e14647 : Expr := (Expr.lam e14427 e14646)
private abbrev e14648 : Expr := (Expr.lam e14534 e14647)
private abbrev e15032 : Expr := (Expr.app e14539 e45)
private abbrev e15033 : Expr := (Expr.app e15032 e8)
private abbrev e15034 : Expr := (Expr.app e15021 e15033)
private abbrev e15035 : Expr := (Expr.pi e15034 e12768)
private abbrev e15036 : Expr := (Expr.pi e15015 e15035)
private abbrev e15037 : Expr := (Expr.pi e14427 e15036)
private abbrev e15038 : Expr := (Expr.pi e14534 e15037)
private abbrev e15039 : Expr := (Expr.pi e14532 e15038)
private abbrev e14540 : Expr := (Expr.app e14539 e97)
private abbrev e14541 : Expr := (Expr.app e14540 e69)
private abbrev e14542 : Expr := (Expr.app e14538 e14541)
private abbrev e14543 : Expr := (Expr.pi e14542 e13757)
private abbrev e14544 : Expr := (Expr.pi e14536 e14543)
private abbrev e14545 : Expr := (Expr.pi e12651 e14544)
private abbrev e14546 : Expr := (Expr.pi e12565 e14545)
private abbrev e14547 : Expr := (Expr.lam e1 e14546)
private abbrev e14548 : Expr := (Expr.app e14428 e14547)
private abbrev e14552 : Expr := (Expr.app e14539 e147)
private abbrev e14553 : Expr := (Expr.app e14552 e97)
private abbrev e14554 : Expr := (Expr.app e14551 e14553)
private abbrev e14555 : Expr := (Expr.pi e14554 e14471)
private abbrev e14556 : Expr := (Expr.pi e14450 e14555)
private abbrev e14557 : Expr := (Expr.lam e14449 e14556)
private abbrev e14558 : Expr := (Expr.app e14550 e14557)
private abbrev e14562 : Expr := (Expr.app e14561 e14541)
private abbrev e14564 : Expr := (Expr.app e14563 e14553)
private abbrev e14568 : Expr := (Expr.app e14564 e14567)
private abbrev e14570 : Expr := (Expr.app e14569 e147)
private abbrev e14571 : Expr := (Expr.app e14570 e97)
private abbrev e14572 : Expr := (Expr.app e14568 e14571)
private abbrev e14573 : Expr := (Expr.app e14572 e7)
private abbrev e14576 : Expr := (Expr.app e14575 e14553)
private abbrev e14579 : Expr := (Expr.app e14578 e14553)
private abbrev e14580 : Expr := (Expr.app e14579 e5)
private abbrev e14581 : Expr := (Expr.app e14576 e14580)
private abbrev e14582 : Expr := (Expr.app e14573 e14581)
private abbrev e14583 : Expr := (Expr.lam e14562 e14582)
private abbrev e14584 : Expr := (Expr.lam e14537 e14583)
private abbrev e14585 : Expr := (Expr.app e14558 e14584)
private abbrev e14586 : Expr := (Expr.app e14585 e8)
private abbrev e14591 : Expr := (Expr.app e14586 e14590)
private abbrev e14592 : Expr := (Expr.app e14591 e7)
private abbrev e14593 : Expr := (Expr.lam e14549 e14592)
private abbrev e14594 : Expr := (Expr.lam e14450 e14593)
private abbrev e14595 : Expr := (Expr.lam e14449 e14594)
private abbrev e14596 : Expr := (Expr.app e14548 e14595)
private abbrev e14597 : Expr := (Expr.app e14596 e8886)
private abbrev e14598 : Expr := (Expr.app e14597 e14523)
private abbrev e14599 : Expr := (Expr.app e14598 e12756)
private abbrev e14600 : Expr := (Expr.app e14599 e12767)
private abbrev e14601 : Expr := (Expr.lam e14427 e14600)
private abbrev e14602 : Expr := (Expr.lam e14534 e14601)
private abbrev e14603 : Expr := (Expr.lam e14532 e14602)
private abbrev e15040 : Expr := (Expr.app e14431 e45)
private abbrev e15041 : Expr := (Expr.app e15014 e15040)
private abbrev e15042 : Expr := (Expr.app e14431 e50)
private abbrev e15043 : Expr := (Expr.app e14434 e15042)
private abbrev e15044 : Expr := (Expr.app e13886 e15043)
private abbrev e15045 : Expr := (Expr.app e14438 e50)
private abbrev e15046 : Expr := (Expr.app e15045 e45)
private abbrev e15047 : Expr := (Expr.app e15046 e8)
private abbrev e15048 : Expr := (Expr.app e15044 e15047)
private abbrev e15049 : Expr := (Expr.pi e15048 e12768)
private abbrev e15050 : Expr := (Expr.pi e15041 e15049)
private abbrev e15051 : Expr := (Expr.pi e14427 e15050)
private abbrev e15052 : Expr := (Expr.pi e14425 e15051)
private abbrev e15053 : Expr := (Expr.pi e14421 e15052)
private abbrev e15054 : Expr := (Expr.pi e14419 e15053)
private abbrev e14432 : Expr := (Expr.app e14431 e97)
private abbrev e14433 : Expr := (Expr.app e14430 e14432)
private abbrev e14435 : Expr := (Expr.app e14431 e147)
private abbrev e14436 : Expr := (Expr.app e14434 e14435)
private abbrev e14437 : Expr := (Expr.app e13435 e14436)
private abbrev e14439 : Expr := (Expr.app e14438 e147)
private abbrev e14440 : Expr := (Expr.app e14439 e97)
private abbrev e14441 : Expr := (Expr.app e14440 e69)
private abbrev e14442 : Expr := (Expr.app e14437 e14441)
private abbrev e14443 : Expr := (Expr.pi e14442 e13757)
private abbrev e14444 : Expr := (Expr.pi e14433 e14443)
private abbrev e14445 : Expr := (Expr.pi e12651 e14444)
private abbrev e14446 : Expr := (Expr.pi e12565 e14445)
private abbrev e14447 : Expr := (Expr.lam e1 e14446)
private abbrev e14448 : Expr := (Expr.app e14428 e14447)
private abbrev e14454 : Expr := (Expr.app e14431 e69)
private abbrev e14455 : Expr := (Expr.app e14453 e14454)
private abbrev e14457 : Expr := (Expr.app e14456 e14432)
private abbrev e14461 : Expr := (Expr.app e14431 e159)
private abbrev e14462 : Expr := (Expr.app e14434 e14461)
private abbrev e14463 : Expr := (Expr.app e14460 e14462)
private abbrev e14464 : Expr := (Expr.app e14438 e159)
private abbrev e14465 : Expr := (Expr.app e14464 e147)
private abbrev e14466 : Expr := (Expr.app e14465 e97)
private abbrev e14467 : Expr := (Expr.app e14463 e14466)
private abbrev e14472 : Expr := (Expr.pi e14467 e14471)
private abbrev e14473 : Expr := (Expr.pi e14450 e14472)
private abbrev e14474 : Expr := (Expr.lam e14449 e14473)
private abbrev e14475 : Expr := (Expr.app e14457 e14474)
private abbrev e14476 : Expr := (Expr.app e14434 e14432)
private abbrev e14477 : Expr := (Expr.app e846 e14436)
private abbrev e14478 : Expr := (Expr.app e14477 e5)
private abbrev e14479 : Expr := (Expr.app e14478 e14436)
private abbrev e14480 : Expr := (Expr.app e14479 e14441)
private abbrev e14481 : Expr := (Expr.app e943 e14462)
private abbrev e14482 : Expr := (Expr.app e14481 e14466)
private abbrev e14483 : Expr := (Expr.app e14431 e161)
private abbrev e14484 : Expr := (Expr.app e14469 e14483)
private abbrev e14485 : Expr := (Expr.app e14484 e5)
private abbrev e14486 : Expr := (Expr.lam e14462 e14485)
private abbrev e14487 : Expr := (Expr.app e14482 e14486)
private abbrev e14489 : Expr := (Expr.app e14488 e159)
private abbrev e14490 : Expr := (Expr.app e14489 e147)
private abbrev e14491 : Expr := (Expr.app e14490 e97)
private abbrev e14492 : Expr := (Expr.app e14487 e14491)
private abbrev e14493 : Expr := (Expr.app e14492 e7)
private abbrev e14494 : Expr := (Expr.app e1010 e14462)
private abbrev e14495 : Expr := (Expr.app e14494 e7)
private abbrev e14496 : Expr := (Expr.app e14495 e14466)
private abbrev e14497 : Expr := (Expr.app e1025 e14462)
private abbrev e14498 : Expr := (Expr.app e14497 e7)
private abbrev e14499 : Expr := (Expr.app e14498 e14466)
private abbrev e14500 : Expr := (Expr.app e14499 e5)
private abbrev e14501 : Expr := (Expr.app e14496 e14500)
private abbrev e14502 : Expr := (Expr.app e14493 e14501)
private abbrev e14503 : Expr := (Expr.lam e14480 e14502)
private abbrev e14504 : Expr := (Expr.lam e14476 e14503)
private abbrev e14505 : Expr := (Expr.app e14475 e14504)
private abbrev e14506 : Expr := (Expr.app e14505 e8)
private abbrev e14509 : Expr := (Expr.app e14508 e14432)
private abbrev e14512 : Expr := (Expr.app e14511 e14432)
private abbrev e14513 : Expr := (Expr.app e14512 e5)
private abbrev e14514 : Expr := (Expr.app e14509 e14513)
private abbrev e14515 : Expr := (Expr.app e14506 e14514)
private abbrev e14516 : Expr := (Expr.app e14515 e7)
private abbrev e14517 : Expr := (Expr.lam e14455 e14516)
private abbrev e14518 : Expr := (Expr.lam e14450 e14517)
private abbrev e14519 : Expr := (Expr.lam e14449 e14518)
private abbrev e14520 : Expr := (Expr.app e14448 e14519)
private abbrev e14521 : Expr := (Expr.app e14520 e8886)
private abbrev e14524 : Expr := (Expr.app e14521 e14523)
private abbrev e14525 : Expr := (Expr.app e14524 e12756)
private abbrev e14526 : Expr := (Expr.app e14525 e12767)
private abbrev e14527 : Expr := (Expr.lam e14427 e14526)
private abbrev e14528 : Expr := (Expr.lam e14425 e14527)
private abbrev e14529 : Expr := (Expr.lam e14421 e14528)
private abbrev e14530 : Expr := (Expr.lam e14419 e14529)
private abbrev e13716 : Expr := (Expr.app e13682 e173)
private abbrev e51 : Expr := (Expr.app e37 e50)
private abbrev e15055 : Expr := (Expr.app e12593 e51)
private abbrev e15056 : Expr := (Expr.app e13847 e15055)
private abbrev e15057 : Expr := (Expr.app e12602 e50)
private abbrev e15058 : Expr := (Expr.app e15057 e45)
private abbrev e15059 : Expr := (Expr.app e15056 e15058)
private abbrev e1125 : Expr := (Expr.app e37 e69)
private abbrev e13502 : Expr := (Expr.app e12640 e1125)
private abbrev e15060 : Expr := (Expr.app e12602 e69)
private abbrev e15061 : Expr := (Expr.app e15060 e50)
private abbrev e15062 : Expr := (Expr.app e13502 e15061)
private abbrev e15063 : Expr := (Expr.app e13886 e15062)
private abbrev e15064 : Expr := (Expr.app e12656 e69)
private abbrev e15065 : Expr := (Expr.app e15064 e50)
private abbrev e15066 : Expr := (Expr.app e15065 e45)
private abbrev e15067 : Expr := (Expr.app e15066 e8)
private abbrev e15068 : Expr := (Expr.app e15063 e15067)
private abbrev e15069 : Expr := (Expr.pi e15068 e12768)
private abbrev e15070 : Expr := (Expr.pi e15059 e15069)
private abbrev e15071 : Expr := (Expr.pi e13716 e15070)
private abbrev e15072 : Expr := (Expr.pi e12655 e15071)
private abbrev e15073 : Expr := (Expr.pi e12651 e15072)
private abbrev e15074 : Expr := (Expr.pi e12594 e15073)
private abbrev e15075 : Expr := (Expr.pi e1 e15074)
private abbrev e1065 : Expr := (Expr.app e899 e51)
private abbrev e247 : Expr := (Expr.app e37 e147)
private abbrev e13270 : Expr := (Expr.app e12593 e247)
private abbrev e13271 : Expr := (Expr.app e13167 e13270)
private abbrev e13272 : Expr := (Expr.app e12602 e147)
private abbrev e13273 : Expr := (Expr.app e13272 e97)
private abbrev e13274 : Expr := (Expr.app e13271 e13273)
private abbrev e1101 : Expr := (Expr.app e37 e159)
private abbrev e13488 : Expr := (Expr.app e12640 e1101)
private abbrev e13284 : Expr := (Expr.app e12602 e159)
private abbrev e13285 : Expr := (Expr.app e13284 e147)
private abbrev e13489 : Expr := (Expr.app e13488 e13285)
private abbrev e13490 : Expr := (Expr.app e13435 e13489)
private abbrev e13491 : Expr := (Expr.app e12656 e159)
private abbrev e13492 : Expr := (Expr.app e13491 e147)
private abbrev e13493 : Expr := (Expr.app e13492 e97)
private abbrev e13494 : Expr := (Expr.app e13493 e69)
private abbrev e13495 : Expr := (Expr.app e13490 e13494)
private abbrev e13795 : Expr := (Expr.pi e13495 e13757)
private abbrev e13796 : Expr := (Expr.pi e13274 e13795)
private abbrev e13797 : Expr := (Expr.pi e12651 e13796)
private abbrev e13798 : Expr := (Expr.pi e12565 e13797)
private abbrev e13799 : Expr := (Expr.lam e1 e13798)
private abbrev e13800 : Expr := (Expr.app e1065 e13799)
private abbrev e13300 : Expr := (Expr.app e12559 e51)
private abbrev e13503 : Expr := (Expr.app e13502 e5)
private abbrev e1128 : Expr := (Expr.app e37 e97)
private abbrev e13303 : Expr := (Expr.app e12559 e1128)
private abbrev e13304 : Expr := (Expr.app e846 e13303)
private abbrev e13305 : Expr := (Expr.app e13304 e7)
private abbrev e13306 : Expr := (Expr.app e12593 e1128)
private abbrev e13307 : Expr := (Expr.app e13305 e13306)
private abbrev e13308 : Expr := (Expr.app e12602 e97)
private abbrev e13309 : Expr := (Expr.app e13308 e69)
private abbrev e13310 : Expr := (Expr.app e13307 e13309)
private abbrev e13311 : Expr := (Expr.app e12559 e247)
private abbrev e13312 : Expr := (Expr.app e943 e13311)
private abbrev e13313 : Expr := (Expr.app e13312 e13273)
private abbrev e13504 : Expr := (Expr.app e13488 e5)
private abbrev e237 : Expr := (Expr.app e37 e161)
private abbrev e13505 : Expr := (Expr.app e12640 e237)
private abbrev e13506 : Expr := (Expr.app e13505 e7)
private abbrev e13507 : Expr := (Expr.app e846 e13506)
private abbrev e13508 : Expr := (Expr.app e13507 e5)
private abbrev e13323 : Expr := (Expr.app e12602 e161)
private abbrev e13324 : Expr := (Expr.app e13323 e159)
private abbrev e13509 : Expr := (Expr.app e13505 e13324)
private abbrev e13510 : Expr := (Expr.app e13508 e13509)
private abbrev e13511 : Expr := (Expr.app e12656 e161)
private abbrev e13512 : Expr := (Expr.app e13511 e159)
private abbrev e13513 : Expr := (Expr.app e13512 e147)
private abbrev e13514 : Expr := (Expr.app e13513 e97)
private abbrev e13515 : Expr := (Expr.app e13510 e13514)
private abbrev e253 : Expr := (Expr.app e37 e180)
private abbrev e13638 : Expr := (Expr.app e12712 e253)
private abbrev e13801 : Expr := (Expr.app e13638 e12694)
private abbrev e13802 : Expr := (Expr.app e13801 e8)
private abbrev e13803 : Expr := (Expr.app e13802 e7)
private abbrev e13804 : Expr := (Expr.pi e13515 e13803)
private abbrev e13805 : Expr := (Expr.pi e13504 e13804)
private abbrev e13806 : Expr := (Expr.lam e13311 e13805)
private abbrev e13807 : Expr := (Expr.app e13313 e13806)
private abbrev e13520 : Expr := (Expr.app e12640 e247)
private abbrev e13521 : Expr := (Expr.app e13520 e13273)
private abbrev e13522 : Expr := (Expr.app e846 e13489)
private abbrev e13523 : Expr := (Expr.app e13522 e5)
private abbrev e13524 : Expr := (Expr.app e13523 e13489)
private abbrev e13525 : Expr := (Expr.app e13524 e13494)
private abbrev e13526 : Expr := (Expr.app e943 e13509)
private abbrev e13527 : Expr := (Expr.app e13526 e13514)
private abbrev e13349 : Expr := (Expr.app e12602 e180)
private abbrev e13350 : Expr := (Expr.app e13349 e161)
private abbrev e13808 : Expr := (Expr.app e13801 e13350)
private abbrev e13809 : Expr := (Expr.app e13808 e5)
private abbrev e13810 : Expr := (Expr.lam e13509 e13809)
private abbrev e13811 : Expr := (Expr.app e13527 e13810)
private abbrev e13942 : Expr := (Expr.app e13941 e161)
private abbrev e13943 : Expr := (Expr.app e13942 e159)
private abbrev e13944 : Expr := (Expr.app e13943 e147)
private abbrev e13945 : Expr := (Expr.app e13944 e97)
private abbrev e13946 : Expr := (Expr.app e13811 e13945)
private abbrev e13947 : Expr := (Expr.app e13946 e7)
private abbrev e13532 : Expr := (Expr.app e1010 e13509)
private abbrev e13533 : Expr := (Expr.app e13532 e7)
private abbrev e13534 : Expr := (Expr.app e13533 e13514)
private abbrev e13535 : Expr := (Expr.app e1025 e13509)
private abbrev e13536 : Expr := (Expr.app e13535 e7)
private abbrev e13537 : Expr := (Expr.app e13536 e13514)
private abbrev e13538 : Expr := (Expr.app e13537 e5)
private abbrev e13539 : Expr := (Expr.app e13534 e13538)
private abbrev e13948 : Expr := (Expr.app e13947 e13539)
private abbrev e13949 : Expr := (Expr.lam e13525 e13948)
private abbrev e13950 : Expr := (Expr.lam e13521 e13949)
private abbrev e13951 : Expr := (Expr.app e13807 e13950)
private abbrev e13952 : Expr := (Expr.app e13951 e8)
private abbrev e13370 : Expr := (Expr.app e1010 e13311)
private abbrev e13371 : Expr := (Expr.app e13370 e8)
private abbrev e13372 : Expr := (Expr.app e13371 e13273)
private abbrev e13373 : Expr := (Expr.app e1025 e13311)
private abbrev e13374 : Expr := (Expr.app e13373 e8)
private abbrev e13375 : Expr := (Expr.app e13374 e13273)
private abbrev e13376 : Expr := (Expr.app e13375 e5)
private abbrev e13377 : Expr := (Expr.app e13372 e13376)
private abbrev e13953 : Expr := (Expr.app e13952 e13377)
private abbrev e13954 : Expr := (Expr.app e13953 e7)
private abbrev e13955 : Expr := (Expr.lam e13310 e13954)
private abbrev e13956 : Expr := (Expr.lam e13503 e13955)
private abbrev e13957 : Expr := (Expr.lam e13300 e13956)
private abbrev e13958 : Expr := (Expr.app e13800 e13957)
private abbrev e13959 : Expr := (Expr.app e13958 e8886)
private abbrev e13718 : Expr := (Expr.app e13708 e51)
private abbrev e13719 : Expr := (Expr.app e13718 e5)
private abbrev e13960 : Expr := (Expr.app e13959 e13719)
private abbrev e13961 : Expr := (Expr.app e13960 e12756)
private abbrev e13962 : Expr := (Expr.app e13961 e12767)
private abbrev e13963 : Expr := (Expr.lam e13716 e13962)
private abbrev e13964 : Expr := (Expr.lam e12655 e13963)
private abbrev e13965 : Expr := (Expr.lam e12651 e13964)
private abbrev e13966 : Expr := (Expr.lam e12594 e13965)
private abbrev e13967 : Expr := (Expr.lam e1 e13966)
private abbrev e15145 : Expr := (Expr.app e12559 e8049)
private abbrev e15076 : Expr := (Expr.app e12633 e8049)
private abbrev e15077 : Expr := (Expr.app e15076 e5)
private abbrev e15146 : Expr := (Expr.app e15077 e7)
private abbrev e15147 : Expr := (Expr.pi e4973 e15146)
private abbrev e15148 : Expr := (Expr.lam e15145 e15147)
private abbrev e15101 : Expr := (Expr.app e12639 e8049)
private abbrev e15149 : Expr := (Expr.app e15148 e14032)
private abbrev e15128 : Expr := (Expr.app e15101 e14032)
private abbrev e15113 : Expr := (Expr.app e15077 e14032)
private abbrev e15114 : Expr := (Expr.pi e4973 e15113)
private abbrev e8055 : Expr := (Expr.app e37 e8049)
private abbrev e15081 : Expr := (Expr.app e12593 e8055)
private abbrev e15086 : Expr := (Expr.app e12640 e8055)
private abbrev e15157 : Expr := (Expr.app e15086 e5)
private abbrev e15080 : Expr := (Expr.app e13682 e8055)
private abbrev e15082 : Expr := (Expr.app e13847 e15081)
private abbrev e15158 : Expr := (Expr.app e15082 e8)
private abbrev e15159 : Expr := (Expr.app e15086 e45)
private abbrev e15160 : Expr := (Expr.app e13886 e15159)
private abbrev e15161 : Expr := (Expr.app e15160 e8)
private abbrev e15162 : Expr := (Expr.pi e15161 e12768)
private abbrev e15163 : Expr := (Expr.pi e15158 e15162)
private abbrev e15164 : Expr := (Expr.pi e15080 e15163)
private abbrev e15165 : Expr := (Expr.lam e15157 e15164)
private abbrev e15166 : Expr := (Expr.lam e15081 e15165)
private abbrev e15103 : Expr := (Expr.app e13894 e8055)
private abbrev e15083 : Expr := (Expr.app e12602 e8049)
private abbrev e15115 : Expr := (Expr.app e15083 e14032)
private abbrev e15167 : Expr := (Expr.app e15166 e15115)
private abbrev e15129 : Expr := (Expr.app e15103 e15115)
private abbrev e15117 : Expr := (Expr.app e15086 e15115)
private abbrev e15116 : Expr := (Expr.app e15082 e15115)
private abbrev e15118 : Expr := (Expr.app e13886 e15117)
private abbrev e15168 : Expr := (Expr.app e15118 e8)
private abbrev e15169 : Expr := (Expr.pi e15168 e12768)
private abbrev e15170 : Expr := (Expr.pi e15116 e15169)
private abbrev e15171 : Expr := (Expr.pi e15080 e15170)
private abbrev e15172 : Expr := (Expr.lam e15117 e15171)
private abbrev e15090 : Expr := (Expr.app e12656 e8049)
private abbrev e15119 : Expr := (Expr.app e15090 e14032)
private abbrev e15135 : Expr := (Expr.app e15119 e14042)
private abbrev e15150 : Expr := (Expr.fvar 11 e15114)
private abbrev e15151 : Expr := (Expr.app e15135 e15150)
private abbrev e15173 : Expr := (Expr.app e15172 e15151)
private abbrev e15156 : Expr := (Expr.app e15129 e15151)
private abbrev e15152 : Expr := (Expr.app e15118 e15151)
private abbrev e15153 : Expr := (Expr.pi e15152 e12768)
private abbrev e15154 : Expr := (Expr.pi e15116 e15153)
private abbrev e15155 : Expr := (Expr.pi e15080 e15154)
private abbrev e15142 : Expr := (Expr.app e15135 e5)
private abbrev e15143 : Expr := (Expr.app e15129 e15142)
private abbrev e15144 : Expr := (Expr.pi e15128 e15143)
private abbrev e15136 : Expr := (Expr.app e15135 e8)
private abbrev e15137 : Expr := (Expr.app e15118 e15136)
private abbrev e15138 : Expr := (Expr.pi e15137 e12768)
private abbrev e15139 : Expr := (Expr.pi e15116 e15138)
private abbrev e15140 : Expr := (Expr.pi e15080 e15139)
private abbrev e15141 : Expr := (Expr.pi e15114 e15140)
private abbrev e15130 : Expr := (Expr.app e15119 e7)
private abbrev e15131 : Expr := (Expr.app e15130 e5)
private abbrev e15132 : Expr := (Expr.app e15129 e15131)
private abbrev e15133 : Expr := (Expr.pi e15128 e15132)
private abbrev e15134 : Expr := (Expr.pi e14033 e15133)
private abbrev e15120 : Expr := (Expr.app e15119 e45)
private abbrev e15121 : Expr := (Expr.app e15120 e8)
private abbrev e15122 : Expr := (Expr.app e15118 e15121)
private abbrev e15123 : Expr := (Expr.pi e15122 e12768)
private abbrev e15124 : Expr := (Expr.pi e15116 e15123)
private abbrev e15125 : Expr := (Expr.pi e15080 e15124)
private abbrev e15126 : Expr := (Expr.pi e15114 e15125)
private abbrev e15127 : Expr := (Expr.pi e14033 e15126)
private abbrev e15102 : Expr := (Expr.app e15101 e7)
private abbrev e15104 : Expr := (Expr.app e15083 e8)
private abbrev e15105 : Expr := (Expr.app e15103 e15104)
private abbrev e15106 : Expr := (Expr.app e15090 e8)
private abbrev e15107 : Expr := (Expr.app e15106 e7)
private abbrev e15108 : Expr := (Expr.app e15107 e5)
private abbrev e15109 : Expr := (Expr.app e15105 e15108)
private abbrev e15110 : Expr := (Expr.pi e15102 e15109)
private abbrev e15111 : Expr := (Expr.pi e14020 e15110)
private abbrev e15112 : Expr := (Expr.pi e14018 e15111)
private abbrev e15078 : Expr := (Expr.app e15077 e8)
private abbrev e15079 : Expr := (Expr.pi e4973 e15078)
private abbrev e15084 : Expr := (Expr.app e15083 e45)
private abbrev e15085 : Expr := (Expr.app e15082 e15084)
private abbrev e15087 : Expr := (Expr.app e15083 e50)
private abbrev e15088 : Expr := (Expr.app e15086 e15087)
private abbrev e15089 : Expr := (Expr.app e13886 e15088)
private abbrev e15091 : Expr := (Expr.app e15090 e50)
private abbrev e15092 : Expr := (Expr.app e15091 e45)
private abbrev e15093 : Expr := (Expr.app e15092 e8)
private abbrev e15094 : Expr := (Expr.app e15089 e15093)
private abbrev e15095 : Expr := (Expr.pi e15094 e12768)
private abbrev e15096 : Expr := (Expr.pi e15085 e15095)
private abbrev e15097 : Expr := (Expr.pi e15080 e15096)
private abbrev e15098 : Expr := (Expr.pi e15079 e15097)
private abbrev e15099 : Expr := (Expr.pi e14020 e15098)
private abbrev e15100 : Expr := (Expr.pi e14018 e15099)
private abbrev e13968 : Expr := (Expr.app e13934 e13967)
private abbrev e15174 : Expr := (Expr.app e13682 e8886)
private abbrev e15175 : Expr := (Expr.app e13847 e12763)
private abbrev e15176 : Expr := (Expr.app e15175 e8)
private abbrev e13734 : Expr := (Expr.app e12738 e45)
private abbrev e15177 : Expr := (Expr.app e13886 e13734)
private abbrev e15178 : Expr := (Expr.app e15177 e8)
private abbrev e15179 : Expr := (Expr.pi e15178 e12768)
private abbrev e15180 : Expr := (Expr.pi e15176 e15179)
private abbrev e15181 : Expr := (Expr.pi e15174 e15180)
private abbrev e15182 : Expr := (Expr.lam e12739 e15181)
private abbrev e15183 : Expr := (Expr.lam e12763 e15182)
private abbrev e15184 : Expr := (Expr.app e15183 e12756)
private abbrev e15185 : Expr := (Expr.app e15175 e12756)
private abbrev e15186 : Expr := (Expr.app e13886 e12757)
private abbrev e15187 : Expr := (Expr.app e15186 e8)
private abbrev e15188 : Expr := (Expr.pi e15187 e12768)
private abbrev e15189 : Expr := (Expr.pi e15185 e15188)
private abbrev e15190 : Expr := (Expr.pi e15174 e15189)
private abbrev e15191 : Expr := (Expr.lam e12757 e15190)
private abbrev e15192 : Expr := (Expr.app e15191 e12767)
private abbrev e15193 : Expr := (Expr.app e15186 e12767)
private abbrev e15194 : Expr := (Expr.pi e15193 e12768)
private abbrev e15195 : Expr := (Expr.pi e15185 e15194)
private abbrev e15196 : Expr := (Expr.pi e15174 e15195)
private abbrev e13729 : Expr := (Expr.app e1250 e8886)
private abbrev e13969 : Expr := (Expr.app e13968 e13729)
private abbrev e15197 : Expr := (Expr.app e13684 e5)
private abbrev e15198 : Expr := (Expr.app e15197 e12737)
private abbrev e15199 : Expr := (Expr.app e15198 e5)
private abbrev e15200 : Expr := (Expr.pi e12737 e15199)
private abbrev e13731 : Expr := (Expr.app e1259 e12737)
private abbrev e15201 : Expr := (Expr.app e13847 e12737)
private abbrev e15202 : Expr := (Expr.app e15201 e12756)
private abbrev e13878 : Expr := (Expr.app e13731 e12756)
private abbrev e13970 : Expr := (Expr.app e13969 e13878)
private abbrev e15203 : Expr := (Expr.app e13850 e5)
private abbrev e15204 : Expr := (Expr.app e15203 e12757)
private abbrev e15205 : Expr := (Expr.app e15204 e5)
private abbrev e15206 : Expr := (Expr.pi e12757 e15205)
private abbrev e13880 : Expr := (Expr.app e1259 e12757)
private abbrev e13911 : Expr := (Expr.app e13880 e12767)
private abbrev e13971 : Expr := (Expr.app e13970 e13911)
private abbrev e13812 : Expr := (Expr.app e180 e12694)
private abbrev e13813 : Expr := (Expr.app e13812 e161)
private abbrev e13814 : Expr := (Expr.app e13813 e159)
private abbrev e13815 : Expr := (Expr.app e13814 e147)
private abbrev e13816 : Expr := (Expr.app e13815 e97)
private abbrev e13817 : Expr := (Expr.app e13811 e13816)
private abbrev e13818 : Expr := (Expr.app e13817 e7)
private abbrev e13819 : Expr := (Expr.app e13818 e13539)
private abbrev e13820 : Expr := (Expr.lam e13525 e13819)
private abbrev e13821 : Expr := (Expr.lam e13521 e13820)
private abbrev e13822 : Expr := (Expr.app e13807 e13821)
private abbrev e13823 : Expr := (Expr.app e13822 e8)
private abbrev e13824 : Expr := (Expr.app e13823 e13377)
private abbrev e13825 : Expr := (Expr.app e13824 e7)
private abbrev e13826 : Expr := (Expr.lam e13310 e13825)
private abbrev e13827 : Expr := (Expr.lam e13503 e13826)
private abbrev e13828 : Expr := (Expr.lam e13300 e13827)
private abbrev e13829 : Expr := (Expr.app e13800 e13828)
private abbrev e13830 : Expr := (Expr.app e13829 e8886)
private abbrev e13831 : Expr := (Expr.app e13830 e13719)
private abbrev e13869 : Expr := (Expr.app e13831 e12756)
private abbrev e13902 : Expr := (Expr.app e13869 e12767)
private abbrev e13903 : Expr := (Expr.lam e13716 e13902)
private abbrev e13904 : Expr := (Expr.lam e12655 e13903)
private abbrev e13905 : Expr := (Expr.lam e12651 e13904)
private abbrev e13906 : Expr := (Expr.lam e12594 e13905)
private abbrev e13907 : Expr := (Expr.lam e1 e13906)
private abbrev e13935 : Expr := (Expr.app e13934 e13907)
private abbrev e13936 : Expr := (Expr.app e13935 e13729)
private abbrev e13937 : Expr := (Expr.app e13936 e13878)
private abbrev e13938 : Expr := (Expr.app e13937 e13911)
private abbrev e13939 : Expr := (Expr.lam e12726 e13938)
private abbrev e13775 : Expr := (Expr.app e147 e12694)
private abbrev e13776 : Expr := (Expr.app e13774 e13775)
private abbrev e13777 : Expr := (Expr.app e13776 e7)
private abbrev e13778 : Expr := (Expr.app e13777 e13470)
private abbrev e13779 : Expr := (Expr.lam e13456 e13778)
private abbrev e13780 : Expr := (Expr.lam e12783 e13779)
private abbrev e13781 : Expr := (Expr.app e13770 e13780)
private abbrev e13782 : Expr := (Expr.app e13781 e8)
private abbrev e13783 : Expr := (Expr.app e13782 e13249)
private abbrev e13784 : Expr := (Expr.app e13783 e7)
private abbrev e13785 : Expr := (Expr.lam e13190 e13784)
private abbrev e13786 : Expr := (Expr.lam e12776 e13785)
private abbrev e13787 : Expr := (Expr.lam e12774 e13786)
private abbrev e13788 : Expr := (Expr.app e13763 e13787)
private abbrev e13789 : Expr := (Expr.app e13788 e8886)
private abbrev e13790 : Expr := (Expr.app e13789 e13710)
private abbrev e13865 : Expr := (Expr.app e13790 e12756)
private abbrev e13899 : Expr := (Expr.app e13865 e12767)
private abbrev e13900 : Expr := (Expr.lam e13706 e13899)
private abbrev e13901 : Expr := (Expr.app e13898 e13900)
private abbrev e13908 : Expr := (Expr.app e13901 e13907)
private abbrev e13909 : Expr := (Expr.app e13908 e13729)
private abbrev e13910 : Expr := (Expr.app e13909 e13878)
private abbrev e13912 : Expr := (Expr.app e13910 e13911)
private abbrev e13913 : Expr := (Expr.lam e12726 e13912)
private abbrev e13914 : Expr := (Expr.lam e12717 e13913)
private abbrev e13851 : Expr := (Expr.app e13850 e147)
private abbrev e13852 : Expr := (Expr.app e13851 e13419)
private abbrev e13853 : Expr := (Expr.app e13852 e8)
private abbrev e13854 : Expr := (Expr.app e12758 e159)
private abbrev e13855 : Expr := (Expr.pi e13853 e13854)
private abbrev e13856 : Expr := (Expr.pi e13849 e13855)
private abbrev e13857 : Expr := (Expr.pi e13683 e13856)
private abbrev e13858 : Expr := (Expr.lam e12651 e13857)
private abbrev e13859 : Expr := (Expr.lam e12594 e13858)
private abbrev e13860 : Expr := (Expr.lam e1 e13859)
private abbrev e13861 : Expr := (Expr.app e13413 e13860)
private abbrev e13862 : Expr := (Expr.app e13861 e8886)
private abbrev e13863 : Expr := (Expr.app e13862 e12756)
private abbrev e13864 : Expr := (Expr.app e13863 e8)
private abbrev e13866 : Expr := (Expr.app e13865 e45)
private abbrev e13867 : Expr := (Expr.lam e13706 e13866)
private abbrev e13868 : Expr := (Expr.app e13864 e13867)
private abbrev e13870 : Expr := (Expr.app e13869 e147)
private abbrev e13871 : Expr := (Expr.lam e13716 e13870)
private abbrev e13872 : Expr := (Expr.lam e12655 e13871)
private abbrev e13873 : Expr := (Expr.lam e12651 e13872)
private abbrev e13874 : Expr := (Expr.lam e12594 e13873)
private abbrev e13875 : Expr := (Expr.lam e1 e13874)
private abbrev e13876 : Expr := (Expr.app e13868 e13875)
private abbrev e13877 : Expr := (Expr.app e13876 e13729)
private abbrev e13879 : Expr := (Expr.app e13877 e13878)
private abbrev e13881 : Expr := (Expr.app e13880 e8)
private abbrev e13882 : Expr := (Expr.app e13879 e13881)
private abbrev e13883 : Expr := (Expr.lam e12726 e13882)
private abbrev e13884 : Expr := (Expr.lam e12717 e13883)
private abbrev e13885 : Expr := (Expr.lam e12757 e13884)
private abbrev e13685 : Expr := (Expr.app e13684 e147)
private abbrev e13686 : Expr := (Expr.app e13685 e13132)
private abbrev e13687 : Expr := (Expr.app e13686 e8)
private abbrev e13688 : Expr := (Expr.app e12738 e159)
private abbrev e13689 : Expr := (Expr.app e846 e13688)
private abbrev e13690 : Expr := (Expr.app e13689 e147)
private abbrev e13691 : Expr := (Expr.app e13690 e13419)
private abbrev e13692 : Expr := (Expr.app e13691 e8)
private abbrev e13743 : Expr := (Expr.app e12749 e161)
private abbrev e13744 : Expr := (Expr.app e13743 e159)
private abbrev e13745 : Expr := (Expr.pi e13692 e13744)
private abbrev e13746 : Expr := (Expr.pi e13687 e13745)
private abbrev e13747 : Expr := (Expr.pi e13683 e13746)
private abbrev e13748 : Expr := (Expr.lam e12651 e13747)
private abbrev e13749 : Expr := (Expr.lam e12594 e13748)
private abbrev e13750 : Expr := (Expr.lam e1 e13749)
private abbrev e13751 : Expr := (Expr.app e13413 e13750)
private abbrev e13752 : Expr := (Expr.app e13751 e8886)
private abbrev e13753 : Expr := (Expr.app e13752 e45)
private abbrev e13754 : Expr := (Expr.app e13753 e8)
private abbrev e13791 : Expr := (Expr.app e13790 e50)
private abbrev e13792 : Expr := (Expr.app e13791 e45)
private abbrev e13793 : Expr := (Expr.lam e13706 e13792)
private abbrev e13794 : Expr := (Expr.app e13754 e13793)
private abbrev e13832 : Expr := (Expr.app e13831 e159)
private abbrev e13833 : Expr := (Expr.app e13832 e147)
private abbrev e13834 : Expr := (Expr.lam e13716 e13833)
private abbrev e13835 : Expr := (Expr.lam e12655 e13834)
private abbrev e13836 : Expr := (Expr.lam e12651 e13835)
private abbrev e13837 : Expr := (Expr.lam e12594 e13836)
private abbrev e13838 : Expr := (Expr.lam e1 e13837)
private abbrev e13839 : Expr := (Expr.app e13794 e13838)
private abbrev e13840 : Expr := (Expr.app e13839 e13729)
private abbrev e13732 : Expr := (Expr.app e13731 e45)
private abbrev e13841 : Expr := (Expr.app e13840 e13732)
private abbrev e13735 : Expr := (Expr.app e1259 e13734)
private abbrev e13736 : Expr := (Expr.app e13735 e8)
private abbrev e13842 : Expr := (Expr.app e13841 e13736)
private abbrev e13843 : Expr := (Expr.lam e12726 e13842)
private abbrev e13844 : Expr := (Expr.lam e12717 e13843)
private abbrev e13845 : Expr := (Expr.lam e12739 e13844)
private abbrev e13846 : Expr := (Expr.lam e12737 e13845)
private abbrev e13693 : Expr := (Expr.app e12740 e180)
private abbrev e13694 : Expr := (Expr.app e13693 e161)
private abbrev e13695 : Expr := (Expr.app e13694 e159)
private abbrev e13696 : Expr := (Expr.pi e13692 e13695)
private abbrev e13697 : Expr := (Expr.pi e13687 e13696)
private abbrev e13698 : Expr := (Expr.pi e13683 e13697)
private abbrev e13699 : Expr := (Expr.lam e12651 e13698)
private abbrev e13700 : Expr := (Expr.lam e12594 e13699)
private abbrev e13701 : Expr := (Expr.lam e1 e13700)
private abbrev e13702 : Expr := (Expr.app e13413 e13701)
private abbrev e13703 : Expr := (Expr.app e13702 e8886)
private abbrev e13704 : Expr := (Expr.app e13703 e45)
private abbrev e13705 : Expr := (Expr.app e13704 e8)
private abbrev e13590 : Expr := (Expr.app e13589 e180)
private abbrev e13591 : Expr := (Expr.app e13590 e45)
private abbrev e13592 : Expr := (Expr.app e13591 e8)
private abbrev e13593 : Expr := (Expr.pi e13437 e13592)
private abbrev e13594 : Expr := (Expr.pi e13169 e13593)
private abbrev e13595 : Expr := (Expr.pi e12651 e13594)
private abbrev e13596 : Expr := (Expr.pi e12565 e13595)
private abbrev e13597 : Expr := (Expr.lam e1 e13596)
private abbrev e13598 : Expr := (Expr.app e13158 e13597)
private abbrev e13599 : Expr := (Expr.app e12713 e201)
private abbrev e13600 : Expr := (Expr.app e13599 e8)
private abbrev e13601 : Expr := (Expr.app e13600 e7)
private abbrev e13602 : Expr := (Expr.pi e13448 e13601)
private abbrev e13603 : Expr := (Expr.pi e12776 e13602)
private abbrev e13604 : Expr := (Expr.lam e12774 e13603)
private abbrev e13605 : Expr := (Expr.app e13192 e13604)
private abbrev e13606 : Expr := (Expr.app e13599 e12584)
private abbrev e13607 : Expr := (Expr.app e13606 e5)
private abbrev e13608 : Expr := (Expr.lam e12783 e13607)
private abbrev e13609 : Expr := (Expr.app e13458 e13608)
private abbrev e2451 : Expr := (Expr.app e147 e180)
private abbrev e13610 : Expr := (Expr.app e13609 e2451)
private abbrev e13611 : Expr := (Expr.app e13610 e7)
private abbrev e13612 : Expr := (Expr.app e13611 e13470)
private abbrev e13613 : Expr := (Expr.lam e13456 e13612)
private abbrev e13614 : Expr := (Expr.lam e12783 e13613)
private abbrev e13615 : Expr := (Expr.app e13605 e13614)
private abbrev e13616 : Expr := (Expr.app e13615 e8)
private abbrev e13617 : Expr := (Expr.app e13616 e13249)
private abbrev e13618 : Expr := (Expr.app e13617 e7)
private abbrev e13619 : Expr := (Expr.lam e13190 e13618)
private abbrev e13620 : Expr := (Expr.lam e12776 e13619)
private abbrev e13621 : Expr := (Expr.lam e12774 e13620)
private abbrev e13622 : Expr := (Expr.app e13598 e13621)
private abbrev e13707 : Expr := (Expr.app e13622 e8886)
private abbrev e13711 : Expr := (Expr.app e13707 e13710)
private abbrev e13712 : Expr := (Expr.app e13711 e50)
private abbrev e13713 : Expr := (Expr.app e13712 e45)
private abbrev e13714 : Expr := (Expr.lam e13706 e13713)
private abbrev e13715 : Expr := (Expr.app e13705 e13714)
private abbrev e13629 : Expr := (Expr.app e13589 e949)
private abbrev e13630 : Expr := (Expr.app e13629 e45)
private abbrev e13631 : Expr := (Expr.app e13630 e8)
private abbrev e13632 : Expr := (Expr.pi e13495 e13631)
private abbrev e13633 : Expr := (Expr.pi e13274 e13632)
private abbrev e13634 : Expr := (Expr.pi e12651 e13633)
private abbrev e13635 : Expr := (Expr.pi e12565 e13634)
private abbrev e13636 : Expr := (Expr.lam e1 e13635)
private abbrev e13637 : Expr := (Expr.app e1065 e13636)
private abbrev e13639 : Expr := (Expr.app e13638 e1067)
private abbrev e13640 : Expr := (Expr.app e13639 e8)
private abbrev e13641 : Expr := (Expr.app e13640 e7)
private abbrev e13642 : Expr := (Expr.pi e13515 e13641)
private abbrev e13643 : Expr := (Expr.pi e13504 e13642)
private abbrev e13644 : Expr := (Expr.lam e13311 e13643)
private abbrev e13645 : Expr := (Expr.app e13313 e13644)
private abbrev e13646 : Expr := (Expr.app e13639 e13350)
private abbrev e13647 : Expr := (Expr.app e13646 e5)
private abbrev e13648 : Expr := (Expr.lam e13509 e13647)
private abbrev e13649 : Expr := (Expr.app e13527 e13648)
private abbrev e2621 : Expr := (Expr.app e180 e949)
private abbrev e2622 : Expr := (Expr.app e2621 e161)
private abbrev e2623 : Expr := (Expr.app e2622 e159)
private abbrev e2624 : Expr := (Expr.app e2623 e147)
private abbrev e2625 : Expr := (Expr.app e2624 e97)
private abbrev e13650 : Expr := (Expr.app e13649 e2625)
private abbrev e13651 : Expr := (Expr.app e13650 e7)
private abbrev e13652 : Expr := (Expr.app e13651 e13539)
private abbrev e13653 : Expr := (Expr.lam e13525 e13652)
private abbrev e13654 : Expr := (Expr.lam e13521 e13653)
private abbrev e13655 : Expr := (Expr.app e13645 e13654)
private abbrev e13656 : Expr := (Expr.app e13655 e8)
private abbrev e13657 : Expr := (Expr.app e13656 e13377)
private abbrev e13658 : Expr := (Expr.app e13657 e7)
private abbrev e13659 : Expr := (Expr.lam e13310 e13658)
private abbrev e13660 : Expr := (Expr.lam e13503 e13659)
private abbrev e13661 : Expr := (Expr.lam e13300 e13660)
private abbrev e13662 : Expr := (Expr.app e13637 e13661)
private abbrev e13717 : Expr := (Expr.app e13662 e8886)
private abbrev e13720 : Expr := (Expr.app e13717 e13719)
private abbrev e13721 : Expr := (Expr.app e13720 e159)
private abbrev e13722 : Expr := (Expr.app e13721 e147)
private abbrev e13723 : Expr := (Expr.lam e13716 e13722)
private abbrev e13724 : Expr := (Expr.lam e12655 e13723)
private abbrev e13725 : Expr := (Expr.lam e12651 e13724)
private abbrev e13726 : Expr := (Expr.lam e12594 e13725)
private abbrev e13727 : Expr := (Expr.lam e1 e13726)
private abbrev e13728 : Expr := (Expr.app e13715 e13727)
private abbrev e13730 : Expr := (Expr.app e13728 e13729)
private abbrev e13733 : Expr := (Expr.app e13730 e13732)
private abbrev e13737 : Expr := (Expr.app e13733 e13736)
private abbrev e13738 : Expr := (Expr.lam e12726 e13737)
private abbrev e13739 : Expr := (Expr.lam e12717 e13738)
private abbrev e13740 : Expr := (Expr.lam e12739 e13739)
private abbrev e13741 : Expr := (Expr.lam e12737 e13740)
private abbrev e13742 : Expr := (Expr.lam e4973 e13741)
private abbrev e1063 : Expr := (Expr.app e839 e159)
private abbrev e2325 : Expr := (Expr.app e1063 e8)
private abbrev e13129 : Expr := (Expr.app e12559 e161)
private abbrev e13130 : Expr := (Expr.app e846 e13129)
private abbrev e13131 : Expr := (Expr.app e13130 e147)
private abbrev e13133 : Expr := (Expr.app e13131 e13132)
private abbrev e13134 : Expr := (Expr.app e13133 e8)
private abbrev e13414 : Expr := (Expr.app e12640 e180)
private abbrev e13415 : Expr := (Expr.app e13414 e159)
private abbrev e13416 : Expr := (Expr.app e846 e13415)
private abbrev e13417 : Expr := (Expr.app e13416 e147)
private abbrev e13420 : Expr := (Expr.app e13417 e13419)
private abbrev e13421 : Expr := (Expr.app e13420 e8)
private abbrev e13575 : Expr := (Expr.app e12712 e201)
private abbrev e13576 : Expr := (Expr.app e13575 e180)
private abbrev e13577 : Expr := (Expr.app e13576 e161)
private abbrev e13578 : Expr := (Expr.app e13577 e159)
private abbrev e13579 : Expr := (Expr.pi e13421 e13578)
private abbrev e13580 : Expr := (Expr.pi e13134 e13579)
private abbrev e13581 : Expr := (Expr.pi e2325 e13580)
private abbrev e13582 : Expr := (Expr.lam e12651 e13581)
private abbrev e13583 : Expr := (Expr.lam e12594 e13582)
private abbrev e13584 : Expr := (Expr.lam e1 e13583)
private abbrev e13585 : Expr := (Expr.app e13413 e13584)
private abbrev e13586 : Expr := (Expr.app e13585 e69)
private abbrev e13587 : Expr := (Expr.app e13586 e45)
private abbrev e13588 : Expr := (Expr.app e13587 e8)
private abbrev e2363 : Expr := (Expr.app e839 e69)
private abbrev e13157 : Expr := (Expr.app e2363 e4972)
private abbrev e13623 : Expr := (Expr.app e13622 e97)
private abbrev e2482 : Expr := (Expr.app e1052 e97)
private abbrev e13257 : Expr := (Expr.app e2482 e4972)
private abbrev e13258 : Expr := (Expr.app e13257 e5)
private abbrev e13624 : Expr := (Expr.app e13623 e13258)
private abbrev e13625 : Expr := (Expr.app e13624 e50)
private abbrev e13626 : Expr := (Expr.app e13625 e45)
private abbrev e13627 : Expr := (Expr.lam e13157 e13626)
private abbrev e13628 : Expr := (Expr.app e13588 e13627)
private abbrev e2490 : Expr := (Expr.app e839 e161)
private abbrev e2491 : Expr := (Expr.app e2490 e173)
private abbrev e13663 : Expr := (Expr.app e13662 e180)
private abbrev e2656 : Expr := (Expr.app e1052 e180)
private abbrev e2657 : Expr := (Expr.app e2656 e51)
private abbrev e2658 : Expr := (Expr.app e2657 e5)
private abbrev e13664 : Expr := (Expr.app e13663 e2658)
private abbrev e13665 : Expr := (Expr.app e13664 e159)
private abbrev e13666 : Expr := (Expr.app e13665 e147)
private abbrev e13667 : Expr := (Expr.lam e2491 e13666)
private abbrev e13668 : Expr := (Expr.lam e12655 e13667)
private abbrev e13669 : Expr := (Expr.lam e12651 e13668)
private abbrev e13670 : Expr := (Expr.lam e12594 e13669)
private abbrev e13671 : Expr := (Expr.lam e1 e13670)
private abbrev e13672 : Expr := (Expr.app e13628 e13671)
private abbrev e2668 : Expr := (Expr.app e1250 e69)
private abbrev e13673 : Expr := (Expr.app e13672 e2668)
private abbrev e13395 : Expr := (Expr.app e12559 e69)
private abbrev e13396 : Expr := (Expr.app e1259 e13395)
private abbrev e13397 : Expr := (Expr.app e13396 e45)
private abbrev e13674 : Expr := (Expr.app e13673 e13397)
private abbrev e13563 : Expr := (Expr.app e12640 e69)
private abbrev e13564 : Expr := (Expr.app e13563 e45)
private abbrev e13565 : Expr := (Expr.app e1259 e13564)
private abbrev e13566 : Expr := (Expr.app e13565 e8)
private abbrev e13675 : Expr := (Expr.app e13674 e13566)
private abbrev e13676 : Expr := (Expr.lam e12726 e13675)
private abbrev e13677 : Expr := (Expr.lam e12717 e13676)
private abbrev e13678 : Expr := (Expr.lam e12642 e13677)
private abbrev e13679 : Expr := (Expr.lam e12560 e13678)
private abbrev e13680 : Expr := (Expr.lam e4973 e13679)
private abbrev e13681 : Expr := (Expr.lam e1 e13680)
private abbrev e2349 : Expr := (Expr.app e854 e201)
private abbrev e2350 : Expr := (Expr.app e2349 e180)
private abbrev e2351 : Expr := (Expr.app e2350 e161)
private abbrev e2352 : Expr := (Expr.app e2351 e159)
private abbrev e13422 : Expr := (Expr.pi e13421 e2352)
private abbrev e13423 : Expr := (Expr.pi e13134 e13422)
private abbrev e13424 : Expr := (Expr.pi e2325 e13423)
private abbrev e13425 : Expr := (Expr.lam e12651 e13424)
private abbrev e13426 : Expr := (Expr.lam e12594 e13425)
private abbrev e13427 : Expr := (Expr.lam e1 e13426)
private abbrev e13428 : Expr := (Expr.app e13413 e13427)
private abbrev e13429 : Expr := (Expr.app e13428 e69)
private abbrev e13430 : Expr := (Expr.app e13429 e45)
private abbrev e13431 : Expr := (Expr.app e13430 e8)
private abbrev e2391 : Expr := (Expr.app e854 e50)
private abbrev e2392 : Expr := (Expr.app e2391 e180)
private abbrev e2393 : Expr := (Expr.app e2392 e45)
private abbrev e2394 : Expr := (Expr.app e2393 e8)
private abbrev e13438 : Expr := (Expr.pi e13437 e2394)
private abbrev e13439 : Expr := (Expr.pi e13169 e13438)
private abbrev e13440 : Expr := (Expr.pi e12651 e13439)
private abbrev e13441 : Expr := (Expr.pi e12565 e13440)
private abbrev e13442 : Expr := (Expr.lam e1 e13441)
private abbrev e13443 : Expr := (Expr.app e13158 e13442)
private abbrev e13206 : Expr := (Expr.app e856 e4972)
private abbrev e13207 : Expr := (Expr.app e13206 e201)
private abbrev e13208 : Expr := (Expr.app e13207 e8)
private abbrev e13209 : Expr := (Expr.app e13208 e7)
private abbrev e13449 : Expr := (Expr.pi e13448 e13209)
private abbrev e13450 : Expr := (Expr.pi e12776 e13449)
private abbrev e13451 : Expr := (Expr.lam e12774 e13450)
private abbrev e13452 : Expr := (Expr.app e13192 e13451)
private abbrev e13223 : Expr := (Expr.app e13207 e12584)
private abbrev e13224 : Expr := (Expr.app e13223 e5)
private abbrev e13459 : Expr := (Expr.lam e12783 e13224)
private abbrev e13460 : Expr := (Expr.app e13458 e13459)
private abbrev e13461 : Expr := (Expr.app e13460 e2451)
private abbrev e13462 : Expr := (Expr.app e13461 e7)
private abbrev e13471 : Expr := (Expr.app e13462 e13470)
private abbrev e13472 : Expr := (Expr.lam e13456 e13471)
private abbrev e13473 : Expr := (Expr.lam e12783 e13472)
private abbrev e13474 : Expr := (Expr.app e13452 e13473)
private abbrev e13475 : Expr := (Expr.app e13474 e8)
private abbrev e13476 : Expr := (Expr.app e13475 e13249)
private abbrev e13477 : Expr := (Expr.app e13476 e7)
private abbrev e13478 : Expr := (Expr.lam e13190 e13477)
private abbrev e13479 : Expr := (Expr.lam e12776 e13478)
private abbrev e13480 : Expr := (Expr.lam e12774 e13479)
private abbrev e13481 : Expr := (Expr.app e13443 e13480)
private abbrev e13482 : Expr := (Expr.app e13481 e97)
private abbrev e13483 : Expr := (Expr.app e13482 e13258)
private abbrev e13484 : Expr := (Expr.app e13483 e50)
private abbrev e13485 : Expr := (Expr.app e13484 e45)
private abbrev e13486 : Expr := (Expr.lam e13157 e13485)
private abbrev e13487 : Expr := (Expr.app e13431 e13486)
private abbrev e1087 : Expr := (Expr.bvar 16)
private abbrev e2537 : Expr := (Expr.app e1087 e50)
private abbrev e2538 : Expr := (Expr.app e2537 e949)
private abbrev e2539 : Expr := (Expr.app e2538 e45)
private abbrev e2540 : Expr := (Expr.app e2539 e8)
private abbrev e13496 : Expr := (Expr.pi e13495 e2540)
private abbrev e13497 : Expr := (Expr.pi e13274 e13496)
private abbrev e13498 : Expr := (Expr.pi e12651 e13497)
private abbrev e13499 : Expr := (Expr.pi e12565 e13498)
private abbrev e13500 : Expr := (Expr.lam e1 e13499)
private abbrev e13501 : Expr := (Expr.app e1065 e13500)
private abbrev e1089 : Expr := (Expr.bvar 17)
private abbrev e2590 : Expr := (Expr.app e1089 e253)
private abbrev e2591 : Expr := (Expr.app e2590 e1067)
private abbrev e2592 : Expr := (Expr.app e2591 e8)
private abbrev e2593 : Expr := (Expr.app e2592 e7)
private abbrev e13516 : Expr := (Expr.pi e13515 e2593)
private abbrev e13517 : Expr := (Expr.pi e13504 e13516)
private abbrev e13518 : Expr := (Expr.lam e13311 e13517)
private abbrev e13519 : Expr := (Expr.app e13313 e13518)
private abbrev e13351 : Expr := (Expr.app e2591 e13350)
private abbrev e13352 : Expr := (Expr.app e13351 e5)
private abbrev e13528 : Expr := (Expr.lam e13509 e13352)
private abbrev e13529 : Expr := (Expr.app e13527 e13528)
private abbrev e13530 : Expr := (Expr.app e13529 e2625)
private abbrev e13531 : Expr := (Expr.app e13530 e7)
private abbrev e13540 : Expr := (Expr.app e13531 e13539)
private abbrev e13541 : Expr := (Expr.lam e13525 e13540)
private abbrev e13542 : Expr := (Expr.lam e13521 e13541)
private abbrev e13543 : Expr := (Expr.app e13519 e13542)
private abbrev e13544 : Expr := (Expr.app e13543 e8)
private abbrev e13545 : Expr := (Expr.app e13544 e13377)
private abbrev e13546 : Expr := (Expr.app e13545 e7)
private abbrev e13547 : Expr := (Expr.lam e13310 e13546)
private abbrev e13548 : Expr := (Expr.lam e13503 e13547)
private abbrev e13549 : Expr := (Expr.lam e13300 e13548)
private abbrev e13550 : Expr := (Expr.app e13501 e13549)
private abbrev e13551 : Expr := (Expr.app e13550 e180)
private abbrev e13552 : Expr := (Expr.app e13551 e2658)
private abbrev e13553 : Expr := (Expr.app e13552 e159)
private abbrev e13554 : Expr := (Expr.app e13553 e147)
private abbrev e13555 : Expr := (Expr.lam e2491 e13554)
private abbrev e13556 : Expr := (Expr.lam e12655 e13555)
private abbrev e13557 : Expr := (Expr.lam e12651 e13556)
private abbrev e13558 : Expr := (Expr.lam e12594 e13557)
private abbrev e13559 : Expr := (Expr.lam e1 e13558)
private abbrev e13560 : Expr := (Expr.app e13487 e13559)
private abbrev e13561 : Expr := (Expr.app e13560 e2668)
private abbrev e13562 : Expr := (Expr.app e13561 e13397)
private abbrev e13567 : Expr := (Expr.app e13562 e13566)
private abbrev e13568 : Expr := (Expr.lam e12666 e13567)
private abbrev e13569 : Expr := (Expr.lam e12649 e13568)
private abbrev e13570 : Expr := (Expr.lam e12642 e13569)
private abbrev e13571 : Expr := (Expr.lam e12560 e13570)
private abbrev e13572 : Expr := (Expr.lam e4973 e13571)
private abbrev e13573 : Expr := (Expr.lam e1 e13572)
private abbrev e13574 : Expr := (Expr.lam e12646 e13573)
private abbrev e2318 : Expr := (Expr.app e180 e8)
private abbrev e2319 : Expr := (Expr.app e2318 e5)
private abbrev e2320 : Expr := (Expr.app e2319 e7)
private abbrev e13125 : Expr := (Expr.pi e4973 e2320)
private abbrev e13126 : Expr := (Expr.lam e12565 e13125)
private abbrev e13127 : Expr := (Expr.lam e1 e13126)
private abbrev e13128 : Expr := (Expr.app e13124 e13127)
private abbrev e2334 : Expr := (Expr.app e1067 e8)
private abbrev e2335 : Expr := (Expr.app e2334 e5)
private abbrev e2336 : Expr := (Expr.app e2335 e7)
private abbrev e13135 : Expr := (Expr.pi e4973 e2336)
private abbrev e13136 : Expr := (Expr.lam e12565 e13135)
private abbrev e13137 : Expr := (Expr.lam e1 e13136)
private abbrev e13138 : Expr := (Expr.app e12564 e13137)
private abbrev e13139 : Expr := (Expr.app e13138 e180)
private abbrev e13140 : Expr := (Expr.app e13139 e159)
private abbrev e13141 : Expr := (Expr.app e846 e13140)
private abbrev e13142 : Expr := (Expr.app e13141 e147)
private abbrev e13143 : Expr := (Expr.app e13138 e50)
private abbrev e13144 : Expr := (Expr.app e13143 e45)
private abbrev e13145 : Expr := (Expr.app e13142 e13144)
private abbrev e13146 : Expr := (Expr.app e13145 e8)
private abbrev e13147 : Expr := (Expr.pi e13146 e2352)
private abbrev e13148 : Expr := (Expr.pi e13134 e13147)
private abbrev e13149 : Expr := (Expr.pi e2325 e13148)
private abbrev e13150 : Expr := (Expr.lam e12600 e13149)
private abbrev e13151 : Expr := (Expr.lam e12594 e13150)
private abbrev e13152 : Expr := (Expr.lam e1 e13151)
private abbrev e13153 : Expr := (Expr.app e13128 e13152)
private abbrev e13154 : Expr := (Expr.app e13153 e69)
private abbrev e13155 : Expr := (Expr.app e13154 e45)
private abbrev e13156 : Expr := (Expr.app e13155 e8)
private abbrev e2367 : Expr := (Expr.app e856 e8)
private abbrev e2368 : Expr := (Expr.app e2367 e5)
private abbrev e2369 : Expr := (Expr.app e2368 e7)
private abbrev e13159 : Expr := (Expr.pi e4973 e2369)
private abbrev e13160 : Expr := (Expr.lam e12565 e13159)
private abbrev e13161 : Expr := (Expr.lam e1 e13160)
private abbrev e13162 : Expr := (Expr.app e12564 e13161)
private abbrev e13163 : Expr := (Expr.app e13162 e7)
private abbrev e13164 : Expr := (Expr.app e13163 e5)
private abbrev e13170 : Expr := (Expr.app e13138 e45)
private abbrev e13171 : Expr := (Expr.app e13170 e8)
private abbrev e13172 : Expr := (Expr.app e846 e13171)
private abbrev e13173 : Expr := (Expr.app e13172 e7)
private abbrev e13174 : Expr := (Expr.app e13138 e4972)
private abbrev e13175 : Expr := (Expr.app e13174 e12584)
private abbrev e13176 : Expr := (Expr.app e13173 e13175)
private abbrev e13177 : Expr := (Expr.app e12586 e13137)
private abbrev e13178 : Expr := (Expr.app e13176 e13177)
private abbrev e13179 : Expr := (Expr.pi e13178 e2394)
private abbrev e13180 : Expr := (Expr.pi e13169 e13179)
private abbrev e13181 : Expr := (Expr.pi e13164 e13180)
private abbrev e13182 : Expr := (Expr.pi e12565 e13181)
private abbrev e13183 : Expr := (Expr.lam e1 e13182)
private abbrev e13184 : Expr := (Expr.app e13158 e13183)
private abbrev e13185 : Expr := (Expr.app e12598 e4972)
private abbrev e13186 : Expr := (Expr.app e13185 e5)
private abbrev e13193 : Expr := (Expr.app e13174 e5)
private abbrev e2413 : Expr := (Expr.app e1087 e8)
private abbrev e2414 : Expr := (Expr.app e2413 e5)
private abbrev e2415 : Expr := (Expr.app e2414 e7)
private abbrev e13194 : Expr := (Expr.pi e4973 e2415)
private abbrev e13195 : Expr := (Expr.lam e12565 e13194)
private abbrev e13196 : Expr := (Expr.lam e1 e13195)
private abbrev e13197 : Expr := (Expr.app e12564 e13196)
private abbrev e13198 : Expr := (Expr.app e13197 e4972)
private abbrev e13199 : Expr := (Expr.app e13198 e7)
private abbrev e13200 : Expr := (Expr.app e846 e13199)
private abbrev e13201 : Expr := (Expr.app e13200 e5)
private abbrev e13202 : Expr := (Expr.app e13198 e12584)
private abbrev e13203 : Expr := (Expr.app e13201 e13202)
private abbrev e13204 : Expr := (Expr.app e12586 e13196)
private abbrev e13205 : Expr := (Expr.app e13203 e13204)
private abbrev e13210 : Expr := (Expr.pi e13205 e13209)
private abbrev e13211 : Expr := (Expr.pi e13193 e13210)
private abbrev e13212 : Expr := (Expr.lam e12774 e13211)
private abbrev e13213 : Expr := (Expr.app e13192 e13212)
private abbrev e13214 : Expr := (Expr.app e12564 e12609)
private abbrev e13215 : Expr := (Expr.app e13214 e4972)
private abbrev e13216 : Expr := (Expr.app e13215 e12584)
private abbrev e13217 : Expr := (Expr.app e846 e13175)
private abbrev e13218 : Expr := (Expr.app e13217 e5)
private abbrev e13219 : Expr := (Expr.app e13218 e13175)
private abbrev e13220 : Expr := (Expr.app e13219 e13177)
private abbrev e13221 : Expr := (Expr.app e943 e13202)
private abbrev e13222 : Expr := (Expr.app e13221 e13204)
private abbrev e13225 : Expr := (Expr.lam e13202 e13224)
private abbrev e13226 : Expr := (Expr.app e13222 e13225)
private abbrev e13227 : Expr := (Expr.app e13226 e2451)
private abbrev e13228 : Expr := (Expr.app e13227 e7)
private abbrev e13229 : Expr := (Expr.app e1010 e13202)
private abbrev e13230 : Expr := (Expr.app e13229 e7)
private abbrev e13231 : Expr := (Expr.app e13230 e13204)
private abbrev e13232 : Expr := (Expr.app e1025 e13202)
private abbrev e13233 : Expr := (Expr.app e13232 e7)
private abbrev e13234 : Expr := (Expr.app e13233 e13204)
private abbrev e13235 : Expr := (Expr.app e13234 e5)
private abbrev e13236 : Expr := (Expr.app e13231 e13235)
private abbrev e13237 : Expr := (Expr.app e13228 e13236)
private abbrev e13238 : Expr := (Expr.lam e13220 e13237)
private abbrev e13239 : Expr := (Expr.lam e13216 e13238)
private abbrev e13240 : Expr := (Expr.app e13213 e13239)
private abbrev e13241 : Expr := (Expr.app e13240 e8)
private abbrev e13250 : Expr := (Expr.app e13241 e13249)
private abbrev e13251 : Expr := (Expr.app e13250 e7)
private abbrev e13252 : Expr := (Expr.lam e13190 e13251)
private abbrev e13253 : Expr := (Expr.lam e13186 e13252)
private abbrev e13254 : Expr := (Expr.lam e12774 e13253)
private abbrev e13255 : Expr := (Expr.app e13184 e13254)
private abbrev e13256 : Expr := (Expr.app e13255 e97)
private abbrev e13259 : Expr := (Expr.app e13256 e13258)
private abbrev e13260 : Expr := (Expr.app e13259 e50)
private abbrev e13261 : Expr := (Expr.app e13260 e45)
private abbrev e13262 : Expr := (Expr.lam e13157 e13261)
private abbrev e13263 : Expr := (Expr.app e13156 e13262)
private abbrev e2493 : Expr := (Expr.app e1089 e8)
private abbrev e2494 : Expr := (Expr.app e2493 e5)
private abbrev e2495 : Expr := (Expr.app e2494 e7)
private abbrev e13264 : Expr := (Expr.pi e4973 e2495)
private abbrev e13265 : Expr := (Expr.lam e12565 e13264)
private abbrev e13266 : Expr := (Expr.lam e1 e13265)
private abbrev e13267 : Expr := (Expr.app e12564 e13266)
private abbrev e13268 : Expr := (Expr.app e13267 e7)
private abbrev e13269 : Expr := (Expr.app e13268 e5)
private abbrev e2513 : Expr := (Expr.bvar 19)
private abbrev e2515 : Expr := (Expr.app e2513 e8)
private abbrev e2516 : Expr := (Expr.app e2515 e5)
private abbrev e2517 : Expr := (Expr.app e2516 e7)
private abbrev e13275 : Expr := (Expr.pi e4973 e2517)
private abbrev e13276 : Expr := (Expr.lam e12565 e13275)
private abbrev e13277 : Expr := (Expr.lam e1 e13276)
private abbrev e13278 : Expr := (Expr.app e12564 e13277)
private abbrev e13279 : Expr := (Expr.app e13278 e45)
private abbrev e13280 : Expr := (Expr.app e13279 e8)
private abbrev e13281 : Expr := (Expr.app e846 e13280)
private abbrev e13282 : Expr := (Expr.app e13281 e7)
private abbrev e13283 : Expr := (Expr.app e13278 e1101)
private abbrev e13286 : Expr := (Expr.app e13283 e13285)
private abbrev e13287 : Expr := (Expr.app e13282 e13286)
private abbrev e13288 : Expr := (Expr.app e12606 e13277)
private abbrev e13289 : Expr := (Expr.app e13288 e159)
private abbrev e13290 : Expr := (Expr.app e13289 e147)
private abbrev e13291 : Expr := (Expr.app e13290 e97)
private abbrev e13292 : Expr := (Expr.app e13291 e69)
private abbrev e13293 : Expr := (Expr.app e13287 e13292)
private abbrev e13294 : Expr := (Expr.pi e13293 e2540)
private abbrev e13295 : Expr := (Expr.pi e13274 e13294)
private abbrev e13296 : Expr := (Expr.pi e13269 e13295)
private abbrev e13297 : Expr := (Expr.pi e12565 e13296)
private abbrev e13298 : Expr := (Expr.lam e1 e13297)
private abbrev e13299 : Expr := (Expr.app e1065 e13298)
private abbrev e13301 : Expr := (Expr.app e13197 e1125)
private abbrev e13302 : Expr := (Expr.app e13301 e5)
private abbrev e13314 : Expr := (Expr.app e13283 e5)
private abbrev e2511 : Expr := (Expr.bvar 20)
private abbrev e2568 : Expr := (Expr.app e2511 e8)
private abbrev e2569 : Expr := (Expr.app e2568 e5)
private abbrev e2570 : Expr := (Expr.app e2569 e7)
private abbrev e13315 : Expr := (Expr.pi e4973 e2570)
private abbrev e13316 : Expr := (Expr.lam e12565 e13315)
private abbrev e13317 : Expr := (Expr.lam e1 e13316)
private abbrev e13318 : Expr := (Expr.app e12564 e13317)
private abbrev e13319 : Expr := (Expr.app e13318 e237)
private abbrev e13320 : Expr := (Expr.app e13319 e7)
private abbrev e13321 : Expr := (Expr.app e846 e13320)
private abbrev e13322 : Expr := (Expr.app e13321 e5)
private abbrev e13325 : Expr := (Expr.app e13319 e13324)
private abbrev e13326 : Expr := (Expr.app e13322 e13325)
private abbrev e13327 : Expr := (Expr.app e12606 e13317)
private abbrev e13328 : Expr := (Expr.app e13327 e161)
private abbrev e13329 : Expr := (Expr.app e13328 e159)
private abbrev e13330 : Expr := (Expr.app e13329 e147)
private abbrev e13331 : Expr := (Expr.app e13330 e97)
private abbrev e13332 : Expr := (Expr.app e13326 e13331)
private abbrev e13333 : Expr := (Expr.pi e13332 e2593)
private abbrev e13334 : Expr := (Expr.pi e13314 e13333)
private abbrev e13335 : Expr := (Expr.lam e13311 e13334)
private abbrev e13336 : Expr := (Expr.app e13313 e13335)
private abbrev e1144 : Expr := (Expr.bvar 18)
private abbrev e2599 : Expr := (Expr.app e1144 e8)
private abbrev e2600 : Expr := (Expr.app e2599 e5)
private abbrev e2601 : Expr := (Expr.app e2600 e7)
private abbrev e13337 : Expr := (Expr.pi e4973 e2601)
private abbrev e13338 : Expr := (Expr.lam e12565 e13337)
private abbrev e13339 : Expr := (Expr.lam e1 e13338)
private abbrev e13340 : Expr := (Expr.app e12564 e13339)
private abbrev e13341 : Expr := (Expr.app e13340 e247)
private abbrev e13342 : Expr := (Expr.app e13341 e13273)
private abbrev e13343 : Expr := (Expr.app e846 e13286)
private abbrev e13344 : Expr := (Expr.app e13343 e5)
private abbrev e13345 : Expr := (Expr.app e13344 e13286)
private abbrev e13346 : Expr := (Expr.app e13345 e13292)
private abbrev e13347 : Expr := (Expr.app e943 e13325)
private abbrev e13348 : Expr := (Expr.app e13347 e13331)
private abbrev e13353 : Expr := (Expr.lam e13325 e13352)
private abbrev e13354 : Expr := (Expr.app e13348 e13353)
private abbrev e13355 : Expr := (Expr.app e13354 e2625)
private abbrev e13356 : Expr := (Expr.app e13355 e7)
private abbrev e13357 : Expr := (Expr.app e1010 e13325)
private abbrev e13358 : Expr := (Expr.app e13357 e7)
private abbrev e13359 : Expr := (Expr.app e13358 e13331)
private abbrev e13360 : Expr := (Expr.app e1025 e13325)
private abbrev e13361 : Expr := (Expr.app e13360 e7)
private abbrev e13362 : Expr := (Expr.app e13361 e13331)
private abbrev e13363 : Expr := (Expr.app e13362 e5)
private abbrev e13364 : Expr := (Expr.app e13359 e13363)
private abbrev e13365 : Expr := (Expr.app e13356 e13364)
private abbrev e13366 : Expr := (Expr.lam e13346 e13365)
private abbrev e13367 : Expr := (Expr.lam e13342 e13366)
private abbrev e13368 : Expr := (Expr.app e13336 e13367)
private abbrev e13369 : Expr := (Expr.app e13368 e8)
private abbrev e13378 : Expr := (Expr.app e13369 e13377)
private abbrev e13379 : Expr := (Expr.app e13378 e7)
private abbrev e13380 : Expr := (Expr.lam e13310 e13379)
private abbrev e13381 : Expr := (Expr.lam e13302 e13380)
private abbrev e13382 : Expr := (Expr.lam e13300 e13381)
private abbrev e13383 : Expr := (Expr.app e13299 e13382)
private abbrev e13384 : Expr := (Expr.app e13383 e180)
private abbrev e13385 : Expr := (Expr.app e13384 e2658)
private abbrev e13386 : Expr := (Expr.app e13385 e159)
private abbrev e13387 : Expr := (Expr.app e13386 e147)
private abbrev e13388 : Expr := (Expr.lam e2491 e13387)
private abbrev e13389 : Expr := (Expr.lam e12601 e13388)
private abbrev e13390 : Expr := (Expr.lam e12600 e13389)
private abbrev e13391 : Expr := (Expr.lam e12594 e13390)
private abbrev e13392 : Expr := (Expr.lam e1 e13391)
private abbrev e13393 : Expr := (Expr.app e13263 e13392)
private abbrev e13394 : Expr := (Expr.app e13393 e2668)
private abbrev e13398 : Expr := (Expr.app e13394 e13397)
private abbrev e13399 : Expr := (Expr.app e12564 e13127)
private abbrev e13400 : Expr := (Expr.app e13399 e69)
private abbrev e13401 : Expr := (Expr.app e13400 e45)
private abbrev e13402 : Expr := (Expr.app e1259 e13401)
private abbrev e13403 : Expr := (Expr.app e13402 e8)
private abbrev e13404 : Expr := (Expr.app e13398 e13403)
private abbrev e13405 : Expr := (Expr.lam e12620 e13404)
private abbrev e13406 : Expr := (Expr.lam e12592 e13405)
private abbrev e13407 : Expr := (Expr.lam e12581 e13406)
private abbrev e13408 : Expr := (Expr.lam e12560 e13407)
private abbrev e13409 : Expr := (Expr.lam e4973 e13408)
private abbrev e13410 : Expr := (Expr.lam e1 e13409)
private abbrev e13411 : Expr := (Expr.lam e12575 e13410)
private abbrev e13412 : Expr := (Expr.lam e12563 e13411)
private abbrev e2316 : Expr := (Expr.app e818 e159)
private abbrev e162 : Expr := (Expr.app e33 e161)
private abbrev e163 : Expr := (Expr.app e162 e5)
private abbrev e12898 : Expr := (Expr.app e4965 e180)
private abbrev e12899 : Expr := (Expr.pi e12898 e2320)
private abbrev e12900 : Expr := (Expr.lam e163 e12899)
private abbrev e12901 : Expr := (Expr.lam e1 e12900)
private abbrev e12902 : Expr := (Expr.app e2316 e12901)
private abbrev e2326 : Expr := (Expr.app e975 e161)
private abbrev e2327 : Expr := (Expr.app e846 e2326)
private abbrev e2328 : Expr := (Expr.app e2327 e147)
private abbrev e2329 : Expr := (Expr.app e30 e854)
private abbrev e2330 : Expr := (Expr.app e2329 e45)
private abbrev e2331 : Expr := (Expr.app e2328 e2330)
private abbrev e2332 : Expr := (Expr.app e2331 e8)
private abbrev e948 : Expr := (Expr.app e68 e856)
private abbrev e950 : Expr := (Expr.app e33 e949)
private abbrev e951 : Expr := (Expr.app e950 e5)
private abbrev e12903 : Expr := (Expr.app e4965 e1067)
private abbrev e12904 : Expr := (Expr.pi e12903 e2336)
private abbrev e12905 : Expr := (Expr.lam e951 e12904)
private abbrev e12906 : Expr := (Expr.lam e1 e12905)
private abbrev e12907 : Expr := (Expr.app e948 e12906)
private abbrev e12908 : Expr := (Expr.app e12907 e180)
private abbrev e12909 : Expr := (Expr.app e12908 e159)
private abbrev e12910 : Expr := (Expr.app e846 e12909)
private abbrev e12911 : Expr := (Expr.app e12910 e147)
private abbrev e12912 : Expr := (Expr.app e12907 e50)
private abbrev e12913 : Expr := (Expr.app e12912 e45)
private abbrev e12914 : Expr := (Expr.app e12911 e12913)
private abbrev e12915 : Expr := (Expr.app e12914 e8)
private abbrev e12916 : Expr := (Expr.pi e12915 e2352)
private abbrev e12917 : Expr := (Expr.pi e2332 e12916)
private abbrev e12918 : Expr := (Expr.pi e2325 e12917)
private abbrev e12919 : Expr := (Expr.lam e12532 e12918)
private abbrev e12920 : Expr := (Expr.lam e2263 e12919)
private abbrev e12921 : Expr := (Expr.lam e1 e12920)
private abbrev e12922 : Expr := (Expr.app e12902 e12921)
private abbrev e12923 : Expr := (Expr.app e12922 e69)
private abbrev e12924 : Expr := (Expr.app e12923 e45)
private abbrev e12925 : Expr := (Expr.app e12924 e8)
private abbrev e2364 : Expr := (Expr.app e2363 e159)
private abbrev e2365 : Expr := (Expr.app e899 e161)
private abbrev e831 : Expr := (Expr.app e830 e5)
private abbrev e974 : Expr := (Expr.app e68 e201)
private abbrev e976 : Expr := (Expr.app e975 e5)
private abbrev e12926 : Expr := (Expr.app e4965 e856)
private abbrev e12927 : Expr := (Expr.pi e12926 e2369)
private abbrev e12928 : Expr := (Expr.lam e976 e12927)
private abbrev e12929 : Expr := (Expr.lam e1 e12928)
private abbrev e12930 : Expr := (Expr.app e974 e12929)
private abbrev e12931 : Expr := (Expr.app e12930 e7)
private abbrev e12932 : Expr := (Expr.app e12931 e5)
private abbrev e2376 : Expr := (Expr.app e975 e8)
private abbrev e2377 : Expr := (Expr.app e846 e2376)
private abbrev e2378 : Expr := (Expr.app e2377 e7)
private abbrev e2379 : Expr := (Expr.app e2329 e854)
private abbrev e2380 : Expr := (Expr.app e2378 e2379)
private abbrev e917 : Expr := (Expr.app e135 e854)
private abbrev e2381 : Expr := (Expr.app e2380 e917)
private abbrev e12933 : Expr := (Expr.app e12907 e45)
private abbrev e12934 : Expr := (Expr.app e12933 e8)
private abbrev e12935 : Expr := (Expr.app e846 e12934)
private abbrev e12936 : Expr := (Expr.app e12935 e7)
private abbrev e12937 : Expr := (Expr.app e12907 e856)
private abbrev e961 : Expr := (Expr.app e135 e856)
private abbrev e12938 : Expr := (Expr.app e12937 e961)
private abbrev e12939 : Expr := (Expr.app e12936 e12938)
private abbrev e964 : Expr := (Expr.app e145 e856)
private abbrev e12940 : Expr := (Expr.app e964 e12906)
private abbrev e12941 : Expr := (Expr.app e12939 e12940)
private abbrev e12942 : Expr := (Expr.pi e12941 e2394)
private abbrev e12943 : Expr := (Expr.pi e2381 e12942)
private abbrev e12944 : Expr := (Expr.pi e12932 e12943)
private abbrev e12945 : Expr := (Expr.pi e831 e12944)
private abbrev e12946 : Expr := (Expr.lam e1 e12945)
private abbrev e12947 : Expr := (Expr.app e2365 e12946)
private abbrev e2401 : Expr := (Expr.app e162 e161)
private abbrev e12948 : Expr := (Expr.app e12530 e180)
private abbrev e12949 : Expr := (Expr.app e12948 e5)
private abbrev e944 : Expr := (Expr.app e202 e201)
private abbrev e2404 : Expr := (Expr.app e846 e944)
private abbrev e2405 : Expr := (Expr.app e2404 e7)
private abbrev e850 : Expr := (Expr.app e30 e201)
private abbrev e908 : Expr := (Expr.app e850 e201)
private abbrev e2406 : Expr := (Expr.app e2405 e908)
private abbrev e910 : Expr := (Expr.app e135 e201)
private abbrev e2407 : Expr := (Expr.app e2406 e910)
private abbrev e2408 : Expr := (Expr.app e975 e854)
private abbrev e2409 : Expr := (Expr.app e943 e2408)
private abbrev e2410 : Expr := (Expr.app e2409 e917)
private abbrev e12950 : Expr := (Expr.app e12937 e5)
private abbrev e1066 : Expr := (Expr.app e68 e949)
private abbrev e1069 : Expr := (Expr.app e1068 e5)
private abbrev e12951 : Expr := (Expr.app e4965 e1087)
private abbrev e12952 : Expr := (Expr.pi e12951 e2415)
private abbrev e12953 : Expr := (Expr.lam e1069 e12952)
private abbrev e12954 : Expr := (Expr.lam e1 e12953)
private abbrev e12955 : Expr := (Expr.app e1066 e12954)
private abbrev e12956 : Expr := (Expr.app e12955 e949)
private abbrev e12957 : Expr := (Expr.app e12956 e7)
private abbrev e12958 : Expr := (Expr.app e846 e12957)
private abbrev e12959 : Expr := (Expr.app e12958 e5)
private abbrev e990 : Expr := (Expr.app e135 e949)
private abbrev e12960 : Expr := (Expr.app e12956 e990)
private abbrev e12961 : Expr := (Expr.app e12959 e12960)
private abbrev e2426 : Expr := (Expr.app e145 e949)
private abbrev e12962 : Expr := (Expr.app e2426 e12954)
private abbrev e12963 : Expr := (Expr.app e12961 e12962)
private abbrev e2429 : Expr := (Expr.app e856 e1067)
private abbrev e2430 : Expr := (Expr.app e2429 e201)
private abbrev e2431 : Expr := (Expr.app e2430 e8)
private abbrev e2432 : Expr := (Expr.app e2431 e7)
private abbrev e12964 : Expr := (Expr.pi e12963 e2432)
private abbrev e12965 : Expr := (Expr.pi e12950 e12964)
private abbrev e12966 : Expr := (Expr.lam e2408 e12965)
private abbrev e12967 : Expr := (Expr.app e2410 e12966)
private abbrev e855 : Expr := (Expr.app e68 e854)
private abbrev e12968 : Expr := (Expr.app e855 e12538)
private abbrev e12969 : Expr := (Expr.app e12968 e854)
private abbrev e12970 : Expr := (Expr.app e12969 e917)
private abbrev e12971 : Expr := (Expr.app e846 e12938)
private abbrev e12972 : Expr := (Expr.app e12971 e5)
private abbrev e12973 : Expr := (Expr.app e12972 e12938)
private abbrev e12974 : Expr := (Expr.app e12973 e12940)
private abbrev e12975 : Expr := (Expr.app e943 e12960)
private abbrev e12976 : Expr := (Expr.app e12975 e12962)
private abbrev e2446 : Expr := (Expr.app e135 e1067)
private abbrev e2447 : Expr := (Expr.app e2430 e2446)
private abbrev e2448 : Expr := (Expr.app e2447 e5)
private abbrev e12977 : Expr := (Expr.lam e12960 e2448)
private abbrev e12978 : Expr := (Expr.app e12976 e12977)
private abbrev e12979 : Expr := (Expr.app e12978 e2451)
private abbrev e12980 : Expr := (Expr.app e12979 e7)
private abbrev e12981 : Expr := (Expr.app e1010 e12960)
private abbrev e12982 : Expr := (Expr.app e12981 e7)
private abbrev e12983 : Expr := (Expr.app e12982 e12962)
private abbrev e12984 : Expr := (Expr.app e1025 e12960)
private abbrev e12985 : Expr := (Expr.app e12984 e7)
private abbrev e12986 : Expr := (Expr.app e12985 e12962)
private abbrev e12987 : Expr := (Expr.app e12986 e5)
private abbrev e12988 : Expr := (Expr.app e12983 e12987)
private abbrev e12989 : Expr := (Expr.app e12980 e12988)
private abbrev e12990 : Expr := (Expr.lam e12974 e12989)
private abbrev e12991 : Expr := (Expr.lam e12970 e12990)
private abbrev e12992 : Expr := (Expr.app e12967 e12991)
private abbrev e12993 : Expr := (Expr.app e12992 e8)
private abbrev e2467 : Expr := (Expr.app e1010 e2408)
private abbrev e2468 : Expr := (Expr.app e2467 e8)
private abbrev e2469 : Expr := (Expr.app e2468 e917)
private abbrev e2470 : Expr := (Expr.app e1025 e2408)
private abbrev e2471 : Expr := (Expr.app e2470 e8)
private abbrev e2472 : Expr := (Expr.app e2471 e917)
private abbrev e2473 : Expr := (Expr.app e2472 e5)
private abbrev e2474 : Expr := (Expr.app e2469 e2473)
private abbrev e12994 : Expr := (Expr.app e12993 e2474)
private abbrev e12995 : Expr := (Expr.app e12994 e7)
private abbrev e12996 : Expr := (Expr.lam e2407 e12995)
private abbrev e12997 : Expr := (Expr.lam e12949 e12996)
private abbrev e12998 : Expr := (Expr.lam e2401 e12997)
private abbrev e12999 : Expr := (Expr.app e12947 e12998)
private abbrev e13000 : Expr := (Expr.app e12999 e97)
private abbrev e2483 : Expr := (Expr.app e2482 e161)
private abbrev e2484 : Expr := (Expr.app e2483 e5)
private abbrev e13001 : Expr := (Expr.app e13000 e2484)
private abbrev e13002 : Expr := (Expr.app e13001 e50)
private abbrev e13003 : Expr := (Expr.app e13002 e45)
private abbrev e13004 : Expr := (Expr.lam e2364 e13003)
private abbrev e13005 : Expr := (Expr.app e12925 e13004)
private abbrev e1175 : Expr := (Expr.app e68 e1067)
private abbrev e1176 : Expr := (Expr.app e33 e1087)
private abbrev e1177 : Expr := (Expr.app e1176 e5)
private abbrev e13006 : Expr := (Expr.app e4965 e1089)
private abbrev e13007 : Expr := (Expr.pi e13006 e2495)
private abbrev e13008 : Expr := (Expr.lam e1177 e13007)
private abbrev e13009 : Expr := (Expr.lam e1 e13008)
private abbrev e13010 : Expr := (Expr.app e1175 e13009)
private abbrev e13011 : Expr := (Expr.app e13010 e7)
private abbrev e13012 : Expr := (Expr.app e13011 e5)
private abbrev e2502 : Expr := (Expr.app e1176 e8)
private abbrev e2503 : Expr := (Expr.app e846 e2502)
private abbrev e2504 : Expr := (Expr.app e2503 e7)
private abbrev e2505 : Expr := (Expr.app e30 e1087)
private abbrev e2506 : Expr := (Expr.app e2505 e247)
private abbrev e2507 : Expr := (Expr.app e2504 e2506)
private abbrev e1103 : Expr := (Expr.app e179 e1087)
private abbrev e2508 : Expr := (Expr.app e1103 e147)
private abbrev e2509 : Expr := (Expr.app e2508 e97)
private abbrev e2510 : Expr := (Expr.app e2507 e2509)
private abbrev e1143 : Expr := (Expr.app e68 e1089)
private abbrev e1145 : Expr := (Expr.app e33 e1144)
private abbrev e1146 : Expr := (Expr.app e1145 e5)
private abbrev e13013 : Expr := (Expr.app e4965 e2513)
private abbrev e13014 : Expr := (Expr.pi e13013 e2517)
private abbrev e13015 : Expr := (Expr.lam e1146 e13014)
private abbrev e13016 : Expr := (Expr.lam e1 e13015)
private abbrev e13017 : Expr := (Expr.app e1143 e13016)
private abbrev e13018 : Expr := (Expr.app e13017 e45)
private abbrev e13019 : Expr := (Expr.app e13018 e8)
private abbrev e13020 : Expr := (Expr.app e846 e13019)
private abbrev e13021 : Expr := (Expr.app e13020 e7)
private abbrev e13022 : Expr := (Expr.app e13017 e1101)
private abbrev e1156 : Expr := (Expr.app e179 e1089)
private abbrev e2527 : Expr := (Expr.app e1156 e159)
private abbrev e2528 : Expr := (Expr.app e2527 e147)
private abbrev e13023 : Expr := (Expr.app e13022 e2528)
private abbrev e13024 : Expr := (Expr.app e13021 e13023)
private abbrev e1161 : Expr := (Expr.app e199 e1089)
private abbrev e13025 : Expr := (Expr.app e1161 e13016)
private abbrev e13026 : Expr := (Expr.app e13025 e159)
private abbrev e13027 : Expr := (Expr.app e13026 e147)
private abbrev e13028 : Expr := (Expr.app e13027 e97)
private abbrev e13029 : Expr := (Expr.app e13028 e69)
private abbrev e13030 : Expr := (Expr.app e13024 e13029)
private abbrev e13031 : Expr := (Expr.pi e13030 e2540)
private abbrev e13032 : Expr := (Expr.pi e2510 e13031)
private abbrev e13033 : Expr := (Expr.pi e13012 e13032)
private abbrev e13034 : Expr := (Expr.pi e951 e13033)
private abbrev e13035 : Expr := (Expr.lam e1 e13034)
private abbrev e13036 : Expr := (Expr.app e1065 e13035)
private abbrev e2547 : Expr := (Expr.app e857 e51)
private abbrev e13037 : Expr := (Expr.app e12955 e1125)
private abbrev e13038 : Expr := (Expr.app e13037 e5)
private abbrev e2550 : Expr := (Expr.app e1068 e1128)
private abbrev e2551 : Expr := (Expr.app e846 e2550)
private abbrev e2552 : Expr := (Expr.app e2551 e7)
private abbrev e1080 : Expr := (Expr.app e30 e1067)
private abbrev e2553 : Expr := (Expr.app e1080 e1128)
private abbrev e2554 : Expr := (Expr.app e2552 e2553)
private abbrev e1083 : Expr := (Expr.app e179 e1067)
private abbrev e2555 : Expr := (Expr.app e1083 e97)
private abbrev e2556 : Expr := (Expr.app e2555 e69)
private abbrev e2557 : Expr := (Expr.app e2554 e2556)
private abbrev e2558 : Expr := (Expr.app e1176 e247)
private abbrev e2559 : Expr := (Expr.app e943 e2558)
private abbrev e2560 : Expr := (Expr.app e2559 e2509)
private abbrev e13039 : Expr := (Expr.app e13022 e5)
private abbrev e2562 : Expr := (Expr.app e68 e1144)
private abbrev e2563 : Expr := (Expr.app e33 e2513)
private abbrev e2564 : Expr := (Expr.app e2563 e5)
private abbrev e13040 : Expr := (Expr.app e4965 e2511)
private abbrev e13041 : Expr := (Expr.pi e13040 e2570)
private abbrev e13042 : Expr := (Expr.lam e2564 e13041)
private abbrev e13043 : Expr := (Expr.lam e1 e13042)
private abbrev e13044 : Expr := (Expr.app e2562 e13043)
private abbrev e13045 : Expr := (Expr.app e13044 e237)
private abbrev e13046 : Expr := (Expr.app e13045 e7)
private abbrev e13047 : Expr := (Expr.app e846 e13046)
private abbrev e13048 : Expr := (Expr.app e13047 e5)
private abbrev e1191 : Expr := (Expr.app e179 e1144)
private abbrev e2579 : Expr := (Expr.app e1191 e161)
private abbrev e2580 : Expr := (Expr.app e2579 e159)
private abbrev e13049 : Expr := (Expr.app e13045 e2580)
private abbrev e13050 : Expr := (Expr.app e13048 e13049)
private abbrev e2583 : Expr := (Expr.app e199 e1144)
private abbrev e13051 : Expr := (Expr.app e2583 e13043)
private abbrev e13052 : Expr := (Expr.app e13051 e161)
private abbrev e13053 : Expr := (Expr.app e13052 e159)
private abbrev e13054 : Expr := (Expr.app e13053 e147)
private abbrev e13055 : Expr := (Expr.app e13054 e97)
private abbrev e13056 : Expr := (Expr.app e13050 e13055)
private abbrev e13057 : Expr := (Expr.pi e13056 e2593)
private abbrev e13058 : Expr := (Expr.pi e13039 e13057)
private abbrev e13059 : Expr := (Expr.lam e2558 e13058)
private abbrev e13060 : Expr := (Expr.app e2560 e13059)
private abbrev e1088 : Expr := (Expr.app e68 e1087)
private abbrev e1090 : Expr := (Expr.app e33 e1089)
private abbrev e1091 : Expr := (Expr.app e1090 e5)
private abbrev e13061 : Expr := (Expr.app e4965 e1144)
private abbrev e13062 : Expr := (Expr.pi e13061 e2601)
private abbrev e13063 : Expr := (Expr.lam e1091 e13062)
private abbrev e13064 : Expr := (Expr.lam e1 e13063)
private abbrev e13065 : Expr := (Expr.app e1088 e13064)
private abbrev e13066 : Expr := (Expr.app e13065 e247)
private abbrev e13067 : Expr := (Expr.app e13066 e2509)
private abbrev e13068 : Expr := (Expr.app e846 e13023)
private abbrev e13069 : Expr := (Expr.app e13068 e5)
private abbrev e13070 : Expr := (Expr.app e13069 e13023)
private abbrev e13071 : Expr := (Expr.app e13070 e13029)
private abbrev e13072 : Expr := (Expr.app e943 e13049)
private abbrev e13073 : Expr := (Expr.app e13072 e13055)
private abbrev e2614 : Expr := (Expr.app e179 e2513)
private abbrev e2615 : Expr := (Expr.app e2614 e180)
private abbrev e2616 : Expr := (Expr.app e2615 e161)
private abbrev e2617 : Expr := (Expr.app e2591 e2616)
private abbrev e2618 : Expr := (Expr.app e2617 e5)
private abbrev e13074 : Expr := (Expr.lam e13049 e2618)
private abbrev e13075 : Expr := (Expr.app e13073 e13074)
private abbrev e13076 : Expr := (Expr.app e13075 e2625)
private abbrev e13077 : Expr := (Expr.app e13076 e7)
private abbrev e13078 : Expr := (Expr.app e1010 e13049)
private abbrev e13079 : Expr := (Expr.app e13078 e7)
private abbrev e13080 : Expr := (Expr.app e13079 e13055)
private abbrev e13081 : Expr := (Expr.app e1025 e13049)
private abbrev e13082 : Expr := (Expr.app e13081 e7)
private abbrev e13083 : Expr := (Expr.app e13082 e13055)
private abbrev e13084 : Expr := (Expr.app e13083 e5)
private abbrev e13085 : Expr := (Expr.app e13080 e13084)
private abbrev e13086 : Expr := (Expr.app e13077 e13085)
private abbrev e13087 : Expr := (Expr.lam e13071 e13086)
private abbrev e13088 : Expr := (Expr.lam e13067 e13087)
private abbrev e13089 : Expr := (Expr.app e13060 e13088)
private abbrev e13090 : Expr := (Expr.app e13089 e8)
private abbrev e2641 : Expr := (Expr.app e1010 e2558)
private abbrev e2642 : Expr := (Expr.app e2641 e8)
private abbrev e2643 : Expr := (Expr.app e2642 e2509)
private abbrev e2644 : Expr := (Expr.app e1025 e2558)
private abbrev e2645 : Expr := (Expr.app e2644 e8)
private abbrev e2646 : Expr := (Expr.app e2645 e2509)
private abbrev e2647 : Expr := (Expr.app e2646 e5)
private abbrev e2648 : Expr := (Expr.app e2643 e2647)
private abbrev e13091 : Expr := (Expr.app e13090 e2648)
private abbrev e13092 : Expr := (Expr.app e13091 e7)
private abbrev e13093 : Expr := (Expr.lam e2557 e13092)
private abbrev e13094 : Expr := (Expr.lam e13038 e13093)
private abbrev e13095 : Expr := (Expr.lam e2547 e13094)
private abbrev e13096 : Expr := (Expr.app e13036 e13095)
private abbrev e13097 : Expr := (Expr.app e13096 e180)
private abbrev e13098 : Expr := (Expr.app e13097 e2658)
private abbrev e13099 : Expr := (Expr.app e13098 e159)
private abbrev e13100 : Expr := (Expr.app e13099 e147)
private abbrev e13101 : Expr := (Expr.lam e2491 e13100)
private abbrev e13102 : Expr := (Expr.lam e12534 e13101)
private abbrev e13103 : Expr := (Expr.lam e12532 e13102)
private abbrev e13104 : Expr := (Expr.lam e2263 e13103)
private abbrev e13105 : Expr := (Expr.lam e1 e13104)
private abbrev e13106 : Expr := (Expr.app e13005 e13105)
private abbrev e13107 : Expr := (Expr.app e13106 e2668)
private abbrev e2670 : Expr := (Expr.app e820 e69)
private abbrev e2671 : Expr := (Expr.app e1259 e2670)
private abbrev e2672 : Expr := (Expr.app e2671 e45)
private abbrev e13108 : Expr := (Expr.app e13107 e2672)
private abbrev e13109 : Expr := (Expr.app e160 e12901)
private abbrev e13110 : Expr := (Expr.app e13109 e69)
private abbrev e13111 : Expr := (Expr.app e13110 e45)
private abbrev e13112 : Expr := (Expr.app e1259 e13111)
private abbrev e13113 : Expr := (Expr.app e13112 e8)
private abbrev e13114 : Expr := (Expr.app e13108 e13113)
private abbrev e13115 : Expr := (Expr.lam e12549 e13114)
private abbrev e13116 : Expr := (Expr.lam e12525 e13115)
private abbrev e13117 : Expr := (Expr.lam e12518 e13116)
private abbrev e13118 : Expr := (Expr.lam e2237 e13117)
private abbrev e13119 : Expr := (Expr.lam e12511 e13118)
private abbrev e13120 : Expr := (Expr.lam e1 e13119)
private abbrev e13121 : Expr := (Expr.lam e12510 e13120)
private abbrev e13122 : Expr := (Expr.lam e12499 e13121)
private abbrev e13123 : Expr := (Expr.lam e1 e13122)
private abbrev e2317 : Expr := (Expr.app e202 e180)
private abbrev e2321 : Expr := (Expr.pi e2317 e2320)
private abbrev e2322 : Expr := (Expr.lam e163 e2321)
private abbrev e2323 : Expr := (Expr.lam e1 e2322)
private abbrev e2324 : Expr := (Expr.app e2316 e2323)
private abbrev e2333 : Expr := (Expr.app e1176 e1067)
private abbrev e2337 : Expr := (Expr.pi e2333 e2336)
private abbrev e2338 : Expr := (Expr.lam e951 e2337)
private abbrev e2339 : Expr := (Expr.lam e1 e2338)
private abbrev e2340 : Expr := (Expr.app e948 e2339)
private abbrev e2341 : Expr := (Expr.app e2340 e180)
private abbrev e2342 : Expr := (Expr.app e2341 e159)
private abbrev e2343 : Expr := (Expr.app e846 e2342)
private abbrev e2344 : Expr := (Expr.app e2343 e147)
private abbrev e2345 : Expr := (Expr.app e2340 e50)
private abbrev e2346 : Expr := (Expr.app e2345 e45)
private abbrev e2347 : Expr := (Expr.app e2344 e2346)
private abbrev e2348 : Expr := (Expr.app e2347 e8)
private abbrev e2353 : Expr := (Expr.pi e2348 e2352)
private abbrev e2354 : Expr := (Expr.pi e2332 e2353)
private abbrev e2355 : Expr := (Expr.pi e2325 e2354)
private abbrev e2356 : Expr := (Expr.lam e2273 e2355)
private abbrev e2357 : Expr := (Expr.lam e2263 e2356)
private abbrev e2358 : Expr := (Expr.lam e1 e2357)
private abbrev e2359 : Expr := (Expr.app e2324 e2358)
private abbrev e2360 : Expr := (Expr.app e2359 e69)
private abbrev e2361 : Expr := (Expr.app e2360 e45)
private abbrev e2362 : Expr := (Expr.app e2361 e8)
private abbrev e2366 : Expr := (Expr.app e950 e856)
private abbrev e2370 : Expr := (Expr.pi e2366 e2369)
private abbrev e2371 : Expr := (Expr.lam e976 e2370)
private abbrev e2372 : Expr := (Expr.lam e1 e2371)
private abbrev e2373 : Expr := (Expr.app e974 e2372)
private abbrev e2374 : Expr := (Expr.app e2373 e7)
private abbrev e2375 : Expr := (Expr.app e2374 e5)
private abbrev e2382 : Expr := (Expr.app e2340 e45)
private abbrev e2383 : Expr := (Expr.app e2382 e8)
private abbrev e2384 : Expr := (Expr.app e846 e2383)
private abbrev e2385 : Expr := (Expr.app e2384 e7)
private abbrev e2386 : Expr := (Expr.app e2340 e856)
private abbrev e2387 : Expr := (Expr.app e2386 e961)
private abbrev e2388 : Expr := (Expr.app e2385 e2387)
private abbrev e2389 : Expr := (Expr.app e964 e2339)
private abbrev e2390 : Expr := (Expr.app e2388 e2389)
private abbrev e2395 : Expr := (Expr.pi e2390 e2394)
private abbrev e2396 : Expr := (Expr.pi e2381 e2395)
private abbrev e2397 : Expr := (Expr.pi e2375 e2396)
private abbrev e2398 : Expr := (Expr.pi e831 e2397)
private abbrev e2399 : Expr := (Expr.lam e1 e2398)
private abbrev e2400 : Expr := (Expr.app e2365 e2399)
private abbrev e2402 : Expr := (Expr.app e2271 e180)
private abbrev e2403 : Expr := (Expr.app e2402 e5)
private abbrev e2411 : Expr := (Expr.app e2386 e5)
private abbrev e2412 : Expr := (Expr.app e1090 e1087)
private abbrev e2416 : Expr := (Expr.pi e2412 e2415)
private abbrev e2417 : Expr := (Expr.lam e1069 e2416)
private abbrev e2418 : Expr := (Expr.lam e1 e2417)
private abbrev e2419 : Expr := (Expr.app e1066 e2418)
private abbrev e2420 : Expr := (Expr.app e2419 e949)
private abbrev e2421 : Expr := (Expr.app e2420 e7)
private abbrev e2422 : Expr := (Expr.app e846 e2421)
private abbrev e2423 : Expr := (Expr.app e2422 e5)
private abbrev e2424 : Expr := (Expr.app e2420 e990)
private abbrev e2425 : Expr := (Expr.app e2423 e2424)
private abbrev e2427 : Expr := (Expr.app e2426 e2418)
private abbrev e2428 : Expr := (Expr.app e2425 e2427)
private abbrev e2433 : Expr := (Expr.pi e2428 e2432)
private abbrev e2434 : Expr := (Expr.pi e2411 e2433)
private abbrev e2435 : Expr := (Expr.lam e2408 e2434)
private abbrev e2436 : Expr := (Expr.app e2410 e2435)
private abbrev e2437 : Expr := (Expr.app e855 e2292)
private abbrev e2438 : Expr := (Expr.app e2437 e854)
private abbrev e2439 : Expr := (Expr.app e2438 e917)
private abbrev e2440 : Expr := (Expr.app e846 e2387)
private abbrev e2441 : Expr := (Expr.app e2440 e5)
private abbrev e2442 : Expr := (Expr.app e2441 e2387)
private abbrev e2443 : Expr := (Expr.app e2442 e2389)
private abbrev e2444 : Expr := (Expr.app e943 e2424)
private abbrev e2445 : Expr := (Expr.app e2444 e2427)
private abbrev e2449 : Expr := (Expr.lam e2424 e2448)
private abbrev e2450 : Expr := (Expr.app e2445 e2449)
private abbrev e2452 : Expr := (Expr.app e2450 e2451)
private abbrev e2453 : Expr := (Expr.app e2452 e7)
private abbrev e2454 : Expr := (Expr.app e1010 e2424)
private abbrev e2455 : Expr := (Expr.app e2454 e7)
private abbrev e2456 : Expr := (Expr.app e2455 e2427)
private abbrev e2457 : Expr := (Expr.app e1025 e2424)
private abbrev e2458 : Expr := (Expr.app e2457 e7)
private abbrev e2459 : Expr := (Expr.app e2458 e2427)
private abbrev e2460 : Expr := (Expr.app e2459 e5)
private abbrev e2461 : Expr := (Expr.app e2456 e2460)
private abbrev e2462 : Expr := (Expr.app e2453 e2461)
private abbrev e2463 : Expr := (Expr.lam e2443 e2462)
private abbrev e2464 : Expr := (Expr.lam e2439 e2463)
private abbrev e2465 : Expr := (Expr.app e2436 e2464)
private abbrev e2466 : Expr := (Expr.app e2465 e8)
private abbrev e2475 : Expr := (Expr.app e2466 e2474)
private abbrev e2476 : Expr := (Expr.app e2475 e7)
private abbrev e2477 : Expr := (Expr.lam e2407 e2476)
private abbrev e2478 : Expr := (Expr.lam e2403 e2477)
private abbrev e2479 : Expr := (Expr.lam e2401 e2478)
private abbrev e2480 : Expr := (Expr.app e2400 e2479)
private abbrev e2481 : Expr := (Expr.app e2480 e97)
private abbrev e2485 : Expr := (Expr.app e2481 e2484)
private abbrev e2486 : Expr := (Expr.app e2485 e50)
private abbrev e2487 : Expr := (Expr.app e2486 e45)
private abbrev e2488 : Expr := (Expr.lam e2364 e2487)
private abbrev e2489 : Expr := (Expr.app e2362 e2488)
private abbrev e2492 : Expr := (Expr.app e1145 e1089)
private abbrev e2496 : Expr := (Expr.pi e2492 e2495)
private abbrev e2497 : Expr := (Expr.lam e1177 e2496)
private abbrev e2498 : Expr := (Expr.lam e1 e2497)
private abbrev e2499 : Expr := (Expr.app e1175 e2498)
private abbrev e2500 : Expr := (Expr.app e2499 e7)
private abbrev e2501 : Expr := (Expr.app e2500 e5)
private abbrev e2512 : Expr := (Expr.app e33 e2511)
private abbrev e2514 : Expr := (Expr.app e2512 e2513)
private abbrev e2518 : Expr := (Expr.pi e2514 e2517)
private abbrev e2519 : Expr := (Expr.lam e1146 e2518)
private abbrev e2520 : Expr := (Expr.lam e1 e2519)
private abbrev e2521 : Expr := (Expr.app e1143 e2520)
private abbrev e2522 : Expr := (Expr.app e2521 e45)
private abbrev e2523 : Expr := (Expr.app e2522 e8)
private abbrev e2524 : Expr := (Expr.app e846 e2523)
private abbrev e2525 : Expr := (Expr.app e2524 e7)
private abbrev e2526 : Expr := (Expr.app e2521 e1101)
private abbrev e2529 : Expr := (Expr.app e2526 e2528)
private abbrev e2530 : Expr := (Expr.app e2525 e2529)
private abbrev e2531 : Expr := (Expr.app e1161 e2520)
private abbrev e2532 : Expr := (Expr.app e2531 e159)
private abbrev e2533 : Expr := (Expr.app e2532 e147)
private abbrev e2534 : Expr := (Expr.app e2533 e97)
private abbrev e2535 : Expr := (Expr.app e2534 e69)
private abbrev e2536 : Expr := (Expr.app e2530 e2535)
private abbrev e2541 : Expr := (Expr.pi e2536 e2540)
private abbrev e2542 : Expr := (Expr.pi e2510 e2541)
private abbrev e2543 : Expr := (Expr.pi e2501 e2542)
private abbrev e2544 : Expr := (Expr.pi e951 e2543)
private abbrev e2545 : Expr := (Expr.lam e1 e2544)
private abbrev e2546 : Expr := (Expr.app e1065 e2545)
private abbrev e2548 : Expr := (Expr.app e2419 e1125)
private abbrev e2549 : Expr := (Expr.app e2548 e5)
private abbrev e2561 : Expr := (Expr.app e2526 e5)
private abbrev e2565 : Expr := (Expr.bvar 21)
private abbrev e2566 : Expr := (Expr.app e33 e2565)
private abbrev e2567 : Expr := (Expr.app e2566 e2511)
private abbrev e2571 : Expr := (Expr.pi e2567 e2570)
private abbrev e2572 : Expr := (Expr.lam e2564 e2571)
private abbrev e2573 : Expr := (Expr.lam e1 e2572)
private abbrev e2574 : Expr := (Expr.app e2562 e2573)
private abbrev e2575 : Expr := (Expr.app e2574 e237)
private abbrev e2576 : Expr := (Expr.app e2575 e7)
private abbrev e2577 : Expr := (Expr.app e846 e2576)
private abbrev e2578 : Expr := (Expr.app e2577 e5)
private abbrev e2581 : Expr := (Expr.app e2575 e2580)
private abbrev e2582 : Expr := (Expr.app e2578 e2581)
private abbrev e2584 : Expr := (Expr.app e2583 e2573)
private abbrev e2585 : Expr := (Expr.app e2584 e161)
private abbrev e2586 : Expr := (Expr.app e2585 e159)
private abbrev e2587 : Expr := (Expr.app e2586 e147)
private abbrev e2588 : Expr := (Expr.app e2587 e97)
private abbrev e2589 : Expr := (Expr.app e2582 e2588)
private abbrev e2594 : Expr := (Expr.pi e2589 e2593)
private abbrev e2595 : Expr := (Expr.pi e2561 e2594)
private abbrev e2596 : Expr := (Expr.lam e2558 e2595)
private abbrev e2597 : Expr := (Expr.app e2560 e2596)
private abbrev e2598 : Expr := (Expr.app e2563 e1144)
private abbrev e2602 : Expr := (Expr.pi e2598 e2601)
private abbrev e2603 : Expr := (Expr.lam e1091 e2602)
private abbrev e2604 : Expr := (Expr.lam e1 e2603)
private abbrev e2605 : Expr := (Expr.app e1088 e2604)
private abbrev e2606 : Expr := (Expr.app e2605 e247)
private abbrev e2607 : Expr := (Expr.app e2606 e2509)
private abbrev e2608 : Expr := (Expr.app e846 e2529)
private abbrev e2609 : Expr := (Expr.app e2608 e5)
private abbrev e2610 : Expr := (Expr.app e2609 e2529)
private abbrev e2611 : Expr := (Expr.app e2610 e2535)
private abbrev e2612 : Expr := (Expr.app e943 e2581)
private abbrev e2613 : Expr := (Expr.app e2612 e2588)
private abbrev e2619 : Expr := (Expr.lam e2581 e2618)
private abbrev e2620 : Expr := (Expr.app e2613 e2619)
private abbrev e2626 : Expr := (Expr.app e2620 e2625)
private abbrev e2627 : Expr := (Expr.app e2626 e7)
private abbrev e2628 : Expr := (Expr.app e1010 e2581)
private abbrev e2629 : Expr := (Expr.app e2628 e7)
private abbrev e2630 : Expr := (Expr.app e2629 e2588)
private abbrev e2631 : Expr := (Expr.app e1025 e2581)
private abbrev e2632 : Expr := (Expr.app e2631 e7)
private abbrev e2633 : Expr := (Expr.app e2632 e2588)
private abbrev e2634 : Expr := (Expr.app e2633 e5)
private abbrev e2635 : Expr := (Expr.app e2630 e2634)
private abbrev e2636 : Expr := (Expr.app e2627 e2635)
private abbrev e2637 : Expr := (Expr.lam e2611 e2636)
private abbrev e2638 : Expr := (Expr.lam e2607 e2637)
private abbrev e2639 : Expr := (Expr.app e2597 e2638)
private abbrev e2640 : Expr := (Expr.app e2639 e8)
private abbrev e2649 : Expr := (Expr.app e2640 e2648)
private abbrev e2650 : Expr := (Expr.app e2649 e7)
private abbrev e2651 : Expr := (Expr.lam e2557 e2650)
private abbrev e2652 : Expr := (Expr.lam e2549 e2651)
private abbrev e2653 : Expr := (Expr.lam e2547 e2652)
private abbrev e2654 : Expr := (Expr.app e2546 e2653)
private abbrev e2655 : Expr := (Expr.app e2654 e180)
private abbrev e2659 : Expr := (Expr.app e2655 e2658)
private abbrev e2660 : Expr := (Expr.app e2659 e159)
private abbrev e2661 : Expr := (Expr.app e2660 e147)
private abbrev e2662 : Expr := (Expr.lam e2491 e2661)
private abbrev e2663 : Expr := (Expr.lam e2278 e2662)
private abbrev e2664 : Expr := (Expr.lam e2273 e2663)
private abbrev e2665 : Expr := (Expr.lam e2263 e2664)
private abbrev e2666 : Expr := (Expr.lam e1 e2665)
private abbrev e2667 : Expr := (Expr.app e2489 e2666)
private abbrev e2669 : Expr := (Expr.app e2667 e2668)
private abbrev e2673 : Expr := (Expr.app e2669 e2672)
private abbrev e2674 : Expr := (Expr.app e160 e2323)
private abbrev e2675 : Expr := (Expr.app e2674 e69)
private abbrev e2676 : Expr := (Expr.app e2675 e45)
private abbrev e2677 : Expr := (Expr.app e1259 e2676)
private abbrev e2678 : Expr := (Expr.app e2677 e8)
private abbrev e2679 : Expr := (Expr.app e2673 e2678)
private abbrev e2680 : Expr := (Expr.lam e2303 e2679)
private abbrev e2681 : Expr := (Expr.lam e2261 e2680)
private abbrev e2682 : Expr := (Expr.lam e2247 e2681)
private abbrev e2683 : Expr := (Expr.lam e2237 e2682)
private abbrev e2684 : Expr := (Expr.lam e2236 e2683)
private abbrev e2685 : Expr := (Expr.lam e1 e2684)
private abbrev e2686 : Expr := (Expr.lam e2235 e2685)
private abbrev e2687 : Expr := (Expr.lam e2222 e2686)
private abbrev e2688 : Expr := (Expr.lam e1 e2687)
private abbrev e2689 : Expr := (Expr.lam e1 e2688)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c6 : G.1.constType 65 0 e29 0
  c7 : G.1.constType 2 0 e36 0
  c9 : G.1.constType 959 0 e67 0
  c12 : G.1.constType 66 0 e134 0
  c13 : G.1.constType 960 0 e144 0
  c14 : G.1.constType 67 0 e178 0
  c15 : G.1.constType 961 0 e198 0
  c43 : G.1.constType 170 1 e575 0
  c58 : G.1.constType 965 0 e817 0
  c59 : G.1.constType 173 1 e845 0
  c60 : G.1.constType 957 2 e897 0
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

private theorem h468 (s : Reads G) : Core.Check G.1 G.2 e68 e67 :=
  baseFull (.check_const 959 0 0 [] e67 e67 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h750 (s : Reads G) : Core.Check G.1 G.2 e135 e134 :=
  baseFull (.check_const 66 0 0 [] e134 e134 rfl s.c12 (by lv) ⟨by decide, by decide⟩)

private theorem h818 (s : Reads G) : Core.Check G.1 G.2 e30 e29 :=
  baseFull (.check_const 65 0 0 [] e29 e29 rfl s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h842 (s : Reads G) : Core.Check G.1 G.2 e179 e178 :=
  baseFull (.check_const 67 0 0 [] e178 e178 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h4704 (s : Reads G) : Core.Check G.1 G.2 e145 e144 :=
  baseFull (.check_const 960 0 0 [] e144 e144 rfl s.c13 (by lv) ⟨by decide, by decide⟩)

private theorem h4842 (s : Reads G) : Core.Check G.1 G.2 e199 e198 :=
  baseFull (.check_const 961 0 0 [] e198 e198 rfl s.c15 (by lv) ⟨by decide, by decide⟩)

private theorem h6363 (s : Reads G) : Core.Check G.1 G.2 e818 e817 :=
  baseFull (.check_const 965 0 0 [] e817 e817 rfl s.c58 (by lv) ⟨by decide, by decide⟩)

private theorem h6492 (s : Reads G) : Core.Check G.1 G.2 e7638 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6543 (s : Reads G) : Core.Check G.1 G.2 e846 e7671 :=
  baseFull (.check_const 173 1 0 [Level.zero] e845 e7671 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6691 (s : Reads G) : Core.Check G.1 G.2 e898 e7725 :=
  baseFull (.check_const 957 2 0 [Level.zero,(Level.succ Level.zero)] e897 e7725 rfl s.c60 (by lv) ⟨by decide, by decide⟩)

private theorem h6705 (s : Reads G) : Core.Check G.1 G.2 e899 e7731 :=
  baseFull (.check_app e898 e1 e7725 e0 e7724 e0 e7731 (h6691 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6891 (s : Reads G) : Core.Check G.1 G.2 e943 e7805 :=
  baseFull (.check_const 957 2 0 [Level.zero,Level.zero] e897 e7805 rfl s.c60 (by lv) ⟨by decide, by decide⟩)

private theorem h7129 (s : Reads G) : Core.Check G.1 G.2 e1010 e7898 :=
  baseFull (.check_const 964 1 0 [Level.zero] e1009 e7898 rfl s.c62 (by lv) ⟨by decide, by decide⟩)

private theorem h7175 (s : Reads G) : Core.Check G.1 G.2 e1025 e7921 :=
  baseFull (.check_const 967 1 0 [Level.zero] e1024 e7921 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h7480 (s : Reads G) : Core.Check G.1 G.2 e1051 e8022 :=
  baseFull (.check_const 964 1 0 [(Level.succ Level.zero)] e1009 e8022 rfl s.c62 (by lv) ⟨by decide, by decide⟩)

private theorem h7492 (s : Reads G) : Core.Check G.1 G.2 e1052 e8026 :=
  baseFull (.check_app e1051 e1 e8022 e0 e8021 e0 e8026 (h7480 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8021 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7787 (s : Reads G) : Core.Check G.1 G.2 e8049 e1 :=
  baseFull (.check_fvar 8 e1 ⟨by decide, by decide⟩)

private theorem h9461 (s : Reads G) : Core.Check G.1 G.2 e1249 e8810 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9467 (s : Reads G) : Core.Check G.1 G.2 e1250 e8811 :=
  baseFull (.check_app e1249 e1 e8810 e0 e8809 e0 e8811 (h9461 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9480 (s : Reads G) : Core.Check G.1 G.2 e1259 e8817 :=
  baseFull (.check_const 174 1 0 [Level.zero] e1258 e8817 rfl s.c65 (by lv) ⟨by decide, by decide⟩)

private theorem h9990 (s : Reads G) : Core.Check G.1 G.2 e8886 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h18410 (s : Reads G) : Core.Check G.1 G.2 e12067 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h18412 (s : Reads G) : Core.Check G.1 G.2 e12068 e1 :=
  baseFull (.check_app e37 e12067 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20643 (s : Reads G) : Core.Check G.1 G.2 e12559 e28 :=
  baseFull (.check_app e33 e4972 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20644 (s : Reads G) : Core.Check G.1 G.2 e12629 e9 :=
  baseFull (.check_app e12559 e5965 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20646 (s : Reads G) : Core.Check G.1 G.2 e12630 e0 :=
  baseFull (.check_pi e12629 e9 e9 e9 e0 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) (h20644 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20647 (s : Reads G) : Core.Check G.1 G.2 e12631 e0 :=
  baseFull (.check_pi e4973 e12630 e12630 e9 e0 3 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10732] rfl e12630 0 (by decide)) (h61 s) (.inl rfl) (h20646 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20648 (s : Reads G) : Core.Check G.1 G.2 e12563 e0 :=
  baseFull (.check_pi e1 e12562 e12631 e0 e0 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e12562 0 (by decide)) (h1 s) (.inl rfl) (h20647 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20791 (s : Reads G) : Core.Check G.1 G.2 e12674 e9 :=
  baseFull (.check_app e12559 e6751 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20809 (s : Reads G) : Core.Check G.1 G.2 e12564 e12686 :=
  baseFull (.check_app e68 e4972 e67 e1 e66 e1 e12686 (h468 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e66 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20830 (s : Reads G) : Core.Check G.1 G.2 e12633 e12563 :=
  baseFull (.check_fvar 2 e12563 ⟨by decide, by decide⟩)

private theorem h20833 (s : Reads G) : Core.Check G.1 G.2 e12687 e12698 :=
  baseFull (.check_app e12633 e6751 e12563 e1 e12562 e1 e12698 (h20830 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e12562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20834 (s : Reads G) : Core.Check G.1 G.2 e12694 e4973 :=
  baseFull (.check_fvar 5 e4973 ⟨by decide, by decide⟩)

private theorem h20836 (s : Reads G) : Core.Check G.1 G.2 e12695 e12697 :=
  baseFull (.check_app e12687 e12694 e12698 e4973 e12697 e4973 e12697 (h20833 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e12697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20837 (s : Reads G) : Core.Check G.1 G.2 e12681 e12674 :=
  baseFull (.check_fvar 4 e12674 ⟨by decide, by decide⟩)

private theorem h20839 (s : Reads G) : Core.Check G.1 G.2 e12696 e9 :=
  baseFull (.check_app e12695 e12681 e12697 e12674 e9 e12674 e9 (h20836 s) (.inl rfl) (h20837 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12681] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20840 (s : Reads G) : Core.Check G.1 G.2 e12693 e9 :=
  baseFull (.check_pi e4973 e12692 e12696 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12694] rfl e12692 0 (by decide)) (h61 s) (.inl rfl) (h20839 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20842 (s : Reads G) : Core.Check G.1 G.2 e12691 e12697 :=
  baseFull (.check_lam e12674 e12690 e12693 e9 e9 e9 4 Level.zero (by decide) (by exact plugCorrect [e12681] rfl e12690 0 (by decide)) (h20791 s) (.inl rfl) (h20840 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20846 (s : Reads G) : Core.Check G.1 G.2 e12639 e12700 :=
  baseFull (.check_lam e1 e12638 e12691 e12697 e12699 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e12638 0 (by decide)) (h1 s) (.inl rfl) (h20842 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20853 (s : Reads G) : Core.Red G.1 G.2 e12559 e12703 :=
  baseFull (.red_app e33 e5094 e4972 (h368 s) ⟨by decide, by decide⟩)

private theorem h20854 (s : Reads G) : Core.Red G.1 G.2 e12629 e12704 :=
  baseFull (.red_app e12559 e12703 e5965 (h20853 s) ⟨by decide, by decide⟩)

private theorem h20855 (s : Reads G) : Core.Red G.1 G.2 e12703 e12705 :=
  baseFull (.red_app e5094 e5099 e4972 (h379 s) ⟨by decide, by decide⟩)

private theorem h20856 (s : Reads G) : Core.Red G.1 G.2 e12704 e12706 :=
  baseFull (.red_app e12703 e12705 e5965 (h20855 s) ⟨by decide, by decide⟩)

private theorem h20857 (s : Reads G) : Core.Red G.1 G.2 e12705 e12593 :=
  baseFull (.red_app e5099 e30 e4972 (h389 s) ⟨by decide, by decide⟩)

private theorem h20858 (s : Reads G) : Core.Red G.1 G.2 e12706 e12701 :=
  baseFull (.red_app e12705 e12593 e5965 (h20857 s) ⟨by decide, by decide⟩)

private theorem h20862 (s : Reads G) : Core.DefEq G.1 G.2 e12706 e12701 true :=
  baseFull (.defeq_red e12706 e12701 e12701 true true false (h20858 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e5965]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20863 (s : Reads G) : Core.DefEq G.1 G.2 e12704 e12701 true :=
  baseFull (.defeq_red e12704 e12706 e12701 true true true (h20856 s) (fun _ => h20862 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20864 (s : Reads G) : Core.DefEq G.1 G.2 e12629 e12701 true :=
  baseFull (.defeq_red e12629 e12704 e12701 true true true (h20854 s) (fun _ => h20863 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20865 (s : Reads G) : Core.DefEq G.1 G.2 e12630 e12702 true :=
  baseFull (.defeq_pi e12629 e12701 e9 e9 e9 e9 3 true true (fun _ => h20864 s) (by decide) (by decide) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) (by exact plugCorrect [e12632] rfl e9 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20866 (s : Reads G) : Core.DefEq G.1 G.2 e12700 e12685 true :=
  baseFull (.defeq_pi e1 e1 e12699 e12684 e12630 e12702 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e12699 0 (by decide)) (by exact plugCorrect [e5965] rfl e12684 0 (by decide)) (fun _ => h20865 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20868 (s : Reads G) : Core.Check G.1 G.2 e12640 e12685 :=
  baseFull (.check_app e12564 e12639 e12686 e12685 e12685 e12700 e12685 (h20809 s) (.inl rfl) (h20846 s) (fun _ => h20866 s) (by exact plugCorrect [e12639] rfl e12685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20872 (s : Reads G) : Core.Check G.1 G.2 e12675 e12708 :=
  baseFull (.check_app e12640 e6751 e12685 e1 e12684 e1 e12708 (h20868 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20873 (s : Reads G) : Core.Red G.1 G.2 e12674 e12709 :=
  baseFull (.red_app e12559 e12703 e6751 (h20853 s) ⟨by decide, by decide⟩)

private theorem h20874 (s : Reads G) : Core.Red G.1 G.2 e12709 e12710 :=
  baseFull (.red_app e12703 e12705 e6751 (h20855 s) ⟨by decide, by decide⟩)

private theorem h20875 (s : Reads G) : Core.Red G.1 G.2 e12710 e12707 :=
  baseFull (.red_app e12705 e12593 e6751 (h20857 s) ⟨by decide, by decide⟩)

private theorem h20878 (s : Reads G) : Core.DefEq G.1 G.2 e12710 e12707 true :=
  baseFull (.defeq_red e12710 e12707 e12707 true true false (h20875 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e6751]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20879 (s : Reads G) : Core.DefEq G.1 G.2 e12709 e12707 true :=
  baseFull (.defeq_red e12709 e12710 e12707 true true true (h20874 s) (fun _ => h20878 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20880 (s : Reads G) : Core.DefEq G.1 G.2 e12674 e12707 true :=
  baseFull (.defeq_red e12674 e12709 e12707 true true true (h20873 s) (fun _ => h20879 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20881 (s : Reads G) : Core.Check G.1 G.2 e12682 e9 :=
  baseFull (.check_app e12675 e12681 e12708 e12707 e9 e12674 e9 (h20872 s) (.inl rfl) (h20837 s) (fun _ => h20880 s) (by exact plugCorrect [e12681] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20883 (s : Reads G) : Core.Check G.1 G.2 e12683 e0 :=
  baseFull (.check_pi e12682 e9 e9 e9 e0 5 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12711] rfl e9 0 (by decide)) (h20881 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20884 (s : Reads G) : Core.Check G.1 G.2 e12678 e0 :=
  baseFull (.check_pi e12674 e12677 e12683 e9 e0 4 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12681] rfl e12677 0 (by decide)) (h20791 s) (.inl rfl) (h20883 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20885 (s : Reads G) : Core.Check G.1 G.2 e12679 e0 :=
  baseFull (.check_pi e4973 e12678 e12678 e9 e0 4 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12680] rfl e12678 0 (by decide)) (h61 s) (.inl rfl) (h20884 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20886 (s : Reads G) : Core.Check G.1 G.2 e12646 e0 :=
  baseFull (.check_pi e1 e12645 e12679 e0 e0 3 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e12645 0 (by decide)) (h1 s) (.inl rfl) (h20885 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h20978 (s : Reads G) : Core.Check G.1 G.2 e12737 e9 :=
  baseFull (.check_app e12559 e8886 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20997 (s : Reads G) : Core.Check G.1 G.2 e12738 e12764 :=
  baseFull (.check_app e12640 e8886 e12685 e1 e12684 e1 e12764 (h20868 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20998 (s : Reads G) : Core.Check G.1 G.2 e12756 e12737 :=
  baseFull (.check_fvar 6 e12737 ⟨by decide, by decide⟩)

private theorem h20999 (s : Reads G) : Core.Red G.1 G.2 e12737 e12765 :=
  baseFull (.red_app e12559 e12703 e8886 (h20853 s) ⟨by decide, by decide⟩)

private theorem h21000 (s : Reads G) : Core.Red G.1 G.2 e12765 e12766 :=
  baseFull (.red_app e12703 e12705 e8886 (h20855 s) ⟨by decide, by decide⟩)

private theorem h21001 (s : Reads G) : Core.Red G.1 G.2 e12766 e12763 :=
  baseFull (.red_app e12705 e12593 e8886 (h20857 s) ⟨by decide, by decide⟩)

private theorem h21004 (s : Reads G) : Core.DefEq G.1 G.2 e12766 e12763 true :=
  baseFull (.defeq_red e12766 e12763 e12763 true true false (h21001 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e8886]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21005 (s : Reads G) : Core.DefEq G.1 G.2 e12765 e12763 true :=
  baseFull (.defeq_red e12765 e12766 e12763 true true true (h21000 s) (fun _ => h21004 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21006 (s : Reads G) : Core.DefEq G.1 G.2 e12737 e12763 true :=
  baseFull (.defeq_red e12737 e12765 e12763 true true true (h20999 s) (fun _ => h21005 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21008 (s : Reads G) : Core.Check G.1 G.2 e12757 e9 :=
  baseFull (.check_app e12738 e12756 e12764 e12763 e9 e12737 e9 (h20997 s) (.inl rfl) (h20998 s) (fun _ => h21006 s) (by exact plugCorrect [e12756] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21025 (s : Reads G) : Core.Check G.1 G.2 e12712 e12646 :=
  baseFull (.check_fvar 3 e12646 ⟨by decide, by decide⟩)

private theorem h21035 (s : Reads G) : Core.Check G.1 G.2 e12713 e12779 :=
  baseFull (.check_app e12712 e4972 e12646 e1 e12645 e1 e12779 (h21025 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e12645 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21036 (s : Reads G) : Core.Check G.1 G.2 e12680 e4973 :=
  baseFull (.check_fvar 4 e4973 ⟨by decide, by decide⟩)

private theorem h21038 (s : Reads G) : Core.Check G.1 G.2 e12771 e12778 :=
  baseFull (.check_app e12713 e12680 e12779 e4973 e12778 e4973 e12778 (h21035 s) (.inl rfl) (h21036 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12680] rfl e12778 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21042 (s : Reads G) : Core.Check G.1 G.2 e12584 e12780 :=
  baseFull (.check_app e135 e4972 e134 e1 e133 e1 e12780 (h750 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21043 (s : Reads G) : Core.Red G.1 G.2 e12774 e12781 :=
  baseFull (.red_app e12559 e12703 e4972 (h20853 s) ⟨by decide, by decide⟩)

private theorem h21044 (s : Reads G) : Core.Red G.1 G.2 e12781 e12782 :=
  baseFull (.red_app e12703 e12705 e4972 (h20855 s) ⟨by decide, by decide⟩)

private theorem h21045 (s : Reads G) : Core.Red G.1 G.2 e12782 e12780 :=
  baseFull (.red_app e12705 e12593 e4972 (h20857 s) ⟨by decide, by decide⟩)

private theorem h21048 (s : Reads G) : Core.DefEq G.1 G.2 e12782 e12780 true :=
  baseFull (.defeq_red e12782 e12780 e12780 true true false (h21045 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e4972]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21049 (s : Reads G) : Core.DefEq G.1 G.2 e12781 e12780 true :=
  baseFull (.defeq_red e12781 e12782 e12780 true true true (h21044 s) (fun _ => h21048 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21050 (s : Reads G) : Core.DefEq G.1 G.2 e12774 e12780 true :=
  baseFull (.defeq_red e12774 e12781 e12780 true true true (h21043 s) (fun _ => h21049 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21051 (s : Reads G) : Core.DefEq G.1 G.2 e12780 e12774 true :=
  baseFull (.defeq_symm e12780 e12774 true true (h21050 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21058 (s : Reads G) : Core.Check G.1 G.2 e12772 e12784 :=
  baseFull (.check_app e12771 e12584 e12778 e12774 e12777 e12780 e12784 (h21038 s) (.inl rfl) (h21042 s) (fun _ => h21051 s) (by exact plugCorrect [e12584] rfl e12777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21067 (s : Reads G) : Core.Check G.1 G.2 e12586 e12788 :=
  baseFull (.check_app e145 e4972 e144 e1 e143 e1 e12788 (h4704 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e143 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21076 (s : Reads G) : Core.Check G.1 G.2 e12647 e12783 :=
  baseFull (.check_app e12586 e12639 e12788 e12685 e12787 e12700 e12783 (h21067 s) (.inl rfl) (h20846 s) (fun _ => h20866 s) (by exact plugCorrect [e12639] rfl e12787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21078 (s : Reads G) : Core.Check G.1 G.2 e12773 e9 :=
  baseFull (.check_app e12772 e12647 e12784 e12783 e9 e12783 e9 (h21058 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21079 (s : Reads G) : Core.Check G.1 G.2 e12717 e9 :=
  baseFull (.check_pi e4973 e12716 e12773 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12680] rfl e12716 0 (by decide)) (h61 s) (.inl rfl) (h21078 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21130 (s : Reads G) : Core.Check G.1 G.2 e12593 e28 :=
  baseFull (.check_app e30 e4972 e29 e1 e28 e1 e28 (h818 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21132 (s : Reads G) : Core.Check G.1 G.2 e12797 e9 :=
  baseFull (.check_app e12593 e12067 e28 e1 e9 e1 e9 (h21130 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21157 (s : Reads G) : Core.Check G.1 G.2 e12798 e12829 :=
  baseFull (.check_app e12640 e12067 e12685 e1 e12684 e1 e12829 (h20868 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21158 (s : Reads G) : Core.Check G.1 G.2 e12817 e12797 :=
  baseFull (.check_fvar 6 e12797 ⟨by decide, by decide⟩)

private theorem h21160 (s : Reads G) : Core.Check G.1 G.2 e12818 e9 :=
  baseFull (.check_app e12798 e12817 e12829 e12797 e9 e12797 e9 (h21157 s) (.inl rfl) (h21158 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12817] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21183 (s : Reads G) : Core.Check G.1 G.2 e12800 e12840 :=
  baseFull (.check_app e12633 e12067 e12563 e1 e12562 e1 e12840 (h20830 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e12562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21184 (s : Reads G) : Core.Check G.1 G.2 e12835 e4973 :=
  baseFull (.check_fvar 7 e4973 ⟨by decide, by decide⟩)

private theorem h21186 (s : Reads G) : Core.Check G.1 G.2 e12836 e12839 :=
  baseFull (.check_app e12800 e12835 e12840 e4973 e12839 e4973 e12839 (h21183 s) (.inl rfl) (h21184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12835] rfl e12839 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21187 (s : Reads G) : Core.Red G.1 G.2 e12838 e12841 :=
  baseFull (.red_app e12559 e12703 e12067 (h20853 s) ⟨by decide, by decide⟩)

private theorem h21188 (s : Reads G) : Core.Red G.1 G.2 e12841 e12842 :=
  baseFull (.red_app e12703 e12705 e12067 (h20855 s) ⟨by decide, by decide⟩)

private theorem h21189 (s : Reads G) : Core.Red G.1 G.2 e12842 e12797 :=
  baseFull (.red_app e12705 e12593 e12067 (h20857 s) ⟨by decide, by decide⟩)

private theorem h21192 (s : Reads G) : Core.DefEq G.1 G.2 e12842 e12797 true :=
  baseFull (.defeq_red e12842 e12797 e12797 true true false (h21189 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e12067]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21193 (s : Reads G) : Core.DefEq G.1 G.2 e12841 e12797 true :=
  baseFull (.defeq_red e12841 e12842 e12797 true true true (h21188 s) (fun _ => h21192 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21194 (s : Reads G) : Core.DefEq G.1 G.2 e12838 e12797 true :=
  baseFull (.defeq_red e12838 e12841 e12797 true true true (h21187 s) (fun _ => h21193 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21195 (s : Reads G) : Core.DefEq G.1 G.2 e12797 e12838 true :=
  baseFull (.defeq_symm e12797 e12838 true true (h21194 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21196 (s : Reads G) : Core.Check G.1 G.2 e12837 e9 :=
  baseFull (.check_app e12836 e12817 e12839 e12838 e9 e12797 e9 (h21186 s) (.inl rfl) (h21158 s) (fun _ => h21195 s) (by exact plugCorrect [e12817] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21197 (s : Reads G) : Core.Check G.1 G.2 e12820 e9 :=
  baseFull (.check_pi e4973 e12819 e12837 e9 e9 7 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12835] rfl e12819 0 (by decide)) (h61 s) (.inl rfl) (h21196 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21218 (s : Reads G) : Core.Check G.1 G.2 e12804 e12851 :=
  baseFull (.check_app e12712 e12068 e12646 e1 e12645 e1 e12851 (h21025 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e12645 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21220 (s : Reads G) : Core.Check G.1 G.2 e12805 e12850 :=
  baseFull (.check_app e12804 e12680 e12851 e4973 e12850 e4973 e12850 (h21218 s) (.inl rfl) (h21036 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12680] rfl e12850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21224 (s : Reads G) : Core.Check G.1 G.2 e12602 e12854 :=
  baseFull (.check_app e179 e4972 e178 e1 e177 e1 e12854 (h842 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21228 (s : Reads G) : Core.Check G.1 G.2 e12806 e12856 :=
  baseFull (.check_app e12602 e12067 e12854 e1 e12853 e1 e12856 (h21224 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e12853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21230 (s : Reads G) : Core.Check G.1 G.2 e12821 e12855 :=
  baseFull (.check_app e12806 e12817 e12856 e12797 e12855 e12797 e12855 (h21228 s) (.inl rfl) (h21158 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12817] rfl e12855 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21231 (s : Reads G) : Core.Red G.1 G.2 e12846 e12857 :=
  baseFull (.red_app e12559 e12703 e12068 (h20853 s) ⟨by decide, by decide⟩)

private theorem h21232 (s : Reads G) : Core.Red G.1 G.2 e12857 e12858 :=
  baseFull (.red_app e12703 e12705 e12068 (h20855 s) ⟨by decide, by decide⟩)

private theorem h21233 (s : Reads G) : Core.Red G.1 G.2 e12858 e12855 :=
  baseFull (.red_app e12705 e12593 e12068 (h20857 s) ⟨by decide, by decide⟩)

private theorem h21236 (s : Reads G) : Core.DefEq G.1 G.2 e12858 e12855 true :=
  baseFull (.defeq_red e12858 e12855 e12855 true true false (h21233 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e12068]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21237 (s : Reads G) : Core.DefEq G.1 G.2 e12857 e12855 true :=
  baseFull (.defeq_red e12857 e12858 e12855 true true true (h21232 s) (fun _ => h21236 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21238 (s : Reads G) : Core.DefEq G.1 G.2 e12846 e12855 true :=
  baseFull (.defeq_red e12846 e12857 e12855 true true true (h21231 s) (fun _ => h21237 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21239 (s : Reads G) : Core.DefEq G.1 G.2 e12855 e12846 true :=
  baseFull (.defeq_symm e12855 e12846 true true (h21238 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21246 (s : Reads G) : Core.Check G.1 G.2 e12822 e12860 :=
  baseFull (.check_app e12805 e12821 e12850 e12846 e12849 e12855 e12860 (h21220 s) (.inl rfl) (h21230 s) (fun _ => h21239 s) (by exact plugCorrect [e12821] rfl e12849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21268 (s : Reads G) : Core.Check G.1 G.2 e12606 e12871 :=
  baseFull (.check_app e199 e4972 e198 e1 e197 e1 e12871 (h4842 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e197 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21294 (s : Reads G) : Core.Check G.1 G.2 e12656 e12879 :=
  baseFull (.check_app e12606 e12639 e12871 e12685 e12870 e12700 e12879 (h21268 s) (.inl rfl) (h20846 s) (fun _ => h20866 s) (by exact plugCorrect [e12639] rfl e12870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21306 (s : Reads G) : Core.Check G.1 G.2 e12809 e12885 :=
  baseFull (.check_app e12656 e12067 e12879 e1 e12878 e1 e12885 (h21294 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e12878 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21314 (s : Reads G) : Core.Check G.1 G.2 e12823 e12888 :=
  baseFull (.check_app e12809 e12817 e12885 e12797 e12884 e12797 e12888 (h21306 s) (.inl rfl) (h21158 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12817] rfl e12884 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21315 (s : Reads G) : Core.Check G.1 G.2 e12830 e12818 :=
  baseFull (.check_fvar 7 e12818 ⟨by decide, by decide⟩)

private theorem h21317 (s : Reads G) : Core.Check G.1 G.2 e12831 e12887 :=
  baseFull (.check_app e12823 e12830 e12888 e12818 e12887 e12818 e12887 (h21314 s) (.inl rfl) (h21315 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12830] rfl e12887 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21318 (s : Reads G) : Core.Check G.1 G.2 e12843 e12820 :=
  baseFull (.check_fvar 8 e12820 ⟨by decide, by decide⟩)

private theorem h21329 (s : Reads G) : Core.Red G.1 G.2 e12880 e12891 :=
  baseFull (.red_beta e1 e12638 e12067 e12891 (by exact plugCorrect [e12067] rfl e12638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21330 (s : Reads G) : Core.Red G.1 G.2 e12886 e12892 :=
  baseFull (.red_app e12880 e12891 e12817 (h21329 s) ⟨by decide, by decide⟩)

private theorem h21335 (s : Reads G) : Core.Red G.1 G.2 e12892 e12820 :=
  baseFull (.red_beta e12838 e12890 e12817 e12820 (by exact plugCorrect [e12817] rfl e12890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21336 (s : Reads G) : Core.Red G.1 G.2 e12886 e12820 :=
  baseFull (.red_trans e12886 e12892 e12820 (h21330 s) (h21335 s) ⟨by decide, by decide⟩)

private theorem h21339 (s : Reads G) : Core.DefEq G.1 G.2 e12886 e12820 true :=
  baseFull (.defeq_red e12886 e12820 e12820 true true false (h21336 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12820 [] (Spine.spine_head e12820 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21340 (s : Reads G) : Core.DefEq G.1 G.2 e12820 e12886 true :=
  baseFull (.defeq_symm e12820 e12886 true true (h21339 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21342 (s : Reads G) : Core.Check G.1 G.2 e12844 e12859 :=
  baseFull (.check_app e12831 e12843 e12887 e12886 e12859 e12820 e12859 (h21317 s) (.inl rfl) (h21318 s) (fun _ => h21340 s) (by exact plugCorrect [e12843] rfl e12859 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21344 (s : Reads G) : Core.Check G.1 G.2 e12845 e9 :=
  baseFull (.check_app e12822 e12844 e12860 e12859 e9 e12859 e9 (h21246 s) (.inl rfl) (h21342 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12844] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21345 (s : Reads G) : Core.Check G.1 G.2 e12834 e9 :=
  baseFull (.check_pi e12820 e12833 e12845 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12843] rfl e12833 0 (by decide)) (h21197 s) (.inl rfl) (h21344 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21346 (s : Reads G) : Core.Check G.1 G.2 e12828 e9 :=
  baseFull (.check_pi e12818 e12827 e12834 e9 e9 7 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12830] rfl e12827 0 (by decide)) (h21160 s) (.inl rfl) (h21345 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21347 (s : Reads G) : Core.Check G.1 G.2 e12816 e9 :=
  baseFull (.check_pi e12797 e12815 e12828 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12817] rfl e12815 0 (by decide)) (h21132 s) (.inl rfl) (h21346 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21348 (s : Reads G) : Core.Check G.1 G.2 e12796 e9 :=
  baseFull (.check_pi e1 e12795 e12816 e0 e9 5 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e12067] rfl e12795 0 (by decide)) (h1 s) (.inl rfl) (h21347 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21349 (s : Reads G) : Core.Check G.1 G.2 e12726 e9 :=
  baseFull (.check_pi e4973 e12725 e12796 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12680] rfl e12725 0 (by decide)) (h61 s) (.inl rfl) (h21348 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21355 (s : Reads G) : Core.Check G.1 G.2 e12740 e12896 :=
  baseFull (.check_app e12712 e8886 e12646 e1 e12645 e1 e12896 (h21025 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e12645 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21357 (s : Reads G) : Core.Check G.1 G.2 e12749 e12895 :=
  baseFull (.check_app e12740 e12694 e12896 e4973 e12895 e4973 e12895 (h21355 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e12895 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21360 (s : Reads G) : Core.Check G.1 G.2 e12758 e12897 :=
  baseFull (.check_app e12749 e12756 e12895 e12737 e12894 e12737 e12897 (h21357 s) (.inl rfl) (h20998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12756] rfl e12894 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21361 (s : Reads G) : Core.Check G.1 G.2 e12767 e12757 :=
  baseFull (.check_fvar 7 e12757 ⟨by decide, by decide⟩)

private theorem h21363 (s : Reads G) : Core.Check G.1 G.2 e12768 e9 :=
  baseFull (.check_app e12758 e12767 e12897 e12757 e9 e12757 e9 (h21360 s) (.inl rfl) (h21361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12767] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21364 (s : Reads G) : Core.Check G.1 G.2 e12769 e9 :=
  baseFull (.check_pi e12726 e12768 e12768 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12893] rfl e12768 0 (by decide)) (h21349 s) (.inl rfl) (h21363 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21365 (s : Reads G) : Core.Check G.1 G.2 e12770 e9 :=
  baseFull (.check_pi e12717 e12769 e12769 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12789] rfl e12769 0 (by decide)) (h21079 s) (.inl rfl) (h21364 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21366 (s : Reads G) : Core.Check G.1 G.2 e12762 e9 :=
  baseFull (.check_pi e12757 e12761 e12770 e9 e9 7 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12767] rfl e12761 0 (by decide)) (h21008 s) (.inl rfl) (h21365 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21367 (s : Reads G) : Core.Check G.1 G.2 e12755 e9 :=
  baseFull (.check_pi e12737 e12754 e12762 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12756] rfl e12754 0 (by decide)) (h20978 s) (.inl rfl) (h21366 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21368 (s : Reads G) : Core.Check G.1 G.2 e12748 e9 :=
  baseFull (.check_pi e4973 e12747 e12755 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12694] rfl e12747 0 (by decide)) (h61 s) (.inl rfl) (h21367 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21369 (s : Reads G) : Core.Check G.1 G.2 e12736 e9 :=
  baseFull (.check_pi e1 e12735 e12748 e0 e9 4 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e8886] rfl e12735 0 (by decide)) (h1 s) (.inl rfl) (h21368 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21370 (s : Reads G) : Core.Check G.1 G.2 e12673 e9 :=
  baseFull (.check_pi e12646 e12672 e12736 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e12712] rfl e12672 0 (by decide)) (h20886 s) (.inl rfl) (h21369 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21371 (s : Reads G) : Core.Check G.1 G.2 e12628 e9 :=
  baseFull (.check_pi e12563 e12627 e12673 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e12633] rfl e12627 0 (by decide)) (h20648 s) (.inl rfl) (h21370 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21372 (s : Reads G) : Core.Check G.1 G.2 e12558 e9 :=
  baseFull (.check_pi e1 e12557 e12628 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e12557 0 (by decide)) (h1 s) (.inl rfl) (h21371 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21373 (s : Reads G) : Core.Check G.1 G.2 e2315 e9 :=
  baseFull (.check_pi e1 e2314 e12558 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e2314 0 (by decide)) (h1 s) (.inl rfl) (h21372 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23426 (s : Reads G) : Core.Check G.1 G.2 e13124 e14002 :=
  baseFull (.check_app e818 e4972 e817 e1 e816 e1 e14002 (h6363 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23480 (s : Reads G) : Core.Check G.1 G.2 e13413 e14017 :=
  baseFull (.check_app e13124 e12639 e14002 e12685 e14001 e12700 e14017 (h23426 s) (.inl rfl) (h20846 s) (fun _ => h20866 s) (by exact plugCorrect [e12639] rfl e14001 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23507 (s : Reads G) : Core.Check G.1 G.2 e14018 e9 :=
  baseFull (.check_app e12593 e8049 e28 e1 e9 e1 e9 (h21130 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23529 (s : Reads G) : Core.Check G.1 G.2 e14019 e14041 :=
  baseFull (.check_app e12640 e8049 e12685 e1 e12684 e1 e14041 (h20868 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23530 (s : Reads G) : Core.Check G.1 G.2 e14032 e14018 :=
  baseFull (.check_fvar 9 e14018 ⟨by decide, by decide⟩)

private theorem h23532 (s : Reads G) : Core.Check G.1 G.2 e14033 e9 :=
  baseFull (.check_app e14019 e14032 e14041 e14018 e9 e14018 e9 (h23529 s) (.inl rfl) (h23530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14032] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23544 (s : Reads G) : Core.Check G.1 G.2 e13682 e28 :=
  baseFull (.check_app e839 e8886 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23545 (s : Reads G) : Core.Check G.1 G.2 e14021 e9 :=
  baseFull (.check_app e13682 e8049 e28 e1 e9 e1 e9 (h23544 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23551 (s : Reads G) : Core.Check G.1 G.2 e13684 e14048 :=
  baseFull (.check_app e846 e12737 e7671 e9 e7670 e9 e14048 (h6543 s) (.inl rfl) (h20978 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12737] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23553 (s : Reads G) : Core.Check G.1 G.2 e13847 e7669 :=
  baseFull (.check_app e13684 e12756 e14048 e12737 e7669 e12737 e7669 (h23551 s) (.inl rfl) (h20998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12756] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23558 (s : Reads G) : Core.Check G.1 G.2 e14022 e14041 :=
  baseFull (.check_app e13847 e14018 e7669 e9 e842 e9 e14041 (h23553 s) (.inl rfl) (h23507 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14018] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23559 (s : Reads G) : Core.Check G.1 G.2 e14034 e9 :=
  baseFull (.check_app e14022 e14032 e14041 e14018 e9 e14018 e9 (h23558 s) (.inl rfl) (h23530 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14032] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23565 (s : Reads G) : Core.Check G.1 G.2 e13850 e14050 :=
  baseFull (.check_app e846 e12757 e7671 e9 e7670 e9 e14050 (h6543 s) (.inl rfl) (h21008 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12757] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23567 (s : Reads G) : Core.Check G.1 G.2 e13886 e7669 :=
  baseFull (.check_app e13850 e12767 e14050 e12757 e7669 e12757 e7669 (h23565 s) (.inl rfl) (h21361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12767] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23572 (s : Reads G) : Core.Check G.1 G.2 e14035 e14051 :=
  baseFull (.check_app e13886 e14033 e7669 e9 e842 e9 e14051 (h23567 s) (.inl rfl) (h23532 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14033] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23573 (s : Reads G) : Core.Check G.1 G.2 e14042 e14033 :=
  baseFull (.check_fvar 10 e14033 ⟨by decide, by decide⟩)

private theorem h23575 (s : Reads G) : Core.Check G.1 G.2 e14043 e9 :=
  baseFull (.check_app e14035 e14042 e14051 e14033 e9 e14033 e9 (h23572 s) (.inl rfl) (h23573 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14042] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23577 (s : Reads G) : Core.Check G.1 G.2 e14044 e9 :=
  baseFull (.check_pi e14043 e12768 e12768 e9 e9 11 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14052] rfl e12768 0 (by decide)) (h23575 s) (.inl rfl) (h21363 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23578 (s : Reads G) : Core.Check G.1 G.2 e14045 e9 :=
  baseFull (.check_pi e14034 e14044 e14044 e9 e9 11 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14049] rfl e14044 0 (by decide)) (h23559 s) (.inl rfl) (h23577 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23579 (s : Reads G) : Core.Check G.1 G.2 e14046 e9 :=
  baseFull (.check_pi e14021 e14045 e14045 e9 e9 11 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14047] rfl e14045 0 (by decide)) (h23545 s) (.inl rfl) (h23578 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23581 (s : Reads G) : Core.Check G.1 G.2 e14040 e14051 :=
  baseFull (.check_lam e14033 e14039 e14046 e9 e9 e9 10 Level.zero (by decide) (by exact plugCorrect [e14042] rfl e14039 0 (by decide)) (h23532 s) (.inl rfl) (h23579 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23587 (s : Reads G) : Core.Check G.1 G.2 e14031 e14054 :=
  baseFull (.check_lam e14018 e14030 e14040 e14051 e14053 e9 9 Level.zero (by decide) (by exact plugCorrect [e14032] rfl e14030 0 (by decide)) (h23507 s) (.inl rfl) (h23581 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23596 (s : Reads G) : Core.Check G.1 G.2 e13894 e14005 :=
  baseFull (.check_lam e1 e13893 e14031 e14054 e14004 e0 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8049] rfl e13893 0 (by decide)) (h1 s) (.inl rfl) (h23587 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23635 (s : Reads G) : Core.Check G.1 G.2 e13895 e14072 :=
  baseFull (.check_app e13413 e13894 e14017 e14005 e14016 e14005 e14072 (h23480 s) (.inl rfl) (h23596 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13894] rfl e14016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23653 (s : Reads G) : Core.Check G.1 G.2 e13896 e14079 :=
  baseFull (.check_app e13895 e8886 e14072 e1 e14071 e1 e14079 (h23635 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e14071 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23662 (s : Reads G) : Core.Check G.1 G.2 e13897 e14084 :=
  baseFull (.check_app e13896 e12756 e14079 e12763 e14078 e12737 e14084 (h23653 s) (.inl rfl) (h20998 s) (fun _ => h21006 s) (by exact plugCorrect [e12756] rfl e14078 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23669 (s : Reads G) : Core.Check G.1 G.2 e13898 e14087 :=
  baseFull (.check_app e13897 e12767 e14084 e12757 e14083 e12757 e14087 (h23662 s) (.inl rfl) (h21361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12767] rfl e14083 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23670 (s : Reads G) : Core.Check G.1 G.2 e13706 e9 :=
  baseFull (.check_app e13682 e4972 e28 e1 e9 e1 e9 (h23544 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23690 (s : Reads G) : Core.Check G.1 G.2 e13158 e14099 :=
  baseFull (.check_app e899 e4972 e7731 e1 e7730 e1 e14099 (h6705 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23724 (s : Reads G) : Core.Check G.1 G.2 e14100 e9 :=
  baseFull (.check_app e12559 e7638 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23758 (s : Reads G) : Core.Check G.1 G.2 e14101 e14135 :=
  baseFull (.check_app e12640 e7638 e12685 e1 e12684 e1 e14135 (h20868 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23759 (s : Reads G) : Core.Check G.1 G.2 e14120 e14100 :=
  baseFull (.check_fvar 7 e14100 ⟨by decide, by decide⟩)

private theorem h23760 (s : Reads G) : Core.Red G.1 G.2 e14100 e14136 :=
  baseFull (.red_app e12559 e12703 e7638 (h20853 s) ⟨by decide, by decide⟩)

private theorem h23761 (s : Reads G) : Core.Red G.1 G.2 e14136 e14137 :=
  baseFull (.red_app e12703 e12705 e7638 (h20855 s) ⟨by decide, by decide⟩)

private theorem h23762 (s : Reads G) : Core.Red G.1 G.2 e14137 e14134 :=
  baseFull (.red_app e12705 e12593 e7638 (h20857 s) ⟨by decide, by decide⟩)

private theorem h23765 (s : Reads G) : Core.DefEq G.1 G.2 e14137 e14134 true :=
  baseFull (.defeq_red e14137 e14134 e14134 true true false (h23762 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e7638]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23766 (s : Reads G) : Core.DefEq G.1 G.2 e14136 e14134 true :=
  baseFull (.defeq_red e14136 e14137 e14134 true true true (h23761 s) (fun _ => h23765 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23767 (s : Reads G) : Core.DefEq G.1 G.2 e14100 e14134 true :=
  baseFull (.defeq_red e14100 e14136 e14134 true true true (h23760 s) (fun _ => h23766 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23769 (s : Reads G) : Core.Check G.1 G.2 e14121 e9 :=
  baseFull (.check_app e14101 e14120 e14135 e14134 e9 e14100 e9 (h23758 s) (.inl rfl) (h23759 s) (fun _ => h23767 s) (by exact plugCorrect [e14120] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23788 (s : Reads G) : Core.Check G.1 G.2 e14103 e14145 :=
  baseFull (.check_app e846 e14100 e7671 e9 e7670 e9 e14145 (h6543 s) (.inl rfl) (h23724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14100] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23790 (s : Reads G) : Core.Check G.1 G.2 e14122 e7669 :=
  baseFull (.check_app e14103 e14120 e14145 e14100 e7669 e14100 e7669 (h23788 s) (.inl rfl) (h23759 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14120] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23791 (s : Reads G) : Core.Check G.1 G.2 e12780 e9 :=
  baseFull (.check_app e12593 e4972 e28 e1 e9 e1 e9 (h21130 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23796 (s : Reads G) : Core.Check G.1 G.2 e14123 e14146 :=
  baseFull (.check_app e14122 e12780 e7669 e9 e842 e9 e14146 (h23790 s) (.inl rfl) (h23791 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12780] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23798 (s : Reads G) : Core.Check G.1 G.2 e14124 e9 :=
  baseFull (.check_app e14123 e12584 e14146 e12780 e9 e12780 e9 (h23796 s) (.inl rfl) (h21042 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12584] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23804 (s : Reads G) : Core.Check G.1 G.2 e14125 e14148 :=
  baseFull (.check_app e846 e14121 e7671 e9 e7670 e9 e14148 (h6543 s) (.inl rfl) (h23769 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14121] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23805 (s : Reads G) : Core.Check G.1 G.2 e14138 e14121 :=
  baseFull (.check_fvar 8 e14121 ⟨by decide, by decide⟩)

private theorem h23807 (s : Reads G) : Core.Check G.1 G.2 e14139 e7669 :=
  baseFull (.check_app e14125 e14138 e14148 e14121 e7669 e14121 e7669 (h23804 s) (.inl rfl) (h23805 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14138] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23811 (s : Reads G) : Core.Check G.1 G.2 e12775 e14146 :=
  baseFull (.check_app e12640 e4972 e12685 e1 e12684 e1 e14146 (h20868 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23812 (s : Reads G) : Core.Check G.1 G.2 e12783 e9 :=
  baseFull (.check_app e12775 e12584 e14146 e12780 e9 e12780 e9 (h23811 s) (.inl rfl) (h21042 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12584] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23817 (s : Reads G) : Core.Check G.1 G.2 e14140 e12784 :=
  baseFull (.check_app e14139 e12783 e7669 e9 e842 e9 e12784 (h23807 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23818 (s : Reads G) : Core.Check G.1 G.2 e14141 e9 :=
  baseFull (.check_app e14140 e12647 e12784 e12783 e9 e12783 e9 (h23817 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23830 (s : Reads G) : Core.Check G.1 G.2 e14112 e14152 :=
  baseFull (.check_app e12712 e7638 e12646 e1 e12645 e1 e14152 (h21025 s) (.inl rfl) (h6492 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7638] rfl e12645 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23832 (s : Reads G) : Core.Check G.1 G.2 e14113 e14151 :=
  baseFull (.check_app e14112 e12694 e14152 e4973 e14151 e4973 e14151 (h23830 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e14151 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23835 (s : Reads G) : Core.Check G.1 G.2 e14129 e14153 :=
  baseFull (.check_app e14113 e14120 e14151 e14100 e14150 e14100 e14153 (h23832 s) (.inl rfl) (h23759 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14120] rfl e14150 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23837 (s : Reads G) : Core.Check G.1 G.2 e14142 e9 :=
  baseFull (.check_app e14129 e14138 e14153 e14121 e9 e14121 e9 (h23835 s) (.inl rfl) (h23805 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14138] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23838 (s : Reads G) : Core.Check G.1 G.2 e14143 e9 :=
  baseFull (.check_pi e14141 e14142 e14142 e9 e9 9 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14149] rfl e14142 0 (by decide)) (h23818 s) (.inl rfl) (h23837 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23839 (s : Reads G) : Core.Check G.1 G.2 e14144 e9 :=
  baseFull (.check_pi e14124 e14143 e14143 e9 e9 9 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14147] rfl e14143 0 (by decide)) (h23798 s) (.inl rfl) (h23838 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23840 (s : Reads G) : Core.Check G.1 G.2 e14133 e9 :=
  baseFull (.check_pi e14121 e14132 e14144 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14138] rfl e14132 0 (by decide)) (h23769 s) (.inl rfl) (h23839 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23841 (s : Reads G) : Core.Check G.1 G.2 e14119 e9 :=
  baseFull (.check_pi e14100 e14118 e14133 e9 e9 7 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14120] rfl e14118 0 (by decide)) (h23724 s) (.inl rfl) (h23840 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h23843 (s : Reads G) : Core.Check G.1 G.2 e13762 e28 :=
  baseFull (.check_lam e1 e13761 e14119 e9 e9 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7638] rfl e13761 0 (by decide)) (h1 s) (.inl rfl) (h23841 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23856 (s : Reads G) : Core.Check G.1 G.2 e13763 e14158 :=
  baseFull (.check_app e13158 e13762 e14099 e28 e14098 e28 e14158 (h23690 s) (.inl rfl) (h23843 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13762] rfl e14098 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23857 (s : Reads G) : Core.Check G.1 G.2 e12774 e9 :=
  baseFull (.check_app e12559 e4972 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23887 (s : Reads G) : Core.Check G.1 G.2 e14159 e12774 :=
  baseFull (.check_fvar 9 e12774 ⟨by decide, by decide⟩)

private theorem h23889 (s : Reads G) : Core.Check G.1 G.2 e14160 e9 :=
  baseFull (.check_app e12775 e14159 e14146 e12780 e9 e12774 e9 (h23811 s) (.inl rfl) (h23887 s) (fun _ => h21050 s) (by exact plugCorrect [e14159] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23900 (s : Reads G) : Core.Check G.1 G.2 e13187 e14178 :=
  baseFull (.check_app e846 e12774 e7671 e9 e7670 e9 e14178 (h6543 s) (.inl rfl) (h23857 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12774] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23902 (s : Reads G) : Core.Check G.1 G.2 e14161 e7669 :=
  baseFull (.check_app e13187 e14159 e14178 e12774 e7669 e12774 e7669 (h23900 s) (.inl rfl) (h23887 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14159] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23903 (s : Reads G) : Core.Check G.1 G.2 e14162 e14146 :=
  baseFull (.check_app e14161 e12780 e7669 e9 e842 e9 e14146 (h23902 s) (.inl rfl) (h23791 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12780] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23904 (s : Reads G) : Core.Check G.1 G.2 e14163 e9 :=
  baseFull (.check_app e14162 e12584 e14146 e12780 e9 e12780 e9 (h23903 s) (.inl rfl) (h21042 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12584] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23933 (s : Reads G) : Core.Check G.1 G.2 e13191 e14192 :=
  baseFull (.check_app e943 e12774 e7805 e9 e7804 e9 e14192 (h6891 s) (.inl rfl) (h23857 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12774] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23949 (s : Reads G) : Core.Check G.1 G.2 e13192 e14199 :=
  baseFull (.check_app e13191 e12584 e14192 e12774 e14191 e12780 e14199 (h23933 s) (.inl rfl) (h21042 s) (fun _ => h21051 s) (by exact plugCorrect [e12584] rfl e14191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23972 (s : Reads G) : Core.Check G.1 G.2 e14200 e12774 :=
  baseFull (.check_fvar 6 e12774 ⟨by decide, by decide⟩)

private theorem h23974 (s : Reads G) : Core.Check G.1 G.2 e14201 e9 :=
  baseFull (.check_app e12775 e14200 e14146 e12780 e9 e12774 e9 (h23811 s) (.inl rfl) (h23972 s) (fun _ => h21050 s) (by exact plugCorrect [e14200] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23991 (s : Reads G) : Core.Check G.1 G.2 e14202 e14216 :=
  baseFull (.check_app e846 e14201 e7671 e9 e7670 e9 e14216 (h6543 s) (.inl rfl) (h23974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14201] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23992 (s : Reads G) : Core.Check G.1 G.2 e14210 e14201 :=
  baseFull (.check_fvar 7 e14201 ⟨by decide, by decide⟩)

private theorem h23994 (s : Reads G) : Core.Check G.1 G.2 e14211 e7669 :=
  baseFull (.check_app e14202 e14210 e14216 e14201 e7669 e14201 e7669 (h23991 s) (.inl rfl) (h23992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14210] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23995 (s : Reads G) : Core.Check G.1 G.2 e14212 e12784 :=
  baseFull (.check_app e14211 e12783 e7669 e9 e842 e9 e12784 (h23994 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23996 (s : Reads G) : Core.Check G.1 G.2 e14213 e9 :=
  baseFull (.check_app e14212 e12647 e12784 e12783 e9 e12783 e9 (h23995 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23999 (s : Reads G) : Core.Check G.1 G.2 e13764 e12778 :=
  baseFull (.check_app e12713 e12694 e12779 e4973 e12778 e4973 e12778 (h21035 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e12778 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24002 (s : Reads G) : Core.Check G.1 G.2 e14206 e14218 :=
  baseFull (.check_app e13764 e14200 e12778 e12774 e12777 e12774 e14218 (h23999 s) (.inl rfl) (h23972 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14200] rfl e12777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24004 (s : Reads G) : Core.Check G.1 G.2 e14214 e9 :=
  baseFull (.check_app e14206 e14210 e14218 e14201 e9 e14201 e9 (h24002 s) (.inl rfl) (h23992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14210] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24005 (s : Reads G) : Core.Check G.1 G.2 e14215 e9 :=
  baseFull (.check_pi e14213 e14214 e14214 e9 e9 8 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14217] rfl e14214 0 (by decide)) (h23996 s) (.inl rfl) (h24004 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h24006 (s : Reads G) : Core.Check G.1 G.2 e14209 e9 :=
  baseFull (.check_pi e14201 e14208 e14215 e9 e9 7 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14210] rfl e14208 0 (by decide)) (h23974 s) (.inl rfl) (h24005 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h24008 (s : Reads G) : Core.Check G.1 G.2 e13769 e14184 :=
  baseFull (.check_lam e12774 e13768 e14209 e9 e9 e9 6 Level.zero (by decide) (by exact plugCorrect [e14200] rfl e13768 0 (by decide)) (h23857 s) (.inl rfl) (h24006 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24021 (s : Reads G) : Core.Check G.1 G.2 e13770 e14223 :=
  baseFull (.check_app e13192 e13769 e14199 e14184 e14198 e14184 e14223 (h23949 s) (.inl rfl) (h24008 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13769] rfl e14198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24047 (s : Reads G) : Core.Check G.1 G.2 e13453 e14237 :=
  baseFull (.check_app e846 e12783 e7671 e9 e7670 e9 e14237 (h6543 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24048 (s : Reads G) : Core.Check G.1 G.2 e14224 e12783 :=
  baseFull (.check_fvar 9 e12783 ⟨by decide, by decide⟩)

private theorem h24050 (s : Reads G) : Core.Check G.1 G.2 e14225 e7669 :=
  baseFull (.check_app e13453 e14224 e14237 e12783 e7669 e12783 e7669 (h24047 s) (.inl rfl) (h24048 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14224] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24051 (s : Reads G) : Core.Check G.1 G.2 e14226 e12784 :=
  baseFull (.check_app e14225 e12783 e7669 e9 e842 e9 e12784 (h24050 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24052 (s : Reads G) : Core.Check G.1 G.2 e14227 e9 :=
  baseFull (.check_app e14226 e12647 e12784 e12783 e9 e12783 e9 (h24051 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24079 (s : Reads G) : Core.Check G.1 G.2 e13457 e14249 :=
  baseFull (.check_app e943 e12783 e7805 e9 e7804 e9 e14249 (h6891 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24096 (s : Reads G) : Core.Check G.1 G.2 e13458 e14256 :=
  baseFull (.check_app e13457 e12647 e14249 e12783 e14248 e12783 e14256 (h24079 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e14248 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24101 (s : Reads G) : Core.Check G.1 G.2 e13771 e12784 :=
  baseFull (.check_app e13764 e12584 e12778 e12774 e12777 e12780 e12784 (h23999 s) (.inl rfl) (h21042 s) (fun _ => h21051 s) (by exact plugCorrect [e12584] rfl e12777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24102 (s : Reads G) : Core.Check G.1 G.2 e14257 e12783 :=
  baseFull (.check_fvar 6 e12783 ⟨by decide, by decide⟩)

private theorem h24104 (s : Reads G) : Core.Check G.1 G.2 e14258 e9 :=
  baseFull (.check_app e13771 e14257 e12784 e12783 e9 e12783 e9 (h24101 s) (.inl rfl) (h24102 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14257] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24106 (s : Reads G) : Core.Check G.1 G.2 e13773 e12784 :=
  baseFull (.check_lam e12783 e13772 e14258 e9 e9 e9 6 Level.zero (by decide) (by exact plugCorrect [e14257] rfl e13772 0 (by decide)) (h23812 s) (.inl rfl) (h24104 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24119 (s : Reads G) : Core.Check G.1 G.2 e13774 e14263 :=
  baseFull (.check_app e13458 e13773 e14256 e12784 e14255 e12784 e14263 (h24096 s) (.inl rfl) (h24106 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13773] rfl e14255 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24120 (s : Reads G) : Core.Check G.1 G.2 e12789 e12717 :=
  baseFull (.check_fvar 8 e12717 ⟨by decide, by decide⟩)

private theorem h24127 (s : Reads G) : Core.Check G.1 G.2 e13915 e14264 :=
  baseFull (.check_app e12789 e12694 e12717 e4973 e12716 e4973 e14264 (h24120 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e12716 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24131 (s : Reads G) : Core.Red G.1 G.2 e14259 e14264 :=
  baseFull (.red_beta e12783 e13772 e12647 e14264 (by exact plugCorrect [e12647] rfl e13772 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24138 (s : Reads G) : Core.DefEq G.1 G.2 e14259 e14264 true :=
  baseFull (.defeq_red e14259 e14264 e14264 true true false (h24131 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12712 [e4972,e12694,e12584,e12647] (Spine.spine_app _ e12647 _ [e4972,e12694,e12584] (Spine.spine_app _ e12584 _ [e4972,e12694] (Spine.spine_app _ e12694 _ [e4972] (Spine.spine_app _ e4972 _ [] (Spine.spine_head e12712 (fun _ _ h => nomatch h)))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24139 (s : Reads G) : Core.DefEq G.1 G.2 e14264 e14259 true :=
  baseFull (.defeq_symm e14264 e14259 true true (h24138 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24141 (s : Reads G) : Core.Check G.1 G.2 e13916 e14262 :=
  baseFull (.check_app e13774 e13915 e14263 e14259 e14262 e14264 e14262 (h24119 s) (.inl rfl) (h24127 s) (fun _ => h24139 s) (by exact plugCorrect [e13915] rfl e14262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24147 (s : Reads G) : Core.Check G.1 G.2 e14228 e14267 :=
  baseFull (.check_app e13916 e14224 e14262 e12783 e14261 e12783 e14267 (h24141 s) (.inl rfl) (h24048 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14224] rfl e14261 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24164 (s : Reads G) : Core.Check G.1 G.2 e13463 e14273 :=
  baseFull (.check_app e1010 e12783 e7898 e9 e7897 e9 e14273 (h7129 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24173 (s : Reads G) : Core.Check G.1 G.2 e14229 e14278 :=
  baseFull (.check_app e13463 e14224 e14273 e12783 e14272 e12783 e14278 (h24164 s) (.inl rfl) (h24048 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14224] rfl e14272 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24181 (s : Reads G) : Core.Check G.1 G.2 e14230 e14280 :=
  baseFull (.check_app e14229 e12647 e14278 e12783 e14277 e12783 e14280 (h24173 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e14277 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24192 (s : Reads G) : Core.Check G.1 G.2 e13466 e14288 :=
  baseFull (.check_app e1025 e12783 e7921 e9 e7920 e9 e14288 (h7175 s) (.inl rfl) (h23812 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12783] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24204 (s : Reads G) : Core.Check G.1 G.2 e14231 e14292 :=
  baseFull (.check_app e13466 e14224 e14288 e12783 e14287 e12783 e14292 (h24192 s) (.inl rfl) (h24048 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14224] rfl e14287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24210 (s : Reads G) : Core.Check G.1 G.2 e14232 e14293 :=
  baseFull (.check_app e14231 e12647 e14292 e12783 e14291 e12783 e14293 (h24204 s) (.inl rfl) (h21076 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12647] rfl e14291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24211 (s : Reads G) : Core.Check G.1 G.2 e14238 e14227 :=
  baseFull (.check_fvar 10 e14227 ⟨by decide, by decide⟩)

private theorem h24213 (s : Reads G) : Core.Check G.1 G.2 e14239 e14279 :=
  baseFull (.check_app e14232 e14238 e14293 e14227 e14279 e14227 e14279 (h24210 s) (.inl rfl) (h24211 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14238] rfl e14279 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24215 (s : Reads G) : Core.Check G.1 G.2 e14240 e14265 :=
  baseFull (.check_app e14230 e14239 e14280 e14279 e14265 e14279 e14265 (h24181 s) (.inl rfl) (h24213 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14239] rfl e14265 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24217 (s : Reads G) : Core.Check G.1 G.2 e14241 e14266 :=
  baseFull (.check_app e14228 e14240 e14267 e14265 e14266 e14265 e14266 (h24147 s) (.inl rfl) (h24215 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14240] rfl e14266 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24219 (s : Reads G) : Core.Check G.1 G.2 e14236 e14294 :=
  baseFull (.check_lam e14227 e14235 e14241 e14266 e14266 e9 10 Level.zero (by decide) (by exact plugCorrect [e14238] rfl e14235 0 (by decide)) (h24052 s) (.inl rfl) (h24217 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24231 (s : Reads G) : Core.Check G.1 G.2 e13920 e14296 :=
  baseFull (.check_lam e12783 e13919 e14236 e14294 e14295 e9 9 Level.zero (by decide) (by exact plugCorrect [e14224] rfl e13919 0 (by decide)) (h23812 s) (.inl rfl) (h24219 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24248 (s : Reads G) : Core.Red G.1 G.2 e14219 e14299 :=
  baseFull (.red_beta e12774 e13768 e12584 e14299 (by exact plugCorrect [e12584] rfl e13768 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24264 (s : Reads G) : Core.Red G.1 G.2 e14304 e14258 :=
  baseFull (.red_beta e12783 e13772 e14257 e14258 (by exact plugCorrect [e14257] rfl e13772 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24267 (s : Reads G) : Core.DefEq G.1 G.2 e14304 e14258 true :=
  baseFull (.defeq_red e14304 e14258 e14258 true true false (h24264 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12712 [e4972,e12694,e12584,e14257] (Spine.spine_app _ e14257 _ [e4972,e12694,e12584] (Spine.spine_app _ e12584 _ [e4972,e12694] (Spine.spine_app _ e12694 _ [e4972] (Spine.spine_app _ e4972 _ [] (Spine.spine_head e12712 (fun _ _ h => nomatch h)))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24268 (s : Reads G) : Core.DefEq G.1 G.2 e14258 e14304 true :=
  baseFull (.defeq_symm e14258 e14304 true true (h24267 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24269 (s : Reads G) : Core.DefEq G.1 G.2 e14303 e14305 true :=
  baseFull (.defeq_pi e14302 e14302 e14258 e14304 e14258 e14304 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14306] rfl e14258 0 (by decide)) (by exact plugCorrect [e14306] rfl e14304 0 (by decide)) (fun _ => h24268 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h24270 (s : Reads G) : Core.DefEq G.1 G.2 e14299 e14296 true :=
  baseFull (.defeq_pi e12783 e12783 e14298 e14295 e14303 e14305 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14257] rfl e14298 0 (by decide)) (by exact plugCorrect [e14257] rfl e14295 0 (by decide)) (fun _ => h24269 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h24271 (s : Reads G) : Core.DefEq G.1 G.2 e14219 e14296 true :=
  baseFull (.defeq_red e14219 e14299 e14296 true true true (h24248 s) (fun _ => h24270 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24272 (s : Reads G) : Core.DefEq G.1 G.2 e14296 e14219 true :=
  baseFull (.defeq_symm e14296 e14219 true true (h24271 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24274 (s : Reads G) : Core.Check G.1 G.2 e13921 e14222 :=
  baseFull (.check_app e13770 e13920 e14223 e14219 e14222 e14296 e14222 (h24021 s) (.inl rfl) (h24231 s) (fun _ => h24272 s) (by exact plugCorrect [e13920] rfl e14222 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24280 (s : Reads G) : Core.Check G.1 G.2 e14164 e14309 :=
  baseFull (.check_app e13921 e14159 e14222 e12774 e14221 e12774 e14309 (h24274 s) (.inl rfl) (h23887 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14159] rfl e14221 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24297 (s : Reads G) : Core.Check G.1 G.2 e13242 e14315 :=
  baseFull (.check_app e1010 e12774 e7898 e9 e7897 e9 e14315 (h7129 s) (.inl rfl) (h23857 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12774] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24307 (s : Reads G) : Core.Check G.1 G.2 e14165 e14320 :=
  baseFull (.check_app e13242 e14159 e14315 e12774 e14314 e12774 e14320 (h24297 s) (.inl rfl) (h23887 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14159] rfl e14314 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24315 (s : Reads G) : Core.Check G.1 G.2 e14166 e14322 :=
  baseFull (.check_app e14165 e12584 e14320 e12774 e14319 e12780 e14322 (h24307 s) (.inl rfl) (h21042 s) (fun _ => h21051 s) (by exact plugCorrect [e12584] rfl e14319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24326 (s : Reads G) : Core.Check G.1 G.2 e13245 e14329 :=
  baseFull (.check_app e1025 e12774 e7921 e9 e7920 e9 e14329 (h7175 s) (.inl rfl) (h23857 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12774] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24335 (s : Reads G) : Core.Check G.1 G.2 e14167 e14334 :=
  baseFull (.check_app e13245 e14159 e14329 e12774 e14328 e12774 e14334 (h24326 s) (.inl rfl) (h23887 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14159] rfl e14328 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24341 (s : Reads G) : Core.Check G.1 G.2 e14168 e14336 :=
  baseFull (.check_app e14167 e12584 e14334 e12774 e14333 e12780 e14336 (h24335 s) (.inl rfl) (h21042 s) (fun _ => h21051 s) (by exact plugCorrect [e12584] rfl e14333 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24342 (s : Reads G) : Core.Check G.1 G.2 e14179 e14163 :=
  baseFull (.check_fvar 11 e14163 ⟨by decide, by decide⟩)

private theorem h24349 (s : Reads G) : Core.DefEq G.1 G.2 e14162 e14330 true :=
  baseFull (.defeq_app e14161 e12780 e14161 e12774 true true (fun h => (h rfl).elim) (fun _ => h21051 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12774,e14159,e12780]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12774,e14159,e12774]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h24354 (s : Reads G) : Core.DefEq G.1 G.2 e14163 e14335 true :=
  baseFull (.defeq_app e14162 e12584 e14330 e12584 true true (fun _ => h24349 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12774,e14159,e12780,e12584]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12774,e14159,e12774,e12584]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h24356 (s : Reads G) : Core.Check G.1 G.2 e14180 e14321 :=
  baseFull (.check_app e14168 e14179 e14336 e14335 e14321 e14163 e14321 (h24341 s) (.inl rfl) (h24342 s) (fun _ => h24354 s) (by exact plugCorrect [e14179] rfl e14321 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24358 (s : Reads G) : Core.Check G.1 G.2 e14181 e14307 :=
  baseFull (.check_app e14166 e14180 e14322 e14321 e14307 e14321 e14307 (h24315 s) (.inl rfl) (h24356 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14180] rfl e14307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24360 (s : Reads G) : Core.Check G.1 G.2 e14182 e14308 :=
  baseFull (.check_app e14164 e14181 e14309 e14307 e14308 e14307 e14308 (h24280 s) (.inl rfl) (h24358 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14181] rfl e14308 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24375 (s : Reads G) : Core.Red G.1 G.2 e14308 e14344 :=
  baseFull (.red_beta e12774 e13768 e14159 e14344 (by exact plugCorrect [e14159] rfl e13768 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24376 (s : Reads G) : Core.Check G.1 G.2 e14175 e14160 :=
  baseFull (.check_fvar 10 e14160 ⟨by decide, by decide⟩)

private theorem h24387 (s : Reads G) : Core.Check G.1 G.2 e14183 e14349 :=
  baseFull (.check_app e14182 e14175 e14308 e14160 e14343 e14160 e14349 (h24360 s) (.inr (h24375 s)) (h24376 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14175] rfl e14343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24389 (s : Reads G) : Core.Check G.1 G.2 e14177 e14350 :=
  baseFull (.check_lam e14163 e14176 e14183 e14349 e14349 e9 11 Level.zero (by decide) (by exact plugCorrect [e14179] rfl e14176 0 (by decide)) (h23904 s) (.inl rfl) (h24387 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24403 (s : Reads G) : Core.Check G.1 G.2 e14174 e14357 :=
  baseFull (.check_lam e14160 e14173 e14177 e14350 e14356 e9 10 Level.zero (by decide) (by exact plugCorrect [e14175] rfl e14173 0 (by decide)) (h23889 s) (.inl rfl) (h24389 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24433 (s : Reads G) : Core.Check G.1 G.2 e13927 e14368 :=
  baseFull (.check_lam e12774 e13926 e14174 e14357 e14367 e9 9 Level.zero (by decide) (by exact plugCorrect [e14159] rfl e13926 0 (by decide)) (h23857 s) (.inl rfl) (h24403 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24468 (s : Reads G) : Core.Red G.1 G.2 e14154 e14368 :=
  baseFull (.red_beta e1 e13761 e4972 e14368 (by exact plugCorrect [e4972] rfl e13761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24471 (s : Reads G) : Core.DefEq G.1 G.2 e14154 e14368 true :=
  baseFull (.defeq_red e14154 e14368 e14368 true true false (h24468 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e14368 [] (Spine.spine_head e14368 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24472 (s : Reads G) : Core.DefEq G.1 G.2 e14368 e14154 true :=
  baseFull (.defeq_symm e14368 e14154 true true (h24471 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24474 (s : Reads G) : Core.Check G.1 G.2 e13928 e14157 :=
  baseFull (.check_app e13763 e13927 e14158 e14154 e14157 e14368 e14157 (h23856 s) (.inl rfl) (h24433 s) (fun _ => h24472 s) (by exact plugCorrect [e13927] rfl e14157 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24480 (s : Reads G) : Core.Check G.1 G.2 e13929 e14371 :=
  baseFull (.check_app e13928 e8886 e14157 e1 e14156 e1 e14371 (h24474 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e14156 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24489 (s : Reads G) : Core.Check G.1 G.2 e13708 e14375 :=
  baseFull (.check_app e1052 e8886 e8026 e1 e8025 e1 e14375 (h7492 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e8025 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24497 (s : Reads G) : Core.Check G.1 G.2 e13709 e14376 :=
  baseFull (.check_app e13708 e4972 e14375 e1 e14374 e1 e14376 (h24489 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e14374 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24498 (s : Reads G) : Core.Check G.1 G.2 e14088 e13706 :=
  baseFull (.check_fvar 9 e13706 ⟨by decide, by decide⟩)

private theorem h24500 (s : Reads G) : Core.Check G.1 G.2 e14089 e14369 :=
  baseFull (.check_app e13709 e14088 e14376 e13706 e14369 e13706 e14369 (h24497 s) (.inl rfl) (h24498 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14088] rfl e14369 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24502 (s : Reads G) : Core.Check G.1 G.2 e14090 e14370 :=
  baseFull (.check_app e13929 e14089 e14371 e14369 e14370 e14369 e14370 (h24480 s) (.inl rfl) (h24500 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14089] rfl e14370 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24538 (s : Reads G) : Core.Red G.1 G.2 e14370 e14388 :=
  baseFull (.red_beta e1 e13761 e8886 e14388 (by exact plugCorrect [e8886] rfl e13761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24560 (s : Reads G) : Core.Check G.1 G.2 e14091 e14396 :=
  baseFull (.check_app e14090 e12756 e14370 e12737 e14387 e12737 e14396 (h24502 s) (.inr (h24538 s)) (h20998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12756] rfl e14387 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24571 (s : Reads G) : Core.Check G.1 G.2 e14092 e14400 :=
  baseFull (.check_app e14091 e12767 e14396 e12757 e14395 e12757 e14400 (h24560 s) (.inl rfl) (h21361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12767] rfl e14395 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24573 (s : Reads G) : Core.Check G.1 G.2 e13933 e14401 :=
  baseFull (.check_lam e13706 e13932 e14092 e14400 e14400 e9 9 Level.zero (by decide) (by exact plugCorrect [e14088] rfl e13932 0 (by decide)) (h23670 s) (.inl rfl) (h24571 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h24593 (s : Reads G) : Core.Red G.1 G.2 e14055 e14410 :=
  baseFull (.red_beta e1 e13893 e4972 e14410 (by exact plugCorrect [e4972] rfl e13893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24594 (s : Reads G) : Core.Red G.1 G.2 e14056 e14411 :=
  baseFull (.red_app e14055 e14410 e12584 (h24593 s) ⟨by decide, by decide⟩)

private theorem h24609 (s : Reads G) : Core.Red G.1 G.2 e14411 e14416 :=
  baseFull (.red_beta e12780 e14409 e12584 e14416 (by exact plugCorrect [e12584] rfl e14409 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24610 (s : Reads G) : Core.Red G.1 G.2 e14056 e14416 :=
  baseFull (.red_trans e14056 e14411 e14416 (h24594 s) (h24609 s) ⟨by decide, by decide⟩)

private theorem h24611 (s : Reads G) : Core.Red G.1 G.2 e14057 e14417 :=
  baseFull (.red_app e14056 e14416 e12647 (h24610 s) ⟨by decide, by decide⟩)

private theorem h24621 (s : Reads G) : Core.Red G.1 G.2 e14417 e14401 :=
  baseFull (.red_beta e12783 e14415 e12647 e14401 (by exact plugCorrect [e12647] rfl e14415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24622 (s : Reads G) : Core.Red G.1 G.2 e14057 e14401 :=
  baseFull (.red_trans e14057 e14417 e14401 (h24611 s) (h24621 s) ⟨by decide, by decide⟩)

private theorem h24625 (s : Reads G) : Core.DefEq G.1 G.2 e14057 e14401 true :=
  baseFull (.defeq_red e14057 e14401 e14401 true true false (h24622 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e14401 [] (Spine.spine_head e14401 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24626 (s : Reads G) : Core.DefEq G.1 G.2 e14401 e14057 true :=
  baseFull (.defeq_symm e14401 e14057 true true (h24625 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h24628 (s : Reads G) : Core.Check G.1 G.2 e13934 e14086 :=
  baseFull (.check_app e13898 e13933 e14087 e14057 e14086 e14401 e14086 (h23669 s) (.inl rfl) (h24573 s) (fun _ => h24626 s) (by exact plugCorrect [e13933] rfl e14086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24847 (s : Reads G) : Core.Check G.1 G.2 e14418 e1 :=
  baseFull (.check_fvar 10 e1 ⟨by decide, by decide⟩)

private theorem h24849 (s : Reads G) : Core.Check G.1 G.2 e14419 e9 :=
  baseFull (.check_app e12593 e14418 e28 e1 e9 e1 e9 (h21130 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24991 (s : Reads G) : Core.Check G.1 G.2 e14420 e14604 :=
  baseFull (.check_app e12640 e14418 e12685 e1 e12684 e1 e14604 (h20868 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h24992 (s : Reads G) : Core.Check G.1 G.2 e14531 e14419 :=
  baseFull (.check_fvar 11 e14419 ⟨by decide, by decide⟩)

private theorem h24994 (s : Reads G) : Core.Check G.1 G.2 e14532 e9 :=
  baseFull (.check_app e14420 e14531 e14604 e14419 e9 e14419 e9 (h24991 s) (.inl rfl) (h24992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14531] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25091 (s : Reads G) : Core.Check G.1 G.2 e14422 e14654 :=
  baseFull (.check_app e12633 e14418 e12563 e1 e12562 e1 e14654 (h20830 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e12562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25092 (s : Reads G) : Core.Check G.1 G.2 e14649 e4973 :=
  baseFull (.check_fvar 12 e4973 ⟨by decide, by decide⟩)

private theorem h25094 (s : Reads G) : Core.Check G.1 G.2 e14650 e14653 :=
  baseFull (.check_app e14422 e14649 e14654 e4973 e14653 e4973 e14653 (h25091 s) (.inl rfl) (h25092 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14649] rfl e14653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25095 (s : Reads G) : Core.Red G.1 G.2 e14652 e14655 :=
  baseFull (.red_app e12559 e12703 e14418 (h20853 s) ⟨by decide, by decide⟩)

private theorem h25096 (s : Reads G) : Core.Red G.1 G.2 e14655 e14656 :=
  baseFull (.red_app e12703 e12705 e14418 (h20855 s) ⟨by decide, by decide⟩)

private theorem h25097 (s : Reads G) : Core.Red G.1 G.2 e14656 e14419 :=
  baseFull (.red_app e12705 e12593 e14418 (h20857 s) ⟨by decide, by decide⟩)

private theorem h25100 (s : Reads G) : Core.DefEq G.1 G.2 e14656 e14419 true :=
  baseFull (.defeq_red e14656 e14419 e14419 true true false (h25097 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e14418]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25101 (s : Reads G) : Core.DefEq G.1 G.2 e14655 e14419 true :=
  baseFull (.defeq_red e14655 e14656 e14419 true true true (h25096 s) (fun _ => h25100 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25102 (s : Reads G) : Core.DefEq G.1 G.2 e14652 e14419 true :=
  baseFull (.defeq_red e14652 e14655 e14419 true true true (h25095 s) (fun _ => h25101 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25103 (s : Reads G) : Core.DefEq G.1 G.2 e14419 e14652 true :=
  baseFull (.defeq_symm e14419 e14652 true true (h25102 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25104 (s : Reads G) : Core.Check G.1 G.2 e14651 e9 :=
  baseFull (.check_app e14650 e14531 e14653 e14652 e9 e14419 e9 (h25094 s) (.inl rfl) (h24992 s) (fun _ => h25103 s) (by exact plugCorrect [e14531] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25105 (s : Reads G) : Core.Check G.1 G.2 e14534 e9 :=
  baseFull (.check_pi e4973 e14533 e14651 e9 e9 12 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14649] rfl e14533 0 (by decide)) (h61 s) (.inl rfl) (h25104 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25184 (s : Reads G) : Core.Check G.1 G.2 e14426 e1 :=
  baseFull (.check_app e37 e14418 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25186 (s : Reads G) : Core.Check G.1 G.2 e14427 e9 :=
  baseFull (.check_app e13682 e14426 e28 e1 e9 e1 e9 (h23544 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25213 (s : Reads G) : Core.Check G.1 G.2 e14428 e14708 :=
  baseFull (.check_app e899 e14426 e7731 e1 e7730 e1 e14708 (h6705 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e7730 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25260 (s : Reads G) : Core.Check G.1 G.2 e14709 e1 :=
  baseFull (.check_fvar 14 e1 ⟨by decide, by decide⟩)

private theorem h25262 (s : Reads G) : Core.Check G.1 G.2 e14710 e9 :=
  baseFull (.check_app e12559 e14709 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h25260 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14709] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25297 (s : Reads G) : Core.Check G.1 G.2 e14711 e14745 :=
  baseFull (.check_app e12640 e14709 e12685 e1 e12684 e1 e14745 (h20868 s) (.inl rfl) (h25260 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14709] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25298 (s : Reads G) : Core.Check G.1 G.2 e14730 e14710 :=
  baseFull (.check_fvar 15 e14710 ⟨by decide, by decide⟩)

private theorem h25299 (s : Reads G) : Core.Red G.1 G.2 e14710 e14746 :=
  baseFull (.red_app e12559 e12703 e14709 (h20853 s) ⟨by decide, by decide⟩)

private theorem h25300 (s : Reads G) : Core.Red G.1 G.2 e14746 e14747 :=
  baseFull (.red_app e12703 e12705 e14709 (h20855 s) ⟨by decide, by decide⟩)

private theorem h25301 (s : Reads G) : Core.Red G.1 G.2 e14747 e14744 :=
  baseFull (.red_app e12705 e12593 e14709 (h20857 s) ⟨by decide, by decide⟩)

private theorem h25304 (s : Reads G) : Core.DefEq G.1 G.2 e14747 e14744 true :=
  baseFull (.defeq_red e14747 e14744 e14744 true true false (h25301 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e14709]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25305 (s : Reads G) : Core.DefEq G.1 G.2 e14746 e14744 true :=
  baseFull (.defeq_red e14746 e14747 e14744 true true true (h25300 s) (fun _ => h25304 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25306 (s : Reads G) : Core.DefEq G.1 G.2 e14710 e14744 true :=
  baseFull (.defeq_red e14710 e14746 e14744 true true true (h25299 s) (fun _ => h25305 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25308 (s : Reads G) : Core.Check G.1 G.2 e14731 e9 :=
  baseFull (.check_app e14711 e14730 e14745 e14744 e9 e14710 e9 (h25297 s) (.inl rfl) (h25298 s) (fun _ => h25306 s) (by exact plugCorrect [e14730] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25327 (s : Reads G) : Core.Check G.1 G.2 e14713 e14755 :=
  baseFull (.check_app e846 e14710 e7671 e9 e7670 e9 e14755 (h6543 s) (.inl rfl) (h25262 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14710] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25329 (s : Reads G) : Core.Check G.1 G.2 e14732 e7669 :=
  baseFull (.check_app e14713 e14730 e14755 e14710 e7669 e14710 e7669 (h25327 s) (.inl rfl) (h25298 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14730] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25330 (s : Reads G) : Core.Check G.1 G.2 e14429 e9 :=
  baseFull (.check_app e12593 e14426 e28 e1 e9 e1 e9 (h21130 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25335 (s : Reads G) : Core.Check G.1 G.2 e14733 e14756 :=
  baseFull (.check_app e14732 e14429 e7669 e9 e842 e9 e14756 (h25329 s) (.inl rfl) (h25330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14429] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25341 (s : Reads G) : Core.Check G.1 G.2 e14431 e14757 :=
  baseFull (.check_app e12602 e14418 e12854 e1 e12853 e1 e14757 (h21224 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e12853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25343 (s : Reads G) : Core.Check G.1 G.2 e14535 e14429 :=
  baseFull (.check_app e14431 e14531 e14757 e14419 e14429 e14419 e14429 (h25341 s) (.inl rfl) (h24992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14531] rfl e14429 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25345 (s : Reads G) : Core.Check G.1 G.2 e14734 e9 :=
  baseFull (.check_app e14733 e14535 e14756 e14429 e9 e14429 e9 (h25335 s) (.inl rfl) (h25343 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14535] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25351 (s : Reads G) : Core.Check G.1 G.2 e14735 e14759 :=
  baseFull (.check_app e846 e14731 e7671 e9 e7670 e9 e14759 (h6543 s) (.inl rfl) (h25308 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14731] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25352 (s : Reads G) : Core.Check G.1 G.2 e14748 e14731 :=
  baseFull (.check_fvar 16 e14731 ⟨by decide, by decide⟩)

private theorem h25354 (s : Reads G) : Core.Check G.1 G.2 e14749 e7669 :=
  baseFull (.check_app e14735 e14748 e14759 e14731 e7669 e14731 e7669 (h25351 s) (.inl rfl) (h25352 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14748] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25360 (s : Reads G) : Core.Check G.1 G.2 e14434 e14756 :=
  baseFull (.check_app e12640 e14426 e12685 e1 e12684 e1 e14756 (h20868 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e12684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25361 (s : Reads G) : Core.Check G.1 G.2 e14537 e9 :=
  baseFull (.check_app e14434 e14535 e14756 e14429 e9 e14429 e9 (h25360 s) (.inl rfl) (h25343 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14535] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25366 (s : Reads G) : Core.Check G.1 G.2 e14750 e14760 :=
  baseFull (.check_app e14749 e14537 e7669 e9 e842 e9 e14760 (h25354 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25381 (s : Reads G) : Core.Check G.1 G.2 e14438 e14767 :=
  baseFull (.check_app e12656 e14418 e12879 e1 e12878 e1 e14767 (h21294 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e12878 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25391 (s : Reads G) : Core.Check G.1 G.2 e14539 e14770 :=
  baseFull (.check_app e14438 e14531 e14767 e14419 e14766 e14419 e14770 (h25381 s) (.inl rfl) (h24992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14531] rfl e14766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25392 (s : Reads G) : Core.Check G.1 G.2 e14605 e14532 :=
  baseFull (.check_fvar 12 e14532 ⟨by decide, by decide⟩)

private theorem h25394 (s : Reads G) : Core.Check G.1 G.2 e14606 e14769 :=
  baseFull (.check_app e14539 e14605 e14770 e14532 e14769 e14532 e14769 (h25391 s) (.inl rfl) (h25392 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14605] rfl e14769 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25395 (s : Reads G) : Core.Check G.1 G.2 e14657 e14534 :=
  baseFull (.check_fvar 13 e14534 ⟨by decide, by decide⟩)

private theorem h25406 (s : Reads G) : Core.Red G.1 G.2 e14761 e14773 :=
  baseFull (.red_beta e1 e12638 e14418 e14773 (by exact plugCorrect [e14418] rfl e12638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25407 (s : Reads G) : Core.Red G.1 G.2 e14768 e14774 :=
  baseFull (.red_app e14761 e14773 e14531 (h25406 s) ⟨by decide, by decide⟩)

private theorem h25412 (s : Reads G) : Core.Red G.1 G.2 e14774 e14534 :=
  baseFull (.red_beta e14652 e14772 e14531 e14534 (by exact plugCorrect [e14531] rfl e14772 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25413 (s : Reads G) : Core.Red G.1 G.2 e14768 e14534 :=
  baseFull (.red_trans e14768 e14774 e14534 (h25407 s) (h25412 s) ⟨by decide, by decide⟩)

private theorem h25416 (s : Reads G) : Core.DefEq G.1 G.2 e14768 e14534 true :=
  baseFull (.defeq_red e14768 e14534 e14534 true true false (h25413 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e14534 [] (Spine.spine_head e14534 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25417 (s : Reads G) : Core.DefEq G.1 G.2 e14534 e14768 true :=
  baseFull (.defeq_symm e14534 e14768 true true (h25416 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25419 (s : Reads G) : Core.Check G.1 G.2 e14658 e14537 :=
  baseFull (.check_app e14606 e14657 e14769 e14768 e14537 e14534 e14537 (h25394 s) (.inl rfl) (h25395 s) (fun _ => h25417 s) (by exact plugCorrect [e14657] rfl e14537 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25421 (s : Reads G) : Core.Check G.1 G.2 e14751 e9 :=
  baseFull (.check_app e14750 e14658 e14760 e14537 e9 e14537 e9 (h25366 s) (.inl rfl) (h25419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14658] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25434 (s : Reads G) : Core.Check G.1 G.2 e14722 e14778 :=
  baseFull (.check_app e12712 e14709 e12646 e1 e12645 e1 e14778 (h21025 s) (.inl rfl) (h25260 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14709] rfl e12645 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25436 (s : Reads G) : Core.Check G.1 G.2 e14723 e14777 :=
  baseFull (.check_app e14722 e12694 e14778 e4973 e14777 e4973 e14777 (h25434 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e14777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25439 (s : Reads G) : Core.Check G.1 G.2 e14739 e14779 :=
  baseFull (.check_app e14723 e14730 e14777 e14710 e14776 e14710 e14779 (h25436 s) (.inl rfl) (h25298 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14730] rfl e14776 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25441 (s : Reads G) : Core.Check G.1 G.2 e14752 e9 :=
  baseFull (.check_app e14739 e14748 e14779 e14731 e9 e14731 e9 (h25439 s) (.inl rfl) (h25352 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14748] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25442 (s : Reads G) : Core.Check G.1 G.2 e14753 e9 :=
  baseFull (.check_pi e14751 e14752 e14752 e9 e9 17 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14775] rfl e14752 0 (by decide)) (h25421 s) (.inl rfl) (h25441 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25443 (s : Reads G) : Core.Check G.1 G.2 e14754 e9 :=
  baseFull (.check_pi e14734 e14753 e14753 e9 e9 17 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14758] rfl e14753 0 (by decide)) (h25345 s) (.inl rfl) (h25442 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25444 (s : Reads G) : Core.Check G.1 G.2 e14743 e9 :=
  baseFull (.check_pi e14731 e14742 e14754 e9 e9 16 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14748] rfl e14742 0 (by decide)) (h25308 s) (.inl rfl) (h25443 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25445 (s : Reads G) : Core.Check G.1 G.2 e14729 e9 :=
  baseFull (.check_pi e14710 e14728 e14743 e9 e9 15 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14730] rfl e14728 0 (by decide)) (h25262 s) (.inl rfl) (h25444 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25447 (s : Reads G) : Core.Check G.1 G.2 e14664 e28 :=
  baseFull (.check_lam e1 e14663 e14729 e9 e9 e0 14 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14709] rfl e14663 0 (by decide)) (h1 s) (.inl rfl) (h25445 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25460 (s : Reads G) : Core.Check G.1 G.2 e14665 e14784 :=
  baseFull (.check_app e14428 e14664 e14708 e28 e14707 e28 e14784 (h25213 s) (.inl rfl) (h25447 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14664] rfl e14707 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25461 (s : Reads G) : Core.Check G.1 G.2 e14449 e9 :=
  baseFull (.check_app e12559 e14426 e28 e1 e9 e1 e9 (h20643 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25491 (s : Reads G) : Core.Check G.1 G.2 e14785 e14449 :=
  baseFull (.check_fvar 14 e14449 ⟨by decide, by decide⟩)

private theorem h25492 (s : Reads G) : Core.Red G.1 G.2 e14449 e14801 :=
  baseFull (.red_app e12559 e12703 e14426 (h20853 s) ⟨by decide, by decide⟩)

private theorem h25493 (s : Reads G) : Core.Red G.1 G.2 e14801 e14802 :=
  baseFull (.red_app e12703 e12705 e14426 (h20855 s) ⟨by decide, by decide⟩)

private theorem h25494 (s : Reads G) : Core.Red G.1 G.2 e14802 e14429 :=
  baseFull (.red_app e12705 e12593 e14426 (h20857 s) ⟨by decide, by decide⟩)

private theorem h25497 (s : Reads G) : Core.DefEq G.1 G.2 e14802 e14429 true :=
  baseFull (.defeq_red e14802 e14429 e14429 true true false (h25494 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4972,e14426]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25498 (s : Reads G) : Core.DefEq G.1 G.2 e14801 e14429 true :=
  baseFull (.defeq_red e14801 e14802 e14429 true true true (h25493 s) (fun _ => h25497 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25499 (s : Reads G) : Core.DefEq G.1 G.2 e14449 e14429 true :=
  baseFull (.defeq_red e14449 e14801 e14429 true true true (h25492 s) (fun _ => h25498 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25501 (s : Reads G) : Core.Check G.1 G.2 e14786 e9 :=
  baseFull (.check_app e14434 e14785 e14756 e14429 e9 e14449 e9 (h25360 s) (.inl rfl) (h25491 s) (fun _ => h25499 s) (by exact plugCorrect [e14785] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25512 (s : Reads G) : Core.Check G.1 G.2 e14451 e14806 :=
  baseFull (.check_app e846 e14449 e7671 e9 e7670 e9 e14806 (h6543 s) (.inl rfl) (h25461 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14449] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25514 (s : Reads G) : Core.Check G.1 G.2 e14787 e7669 :=
  baseFull (.check_app e14451 e14785 e14806 e14449 e7669 e14449 e7669 (h25512 s) (.inl rfl) (h25491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14785] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25515 (s : Reads G) : Core.Check G.1 G.2 e14788 e14756 :=
  baseFull (.check_app e14787 e14429 e7669 e9 e842 e9 e14756 (h25514 s) (.inl rfl) (h25330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14429] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25516 (s : Reads G) : Core.Check G.1 G.2 e14789 e9 :=
  baseFull (.check_app e14788 e14535 e14756 e14429 e9 e14429 e9 (h25515 s) (.inl rfl) (h25343 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14535] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25545 (s : Reads G) : Core.Check G.1 G.2 e14456 e14820 :=
  baseFull (.check_app e943 e14449 e7805 e9 e7804 e9 e14820 (h6891 s) (.inl rfl) (h25461 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14449] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25546 (s : Reads G) : Core.DefEq G.1 G.2 e14429 e14449 true :=
  baseFull (.defeq_symm e14429 e14449 true true (h25499 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25563 (s : Reads G) : Core.Check G.1 G.2 e14550 e14827 :=
  baseFull (.check_app e14456 e14535 e14820 e14449 e14819 e14429 e14827 (h25545 s) (.inl rfl) (h25343 s) (fun _ => h25546 s) (by exact plugCorrect [e14535] rfl e14819 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25593 (s : Reads G) : Core.Check G.1 G.2 e14828 e14841 :=
  baseFull (.check_app e846 e14786 e7671 e9 e7670 e9 e14841 (h6543 s) (.inl rfl) (h25501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14786] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25594 (s : Reads G) : Core.Check G.1 G.2 e14803 e14786 :=
  baseFull (.check_fvar 15 e14786 ⟨by decide, by decide⟩)

private theorem h25596 (s : Reads G) : Core.Check G.1 G.2 e14836 e7669 :=
  baseFull (.check_app e14828 e14803 e14841 e14786 e7669 e14786 e7669 (h25593 s) (.inl rfl) (h25594 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14803] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25597 (s : Reads G) : Core.Check G.1 G.2 e14837 e14760 :=
  baseFull (.check_app e14836 e14537 e7669 e9 e842 e9 e14760 (h25596 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25598 (s : Reads G) : Core.Check G.1 G.2 e14838 e9 :=
  baseFull (.check_app e14837 e14658 e14760 e14537 e9 e14537 e9 (h25597 s) (.inl rfl) (h25419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14658] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25612 (s : Reads G) : Core.Check G.1 G.2 e14468 e14845 :=
  baseFull (.check_app e12712 e14426 e12646 e1 e12645 e1 e14845 (h21025 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e12645 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25614 (s : Reads G) : Core.Check G.1 G.2 e14469 e14844 :=
  baseFull (.check_app e14468 e12694 e14845 e4973 e14844 e4973 e14844 (h25612 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e14844 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25617 (s : Reads G) : Core.Check G.1 G.2 e14832 e14846 :=
  baseFull (.check_app e14469 e14785 e14844 e14449 e14843 e14449 e14846 (h25614 s) (.inl rfl) (h25491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14785] rfl e14843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25619 (s : Reads G) : Core.Check G.1 G.2 e14839 e9 :=
  baseFull (.check_app e14832 e14803 e14846 e14786 e9 e14786 e9 (h25617 s) (.inl rfl) (h25594 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14803] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25620 (s : Reads G) : Core.Check G.1 G.2 e14840 e9 :=
  baseFull (.check_pi e14838 e14839 e14839 e9 e9 16 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14842] rfl e14839 0 (by decide)) (h25598 s) (.inl rfl) (h25619 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25621 (s : Reads G) : Core.Check G.1 G.2 e14835 e9 :=
  baseFull (.check_pi e14786 e14834 e14840 e9 e9 15 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e14803] rfl e14834 0 (by decide)) (h25501 s) (.inl rfl) (h25620 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h25623 (s : Reads G) : Core.Check G.1 G.2 e14669 e14812 :=
  baseFull (.check_lam e14449 e14668 e14835 e9 e9 e9 14 Level.zero (by decide) (by exact plugCorrect [e14785] rfl e14668 0 (by decide)) (h25461 s) (.inl rfl) (h25621 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25636 (s : Reads G) : Core.Check G.1 G.2 e14670 e14851 :=
  baseFull (.check_app e14550 e14669 e14827 e14812 e14826 e14812 e14851 (h25563 s) (.inl rfl) (h25623 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14669] rfl e14826 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25662 (s : Reads G) : Core.Check G.1 G.2 e14559 e14865 :=
  baseFull (.check_app e846 e14537 e7671 e9 e7670 e9 e14865 (h6543 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25663 (s : Reads G) : Core.Check G.1 G.2 e14852 e14537 :=
  baseFull (.check_fvar 14 e14537 ⟨by decide, by decide⟩)

private theorem h25665 (s : Reads G) : Core.Check G.1 G.2 e14853 e7669 :=
  baseFull (.check_app e14559 e14852 e14865 e14537 e7669 e14537 e7669 (h25662 s) (.inl rfl) (h25663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14852] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25666 (s : Reads G) : Core.Check G.1 G.2 e14854 e14760 :=
  baseFull (.check_app e14853 e14537 e7669 e9 e842 e9 e14760 (h25665 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25667 (s : Reads G) : Core.Check G.1 G.2 e14855 e9 :=
  baseFull (.check_app e14854 e14658 e14760 e14537 e9 e14537 e9 (h25666 s) (.inl rfl) (h25419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14658] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25694 (s : Reads G) : Core.Check G.1 G.2 e14563 e14877 :=
  baseFull (.check_app e943 e14537 e7805 e9 e7804 e9 e14877 (h6891 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e7804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25711 (s : Reads G) : Core.Check G.1 G.2 e14672 e14884 :=
  baseFull (.check_app e14563 e14658 e14877 e14537 e14876 e14537 e14884 (h25694 s) (.inl rfl) (h25419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14658] rfl e14876 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25721 (s : Reads G) : Core.Check G.1 G.2 e14565 e14760 :=
  baseFull (.check_app e14469 e14535 e14844 e14449 e14843 e14429 e14760 (h25614 s) (.inl rfl) (h25343 s) (fun _ => h25546 s) (by exact plugCorrect [e14535] rfl e14843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25722 (s : Reads G) : Core.Check G.1 G.2 e14885 e14537 :=
  baseFull (.check_fvar 12 e14537 ⟨by decide, by decide⟩)

private theorem h25724 (s : Reads G) : Core.Check G.1 G.2 e14886 e9 :=
  baseFull (.check_app e14565 e14885 e14760 e14537 e9 e14537 e9 (h25721 s) (.inl rfl) (h25722 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14885] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25726 (s : Reads G) : Core.Check G.1 G.2 e14567 e14760 :=
  baseFull (.check_lam e14537 e14566 e14886 e9 e9 e9 12 Level.zero (by decide) (by exact plugCorrect [e14885] rfl e14566 0 (by decide)) (h25361 s) (.inl rfl) (h25724 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25739 (s : Reads G) : Core.Check G.1 G.2 e14673 e14891 :=
  baseFull (.check_app e14672 e14567 e14884 e14760 e14883 e14760 e14891 (h25711 s) (.inl rfl) (h25726 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14567] rfl e14883 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25740 (s : Reads G) : Core.Check G.1 G.2 e13940 e12726 :=
  baseFull (.check_fvar 9 e12726 ⟨by decide, by decide⟩)

private theorem h25755 (s : Reads G) : Core.Check G.1 G.2 e13941 e14898 :=
  baseFull (.check_app e13940 e12694 e12726 e4973 e12725 e4973 e14898 (h25740 s) (.inl rfl) (h20834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12694] rfl e12725 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25771 (s : Reads G) : Core.Check G.1 G.2 e14488 e14906 :=
  baseFull (.check_app e13941 e14418 e14898 e1 e14897 e1 e14906 (h25755 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e14897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25783 (s : Reads G) : Core.Check G.1 G.2 e14569 e14911 :=
  baseFull (.check_app e14488 e14531 e14906 e14419 e14905 e14419 e14911 (h25771 s) (.inl rfl) (h24992 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14531] rfl e14905 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25792 (s : Reads G) : Core.Check G.1 G.2 e14624 e14914 :=
  baseFull (.check_app e14569 e14605 e14911 e14532 e14910 e14532 e14914 (h25783 s) (.inl rfl) (h25392 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14605] rfl e14910 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25798 (s : Reads G) : Core.Check G.1 G.2 e14674 e14915 :=
  baseFull (.check_app e14624 e14657 e14914 e14534 e14913 e14534 e14915 (h25792 s) (.inl rfl) (h25395 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14657] rfl e14913 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25802 (s : Reads G) : Core.Red G.1 G.2 e14887 e14915 :=
  baseFull (.red_beta e14537 e14566 e14658 e14915 (by exact plugCorrect [e14658] rfl e14566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25808 (s : Reads G) : Core.DefEq G.1 G.2 e14887 e14915 true :=
  baseFull (.defeq_red e14887 e14915 e14915 true true false (h25802 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12712 [e14426,e12694,e14535,e14658] (Spine.spine_app _ e14658 _ [e14426,e12694,e14535] (Spine.spine_app _ e14535 _ [e14426,e12694] (Spine.spine_app _ e12694 _ [e14426] (Spine.spine_app _ e14426 _ [] (Spine.spine_head e12712 (fun _ _ h => nomatch h)))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25809 (s : Reads G) : Core.DefEq G.1 G.2 e14915 e14887 true :=
  baseFull (.defeq_symm e14915 e14887 true true (h25808 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25811 (s : Reads G) : Core.Check G.1 G.2 e14675 e14890 :=
  baseFull (.check_app e14673 e14674 e14891 e14887 e14890 e14915 e14890 (h25739 s) (.inl rfl) (h25798 s) (fun _ => h25809 s) (by exact plugCorrect [e14674] rfl e14890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25817 (s : Reads G) : Core.Check G.1 G.2 e14856 e14918 :=
  baseFull (.check_app e14675 e14852 e14890 e14537 e14889 e14537 e14918 (h25811 s) (.inl rfl) (h25663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14852] rfl e14889 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25834 (s : Reads G) : Core.Check G.1 G.2 e14574 e14924 :=
  baseFull (.check_app e1010 e14537 e7898 e9 e7897 e9 e14924 (h7129 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25843 (s : Reads G) : Core.Check G.1 G.2 e14857 e14929 :=
  baseFull (.check_app e14574 e14852 e14924 e14537 e14923 e14537 e14929 (h25834 s) (.inl rfl) (h25663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14852] rfl e14923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25851 (s : Reads G) : Core.Check G.1 G.2 e14858 e14931 :=
  baseFull (.check_app e14857 e14658 e14929 e14537 e14928 e14537 e14931 (h25843 s) (.inl rfl) (h25419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14658] rfl e14928 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25862 (s : Reads G) : Core.Check G.1 G.2 e14577 e14939 :=
  baseFull (.check_app e1025 e14537 e7921 e9 e7920 e9 e14939 (h7175 s) (.inl rfl) (h25361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14537] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25874 (s : Reads G) : Core.Check G.1 G.2 e14859 e14943 :=
  baseFull (.check_app e14577 e14852 e14939 e14537 e14938 e14537 e14943 (h25862 s) (.inl rfl) (h25663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14852] rfl e14938 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25880 (s : Reads G) : Core.Check G.1 G.2 e14860 e14944 :=
  baseFull (.check_app e14859 e14658 e14943 e14537 e14942 e14537 e14944 (h25874 s) (.inl rfl) (h25419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14658] rfl e14942 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25881 (s : Reads G) : Core.Check G.1 G.2 e14866 e14855 :=
  baseFull (.check_fvar 15 e14855 ⟨by decide, by decide⟩)

private theorem h25883 (s : Reads G) : Core.Check G.1 G.2 e14867 e14930 :=
  baseFull (.check_app e14860 e14866 e14944 e14855 e14930 e14855 e14930 (h25880 s) (.inl rfl) (h25881 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14866] rfl e14930 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25885 (s : Reads G) : Core.Check G.1 G.2 e14868 e14916 :=
  baseFull (.check_app e14858 e14867 e14931 e14930 e14916 e14930 e14916 (h25851 s) (.inl rfl) (h25883 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14867] rfl e14916 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25887 (s : Reads G) : Core.Check G.1 G.2 e14869 e14917 :=
  baseFull (.check_app e14856 e14868 e14918 e14916 e14917 e14916 e14917 (h25817 s) (.inl rfl) (h25885 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14868] rfl e14917 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25889 (s : Reads G) : Core.Check G.1 G.2 e14864 e14945 :=
  baseFull (.check_lam e14855 e14863 e14869 e14917 e14917 e9 15 Level.zero (by decide) (by exact plugCorrect [e14866] rfl e14863 0 (by decide)) (h25667 s) (.inl rfl) (h25887 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25901 (s : Reads G) : Core.Check G.1 G.2 e14683 e14947 :=
  baseFull (.check_lam e14537 e14682 e14864 e14945 e14946 e9 14 Level.zero (by decide) (by exact plugCorrect [e14852] rfl e14682 0 (by decide)) (h25361 s) (.inl rfl) (h25889 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h25918 (s : Reads G) : Core.Red G.1 G.2 e14847 e14950 :=
  baseFull (.red_beta e14449 e14668 e14535 e14950 (by exact plugCorrect [e14535] rfl e14668 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25927 (s : Reads G) : Core.Red G.1 G.2 e14917 e14951 :=
  baseFull (.red_beta e14537 e14566 e14852 e14951 (by exact plugCorrect [e14852] rfl e14566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25930 (s : Reads G) : Core.DefEq G.1 G.2 e14917 e14951 true :=
  baseFull (.defeq_red e14917 e14951 e14951 true true false (h25927 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12712 [e14426,e12694,e14535,e14852] (Spine.spine_app _ e14852 _ [e14426,e12694,e14535] (Spine.spine_app _ e14535 _ [e14426,e12694] (Spine.spine_app _ e12694 _ [e14426] (Spine.spine_app _ e14426 _ [] (Spine.spine_head e12712 (fun _ _ h => nomatch h)))))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25931 (s : Reads G) : Core.DefEq G.1 G.2 e14951 e14917 true :=
  baseFull (.defeq_symm e14951 e14917 true true (h25930 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25932 (s : Reads G) : Core.DefEq G.1 G.2 e14952 e14945 true :=
  baseFull (.defeq_pi e14855 e14855 e14951 e14917 e14951 e14917 15 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14866] rfl e14951 0 (by decide)) (by exact plugCorrect [e14866] rfl e14917 0 (by decide)) (fun _ => h25931 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25933 (s : Reads G) : Core.DefEq G.1 G.2 e14950 e14947 true :=
  baseFull (.defeq_pi e14537 e14537 e14949 e14946 e14952 e14945 14 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14852] rfl e14949 0 (by decide)) (by exact plugCorrect [e14852] rfl e14946 0 (by decide)) (fun _ => h25932 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h25934 (s : Reads G) : Core.DefEq G.1 G.2 e14847 e14947 true :=
  baseFull (.defeq_red e14847 e14950 e14947 true true true (h25918 s) (fun _ => h25933 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25935 (s : Reads G) : Core.DefEq G.1 G.2 e14947 e14847 true :=
  baseFull (.defeq_symm e14947 e14847 true true (h25934 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h25937 (s : Reads G) : Core.Check G.1 G.2 e14684 e14850 :=
  baseFull (.check_app e14670 e14683 e14851 e14847 e14850 e14947 e14850 (h25636 s) (.inl rfl) (h25901 s) (fun _ => h25935 s) (by exact plugCorrect [e14683] rfl e14850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25943 (s : Reads G) : Core.Check G.1 G.2 e14790 e14955 :=
  baseFull (.check_app e14684 e14785 e14850 e14449 e14849 e14449 e14955 (h25937 s) (.inl rfl) (h25491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14785] rfl e14849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25960 (s : Reads G) : Core.Check G.1 G.2 e14507 e14961 :=
  baseFull (.check_app e1010 e14449 e7898 e9 e7897 e9 e14961 (h7129 s) (.inl rfl) (h25461 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14449] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25969 (s : Reads G) : Core.Check G.1 G.2 e14791 e14966 :=
  baseFull (.check_app e14507 e14785 e14961 e14449 e14960 e14449 e14966 (h25960 s) (.inl rfl) (h25491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14785] rfl e14960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25977 (s : Reads G) : Core.Check G.1 G.2 e14792 e14968 :=
  baseFull (.check_app e14791 e14535 e14966 e14449 e14965 e14429 e14968 (h25969 s) (.inl rfl) (h25343 s) (fun _ => h25546 s) (by exact plugCorrect [e14535] rfl e14965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25988 (s : Reads G) : Core.Check G.1 G.2 e14510 e14975 :=
  baseFull (.check_app e1025 e14449 e7921 e9 e7920 e9 e14975 (h7175 s) (.inl rfl) (h25461 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14449] rfl e7920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h25997 (s : Reads G) : Core.Check G.1 G.2 e14793 e14980 :=
  baseFull (.check_app e14510 e14785 e14975 e14449 e14974 e14449 e14980 (h25988 s) (.inl rfl) (h25491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14785] rfl e14974 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26003 (s : Reads G) : Core.Check G.1 G.2 e14794 e14982 :=
  baseFull (.check_app e14793 e14535 e14980 e14449 e14979 e14429 e14982 (h25997 s) (.inl rfl) (h25343 s) (fun _ => h25546 s) (by exact plugCorrect [e14535] rfl e14979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26004 (s : Reads G) : Core.Check G.1 G.2 e14807 e14789 :=
  baseFull (.check_fvar 16 e14789 ⟨by decide, by decide⟩)

private theorem h26011 (s : Reads G) : Core.DefEq G.1 G.2 e14788 e14976 true :=
  baseFull (.defeq_app e14787 e14429 e14787 e14449 true true (fun h => (h rfl).elim) (fun _ => h25546 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e14449,e14785,e14429]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e14449,e14785,e14449]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26016 (s : Reads G) : Core.DefEq G.1 G.2 e14789 e14981 true :=
  baseFull (.defeq_app e14788 e14535 e14976 e14535 true true (fun _ => h26011 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e14449,e14785,e14429,e14535]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e14449,e14785,e14449,e14535]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26018 (s : Reads G) : Core.Check G.1 G.2 e14808 e14967 :=
  baseFull (.check_app e14794 e14807 e14982 e14981 e14967 e14789 e14967 (h26003 s) (.inl rfl) (h26004 s) (fun _ => h26016 s) (by exact plugCorrect [e14807] rfl e14967 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26020 (s : Reads G) : Core.Check G.1 G.2 e14809 e14953 :=
  baseFull (.check_app e14792 e14808 e14968 e14967 e14953 e14967 e14953 (h25977 s) (.inl rfl) (h26018 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14808] rfl e14953 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26022 (s : Reads G) : Core.Check G.1 G.2 e14810 e14954 :=
  baseFull (.check_app e14790 e14809 e14955 e14953 e14954 e14953 e14954 (h25943 s) (.inl rfl) (h26020 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14809] rfl e14954 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26023 (s : Reads G) : Core.Red G.1 G.2 e14954 e14835 :=
  baseFull (.red_beta e14449 e14668 e14785 e14835 (by exact plugCorrect [e14785] rfl e14668 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26024 (s : Reads G) : Core.Check G.1 G.2 e14811 e14840 :=
  baseFull (.check_app e14810 e14803 e14954 e14786 e14834 e14786 e14840 (h26022 s) (.inr (h26023 s)) (h25594 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14803] rfl e14834 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26026 (s : Reads G) : Core.Check G.1 G.2 e14805 e14983 :=
  baseFull (.check_lam e14789 e14804 e14811 e14840 e14840 e9 16 Level.zero (by decide) (by exact plugCorrect [e14807] rfl e14804 0 (by decide)) (h25516 s) (.inl rfl) (h26024 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26040 (s : Reads G) : Core.Check G.1 G.2 e14800 e14990 :=
  baseFull (.check_lam e14786 e14799 e14805 e14983 e14989 e9 15 Level.zero (by decide) (by exact plugCorrect [e14803] rfl e14799 0 (by decide)) (h25501 s) (.inl rfl) (h26026 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26070 (s : Reads G) : Core.Check G.1 G.2 e14690 e15001 :=
  baseFull (.check_lam e14449 e14689 e14800 e14990 e15000 e9 14 Level.zero (by decide) (by exact plugCorrect [e14785] rfl e14689 0 (by decide)) (h25461 s) (.inl rfl) (h26040 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26111 (s : Reads G) : Core.Red G.1 G.2 e14780 e15001 :=
  baseFull (.red_beta e1 e14663 e14426 e15001 (by exact plugCorrect [e14426] rfl e14663 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26114 (s : Reads G) : Core.DefEq G.1 G.2 e14780 e15001 true :=
  baseFull (.defeq_red e14780 e15001 e15001 true true false (h26111 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15001 [] (Spine.spine_head e15001 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26115 (s : Reads G) : Core.DefEq G.1 G.2 e15001 e14780 true :=
  baseFull (.defeq_symm e15001 e14780 true true (h26114 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26117 (s : Reads G) : Core.Check G.1 G.2 e14691 e14783 :=
  baseFull (.check_app e14665 e14690 e14784 e14780 e14783 e15001 e14783 (h25460 s) (.inl rfl) (h26070 s) (fun _ => h26115 s) (by exact plugCorrect [e14690] rfl e14783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26123 (s : Reads G) : Core.Check G.1 G.2 e14692 e15004 :=
  baseFull (.check_app e14691 e8886 e14783 e1 e14782 e1 e15004 (h26117 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e14782 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26131 (s : Reads G) : Core.Check G.1 G.2 e14522 e15005 :=
  baseFull (.check_app e13708 e14426 e14375 e1 e14374 e1 e15005 (h24489 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e14374 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26132 (s : Reads G) : Core.Check G.1 G.2 e14697 e14427 :=
  baseFull (.check_fvar 14 e14427 ⟨by decide, by decide⟩)

private theorem h26134 (s : Reads G) : Core.Check G.1 G.2 e14698 e15002 :=
  baseFull (.check_app e14522 e14697 e15005 e14427 e15002 e14427 e15002 (h26131 s) (.inl rfl) (h26132 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14697] rfl e15002 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26136 (s : Reads G) : Core.Check G.1 G.2 e14699 e15003 :=
  baseFull (.check_app e14692 e14698 e15004 e15002 e15003 e15002 e15003 (h26123 s) (.inl rfl) (h26134 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14698] rfl e15003 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26149 (s : Reads G) : Core.Red G.1 G.2 e15003 e15013 :=
  baseFull (.red_beta e1 e14663 e8886 e15013 (by exact plugCorrect [e8886] rfl e14663 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26161 (s : Reads G) : Core.Check G.1 G.2 e14700 e15020 :=
  baseFull (.check_app e14699 e12756 e15003 e12737 e15012 e12737 e15020 (h26136 s) (.inr (h26149 s)) (h20998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12756] rfl e15012 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26169 (s : Reads G) : Core.Check G.1 G.2 e14701 e15024 :=
  baseFull (.check_app e14700 e12767 e15020 e12757 e15019 e12757 e15024 (h26161 s) (.inl rfl) (h21361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12767] rfl e15019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26171 (s : Reads G) : Core.Check G.1 G.2 e14696 e15025 :=
  baseFull (.check_lam e14427 e14695 e14701 e15024 e15024 e9 14 Level.zero (by decide) (by exact plugCorrect [e14697] rfl e14695 0 (by decide)) (h25186 s) (.inl rfl) (h26169 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26183 (s : Reads G) : Core.Check G.1 G.2 e14648 e15031 :=
  baseFull (.check_lam e14534 e14647 e14696 e15025 e15030 e9 13 Level.zero (by decide) (by exact plugCorrect [e14657] rfl e14647 0 (by decide)) (h25105 s) (.inl rfl) (h26171 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26199 (s : Reads G) : Core.Check G.1 G.2 e14603 e15039 :=
  baseFull (.check_lam e14532 e14602 e14648 e15031 e15038 e9 12 Level.zero (by decide) (by exact plugCorrect [e14605] rfl e14602 0 (by decide)) (h24994 s) (.inl rfl) (h26183 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26234 (s : Reads G) : Core.Check G.1 G.2 e14530 e15054 :=
  baseFull (.check_lam e14419 e14529 e14603 e15039 e15053 e9 11 Level.zero (by decide) (by exact plugCorrect [e14531] rfl e14529 0 (by decide)) (h24849 s) (.inl rfl) (h26199 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26295 (s : Reads G) : Core.Check G.1 G.2 e13967 e15075 :=
  baseFull (.check_lam e1 e13966 e14530 e15054 e15074 e0 10 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14418] rfl e13966 0 (by decide)) (h1 s) (.inl rfl) (h26234 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26433 (s : Reads G) : Core.Red G.1 G.2 e15101 e15148 :=
  baseFull (.red_beta e1 e12638 e8049 e15148 (by exact plugCorrect [e8049] rfl e12638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26434 (s : Reads G) : Core.Red G.1 G.2 e15128 e15149 :=
  baseFull (.red_app e15101 e15148 e14032 (h26433 s) ⟨by decide, by decide⟩)

private theorem h26439 (s : Reads G) : Core.Red G.1 G.2 e15149 e15114 :=
  baseFull (.red_beta e15145 e15147 e14032 e15114 (by exact plugCorrect [e14032] rfl e15147 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26440 (s : Reads G) : Core.Red G.1 G.2 e15128 e15114 :=
  baseFull (.red_trans e15128 e15149 e15114 (h26434 s) (h26439 s) ⟨by decide, by decide⟩)

private theorem h26443 (s : Reads G) : Core.DefEq G.1 G.2 e15128 e15114 true :=
  baseFull (.defeq_red e15128 e15114 e15114 true true false (h26440 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15114 [] (Spine.spine_head e15114 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26444 (s : Reads G) : Core.DefEq G.1 G.2 e15114 e15128 true :=
  baseFull (.defeq_symm e15114 e15128 true true (h26443 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26486 (s : Reads G) : Core.Red G.1 G.2 e15103 e15166 :=
  baseFull (.red_beta e1 e13893 e8055 e15166 (by exact plugCorrect [e8055] rfl e13893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26487 (s : Reads G) : Core.Red G.1 G.2 e15129 e15167 :=
  baseFull (.red_app e15103 e15166 e15115 (h26486 s) ⟨by decide, by decide⟩)

private theorem h26508 (s : Reads G) : Core.Red G.1 G.2 e15167 e15172 :=
  baseFull (.red_beta e15081 e15165 e15115 e15172 (by exact plugCorrect [e15115] rfl e15165 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26509 (s : Reads G) : Core.Red G.1 G.2 e15129 e15172 :=
  baseFull (.red_trans e15129 e15167 e15172 (h26487 s) (h26508 s) ⟨by decide, by decide⟩)

private theorem h26510 (s : Reads G) : Core.Red G.1 G.2 e15156 e15173 :=
  baseFull (.red_app e15129 e15172 e15151 (h26509 s) ⟨by decide, by decide⟩)

private theorem h26521 (s : Reads G) : Core.Red G.1 G.2 e15173 e15155 :=
  baseFull (.red_beta e15117 e15171 e15151 e15155 (by exact plugCorrect [e15151] rfl e15171 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26522 (s : Reads G) : Core.Red G.1 G.2 e15156 e15155 :=
  baseFull (.red_trans e15156 e15173 e15155 (h26510 s) (h26521 s) ⟨by decide, by decide⟩)

private theorem h26525 (s : Reads G) : Core.DefEq G.1 G.2 e15156 e15155 true :=
  baseFull (.defeq_red e15156 e15155 e15155 true true false (h26522 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e15155 [] (Spine.spine_head e15155 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26526 (s : Reads G) : Core.DefEq G.1 G.2 e15155 e15156 true :=
  baseFull (.defeq_symm e15155 e15156 true true (h26525 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h26527 (s : Reads G) : Core.DefEq G.1 G.2 e15141 e15144 true :=
  baseFull (.defeq_pi e15114 e15128 e15140 e15143 e15155 e15156 11 true true (fun _ => h26444 s) (by decide) (by decide) (by exact plugCorrect [e15150] rfl e15140 0 (by decide)) (by exact plugCorrect [e15150] rfl e15143 0 (by decide)) (fun _ => h26526 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26528 (s : Reads G) : Core.DefEq G.1 G.2 e15127 e15134 true :=
  baseFull (.defeq_pi e14033 e14033 e15126 e15133 e15141 e15144 10 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14042] rfl e15126 0 (by decide)) (by exact plugCorrect [e14042] rfl e15133 0 (by decide)) (fun _ => h26527 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26529 (s : Reads G) : Core.DefEq G.1 G.2 e15100 e15112 true :=
  baseFull (.defeq_pi e14018 e14018 e15099 e15111 e15127 e15134 9 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14032] rfl e15099 0 (by decide)) (by exact plugCorrect [e14032] rfl e15111 0 (by decide)) (fun _ => h26528 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26530 (s : Reads G) : Core.DefEq G.1 G.2 e15075 e14064 true :=
  baseFull (.defeq_pi e1 e1 e15074 e14063 e15100 e15112 8 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8049] rfl e15074 0 (by decide)) (by exact plugCorrect [e8049] rfl e14063 0 (by decide)) (fun _ => h26529 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26532 (s : Reads G) : Core.Check G.1 G.2 e13968 e14085 :=
  baseFull (.check_app e13934 e13967 e14086 e14064 e14085 e15075 e14085 (h24628 s) (.inl rfl) (h26295 s) (fun _ => h26530 s) (by exact plugCorrect [e13967] rfl e14085 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26552 (s : Reads G) : Core.Red G.1 G.2 e14073 e15183 :=
  baseFull (.red_beta e1 e13893 e8886 e15183 (by exact plugCorrect [e8886] rfl e13893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26553 (s : Reads G) : Core.Red G.1 G.2 e14080 e15184 :=
  baseFull (.red_app e14073 e15183 e12756 (h26552 s) ⟨by decide, by decide⟩)

private theorem h26565 (s : Reads G) : Core.Red G.1 G.2 e15184 e15191 :=
  baseFull (.red_beta e12763 e15182 e12756 e15191 (by exact plugCorrect [e12756] rfl e15182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26566 (s : Reads G) : Core.Red G.1 G.2 e14080 e15191 :=
  baseFull (.red_trans e14080 e15184 e15191 (h26553 s) (h26565 s) ⟨by decide, by decide⟩)

private theorem h26567 (s : Reads G) : Core.Red G.1 G.2 e14085 e15192 :=
  baseFull (.red_app e14080 e15191 e12767 (h26566 s) ⟨by decide, by decide⟩)

private theorem h26576 (s : Reads G) : Core.Red G.1 G.2 e15192 e15196 :=
  baseFull (.red_beta e12757 e15190 e12767 e15196 (by exact plugCorrect [e12767] rfl e15190 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26577 (s : Reads G) : Core.Red G.1 G.2 e14085 e15196 :=
  baseFull (.red_trans e14085 e15192 e15196 (h26567 s) (h26576 s) ⟨by decide, by decide⟩)

private theorem h26581 (s : Reads G) : Core.Check G.1 G.2 e13729 e15174 :=
  baseFull (.check_app e1250 e8886 e8811 e1 e3007 e1 e15174 (h9467 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e3007 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26583 (s : Reads G) : Core.Check G.1 G.2 e13969 e15195 :=
  baseFull (.check_app e13968 e13729 e14085 e15174 e15195 e15174 e15195 (h26532 s) (.inr (h26577 s)) (h26581 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13729] rfl e15195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26592 (s : Reads G) : Core.Check G.1 G.2 e13731 e15200 :=
  baseFull (.check_app e1259 e12737 e8817 e9 e8816 e9 e15200 (h9480 s) (.inl rfl) (h20978 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12737] rfl e8816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26598 (s : Reads G) : Core.Check G.1 G.2 e13878 e15202 :=
  baseFull (.check_app e13731 e12756 e15200 e12737 e15199 e12737 e15202 (h26592 s) (.inl rfl) (h20998 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12756] rfl e15199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26605 (s : Reads G) : Core.DefEq G.1 G.2 e15201 e15175 true :=
  baseFull (.defeq_app e13847 e12737 e13847 e12763 true true (fun h => (h rfl).elim) (fun _ => h21006 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12737,e12756,e12737]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12737,e12756,e12763]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26610 (s : Reads G) : Core.DefEq G.1 G.2 e15202 e15185 true :=
  baseFull (.defeq_app e15201 e12756 e15175 e12756 true true (fun _ => h26605 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12737,e12756,e12737,e12756]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e12737,e12756,e12763,e12756]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h26612 (s : Reads G) : Core.Check G.1 G.2 e13970 e15194 :=
  baseFull (.check_app e13969 e13878 e15195 e15185 e15194 e15202 e15194 (h26583 s) (.inl rfl) (h26598 s) (fun _ => h26610 s) (by exact plugCorrect [e13878] rfl e15194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26621 (s : Reads G) : Core.Check G.1 G.2 e13880 e15206 :=
  baseFull (.check_app e1259 e12757 e8817 e9 e8816 e9 e15206 (h9480 s) (.inl rfl) (h21008 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12757] rfl e8816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26628 (s : Reads G) : Core.Check G.1 G.2 e13911 e15193 :=
  baseFull (.check_app e13880 e12767 e15206 e12757 e15205 e12757 e15193 (h26621 s) (.inl rfl) (h21361 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12767] rfl e15205 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26630 (s : Reads G) : Core.Check G.1 G.2 e13971 e12768 :=
  baseFull (.check_app e13970 e13911 e15194 e15193 e12768 e15193 e12768 (h26612 s) (.inl rfl) (h26628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13911] rfl e12768 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h26632 (s : Reads G) : Core.Check G.1 G.2 e13939 e12769 :=
  baseFull (.check_lam e12726 e13938 e13971 e12768 e12768 e9 9 Level.zero (by decide) (by exact plugCorrect [e13940] rfl e13938 0 (by decide)) (h21349 s) (.inl rfl) (h26630 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26634 (s : Reads G) : Core.Check G.1 G.2 e13914 e12770 :=
  baseFull (.check_lam e12717 e13913 e13939 e12769 e12769 e9 8 Level.zero (by decide) (by exact plugCorrect [e12789] rfl e13913 0 (by decide)) (h21079 s) (.inl rfl) (h26632 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26642 (s : Reads G) : Core.Check G.1 G.2 e13885 e12762 :=
  baseFull (.check_lam e12757 e13884 e13914 e12770 e12761 e9 7 Level.zero (by decide) (by exact plugCorrect [e12767] rfl e13884 0 (by decide)) (h21008 s) (.inl rfl) (h26634 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26656 (s : Reads G) : Core.Check G.1 G.2 e13846 e12755 :=
  baseFull (.check_lam e12737 e13845 e13885 e12762 e12754 e9 6 Level.zero (by decide) (by exact plugCorrect [e12756] rfl e13845 0 (by decide)) (h20978 s) (.inl rfl) (h26642 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26672 (s : Reads G) : Core.Check G.1 G.2 e13742 e12748 :=
  baseFull (.check_lam e4973 e13741 e13846 e12755 e12747 e9 5 Level.zero (by decide) (by exact plugCorrect [e12694] rfl e13741 0 (by decide)) (h61 s) (.inl rfl) (h26656 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26698 (s : Reads G) : Core.Check G.1 G.2 e13681 e12736 :=
  baseFull (.check_lam e1 e13680 e13742 e12748 e12735 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8886] rfl e13680 0 (by decide)) (h1 s) (.inl rfl) (h26672 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26748 (s : Reads G) : Core.Check G.1 G.2 e13574 e12673 :=
  baseFull (.check_lam e12646 e13573 e13681 e12736 e12672 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12712] rfl e13573 0 (by decide)) (h20886 s) (.inl rfl) (h26698 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h26879 (s : Reads G) : Core.Check G.1 G.2 e13412 e12628 :=
  baseFull (.check_lam e12563 e13411 e13574 e12673 e12627 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12633] rfl e13411 0 (by decide)) (h20648 s) (.inl rfl) (h26748 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27043 (s : Reads G) : Core.Check G.1 G.2 e13123 e12558 :=
  baseFull (.check_lam e1 e13122 e13412 e12628 e12557 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e13122 0 (by decide)) (h1 s) (.inl rfl) (h26879 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h27161 (s : Reads G) : Core.Check G.1 G.2 e2689 e2315 :=
  baseFull (.check_lam e1 e2688 e13123 e12558 e2314 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e2688 0 (by decide)) (h1 s) (.inl rfl) (h27043 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2315
def declValue : Expr := e2689
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "le_trans") "match_1_10"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h21373 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h27161 s,.inl rfl⟩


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
  | 967 => (ConLeche.Name.str .anonymous "eq_of_heq")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 982).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 982)) := by decide

end VLean.TermAdmission.NatProof_privateInitPrelude0NatLe_transMatch_1_10

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProof_privateInitPrelude0NatSub_ltMatch_1_1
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
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4974 : Expr := (Expr.app e37 e4972)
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
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e8049 : Expr := (Expr.fvar 8 e1)
private abbrev e8055 : Expr := (Expr.app e37 e8049)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e8865 : Expr := (Expr.pi e28 e461)
private abbrev e1284 : Expr := (Expr.const 11 [Level.zero])
private abbrev e8877 : Expr := (Expr.app e5530 e683)
private abbrev e8878 : Expr := (Expr.app e8877 e685)
private abbrev e8879 : Expr := (Expr.app e5534 e683)
private abbrev e8880 : Expr := (Expr.lam e6030 e533)
private abbrev e8881 : Expr := (Expr.app e8880 e685)
private abbrev e8882 : Expr := (Expr.proj 28 0 e685)
private abbrev e8883 : Expr := (Expr.app e554 e683)
private abbrev e8884 : Expr := (Expr.app e551 e683)
private abbrev e8885 : Expr := (Expr.app e8884 e683)
private abbrev e9207 : Expr := (Expr.app e37 e5965)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e12067 : Expr := (Expr.fvar 5 e1)
private abbrev e14418 : Expr := (Expr.fvar 10 e1)
private abbrev e14426 : Expr := (Expr.app e37 e14418)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e16006 : Expr := (Expr.fvar 3 e15980)
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e16120 : Expr := (Expr.pi e15980 e9)
private abbrev e16123 : Expr := (Expr.fvar 2 e15980)
private abbrev e16121 : Expr := (Expr.pi e16117 e16120)
private abbrev e16122 : Expr := (Expr.fvar 2 e16117)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e2880 : Expr := (Expr.pi e2843 e9)
private abbrev e16118 : Expr := (Expr.pi e16117 e2880)
private abbrev e16119 : Expr := (Expr.pi e1 e16118)
private abbrev e2881 : Expr := (Expr.pi e2843 e2880)
private abbrev e2882 : Expr := (Expr.pi e1 e2881)
private abbrev e2883 : Expr := (Expr.pi e1 e2882)
private abbrev e16168 : Expr := (Expr.app e2836 e5965)
private abbrev e2884 : Expr := (Expr.app e2836 e686)
private abbrev e16124 : Expr := (Expr.fvar 0 e2883)
private abbrev e16198 : Expr := (Expr.pi e2884 e2880)
private abbrev e16199 : Expr := (Expr.pi e1 e16198)
private abbrev e16125 : Expr := (Expr.app e16124 e686)
private abbrev e16200 : Expr := (Expr.pi e2884 e16120)
private abbrev e16188 : Expr := (Expr.app e16125 e4972)
private abbrev e16193 : Expr := (Expr.fvar 2 e2884)
private abbrev e16194 : Expr := (Expr.app e16188 e16193)
private abbrev e16197 : Expr := (Expr.app e16194 e16006)
private abbrev e16195 : Expr := (Expr.app e16194 e5)
private abbrev e16196 : Expr := (Expr.pi e15980 e16195)
private abbrev e16189 : Expr := (Expr.app e16188 e7)
private abbrev e16190 : Expr := (Expr.app e16189 e5)
private abbrev e16191 : Expr := (Expr.pi e15980 e16190)
private abbrev e16192 : Expr := (Expr.pi e2884 e16191)
private abbrev e16126 : Expr := (Expr.app e16125 e8)
private abbrev e16127 : Expr := (Expr.app e16126 e7)
private abbrev e16128 : Expr := (Expr.app e16127 e5)
private abbrev e16129 : Expr := (Expr.pi e2843 e16128)
private abbrev e16130 : Expr := (Expr.pi e2884 e16129)
private abbrev e16131 : Expr := (Expr.pi e1 e16130)
private abbrev e16202 : Expr := (Expr.app e2836 e4974)
private abbrev e16215 : Expr := (Expr.pi e16202 e2880)
private abbrev e16216 : Expr := (Expr.pi e1 e16215)
private abbrev e16203 : Expr := (Expr.app e16124 e4974)
private abbrev e16217 : Expr := (Expr.pi e2884 e9)
private abbrev e16218 : Expr := (Expr.pi e16202 e16217)
private abbrev e16204 : Expr := (Expr.app e16203 e686)
private abbrev e16209 : Expr := (Expr.fvar 2 e16202)
private abbrev e16210 : Expr := (Expr.app e16204 e16209)
private abbrev e16213 : Expr := (Expr.fvar 3 e2884)
private abbrev e16214 : Expr := (Expr.app e16210 e16213)
private abbrev e16211 : Expr := (Expr.app e16210 e5)
private abbrev e16212 : Expr := (Expr.pi e2884 e16211)
private abbrev e16205 : Expr := (Expr.app e16204 e7)
private abbrev e16206 : Expr := (Expr.app e16205 e5)
private abbrev e16207 : Expr := (Expr.pi e2884 e16206)
private abbrev e16208 : Expr := (Expr.pi e16202 e16207)
private abbrev e2892 : Expr := (Expr.app e2836 e445)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e16132 : Expr := (Expr.app e16124 e38)
private abbrev e16133 : Expr := (Expr.app e16132 e686)
private abbrev e16134 : Expr := (Expr.app e16133 e7)
private abbrev e16135 : Expr := (Expr.app e16134 e5)
private abbrev e16136 : Expr := (Expr.pi e2884 e16135)
private abbrev e16137 : Expr := (Expr.pi e2892 e16136)
private abbrev e16138 : Expr := (Expr.pi e1 e16137)
private abbrev e16226 : Expr := (Expr.app e2836 e9207)
private abbrev e16238 : Expr := (Expr.pi e16226 e9)
private abbrev e16239 : Expr := (Expr.pi e16202 e16238)
private abbrev e16227 : Expr := (Expr.app e16203 e9207)
private abbrev e16232 : Expr := (Expr.fvar 3 e16202)
private abbrev e16233 : Expr := (Expr.app e16227 e16232)
private abbrev e16236 : Expr := (Expr.fvar 4 e16226)
private abbrev e16237 : Expr := (Expr.app e16233 e16236)
private abbrev e16234 : Expr := (Expr.app e16233 e5)
private abbrev e16235 : Expr := (Expr.pi e16226 e16234)
private abbrev e16228 : Expr := (Expr.app e16227 e7)
private abbrev e16229 : Expr := (Expr.app e16228 e5)
private abbrev e16230 : Expr := (Expr.pi e16226 e16229)
private abbrev e16231 : Expr := (Expr.pi e16202 e16230)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e2899 : Expr := (Expr.app e2836 e40)
private abbrev e16220 : Expr := (Expr.app e16203 e38)
private abbrev e16221 : Expr := (Expr.app e16220 e7)
private abbrev e16222 : Expr := (Expr.app e16221 e5)
private abbrev e16223 : Expr := (Expr.pi e2899 e16222)
private abbrev e16224 : Expr := (Expr.pi e16202 e16223)
private abbrev e16225 : Expr := (Expr.pi e1 e16224)
private abbrev e173 : Expr := (Expr.app e37 e45)
private abbrev e16139 : Expr := (Expr.app e16124 e173)
private abbrev e16140 : Expr := (Expr.app e16139 e38)
private abbrev e16141 : Expr := (Expr.app e16140 e7)
private abbrev e16142 : Expr := (Expr.app e16141 e5)
private abbrev e16143 : Expr := (Expr.pi e2899 e16142)
private abbrev e16144 : Expr := (Expr.pi e2899 e16143)
private abbrev e16145 : Expr := (Expr.pi e1 e16144)
private abbrev e16146 : Expr := (Expr.pi e1 e16145)
private abbrev e16241 : Expr := (Expr.pi e15980 e2880)
private abbrev e16242 : Expr := (Expr.pi e1 e16241)
private abbrev e16158 : Expr := (Expr.app e16124 e4972)
private abbrev e16243 : Expr := (Expr.pi e16168 e9)
private abbrev e16244 : Expr := (Expr.pi e15980 e16243)
private abbrev e16169 : Expr := (Expr.app e16158 e5965)
private abbrev e16177 : Expr := (Expr.app e16169 e16006)
private abbrev e16183 : Expr := (Expr.fvar 4 e16168)
private abbrev e16184 : Expr := (Expr.app e16177 e16183)
private abbrev e16185 : Expr := (Expr.pi e16146 e16184)
private abbrev e16240 : Expr := (Expr.fvar 5 e16146)
private abbrev e16186 : Expr := (Expr.pi e16138 e16185)
private abbrev e16219 : Expr := (Expr.fvar 5 e16138)
private abbrev e16187 : Expr := (Expr.pi e16131 e16186)
private abbrev e16201 : Expr := (Expr.fvar 5 e16131)
private abbrev e16178 : Expr := (Expr.app e16177 e45)
private abbrev e16179 : Expr := (Expr.pi e16146 e16178)
private abbrev e16180 : Expr := (Expr.pi e16138 e16179)
private abbrev e16181 : Expr := (Expr.pi e16131 e16180)
private abbrev e16182 : Expr := (Expr.pi e16168 e16181)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e16170 : Expr := (Expr.app e16169 e50)
private abbrev e16171 : Expr := (Expr.app e16170 e45)
private abbrev e16172 : Expr := (Expr.pi e16146 e16171)
private abbrev e16173 : Expr := (Expr.pi e16138 e16172)
private abbrev e16174 : Expr := (Expr.pi e16131 e16173)
private abbrev e16175 : Expr := (Expr.pi e16168 e16174)
private abbrev e16176 : Expr := (Expr.pi e15980 e16175)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e16159 : Expr := (Expr.app e16158 e69)
private abbrev e16160 : Expr := (Expr.app e16159 e50)
private abbrev e16161 : Expr := (Expr.app e16160 e45)
private abbrev e16162 : Expr := (Expr.pi e16146 e16161)
private abbrev e16163 : Expr := (Expr.pi e16138 e16162)
private abbrev e16164 : Expr := (Expr.pi e16131 e16163)
private abbrev e16165 : Expr := (Expr.pi e2843 e16164)
private abbrev e16166 : Expr := (Expr.pi e15980 e16165)
private abbrev e16167 : Expr := (Expr.pi e1 e16166)
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e16147 : Expr := (Expr.app e16124 e97)
private abbrev e16148 : Expr := (Expr.app e16147 e69)
private abbrev e16149 : Expr := (Expr.app e16148 e50)
private abbrev e16150 : Expr := (Expr.app e16149 e45)
private abbrev e16151 : Expr := (Expr.pi e16146 e16150)
private abbrev e16152 : Expr := (Expr.pi e16138 e16151)
private abbrev e16153 : Expr := (Expr.pi e16131 e16152)
private abbrev e16154 : Expr := (Expr.pi e2843 e16153)
private abbrev e16155 : Expr := (Expr.pi e2843 e16154)
private abbrev e16156 : Expr := (Expr.pi e1 e16155)
private abbrev e16157 : Expr := (Expr.pi e1 e16156)
private abbrev e147 : Expr := (Expr.bvar 7)
private abbrev e2885 : Expr := (Expr.app e147 e686)
private abbrev e2886 : Expr := (Expr.app e2885 e8)
private abbrev e2887 : Expr := (Expr.app e2886 e7)
private abbrev e2888 : Expr := (Expr.app e2887 e5)
private abbrev e2889 : Expr := (Expr.pi e2843 e2888)
private abbrev e2890 : Expr := (Expr.pi e2884 e2889)
private abbrev e2891 : Expr := (Expr.pi e1 e2890)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e1371 : Expr := (Expr.app e159 e38)
private abbrev e2893 : Expr := (Expr.app e1371 e686)
private abbrev e2894 : Expr := (Expr.app e2893 e7)
private abbrev e2895 : Expr := (Expr.app e2894 e5)
private abbrev e2896 : Expr := (Expr.pi e2884 e2895)
private abbrev e2897 : Expr := (Expr.pi e2892 e2896)
private abbrev e2898 : Expr := (Expr.pi e1 e2897)
private abbrev e180 : Expr := (Expr.bvar 10)
private abbrev e2279 : Expr := (Expr.app e180 e173)
private abbrev e2900 : Expr := (Expr.app e2279 e38)
private abbrev e2901 : Expr := (Expr.app e2900 e7)
private abbrev e2902 : Expr := (Expr.app e2901 e5)
private abbrev e2903 : Expr := (Expr.pi e2899 e2902)
private abbrev e2904 : Expr := (Expr.pi e2899 e2903)
private abbrev e2905 : Expr := (Expr.pi e1 e2904)
private abbrev e2906 : Expr := (Expr.pi e1 e2905)
private abbrev e2907 : Expr := (Expr.app e147 e97)
private abbrev e2908 : Expr := (Expr.app e2907 e69)
private abbrev e2909 : Expr := (Expr.app e2908 e50)
private abbrev e2910 : Expr := (Expr.app e2909 e45)
private abbrev e2911 : Expr := (Expr.pi e2906 e2910)
private abbrev e2912 : Expr := (Expr.pi e2898 e2911)
private abbrev e2913 : Expr := (Expr.pi e2891 e2912)
private abbrev e2914 : Expr := (Expr.pi e2843 e2913)
private abbrev e2915 : Expr := (Expr.pi e2843 e2914)
private abbrev e2916 : Expr := (Expr.pi e1 e2915)
private abbrev e2917 : Expr := (Expr.pi e1 e2916)
private abbrev e2918 : Expr := (Expr.pi e2883 e2917)
private abbrev e16366 : Expr := (Expr.app e2836 e12067)
private abbrev e16375 : Expr := (Expr.pi e16366 e2880)
private abbrev e16376 : Expr := (Expr.pi e1 e16375)
private abbrev e16367 : Expr := (Expr.app e16124 e12067)
private abbrev e16377 : Expr := (Expr.pi e16366 e16243)
private abbrev e16368 : Expr := (Expr.app e16367 e5965)
private abbrev e16372 : Expr := (Expr.fvar 6 e16366)
private abbrev e16373 : Expr := (Expr.app e16368 e16372)
private abbrev e16374 : Expr := (Expr.app e16373 e16183)
private abbrev e16369 : Expr := (Expr.app e16368 e5)
private abbrev e16370 : Expr := (Expr.app e16369 e16183)
private abbrev e16371 : Expr := (Expr.pi e16366 e16370)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e16245 : Expr := (Expr.app e16124 e7)
private abbrev e16285 : Expr := (Expr.app e16245 e5965)
private abbrev e16286 : Expr := (Expr.app e16285 e5)
private abbrev e16315 : Expr := (Expr.app e16286 e16183)
private abbrev e16316 : Expr := (Expr.pi e2837 e16315)
private abbrev e16317 : Expr := (Expr.lam e1 e16316)
private abbrev e16378 : Expr := (Expr.app e16317 e339)
private abbrev e16379 : Expr := (Expr.app e16317 e445)
private abbrev e16380 : Expr := (Expr.pi e1 e16379)
private abbrev e16381 : Expr := (Expr.app e16317 e8)
private abbrev e16382 : Expr := (Expr.pi e16380 e16381)
private abbrev e16383 : Expr := (Expr.pi e16378 e16382)
private abbrev e16384 : Expr := (Expr.pi e1 e16383)
private abbrev e16318 : Expr := (Expr.app e1284 e16317)
private abbrev e16385 : Expr := (Expr.app e16317 e4972)
private abbrev e16386 : Expr := (Expr.pi e16380 e16385)
private abbrev e16387 : Expr := (Expr.pi e16378 e16386)
private abbrev e16319 : Expr := (Expr.app e16318 e4972)
private abbrev e2926 : Expr := (Expr.app e2836 e339)
private abbrev e16391 : Expr := (Expr.app e16125 e5965)
private abbrev e16392 : Expr := (Expr.app e16391 e7)
private abbrev e16393 : Expr := (Expr.app e16392 e5)
private abbrev e16394 : Expr := (Expr.pi e16168 e16393)
private abbrev e16395 : Expr := (Expr.pi e2884 e16394)
private abbrev e16331 : Expr := (Expr.app e16201 e5965)
private abbrev e16388 : Expr := (Expr.fvar 6 e2926)
private abbrev e16396 : Expr := (Expr.app e11459 e686)
private abbrev e16397 : Expr := (Expr.app e16396 e339)
private abbrev e16398 : Expr := (Expr.app e16396 e686)
private abbrev e16399 : Expr := (Expr.app e11464 e686)
private abbrev e16400 : Expr := (Expr.app e16399 e686)
private abbrev e16401 : Expr := (Expr.app e16399 e339)
private abbrev e16402 : Expr := (Expr.app e1906 e686)
private abbrev e16403 : Expr := (Expr.app e16402 e339)
private abbrev e16404 : Expr := (Expr.app e16402 e686)
private abbrev e16405 : Expr := (Expr.app e16391 e16388)
private abbrev e16406 : Expr := (Expr.app e16405 e5)
private abbrev e16407 : Expr := (Expr.pi e16168 e16406)
private abbrev e16389 : Expr := (Expr.app e16331 e16388)
private abbrev e16408 : Expr := (Expr.app e16405 e16183)
private abbrev e16390 : Expr := (Expr.app e16389 e16183)
private abbrev e16409 : Expr := (Expr.app e16391 e5)
private abbrev e16410 : Expr := (Expr.app e16409 e16183)
private abbrev e16411 : Expr := (Expr.pi e2926 e16410)
private abbrev e16332 : Expr := (Expr.app e16331 e5)
private abbrev e16333 : Expr := (Expr.app e16332 e16183)
private abbrev e16334 : Expr := (Expr.lam e2926 e16333)
private abbrev e16412 : Expr := (Expr.app e16124 e339)
private abbrev e16413 : Expr := (Expr.app e16412 e5965)
private abbrev e16414 : Expr := (Expr.app e16413 e5)
private abbrev e16415 : Expr := (Expr.app e16414 e16183)
private abbrev e16416 : Expr := (Expr.pi e2926 e16415)
private abbrev e16417 : Expr := (Expr.fvar 5 e2926)
private abbrev e16420 : Expr := (Expr.app e16391 e16417)
private abbrev e16418 : Expr := (Expr.app e16413 e16417)
private abbrev e16421 : Expr := (Expr.app e16420 e16183)
private abbrev e16419 : Expr := (Expr.app e16418 e16183)
private abbrev e16335 : Expr := (Expr.app e16319 e16334)
private abbrev e16422 : Expr := (Expr.app e2836 e8055)
private abbrev e16462 : Expr := (Expr.app e2836 e14418)
private abbrev e16469 : Expr := (Expr.pi e16422 e2880)
private abbrev e16470 : Expr := (Expr.pi e1 e16469)
private abbrev e16423 : Expr := (Expr.app e16124 e8055)
private abbrev e16471 : Expr := (Expr.pi e16462 e9)
private abbrev e16472 : Expr := (Expr.pi e16422 e16471)
private abbrev e16463 : Expr := (Expr.app e16423 e14418)
private abbrev e16445 : Expr := (Expr.fvar 9 e16422)
private abbrev e16464 : Expr := (Expr.app e16463 e16445)
private abbrev e16467 : Expr := (Expr.fvar 11 e16462)
private abbrev e16468 : Expr := (Expr.app e16464 e16467)
private abbrev e16465 : Expr := (Expr.app e16464 e5)
private abbrev e16466 : Expr := (Expr.pi e16462 e16465)
private abbrev e16424 : Expr := (Expr.app e16423 e7)
private abbrev e16446 : Expr := (Expr.app e16424 e16445)
private abbrev e16447 : Expr := (Expr.app e16446 e5)
private abbrev e16448 : Expr := (Expr.pi e2837 e16447)
private abbrev e16449 : Expr := (Expr.lam e1 e16448)
private abbrev e16473 : Expr := (Expr.app e16449 e339)
private abbrev e16474 : Expr := (Expr.app e16449 e445)
private abbrev e16475 : Expr := (Expr.pi e1 e16474)
private abbrev e16476 : Expr := (Expr.app e16449 e8)
private abbrev e16477 : Expr := (Expr.pi e16475 e16476)
private abbrev e16478 : Expr := (Expr.pi e16473 e16477)
private abbrev e16479 : Expr := (Expr.pi e1 e16478)
private abbrev e16450 : Expr := (Expr.app e1284 e16449)
private abbrev e16480 : Expr := (Expr.app e16449 e5965)
private abbrev e16481 : Expr := (Expr.pi e16475 e16480)
private abbrev e16482 : Expr := (Expr.pi e16473 e16481)
private abbrev e16451 : Expr := (Expr.app e16450 e5965)
private abbrev e16340 : Expr := (Expr.fvar 6 e16138)
private abbrev e16485 : Expr := (Expr.app e16423 e686)
private abbrev e16486 : Expr := (Expr.app e16485 e7)
private abbrev e16487 : Expr := (Expr.app e16486 e5)
private abbrev e16488 : Expr := (Expr.pi e2884 e16487)
private abbrev e16489 : Expr := (Expr.pi e16422 e16488)
private abbrev e16431 : Expr := (Expr.app e16340 e8049)
private abbrev e16490 : Expr := (Expr.app e16485 e16445)
private abbrev e16491 : Expr := (Expr.app e16490 e5)
private abbrev e16492 : Expr := (Expr.pi e2884 e16491)
private abbrev e16452 : Expr := (Expr.app e16431 e16445)
private abbrev e16483 : Expr := (Expr.fvar 10 e2926)
private abbrev e16493 : Expr := (Expr.app e16490 e16483)
private abbrev e16484 : Expr := (Expr.app e16452 e16483)
private abbrev e16494 : Expr := (Expr.pi e2926 e16491)
private abbrev e16453 : Expr := (Expr.app e16452 e5)
private abbrev e16454 : Expr := (Expr.lam e2926 e16453)
private abbrev e16495 : Expr := (Expr.app e16423 e339)
private abbrev e16496 : Expr := (Expr.app e16495 e16445)
private abbrev e16497 : Expr := (Expr.app e16496 e5)
private abbrev e16498 : Expr := (Expr.pi e2926 e16497)
private abbrev e16499 : Expr := (Expr.app e16496 e16483)
private abbrev e16455 : Expr := (Expr.app e16451 e16454)
private abbrev e16500 : Expr := (Expr.app e2836 e14426)
private abbrev e16353 : Expr := (Expr.fvar 7 e16146)
private abbrev e16507 : Expr := (Expr.app e16423 e38)
private abbrev e16508 : Expr := (Expr.app e16507 e7)
private abbrev e16509 : Expr := (Expr.app e16508 e5)
private abbrev e16510 : Expr := (Expr.pi e2899 e16509)
private abbrev e16511 : Expr := (Expr.pi e16422 e16510)
private abbrev e16512 : Expr := (Expr.pi e1 e16511)
private abbrev e16436 : Expr := (Expr.app e16353 e8049)
private abbrev e16513 : Expr := (Expr.app e16423 e14426)
private abbrev e16514 : Expr := (Expr.app e16513 e7)
private abbrev e16515 : Expr := (Expr.app e16514 e5)
private abbrev e16516 : Expr := (Expr.pi e16500 e16515)
private abbrev e16517 : Expr := (Expr.pi e16422 e16516)
private abbrev e16501 : Expr := (Expr.app e16436 e14418)
private abbrev e16518 : Expr := (Expr.app e16513 e16445)
private abbrev e16519 : Expr := (Expr.app e16518 e5)
private abbrev e16520 : Expr := (Expr.pi e16500 e16519)
private abbrev e16502 : Expr := (Expr.app e16501 e16445)
private abbrev e16505 : Expr := (Expr.fvar 11 e16500)
private abbrev e16521 : Expr := (Expr.app e16518 e16505)
private abbrev e16506 : Expr := (Expr.app e16502 e16505)
private abbrev e16503 : Expr := (Expr.app e16502 e5)
private abbrev e16504 : Expr := (Expr.lam e16500 e16503)
private abbrev e16522 : Expr := (Expr.app e16423 e40)
private abbrev e16523 : Expr := (Expr.app e16522 e16445)
private abbrev e16524 : Expr := (Expr.app e16523 e5)
private abbrev e16525 : Expr := (Expr.pi e2892 e16524)
private abbrev e16526 : Expr := (Expr.pi e1 e16525)
private abbrev e16437 : Expr := (Expr.app e16436 e7)
private abbrev e16456 : Expr := (Expr.app e16437 e16445)
private abbrev e16457 : Expr := (Expr.app e16456 e5)
private abbrev e16458 : Expr := (Expr.lam e2892 e16457)
private abbrev e16459 : Expr := (Expr.lam e1 e16458)
private abbrev e16527 : Expr := (Expr.app e16449 e14426)
private abbrev e16460 : Expr := (Expr.app e16455 e16459)
private abbrev e16528 : Expr := (Expr.app e16423 e5965)
private abbrev e16529 : Expr := (Expr.app e16528 e16445)
private abbrev e16530 : Expr := (Expr.app e16529 e5)
private abbrev e16531 : Expr := (Expr.pi e16168 e16530)
private abbrev e16532 : Expr := (Expr.app e16529 e16183)
private abbrev e16461 : Expr := (Expr.app e16460 e16183)
private abbrev e16533 : Expr := (Expr.app e16528 e5)
private abbrev e16534 : Expr := (Expr.app e16533 e16183)
private abbrev e16535 : Expr := (Expr.pi e16422 e16534)
private abbrev e16425 : Expr := (Expr.app e16424 e8)
private abbrev e16426 : Expr := (Expr.app e16425 e5)
private abbrev e16427 : Expr := (Expr.pi e2837 e16426)
private abbrev e16428 : Expr := (Expr.lam e1 e16427)
private abbrev e16429 : Expr := (Expr.app e1284 e16428)
private abbrev e16430 : Expr := (Expr.app e16429 e5965)
private abbrev e16432 : Expr := (Expr.app e16431 e7)
private abbrev e16433 : Expr := (Expr.app e16432 e5)
private abbrev e16434 : Expr := (Expr.lam e2926 e16433)
private abbrev e16435 : Expr := (Expr.app e16430 e16434)
private abbrev e16438 : Expr := (Expr.app e16437 e8)
private abbrev e16439 : Expr := (Expr.app e16438 e5)
private abbrev e16440 : Expr := (Expr.lam e2892 e16439)
private abbrev e16441 : Expr := (Expr.lam e1 e16440)
private abbrev e16442 : Expr := (Expr.app e16435 e16441)
private abbrev e16443 : Expr := (Expr.app e16442 e16183)
private abbrev e16444 : Expr := (Expr.lam e16422 e16443)
private abbrev e16536 : Expr := (Expr.app e16124 e40)
private abbrev e16537 : Expr := (Expr.app e16536 e5965)
private abbrev e16538 : Expr := (Expr.app e16537 e5)
private abbrev e16539 : Expr := (Expr.app e16538 e16183)
private abbrev e16540 : Expr := (Expr.pi e2892 e16539)
private abbrev e16541 : Expr := (Expr.pi e1 e16540)
private abbrev e16254 : Expr := (Expr.app e16139 e7)
private abbrev e16255 : Expr := (Expr.app e16254 e8)
private abbrev e16256 : Expr := (Expr.app e16255 e5)
private abbrev e16257 : Expr := (Expr.pi e2837 e16256)
private abbrev e16258 : Expr := (Expr.lam e1 e16257)
private abbrev e16259 : Expr := (Expr.app e1284 e16258)
private abbrev e16297 : Expr := (Expr.app e16259 e5965)
private abbrev e16341 : Expr := (Expr.app e16340 e8)
private abbrev e16342 : Expr := (Expr.app e16341 e7)
private abbrev e16343 : Expr := (Expr.app e16342 e5)
private abbrev e16344 : Expr := (Expr.lam e2926 e16343)
private abbrev e16345 : Expr := (Expr.app e16297 e16344)
private abbrev e16354 : Expr := (Expr.app e16353 e45)
private abbrev e16355 : Expr := (Expr.app e16354 e7)
private abbrev e16356 : Expr := (Expr.app e16355 e8)
private abbrev e16357 : Expr := (Expr.app e16356 e5)
private abbrev e16358 : Expr := (Expr.lam e2892 e16357)
private abbrev e16359 : Expr := (Expr.lam e1 e16358)
private abbrev e16360 : Expr := (Expr.app e16345 e16359)
private abbrev e16361 : Expr := (Expr.app e16360 e16183)
private abbrev e16362 : Expr := (Expr.lam e2892 e16361)
private abbrev e16363 : Expr := (Expr.lam e1 e16362)
private abbrev e12068 : Expr := (Expr.app e37 e12067)
private abbrev e16542 : Expr := (Expr.app e2836 e12068)
private abbrev e16543 : Expr := (Expr.app e16124 e12068)
private abbrev e16544 : Expr := (Expr.app e16543 e5965)
private abbrev e16545 : Expr := (Expr.app e16544 e5)
private abbrev e16546 : Expr := (Expr.app e16545 e16183)
private abbrev e16547 : Expr := (Expr.pi e16542 e16546)
private abbrev e16548 : Expr := (Expr.app e16317 e12068)
private abbrev e16364 : Expr := (Expr.app e16335 e16363)
private abbrev e16549 : Expr := (Expr.app e16169 e5)
private abbrev e16550 : Expr := (Expr.app e16549 e16183)
private abbrev e16551 : Expr := (Expr.pi e15980 e16550)
private abbrev e16365 : Expr := (Expr.app e16364 e16006)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e1571 : Expr := (Expr.app e449 e7)
private abbrev e2945 : Expr := (Expr.app e1571 e8)
private abbrev e2946 : Expr := (Expr.app e2945 e5)
private abbrev e2947 : Expr := (Expr.lam e2892 e2946)
private abbrev e2948 : Expr := (Expr.lam e1 e2947)
private abbrev e16346 : Expr := (Expr.app e16345 e2948)
private abbrev e16347 : Expr := (Expr.app e16346 e16183)
private abbrev e16348 : Expr := (Expr.lam e2892 e16347)
private abbrev e16349 : Expr := (Expr.lam e1 e16348)
private abbrev e16350 : Expr := (Expr.app e16335 e16349)
private abbrev e16351 : Expr := (Expr.app e16350 e16006)
private abbrev e16352 : Expr := (Expr.lam e16146 e16351)
private abbrev e2940 : Expr := (Expr.app e50 e8)
private abbrev e2941 : Expr := (Expr.app e2940 e7)
private abbrev e2942 : Expr := (Expr.app e2941 e5)
private abbrev e2943 : Expr := (Expr.lam e2926 e2942)
private abbrev e16298 : Expr := (Expr.app e16297 e2943)
private abbrev e16299 : Expr := (Expr.app e16298 e2948)
private abbrev e16323 : Expr := (Expr.app e16299 e16183)
private abbrev e16324 : Expr := (Expr.lam e2892 e16323)
private abbrev e16325 : Expr := (Expr.lam e1 e16324)
private abbrev e16336 : Expr := (Expr.app e16335 e16325)
private abbrev e16337 : Expr := (Expr.app e16336 e16006)
private abbrev e16338 : Expr := (Expr.lam e16146 e16337)
private abbrev e16339 : Expr := (Expr.lam e16138 e16338)
private abbrev e16292 : Expr := (Expr.app e45 e5965)
private abbrev e16293 : Expr := (Expr.app e16292 e5)
private abbrev e16320 : Expr := (Expr.app e16293 e16183)
private abbrev e16321 : Expr := (Expr.lam e2926 e16320)
private abbrev e16322 : Expr := (Expr.app e16319 e16321)
private abbrev e16326 : Expr := (Expr.app e16322 e16325)
private abbrev e16327 : Expr := (Expr.app e16326 e16006)
private abbrev e16328 : Expr := (Expr.lam e16146 e16327)
private abbrev e16329 : Expr := (Expr.lam e16138 e16328)
private abbrev e16330 : Expr := (Expr.lam e16131 e16329)
private abbrev e16287 : Expr := (Expr.app e16286 e69)
private abbrev e16288 : Expr := (Expr.pi e2837 e16287)
private abbrev e16289 : Expr := (Expr.lam e1 e16288)
private abbrev e16290 : Expr := (Expr.app e1284 e16289)
private abbrev e16291 : Expr := (Expr.app e16290 e4972)
private abbrev e16294 : Expr := (Expr.app e16293 e50)
private abbrev e16295 : Expr := (Expr.lam e2926 e16294)
private abbrev e16296 : Expr := (Expr.app e16291 e16295)
private abbrev e16300 : Expr := (Expr.app e16299 e69)
private abbrev e16301 : Expr := (Expr.lam e2892 e16300)
private abbrev e16302 : Expr := (Expr.lam e1 e16301)
private abbrev e16303 : Expr := (Expr.app e16296 e16302)
private abbrev e16310 : Expr := (Expr.app e16303 e16006)
private abbrev e16311 : Expr := (Expr.lam e16146 e16310)
private abbrev e16312 : Expr := (Expr.lam e16138 e16311)
private abbrev e16313 : Expr := (Expr.lam e16131 e16312)
private abbrev e16314 : Expr := (Expr.lam e16168 e16313)
private abbrev e16304 : Expr := (Expr.app e16303 e50)
private abbrev e16305 : Expr := (Expr.lam e16146 e16304)
private abbrev e16306 : Expr := (Expr.lam e16138 e16305)
private abbrev e16307 : Expr := (Expr.lam e16131 e16306)
private abbrev e16308 : Expr := (Expr.lam e16168 e16307)
private abbrev e16309 : Expr := (Expr.lam e15980 e16308)
private abbrev e16246 : Expr := (Expr.app e16245 e147)
private abbrev e16247 : Expr := (Expr.app e16246 e5)
private abbrev e16248 : Expr := (Expr.app e16247 e69)
private abbrev e16249 : Expr := (Expr.pi e2837 e16248)
private abbrev e16250 : Expr := (Expr.lam e1 e16249)
private abbrev e16251 : Expr := (Expr.app e1284 e16250)
private abbrev e16275 : Expr := (Expr.app e16251 e4972)
private abbrev e2927 : Expr := (Expr.app e45 e97)
private abbrev e2928 : Expr := (Expr.app e2927 e5)
private abbrev e2929 : Expr := (Expr.app e2928 e50)
private abbrev e2930 : Expr := (Expr.lam e2926 e2929)
private abbrev e16276 : Expr := (Expr.app e16275 e2930)
private abbrev e16260 : Expr := (Expr.app e16259 e147)
private abbrev e16261 : Expr := (Expr.app e16260 e2943)
private abbrev e16262 : Expr := (Expr.app e16261 e2948)
private abbrev e16263 : Expr := (Expr.app e16262 e69)
private abbrev e16264 : Expr := (Expr.lam e2892 e16263)
private abbrev e16265 : Expr := (Expr.lam e1 e16264)
private abbrev e16277 : Expr := (Expr.app e16276 e16265)
private abbrev e16278 : Expr := (Expr.app e16277 e50)
private abbrev e16279 : Expr := (Expr.lam e16146 e16278)
private abbrev e16280 : Expr := (Expr.lam e16138 e16279)
private abbrev e16281 : Expr := (Expr.lam e16131 e16280)
private abbrev e16282 : Expr := (Expr.lam e2843 e16281)
private abbrev e16283 : Expr := (Expr.lam e15980 e16282)
private abbrev e16284 : Expr := (Expr.lam e1 e16283)
private abbrev e16252 : Expr := (Expr.app e16251 e97)
private abbrev e16253 : Expr := (Expr.app e16252 e2930)
private abbrev e16266 : Expr := (Expr.app e16253 e16265)
private abbrev e16267 : Expr := (Expr.app e16266 e50)
private abbrev e16268 : Expr := (Expr.lam e16146 e16267)
private abbrev e16269 : Expr := (Expr.lam e16138 e16268)
private abbrev e16270 : Expr := (Expr.lam e16131 e16269)
private abbrev e16271 : Expr := (Expr.lam e2843 e16270)
private abbrev e16272 : Expr := (Expr.lam e2843 e16271)
private abbrev e16273 : Expr := (Expr.lam e1 e16272)
private abbrev e16274 : Expr := (Expr.lam e1 e16273)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e164 : Expr := (Expr.app e161 e7)
private abbrev e2919 : Expr := (Expr.app e164 e147)
private abbrev e2920 : Expr := (Expr.app e2919 e5)
private abbrev e2921 : Expr := (Expr.app e2920 e69)
private abbrev e2922 : Expr := (Expr.pi e2837 e2921)
private abbrev e2923 : Expr := (Expr.lam e1 e2922)
private abbrev e2924 : Expr := (Expr.app e1284 e2923)
private abbrev e2925 : Expr := (Expr.app e2924 e97)
private abbrev e2931 : Expr := (Expr.app e2925 e2930)
private abbrev e201 : Expr := (Expr.bvar 11)
private abbrev e2932 : Expr := (Expr.app e201 e173)
private abbrev e2933 : Expr := (Expr.app e2932 e7)
private abbrev e2934 : Expr := (Expr.app e2933 e8)
private abbrev e2935 : Expr := (Expr.app e2934 e5)
private abbrev e2936 : Expr := (Expr.pi e2837 e2935)
private abbrev e2937 : Expr := (Expr.lam e1 e2936)
private abbrev e2938 : Expr := (Expr.app e1284 e2937)
private abbrev e2939 : Expr := (Expr.app e2938 e147)
private abbrev e2944 : Expr := (Expr.app e2939 e2943)
private abbrev e2949 : Expr := (Expr.app e2944 e2948)
private abbrev e2950 : Expr := (Expr.app e2949 e69)
private abbrev e2951 : Expr := (Expr.lam e2892 e2950)
private abbrev e2952 : Expr := (Expr.lam e1 e2951)
private abbrev e2953 : Expr := (Expr.app e2931 e2952)
private abbrev e2954 : Expr := (Expr.app e2953 e50)
private abbrev e2955 : Expr := (Expr.lam e2906 e2954)
private abbrev e2956 : Expr := (Expr.lam e2898 e2955)
private abbrev e2957 : Expr := (Expr.lam e2891 e2956)
private abbrev e2958 : Expr := (Expr.lam e2843 e2957)
private abbrev e2959 : Expr := (Expr.lam e2843 e2958)
private abbrev e2960 : Expr := (Expr.lam e1 e2959)
private abbrev e2961 : Expr := (Expr.lam e1 e2960)
private abbrev e2962 : Expr := (Expr.lam e2883 e2961)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c29 : G.1.constType 1 0 e1 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  plain29 : G.1.natOpClass 1 = 0
  elim29 : G.1.eliminator 1 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  class100 : G.1.natOpClass 70 = 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h69 (s : Reads G) : Core.Check G.1 G.2 e4974 e1 :=
  baseFull (.check_app e37 e4972 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h222 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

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

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7787 (s : Reads G) : Core.Check G.1 G.2 e8049 e1 :=
  baseFull (.check_fvar 8 e1 ⟨by decide, by decide⟩)

private theorem h8109 (s : Reads G) : Core.Check G.1 G.2 e8055 e1 :=
  baseFull (.check_app e37 e8049 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9913 (s : Reads G) : Core.Check G.1 G.2 e1284 e8865 :=
  baseFull (.check_const 11 1 0 [Level.zero] e462 e8865 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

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

private theorem h10880 (s : Reads G) : Core.Check G.1 G.2 e9207 e1 :=
  baseFull (.check_app e37 e5965 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11162 (s : Reads G) : Core.Check G.1 G.2 e339 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h18410 (s : Reads G) : Core.Check G.1 G.2 e12067 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h24847 (s : Reads G) : Core.Check G.1 G.2 e14418 e1 :=
  baseFull (.check_fvar 10 e1 ⟨by decide, by decide⟩)

private theorem h25184 (s : Reads G) : Core.Check G.1 G.2 e14426 e1 :=
  baseFull (.check_app e37 e14418 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29499 (s : Reads G) : Core.Check G.1 G.2 e16006 e15980 :=
  baseFull (.check_fvar 3 e15980 ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Check G.1 G.2 e16117 e9 :=
  baseFull (.check_app e2836 e4964 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29870 (s : Reads G) : Core.Check G.1 G.2 e16120 e0 :=
  baseFull (.check_pi e15980 e9 e9 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e16123] rfl e9 0 (by decide)) (h29432 s) (.inl rfl) (h222 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29871 (s : Reads G) : Core.Check G.1 G.2 e16121 e0 :=
  baseFull (.check_pi e16117 e16120 e16120 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e16122] rfl e16120 0 (by decide)) (h29867 s) (.inl rfl) (h29870 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29872 (s : Reads G) : Core.Check G.1 G.2 e16119 e0 :=
  baseFull (.check_pi e1 e16118 e16121 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e16118 0 (by decide)) (h1 s) (.inl rfl) (h29871 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29873 (s : Reads G) : Core.Check G.1 G.2 e2883 e0 :=
  baseFull (.check_pi e1 e2882 e16119 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e2882 0 (by decide)) (h1 s) (.inl rfl) (h29872 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29987 (s : Reads G) : Core.Check G.1 G.2 e16168 e9 :=
  baseFull (.check_app e2836 e5965 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30005 (s : Reads G) : Core.Check G.1 G.2 e2884 e9 :=
  baseFull (.check_app e2836 e686 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30017 (s : Reads G) : Core.Check G.1 G.2 e16124 e2883 :=
  baseFull (.check_fvar 0 e2883 ⟨by decide, by decide⟩)

private theorem h30023 (s : Reads G) : Core.Check G.1 G.2 e16125 e16199 :=
  baseFull (.check_app e16124 e686 e2883 e1 e2882 e1 e16199 (h30017 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e2882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30025 (s : Reads G) : Core.Check G.1 G.2 e16188 e16200 :=
  baseFull (.check_app e16125 e4972 e16199 e1 e16198 e1 e16200 (h30023 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e16198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30026 (s : Reads G) : Core.Check G.1 G.2 e16193 e2884 :=
  baseFull (.check_fvar 2 e2884 ⟨by decide, by decide⟩)

private theorem h30028 (s : Reads G) : Core.Check G.1 G.2 e16194 e16120 :=
  baseFull (.check_app e16188 e16193 e16200 e2884 e16120 e2884 e16120 (h30025 s) (.inl rfl) (h30026 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16193] rfl e16120 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30030 (s : Reads G) : Core.Check G.1 G.2 e16197 e9 :=
  baseFull (.check_app e16194 e16006 e16120 e15980 e9 e15980 e9 (h30028 s) (.inl rfl) (h29499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16006] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30031 (s : Reads G) : Core.Check G.1 G.2 e16196 e9 :=
  baseFull (.check_pi e15980 e16195 e16197 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16006] rfl e16195 0 (by decide)) (h29432 s) (.inl rfl) (h30030 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30032 (s : Reads G) : Core.Check G.1 G.2 e16192 e9 :=
  baseFull (.check_pi e2884 e16191 e16196 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16193] rfl e16191 0 (by decide)) (h30005 s) (.inl rfl) (h30031 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30033 (s : Reads G) : Core.Check G.1 G.2 e16131 e9 :=
  baseFull (.check_pi e1 e16130 e16192 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e16130 0 (by decide)) (h1 s) (.inl rfl) (h30032 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30045 (s : Reads G) : Core.Check G.1 G.2 e16202 e9 :=
  baseFull (.check_app e2836 e4974 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30063 (s : Reads G) : Core.Check G.1 G.2 e16203 e16216 :=
  baseFull (.check_app e16124 e4974 e2883 e1 e2882 e1 e16216 (h30017 s) (.inl rfl) (h69 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4974] rfl e2882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30067 (s : Reads G) : Core.Check G.1 G.2 e16204 e16218 :=
  baseFull (.check_app e16203 e686 e16216 e1 e16215 e1 e16218 (h30063 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e16215 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30068 (s : Reads G) : Core.Check G.1 G.2 e16209 e16202 :=
  baseFull (.check_fvar 2 e16202 ⟨by decide, by decide⟩)

private theorem h30070 (s : Reads G) : Core.Check G.1 G.2 e16210 e16217 :=
  baseFull (.check_app e16204 e16209 e16218 e16202 e16217 e16202 e16217 (h30067 s) (.inl rfl) (h30068 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16209] rfl e16217 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30071 (s : Reads G) : Core.Check G.1 G.2 e16213 e2884 :=
  baseFull (.check_fvar 3 e2884 ⟨by decide, by decide⟩)

private theorem h30073 (s : Reads G) : Core.Check G.1 G.2 e16214 e9 :=
  baseFull (.check_app e16210 e16213 e16217 e2884 e9 e2884 e9 (h30070 s) (.inl rfl) (h30071 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16213] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30074 (s : Reads G) : Core.Check G.1 G.2 e16212 e9 :=
  baseFull (.check_pi e2884 e16211 e16214 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16213] rfl e16211 0 (by decide)) (h30005 s) (.inl rfl) (h30073 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30075 (s : Reads G) : Core.Check G.1 G.2 e16208 e9 :=
  baseFull (.check_pi e16202 e16207 e16212 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16209] rfl e16207 0 (by decide)) (h30045 s) (.inl rfl) (h30074 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30076 (s : Reads G) : Core.Check G.1 G.2 e16138 e9 :=
  baseFull (.check_pi e1 e16137 e16208 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e16137 0 (by decide)) (h1 s) (.inl rfl) (h30075 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30105 (s : Reads G) : Core.Check G.1 G.2 e16226 e9 :=
  baseFull (.check_app e2836 e9207 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30116 (s : Reads G) : Core.Check G.1 G.2 e16227 e16239 :=
  baseFull (.check_app e16203 e9207 e16216 e1 e16215 e1 e16239 (h30063 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e16215 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30117 (s : Reads G) : Core.Check G.1 G.2 e16232 e16202 :=
  baseFull (.check_fvar 3 e16202 ⟨by decide, by decide⟩)

private theorem h30119 (s : Reads G) : Core.Check G.1 G.2 e16233 e16238 :=
  baseFull (.check_app e16227 e16232 e16239 e16202 e16238 e16202 e16238 (h30116 s) (.inl rfl) (h30117 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16232] rfl e16238 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30120 (s : Reads G) : Core.Check G.1 G.2 e16236 e16226 :=
  baseFull (.check_fvar 4 e16226 ⟨by decide, by decide⟩)

private theorem h30122 (s : Reads G) : Core.Check G.1 G.2 e16237 e9 :=
  baseFull (.check_app e16233 e16236 e16238 e16226 e9 e16226 e9 (h30119 s) (.inl rfl) (h30120 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16236] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30123 (s : Reads G) : Core.Check G.1 G.2 e16235 e9 :=
  baseFull (.check_pi e16226 e16234 e16237 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16236] rfl e16234 0 (by decide)) (h30105 s) (.inl rfl) (h30122 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30124 (s : Reads G) : Core.Check G.1 G.2 e16231 e9 :=
  baseFull (.check_pi e16202 e16230 e16235 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16232] rfl e16230 0 (by decide)) (h30045 s) (.inl rfl) (h30123 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30125 (s : Reads G) : Core.Check G.1 G.2 e16225 e9 :=
  baseFull (.check_pi e1 e16224 e16231 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e16224 0 (by decide)) (h1 s) (.inl rfl) (h30124 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30126 (s : Reads G) : Core.Check G.1 G.2 e16146 e9 :=
  baseFull (.check_pi e1 e16145 e16225 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e16145 0 (by decide)) (h1 s) (.inl rfl) (h30125 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30131 (s : Reads G) : Core.Check G.1 G.2 e16158 e16242 :=
  baseFull (.check_app e16124 e4972 e2883 e1 e2882 e1 e16242 (h30017 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e2882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30134 (s : Reads G) : Core.Check G.1 G.2 e16169 e16244 :=
  baseFull (.check_app e16158 e5965 e16242 e1 e16241 e1 e16244 (h30131 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e16241 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30136 (s : Reads G) : Core.Check G.1 G.2 e16177 e16243 :=
  baseFull (.check_app e16169 e16006 e16244 e15980 e16243 e15980 e16243 (h30134 s) (.inl rfl) (h29499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16006] rfl e16243 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30137 (s : Reads G) : Core.Check G.1 G.2 e16183 e16168 :=
  baseFull (.check_fvar 4 e16168 ⟨by decide, by decide⟩)

private theorem h30139 (s : Reads G) : Core.Check G.1 G.2 e16184 e9 :=
  baseFull (.check_app e16177 e16183 e16243 e16168 e9 e16168 e9 (h30136 s) (.inl rfl) (h30137 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16183] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30140 (s : Reads G) : Core.Check G.1 G.2 e16185 e9 :=
  baseFull (.check_pi e16146 e16184 e16184 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16240] rfl e16184 0 (by decide)) (h30126 s) (.inl rfl) (h30139 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30141 (s : Reads G) : Core.Check G.1 G.2 e16186 e9 :=
  baseFull (.check_pi e16138 e16185 e16185 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16219] rfl e16185 0 (by decide)) (h30076 s) (.inl rfl) (h30140 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30142 (s : Reads G) : Core.Check G.1 G.2 e16187 e9 :=
  baseFull (.check_pi e16131 e16186 e16186 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16201] rfl e16186 0 (by decide)) (h30033 s) (.inl rfl) (h30141 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30143 (s : Reads G) : Core.Check G.1 G.2 e16182 e9 :=
  baseFull (.check_pi e16168 e16181 e16187 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16183] rfl e16181 0 (by decide)) (h29987 s) (.inl rfl) (h30142 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30144 (s : Reads G) : Core.Check G.1 G.2 e16176 e9 :=
  baseFull (.check_pi e15980 e16175 e16182 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16006] rfl e16175 0 (by decide)) (h29432 s) (.inl rfl) (h30143 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30145 (s : Reads G) : Core.Check G.1 G.2 e16167 e9 :=
  baseFull (.check_pi e1 e16166 e16176 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5965] rfl e16166 0 (by decide)) (h1 s) (.inl rfl) (h30144 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30146 (s : Reads G) : Core.Check G.1 G.2 e16157 e9 :=
  baseFull (.check_pi e1 e16156 e16167 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4972] rfl e16156 0 (by decide)) (h1 s) (.inl rfl) (h30145 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30147 (s : Reads G) : Core.Check G.1 G.2 e2918 e9 :=
  baseFull (.check_pi e2883 e2917 e16157 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e16124] rfl e2917 0 (by decide)) (h29873 s) (.inl rfl) (h30146 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30369 (s : Reads G) : Core.Check G.1 G.2 e16366 e9 :=
  baseFull (.check_app e2836 e12067 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30381 (s : Reads G) : Core.Check G.1 G.2 e16367 e16376 :=
  baseFull (.check_app e16124 e12067 e2883 e1 e2882 e1 e16376 (h30017 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e2882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30384 (s : Reads G) : Core.Check G.1 G.2 e16368 e16377 :=
  baseFull (.check_app e16367 e5965 e16376 e1 e16375 e1 e16377 (h30381 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e16375 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30385 (s : Reads G) : Core.Check G.1 G.2 e16372 e16366 :=
  baseFull (.check_fvar 6 e16366 ⟨by decide, by decide⟩)

private theorem h30387 (s : Reads G) : Core.Check G.1 G.2 e16373 e16243 :=
  baseFull (.check_app e16368 e16372 e16377 e16366 e16243 e16366 e16243 (h30384 s) (.inl rfl) (h30385 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16372] rfl e16243 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30388 (s : Reads G) : Core.Check G.1 G.2 e16374 e9 :=
  baseFull (.check_app e16373 e16183 e16243 e16168 e9 e16168 e9 (h30387 s) (.inl rfl) (h30137 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16183] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30389 (s : Reads G) : Core.Check G.1 G.2 e16371 e9 :=
  baseFull (.check_pi e16366 e16370 e16374 e9 e9 6 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16372] rfl e16370 0 (by decide)) (h30369 s) (.inl rfl) (h30388 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30391 (s : Reads G) : Core.Check G.1 G.2 e16317 e28 :=
  baseFull (.check_lam e1 e16316 e16371 e9 e9 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e16316 0 (by decide)) (h1 s) (.inl rfl) (h30389 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30407 (s : Reads G) : Core.Check G.1 G.2 e16318 e16384 :=
  baseFull (.check_app e1284 e16317 e8865 e28 e461 e28 e16384 (h9913 s) (.inl rfl) (h30391 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16317] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30414 (s : Reads G) : Core.Check G.1 G.2 e16319 e16387 :=
  baseFull (.check_app e16318 e4972 e16384 e1 e16383 e1 e16387 (h30407 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e16383 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30415 (s : Reads G) : Core.Check G.1 G.2 e2926 e9 :=
  baseFull (.check_app e2836 e339 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30422 (s : Reads G) : Core.Check G.1 G.2 e16201 e16131 :=
  baseFull (.check_fvar 5 e16131 ⟨by decide, by decide⟩)

private theorem h30430 (s : Reads G) : Core.Check G.1 G.2 e16331 e16395 :=
  baseFull (.check_app e16201 e5965 e16131 e1 e16130 e1 e16395 (h30422 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e16130 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30431 (s : Reads G) : Core.Check G.1 G.2 e16388 e2926 :=
  baseFull (.check_fvar 6 e2926 ⟨by decide, by decide⟩)

private theorem h30432 (s : Reads G) : Core.Red G.1 G.2 e2836 e16396 :=
  baseFull (.red_app e1909 e11459 e686 (h16749 s) ⟨by decide, by decide⟩)

private theorem h30433 (s : Reads G) : Core.Red G.1 G.2 e2926 e16397 :=
  baseFull (.red_app e2836 e16396 e339 (h30432 s) ⟨by decide, by decide⟩)

private theorem h30434 (s : Reads G) : Core.Red G.1 G.2 e2884 e16398 :=
  baseFull (.red_app e2836 e16396 e686 (h30432 s) ⟨by decide, by decide⟩)

private theorem h30435 (s : Reads G) : Core.Red G.1 G.2 e16396 e16399 :=
  baseFull (.red_app e11459 e11464 e686 (h16760 s) ⟨by decide, by decide⟩)

private theorem h30436 (s : Reads G) : Core.Red G.1 G.2 e16398 e16400 :=
  baseFull (.red_app e16396 e16399 e686 (h30435 s) ⟨by decide, by decide⟩)

private theorem h30437 (s : Reads G) : Core.Red G.1 G.2 e16397 e16401 :=
  baseFull (.red_app e16396 e16399 e339 (h30435 s) ⟨by decide, by decide⟩)

private theorem h30438 (s : Reads G) : Core.Red G.1 G.2 e16399 e16402 :=
  baseFull (.red_app e11464 e1906 e686 (h16772 s) ⟨by decide, by decide⟩)

private theorem h30439 (s : Reads G) : Core.Red G.1 G.2 e16401 e16403 :=
  baseFull (.red_app e16399 e16402 e339 (h30438 s) ⟨by decide, by decide⟩)

private theorem h30440 (s : Reads G) : Core.Red G.1 G.2 e16400 e16404 :=
  baseFull (.red_app e16399 e16402 e686 (h30438 s) ⟨by decide, by decide⟩)

private theorem h30447 (s : Reads G) : Core.DefEq G.1 G.2 e16404 e16403 true :=
  baseFull (.defeq_app e16402 e686 e16402 e339 true true (fun h => (h rfl).elim) (fun _ => h9973 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e686,e686]) s.elim100 s.plain100) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e686,e339]) s.elim100 s.plain100) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30448 (s : Reads G) : Core.DefEq G.1 G.2 e16400 e16403 true :=
  baseFull (.defeq_red e16400 e16404 e16403 true true true (h30440 s) (fun _ => h30447 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30449 (s : Reads G) : Core.DefEq G.1 G.2 e16403 e16400 true :=
  baseFull (.defeq_symm e16403 e16400 true true (h30448 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30450 (s : Reads G) : Core.DefEq G.1 G.2 e16401 e16400 true :=
  baseFull (.defeq_red e16401 e16403 e16400 true true true (h30439 s) (fun _ => h30449 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30451 (s : Reads G) : Core.DefEq G.1 G.2 e16397 e16400 true :=
  baseFull (.defeq_red e16397 e16401 e16400 true true true (h30437 s) (fun _ => h30450 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30452 (s : Reads G) : Core.DefEq G.1 G.2 e16400 e16397 true :=
  baseFull (.defeq_symm e16400 e16397 true true (h30451 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30453 (s : Reads G) : Core.DefEq G.1 G.2 e16398 e16397 true :=
  baseFull (.defeq_red e16398 e16400 e16397 true true true (h30436 s) (fun _ => h30452 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30454 (s : Reads G) : Core.DefEq G.1 G.2 e2884 e16397 true :=
  baseFull (.defeq_red e2884 e16398 e16397 true true true (h30434 s) (fun _ => h30453 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30455 (s : Reads G) : Core.DefEq G.1 G.2 e16397 e2884 true :=
  baseFull (.defeq_symm e16397 e2884 true true (h30454 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30456 (s : Reads G) : Core.DefEq G.1 G.2 e2926 e2884 true :=
  baseFull (.defeq_red e2926 e16397 e2884 true true true (h30433 s) (fun _ => h30455 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30464 (s : Reads G) : Core.Check G.1 G.2 e16389 e16407 :=
  baseFull (.check_app e16331 e16388 e16395 e2884 e16394 e2926 e16407 (h30430 s) (.inl rfl) (h30431 s) (fun _ => h30456 s) (by exact plugCorrect [e16388] rfl e16394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30468 (s : Reads G) : Core.Check G.1 G.2 e16390 e16408 :=
  baseFull (.check_app e16389 e16183 e16407 e16168 e16406 e16168 e16408 (h30464 s) (.inl rfl) (h30137 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16183] rfl e16406 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30474 (s : Reads G) : Core.Check G.1 G.2 e16334 e16411 :=
  baseFull (.check_lam e2926 e16333 e16390 e16408 e16410 e9 6 Level.zero (by decide) (by exact plugCorrect [e16388] rfl e16333 0 (by decide)) (h30415 s) (.inl rfl) (h30468 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30484 (s : Reads G) : Core.Red G.1 G.2 e16378 e16416 :=
  baseFull (.red_beta e1 e16316 e339 e16416 (by exact plugCorrect [e339] rfl e16316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30499 (s : Reads G) : Core.DefEq G.1 G.2 e16412 e16125 true :=
  baseFull (.defeq_app e16124 e339 e16124 e686 true true (fun h => (h rfl).elim) (fun _ => h9974 s) (.shape_other _ e16124 [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h))) (by trivial)) (.shape_other _ e16124 [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30504 (s : Reads G) : Core.DefEq G.1 G.2 e16413 e16391 true :=
  baseFull (.defeq_app e16412 e5965 e16125 e5965 true true (fun _ => h30499 s) (fun h => (h rfl).elim) (.shape_other _ e16124 [e339,e5965] (Spine.spine_app _ e5965 _ [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e16124 [e686,e5965] (Spine.spine_app _ e5965 _ [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30509 (s : Reads G) : Core.DefEq G.1 G.2 e16418 e16420 true :=
  baseFull (.defeq_app e16413 e16417 e16391 e16417 true true (fun _ => h30504 s) (fun h => (h rfl).elim) (.shape_other _ e16124 [e339,e5965,e16417] (Spine.spine_app _ e16417 _ [e339,e5965] (Spine.spine_app _ e5965 _ [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h))))) (by trivial)) (.shape_other _ e16124 [e686,e5965,e16417] (Spine.spine_app _ e16417 _ [e686,e5965] (Spine.spine_app _ e5965 _ [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30514 (s : Reads G) : Core.DefEq G.1 G.2 e16419 e16421 true :=
  baseFull (.defeq_app e16418 e16183 e16420 e16183 true true (fun _ => h30509 s) (fun h => (h rfl).elim) (.shape_other _ e16124 [e339,e5965,e16417,e16183] (Spine.spine_app _ e16183 _ [e339,e5965,e16417] (Spine.spine_app _ e16417 _ [e339,e5965] (Spine.spine_app _ e5965 _ [e339] (Spine.spine_app _ e339 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))))) (by trivial)) (.shape_other _ e16124 [e686,e5965,e16417,e16183] (Spine.spine_app _ e16183 _ [e686,e5965,e16417] (Spine.spine_app _ e16417 _ [e686,e5965] (Spine.spine_app _ e5965 _ [e686] (Spine.spine_app _ e686 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30515 (s : Reads G) : Core.DefEq G.1 G.2 e16416 e16411 true :=
  baseFull (.defeq_pi e2926 e2926 e16415 e16410 e16419 e16421 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16417] rfl e16415 0 (by decide)) (by exact plugCorrect [e16417] rfl e16410 0 (by decide)) (fun _ => h30514 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30516 (s : Reads G) : Core.DefEq G.1 G.2 e16378 e16411 true :=
  baseFull (.defeq_red e16378 e16416 e16411 true true true (h30484 s) (fun _ => h30515 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30517 (s : Reads G) : Core.DefEq G.1 G.2 e16411 e16378 true :=
  baseFull (.defeq_symm e16411 e16378 true true (h30516 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30519 (s : Reads G) : Core.Check G.1 G.2 e16335 e16386 :=
  baseFull (.check_app e16319 e16334 e16387 e16378 e16386 e16411 e16386 (h30414 s) (.inl rfl) (h30474 s) (fun _ => h30517 s) (by exact plugCorrect [e16334] rfl e16386 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30556 (s : Reads G) : Core.Check G.1 G.2 e16422 e9 :=
  baseFull (.check_app e2836 e8055 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30596 (s : Reads G) : Core.Check G.1 G.2 e16462 e9 :=
  baseFull (.check_app e2836 e14418 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30607 (s : Reads G) : Core.Check G.1 G.2 e16423 e16470 :=
  baseFull (.check_app e16124 e8055 e2883 e1 e2882 e1 e16470 (h30017 s) (.inl rfl) (h8109 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8055] rfl e2882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30613 (s : Reads G) : Core.Check G.1 G.2 e16463 e16472 :=
  baseFull (.check_app e16423 e14418 e16470 e1 e16469 e1 e16472 (h30607 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e16469 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30614 (s : Reads G) : Core.Check G.1 G.2 e16445 e16422 :=
  baseFull (.check_fvar 9 e16422 ⟨by decide, by decide⟩)

private theorem h30616 (s : Reads G) : Core.Check G.1 G.2 e16464 e16471 :=
  baseFull (.check_app e16463 e16445 e16472 e16422 e16471 e16422 e16471 (h30613 s) (.inl rfl) (h30614 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16445] rfl e16471 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30617 (s : Reads G) : Core.Check G.1 G.2 e16467 e16462 :=
  baseFull (.check_fvar 11 e16462 ⟨by decide, by decide⟩)

private theorem h30619 (s : Reads G) : Core.Check G.1 G.2 e16468 e9 :=
  baseFull (.check_app e16464 e16467 e16471 e16462 e9 e16462 e9 (h30616 s) (.inl rfl) (h30617 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16467] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30620 (s : Reads G) : Core.Check G.1 G.2 e16466 e9 :=
  baseFull (.check_pi e16462 e16465 e16468 e9 e9 11 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e16467] rfl e16465 0 (by decide)) (h30596 s) (.inl rfl) (h30619 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30622 (s : Reads G) : Core.Check G.1 G.2 e16449 e28 :=
  baseFull (.check_lam e1 e16448 e16466 e9 e9 e0 10 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14418] rfl e16448 0 (by decide)) (h1 s) (.inl rfl) (h30620 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30638 (s : Reads G) : Core.Check G.1 G.2 e16450 e16479 :=
  baseFull (.check_app e1284 e16449 e8865 e28 e461 e28 e16479 (h9913 s) (.inl rfl) (h30622 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16449] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30645 (s : Reads G) : Core.Check G.1 G.2 e16451 e16482 :=
  baseFull (.check_app e16450 e5965 e16479 e1 e16478 e1 e16482 (h30638 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e16478 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30650 (s : Reads G) : Core.Check G.1 G.2 e16340 e16138 :=
  baseFull (.check_fvar 6 e16138 ⟨by decide, by decide⟩)

private theorem h30662 (s : Reads G) : Core.Check G.1 G.2 e16431 e16489 :=
  baseFull (.check_app e16340 e8049 e16138 e1 e16137 e1 e16489 (h30650 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e16137 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30668 (s : Reads G) : Core.Check G.1 G.2 e16452 e16492 :=
  baseFull (.check_app e16431 e16445 e16489 e16422 e16488 e16422 e16492 (h30662 s) (.inl rfl) (h30614 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16445] rfl e16488 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30669 (s : Reads G) : Core.Check G.1 G.2 e16483 e2926 :=
  baseFull (.check_fvar 10 e2926 ⟨by decide, by decide⟩)

private theorem h30672 (s : Reads G) : Core.Check G.1 G.2 e16484 e16493 :=
  baseFull (.check_app e16452 e16483 e16492 e2884 e16491 e2926 e16493 (h30668 s) (.inl rfl) (h30669 s) (fun _ => h30456 s) (by exact plugCorrect [e16483] rfl e16491 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30676 (s : Reads G) : Core.Check G.1 G.2 e16454 e16494 :=
  baseFull (.check_lam e2926 e16453 e16484 e16493 e16491 e9 10 Level.zero (by decide) (by exact plugCorrect [e16483] rfl e16453 0 (by decide)) (h30415 s) (.inl rfl) (h30672 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30683 (s : Reads G) : Core.Red G.1 G.2 e16473 e16498 :=
  baseFull (.red_beta e1 e16448 e339 e16498 (by exact plugCorrect [e339] rfl e16448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30691 (s : Reads G) : Core.DefEq G.1 G.2 e16495 e16485 true :=
  baseFull (.defeq_app e16423 e339 e16423 e686 true true (fun h => (h rfl).elim) (fun _ => h9974 s) (.shape_other _ e16124 [e8055,e339] (Spine.spine_app _ e339 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))) (by trivial)) (.shape_other _ e16124 [e8055,e686] (Spine.spine_app _ e686 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30696 (s : Reads G) : Core.DefEq G.1 G.2 e16496 e16490 true :=
  baseFull (.defeq_app e16495 e16445 e16485 e16445 true true (fun _ => h30691 s) (fun h => (h rfl).elim) (.shape_other _ e16124 [e8055,e339,e16445] (Spine.spine_app _ e16445 _ [e8055,e339] (Spine.spine_app _ e339 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h))))) (by trivial)) (.shape_other _ e16124 [e8055,e686,e16445] (Spine.spine_app _ e16445 _ [e8055,e686] (Spine.spine_app _ e686 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30701 (s : Reads G) : Core.DefEq G.1 G.2 e16499 e16493 true :=
  baseFull (.defeq_app e16496 e16483 e16490 e16483 true true (fun _ => h30696 s) (fun h => (h rfl).elim) (.shape_other _ e16124 [e8055,e339,e16445,e16483] (Spine.spine_app _ e16483 _ [e8055,e339,e16445] (Spine.spine_app _ e16445 _ [e8055,e339] (Spine.spine_app _ e339 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))))) (by trivial)) (.shape_other _ e16124 [e8055,e686,e16445,e16483] (Spine.spine_app _ e16483 _ [e8055,e686,e16445] (Spine.spine_app _ e16445 _ [e8055,e686] (Spine.spine_app _ e686 _ [e8055] (Spine.spine_app _ e8055 _ [] (Spine.spine_head e16124 (fun _ _ h => nomatch h)))))) (by trivial)) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30702 (s : Reads G) : Core.DefEq G.1 G.2 e16498 e16494 true :=
  baseFull (.defeq_pi e2926 e2926 e16497 e16491 e16499 e16493 10 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16483] rfl e16497 0 (by decide)) (by exact plugCorrect [e16483] rfl e16491 0 (by decide)) (fun _ => h30701 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30703 (s : Reads G) : Core.DefEq G.1 G.2 e16473 e16494 true :=
  baseFull (.defeq_red e16473 e16498 e16494 true true true (h30683 s) (fun _ => h30702 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30704 (s : Reads G) : Core.DefEq G.1 G.2 e16494 e16473 true :=
  baseFull (.defeq_symm e16494 e16473 true true (h30703 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30706 (s : Reads G) : Core.Check G.1 G.2 e16455 e16481 :=
  baseFull (.check_app e16451 e16454 e16482 e16473 e16481 e16494 e16481 (h30645 s) (.inl rfl) (h30676 s) (fun _ => h30704 s) (by exact plugCorrect [e16454] rfl e16481 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30715 (s : Reads G) : Core.Check G.1 G.2 e16500 e9 :=
  baseFull (.check_app e2836 e14426 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h25184 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14426] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30720 (s : Reads G) : Core.Check G.1 G.2 e16353 e16146 :=
  baseFull (.check_fvar 7 e16146 ⟨by decide, by decide⟩)

private theorem h30731 (s : Reads G) : Core.Check G.1 G.2 e16436 e16512 :=
  baseFull (.check_app e16353 e8049 e16146 e1 e16145 e1 e16512 (h30720 s) (.inl rfl) (h7787 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8049] rfl e16145 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30741 (s : Reads G) : Core.Check G.1 G.2 e16501 e16517 :=
  baseFull (.check_app e16436 e14418 e16512 e1 e16511 e1 e16517 (h30731 s) (.inl rfl) (h24847 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14418] rfl e16511 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30747 (s : Reads G) : Core.Check G.1 G.2 e16502 e16520 :=
  baseFull (.check_app e16501 e16445 e16517 e16422 e16516 e16422 e16520 (h30741 s) (.inl rfl) (h30614 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16445] rfl e16516 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30748 (s : Reads G) : Core.Check G.1 G.2 e16505 e16500 :=
  baseFull (.check_fvar 11 e16500 ⟨by decide, by decide⟩)

private theorem h30751 (s : Reads G) : Core.Check G.1 G.2 e16506 e16521 :=
  baseFull (.check_app e16502 e16505 e16520 e16500 e16519 e16500 e16521 (h30747 s) (.inl rfl) (h30748 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16505] rfl e16519 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30755 (s : Reads G) : Core.Check G.1 G.2 e16504 e16520 :=
  baseFull (.check_lam e16500 e16503 e16506 e16521 e16519 e9 11 Level.zero (by decide) (by exact plugCorrect [e16505] rfl e16503 0 (by decide)) (h30715 s) (.inl rfl) (h30751 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30768 (s : Reads G) : Core.Check G.1 G.2 e16459 e16526 :=
  baseFull (.check_lam e1 e16458 e16504 e16520 e16525 e0 10 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e14418] rfl e16458 0 (by decide)) (h1 s) (.inl rfl) (h30755 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30783 (s : Reads G) : Core.Red G.1 G.2 e16527 e16520 :=
  baseFull (.red_beta e1 e16448 e14426 e16520 (by exact plugCorrect [e14426] rfl e16448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30786 (s : Reads G) : Core.DefEq G.1 G.2 e16527 e16520 true :=
  baseFull (.defeq_red e16527 e16520 e16520 true true false (h30783 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e16520 [] (Spine.spine_head e16520 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30787 (s : Reads G) : Core.DefEq G.1 G.2 e16520 e16527 true :=
  baseFull (.defeq_symm e16520 e16527 true true (h30786 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30788 (s : Reads G) : Core.DefEq G.1 G.2 e16526 e16475 true :=
  baseFull (.defeq_pi e1 e1 e16525 e16474 e16520 e16527 10 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14418] rfl e16525 0 (by decide)) (by exact plugCorrect [e14418] rfl e16474 0 (by decide)) (fun _ => h30787 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30790 (s : Reads G) : Core.Check G.1 G.2 e16460 e16480 :=
  baseFull (.check_app e16455 e16459 e16481 e16475 e16480 e16526 e16480 (h30706 s) (.inl rfl) (h30768 s) (fun _ => h30788 s) (by exact plugCorrect [e16459] rfl e16480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30799 (s : Reads G) : Core.Red G.1 G.2 e16480 e16531 :=
  baseFull (.red_beta e1 e16448 e5965 e16531 (by exact plugCorrect [e5965] rfl e16448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30802 (s : Reads G) : Core.Check G.1 G.2 e16461 e16532 :=
  baseFull (.check_app e16460 e16183 e16480 e16168 e16530 e16168 e16532 (h30790 s) (.inr (h30799 s)) (h30137 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16183] rfl e16530 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30808 (s : Reads G) : Core.Check G.1 G.2 e16444 e16535 :=
  baseFull (.check_lam e16422 e16443 e16461 e16532 e16534 e9 9 Level.zero (by decide) (by exact plugCorrect [e16445] rfl e16443 0 (by decide)) (h30556 s) (.inl rfl) (h30802 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30823 (s : Reads G) : Core.Check G.1 G.2 e16363 e16541 :=
  baseFull (.check_lam e1 e16362 e16444 e16535 e16540 e0 8 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8049] rfl e16362 0 (by decide)) (h1 s) (.inl rfl) (h30808 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30844 (s : Reads G) : Core.Red G.1 G.2 e16548 e16547 :=
  baseFull (.red_beta e1 e16316 e12068 e16547 (by exact plugCorrect [e12068] rfl e16316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30847 (s : Reads G) : Core.DefEq G.1 G.2 e16548 e16547 true :=
  baseFull (.defeq_red e16548 e16547 e16547 true true false (h30844 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e16547 [] (Spine.spine_head e16547 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30848 (s : Reads G) : Core.DefEq G.1 G.2 e16547 e16548 true :=
  baseFull (.defeq_symm e16547 e16548 true true (h30847 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30849 (s : Reads G) : Core.DefEq G.1 G.2 e16541 e16380 true :=
  baseFull (.defeq_pi e1 e1 e16540 e16379 e16547 e16548 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12067] rfl e16540 0 (by decide)) (by exact plugCorrect [e12067] rfl e16379 0 (by decide)) (fun _ => h30848 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30851 (s : Reads G) : Core.Check G.1 G.2 e16364 e16385 :=
  baseFull (.check_app e16335 e16363 e16386 e16380 e16385 e16541 e16385 (h30519 s) (.inl rfl) (h30823 s) (fun _ => h30849 s) (by exact plugCorrect [e16363] rfl e16385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30859 (s : Reads G) : Core.Red G.1 G.2 e16385 e16551 :=
  baseFull (.red_beta e1 e16316 e4972 e16551 (by exact plugCorrect [e4972] rfl e16316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30864 (s : Reads G) : Core.Check G.1 G.2 e16365 e16184 :=
  baseFull (.check_app e16364 e16006 e16385 e15980 e16550 e15980 e16184 (h30851 s) (.inr (h30859 s)) (h29499 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16006] rfl e16550 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30866 (s : Reads G) : Core.Check G.1 G.2 e16352 e16185 :=
  baseFull (.check_lam e16146 e16351 e16365 e16184 e16184 e9 7 Level.zero (by decide) (by exact plugCorrect [e16353] rfl e16351 0 (by decide)) (h30126 s) (.inl rfl) (h30864 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30868 (s : Reads G) : Core.Check G.1 G.2 e16339 e16186 :=
  baseFull (.check_lam e16138 e16338 e16352 e16185 e16185 e9 6 Level.zero (by decide) (by exact plugCorrect [e16340] rfl e16338 0 (by decide)) (h30076 s) (.inl rfl) (h30866 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30870 (s : Reads G) : Core.Check G.1 G.2 e16330 e16187 :=
  baseFull (.check_lam e16131 e16329 e16339 e16186 e16186 e9 5 Level.zero (by decide) (by exact plugCorrect [e16201] rfl e16329 0 (by decide)) (h30033 s) (.inl rfl) (h30868 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30880 (s : Reads G) : Core.Check G.1 G.2 e16314 e16182 :=
  baseFull (.check_lam e16168 e16313 e16330 e16187 e16181 e9 4 Level.zero (by decide) (by exact plugCorrect [e16183] rfl e16313 0 (by decide)) (h29987 s) (.inl rfl) (h30870 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30894 (s : Reads G) : Core.Check G.1 G.2 e16309 e16176 :=
  baseFull (.check_lam e15980 e16308 e16314 e16182 e16175 e9 3 Level.zero (by decide) (by exact plugCorrect [e16006] rfl e16308 0 (by decide)) (h29432 s) (.inl rfl) (h30880 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30913 (s : Reads G) : Core.Check G.1 G.2 e16284 e16167 :=
  baseFull (.check_lam e1 e16283 e16309 e16176 e16166 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e16283 0 (by decide)) (h1 s) (.inl rfl) (h30894 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30932 (s : Reads G) : Core.Check G.1 G.2 e16274 e16157 :=
  baseFull (.check_lam e1 e16273 e16284 e16167 e16156 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e16273 0 (by decide)) (h1 s) (.inl rfl) (h30913 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30999 (s : Reads G) : Core.Check G.1 G.2 e2962 e2918 :=
  baseFull (.check_lam e2883 e2961 e16274 e16157 e2917 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e16124] rfl e2961 0 (by decide)) (h29873 s) (.inl rfl) (h30932 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2918
def declValue : Expr := e2962
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "sub_lt") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h30147 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h30999 s,.inl rfl⟩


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
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 998).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 998)) := by decide

end VLean.TermAdmission.NatProof_privateInitPrelude0NatSub_ltMatch_1_1
