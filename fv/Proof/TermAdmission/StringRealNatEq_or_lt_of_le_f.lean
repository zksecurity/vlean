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

namespace VLean.TermAdmission.StringRealNatEq_or_lt_of_le_f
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
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e101 : Expr := (Expr.app e97 e100)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e102 : Expr := (Expr.app e101 e33)
private abbrev e103 : Expr := (Expr.pi e99 e102)
private abbrev e104 : Expr := (Expr.pi e1 e103)
private abbrev e105 : Expr := (Expr.pi e1 e104)
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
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
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e392 : Expr := (Expr.app e97 e76)
private abbrev e393 : Expr := (Expr.app e392 e74)
private abbrev e190 : Expr := (Expr.const 153 [])
private abbrev e394 : Expr := (Expr.pi e393 e190)
private abbrev e395 : Expr := (Expr.pi e1 e394)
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
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e586 : Expr := (Expr.app e193 e8)
private abbrev e587 : Expr := (Expr.pi e586 e8)
private abbrev e588 : Expr := (Expr.pi e7 e587)
private abbrev e589 : Expr := (Expr.pi e119 e588)
private abbrev e590 : Expr := (Expr.pi e9 e589)
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e622 : Expr := (Expr.app e7 e612)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e623 : Expr := (Expr.pi e622 e617)
private abbrev e624 : Expr := (Expr.pi e1 e623)
private abbrev e625 : Expr := (Expr.pi e621 e624)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e735 : Expr := (Expr.pi e119 e22)
private abbrev e790 : Expr := (Expr.pi e99 e9)
private abbrev e791 : Expr := (Expr.pi e1 e790)
private abbrev e792 : Expr := (Expr.pi e1 e791)
private abbrev e793 : Expr := (Expr.app e97 e612)
private abbrev e794 : Expr := (Expr.app e793 e612)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e795 : Expr := (Expr.app e132 e612)
private abbrev e796 : Expr := (Expr.app e795 e612)
private abbrev e797 : Expr := (Expr.app e796 e5)
private abbrev e798 : Expr := (Expr.pi e794 e797)
private abbrev e799 : Expr := (Expr.app e793 e76)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e800 : Expr := (Expr.app e286 e612)
private abbrev e801 : Expr := (Expr.app e800 e33)
private abbrev e802 : Expr := (Expr.app e801 e5)
private abbrev e803 : Expr := (Expr.pi e799 e802)
private abbrev e804 : Expr := (Expr.pi e1 e803)
private abbrev e805 : Expr := (Expr.app e392 e612)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e806 : Expr := (Expr.app e291 e33)
private abbrev e807 : Expr := (Expr.app e806 e612)
private abbrev e808 : Expr := (Expr.app e807 e5)
private abbrev e809 : Expr := (Expr.pi e805 e808)
private abbrev e810 : Expr := (Expr.pi e1 e809)
private abbrev e811 : Expr := (Expr.app e97 e33)
private abbrev e812 : Expr := (Expr.app e811 e76)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e813 : Expr := (Expr.app e298 e100)
private abbrev e814 : Expr := (Expr.app e813 e33)
private abbrev e815 : Expr := (Expr.app e814 e5)
private abbrev e816 : Expr := (Expr.pi e812 e815)
private abbrev e817 : Expr := (Expr.pi e1 e816)
private abbrev e818 : Expr := (Expr.pi e1 e817)
private abbrev e819 : Expr := (Expr.app e291 e286)
private abbrev e169 : Expr := (Expr.bvar 5)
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
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e744 : Expr := (Expr.app e737 e7)
private abbrev e892 : Expr := (Expr.app e744 e5)
private abbrev e893 : Expr := (Expr.app e467 e892)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e894 : Expr := (Expr.app e893 e659)
private abbrev e895 : Expr := (Expr.pi e894 e9)
private abbrev e749 : Expr := (Expr.app e737 e8)
private abbrev e896 : Expr := (Expr.app e749 e7)
private abbrev e897 : Expr := (Expr.app e467 e896)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e669 : Expr := (Expr.app e668 e7)
private abbrev e898 : Expr := (Expr.app e897 e669)
private abbrev e751 : Expr := (Expr.app e737 e127)
private abbrev e899 : Expr := (Expr.app e751 e8)
private abbrev e476 : Expr := (Expr.const 338 [])
private abbrev e759 : Expr := (Expr.app e737 e132)
private abbrev e900 : Expr := (Expr.app e759 e127)
private abbrev e901 : Expr := (Expr.app e476 e900)
private abbrev e676 : Expr := (Expr.app e41 e132)
private abbrev e677 : Expr := (Expr.app e676 e127)
private abbrev e902 : Expr := (Expr.app e901 e677)
private abbrev e903 : Expr := (Expr.app e902 e5)
private abbrev e904 : Expr := (Expr.app e8 e903)
private abbrev e905 : Expr := (Expr.pi e899 e904)
private abbrev e485 : Expr := (Expr.const 339 [])
private abbrev e906 : Expr := (Expr.app e737 e169)
private abbrev e907 : Expr := (Expr.app e906 e132)
private abbrev e908 : Expr := (Expr.app e485 e907)
private abbrev e685 : Expr := (Expr.app e41 e169)
private abbrev e686 : Expr := (Expr.app e685 e132)
private abbrev e909 : Expr := (Expr.app e908 e686)
private abbrev e910 : Expr := (Expr.app e909 e5)
private abbrev e911 : Expr := (Expr.app e127 e910)
private abbrev e912 : Expr := (Expr.pi e677 e911)
private abbrev e913 : Expr := (Expr.pi e912 e147)
private abbrev e914 : Expr := (Expr.pi e905 e913)
private abbrev e915 : Expr := (Expr.pi e898 e914)
private abbrev e916 : Expr := (Expr.pi e895 e915)
private abbrev e917 : Expr := (Expr.pi e1 e916)
private abbrev e918 : Expr := (Expr.pi e1 e917)
private abbrev e936 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.param 0)))
private abbrev e937 : Expr := (Expr.pi e1 e936)
private abbrev e938 : Expr := (Expr.pi e621 e937)
private abbrev e992 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e993 : Expr := (Expr.app e992 e7)
private abbrev e994 : Expr := (Expr.app e993 e5)
private abbrev e995 : Expr := (Expr.app e994 e5)
private abbrev e996 : Expr := (Expr.pi e5 e995)
private abbrev e997 : Expr := (Expr.pi e119 e996)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e401 : Expr := (Expr.app e252 e7)
private abbrev e1036 : Expr := (Expr.pi e812 e401)
private abbrev e1037 : Expr := (Expr.pi e1 e1036)
private abbrev e1038 : Expr := (Expr.pi e1 e1037)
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
private abbrev e1102 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e1105 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e1106 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e1107 : Expr := (Expr.app e1105 e1106)
private abbrev e1112 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e1113 : Expr := (Expr.app e1112 e8)
private abbrev e1114 : Expr := (Expr.app e1113 e7)
private abbrev e1115 : Expr := (Expr.app e1114 e5)
private abbrev e548 : Expr := (Expr.pi e127 e127)
private abbrev e1116 : Expr := (Expr.pi e127 e548)
private abbrev e1117 : Expr := (Expr.pi e1115 e1116)
private abbrev e1118 : Expr := (Expr.pi e1107 e1117)
private abbrev e1119 : Expr := (Expr.pi e1102 e1118)
private abbrev e1120 : Expr := (Expr.pi e2 e1119)
private abbrev e1103 : Expr := (Expr.pi e119 e119)
private abbrev e1130 : Expr := (Expr.const 92 [(Level.param 0)])
private abbrev e1131 : Expr := (Expr.app e1130 e5)
private abbrev e1132 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e1133 : Expr := (Expr.app e1132 e7)
private abbrev e1134 : Expr := (Expr.app e1133 e7)
private abbrev e1135 : Expr := (Expr.app e1134 e7)
private abbrev e1136 : Expr := (Expr.pi e1131 e1135)
private abbrev e1137 : Expr := (Expr.pi e2 e1136)
private abbrev e1151 : Expr := (Expr.pi e8 e127)
private abbrev e1152 : Expr := (Expr.pi e7 e1151)
private abbrev e1153 : Expr := (Expr.pi e1131 e1152)
private abbrev e1154 : Expr := (Expr.pi e2 e1153)
private abbrev e1170 : Expr := (Expr.const 92 [Level.zero])
private abbrev e1171 : Expr := (Expr.app e1170 e1)
private abbrev e1179 : Expr := (Expr.pi e1 e31)
private abbrev e1180 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e1181 : Expr := (Expr.app e1180 e8)
private abbrev e1182 : Expr := (Expr.app e1181 e5)
private abbrev e1183 : Expr := (Expr.pi e1182 e949)
private abbrev e1184 : Expr := (Expr.pi e1 e1183)
private abbrev e216 : Expr := (Expr.app e8 e7)
private abbrev e1185 : Expr := (Expr.pi e1184 e216)
private abbrev e1186 : Expr := (Expr.pi e1 e1185)
private abbrev e1187 : Expr := (Expr.pi e621 e1186)
private abbrev e948 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1188 : Expr := (Expr.app e948 e216)
private abbrev e1189 : Expr := (Expr.app e1181 e7)
private abbrev e1190 : Expr := (Expr.app e1188 e1189)
private abbrev e1191 : Expr := (Expr.pi e1184 e1190)
private abbrev e1192 : Expr := (Expr.pi e1 e1191)
private abbrev e1193 : Expr := (Expr.pi e621 e1192)
private abbrev e1248 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e1245 : Expr := (Expr.lam e1 e31)
private abbrev e1249 : Expr := (Expr.app e1248 e1245)
private abbrev e1250 : Expr := (Expr.app e1249 e5)
private abbrev e1251 : Expr := (Expr.pi e1250 e31)
private abbrev e1252 : Expr := (Expr.pi e1 e1251)
private abbrev e1253 : Expr := (Expr.pi e1 e621)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e1254 : Expr := (Expr.app e154 e612)
private abbrev e1255 : Expr := (Expr.pi e1 e1254)
private abbrev e850 : Expr := (Expr.app e169 e7)
private abbrev e1256 : Expr := (Expr.app e850 e76)
private abbrev e1257 : Expr := (Expr.pi e1 e1256)
private abbrev e1258 : Expr := (Expr.pi e1 e1257)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e1259 : Expr := (Expr.pi e1258 e138)
private abbrev e1260 : Expr := (Expr.pi e1255 e1259)
private abbrev e1261 : Expr := (Expr.pi e1 e1260)
private abbrev e1262 : Expr := (Expr.pi e1 e1261)
private abbrev e1263 : Expr := (Expr.pi e1253 e1262)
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
private abbrev e191 : Expr := (Expr.pi e5 e190)
private abbrev e192 : Expr := (Expr.lam e9 e191)
private abbrev e634 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e635 : Expr := (Expr.app e634 e127)
private abbrev e636 : Expr := (Expr.app e635 e7)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e637 : Expr := (Expr.lam e281 e216)
private abbrev e638 : Expr := (Expr.lam e1 e637)
private abbrev e639 : Expr := (Expr.app e636 e638)
private abbrev e640 : Expr := (Expr.app e639 e8)
private abbrev e641 : Expr := (Expr.lam e616 e640)
private abbrev e642 : Expr := (Expr.lam e622 e641)
private abbrev e643 : Expr := (Expr.lam e1 e642)
private abbrev e644 : Expr := (Expr.lam e621 e643)
private abbrev e939 : Expr := (Expr.const 3 [(Level.succ (Level.max (Level.succ Level.zero) (Level.param 0)))])
private abbrev e940 : Expr := (Expr.lam e1 e936)
private abbrev e941 : Expr := (Expr.app e939 e940)
private abbrev e942 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e943 : Expr := (Expr.app e941 e942)
private abbrev e950 : Expr := (Expr.app e948 e949)
private abbrev e951 : Expr := (Expr.app e950 e5)
private abbrev e952 : Expr := (Expr.lam e936 e951)
private abbrev e953 : Expr := (Expr.lam e1 e952)
private abbrev e954 : Expr := (Expr.app e943 e953)
private abbrev e955 : Expr := (Expr.app e954 e5)
private abbrev e956 : Expr := (Expr.lam e1 e955)
private abbrev e957 : Expr := (Expr.lam e621 e956)
private abbrev e1121 : Expr := (Expr.proj 97 0 e5)
private abbrev e1122 : Expr := (Expr.lam e1115 e1121)
private abbrev e1123 : Expr := (Expr.lam e1107 e1122)
private abbrev e1124 : Expr := (Expr.lam e1102 e1123)
private abbrev e1125 : Expr := (Expr.lam e2 e1124)
private abbrev e1104 : Expr := (Expr.lam e119 e5)
private abbrev e1147 : Expr := (Expr.const 98 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e1148 : Expr := (Expr.app e1147 e7)
private abbrev e1149 : Expr := (Expr.app e1148 e7)
private abbrev e1150 : Expr := (Expr.app e1149 e7)
private abbrev e1158 : Expr := (Expr.const 95 [(Level.param 0)])
private abbrev e1159 : Expr := (Expr.app e1158 e127)
private abbrev e1160 : Expr := (Expr.app e1159 e8)
private abbrev e1161 : Expr := (Expr.app e1160 e7)
private abbrev e1162 : Expr := (Expr.app e1161 e5)
private abbrev e1163 : Expr := (Expr.lam e8 e1162)
private abbrev e1164 : Expr := (Expr.lam e7 e1163)
private abbrev e1165 : Expr := (Expr.app e1150 e1164)
private abbrev e1166 : Expr := (Expr.lam e1131 e1165)
private abbrev e1167 : Expr := (Expr.lam e2 e1166)
private abbrev e1155 : Expr := (Expr.proj 92 0 e5)
private abbrev e1156 : Expr := (Expr.lam e1131 e1155)
private abbrev e1157 : Expr := (Expr.lam e2 e1156)
private abbrev e1177 : Expr := (Expr.const 93 [Level.zero])
private abbrev e1178 : Expr := (Expr.app e1177 e1)
private abbrev e1309 : Expr := (Expr.const 50 [])
private abbrev e1310 : Expr := (Expr.app e1178 e1309)
private abbrev e1244 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e1246 : Expr := (Expr.app e1244 e1245)
private abbrev e1247 : Expr := (Expr.app e1246 e5)
private abbrev e1304 : Expr := (Expr.const 49 [])
private abbrev e1305 : Expr := (Expr.app e1247 e1304)
private abbrev e1306 : Expr := (Expr.app e1305 e7)
private abbrev e1307 : Expr := (Expr.lam e1 e1306)
private abbrev e1308 : Expr := (Expr.lam e1 e1307)
private abbrev e1236 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e1237 : Expr := (Expr.app e1236 e8)
private abbrev e1238 : Expr := (Expr.app e1237 e7)
private abbrev e1239 : Expr := (Expr.app e1238 e5)
private abbrev e1240 : Expr := (Expr.proj 7 0 e1239)
private abbrev e1241 : Expr := (Expr.lam e1184 e1240)
private abbrev e1242 : Expr := (Expr.lam e1 e1241)
private abbrev e1243 : Expr := (Expr.lam e621 e1242)
private abbrev e1194 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1195 : Expr := (Expr.app e948 e154)
private abbrev e1196 : Expr := (Expr.app e1180 e127)
private abbrev e1197 : Expr := (Expr.app e1196 e5)
private abbrev e1198 : Expr := (Expr.app e1195 e1197)
private abbrev e1199 : Expr := (Expr.lam e1 e1198)
private abbrev e1200 : Expr := (Expr.app e1194 e1199)
private abbrev e1208 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e613 : Expr := (Expr.app e8 e612)
private abbrev e1209 : Expr := (Expr.app e1208 e613)
private abbrev e1210 : Expr := (Expr.app e1209 e942)
private abbrev e626 : Expr := (Expr.app e5 e612)
private abbrev e1212 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1213 : Expr := (Expr.app e626 e1212)
private abbrev e1214 : Expr := (Expr.app e1210 e1213)
private abbrev e1215 : Expr := (Expr.app e1214 e1212)
private abbrev e1216 : Expr := (Expr.app e1200 e1215)
private abbrev e1217 : Expr := (Expr.app e132 e33)
private abbrev e1218 : Expr := (Expr.app e1208 e1217)
private abbrev e1219 : Expr := (Expr.app e132 e7)
private abbrev e1220 : Expr := (Expr.app e948 e1219)
private abbrev e1221 : Expr := (Expr.app e1180 e132)
private abbrev e1222 : Expr := (Expr.app e1221 e7)
private abbrev e1223 : Expr := (Expr.app e1220 e1222)
private abbrev e1224 : Expr := (Expr.app e1218 e1223)
private abbrev e1225 : Expr := (Expr.app e8 e33)
private abbrev e1226 : Expr := (Expr.app e1225 e5)
private abbrev e1227 : Expr := (Expr.app e1224 e1226)
private abbrev e1228 : Expr := (Expr.app e1227 e5)
private abbrev e1229 : Expr := (Expr.lam e1198 e1228)
private abbrev e1230 : Expr := (Expr.lam e1 e1229)
private abbrev e1231 : Expr := (Expr.app e1216 e1230)
private abbrev e1232 : Expr := (Expr.app e1231 e7)
private abbrev e1233 : Expr := (Expr.lam e1184 e1232)
private abbrev e1234 : Expr := (Expr.lam e1 e1233)
private abbrev e1235 : Expr := (Expr.lam e621 e1234)
private abbrev e1281 : Expr := (Expr.const 12 [(Level.succ Level.zero)])
private abbrev e1282 : Expr := (Expr.pi e1250 e1)
private abbrev e1283 : Expr := (Expr.lam e1 e1282)
private abbrev e1284 : Expr := (Expr.lam e1 e1283)
private abbrev e1285 : Expr := (Expr.app e1281 e1284)
private abbrev e1286 : Expr := (Expr.app e1285 e5)
private abbrev e1287 : Expr := (Expr.app e1286 e8)
private abbrev e1288 : Expr := (Expr.app e1249 e612)
private abbrev e1289 : Expr := (Expr.lam e1288 e7)
private abbrev e1290 : Expr := (Expr.lam e1 e1289)
private abbrev e1291 : Expr := (Expr.app e1287 e1290)
private abbrev e1292 : Expr := (Expr.app e1249 e76)
private abbrev e1293 : Expr := (Expr.proj 7 0 e5)
private abbrev e1294 : Expr := (Expr.app e1293 e8)
private abbrev e1295 : Expr := (Expr.app e32 e1294)
private abbrev e1296 : Expr := (Expr.lam e1292 e1295)
private abbrev e1297 : Expr := (Expr.lam e1 e1296)
private abbrev e1298 : Expr := (Expr.lam e1 e1297)
private abbrev e1299 : Expr := (Expr.app e1291 e1298)
private abbrev e1300 : Expr := (Expr.app e1299 e7)
private abbrev e1301 : Expr := (Expr.lam e1 e1300)
private abbrev e1302 : Expr := (Expr.lam e1250 e1301)
private abbrev e1303 : Expr := (Expr.lam e1 e1302)
private abbrev e1264 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e1265 : Expr := (Expr.app e169 e132)
private abbrev e1266 : Expr := (Expr.app e1265 e5)
private abbrev e1267 : Expr := (Expr.lam e1 e1266)
private abbrev e1268 : Expr := (Expr.app e1264 e1267)
private abbrev e1269 : Expr := (Expr.app e1268 e8)
private abbrev e1270 : Expr := (Expr.app e7 e127)
private abbrev e1271 : Expr := (Expr.app e1269 e1270)
private abbrev e1272 : Expr := (Expr.app e7 e132)
private abbrev e1273 : Expr := (Expr.app e1272 e5)
private abbrev e1274 : Expr := (Expr.lam e1 e1273)
private abbrev e1275 : Expr := (Expr.app e1271 e1274)
private abbrev e1276 : Expr := (Expr.lam e1258 e1275)
private abbrev e1277 : Expr := (Expr.lam e1255 e1276)
private abbrev e1278 : Expr := (Expr.lam e1 e1277)
private abbrev e1279 : Expr := (Expr.lam e1 e1278)
private abbrev e1280 : Expr := (Expr.lam e1253 e1279)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e106 : Expr := (Expr.const 958 [])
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
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e396 : Expr := (Expr.const 990 [])
private abbrev e5233 : Expr := (Expr.app e97 e4353)
private abbrev e5234 : Expr := (Expr.app e5233 e74)
private abbrev e5235 : Expr := (Expr.pi e5234 e190)
private abbrev e5232 : Expr := (Expr.app e396 e4352)
private abbrev e5238 : Expr := (Expr.app e4391 e4352)
private abbrev e5240 : Expr := (Expr.app e4385 e4353)
private abbrev e5241 : Expr := (Expr.app e5240 e74)
private abbrev e5242 : Expr := (Expr.app e4401 e4353)
private abbrev e5243 : Expr := (Expr.app e5242 e74)
private abbrev e5244 : Expr := (Expr.app e4396 e4352)
private abbrev e5246 : Expr := (Expr.app e38 e4352)
private abbrev e5248 : Expr := (Expr.app e30 e4353)
private abbrev e5249 : Expr := (Expr.app e5248 e74)
private abbrev e5250 : Expr := (Expr.app e37 e4352)
private abbrev e5252 : Expr := (Expr.app e5248 e5)
private abbrev e5253 : Expr := (Expr.lam e1 e5252)
private abbrev e5256 : Expr := (Expr.app e97 e4352)
private abbrev e5281 : Expr := (Expr.app e5256 e4522)
private abbrev e6051 : Expr := (Expr.pi e9 e588)
private abbrev e6052 : Expr := (Expr.pi e9 e6051)
private abbrev e591 : Expr := (Expr.const 978 [Level.zero])
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e6180 : Expr := (Expr.app e5229 e4522)
private abbrev e6418 : Expr := (Expr.pi e0 e22)
private abbrev e6602 : Expr := (Expr.fvar 2 e1)
private abbrev e6942 : Expr := (Expr.app e737 e4352)
private abbrev e6968 : Expr := (Expr.app e6942 e4522)
private abbrev e6969 : Expr := (Expr.app e467 e6968)
private abbrev e6970 : Expr := (Expr.app e6969 e6180)
private abbrev e2359 : Expr := (Expr.pi e1 e0)
private abbrev e7129 : Expr := (Expr.pi e28 e2359)
private abbrev e958 : Expr := (Expr.const 10 [Level.zero])
private abbrev e7130 : Expr := (Expr.pi e5281 e6970)
private abbrev e6344 : Expr := (Expr.fvar 2 e5281)
private abbrev e5257 : Expr := (Expr.app e5256 e5)
private abbrev e6947 : Expr := (Expr.app e6942 e7)
private abbrev e6948 : Expr := (Expr.app e467 e6947)
private abbrev e6156 : Expr := (Expr.app e5229 e7)
private abbrev e6949 : Expr := (Expr.app e6948 e6156)
private abbrev e7126 : Expr := (Expr.pi e5257 e6949)
private abbrev e7127 : Expr := (Expr.pi e1 e7126)
private abbrev e959 : Expr := (Expr.pi e99 e898)
private abbrev e960 : Expr := (Expr.pi e1 e959)
private abbrev e961 : Expr := (Expr.lam e1 e960)
private abbrev e962 : Expr := (Expr.app e958 e961)
private abbrev e7125 : Expr := (Expr.app e962 e4352)
private abbrev e7128 : Expr := (Expr.pi e7125 e7127)
private abbrev e7131 : Expr := (Expr.fvar 1 e7125)
private abbrev e963 : Expr := (Expr.app e962 e5)
private abbrev e964 : Expr := (Expr.app e252 e5)
private abbrev e965 : Expr := (Expr.app e751 e7)
private abbrev e966 : Expr := (Expr.app e467 e965)
private abbrev e674 : Expr := (Expr.app e41 e127)
private abbrev e967 : Expr := (Expr.app e674 e7)
private abbrev e968 : Expr := (Expr.app e966 e967)
private abbrev e969 : Expr := (Expr.pi e964 e968)
private abbrev e970 : Expr := (Expr.pi e1 e969)
private abbrev e971 : Expr := (Expr.pi e963 e970)
private abbrev e972 : Expr := (Expr.pi e1 e971)
private abbrev e7146 : Expr := (Expr.app e5256 e6602)
private abbrev e973 : Expr := (Expr.const 1126 [])
private abbrev e7167 : Expr := (Expr.pi e7125 e6970)
private abbrev e7169 : Expr := (Expr.fvar 2 e7125)
private abbrev e6561 : Expr := (Expr.pi e5281 e9)
private abbrev e7168 : Expr := (Expr.lam e5281 e7167)
private abbrev e6559 : Expr := (Expr.pi e5257 e9)
private abbrev e6560 : Expr := (Expr.pi e1 e6559)
private abbrev e6950 : Expr := (Expr.app e6942 e8)
private abbrev e7162 : Expr := (Expr.app e467 e6950)
private abbrev e6160 : Expr := (Expr.app e5229 e8)
private abbrev e7163 : Expr := (Expr.app e7162 e6160)
private abbrev e7164 : Expr := (Expr.pi e7125 e7163)
private abbrev e7165 : Expr := (Expr.lam e5257 e7164)
private abbrev e7166 : Expr := (Expr.lam e1 e7165)
private abbrev e974 : Expr := (Expr.app e962 e8)
private abbrev e975 : Expr := (Expr.app e467 e899)
private abbrev e675 : Expr := (Expr.app e674 e8)
private abbrev e976 : Expr := (Expr.app e975 e675)
private abbrev e977 : Expr := (Expr.pi e974 e976)
private abbrev e978 : Expr := (Expr.lam e99 e977)
private abbrev e979 : Expr := (Expr.lam e1 e978)
private abbrev e980 : Expr := (Expr.lam e1 e979)
private abbrev e7170 : Expr := (Expr.app e980 e612)
private abbrev e7171 : Expr := (Expr.app e7170 e612)
private abbrev e7172 : Expr := (Expr.app e7171 e5)
private abbrev e7173 : Expr := (Expr.pi e794 e7172)
private abbrev e7174 : Expr := (Expr.app e7170 e33)
private abbrev e7175 : Expr := (Expr.app e7174 e5)
private abbrev e7176 : Expr := (Expr.pi e799 e7175)
private abbrev e7177 : Expr := (Expr.pi e1 e7176)
private abbrev e7178 : Expr := (Expr.app e980 e33)
private abbrev e7179 : Expr := (Expr.app e7178 e612)
private abbrev e7180 : Expr := (Expr.app e7179 e5)
private abbrev e7181 : Expr := (Expr.pi e805 e7180)
private abbrev e7182 : Expr := (Expr.pi e1 e7181)
private abbrev e7183 : Expr := (Expr.app e980 e100)
private abbrev e7184 : Expr := (Expr.app e7183 e33)
private abbrev e7185 : Expr := (Expr.app e7184 e5)
private abbrev e7186 : Expr := (Expr.pi e812 e7185)
private abbrev e7187 : Expr := (Expr.pi e1 e7186)
private abbrev e7188 : Expr := (Expr.pi e1 e7187)
private abbrev e7189 : Expr := (Expr.app e980 e286)
private abbrev e7190 : Expr := (Expr.app e7189 e169)
private abbrev e7191 : Expr := (Expr.app e7190 e132)
private abbrev e7192 : Expr := (Expr.pi e7188 e7191)
private abbrev e7193 : Expr := (Expr.pi e7182 e7192)
private abbrev e7194 : Expr := (Expr.pi e7177 e7193)
private abbrev e7195 : Expr := (Expr.pi e7173 e7194)
private abbrev e7196 : Expr := (Expr.pi e99 e7195)
private abbrev e7197 : Expr := (Expr.pi e1 e7196)
private abbrev e7198 : Expr := (Expr.pi e1 e7197)
private abbrev e981 : Expr := (Expr.app e973 e980)
private abbrev e7199 : Expr := (Expr.app e980 e4352)
private abbrev e7200 : Expr := (Expr.app e7199 e169)
private abbrev e7201 : Expr := (Expr.app e7200 e132)
private abbrev e7202 : Expr := (Expr.pi e7188 e7201)
private abbrev e7203 : Expr := (Expr.pi e7182 e7202)
private abbrev e7204 : Expr := (Expr.pi e7177 e7203)
private abbrev e7205 : Expr := (Expr.pi e7173 e7204)
private abbrev e7206 : Expr := (Expr.pi e5257 e7205)
private abbrev e7207 : Expr := (Expr.pi e1 e7206)
private abbrev e7132 : Expr := (Expr.app e981 e4352)
private abbrev e7208 : Expr := (Expr.app e7199 e6602)
private abbrev e7209 : Expr := (Expr.app e7208 e132)
private abbrev e7210 : Expr := (Expr.pi e7188 e7209)
private abbrev e7211 : Expr := (Expr.pi e7182 e7210)
private abbrev e7212 : Expr := (Expr.pi e7177 e7211)
private abbrev e7213 : Expr := (Expr.pi e7173 e7212)
private abbrev e7214 : Expr := (Expr.pi e7146 e7213)
private abbrev e7147 : Expr := (Expr.app e7132 e6602)
private abbrev e7155 : Expr := (Expr.fvar 3 e7146)
private abbrev e7215 : Expr := (Expr.app e7208 e7155)
private abbrev e7216 : Expr := (Expr.pi e7188 e7215)
private abbrev e7217 : Expr := (Expr.pi e7182 e7216)
private abbrev e7218 : Expr := (Expr.pi e7177 e7217)
private abbrev e7219 : Expr := (Expr.pi e7173 e7218)
private abbrev e7156 : Expr := (Expr.app e7147 e7155)
private abbrev e985 : Expr := (Expr.app e962 e612)
private abbrev e986 : Expr := (Expr.app e737 e612)
private abbrev e987 : Expr := (Expr.app e986 e612)
private abbrev e7222 : Expr := (Expr.app e467 e987)
private abbrev e7223 : Expr := (Expr.app e7222 e7)
private abbrev e7224 : Expr := (Expr.pi e987 e7223)
private abbrev e7225 : Expr := (Expr.pi e9 e7224)
private abbrev e988 : Expr := (Expr.app e476 e987)
private abbrev e989 : Expr := (Expr.app e41 e612)
private abbrev e990 : Expr := (Expr.app e989 e612)
private abbrev e7226 : Expr := (Expr.app e7222 e990)
private abbrev e7227 : Expr := (Expr.pi e987 e7226)
private abbrev e991 : Expr := (Expr.app e988 e990)
private abbrev e7228 : Expr := (Expr.app e736 e7)
private abbrev e7229 : Expr := (Expr.app e7228 e5)
private abbrev e7230 : Expr := (Expr.app e7229 e5)
private abbrev e7231 : Expr := (Expr.pi e5 e7230)
private abbrev e7232 : Expr := (Expr.pi e0 e7231)
private abbrev e998 : Expr := (Expr.const 397 [(Level.succ Level.zero)])
private abbrev e738 : Expr := (Expr.app e737 e5)
private abbrev e7233 : Expr := (Expr.app e738 e5)
private abbrev e7234 : Expr := (Expr.pi e1 e7233)
private abbrev e999 : Expr := (Expr.app e998 e1)
private abbrev e1000 : Expr := (Expr.app e999 e612)
private abbrev e1001 : Expr := (Expr.app e991 e1000)
private abbrev e7235 : Expr := (Expr.pi e985 e7226)
private abbrev e1002 : Expr := (Expr.lam e985 e1001)
private abbrev e7221 : Expr := (Expr.fvar 0 e985)
private abbrev e7236 : Expr := (Expr.pi e794 e7235)
private abbrev e1003 : Expr := (Expr.lam e794 e1002)
private abbrev e7220 : Expr := (Expr.fvar 0 e794)
private abbrev e839 : Expr := (Expr.app e793 e5)
private abbrev e7238 : Expr := (Expr.app e986 e8)
private abbrev e7239 : Expr := (Expr.app e467 e7238)
private abbrev e7240 : Expr := (Expr.app e989 e8)
private abbrev e7241 : Expr := (Expr.app e7239 e7240)
private abbrev e7242 : Expr := (Expr.pi e985 e7241)
private abbrev e7243 : Expr := (Expr.lam e839 e7242)
private abbrev e7244 : Expr := (Expr.lam e1 e7243)
private abbrev e7245 : Expr := (Expr.app e7244 e612)
private abbrev e7246 : Expr := (Expr.lam e794 e7235)
private abbrev e7247 : Expr := (Expr.app e7246 e7220)
private abbrev e7237 : Expr := (Expr.app e7171 e7220)
private abbrev e7157 : Expr := (Expr.app e7156 e1003)
private abbrev e7248 : Expr := (Expr.app e793 e4353)
private abbrev e7249 : Expr := (Expr.app e986 e4353)
private abbrev e7260 : Expr := (Expr.app e467 e7249)
private abbrev e7261 : Expr := (Expr.app e7260 e7)
private abbrev e7262 : Expr := (Expr.pi e5 e7261)
private abbrev e7263 : Expr := (Expr.pi e9 e7262)
private abbrev e7250 : Expr := (Expr.app e485 e7249)
private abbrev e7251 : Expr := (Expr.app e989 e4353)
private abbrev e7264 : Expr := (Expr.app e7260 e7251)
private abbrev e7265 : Expr := (Expr.pi e7251 e7264)
private abbrev e7252 : Expr := (Expr.app e7250 e7251)
private abbrev e7266 : Expr := (Expr.app e32 e612)
private abbrev e7267 : Expr := (Expr.app e97 e7266)
private abbrev e7268 : Expr := (Expr.app e7267 e33)
private abbrev e7269 : Expr := (Expr.pi e839 e7268)
private abbrev e7270 : Expr := (Expr.pi e1 e7269)
private abbrev e1009 : Expr := (Expr.app e106 e612)
private abbrev e7271 : Expr := (Expr.app e793 e4352)
private abbrev e7272 : Expr := (Expr.app e7267 e4353)
private abbrev e7273 : Expr := (Expr.pi e7271 e7272)
private abbrev e7253 : Expr := (Expr.app e1009 e4352)
private abbrev e7274 : Expr := (Expr.app e4385 e74)
private abbrev e7275 : Expr := (Expr.app e7274 e4352)
private abbrev e7276 : Expr := (Expr.app e4385 e612)
private abbrev e7277 : Expr := (Expr.app e7276 e4352)
private abbrev e7278 : Expr := (Expr.app e4401 e612)
private abbrev e7279 : Expr := (Expr.app e7278 e4352)
private abbrev e7280 : Expr := (Expr.app e4401 e74)
private abbrev e7281 : Expr := (Expr.app e7280 e4352)
private abbrev e7282 : Expr := (Expr.app e30 e74)
private abbrev e7283 : Expr := (Expr.app e7282 e4352)
private abbrev e7284 : Expr := (Expr.app e30 e612)
private abbrev e7285 : Expr := (Expr.app e7284 e4352)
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
private abbrev e7254 : Expr := (Expr.app e7253 e4369)
private abbrev e7301 : Expr := (Expr.app e4385 e7266)
private abbrev e7302 : Expr := (Expr.app e7301 e4353)
private abbrev e7303 : Expr := (Expr.app e4391 e612)
private abbrev e7304 : Expr := (Expr.app e7303 e4353)
private abbrev e7305 : Expr := (Expr.app e4396 e612)
private abbrev e7306 : Expr := (Expr.app e7305 e4353)
private abbrev e7307 : Expr := (Expr.app e4401 e7266)
private abbrev e7308 : Expr := (Expr.app e7307 e4353)
private abbrev e7309 : Expr := (Expr.app e30 e7266)
private abbrev e7310 : Expr := (Expr.app e7309 e4353)
private abbrev e7311 : Expr := (Expr.app e38 e612)
private abbrev e7312 : Expr := (Expr.app e7311 e4353)
private abbrev e7313 : Expr := (Expr.app e37 e612)
private abbrev e7314 : Expr := (Expr.app e7313 e4353)
private abbrev e7315 : Expr := (Expr.app e7309 e5)
private abbrev e7316 : Expr := (Expr.lam e1 e7315)
private abbrev e7317 : Expr := (Expr.app e7316 e4353)
private abbrev e7255 : Expr := (Expr.app e7252 e7254)
private abbrev e7318 : Expr := (Expr.pi e985 e7264)
private abbrev e7256 : Expr := (Expr.lam e985 e7255)
private abbrev e7259 : Expr := (Expr.fvar 1 e985)
private abbrev e7319 : Expr := (Expr.pi e7248 e7318)
private abbrev e7257 : Expr := (Expr.lam e7248 e7256)
private abbrev e7258 : Expr := (Expr.fvar 1 e7248)
private abbrev e1005 : Expr := (Expr.app e986 e100)
private abbrev e7320 : Expr := (Expr.app e467 e1005)
private abbrev e1007 : Expr := (Expr.app e989 e100)
private abbrev e7321 : Expr := (Expr.app e7320 e1007)
private abbrev e7322 : Expr := (Expr.pi e985 e7321)
private abbrev e7323 : Expr := (Expr.pi e799 e7322)
private abbrev e7324 : Expr := (Expr.pi e1 e7323)
private abbrev e1006 : Expr := (Expr.app e485 e1005)
private abbrev e1008 : Expr := (Expr.app e1006 e1007)
private abbrev e1010 : Expr := (Expr.app e1009 e8)
private abbrev e1011 : Expr := (Expr.app e112 e8)
private abbrev e1012 : Expr := (Expr.app e1010 e1011)
private abbrev e1013 : Expr := (Expr.app e1008 e1012)
private abbrev e1014 : Expr := (Expr.lam e985 e1013)
private abbrev e1015 : Expr := (Expr.lam e799 e1014)
private abbrev e1016 : Expr := (Expr.lam e1 e1015)
private abbrev e7329 : Expr := (Expr.app e7244 e4353)
private abbrev e7325 : Expr := (Expr.app e7170 e4353)
private abbrev e7330 : Expr := (Expr.lam e7248 e7318)
private abbrev e7331 : Expr := (Expr.app e7330 e7258)
private abbrev e7328 : Expr := (Expr.app e7325 e7258)
private abbrev e7326 : Expr := (Expr.app e7325 e5)
private abbrev e7327 : Expr := (Expr.pi e7248 e7326)
private abbrev e7158 : Expr := (Expr.app e7157 e1016)
private abbrev e7332 : Expr := (Expr.app e5233 e612)
private abbrev e7333 : Expr := (Expr.app e962 e4353)
private abbrev e7351 : Expr := (Expr.app e193 e7332)
private abbrev e7352 : Expr := (Expr.pi e7351 e8)
private abbrev e7353 : Expr := (Expr.pi e7332 e7352)
private abbrev e7354 : Expr := (Expr.pi e9 e7353)
private abbrev e7334 : Expr := (Expr.app e591 e7332)
private abbrev e7335 : Expr := (Expr.app e737 e4353)
private abbrev e7336 : Expr := (Expr.app e7335 e612)
private abbrev e7337 : Expr := (Expr.app e467 e7336)
private abbrev e7338 : Expr := (Expr.app e41 e4353)
private abbrev e7339 : Expr := (Expr.app e7338 e612)
private abbrev e7340 : Expr := (Expr.app e7337 e7339)
private abbrev e7355 : Expr := (Expr.pi e7351 e7340)
private abbrev e7356 : Expr := (Expr.pi e7332 e7355)
private abbrev e7341 : Expr := (Expr.app e7334 e7340)
private abbrev e7346 : Expr := (Expr.fvar 1 e7332)
private abbrev e7347 : Expr := (Expr.app e7341 e7346)
private abbrev e7357 : Expr := (Expr.app e192 e7332)
private abbrev e7358 : Expr := (Expr.pi e7332 e190)
private abbrev e7359 : Expr := (Expr.app e5240 e612)
private abbrev e7360 : Expr := (Expr.app e5242 e612)
private abbrev e7361 : Expr := (Expr.app e5248 e612)
private abbrev e7348 : Expr := (Expr.app e7347 e5232)
private abbrev e7362 : Expr := (Expr.pi e7333 e7340)
private abbrev e7349 : Expr := (Expr.lam e7333 e7348)
private abbrev e7350 : Expr := (Expr.fvar 2 e7333)
private abbrev e7363 : Expr := (Expr.pi e7332 e7362)
private abbrev e7342 : Expr := (Expr.app e7341 e7)
private abbrev e7343 : Expr := (Expr.app e7342 e5232)
private abbrev e7344 : Expr := (Expr.lam e7333 e7343)
private abbrev e7345 : Expr := (Expr.lam e7332 e7344)
private abbrev e1018 : Expr := (Expr.app e962 e33)
private abbrev e1021 : Expr := (Expr.app e737 e100)
private abbrev e1022 : Expr := (Expr.app e1021 e612)
private abbrev e1023 : Expr := (Expr.app e467 e1022)
private abbrev e1024 : Expr := (Expr.app e41 e100)
private abbrev e1025 : Expr := (Expr.app e1024 e612)
private abbrev e1026 : Expr := (Expr.app e1023 e1025)
private abbrev e7364 : Expr := (Expr.pi e1018 e1026)
private abbrev e7365 : Expr := (Expr.pi e805 e7364)
private abbrev e7366 : Expr := (Expr.pi e1 e7365)
private abbrev e1019 : Expr := (Expr.app e101 e612)
private abbrev e1020 : Expr := (Expr.app e591 e1019)
private abbrev e1027 : Expr := (Expr.app e1020 e1026)
private abbrev e1028 : Expr := (Expr.app e1027 e7)
private abbrev e1029 : Expr := (Expr.app e396 e8)
private abbrev e1030 : Expr := (Expr.app e1028 e1029)
private abbrev e1031 : Expr := (Expr.lam e1018 e1030)
private abbrev e1032 : Expr := (Expr.lam e805 e1031)
private abbrev e1033 : Expr := (Expr.lam e1 e1032)
private abbrev e7372 : Expr := (Expr.app e5233 e5)
private abbrev e7373 : Expr := (Expr.app e7335 e8)
private abbrev e7374 : Expr := (Expr.app e467 e7373)
private abbrev e7375 : Expr := (Expr.app e7338 e8)
private abbrev e7376 : Expr := (Expr.app e7374 e7375)
private abbrev e7377 : Expr := (Expr.pi e7333 e7376)
private abbrev e7378 : Expr := (Expr.lam e7372 e7377)
private abbrev e7379 : Expr := (Expr.lam e1 e7378)
private abbrev e7367 : Expr := (Expr.app e980 e4353)
private abbrev e7380 : Expr := (Expr.app e7379 e612)
private abbrev e7368 : Expr := (Expr.app e7367 e612)
private abbrev e7381 : Expr := (Expr.lam e7332 e7362)
private abbrev e7382 : Expr := (Expr.app e7381 e7346)
private abbrev e7371 : Expr := (Expr.app e7368 e7346)
private abbrev e7369 : Expr := (Expr.app e7368 e5)
private abbrev e7370 : Expr := (Expr.pi e7332 e7369)
private abbrev e7159 : Expr := (Expr.app e7158 e1033)
private abbrev e7426 : Expr := (Expr.app e5233 e6099)
private abbrev e1039 : Expr := (Expr.const 987 [])
private abbrev e7383 : Expr := (Expr.app e5233 e76)
private abbrev e5260 : Expr := (Expr.app e5256 e7)
private abbrev e7468 : Expr := (Expr.pi e7383 e5260)
private abbrev e7469 : Expr := (Expr.pi e1 e7468)
private abbrev e7384 : Expr := (Expr.app e1039 e4352)
private abbrev e7470 : Expr := (Expr.pi e7426 e5281)
private abbrev e7427 : Expr := (Expr.app e7384 e4522)
private abbrev e7456 : Expr := (Expr.fvar 2 e7426)
private abbrev e7457 : Expr := (Expr.app e7427 e7456)
private abbrev e1043 : Expr := (Expr.const 1125 [])
private abbrev e6943 : Expr := (Expr.app e6942 e5)
private abbrev e6944 : Expr := (Expr.app e467 e6943)
private abbrev e6150 : Expr := (Expr.app e5229 e5)
private abbrev e6945 : Expr := (Expr.app e6944 e6150)
private abbrev e6946 : Expr := (Expr.pi e6945 e9)
private abbrev e6951 : Expr := (Expr.app e6942 e127)
private abbrev e6952 : Expr := (Expr.app e476 e6951)
private abbrev e6161 : Expr := (Expr.app e5229 e127)
private abbrev e6953 : Expr := (Expr.app e6952 e6161)
private abbrev e6954 : Expr := (Expr.app e6953 e5)
private abbrev e6955 : Expr := (Expr.app e8 e6954)
private abbrev e6956 : Expr := (Expr.pi e6950 e6955)
private abbrev e6957 : Expr := (Expr.app e6942 e132)
private abbrev e6958 : Expr := (Expr.app e485 e6957)
private abbrev e6168 : Expr := (Expr.app e5229 e132)
private abbrev e6959 : Expr := (Expr.app e6958 e6168)
private abbrev e6960 : Expr := (Expr.app e6959 e5)
private abbrev e6961 : Expr := (Expr.app e127 e6960)
private abbrev e6962 : Expr := (Expr.pi e6161 e6961)
private abbrev e6963 : Expr := (Expr.pi e6962 e147)
private abbrev e6964 : Expr := (Expr.pi e6956 e6963)
private abbrev e6965 : Expr := (Expr.pi e6949 e6964)
private abbrev e6966 : Expr := (Expr.pi e6946 e6965)
private abbrev e6967 : Expr := (Expr.pi e1 e6966)
private abbrev e7387 : Expr := (Expr.app e1043 e4352)
private abbrev e6971 : Expr := (Expr.pi e6970 e9)
private abbrev e6972 : Expr := (Expr.app e476 e6968)
private abbrev e6973 : Expr := (Expr.app e6972 e6180)
private abbrev e6974 : Expr := (Expr.app e6973 e5)
private abbrev e6975 : Expr := (Expr.app e8 e6974)
private abbrev e6976 : Expr := (Expr.pi e6968 e6975)
private abbrev e6977 : Expr := (Expr.app e485 e6968)
private abbrev e6978 : Expr := (Expr.app e6977 e6180)
private abbrev e6979 : Expr := (Expr.app e6978 e5)
private abbrev e6980 : Expr := (Expr.app e127 e6979)
private abbrev e6981 : Expr := (Expr.pi e6180 e6980)
private abbrev e6982 : Expr := (Expr.pi e6981 e147)
private abbrev e6983 : Expr := (Expr.pi e6976 e6982)
private abbrev e6984 : Expr := (Expr.pi e6970 e6983)
private abbrev e6985 : Expr := (Expr.pi e6971 e6984)
private abbrev e7429 : Expr := (Expr.app e7387 e4522)
private abbrev e7430 : Expr := (Expr.app e7335 e6099)
private abbrev e7431 : Expr := (Expr.app e467 e7430)
private abbrev e7432 : Expr := (Expr.app e7338 e6099)
private abbrev e7433 : Expr := (Expr.app e7431 e7432)
private abbrev e7434 : Expr := (Expr.lam e6970 e7433)
private abbrev e6986 : Expr := (Expr.fvar 2 e6970)
private abbrev e7475 : Expr := (Expr.app e7434 e6974)
private abbrev e7476 : Expr := (Expr.pi e6968 e7475)
private abbrev e7477 : Expr := (Expr.app e7434 e6979)
private abbrev e7478 : Expr := (Expr.pi e6180 e7477)
private abbrev e7479 : Expr := (Expr.app e7434 e8)
private abbrev e7480 : Expr := (Expr.pi e7478 e7479)
private abbrev e7481 : Expr := (Expr.pi e7476 e7480)
private abbrev e7482 : Expr := (Expr.pi e6970 e7481)
private abbrev e7435 : Expr := (Expr.app e7429 e7434)
private abbrev e7460 : Expr := (Expr.fvar 3 e7333)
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
private abbrev e7497 : Expr := (Expr.app e7496 e961)
private abbrev e7498 : Expr := (Expr.app e7497 e4353)
private abbrev e7499 : Expr := (Expr.app e961 e7)
private abbrev e7500 : Expr := (Expr.app e7488 e7499)
private abbrev e7501 : Expr := (Expr.app e7500 e5)
private abbrev e7502 : Expr := (Expr.lam e0 e7501)
private abbrev e7503 : Expr := (Expr.lam e1 e7502)
private abbrev e7504 : Expr := (Expr.app e7487 e7503)
private abbrev e7505 : Expr := (Expr.app e7504 e5)
private abbrev e7506 : Expr := (Expr.lam e1 e7505)
private abbrev e7507 : Expr := (Expr.app e7506 e4353)
private abbrev e7508 : Expr := (Expr.app e7504 e4353)
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7510 : Expr := (Expr.pi e1 e7509)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e627 : Expr := (Expr.app e127 e33)
private abbrev e628 : Expr := (Expr.pi e228 e627)
private abbrev e629 : Expr := (Expr.pi e1 e628)
private abbrev e521 : Expr := (Expr.app e7 e5)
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
private abbrev e7529 : Expr := (Expr.app e7528 e7486)
private abbrev e7530 : Expr := (Expr.app e7529 e7503)
private abbrev e7531 : Expr := (Expr.app e7530 e4352)
private abbrev e7532 : Expr := (Expr.app e7484 e612)
private abbrev e7533 : Expr := (Expr.app e7484 e5)
private abbrev e7534 : Expr := (Expr.app e7484 e33)
private abbrev e7535 : Expr := (Expr.pi e7533 e7534)
private abbrev e7536 : Expr := (Expr.pi e1 e7535)
private abbrev e7537 : Expr := (Expr.app e7485 e8)
private abbrev e7538 : Expr := (Expr.app e7537 e7)
private abbrev e7539 : Expr := (Expr.app e7538 e5)
private abbrev e7540 : Expr := (Expr.app e521 e7539)
private abbrev e7541 : Expr := (Expr.lam e1 e7540)
private abbrev e7542 : Expr := (Expr.lam e7536 e7541)
private abbrev e7543 : Expr := (Expr.lam e7532 e7542)
private abbrev e7544 : Expr := (Expr.app e7543 e7486)
private abbrev e7545 : Expr := (Expr.app e7487 e7)
private abbrev e7546 : Expr := (Expr.app e7545 e5)
private abbrev e7547 : Expr := (Expr.app e521 e7546)
private abbrev e7548 : Expr := (Expr.lam e1 e7547)
private abbrev e7549 : Expr := (Expr.lam e7536 e7548)
private abbrev e7550 : Expr := (Expr.app e7549 e7503)
private abbrev e7551 : Expr := (Expr.app e7503 e5)
private abbrev e7552 : Expr := (Expr.app e7551 e7505)
private abbrev e7553 : Expr := (Expr.lam e1 e7552)
private abbrev e7554 : Expr := (Expr.app e7553 e4352)
private abbrev e7555 : Expr := (Expr.app e7503 e4352)
private abbrev e7556 : Expr := (Expr.app e7504 e4352)
private abbrev e7557 : Expr := (Expr.app e7555 e7556)
private abbrev e7558 : Expr := (Expr.app e961 e4352)
private abbrev e7559 : Expr := (Expr.app e7488 e7558)
private abbrev e7560 : Expr := (Expr.app e7559 e5)
private abbrev e7561 : Expr := (Expr.lam e0 e7560)
private abbrev e7562 : Expr := (Expr.app e7561 e7556)
private abbrev e7563 : Expr := (Expr.app e7559 e7556)
private abbrev e7461 : Expr := (Expr.proj 7 0 e7460)
private abbrev e7462 : Expr := (Expr.app e7461 e4522)
private abbrev e7471 : Expr := (Expr.app e7462 e7457)
private abbrev e7578 : Expr := (Expr.app e7434 e7471)
private abbrev e7579 : Expr := (Expr.pi e7478 e7578)
private abbrev e7580 : Expr := (Expr.pi e7476 e7579)
private abbrev e7472 : Expr := (Expr.app e7435 e7471)
private abbrev e7584 : Expr := (Expr.app e7431 e7)
private abbrev e7585 : Expr := (Expr.pi e7430 e7584)
private abbrev e7586 : Expr := (Expr.pi e9 e7585)
private abbrev e7439 : Expr := (Expr.app e476 e7430)
private abbrev e7587 : Expr := (Expr.pi e7430 e7433)
private abbrev e7440 : Expr := (Expr.app e7439 e7432)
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
private abbrev e7615 : Expr := (Expr.pi e6943 e9)
private abbrev e7616 : Expr := (Expr.pi e1 e7615)
private abbrev e7617 : Expr := (Expr.app e5 e4352)
private abbrev e7618 : Expr := (Expr.app e1636 e4352)
private abbrev e7619 : Expr := (Expr.app e7617 e7618)
private abbrev e7620 : Expr := (Expr.pi e6943 e1076)
private abbrev e7621 : Expr := (Expr.pi e1 e7620)
private abbrev e7622 : Expr := (Expr.pi e7619 e7621)
private abbrev e7623 : Expr := (Expr.pi e7616 e7622)
private abbrev e7400 : Expr := (Expr.app e1084 e4352)
private abbrev e7625 : Expr := (Expr.pi e6968 e9)
private abbrev e7624 : Expr := (Expr.lam e6968 e7430)
private abbrev e7581 : Expr := (Expr.fvar 2 e6968)
private abbrev e7401 : Expr := (Expr.app e7335 e33)
private abbrev e7402 : Expr := (Expr.lam e6943 e7401)
private abbrev e7403 : Expr := (Expr.lam e1 e7402)
private abbrev e7626 : Expr := (Expr.app e7403 e4352)
private abbrev e7627 : Expr := (Expr.app e7626 e7618)
private abbrev e7628 : Expr := (Expr.app e7403 e7)
private abbrev e7629 : Expr := (Expr.app e7628 e5)
private abbrev e7630 : Expr := (Expr.pi e6943 e7629)
private abbrev e7631 : Expr := (Expr.pi e1 e7630)
private abbrev e7632 : Expr := (Expr.pi e7627 e7631)
private abbrev e7404 : Expr := (Expr.app e7400 e7403)
private abbrev e7633 : Expr := (Expr.app e7335 e4353)
private abbrev e7405 : Expr := (Expr.app e999 e4353)
private abbrev e7634 : Expr := (Expr.app e6942 e4352)
private abbrev e7635 : Expr := (Expr.lam e7634 e7633)
private abbrev e7636 : Expr := (Expr.app e7635 e7618)
private abbrev e7406 : Expr := (Expr.app e7404 e7405)
private abbrev e7637 : Expr := (Expr.app e7403 e4522)
private abbrev e7638 : Expr := (Expr.app e7637 e5)
private abbrev e7639 : Expr := (Expr.pi e6968 e7638)
private abbrev e7441 : Expr := (Expr.app e7406 e4522)
private abbrev e7640 : Expr := (Expr.app e7637 e7581)
private abbrev e7582 : Expr := (Expr.app e7441 e7581)
private abbrev e7641 : Expr := (Expr.app e7624 e7581)
private abbrev e7583 : Expr := (Expr.app e7440 e7582)
private abbrev e7642 : Expr := (Expr.pi e6968 e7433)
private abbrev e7442 : Expr := (Expr.app e7441 e5)
private abbrev e7443 : Expr := (Expr.app e7440 e7442)
private abbrev e7444 : Expr := (Expr.lam e6968 e7443)
private abbrev e7643 : Expr := (Expr.app e6973 e7581)
private abbrev e7644 : Expr := (Expr.app e7434 e7643)
private abbrev e7473 : Expr := (Expr.app e7472 e7444)
private abbrev e7648 : Expr := (Expr.pi e5 e7584)
private abbrev e7649 : Expr := (Expr.pi e9 e7648)
private abbrev e7446 : Expr := (Expr.app e485 e7430)
private abbrev e7650 : Expr := (Expr.pi e7432 e7433)
private abbrev e7447 : Expr := (Expr.app e7446 e7432)
private abbrev e7651 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e7652 : Expr := (Expr.app e7651 e0)
private abbrev e7653 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e7654 : Expr := (Expr.app e7653 e8)
private abbrev e7655 : Expr := (Expr.app e7654 e7)
private abbrev e7656 : Expr := (Expr.app e7655 e5)
private abbrev e7657 : Expr := (Expr.pi e7656 e1116)
private abbrev e7658 : Expr := (Expr.pi e7652 e7657)
private abbrev e7659 : Expr := (Expr.pi e0 e7658)
private abbrev e7660 : Expr := (Expr.pi e0 e7659)
private abbrev e1126 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e7661 : Expr := (Expr.app e7653 e1)
private abbrev e7662 : Expr := (Expr.app e7661 e7)
private abbrev e7663 : Expr := (Expr.app e7662 e5)
private abbrev e7664 : Expr := (Expr.pi e1 e548)
private abbrev e7665 : Expr := (Expr.pi e7663 e7664)
private abbrev e7666 : Expr := (Expr.pi e7652 e7665)
private abbrev e7667 : Expr := (Expr.pi e0 e7666)
private abbrev e1127 : Expr := (Expr.app e1126 e1)
private abbrev e7668 : Expr := (Expr.app e7661 e1)
private abbrev e7669 : Expr := (Expr.app e7668 e5)
private abbrev e2790 : Expr := (Expr.pi e1 e127)
private abbrev e7670 : Expr := (Expr.pi e1 e2790)
private abbrev e7671 : Expr := (Expr.pi e7669 e7670)
private abbrev e7672 : Expr := (Expr.pi e7652 e7671)
private abbrev e1128 : Expr := (Expr.app e1127 e1)
private abbrev e7673 : Expr := (Expr.lam e7509 e5)
private abbrev e7674 : Expr := (Expr.app e7673 e0)
private abbrev e7675 : Expr := (Expr.app e7668 e1)
private abbrev e7676 : Expr := (Expr.pi e7675 e1179)
private abbrev e1129 : Expr := (Expr.app e1128 e1)
private abbrev e7677 : Expr := (Expr.app e1170 e5)
private abbrev e7678 : Expr := (Expr.app e7653 e7)
private abbrev e7679 : Expr := (Expr.app e7678 e7)
private abbrev e7680 : Expr := (Expr.app e7679 e7)
private abbrev e7681 : Expr := (Expr.pi e7677 e7680)
private abbrev e7682 : Expr := (Expr.pi e0 e7681)
private abbrev e1168 : Expr := (Expr.const 101 [Level.zero])
private abbrev e7683 : Expr := (Expr.pi e1171 e7675)
private abbrev e1169 : Expr := (Expr.app e1168 e1)
private abbrev e1311 : Expr := (Expr.const 96 [])
private abbrev e1312 : Expr := (Expr.app e1169 e1311)
private abbrev e1313 : Expr := (Expr.app e1129 e1312)
private abbrev e7414 : Expr := (Expr.app e1313 e4352)
private abbrev e1315 : Expr := (Expr.natLit 1)
private abbrev e7684 : Expr := (Expr.app e59 e1315)
private abbrev e7685 : Expr := (Expr.pi e7684 e1)
private abbrev e1316 : Expr := (Expr.app e55 e1315)
private abbrev e1317 : Expr := (Expr.app e72 e1315)
private abbrev e1318 : Expr := (Expr.app e1316 e1317)
private abbrev e7415 : Expr := (Expr.app e7414 e1318)
private abbrev e7686 : Expr := (Expr.app e97 e7415)
private abbrev e7687 : Expr := (Expr.app e7686 e5)
private abbrev e7688 : Expr := (Expr.app e32 e7415)
private abbrev e7689 : Expr := (Expr.app e97 e7688)
private abbrev e7690 : Expr := (Expr.app e7689 e33)
private abbrev e7691 : Expr := (Expr.pi e7687 e7690)
private abbrev e7692 : Expr := (Expr.pi e1 e7691)
private abbrev e7416 : Expr := (Expr.app e106 e7415)
private abbrev e7693 : Expr := (Expr.app e7686 e4522)
private abbrev e7694 : Expr := (Expr.app e7689 e6099)
private abbrev e7695 : Expr := (Expr.pi e7693 e7694)
private abbrev e7448 : Expr := (Expr.app e7416 e4522)
private abbrev e7645 : Expr := (Expr.fvar 2 e6180)
private abbrev e7696 : Expr := (Expr.app e5238 e4522)
private abbrev e7697 : Expr := (Expr.app e4385 e7415)
private abbrev e7698 : Expr := (Expr.app e7697 e4522)
private abbrev e7699 : Expr := (Expr.app e4401 e7415)
private abbrev e7700 : Expr := (Expr.app e7699 e4522)
private abbrev e7701 : Expr := (Expr.app e5244 e4522)
private abbrev e7702 : Expr := (Expr.app e5246 e4522)
private abbrev e7703 : Expr := (Expr.app e30 e7415)
private abbrev e7704 : Expr := (Expr.app e7703 e4522)
private abbrev e7705 : Expr := (Expr.app e5250 e4522)
private abbrev e7706 : Expr := (Expr.app e5253 e4522)
private abbrev e7707 : Expr := (Expr.app e5248 e4522)
private abbrev e7708 : Expr := (Expr.lam e7656 e1121)
private abbrev e7709 : Expr := (Expr.lam e7652 e7708)
private abbrev e7710 : Expr := (Expr.lam e0 e7709)
private abbrev e7711 : Expr := (Expr.lam e0 e7710)
private abbrev e7712 : Expr := (Expr.app e7711 e1)
private abbrev e7713 : Expr := (Expr.app e7712 e1)
private abbrev e7714 : Expr := (Expr.app e7713 e1)
private abbrev e7715 : Expr := (Expr.app e7714 e1312)
private abbrev e7716 : Expr := (Expr.app e7715 e4352)
private abbrev e7717 : Expr := (Expr.app e7716 e1318)
private abbrev e7718 : Expr := (Expr.lam e7663 e1121)
private abbrev e7719 : Expr := (Expr.lam e7652 e7718)
private abbrev e7720 : Expr := (Expr.lam e0 e7719)
private abbrev e7721 : Expr := (Expr.app e7720 e1)
private abbrev e7722 : Expr := (Expr.lam e7669 e1121)
private abbrev e7723 : Expr := (Expr.lam e7652 e7722)
private abbrev e7724 : Expr := (Expr.app e7723 e1)
private abbrev e7725 : Expr := (Expr.lam e7675 e1121)
private abbrev e7726 : Expr := (Expr.app e7725 e1312)
private abbrev e7727 : Expr := (Expr.proj 97 0 e1312)
private abbrev e7728 : Expr := (Expr.app e7727 e4352)
private abbrev e7729 : Expr := (Expr.app e7728 e1318)
private abbrev e7730 : Expr := (Expr.const 98 [Level.zero,Level.zero,Level.zero])
private abbrev e7731 : Expr := (Expr.app e7730 e7)
private abbrev e7732 : Expr := (Expr.app e7731 e7)
private abbrev e7733 : Expr := (Expr.app e7732 e7)
private abbrev e7734 : Expr := (Expr.const 95 [Level.zero])
private abbrev e7735 : Expr := (Expr.app e7734 e127)
private abbrev e7736 : Expr := (Expr.app e7735 e8)
private abbrev e7737 : Expr := (Expr.app e7736 e7)
private abbrev e7738 : Expr := (Expr.app e7737 e5)
private abbrev e7739 : Expr := (Expr.lam e8 e7738)
private abbrev e7740 : Expr := (Expr.lam e7 e7739)
private abbrev e7741 : Expr := (Expr.app e7733 e7740)
private abbrev e7742 : Expr := (Expr.lam e7677 e7741)
private abbrev e7743 : Expr := (Expr.lam e0 e7742)
private abbrev e7744 : Expr := (Expr.app e7743 e1)
private abbrev e7745 : Expr := (Expr.app e7744 e1311)
private abbrev e7746 : Expr := (Expr.app e7730 e1)
private abbrev e7747 : Expr := (Expr.app e7746 e1)
private abbrev e7748 : Expr := (Expr.app e7747 e1)
private abbrev e7749 : Expr := (Expr.app e7734 e1)
private abbrev e7750 : Expr := (Expr.app e7749 e8)
private abbrev e7751 : Expr := (Expr.app e7750 e7)
private abbrev e7752 : Expr := (Expr.app e7751 e5)
private abbrev e7753 : Expr := (Expr.lam e1 e7752)
private abbrev e7754 : Expr := (Expr.lam e1 e7753)
private abbrev e7755 : Expr := (Expr.app e7748 e7754)
private abbrev e7756 : Expr := (Expr.lam e1171 e7755)
private abbrev e7757 : Expr := (Expr.app e7756 e1311)
private abbrev e7758 : Expr := (Expr.app e7749 e1311)
private abbrev e7759 : Expr := (Expr.app e7758 e7)
private abbrev e7760 : Expr := (Expr.app e7759 e5)
private abbrev e7761 : Expr := (Expr.lam e1 e7760)
private abbrev e7762 : Expr := (Expr.lam e1 e7761)
private abbrev e7763 : Expr := (Expr.app e7748 e7762)
private abbrev e7764 : Expr := (Expr.app e7762 e4352)
private abbrev e7765 : Expr := (Expr.app e7758 e4352)
private abbrev e7766 : Expr := (Expr.app e7765 e5)
private abbrev e7767 : Expr := (Expr.lam e1 e7766)
private abbrev e7768 : Expr := (Expr.app e7767 e1318)
private abbrev e7769 : Expr := (Expr.app e7765 e1318)
private abbrev e7770 : Expr := (Expr.lam e7677 e1155)
private abbrev e7771 : Expr := (Expr.lam e0 e7770)
private abbrev e7772 : Expr := (Expr.app e7771 e1)
private abbrev e7773 : Expr := (Expr.app e7772 e1311)
private abbrev e7774 : Expr := (Expr.app e7773 e4352)
private abbrev e7775 : Expr := (Expr.app e7774 e1318)
private abbrev e7776 : Expr := (Expr.lam e1171 e1155)
private abbrev e7777 : Expr := (Expr.app e7776 e1311)
private abbrev e7778 : Expr := (Expr.proj 92 0 e1311)
private abbrev e7779 : Expr := (Expr.app e7778 e4352)
private abbrev e7780 : Expr := (Expr.app e7779 e1318)
private abbrev e7781 : Expr := (Expr.app e1309 e4352)
private abbrev e7782 : Expr := (Expr.app e7781 e1318)
private abbrev e7785 : Expr := (Expr.app e1305 e4352)
private abbrev e7786 : Expr := (Expr.lam e1 e7785)
private abbrev e7783 : Expr := (Expr.app e1308 e4352)
private abbrev e7787 : Expr := (Expr.app e7786 e1318)
private abbrev e7784 : Expr := (Expr.app e7783 e1318)
private abbrev e7788 : Expr := (Expr.app e1246 e1318)
private abbrev e7789 : Expr := (Expr.app e7788 e1304)
private abbrev e7790 : Expr := (Expr.app e7789 e4352)
private abbrev e7791 : Expr := (Expr.app e1248 e8)
private abbrev e7792 : Expr := (Expr.app e7791 e5)
private abbrev e7793 : Expr := (Expr.pi e7792 e949)
private abbrev e7794 : Expr := (Expr.pi e1 e7793)
private abbrev e7795 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e7796 : Expr := (Expr.app e7795 e8)
private abbrev e7797 : Expr := (Expr.app e7796 e7)
private abbrev e7798 : Expr := (Expr.app e7797 e5)
private abbrev e7799 : Expr := (Expr.proj 7 0 e7798)
private abbrev e7800 : Expr := (Expr.lam e7794 e7799)
private abbrev e7801 : Expr := (Expr.lam e1 e7800)
private abbrev e7802 : Expr := (Expr.lam e2359 e7801)
private abbrev e7803 : Expr := (Expr.app e7802 e1245)
private abbrev e7804 : Expr := (Expr.app e7803 e1318)
private abbrev e7805 : Expr := (Expr.app e7804 e1304)
private abbrev e7806 : Expr := (Expr.app e7805 e4352)
private abbrev e7807 : Expr := (Expr.app e1245 e7)
private abbrev e7808 : Expr := (Expr.pi e1250 e7807)
private abbrev e7809 : Expr := (Expr.pi e1 e7808)
private abbrev e7810 : Expr := (Expr.app e7795 e1245)
private abbrev e7811 : Expr := (Expr.app e7810 e7)
private abbrev e7812 : Expr := (Expr.app e7811 e5)
private abbrev e7813 : Expr := (Expr.proj 7 0 e7812)
private abbrev e7814 : Expr := (Expr.lam e7809 e7813)
private abbrev e7815 : Expr := (Expr.lam e1 e7814)
private abbrev e7816 : Expr := (Expr.app e7815 e1318)
private abbrev e7817 : Expr := (Expr.app e7810 e1318)
private abbrev e7818 : Expr := (Expr.app e7817 e5)
private abbrev e7819 : Expr := (Expr.proj 7 0 e7818)
private abbrev e7820 : Expr := (Expr.lam e7809 e7819)
private abbrev e7821 : Expr := (Expr.app e7820 e1304)
private abbrev e7822 : Expr := (Expr.app e7817 e1304)
private abbrev e7823 : Expr := (Expr.proj 7 0 e7822)
private abbrev e7824 : Expr := (Expr.app e7823 e4352)
private abbrev e7825 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e7826 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e7827 : Expr := (Expr.app e7826 e154)
private abbrev e7828 : Expr := (Expr.app e1248 e127)
private abbrev e7829 : Expr := (Expr.app e7828 e5)
private abbrev e7830 : Expr := (Expr.app e7827 e7829)
private abbrev e7831 : Expr := (Expr.lam e1 e7830)
private abbrev e7832 : Expr := (Expr.app e7825 e7831)
private abbrev e7833 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e7834 : Expr := (Expr.app e7833 e613)
private abbrev e7835 : Expr := (Expr.app e7834 e7486)
private abbrev e7836 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e7837 : Expr := (Expr.app e626 e7836)
private abbrev e7838 : Expr := (Expr.app e7835 e7837)
private abbrev e7839 : Expr := (Expr.app e7838 e7836)
private abbrev e7840 : Expr := (Expr.app e7832 e7839)
private abbrev e7841 : Expr := (Expr.app e7833 e1217)
private abbrev e7842 : Expr := (Expr.app e7826 e1219)
private abbrev e7843 : Expr := (Expr.app e1248 e132)
private abbrev e7844 : Expr := (Expr.app e7843 e7)
private abbrev e7845 : Expr := (Expr.app e7842 e7844)
private abbrev e7846 : Expr := (Expr.app e7841 e7845)
private abbrev e7847 : Expr := (Expr.app e7846 e1226)
private abbrev e7848 : Expr := (Expr.app e7847 e5)
private abbrev e7849 : Expr := (Expr.lam e7830 e7848)
private abbrev e7850 : Expr := (Expr.lam e1 e7849)
private abbrev e7851 : Expr := (Expr.app e7840 e7850)
private abbrev e7852 : Expr := (Expr.app e7851 e7)
private abbrev e7853 : Expr := (Expr.lam e7794 e7852)
private abbrev e7854 : Expr := (Expr.lam e1 e7853)
private abbrev e7855 : Expr := (Expr.lam e2359 e7854)
private abbrev e7856 : Expr := (Expr.app e7855 e1245)
private abbrev e7857 : Expr := (Expr.app e7856 e1318)
private abbrev e7858 : Expr := (Expr.app e7857 e1304)
private abbrev e7859 : Expr := (Expr.app e1245 e5)
private abbrev e7860 : Expr := (Expr.app e7826 e7859)
private abbrev e7861 : Expr := (Expr.app e7860 e1250)
private abbrev e7862 : Expr := (Expr.lam e1 e7861)
private abbrev e7863 : Expr := (Expr.app e7825 e7862)
private abbrev e7864 : Expr := (Expr.app e1245 e612)
private abbrev e7865 : Expr := (Expr.app e7833 e7864)
private abbrev e7866 : Expr := (Expr.app e7865 e7486)
private abbrev e7867 : Expr := (Expr.app e7866 e7837)
private abbrev e7868 : Expr := (Expr.app e7867 e7836)
private abbrev e7869 : Expr := (Expr.app e7863 e7868)
private abbrev e7870 : Expr := (Expr.app e1245 e33)
private abbrev e7871 : Expr := (Expr.app e7833 e7870)
private abbrev e7872 : Expr := (Expr.app e7826 e7807)
private abbrev e7873 : Expr := (Expr.app e1249 e7)
private abbrev e7874 : Expr := (Expr.app e7872 e7873)
private abbrev e7875 : Expr := (Expr.app e7871 e7874)
private abbrev e7876 : Expr := (Expr.app e7875 e1226)
private abbrev e7877 : Expr := (Expr.app e7876 e5)
private abbrev e7878 : Expr := (Expr.lam e7861 e7877)
private abbrev e7879 : Expr := (Expr.lam e1 e7878)
private abbrev e7880 : Expr := (Expr.app e7869 e7879)
private abbrev e7881 : Expr := (Expr.app e7880 e7)
private abbrev e7882 : Expr := (Expr.lam e7809 e7881)
private abbrev e7883 : Expr := (Expr.lam e1 e7882)
private abbrev e7884 : Expr := (Expr.app e7883 e1318)
private abbrev e7885 : Expr := (Expr.app e7880 e1318)
private abbrev e7886 : Expr := (Expr.lam e7809 e7885)
private abbrev e7887 : Expr := (Expr.app e7886 e1304)
private abbrev e7888 : Expr := (Expr.app e1304 e612)
private abbrev e7889 : Expr := (Expr.app e7888 e7836)
private abbrev e7890 : Expr := (Expr.app e7866 e7889)
private abbrev e7891 : Expr := (Expr.app e7890 e7836)
private abbrev e7892 : Expr := (Expr.app e7863 e7891)
private abbrev e7893 : Expr := (Expr.app e1304 e33)
private abbrev e7894 : Expr := (Expr.app e7893 e5)
private abbrev e7895 : Expr := (Expr.app e7875 e7894)
private abbrev e7896 : Expr := (Expr.app e7895 e5)
private abbrev e7897 : Expr := (Expr.lam e7861 e7896)
private abbrev e7898 : Expr := (Expr.lam e1 e7897)
private abbrev e7899 : Expr := (Expr.app e7892 e7898)
private abbrev e7900 : Expr := (Expr.app e7899 e1318)
private abbrev e7901 : Expr := (Expr.app e7289 e1315)
private abbrev e7902 : Expr := (Expr.app e7901 e1317)
private abbrev e7903 : Expr := (Expr.app e7293 e1315)
private abbrev e7904 : Expr := (Expr.lam e7684 e50)
private abbrev e7905 : Expr := (Expr.app e7904 e1317)
private abbrev e7906 : Expr := (Expr.proj 28 0 e1317)
private abbrev e7907 : Expr := (Expr.app e71 e1315)
private abbrev e7908 : Expr := (Expr.app e68 e1315)
private abbrev e7909 : Expr := (Expr.app e7908 e1315)
private abbrev e7910 : Expr := (Expr.app e32 e56)
private abbrev e7911 : Expr := (Expr.app e7825 e127)
private abbrev e7912 : Expr := (Expr.app e7911 e8)
private abbrev e7913 : Expr := (Expr.app e7912 e7)
private abbrev e7914 : Expr := (Expr.app e7913 e5)
private abbrev e7915 : Expr := (Expr.app e521 e7914)
private abbrev e7916 : Expr := (Expr.lam e1 e7915)
private abbrev e7917 : Expr := (Expr.lam e629 e7916)
private abbrev e7918 : Expr := (Expr.lam e626 e7917)
private abbrev e7919 : Expr := (Expr.lam e2359 e7918)
private abbrev e7920 : Expr := (Expr.app e7919 e7862)
private abbrev e7921 : Expr := (Expr.app e7920 e7891)
private abbrev e7922 : Expr := (Expr.app e7921 e7898)
private abbrev e7923 : Expr := (Expr.app e7922 e56)
private abbrev e7924 : Expr := (Expr.app e7862 e612)
private abbrev e7925 : Expr := (Expr.app e7862 e5)
private abbrev e7926 : Expr := (Expr.app e7862 e33)
private abbrev e7927 : Expr := (Expr.pi e7925 e7926)
private abbrev e7928 : Expr := (Expr.pi e1 e7927)
private abbrev e7929 : Expr := (Expr.app e7863 e8)
private abbrev e7930 : Expr := (Expr.app e7929 e7)
private abbrev e7931 : Expr := (Expr.app e7930 e5)
private abbrev e7932 : Expr := (Expr.app e521 e7931)
private abbrev e7933 : Expr := (Expr.lam e1 e7932)
private abbrev e7934 : Expr := (Expr.lam e7928 e7933)
private abbrev e7935 : Expr := (Expr.lam e7924 e7934)
private abbrev e7936 : Expr := (Expr.app e7935 e7891)
private abbrev e7937 : Expr := (Expr.app e7892 e7)
private abbrev e7938 : Expr := (Expr.app e7937 e5)
private abbrev e7939 : Expr := (Expr.app e521 e7938)
private abbrev e7940 : Expr := (Expr.lam e1 e7939)
private abbrev e7941 : Expr := (Expr.lam e7928 e7940)
private abbrev e7942 : Expr := (Expr.app e7941 e7898)
private abbrev e7943 : Expr := (Expr.app e7898 e5)
private abbrev e7944 : Expr := (Expr.app e7899 e5)
private abbrev e7945 : Expr := (Expr.app e7943 e7944)
private abbrev e7946 : Expr := (Expr.lam e1 e7945)
private abbrev e7947 : Expr := (Expr.app e7946 e56)
private abbrev e7948 : Expr := (Expr.app e7898 e56)
private abbrev e7949 : Expr := (Expr.app e7899 e56)
private abbrev e7950 : Expr := (Expr.app e7948 e7949)
private abbrev e7951 : Expr := (Expr.app e1245 e56)
private abbrev e7952 : Expr := (Expr.app e7826 e7951)
private abbrev e7953 : Expr := (Expr.app e1249 e56)
private abbrev e7954 : Expr := (Expr.app e7952 e7953)
private abbrev e7955 : Expr := (Expr.app e1245 e7910)
private abbrev e7956 : Expr := (Expr.app e7833 e7955)
private abbrev e7957 : Expr := (Expr.app e7956 e7954)
private abbrev e7958 : Expr := (Expr.app e1304 e7910)
private abbrev e7959 : Expr := (Expr.app e7958 e5)
private abbrev e7960 : Expr := (Expr.app e7957 e7959)
private abbrev e7961 : Expr := (Expr.app e7960 e5)
private abbrev e7962 : Expr := (Expr.lam e7954 e7961)
private abbrev e7963 : Expr := (Expr.app e7962 e7949)
private abbrev e7964 : Expr := (Expr.app e7958 e7949)
private abbrev e7965 : Expr := (Expr.app e7957 e7964)
private abbrev e7966 : Expr := (Expr.app e7965 e7949)
private abbrev e7967 : Expr := (Expr.app e7964 e4352)
private abbrev e7968 : Expr := (Expr.app e1303 e7910)
private abbrev e7969 : Expr := (Expr.app e7968 e7949)
private abbrev e7970 : Expr := (Expr.app e7969 e4352)
private abbrev e7971 : Expr := (Expr.app e1249 e7910)
private abbrev e7972 : Expr := (Expr.app e1286 e7910)
private abbrev e7973 : Expr := (Expr.app e7972 e1290)
private abbrev e7974 : Expr := (Expr.app e7973 e1298)
private abbrev e7975 : Expr := (Expr.app e7974 e7)
private abbrev e7976 : Expr := (Expr.lam e1 e7975)
private abbrev e7977 : Expr := (Expr.lam e7971 e7976)
private abbrev e7978 : Expr := (Expr.app e7977 e7949)
private abbrev e7979 : Expr := (Expr.app e7974 e7949)
private abbrev e7980 : Expr := (Expr.lam e1 e7979)
private abbrev e7981 : Expr := (Expr.app e7980 e4352)
private abbrev e7982 : Expr := (Expr.app e1285 e4352)
private abbrev e7983 : Expr := (Expr.app e7982 e7910)
private abbrev e7984 : Expr := (Expr.app e7983 e1290)
private abbrev e7985 : Expr := (Expr.app e7984 e1298)
private abbrev e7986 : Expr := (Expr.app e7985 e7949)
private abbrev e7987 : Expr := (Expr.pi e1 e2359)
private abbrev e7988 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e7989 : Expr := (Expr.app e7988 e1267)
private abbrev e7990 : Expr := (Expr.app e7989 e8)
private abbrev e7991 : Expr := (Expr.app e7990 e1270)
private abbrev e7992 : Expr := (Expr.app e7991 e1274)
private abbrev e7993 : Expr := (Expr.lam e1258 e7992)
private abbrev e7994 : Expr := (Expr.lam e1255 e7993)
private abbrev e7995 : Expr := (Expr.lam e1 e7994)
private abbrev e7996 : Expr := (Expr.lam e1 e7995)
private abbrev e7997 : Expr := (Expr.lam e7987 e7996)
private abbrev e7998 : Expr := (Expr.app e7997 e1284)
private abbrev e7999 : Expr := (Expr.app e7998 e4352)
private abbrev e8000 : Expr := (Expr.app e7999 e7910)
private abbrev e8001 : Expr := (Expr.app e8000 e1290)
private abbrev e8002 : Expr := (Expr.app e8001 e1298)
private abbrev e8003 : Expr := (Expr.app e8002 e7949)
private abbrev e8004 : Expr := (Expr.app e1284 e5)
private abbrev e8005 : Expr := (Expr.app e8004 e612)
private abbrev e8006 : Expr := (Expr.pi e1 e8005)
private abbrev e8007 : Expr := (Expr.app e1284 e7)
private abbrev e8008 : Expr := (Expr.app e8007 e76)
private abbrev e8009 : Expr := (Expr.pi e1 e8008)
private abbrev e8010 : Expr := (Expr.pi e1 e8009)
private abbrev e8011 : Expr := (Expr.app e1284 e132)
private abbrev e8012 : Expr := (Expr.app e8011 e5)
private abbrev e8013 : Expr := (Expr.lam e1 e8012)
private abbrev e8014 : Expr := (Expr.app e7988 e8013)
private abbrev e8015 : Expr := (Expr.app e8014 e8)
private abbrev e8016 : Expr := (Expr.app e8015 e1270)
private abbrev e8017 : Expr := (Expr.app e8016 e1274)
private abbrev e8018 : Expr := (Expr.lam e8010 e8017)
private abbrev e8019 : Expr := (Expr.lam e8006 e8018)
private abbrev e8020 : Expr := (Expr.lam e1 e8019)
private abbrev e8021 : Expr := (Expr.lam e1 e8020)
private abbrev e8022 : Expr := (Expr.app e8021 e4352)
private abbrev e8023 : Expr := (Expr.app e1284 e4352)
private abbrev e8024 : Expr := (Expr.app e8023 e5)
private abbrev e8025 : Expr := (Expr.lam e1 e8024)
private abbrev e8026 : Expr := (Expr.app e7988 e8025)
private abbrev e8027 : Expr := (Expr.app e8026 e8)
private abbrev e8028 : Expr := (Expr.app e7 e4352)
private abbrev e8029 : Expr := (Expr.app e8027 e8028)
private abbrev e8030 : Expr := (Expr.app e8028 e5)
private abbrev e8031 : Expr := (Expr.lam e1 e8030)
private abbrev e8032 : Expr := (Expr.app e8029 e8031)
private abbrev e8033 : Expr := (Expr.lam e8010 e8032)
private abbrev e8034 : Expr := (Expr.lam e8006 e8033)
private abbrev e8035 : Expr := (Expr.lam e1 e8034)
private abbrev e8036 : Expr := (Expr.app e8035 e7910)
private abbrev e8037 : Expr := (Expr.app e8026 e7910)
private abbrev e8038 : Expr := (Expr.app e8037 e8028)
private abbrev e8039 : Expr := (Expr.app e8038 e8031)
private abbrev e8040 : Expr := (Expr.lam e8010 e8039)
private abbrev e8041 : Expr := (Expr.lam e8006 e8040)
private abbrev e8042 : Expr := (Expr.app e8041 e1290)
private abbrev e8043 : Expr := (Expr.app e1290 e4352)
private abbrev e8044 : Expr := (Expr.app e8037 e8043)
private abbrev e8045 : Expr := (Expr.app e8044 e8031)
private abbrev e8046 : Expr := (Expr.lam e8010 e8045)
private abbrev e8047 : Expr := (Expr.app e8046 e1298)
private abbrev e8048 : Expr := (Expr.app e1298 e4352)
private abbrev e8049 : Expr := (Expr.app e8048 e5)
private abbrev e8050 : Expr := (Expr.lam e1 e8049)
private abbrev e8051 : Expr := (Expr.app e8044 e8050)
private abbrev e8052 : Expr := (Expr.app e8051 e7949)
private abbrev e8053 : Expr := (Expr.app e7911 e7)
private abbrev e8054 : Expr := (Expr.app e8053 e638)
private abbrev e8055 : Expr := (Expr.app e8054 e8)
private abbrev e8056 : Expr := (Expr.lam e616 e8055)
private abbrev e8057 : Expr := (Expr.lam e622 e8056)
private abbrev e8058 : Expr := (Expr.lam e1 e8057)
private abbrev e8059 : Expr := (Expr.lam e2359 e8058)
private abbrev e8060 : Expr := (Expr.app e8059 e8025)
private abbrev e8061 : Expr := (Expr.app e8060 e7910)
private abbrev e8062 : Expr := (Expr.app e8061 e8043)
private abbrev e8063 : Expr := (Expr.app e8062 e8050)
private abbrev e8064 : Expr := (Expr.app e8063 e7949)
private abbrev e8065 : Expr := (Expr.app e8025 e612)
private abbrev e8066 : Expr := (Expr.app e8025 e76)
private abbrev e8067 : Expr := (Expr.pi e1 e8066)
private abbrev e8068 : Expr := (Expr.app e7825 e8025)
private abbrev e8069 : Expr := (Expr.app e8068 e7)
private abbrev e8070 : Expr := (Expr.app e8025 e5)
private abbrev e8071 : Expr := (Expr.lam e8070 e216)
private abbrev e8072 : Expr := (Expr.lam e1 e8071)
private abbrev e8073 : Expr := (Expr.app e8069 e8072)
private abbrev e8074 : Expr := (Expr.app e8073 e8)
private abbrev e8075 : Expr := (Expr.lam e8067 e8074)
private abbrev e8076 : Expr := (Expr.lam e8065 e8075)
private abbrev e8077 : Expr := (Expr.lam e1 e8076)
private abbrev e8078 : Expr := (Expr.app e8077 e7910)
private abbrev e8079 : Expr := (Expr.app e8073 e7910)
private abbrev e8080 : Expr := (Expr.lam e8067 e8079)
private abbrev e8081 : Expr := (Expr.lam e8065 e8080)
private abbrev e8082 : Expr := (Expr.app e8081 e8043)
private abbrev e8083 : Expr := (Expr.app e8068 e8043)
private abbrev e8084 : Expr := (Expr.app e8083 e8072)
private abbrev e8085 : Expr := (Expr.app e8084 e7910)
private abbrev e8086 : Expr := (Expr.lam e8067 e8085)
private abbrev e8087 : Expr := (Expr.app e8086 e8050)
private abbrev e8088 : Expr := (Expr.app e8050 e7)
private abbrev e8089 : Expr := (Expr.lam e8070 e8088)
private abbrev e8090 : Expr := (Expr.lam e1 e8089)
private abbrev e8091 : Expr := (Expr.app e8083 e8090)
private abbrev e8092 : Expr := (Expr.app e8091 e7910)
private abbrev e8093 : Expr := (Expr.app e7919 e8025)
private abbrev e8094 : Expr := (Expr.app e8093 e8043)
private abbrev e8095 : Expr := (Expr.app e8094 e8090)
private abbrev e8096 : Expr := (Expr.app e8095 e56)
private abbrev e8097 : Expr := (Expr.app e8025 e33)
private abbrev e8098 : Expr := (Expr.pi e8070 e8097)
private abbrev e8099 : Expr := (Expr.pi e1 e8098)
private abbrev e8100 : Expr := (Expr.app e8068 e8)
private abbrev e8101 : Expr := (Expr.app e8100 e7)
private abbrev e8102 : Expr := (Expr.app e8101 e5)
private abbrev e8103 : Expr := (Expr.app e521 e8102)
private abbrev e8104 : Expr := (Expr.lam e1 e8103)
private abbrev e8105 : Expr := (Expr.lam e8099 e8104)
private abbrev e8106 : Expr := (Expr.lam e8065 e8105)
private abbrev e8107 : Expr := (Expr.app e8106 e8043)
private abbrev e8108 : Expr := (Expr.app e8083 e7)
private abbrev e8109 : Expr := (Expr.app e8108 e5)
private abbrev e8110 : Expr := (Expr.app e521 e8109)
private abbrev e8111 : Expr := (Expr.lam e1 e8110)
private abbrev e8112 : Expr := (Expr.lam e8099 e8111)
private abbrev e8113 : Expr := (Expr.app e8112 e8090)
private abbrev e8114 : Expr := (Expr.app e8090 e5)
private abbrev e8115 : Expr := (Expr.app e8091 e5)
private abbrev e8116 : Expr := (Expr.app e8114 e8115)
private abbrev e8117 : Expr := (Expr.lam e1 e8116)
private abbrev e8118 : Expr := (Expr.app e8117 e56)
private abbrev e8119 : Expr := (Expr.app e8090 e56)
private abbrev e8120 : Expr := (Expr.app e8091 e56)
private abbrev e8121 : Expr := (Expr.app e8119 e8120)
private abbrev e8122 : Expr := (Expr.app e8025 e56)
private abbrev e8123 : Expr := (Expr.app e8050 e56)
private abbrev e8124 : Expr := (Expr.lam e8122 e8123)
private abbrev e8125 : Expr := (Expr.app e8124 e8120)
private abbrev e8126 : Expr := (Expr.app e8048 e56)
private abbrev e8127 : Expr := (Expr.app e1293 e4352)
private abbrev e8128 : Expr := (Expr.app e32 e8127)
private abbrev e8129 : Expr := (Expr.lam e1292 e8128)
private abbrev e8130 : Expr := (Expr.lam e1 e8129)
private abbrev e8131 : Expr := (Expr.app e8130 e56)
private abbrev e8132 : Expr := (Expr.lam e7971 e8128)
private abbrev e8133 : Expr := (Expr.app e8132 e7949)
private abbrev e8134 : Expr := (Expr.proj 7 0 e7949)
private abbrev e8135 : Expr := (Expr.app e8134 e4352)
private abbrev e8136 : Expr := (Expr.app e32 e8135)
private abbrev e8137 : Expr := (Expr.lam e629 e7)
private abbrev e8138 : Expr := (Expr.lam e626 e8137)
private abbrev e8140 : Expr := (Expr.lam e2359 e8138)
private abbrev e8141 : Expr := (Expr.app e8140 e7862)
private abbrev e8142 : Expr := (Expr.app e8141 e7891)
private abbrev e8143 : Expr := (Expr.app e8142 e7898)
private abbrev e8144 : Expr := (Expr.lam e7928 e7)
private abbrev e8145 : Expr := (Expr.lam e7924 e8144)
private abbrev e8146 : Expr := (Expr.app e8145 e7891)
private abbrev e8147 : Expr := (Expr.lam e7928 e7891)
private abbrev e8148 : Expr := (Expr.app e8147 e7898)
private abbrev e8149 : Expr := (Expr.app e7889 e4352)
private abbrev e8150 : Expr := (Expr.app e1303 e612)
private abbrev e8151 : Expr := (Expr.app e8150 e7836)
private abbrev e8152 : Expr := (Expr.app e8151 e4352)
private abbrev e8153 : Expr := (Expr.app e1286 e612)
private abbrev e8154 : Expr := (Expr.app e8153 e1290)
private abbrev e8155 : Expr := (Expr.app e8154 e1298)
private abbrev e8156 : Expr := (Expr.app e8155 e7)
private abbrev e8157 : Expr := (Expr.lam e1 e8156)
private abbrev e8158 : Expr := (Expr.lam e1288 e8157)
private abbrev e8159 : Expr := (Expr.app e8158 e7836)
private abbrev e8160 : Expr := (Expr.app e8155 e7836)
private abbrev e8161 : Expr := (Expr.lam e1 e8160)
private abbrev e8162 : Expr := (Expr.app e8161 e4352)
private abbrev e8163 : Expr := (Expr.app e7982 e612)
private abbrev e8164 : Expr := (Expr.app e8163 e1290)
private abbrev e8165 : Expr := (Expr.app e8164 e1298)
private abbrev e8166 : Expr := (Expr.app e8165 e7836)
private abbrev e8167 : Expr := (Expr.app e7999 e612)
private abbrev e8168 : Expr := (Expr.app e8167 e1290)
private abbrev e8169 : Expr := (Expr.app e8168 e1298)
private abbrev e8170 : Expr := (Expr.app e8169 e7836)
private abbrev e8171 : Expr := (Expr.app e8035 e612)
private abbrev e8172 : Expr := (Expr.app e8026 e612)
private abbrev e8173 : Expr := (Expr.app e8172 e8028)
private abbrev e8174 : Expr := (Expr.app e8173 e8031)
private abbrev e8175 : Expr := (Expr.lam e8010 e8174)
private abbrev e8176 : Expr := (Expr.lam e8006 e8175)
private abbrev e8177 : Expr := (Expr.app e8176 e1290)
private abbrev e8178 : Expr := (Expr.app e8172 e8043)
private abbrev e8179 : Expr := (Expr.app e8178 e8031)
private abbrev e8180 : Expr := (Expr.lam e8010 e8179)
private abbrev e8181 : Expr := (Expr.app e8180 e1298)
private abbrev e8182 : Expr := (Expr.app e8178 e8050)
private abbrev e8183 : Expr := (Expr.app e8182 e7836)
private abbrev e8184 : Expr := (Expr.app e8060 e612)
private abbrev e8185 : Expr := (Expr.app e8184 e8043)
private abbrev e8186 : Expr := (Expr.app e8185 e8050)
private abbrev e8187 : Expr := (Expr.app e8186 e7836)
private abbrev e8188 : Expr := (Expr.app e8077 e612)
private abbrev e8189 : Expr := (Expr.app e8073 e612)
private abbrev e8190 : Expr := (Expr.lam e8067 e8189)
private abbrev e8191 : Expr := (Expr.lam e8065 e8190)
private abbrev e8192 : Expr := (Expr.app e8191 e8043)
private abbrev e8193 : Expr := (Expr.app e8084 e612)
private abbrev e8194 : Expr := (Expr.lam e8067 e8193)
private abbrev e8195 : Expr := (Expr.app e8194 e8050)
private abbrev e8196 : Expr := (Expr.app e8091 e612)
private abbrev e8197 : Expr := (Expr.app e8140 e8025)
private abbrev e8198 : Expr := (Expr.app e8197 e8043)
private abbrev e8199 : Expr := (Expr.app e8198 e8090)
private abbrev e8200 : Expr := (Expr.lam e8099 e7)
private abbrev e8201 : Expr := (Expr.lam e8065 e8200)
private abbrev e8202 : Expr := (Expr.app e8201 e8043)
private abbrev e8203 : Expr := (Expr.lam e8099 e8043)
private abbrev e8204 : Expr := (Expr.app e8203 e8090)
private abbrev e8205 : Expr := (Expr.lam e1288 e4352)
private abbrev e8206 : Expr := (Expr.app e8205 e7836)
private abbrev e7646 : Expr := (Expr.app e7448 e7645)
private abbrev e8207 : Expr := (Expr.app e4385 e7688)
private abbrev e8208 : Expr := (Expr.app e8207 e6099)
private abbrev e8209 : Expr := (Expr.app e4391 e4353)
private abbrev e8210 : Expr := (Expr.app e8209 e6099)
private abbrev e8211 : Expr := (Expr.app e4396 e4353)
private abbrev e8212 : Expr := (Expr.app e8211 e6099)
private abbrev e8213 : Expr := (Expr.app e4401 e7688)
private abbrev e8214 : Expr := (Expr.app e8213 e6099)
private abbrev e8215 : Expr := (Expr.app e30 e7688)
private abbrev e8216 : Expr := (Expr.app e8215 e6099)
private abbrev e8217 : Expr := (Expr.app e38 e4353)
private abbrev e8218 : Expr := (Expr.app e8217 e6099)
private abbrev e8219 : Expr := (Expr.app e37 e4353)
private abbrev e8220 : Expr := (Expr.app e8219 e6099)
private abbrev e8221 : Expr := (Expr.app e32 e4353)
private abbrev e8222 : Expr := (Expr.app e30 e8221)
private abbrev e8223 : Expr := (Expr.app e8222 e5)
private abbrev e8224 : Expr := (Expr.lam e1 e8223)
private abbrev e8225 : Expr := (Expr.app e8224 e6099)
private abbrev e8226 : Expr := (Expr.app e8222 e6099)
private abbrev e7647 : Expr := (Expr.app e7447 e7646)
private abbrev e8227 : Expr := (Expr.pi e6180 e7433)
private abbrev e7449 : Expr := (Expr.app e7448 e5)
private abbrev e7450 : Expr := (Expr.app e7447 e7449)
private abbrev e7451 : Expr := (Expr.lam e6180 e7450)
private abbrev e8228 : Expr := (Expr.app e6978 e7645)
private abbrev e8229 : Expr := (Expr.app e7434 e8228)
private abbrev e7474 : Expr := (Expr.app e7473 e7451)
private abbrev e7463 : Expr := (Expr.app e7462 e5)
private abbrev e7464 : Expr := (Expr.app e7435 e7463)
private abbrev e7465 : Expr := (Expr.app e7464 e7444)
private abbrev e7466 : Expr := (Expr.app e7465 e7451)
private abbrev e7467 : Expr := (Expr.letE e5281 e7457 e7466)
private abbrev e8230 : Expr := (Expr.app e1293 e4522)
private abbrev e8231 : Expr := (Expr.app e8230 e7457)
private abbrev e8232 : Expr := (Expr.app e7434 e8231)
private abbrev e8233 : Expr := (Expr.pi e7333 e8232)
private abbrev e1056 : Expr := (Expr.proj 7 0 e7)
private abbrev e7436 : Expr := (Expr.app e1056 e4522)
private abbrev e7437 : Expr := (Expr.app e7436 e5)
private abbrev e7438 : Expr := (Expr.app e7435 e7437)
private abbrev e7445 : Expr := (Expr.app e7438 e7444)
private abbrev e7452 : Expr := (Expr.app e7445 e7451)
private abbrev e7458 : Expr := (Expr.letE e5281 e7457 e7452)
private abbrev e7459 : Expr := (Expr.lam e7333 e7458)
private abbrev e7428 : Expr := (Expr.app e7427 e7)
private abbrev e8234 : Expr := (Expr.app e8230 e7428)
private abbrev e8235 : Expr := (Expr.app e7434 e8234)
private abbrev e8236 : Expr := (Expr.pi e7333 e8235)
private abbrev e8237 : Expr := (Expr.pi e7426 e8236)
private abbrev e7453 : Expr := (Expr.letE e5281 e7428 e7452)
private abbrev e7454 : Expr := (Expr.lam e7333 e7453)
private abbrev e7455 : Expr := (Expr.lam e7426 e7454)
private abbrev e253 : Expr := (Expr.app e32 e127)
private abbrev e8238 : Expr := (Expr.app e7335 e253)
private abbrev e8239 : Expr := (Expr.app e467 e8238)
private abbrev e8240 : Expr := (Expr.app e7338 e253)
private abbrev e8241 : Expr := (Expr.app e8239 e8240)
private abbrev e8242 : Expr := (Expr.lam e7163 e8241)
private abbrev e7385 : Expr := (Expr.app e7384 e8)
private abbrev e7386 : Expr := (Expr.app e7385 e7)
private abbrev e8243 : Expr := (Expr.app e1294 e7386)
private abbrev e8244 : Expr := (Expr.app e8242 e8243)
private abbrev e8245 : Expr := (Expr.pi e7333 e8244)
private abbrev e8246 : Expr := (Expr.pi e7383 e8245)
private abbrev e8247 : Expr := (Expr.pi e1 e8246)
private abbrev e5262 : Expr := (Expr.app e5256 e8)
private abbrev e7388 : Expr := (Expr.app e7387 e127)
private abbrev e7389 : Expr := (Expr.app e467 e6951)
private abbrev e7390 : Expr := (Expr.app e7389 e6161)
private abbrev e256 : Expr := (Expr.app e32 e132)
private abbrev e7391 : Expr := (Expr.app e7335 e256)
private abbrev e7392 : Expr := (Expr.app e467 e7391)
private abbrev e7393 : Expr := (Expr.app e7338 e256)
private abbrev e7394 : Expr := (Expr.app e7392 e7393)
private abbrev e7395 : Expr := (Expr.lam e7390 e7394)
private abbrev e7396 : Expr := (Expr.app e7388 e7395)
private abbrev e1057 : Expr := (Expr.app e1056 e127)
private abbrev e1058 : Expr := (Expr.app e1057 e5)
private abbrev e7397 : Expr := (Expr.app e7396 e1058)
private abbrev e7398 : Expr := (Expr.app e476 e7391)
private abbrev e7399 : Expr := (Expr.app e7398 e7393)
private abbrev e7407 : Expr := (Expr.app e7406 e132)
private abbrev e7408 : Expr := (Expr.app e7407 e5)
private abbrev e7409 : Expr := (Expr.app e7399 e7408)
private abbrev e7410 : Expr := (Expr.lam e6951 e7409)
private abbrev e7411 : Expr := (Expr.app e7397 e7410)
private abbrev e7412 : Expr := (Expr.app e485 e7391)
private abbrev e7413 : Expr := (Expr.app e7412 e7393)
private abbrev e7417 : Expr := (Expr.app e7416 e132)
private abbrev e7418 : Expr := (Expr.app e7417 e5)
private abbrev e7419 : Expr := (Expr.app e7413 e7418)
private abbrev e7420 : Expr := (Expr.lam e6161 e7419)
private abbrev e7421 : Expr := (Expr.app e7411 e7420)
private abbrev e7422 : Expr := (Expr.letE e5262 e7386 e7421)
private abbrev e7423 : Expr := (Expr.lam e7333 e7422)
private abbrev e7424 : Expr := (Expr.lam e7383 e7423)
private abbrev e7425 : Expr := (Expr.lam e1 e7424)
private abbrev e1035 : Expr := (Expr.app e962 e100)
private abbrev e8248 : Expr := (Expr.app e737 e256)
private abbrev e8249 : Expr := (Expr.app e8248 e253)
private abbrev e8250 : Expr := (Expr.app e467 e8249)
private abbrev e8251 : Expr := (Expr.app e41 e256)
private abbrev e8252 : Expr := (Expr.app e8251 e253)
private abbrev e8253 : Expr := (Expr.app e8250 e8252)
private abbrev e8254 : Expr := (Expr.lam e976 e8253)
private abbrev e1040 : Expr := (Expr.app e1039 e127)
private abbrev e1041 : Expr := (Expr.app e1040 e8)
private abbrev e1042 : Expr := (Expr.app e1041 e7)
private abbrev e8255 : Expr := (Expr.app e1294 e1042)
private abbrev e8256 : Expr := (Expr.app e8254 e8255)
private abbrev e8257 : Expr := (Expr.pi e1035 e8256)
private abbrev e8258 : Expr := (Expr.pi e812 e8257)
private abbrev e8259 : Expr := (Expr.pi e1 e8258)
private abbrev e8260 : Expr := (Expr.pi e1 e8259)
private abbrev e255 : Expr := (Expr.app e97 e127)
private abbrev e403 : Expr := (Expr.app e255 e8)
private abbrev e1044 : Expr := (Expr.app e1043 e132)
private abbrev e1045 : Expr := (Expr.app e1044 e127)
private abbrev e1046 : Expr := (Expr.app e467 e900)
private abbrev e1047 : Expr := (Expr.app e1046 e677)
private abbrev e265 : Expr := (Expr.app e32 e169)
private abbrev e1048 : Expr := (Expr.app e737 e265)
private abbrev e1049 : Expr := (Expr.app e1048 e256)
private abbrev e1050 : Expr := (Expr.app e467 e1049)
private abbrev e1051 : Expr := (Expr.app e41 e265)
private abbrev e1052 : Expr := (Expr.app e1051 e256)
private abbrev e1053 : Expr := (Expr.app e1050 e1052)
private abbrev e1054 : Expr := (Expr.lam e1047 e1053)
private abbrev e1055 : Expr := (Expr.app e1045 e1054)
private abbrev e1059 : Expr := (Expr.app e1055 e1058)
private abbrev e1060 : Expr := (Expr.app e476 e1049)
private abbrev e1061 : Expr := (Expr.app e1060 e1052)
private abbrev e1085 : Expr := (Expr.app e1084 e169)
private abbrev e1086 : Expr := (Expr.app e737 e286)
private abbrev e1087 : Expr := (Expr.app e1086 e5)
private abbrev e311 : Expr := (Expr.app e32 e291)
private abbrev e1088 : Expr := (Expr.app e737 e311)
private abbrev e1089 : Expr := (Expr.app e1088 e33)
private abbrev e1090 : Expr := (Expr.lam e1087 e1089)
private abbrev e1091 : Expr := (Expr.lam e1 e1090)
private abbrev e1092 : Expr := (Expr.app e1085 e1091)
private abbrev e1093 : Expr := (Expr.app e999 e265)
private abbrev e1094 : Expr := (Expr.app e1092 e1093)
private abbrev e1095 : Expr := (Expr.app e1094 e132)
private abbrev e1096 : Expr := (Expr.app e1095 e5)
private abbrev e1097 : Expr := (Expr.app e1061 e1096)
private abbrev e1098 : Expr := (Expr.lam e900 e1097)
private abbrev e1099 : Expr := (Expr.app e1059 e1098)
private abbrev e1100 : Expr := (Expr.app e485 e1049)
private abbrev e1101 : Expr := (Expr.app e1100 e1052)
private abbrev e1314 : Expr := (Expr.app e1313 e169)
private abbrev e1319 : Expr := (Expr.app e1314 e1318)
private abbrev e1320 : Expr := (Expr.app e106 e1319)
private abbrev e1321 : Expr := (Expr.app e1320 e132)
private abbrev e1322 : Expr := (Expr.app e1321 e5)
private abbrev e1323 : Expr := (Expr.app e1101 e1322)
private abbrev e1324 : Expr := (Expr.lam e677 e1323)
private abbrev e1325 : Expr := (Expr.app e1099 e1324)
private abbrev e1326 : Expr := (Expr.letE e403 e1042 e1325)
private abbrev e1327 : Expr := (Expr.lam e1035 e1326)
private abbrev e1328 : Expr := (Expr.lam e812 e1327)
private abbrev e1329 : Expr := (Expr.lam e1 e1328)
private abbrev e1330 : Expr := (Expr.lam e1 e1329)
private abbrev e8269 : Expr := (Expr.app e7379 e6099)
private abbrev e8265 : Expr := (Expr.app e7367 e6099)
private abbrev e8270 : Expr := (Expr.pi e7333 e7433)
private abbrev e8271 : Expr := (Expr.lam e7426 e8270)
private abbrev e8272 : Expr := (Expr.app e8271 e7456)
private abbrev e8268 : Expr := (Expr.app e8265 e7456)
private abbrev e8266 : Expr := (Expr.app e8265 e5)
private abbrev e8267 : Expr := (Expr.pi e7426 e8266)
private abbrev e8261 : Expr := (Expr.app e7367 e33)
private abbrev e8262 : Expr := (Expr.app e8261 e5)
private abbrev e8263 : Expr := (Expr.pi e7383 e8262)
private abbrev e8264 : Expr := (Expr.pi e1 e8263)
private abbrev e7160 : Expr := (Expr.app e7159 e1330)
private abbrev e8273 : Expr := (Expr.app e7166 e6602)
private abbrev e8274 : Expr := (Expr.app e6942 e6602)
private abbrev e8275 : Expr := (Expr.app e467 e8274)
private abbrev e8276 : Expr := (Expr.app e5229 e6602)
private abbrev e8277 : Expr := (Expr.app e8275 e8276)
private abbrev e8278 : Expr := (Expr.pi e7125 e8277)
private abbrev e8279 : Expr := (Expr.lam e7146 e8278)
private abbrev e8280 : Expr := (Expr.app e8279 e7155)
private abbrev e7161 : Expr := (Expr.app e7160 e7131)
private abbrev e8281 : Expr := (Expr.pi e7146 e8277)
private abbrev e7148 : Expr := (Expr.app e7147 e5)
private abbrev e7149 : Expr := (Expr.app e7148 e1003)
private abbrev e7150 : Expr := (Expr.app e7149 e1016)
private abbrev e7151 : Expr := (Expr.app e7150 e1033)
private abbrev e7152 : Expr := (Expr.app e7151 e1330)
private abbrev e7153 : Expr := (Expr.app e7152 e7131)
private abbrev e7154 : Expr := (Expr.lam e7146 e7153)
private abbrev e7133 : Expr := (Expr.app e7132 e7)
private abbrev e7134 : Expr := (Expr.app e7133 e5)
private abbrev e7135 : Expr := (Expr.app e7134 e1003)
private abbrev e7136 : Expr := (Expr.app e7135 e1016)
private abbrev e7137 : Expr := (Expr.app e7136 e1033)
private abbrev e7138 : Expr := (Expr.app e7137 e1330)
private abbrev e7143 : Expr := (Expr.app e7138 e7131)
private abbrev e7144 : Expr := (Expr.lam e5257 e7143)
private abbrev e7145 : Expr := (Expr.lam e1 e7144)
private abbrev e7139 : Expr := (Expr.app e7138 e8)
private abbrev e7140 : Expr := (Expr.lam e5257 e7139)
private abbrev e7141 : Expr := (Expr.lam e1 e7140)
private abbrev e7142 : Expr := (Expr.lam e7125 e7141)
private abbrev e982 : Expr := (Expr.app e981 e127)
private abbrev e983 : Expr := (Expr.app e982 e7)
private abbrev e984 : Expr := (Expr.app e983 e5)
private abbrev e1004 : Expr := (Expr.app e984 e1003)
private abbrev e1017 : Expr := (Expr.app e1004 e1016)
private abbrev e1034 : Expr := (Expr.app e1017 e1033)
private abbrev e1331 : Expr := (Expr.app e1034 e1330)
private abbrev e1332 : Expr := (Expr.app e1331 e8)
private abbrev e1333 : Expr := (Expr.lam e964 e1332)
private abbrev e1334 : Expr := (Expr.lam e1 e1333)
private abbrev e1335 : Expr := (Expr.lam e963 e1334)
private abbrev e1336 : Expr := (Expr.lam e1 e1335)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c6 : G.1.constType 70 0 e29 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c13 : G.1.constType 958 0 e105 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c18 : G.1.constType 945 0 e111 0
  c28 : G.1.constType 155 0 e123 0
  c35 : G.1.constType 990 0 e395 0
  c39 : G.1.constType 337 0 e466 0
  c40 : G.1.constType 338 0 e475 0
  c41 : G.1.constType 339 0 e484 0
  c47 : G.1.constType 978 1 e590 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  c59 : G.1.constType 170 1 e735 0
  c60 : G.1.constType 1126 0 e829 0
  c61 : G.1.constType 1125 0 e918 0
  c63 : G.1.constType 10 1 e938 0
  c66 : G.1.constType 397 1 e997 0
  c67 : G.1.constType 987 0 e1038 0
  c68 : G.1.constType 172 2 e1082 0
  c70 : G.1.constType 100 3 e1120 0
  c71 : G.1.constType 81 1 e1103 0
  c73 : G.1.constType 101 1 e1137 0
  c76 : G.1.constType 95 1 e1154 0
  c77 : G.1.constType 96 0 e1171 0
  c79 : G.1.constType 50 0 e1179 0
  c80 : G.1.constType 14 1 e1187 0
  c81 : G.1.constType 13 1 e1193 0
  c84 : G.1.constType 49 0 e1252 0
  c85 : G.1.constType 12 1 e1263 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v6 : G.1.constValue 70 e37 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v28 : G.1.constValue 155 e192 0
  v52 : G.1.constValue 11 e644 0
  v63 : G.1.constValue 10 e957 0
  v70 : G.1.constValue 100 e1125 0
  v71 : G.1.constValue 81 e1104 0
  v73 : G.1.constValue 101 e1167 0
  v76 : G.1.constValue 95 e1157 0
  v77 : G.1.constValue 96 e1310 0
  v79 : G.1.constValue 50 e1308 0
  v80 : G.1.constValue 14 e1243 0
  v81 : G.1.constValue 13 e1235 0
  v84 : G.1.constValue 49 e1303 0
  v85 : G.1.constValue 12 e1280 0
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
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
  plain39 : G.1.natOpClass 337 = 0
  elim39 : G.1.eliminator 337 = false
  plain51 : G.1.natOpClass 1 = 0
  elim51 : G.1.eliminator 1 = false
  plain52 : G.1.natOpClass 11 = 0
  elim52 : G.1.eliminator 11 = false
  plain59 : G.1.natOpClass 170 = 0
  elim59 : G.1.eliminator 170 = false
  plain63 : G.1.natOpClass 10 = 0
  elim63 : G.1.eliminator 10 = false
  plain70 : G.1.natOpClass 100 = 0
  elim70 : G.1.eliminator 100 = false
  plain71 : G.1.natOpClass 81 = 0
  elim71 : G.1.eliminator 81 = false
  plain73 : G.1.natOpClass 101 = 0
  elim73 : G.1.eliminator 101 = false
  plain76 : G.1.natOpClass 95 = 0
  elim76 : G.1.eliminator 95 = false
  plain77 : G.1.natOpClass 96 = 0
  elim77 : G.1.eliminator 96 = false
  plain80 : G.1.natOpClass 14 = 0
  elim80 : G.1.eliminator 14 = false
  plain81 : G.1.natOpClass 13 = 0
  elim81 : G.1.eliminator 13 = false
  plain84 : G.1.natOpClass 49 = 0
  elim84 : G.1.eliminator 49 = false
  plain85 : G.1.natOpClass 12 = 0
  elim85 : G.1.eliminator 12 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 65 = 0
  class8 : G.1.natOpClass 2 = 15
  class79 : G.1.natOpClass 50 = 1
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

private theorem h45 (s : Reads G) : Core.Check G.1 G.2 e54 e4363 :=
  baseFull (.check_const 31 1 0 [Level.zero] e49 e4363 rfl s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e55 e4365 :=
  baseFull (.check_app e54 e1 e4363 e0 e4362 e0 e4365 (h45 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h63 (s : Reads G) : Core.Check G.1 G.2 e72 e61 :=
  baseFull (.check_const 32 0 0 [] e61 e61 rfl s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h73 (s : Reads G) : Core.Check G.1 G.2 e4353 e1 :=
  baseFull (.check_app e32 e4352 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h84 (s : Reads G) : Core.Check G.1 G.2 e106 e105 :=
  baseFull (.check_const 958 0 0 [] e105 e105 rfl s.c13 (by lv) ⟨by decide, by decide⟩)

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

private theorem h2722 (s : Reads G) : Core.Check G.1 G.2 e5229 e28 :=
  baseFull (.check_app e41 e4352 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2731 (s : Reads G) : Core.Check G.1 G.2 e396 e395 :=
  baseFull (.check_const 990 0 0 [] e395 e395 rfl s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h2737 (s : Reads G) : Core.Check G.1 G.2 e5232 e5235 :=
  baseFull (.check_app e396 e4352 e395 e1 e394 e1 e5235 (h2731 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2746 (s : Reads G) : Core.Red G.1 G.2 e193 e192 :=
  baseFull (.red_delta 155 0 0 [] e192 e123 e192 rfl s.plain28 s.elim28 s.v28 s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h2753 (s : Reads G) : Core.Red G.1 G.2 e5229 e5238 :=
  baseFull (.red_app e41 e4391 e4352 (h139 s) ⟨by decide, by decide⟩)

private theorem h2755 (s : Reads G) : Core.Red G.1 G.2 e5233 e5240 :=
  baseFull (.red_app e97 e4385 e4353 (h131 s) ⟨by decide, by decide⟩)

private theorem h2756 (s : Reads G) : Core.Red G.1 G.2 e5234 e5241 :=
  baseFull (.red_app e5233 e5240 e74 (h2755 s) ⟨by decide, by decide⟩)

private theorem h2757 (s : Reads G) : Core.Red G.1 G.2 e5240 e5242 :=
  baseFull (.red_app e4385 e4401 e4353 (h163 s) ⟨by decide, by decide⟩)

private theorem h2758 (s : Reads G) : Core.Red G.1 G.2 e5241 e5243 :=
  baseFull (.red_app e5240 e5242 e74 (h2757 s) ⟨by decide, by decide⟩)

private theorem h2759 (s : Reads G) : Core.Red G.1 G.2 e5238 e5244 :=
  baseFull (.red_app e4391 e4396 e4352 (h150 s) ⟨by decide, by decide⟩)

private theorem h2761 (s : Reads G) : Core.Red G.1 G.2 e5244 e5246 :=
  baseFull (.red_app e4396 e38 e4352 (h183 s) ⟨by decide, by decide⟩)

private theorem h2763 (s : Reads G) : Core.Red G.1 G.2 e5242 e5248 :=
  baseFull (.red_app e4401 e30 e4353 (h173 s) ⟨by decide, by decide⟩)

private theorem h2764 (s : Reads G) : Core.Red G.1 G.2 e5243 e5249 :=
  baseFull (.red_app e5242 e5248 e74 (h2763 s) ⟨by decide, by decide⟩)

private theorem h2765 (s : Reads G) : Core.Red G.1 G.2 e5246 e5250 :=
  baseFull (.red_app e38 e37 e4352 (h187 s) ⟨by decide, by decide⟩)

private theorem h2772 (s : Reads G) : Core.Red G.1 G.2 e5250 e5253 :=
  baseFull (.red_beta e1 e36 e4352 e5253 (by exact plugCorrect [e4352] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2865 (s : Reads G) : Core.Check G.1 G.2 e5256 e28 :=
  baseFull (.check_app e97 e4352 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2867 (s : Reads G) : Core.Check G.1 G.2 e5281 e9 :=
  baseFull (.check_app e5256 e4522 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h4012 (s : Reads G) : Core.Check G.1 G.2 e476 e475 :=
  baseFull (.check_const 338 0 0 [] e475 e475 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h4033 (s : Reads G) : Core.Check G.1 G.2 e485 e484 :=
  baseFull (.check_const 339 0 0 [] e484 e484 rfl s.c41 (by lv) ⟨by decide, by decide⟩)

private theorem h4887 (s : Reads G) : Core.Check G.1 G.2 e591 e6052 :=
  baseFull (.check_const 978 1 0 [Level.zero] e590 e6052 rfl s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5340 (s : Reads G) : Core.Check G.1 G.2 e6180 e9 :=
  baseFull (.check_app e5229 e4522 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6011 (s : Reads G) : Core.Check G.1 G.2 e736 e6418 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e735 e6418 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6015 (s : Reads G) : Core.Check G.1 G.2 e737 e29 :=
  baseFull (.check_app e736 e1 e6418 e0 e22 e0 e29 (h6011 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6604 (s : Reads G) : Core.Check G.1 G.2 e6602 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h6620 (s : Reads G) : Core.Check G.1 G.2 e793 e28 :=
  baseFull (.check_app e97 e612 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6621 (s : Reads G) : Core.Check G.1 G.2 e794 e9 :=
  baseFull (.check_app e793 e612 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7726 (s : Reads G) : Core.Check G.1 G.2 e6942 e28 :=
  baseFull (.check_app e737 e4352 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7727 (s : Reads G) : Core.Check G.1 G.2 e6968 e9 :=
  baseFull (.check_app e6942 e4522 e28 e1 e9 e1 e9 (h7726 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7729 (s : Reads G) : Core.Check G.1 G.2 e6969 e123 :=
  baseFull (.check_app e467 e6968 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h7727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6968] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7730 (s : Reads G) : Core.Check G.1 G.2 e6970 e9 :=
  baseFull (.check_app e6969 e6180 e123 e9 e9 e9 e9 (h7729 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8194 (s : Reads G) : Core.Check G.1 G.2 e958 e7129 :=
  baseFull (.check_const 10 1 0 [Level.zero] e938 e7129 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h8199 (s : Reads G) : Core.Check G.1 G.2 e7130 e9 :=
  baseFull (.check_pi e5281 e6970 e6970 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6344] rfl e6970 0 (by decide)) (h2867 s) (.inl rfl) (h7730 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8200 (s : Reads G) : Core.Check G.1 G.2 e7127 e9 :=
  baseFull (.check_pi e1 e7126 e7130 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e7126 0 (by decide)) (h1 s) (.inl rfl) (h8199 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8202 (s : Reads G) : Core.Check G.1 G.2 e961 e28 :=
  baseFull (.check_lam e1 e960 e7127 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e960 0 (by decide)) (h1 s) (.inl rfl) (h8200 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8204 (s : Reads G) : Core.Check G.1 G.2 e962 e2359 :=
  baseFull (.check_app e958 e961 e7129 e28 e2359 e28 e2359 (h8194 s) (.inl rfl) (h8202 s) (fun h => (h rfl).elim) (by exact plugCorrect [e961] rfl e2359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8206 (s : Reads G) : Core.Check G.1 G.2 e7125 e0 :=
  baseFull (.check_app e962 e4352 e2359 e1 e0 e1 e0 (h8204 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8208 (s : Reads G) : Core.Check G.1 G.2 e7128 e9 :=
  baseFull (.check_pi e7125 e7127 e7127 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e7131] rfl e7127 0 (by decide)) (h8206 s) (.inl rfl) (h8200 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8209 (s : Reads G) : Core.Check G.1 G.2 e972 e9 :=
  baseFull (.check_pi e1 e971 e7128 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e971 0 (by decide)) (h1 s) (.inl rfl) (h8208 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8250 (s : Reads G) : Core.Check G.1 G.2 e7146 e9 :=
  baseFull (.check_app e5256 e6602 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8266 (s : Reads G) : Core.Check G.1 G.2 e973 e829 :=
  baseFull (.check_const 1126 0 0 [] e829 e829 rfl s.c60 (by lv) ⟨by decide, by decide⟩)

private theorem h8282 (s : Reads G) : Core.Check G.1 G.2 e7167 e9 :=
  baseFull (.check_pi e7125 e6970 e6970 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e7169] rfl e6970 0 (by decide)) (h8206 s) (.inl rfl) (h7730 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8284 (s : Reads G) : Core.Check G.1 G.2 e7168 e6561 :=
  baseFull (.check_lam e5281 e7167 e7167 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e6344] rfl e7167 0 (by decide)) (h2867 s) (.inl rfl) (h8282 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8286 (s : Reads G) : Core.Check G.1 G.2 e7166 e6560 :=
  baseFull (.check_lam e1 e7165 e7168 e6561 e6559 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e7165 0 (by decide)) (h1 s) (.inl rfl) (h8284 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8289 (s : Reads G) : Core.Check G.1 G.2 e980 e792 :=
  baseFull (.check_lam e1 e979 e7166 e6560 e791 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e979 0 (by decide)) (h1 s) (.inl rfl) (h8286 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8350 (s : Reads G) : Core.Check G.1 G.2 e981 e7198 :=
  baseFull (.check_app e973 e980 e829 e792 e828 e792 e7198 (h8266 s) (.inl rfl) (h8289 s) (fun h => (h rfl).elim) (by exact plugCorrect [e980] rfl e828 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8366 (s : Reads G) : Core.Check G.1 G.2 e7132 e7207 :=
  baseFull (.check_app e981 e4352 e7198 e1 e7197 e1 e7207 (h8350 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e7197 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8379 (s : Reads G) : Core.Check G.1 G.2 e7147 e7214 :=
  baseFull (.check_app e7132 e6602 e7207 e1 e7206 e1 e7214 (h8366 s) (.inl rfl) (h6604 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6602] rfl e7206 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8380 (s : Reads G) : Core.Check G.1 G.2 e7155 e7146 :=
  baseFull (.check_fvar 3 e7146 ⟨by decide, by decide⟩)

private theorem h8392 (s : Reads G) : Core.Check G.1 G.2 e7156 e7219 :=
  baseFull (.check_app e7147 e7155 e7214 e7146 e7213 e7146 e7219 (h8379 s) (.inl rfl) (h8380 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7155] rfl e7213 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8395 (s : Reads G) : Core.Check G.1 G.2 e985 e0 :=
  baseFull (.check_app e962 e612 e2359 e1 e0 e1 e0 (h8204 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8397 (s : Reads G) : Core.Check G.1 G.2 e986 e28 :=
  baseFull (.check_app e737 e612 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8398 (s : Reads G) : Core.Check G.1 G.2 e987 e9 :=
  baseFull (.check_app e986 e612 e28 e1 e9 e1 e9 (h8397 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8409 (s : Reads G) : Core.Check G.1 G.2 e988 e7225 :=
  baseFull (.check_app e476 e987 e475 e9 e474 e9 e7225 (h4012 s) (.inl rfl) (h8398 s) (fun h => (h rfl).elim) (by exact plugCorrect [e987] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8410 (s : Reads G) : Core.Check G.1 G.2 e989 e28 :=
  baseFull (.check_app e41 e612 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8411 (s : Reads G) : Core.Check G.1 G.2 e990 e9 :=
  baseFull (.check_app e989 e612 e28 e1 e9 e1 e9 (h8410 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8418 (s : Reads G) : Core.Check G.1 G.2 e991 e7227 :=
  baseFull (.check_app e988 e990 e7225 e9 e7224 e9 e7227 (h8409 s) (.inl rfl) (h8411 s) (fun h => (h rfl).elim) (by exact plugCorrect [e990] rfl e7224 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8425 (s : Reads G) : Core.Check G.1 G.2 e998 e7232 :=
  baseFull (.check_const 397 1 0 [(Level.succ Level.zero)] e997 e7232 rfl s.c66 (by lv) ⟨by decide, by decide⟩)

private theorem h8431 (s : Reads G) : Core.Check G.1 G.2 e999 e7234 :=
  baseFull (.check_app e998 e1 e7232 e0 e7231 e0 e7234 (h8425 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7231 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8435 (s : Reads G) : Core.Check G.1 G.2 e1000 e987 :=
  baseFull (.check_app e999 e612 e7234 e1 e7233 e1 e987 (h8431 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e7233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8437 (s : Reads G) : Core.Check G.1 G.2 e1001 e7226 :=
  baseFull (.check_app e991 e1000 e7227 e987 e7226 e987 e7226 (h8418 s) (.inl rfl) (h8435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1000] rfl e7226 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8439 (s : Reads G) : Core.Check G.1 G.2 e1002 e7235 :=
  baseFull (.check_lam e985 e1001 e1001 e7226 e7226 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7221] rfl e1001 0 (by decide)) (h8395 s) (.inl rfl) (h8437 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8441 (s : Reads G) : Core.Check G.1 G.2 e1003 e7236 :=
  baseFull (.check_lam e794 e1002 e1002 e7235 e7235 e9 0 Level.zero (by decide) (by exact plugCorrect [e7220] rfl e1002 0 (by decide)) (h6621 s) (.inl rfl) (h8439 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8464 (s : Reads G) : Core.Red G.1 G.2 e7170 e7244 :=
  baseFull (.red_beta e1 e979 e612 e7244 (by exact plugCorrect [e612] rfl e979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8465 (s : Reads G) : Core.Red G.1 G.2 e7171 e7245 :=
  baseFull (.red_app e7170 e7244 e612 (h8464 s) ⟨by decide, by decide⟩)

private theorem h8476 (s : Reads G) : Core.Red G.1 G.2 e7245 e7246 :=
  baseFull (.red_beta e1 e7243 e612 e7246 (by exact plugCorrect [e612] rfl e7243 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8477 (s : Reads G) : Core.Red G.1 G.2 e7171 e7246 :=
  baseFull (.red_trans e7171 e7245 e7246 (h8465 s) (h8476 s) ⟨by decide, by decide⟩)

private theorem h8478 (s : Reads G) : Core.Red G.1 G.2 e7237 e7247 :=
  baseFull (.red_app e7171 e7246 e7220 (h8477 s) ⟨by decide, by decide⟩)

private theorem h8479 (s : Reads G) : Core.Red G.1 G.2 e7247 e7235 :=
  baseFull (.red_beta e794 e7235 e7220 e7235 (by exact plugCorrect [e7220] rfl e7235 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8480 (s : Reads G) : Core.Red G.1 G.2 e7237 e7235 :=
  baseFull (.red_trans e7237 e7247 e7235 (h8478 s) (h8479 s) ⟨by decide, by decide⟩)

private theorem h8483 (s : Reads G) : Core.DefEq G.1 G.2 e7237 e7235 true :=
  baseFull (.defeq_red e7237 e7235 e7235 true true false (h8480 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7235 [] (Spine.spine_head e7235 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8484 (s : Reads G) : Core.DefEq G.1 G.2 e7235 e7237 true :=
  baseFull (.defeq_symm e7235 e7237 true true (h8483 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8485 (s : Reads G) : Core.DefEq G.1 G.2 e7236 e7173 true :=
  baseFull (.defeq_pi e794 e794 e7235 e7172 e7235 e7237 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7220] rfl e7235 0 (by decide)) (by exact plugCorrect [e7220] rfl e7172 0 (by decide)) (fun _ => h8484 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8487 (s : Reads G) : Core.Check G.1 G.2 e7157 e7218 :=
  baseFull (.check_app e7156 e1003 e7219 e7173 e7218 e7236 e7218 (h8392 s) (.inl rfl) (h8441 s) (fun _ => h8485 s) (by exact plugCorrect [e1003] rfl e7218 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8506 (s : Reads G) : Core.Check G.1 G.2 e7248 e9 :=
  baseFull (.check_app e793 e4353 e28 e1 e9 e1 e9 (h6620 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8509 (s : Reads G) : Core.Check G.1 G.2 e7249 e9 :=
  baseFull (.check_app e986 e4353 e28 e1 e9 e1 e9 (h8397 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8520 (s : Reads G) : Core.Check G.1 G.2 e7250 e7263 :=
  baseFull (.check_app e485 e7249 e484 e9 e483 e9 e7263 (h4033 s) (.inl rfl) (h8509 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7249] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8521 (s : Reads G) : Core.Check G.1 G.2 e7251 e9 :=
  baseFull (.check_app e989 e4353 e28 e1 e9 e1 e9 (h8410 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8528 (s : Reads G) : Core.Check G.1 G.2 e7252 e7265 :=
  baseFull (.check_app e7250 e7251 e7263 e9 e7262 e9 e7265 (h8520 s) (.inl rfl) (h8521 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7251] rfl e7262 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8537 (s : Reads G) : Core.Check G.1 G.2 e1009 e7270 :=
  baseFull (.check_app e106 e612 e105 e1 e104 e1 e7270 (h84 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e104 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8542 (s : Reads G) : Core.Check G.1 G.2 e7253 e7273 :=
  baseFull (.check_app e1009 e4352 e7270 e1 e7269 e1 e7273 (h8537 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e7269 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h8612 (s : Reads G) : Core.DefEq G.1 G.2 e7283 e7279 true :=
  baseFull (.defeq_symm e7283 e7279 true true (h8611 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8613 (s : Reads G) : Core.DefEq G.1 G.2 e7281 e7279 true :=
  baseFull (.defeq_red e7281 e7283 e7279 true true true (h8552 s) (fun _ => h8612 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8614 (s : Reads G) : Core.DefEq G.1 G.2 e7275 e7279 true :=
  baseFull (.defeq_red e7275 e7281 e7279 true true true (h8550 s) (fun _ => h8613 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8615 (s : Reads G) : Core.DefEq G.1 G.2 e7279 e7275 true :=
  baseFull (.defeq_symm e7279 e7275 true true (h8614 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8616 (s : Reads G) : Core.DefEq G.1 G.2 e7277 e7275 true :=
  baseFull (.defeq_red e7277 e7279 e7275 true true true (h8548 s) (fun _ => h8615 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8617 (s : Reads G) : Core.DefEq G.1 G.2 e7271 e7275 true :=
  baseFull (.defeq_red e7271 e7277 e7275 true true true (h8546 s) (fun _ => h8616 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8618 (s : Reads G) : Core.DefEq G.1 G.2 e7275 e7271 true :=
  baseFull (.defeq_symm e7275 e7271 true true (h8617 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8619 (s : Reads G) : Core.DefEq G.1 G.2 e4376 e7271 true :=
  baseFull (.defeq_red e4376 e7275 e7271 true true true (h8544 s) (fun _ => h8618 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8621 (s : Reads G) : Core.Check G.1 G.2 e7254 e7272 :=
  baseFull (.check_app e7253 e4369 e7273 e7271 e7272 e4376 e7272 (h8542 s) (.inl rfl) (h113 s) (fun _ => h8619 s) (by exact plugCorrect [e4369] rfl e7272 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8622 (s : Reads G) : Core.Red G.1 G.2 e7267 e7301 :=
  baseFull (.red_app e97 e4385 e7266 (h131 s) ⟨by decide, by decide⟩)

private theorem h8623 (s : Reads G) : Core.Red G.1 G.2 e7272 e7302 :=
  baseFull (.red_app e7267 e7301 e4353 (h8622 s) ⟨by decide, by decide⟩)

private theorem h8624 (s : Reads G) : Core.Red G.1 G.2 e989 e7303 :=
  baseFull (.red_app e41 e4391 e612 (h139 s) ⟨by decide, by decide⟩)

private theorem h8625 (s : Reads G) : Core.Red G.1 G.2 e7251 e7304 :=
  baseFull (.red_app e989 e7303 e4353 (h8624 s) ⟨by decide, by decide⟩)

private theorem h8626 (s : Reads G) : Core.Red G.1 G.2 e7303 e7305 :=
  baseFull (.red_app e4391 e4396 e612 (h150 s) ⟨by decide, by decide⟩)

private theorem h8627 (s : Reads G) : Core.Red G.1 G.2 e7304 e7306 :=
  baseFull (.red_app e7303 e7305 e4353 (h8626 s) ⟨by decide, by decide⟩)

private theorem h8628 (s : Reads G) : Core.Red G.1 G.2 e7301 e7307 :=
  baseFull (.red_app e4385 e4401 e7266 (h163 s) ⟨by decide, by decide⟩)

private theorem h8629 (s : Reads G) : Core.Red G.1 G.2 e7302 e7308 :=
  baseFull (.red_app e7301 e7307 e4353 (h8628 s) ⟨by decide, by decide⟩)

private theorem h8630 (s : Reads G) : Core.Red G.1 G.2 e7307 e7309 :=
  baseFull (.red_app e4401 e30 e7266 (h173 s) ⟨by decide, by decide⟩)

private theorem h8631 (s : Reads G) : Core.Red G.1 G.2 e7308 e7310 :=
  baseFull (.red_app e7307 e7309 e4353 (h8630 s) ⟨by decide, by decide⟩)

private theorem h8632 (s : Reads G) : Core.Red G.1 G.2 e7305 e7311 :=
  baseFull (.red_app e4396 e38 e612 (h183 s) ⟨by decide, by decide⟩)

private theorem h8633 (s : Reads G) : Core.Red G.1 G.2 e7306 e7312 :=
  baseFull (.red_app e7305 e7311 e4353 (h8632 s) ⟨by decide, by decide⟩)

private theorem h8634 (s : Reads G) : Core.Red G.1 G.2 e7311 e7313 :=
  baseFull (.red_app e38 e37 e612 (h187 s) ⟨by decide, by decide⟩)

private theorem h8635 (s : Reads G) : Core.Red G.1 G.2 e7312 e7314 :=
  baseFull (.red_app e7311 e7313 e4353 (h8634 s) ⟨by decide, by decide⟩)

private theorem h8642 (s : Reads G) : Core.Red G.1 G.2 e7313 e7316 :=
  baseFull (.red_beta e1 e36 e612 e7316 (by exact plugCorrect [e612] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8643 (s : Reads G) : Core.Red G.1 G.2 e7314 e7317 :=
  baseFull (.red_app e7313 e7316 e4353 (h8642 s) ⟨by decide, by decide⟩)

private theorem h8646 (s : Reads G) : Core.Red G.1 G.2 e7317 e7310 :=
  baseFull (.red_beta e1 e7315 e4353 e7310 (by exact plugCorrect [e4353] rfl e7315 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8647 (s : Reads G) : Core.Red G.1 G.2 e7314 e7310 :=
  baseFull (.red_trans e7314 e7317 e7310 (h8643 s) (h8646 s) ⟨by decide, by decide⟩)

private theorem h8651 (s : Reads G) : Core.DefEq G.1 G.2 e7314 e7310 true :=
  baseFull (.defeq_red e7314 e7310 e7310 true true false (h8647 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e7266,e4353]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8652 (s : Reads G) : Core.DefEq G.1 G.2 e7312 e7310 true :=
  baseFull (.defeq_red e7312 e7314 e7310 true true true (h8635 s) (fun _ => h8651 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8653 (s : Reads G) : Core.DefEq G.1 G.2 e7306 e7310 true :=
  baseFull (.defeq_red e7306 e7312 e7310 true true true (h8633 s) (fun _ => h8652 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8654 (s : Reads G) : Core.DefEq G.1 G.2 e7310 e7306 true :=
  baseFull (.defeq_symm e7310 e7306 true true (h8653 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8655 (s : Reads G) : Core.DefEq G.1 G.2 e7308 e7306 true :=
  baseFull (.defeq_red e7308 e7310 e7306 true true true (h8631 s) (fun _ => h8654 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8656 (s : Reads G) : Core.DefEq G.1 G.2 e7302 e7306 true :=
  baseFull (.defeq_red e7302 e7308 e7306 true true true (h8629 s) (fun _ => h8655 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8657 (s : Reads G) : Core.DefEq G.1 G.2 e7306 e7302 true :=
  baseFull (.defeq_symm e7306 e7302 true true (h8656 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8658 (s : Reads G) : Core.DefEq G.1 G.2 e7304 e7302 true :=
  baseFull (.defeq_red e7304 e7306 e7302 true true true (h8627 s) (fun _ => h8657 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8659 (s : Reads G) : Core.DefEq G.1 G.2 e7251 e7302 true :=
  baseFull (.defeq_red e7251 e7304 e7302 true true true (h8625 s) (fun _ => h8658 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8660 (s : Reads G) : Core.DefEq G.1 G.2 e7302 e7251 true :=
  baseFull (.defeq_symm e7302 e7251 true true (h8659 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8661 (s : Reads G) : Core.DefEq G.1 G.2 e7272 e7251 true :=
  baseFull (.defeq_red e7272 e7302 e7251 true true true (h8623 s) (fun _ => h8660 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8663 (s : Reads G) : Core.Check G.1 G.2 e7255 e7264 :=
  baseFull (.check_app e7252 e7254 e7265 e7251 e7264 e7272 e7264 (h8528 s) (.inl rfl) (h8621 s) (fun _ => h8661 s) (by exact plugCorrect [e7254] rfl e7264 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8665 (s : Reads G) : Core.Check G.1 G.2 e7256 e7318 :=
  baseFull (.check_lam e985 e7255 e7255 e7264 e7264 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7259] rfl e7255 0 (by decide)) (h8395 s) (.inl rfl) (h8663 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8667 (s : Reads G) : Core.Check G.1 G.2 e7257 e7319 :=
  baseFull (.check_lam e7248 e7256 e7256 e7318 e7318 e9 1 Level.zero (by decide) (by exact plugCorrect [e7258] rfl e7256 0 (by decide)) (h8506 s) (.inl rfl) (h8665 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8679 (s : Reads G) : Core.Check G.1 G.2 e1016 e7324 :=
  baseFull (.check_lam e1 e1015 e7257 e7319 e7323 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1015 0 (by decide)) (h1 s) (.inl rfl) (h8667 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8693 (s : Reads G) : Core.Red G.1 G.2 e7325 e7329 :=
  baseFull (.red_app e7170 e7244 e4353 (h8464 s) ⟨by decide, by decide⟩)

private theorem h8707 (s : Reads G) : Core.Red G.1 G.2 e7329 e7330 :=
  baseFull (.red_beta e1 e7243 e4353 e7330 (by exact plugCorrect [e4353] rfl e7243 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8708 (s : Reads G) : Core.Red G.1 G.2 e7325 e7330 :=
  baseFull (.red_trans e7325 e7329 e7330 (h8693 s) (h8707 s) ⟨by decide, by decide⟩)

private theorem h8709 (s : Reads G) : Core.Red G.1 G.2 e7328 e7331 :=
  baseFull (.red_app e7325 e7330 e7258 (h8708 s) ⟨by decide, by decide⟩)

private theorem h8710 (s : Reads G) : Core.Red G.1 G.2 e7331 e7318 :=
  baseFull (.red_beta e7248 e7318 e7258 e7318 (by exact plugCorrect [e7258] rfl e7318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8711 (s : Reads G) : Core.Red G.1 G.2 e7328 e7318 :=
  baseFull (.red_trans e7328 e7331 e7318 (h8709 s) (h8710 s) ⟨by decide, by decide⟩)

private theorem h8714 (s : Reads G) : Core.DefEq G.1 G.2 e7328 e7318 true :=
  baseFull (.defeq_red e7328 e7318 e7318 true true false (h8711 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7318 [] (Spine.spine_head e7318 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8715 (s : Reads G) : Core.DefEq G.1 G.2 e7318 e7328 true :=
  baseFull (.defeq_symm e7318 e7328 true true (h8714 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8716 (s : Reads G) : Core.DefEq G.1 G.2 e7319 e7327 true :=
  baseFull (.defeq_pi e7248 e7248 e7318 e7326 e7318 e7328 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7258] rfl e7318 0 (by decide)) (by exact plugCorrect [e7258] rfl e7326 0 (by decide)) (fun _ => h8715 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8717 (s : Reads G) : Core.DefEq G.1 G.2 e7324 e7177 true :=
  baseFull (.defeq_pi e1 e1 e7323 e7176 e7319 e7327 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e7323 0 (by decide)) (by exact plugCorrect [e4352] rfl e7176 0 (by decide)) (fun _ => h8716 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8719 (s : Reads G) : Core.Check G.1 G.2 e7158 e7217 :=
  baseFull (.check_app e7157 e1016 e7218 e7177 e7217 e7324 e7217 (h8487 s) (.inl rfl) (h8679 s) (fun _ => h8717 s) (by exact plugCorrect [e1016] rfl e7217 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8743 (s : Reads G) : Core.Check G.1 G.2 e5233 e28 :=
  baseFull (.check_app e97 e4353 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8744 (s : Reads G) : Core.Check G.1 G.2 e7332 e9 :=
  baseFull (.check_app e5233 e612 e28 e1 e9 e1 e9 (h8743 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8754 (s : Reads G) : Core.Check G.1 G.2 e7333 e0 :=
  baseFull (.check_app e962 e4353 e2359 e1 e0 e1 e0 (h8204 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8766 (s : Reads G) : Core.Check G.1 G.2 e7334 e7354 :=
  baseFull (.check_app e591 e7332 e6052 e9 e6051 e9 e7354 (h4887 s) (.inl rfl) (h8744 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7332] rfl e6051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8767 (s : Reads G) : Core.Check G.1 G.2 e7335 e28 :=
  baseFull (.check_app e737 e4353 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8768 (s : Reads G) : Core.Check G.1 G.2 e7336 e9 :=
  baseFull (.check_app e7335 e612 e28 e1 e9 e1 e9 (h8767 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8770 (s : Reads G) : Core.Check G.1 G.2 e7337 e123 :=
  baseFull (.check_app e467 e7336 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h8768 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7336] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8771 (s : Reads G) : Core.Check G.1 G.2 e7338 e28 :=
  baseFull (.check_app e41 e4353 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8772 (s : Reads G) : Core.Check G.1 G.2 e7339 e9 :=
  baseFull (.check_app e7338 e612 e28 e1 e9 e1 e9 (h8771 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8774 (s : Reads G) : Core.Check G.1 G.2 e7340 e9 :=
  baseFull (.check_app e7337 e7339 e123 e9 e9 e9 e9 (h8770 s) (.inl rfl) (h8772 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7339] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8781 (s : Reads G) : Core.Check G.1 G.2 e7341 e7356 :=
  baseFull (.check_app e7334 e7340 e7354 e9 e7353 e9 e7356 (h8766 s) (.inl rfl) (h8774 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7340] rfl e7353 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8782 (s : Reads G) : Core.Check G.1 G.2 e7346 e7332 :=
  baseFull (.check_fvar 1 e7332 ⟨by decide, by decide⟩)

private theorem h8784 (s : Reads G) : Core.Check G.1 G.2 e7347 e7355 :=
  baseFull (.check_app e7341 e7346 e7356 e7332 e7355 e7332 e7355 (h8781 s) (.inl rfl) (h8782 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7346] rfl e7355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8785 (s : Reads G) : Core.Red G.1 G.2 e7351 e7357 :=
  baseFull (.red_app e193 e192 e7332 (h2746 s) ⟨by decide, by decide⟩)

private theorem h8789 (s : Reads G) : Core.Red G.1 G.2 e7357 e7358 :=
  baseFull (.red_beta e9 e191 e7332 e7358 (by exact plugCorrect [e7332] rfl e191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8790 (s : Reads G) : Core.Red G.1 G.2 e7332 e7359 :=
  baseFull (.red_app e5233 e5240 e612 (h2755 s) ⟨by decide, by decide⟩)

private theorem h8791 (s : Reads G) : Core.Red G.1 G.2 e7359 e7360 :=
  baseFull (.red_app e5240 e5242 e612 (h2757 s) ⟨by decide, by decide⟩)

private theorem h8792 (s : Reads G) : Core.Red G.1 G.2 e7360 e7361 :=
  baseFull (.red_app e5242 e5248 e612 (h2763 s) ⟨by decide, by decide⟩)

private theorem h8795 (s : Reads G) : Core.DefEq G.1 G.2 e5249 e7361 true :=
  baseFull (.defeq_app e5248 e74 e5248 e612 true true (fun h => (h rfl).elim) (fun _ => h8599 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353,e74]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353,e612]) s.elim7 s.plain7) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8796 (s : Reads G) : Core.DefEq G.1 G.2 e5243 e7361 true :=
  baseFull (.defeq_red e5243 e5249 e7361 true true true (h2764 s) (fun _ => h8795 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8797 (s : Reads G) : Core.DefEq G.1 G.2 e7361 e5243 true :=
  baseFull (.defeq_symm e7361 e5243 true true (h8796 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8798 (s : Reads G) : Core.DefEq G.1 G.2 e7360 e5243 true :=
  baseFull (.defeq_red e7360 e7361 e5243 true true true (h8792 s) (fun _ => h8797 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8799 (s : Reads G) : Core.DefEq G.1 G.2 e7359 e5243 true :=
  baseFull (.defeq_red e7359 e7360 e5243 true true true (h8791 s) (fun _ => h8798 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8800 (s : Reads G) : Core.DefEq G.1 G.2 e5243 e7359 true :=
  baseFull (.defeq_symm e5243 e7359 true true (h8799 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8801 (s : Reads G) : Core.DefEq G.1 G.2 e5241 e7359 true :=
  baseFull (.defeq_red e5241 e5243 e7359 true true true (h2758 s) (fun _ => h8800 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8802 (s : Reads G) : Core.DefEq G.1 G.2 e5234 e7359 true :=
  baseFull (.defeq_red e5234 e5241 e7359 true true true (h2756 s) (fun _ => h8801 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8803 (s : Reads G) : Core.DefEq G.1 G.2 e7359 e5234 true :=
  baseFull (.defeq_symm e7359 e5234 true true (h8802 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8804 (s : Reads G) : Core.DefEq G.1 G.2 e7332 e5234 true :=
  baseFull (.defeq_red e7332 e7359 e5234 true true true (h8790 s) (fun _ => h8803 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8806 (s : Reads G) : Core.DefEq G.1 G.2 e7358 e5235 true :=
  baseFull (.defeq_pi e7332 e5234 e190 e190 e190 e190 1 true true (fun _ => h8804 s) (by decide) (by decide) (by exact plugCorrect [e7346] rfl e190 0 (by decide)) (by exact plugCorrect [e7346] rfl e190 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8807 (s : Reads G) : Core.DefEq G.1 G.2 e7357 e5235 true :=
  baseFull (.defeq_red e7357 e7358 e5235 true true true (h8789 s) (fun _ => h8806 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8808 (s : Reads G) : Core.DefEq G.1 G.2 e7351 e5235 true :=
  baseFull (.defeq_red e7351 e7357 e5235 true true true (h8785 s) (fun _ => h8807 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8809 (s : Reads G) : Core.DefEq G.1 G.2 e5235 e7351 true :=
  baseFull (.defeq_symm e5235 e7351 true true (h8808 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8811 (s : Reads G) : Core.Check G.1 G.2 e7348 e7340 :=
  baseFull (.check_app e7347 e5232 e7355 e7351 e7340 e5235 e7340 (h8784 s) (.inl rfl) (h2737 s) (fun _ => h8809 s) (by exact plugCorrect [e5232] rfl e7340 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8813 (s : Reads G) : Core.Check G.1 G.2 e7349 e7362 :=
  baseFull (.check_lam e7333 e7348 e7348 e7340 e7340 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7350] rfl e7348 0 (by decide)) (h8754 s) (.inl rfl) (h8811 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8815 (s : Reads G) : Core.Check G.1 G.2 e7345 e7363 :=
  baseFull (.check_lam e7332 e7344 e7349 e7362 e7362 e9 1 Level.zero (by decide) (by exact plugCorrect [e7346] rfl e7344 0 (by decide)) (h8744 s) (.inl rfl) (h8813 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8829 (s : Reads G) : Core.Check G.1 G.2 e1033 e7366 :=
  baseFull (.check_lam e1 e1032 e7345 e7363 e7365 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1032 0 (by decide)) (h1 s) (.inl rfl) (h8815 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h8864 (s : Reads G) : Core.Red G.1 G.2 e7367 e7379 :=
  baseFull (.red_beta e1 e979 e4353 e7379 (by exact plugCorrect [e4353] rfl e979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8865 (s : Reads G) : Core.Red G.1 G.2 e7368 e7380 :=
  baseFull (.red_app e7367 e7379 e612 (h8864 s) ⟨by decide, by decide⟩)

private theorem h8877 (s : Reads G) : Core.Red G.1 G.2 e7380 e7381 :=
  baseFull (.red_beta e1 e7378 e612 e7381 (by exact plugCorrect [e612] rfl e7378 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8878 (s : Reads G) : Core.Red G.1 G.2 e7368 e7381 :=
  baseFull (.red_trans e7368 e7380 e7381 (h8865 s) (h8877 s) ⟨by decide, by decide⟩)

private theorem h8879 (s : Reads G) : Core.Red G.1 G.2 e7371 e7382 :=
  baseFull (.red_app e7368 e7381 e7346 (h8878 s) ⟨by decide, by decide⟩)

private theorem h8880 (s : Reads G) : Core.Red G.1 G.2 e7382 e7362 :=
  baseFull (.red_beta e7332 e7362 e7346 e7362 (by exact plugCorrect [e7346] rfl e7362 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8881 (s : Reads G) : Core.Red G.1 G.2 e7371 e7362 :=
  baseFull (.red_trans e7371 e7382 e7362 (h8879 s) (h8880 s) ⟨by decide, by decide⟩)

private theorem h8884 (s : Reads G) : Core.DefEq G.1 G.2 e7371 e7362 true :=
  baseFull (.defeq_red e7371 e7362 e7362 true true false (h8881 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7362 [] (Spine.spine_head e7362 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8885 (s : Reads G) : Core.DefEq G.1 G.2 e7362 e7371 true :=
  baseFull (.defeq_symm e7362 e7371 true true (h8884 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h8886 (s : Reads G) : Core.DefEq G.1 G.2 e7363 e7370 true :=
  baseFull (.defeq_pi e7332 e7332 e7362 e7369 e7362 e7371 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7346] rfl e7362 0 (by decide)) (by exact plugCorrect [e7346] rfl e7369 0 (by decide)) (fun _ => h8885 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8887 (s : Reads G) : Core.DefEq G.1 G.2 e7366 e7182 true :=
  baseFull (.defeq_pi e1 e1 e7365 e7181 e7363 e7370 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e7365 0 (by decide)) (by exact plugCorrect [e4352] rfl e7181 0 (by decide)) (fun _ => h8886 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h8889 (s : Reads G) : Core.Check G.1 G.2 e7159 e7216 :=
  baseFull (.check_app e7158 e1033 e7217 e7182 e7216 e7366 e7216 (h8719 s) (.inl rfl) (h8829 s) (fun _ => h8887 s) (by exact plugCorrect [e1033] rfl e7216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9002 (s : Reads G) : Core.Check G.1 G.2 e7426 e9 :=
  baseFull (.check_app e5233 e6099 e28 e1 e9 e1 e9 (h8743 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9029 (s : Reads G) : Core.Check G.1 G.2 e1039 e1038 :=
  baseFull (.check_const 987 0 0 [] e1038 e1038 rfl s.c67 (by lv) ⟨by decide, by decide⟩)

private theorem h9032 (s : Reads G) : Core.Check G.1 G.2 e7384 e7469 :=
  baseFull (.check_app e1039 e4352 e1038 e1 e1037 e1 e7469 (h9029 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1037 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9034 (s : Reads G) : Core.Check G.1 G.2 e7427 e7470 :=
  baseFull (.check_app e7384 e4522 e7469 e1 e7468 e1 e7470 (h9032 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e7468 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9035 (s : Reads G) : Core.Check G.1 G.2 e7456 e7426 :=
  baseFull (.check_fvar 2 e7426 ⟨by decide, by decide⟩)

private theorem h9037 (s : Reads G) : Core.Check G.1 G.2 e7457 e5281 :=
  baseFull (.check_app e7427 e7456 e7470 e7426 e5281 e7426 e5281 (h9034 s) (.inl rfl) (h9035 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7456] rfl e5281 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9049 (s : Reads G) : Core.Check G.1 G.2 e1043 e918 :=
  baseFull (.check_const 1125 0 0 [] e918 e918 rfl s.c61 (by lv) ⟨by decide, by decide⟩)

private theorem h9050 (s : Reads G) : Core.Check G.1 G.2 e7387 e6967 :=
  baseFull (.check_app e1043 e4352 e918 e1 e917 e1 e6967 (h9049 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e917 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9051 (s : Reads G) : Core.Check G.1 G.2 e7429 e6985 :=
  baseFull (.check_app e7387 e4522 e6967 e1 e6966 e1 e6985 (h9050 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6966 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9053 (s : Reads G) : Core.Check G.1 G.2 e7430 e9 :=
  baseFull (.check_app e7335 e6099 e28 e1 e9 e1 e9 (h8767 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9055 (s : Reads G) : Core.Check G.1 G.2 e7431 e123 :=
  baseFull (.check_app e467 e7430 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h9053 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7430] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9056 (s : Reads G) : Core.Check G.1 G.2 e7432 e9 :=
  baseFull (.check_app e7338 e6099 e28 e1 e9 e1 e9 (h8771 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9058 (s : Reads G) : Core.Check G.1 G.2 e7433 e9 :=
  baseFull (.check_app e7431 e7432 e123 e9 e9 e9 e9 (h9055 s) (.inl rfl) (h9056 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7432] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9060 (s : Reads G) : Core.Check G.1 G.2 e7434 e6971 :=
  baseFull (.check_lam e6970 e7433 e7433 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e6986] rfl e7433 0 (by decide)) (h7730 s) (.inl rfl) (h9058 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9078 (s : Reads G) : Core.Check G.1 G.2 e7435 e7482 :=
  baseFull (.check_app e7429 e7434 e6985 e6971 e6984 e6971 e7482 (h9051 s) (.inl rfl) (h9060 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7434] rfl e6984 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9079 (s : Reads G) : Core.Check G.1 G.2 e7460 e7333 :=
  baseFull (.check_fvar 3 e7333 ⟨by decide, by decide⟩)

private theorem h9099 (s : Reads G) : Core.Red G.1 G.2 e958 e7496 :=
  baseFull (.red_delta 10 1 0 [Level.zero] e957 e938 e7496 rfl s.plain63 s.elim63 s.v63 s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h9100 (s : Reads G) : Core.Red G.1 G.2 e962 e7497 :=
  baseFull (.red_app e958 e7496 e961 (h9099 s) ⟨by decide, by decide⟩)

private theorem h9101 (s : Reads G) : Core.Red G.1 G.2 e7333 e7498 :=
  baseFull (.red_app e962 e7497 e4353 (h9100 s) ⟨by decide, by decide⟩)

private theorem h9120 (s : Reads G) : Core.Red G.1 G.2 e7497 e7506 :=
  baseFull (.red_beta e28 e7495 e961 e7506 (by exact plugCorrect [e961] rfl e7495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9121 (s : Reads G) : Core.Red G.1 G.2 e7498 e7507 :=
  baseFull (.red_app e7497 e7506 e4353 (h9120 s) ⟨by decide, by decide⟩)

private theorem h9124 (s : Reads G) : Core.Red G.1 G.2 e7507 e7508 :=
  baseFull (.red_beta e1 e7505 e4353 e7508 (by exact plugCorrect [e4353] rfl e7505 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9167 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4352 true :=
  baseFull (.stuck_fvar e4352 e1 0 [] (by decide) (Spine.spine_head e4352 (fun _ _ h => nomatch h)))

private theorem h9168 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4353 false :=
  baseFull (.stuck_succ 2 e4352 e4352 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h9167 s))

private theorem h9169 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4353 e4352 :=
  baseFull (.nat_safe_stuck e32 e4352 (h9168 s) ⟨by decide, by decide⟩)

private theorem h9176 (s : Reads G) : Core.Red G.1 G.2 e7508 e7531 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e7503) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h9204 (s : Reads G) : Core.Red G.1 G.2 e7528 e7543 :=
  baseFull (.red_beta e7510 e7525 e7484 e7543 (by exact plugCorrect [e7484] rfl e7525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9205 (s : Reads G) : Core.Red G.1 G.2 e7529 e7544 :=
  baseFull (.red_app e7528 e7543 e7486 (h9204 s) ⟨by decide, by decide⟩)

private theorem h9220 (s : Reads G) : Core.Red G.1 G.2 e7544 e7549 :=
  baseFull (.red_beta e7532 e7542 e7486 e7549 (by exact plugCorrect [e7486] rfl e7542 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9221 (s : Reads G) : Core.Red G.1 G.2 e7529 e7549 :=
  baseFull (.red_trans e7529 e7544 e7549 (h9205 s) (h9220 s) ⟨by decide, by decide⟩)

private theorem h9222 (s : Reads G) : Core.Red G.1 G.2 e7530 e7550 :=
  baseFull (.red_app e7529 e7549 e7503 (h9221 s) ⟨by decide, by decide⟩)

private theorem h9233 (s : Reads G) : Core.Red G.1 G.2 e7550 e7553 :=
  baseFull (.red_beta e7536 e7548 e7503 e7553 (by exact plugCorrect [e7503] rfl e7548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9234 (s : Reads G) : Core.Red G.1 G.2 e7530 e7553 :=
  baseFull (.red_trans e7530 e7550 e7553 (h9222 s) (h9233 s) ⟨by decide, by decide⟩)

private theorem h9235 (s : Reads G) : Core.Red G.1 G.2 e7531 e7554 :=
  baseFull (.red_app e7530 e7553 e4352 (h9234 s) ⟨by decide, by decide⟩)

private theorem h9241 (s : Reads G) : Core.Red G.1 G.2 e7554 e7557 :=
  baseFull (.red_beta e1 e7552 e4352 e7557 (by exact plugCorrect [e4352] rfl e7552 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9248 (s : Reads G) : Core.Red G.1 G.2 e7555 e7561 :=
  baseFull (.red_beta e1 e7502 e4352 e7561 (by exact plugCorrect [e4352] rfl e7502 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9249 (s : Reads G) : Core.Red G.1 G.2 e7557 e7562 :=
  baseFull (.red_app e7555 e7561 e7556 (h9248 s) ⟨by decide, by decide⟩)

private theorem h9254 (s : Reads G) : Core.Red G.1 G.2 e7562 e7563 :=
  baseFull (.red_beta e0 e7560 e7556 e7563 (by exact plugCorrect [e7556] rfl e7560 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9255 (s : Reads G) : Core.Red G.1 G.2 e7557 e7563 :=
  baseFull (.red_trans e7557 e7562 e7563 (h9249 s) (h9254 s) ⟨by decide, by decide⟩)

private theorem h9256 (s : Reads G) : Core.Red G.1 G.2 e7554 e7563 :=
  baseFull (.red_trans e7554 e7557 e7563 (h9241 s) (h9255 s) ⟨by decide, by decide⟩)

private theorem h9257 (s : Reads G) : Core.Red G.1 G.2 e7531 e7563 :=
  baseFull (.red_trans e7531 e7554 e7563 (h9235 s) (h9256 s) ⟨by decide, by decide⟩)

private theorem h9258 (s : Reads G) : Core.Red G.1 G.2 e7508 e7563 :=
  baseFull (.red_trans e7508 e7531 e7563 (h9176 s) (h9257 s) ⟨by decide, by decide⟩)

private theorem h9259 (s : Reads G) : Core.Red G.1 G.2 e7507 e7563 :=
  baseFull (.red_trans e7507 e7508 e7563 (h9124 s) (h9258 s) ⟨by decide, by decide⟩)

private theorem h9260 (s : Reads G) : Core.Red G.1 G.2 e7498 e7563 :=
  baseFull (.red_trans e7498 e7507 e7563 (h9121 s) (h9259 s) ⟨by decide, by decide⟩)

private theorem h9261 (s : Reads G) : Core.Red G.1 G.2 e7333 e7563 :=
  baseFull (.red_trans e7333 e7498 e7563 (h9101 s) (h9260 s) ⟨by decide, by decide⟩)

private theorem h9324 (s : Reads G) : Core.Check G.1 G.2 e7461 e7558 :=
  StringListBelowAt.firstField s.proj Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_zero_r _) (.lmax_same _) rfl (a := e7558) (b := e7556) (h9079 s) (.inr (h9261 s)) rfl rfl rfl

private theorem h9325 (s : Reads G) : Core.Red G.1 G.2 e7558 e7127 :=
  baseFull (.red_beta e1 e960 e4352 e7127 (by exact plugCorrect [e4352] rfl e960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9326 (s : Reads G) : Core.Check G.1 G.2 e7462 e7130 :=
  baseFull (.check_app e7461 e4522 e7558 e1 e7126 e1 e7130 (h9324 s) (.inr (h9325 s)) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e7126 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9328 (s : Reads G) : Core.Check G.1 G.2 e7471 e6970 :=
  baseFull (.check_app e7462 e7457 e7130 e5281 e6970 e5281 e6970 (h9326 s) (.inl rfl) (h9037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7457] rfl e6970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9337 (s : Reads G) : Core.Check G.1 G.2 e7472 e7580 :=
  baseFull (.check_app e7435 e7471 e7482 e6970 e7481 e6970 e7580 (h9078 s) (.inl rfl) (h9328 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7471] rfl e7481 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9354 (s : Reads G) : Core.Check G.1 G.2 e7439 e7586 :=
  baseFull (.check_app e476 e7430 e475 e9 e474 e9 e7586 (h4012 s) (.inl rfl) (h9053 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7430] rfl e474 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9361 (s : Reads G) : Core.Check G.1 G.2 e7440 e7587 :=
  baseFull (.check_app e7439 e7432 e7586 e9 e7585 e9 e7587 (h9354 s) (.inl rfl) (h9056 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7432] rfl e7585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9386 (s : Reads G) : Core.Check G.1 G.2 e1083 e7604 :=
  baseFull (.check_const 172 2 0 [Level.zero,(Level.succ Level.zero)] e1082 e7604 rfl s.c68 (by lv) ⟨by decide, by decide⟩)

private theorem h9414 (s : Reads G) : Core.Check G.1 G.2 e1084 e7614 :=
  baseFull (.check_app e1083 e1 e7604 e0 e7603 e0 e7614 (h9386 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7603 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9428 (s : Reads G) : Core.Check G.1 G.2 e7400 e7623 :=
  baseFull (.check_app e1084 e4352 e7614 e1 e7613 e1 e7623 (h9414 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e7613 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9434 (s : Reads G) : Core.Check G.1 G.2 e7624 e7625 :=
  baseFull (.check_lam e6968 e7430 e7430 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e7581] rfl e7430 0 (by decide)) (h7727 s) (.inl rfl) (h9053 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9436 (s : Reads G) : Core.Check G.1 G.2 e7403 e7616 :=
  baseFull (.check_lam e1 e7402 e7624 e7625 e7615 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e7402 0 (by decide)) (h1 s) (.inl rfl) (h9434 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9453 (s : Reads G) : Core.Check G.1 G.2 e7404 e7632 :=
  baseFull (.check_app e7400 e7403 e7623 e7616 e7622 e7616 e7632 (h9428 s) (.inl rfl) (h9436 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7403] rfl e7622 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9457 (s : Reads G) : Core.Check G.1 G.2 e7405 e7633 :=
  baseFull (.check_app e999 e4353 e7234 e1 e7233 e1 e7633 (h8431 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e7233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9463 (s : Reads G) : Core.Red G.1 G.2 e7626 e7635 :=
  baseFull (.red_beta e1 e7402 e4352 e7635 (by exact plugCorrect [e4352] rfl e7402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9464 (s : Reads G) : Core.Red G.1 G.2 e7627 e7636 :=
  baseFull (.red_app e7626 e7635 e7618 (h9463 s) ⟨by decide, by decide⟩)

private theorem h9466 (s : Reads G) : Core.Red G.1 G.2 e7636 e7633 :=
  baseFull (.red_beta e7634 e7633 e7618 e7633 (by exact plugCorrect [e7618] rfl e7633 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9467 (s : Reads G) : Core.Red G.1 G.2 e7627 e7633 :=
  baseFull (.red_trans e7627 e7636 e7633 (h9464 s) (h9466 s) ⟨by decide, by decide⟩)

private theorem h9473 (s : Reads G) : Core.DefEq G.1 G.2 e7627 e7633 true :=
  baseFull (.defeq_red e7627 e7633 e7633 true true false (h9467 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e4353,e4353]) s.elim59 s.plain59) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9474 (s : Reads G) : Core.DefEq G.1 G.2 e7633 e7627 true :=
  baseFull (.defeq_symm e7633 e7627 true true (h9473 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9476 (s : Reads G) : Core.Check G.1 G.2 e7406 e7631 :=
  baseFull (.check_app e7404 e7405 e7632 e7627 e7631 e7633 e7631 (h9453 s) (.inl rfl) (h9457 s) (fun _ => h9474 s) (by exact plugCorrect [e7405] rfl e7631 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9481 (s : Reads G) : Core.Check G.1 G.2 e7441 e7639 :=
  baseFull (.check_app e7406 e4522 e7631 e1 e7630 e1 e7639 (h9476 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e7630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9482 (s : Reads G) : Core.Check G.1 G.2 e7581 e6968 :=
  baseFull (.check_fvar 2 e6968 ⟨by decide, by decide⟩)

private theorem h9485 (s : Reads G) : Core.Check G.1 G.2 e7582 e7640 :=
  baseFull (.check_app e7441 e7581 e7639 e6968 e7638 e6968 e7640 (h9481 s) (.inl rfl) (h9482 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7581] rfl e7638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9486 (s : Reads G) : Core.Red G.1 G.2 e7637 e7624 :=
  baseFull (.red_beta e1 e7402 e4522 e7624 (by exact plugCorrect [e4522] rfl e7402 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9487 (s : Reads G) : Core.Red G.1 G.2 e7640 e7641 :=
  baseFull (.red_app e7637 e7624 e7581 (h9486 s) ⟨by decide, by decide⟩)

private theorem h9488 (s : Reads G) : Core.Red G.1 G.2 e7641 e7430 :=
  baseFull (.red_beta e6968 e7430 e7581 e7430 (by exact plugCorrect [e7581] rfl e7430 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9489 (s : Reads G) : Core.Red G.1 G.2 e7640 e7430 :=
  baseFull (.red_trans e7640 e7641 e7430 (h9487 s) (h9488 s) ⟨by decide, by decide⟩)

private theorem h9492 (s : Reads G) : Core.DefEq G.1 G.2 e7640 e7430 true :=
  baseFull (.defeq_red e7640 e7430 e7430 true true false (h9489 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 170 [(Level.succ Level.zero)] [e1,e4353,e6099]) s.elim59 s.plain59) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9494 (s : Reads G) : Core.Check G.1 G.2 e7583 e7433 :=
  baseFull (.check_app e7440 e7582 e7587 e7430 e7433 e7640 e7433 (h9361 s) (.inl rfl) (h9485 s) (fun _ => h9492 s) (by exact plugCorrect [e7582] rfl e7433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9496 (s : Reads G) : Core.Check G.1 G.2 e7444 e7642 :=
  baseFull (.check_lam e6968 e7443 e7583 e7433 e7433 e9 2 Level.zero (by decide) (by exact plugCorrect [e7581] rfl e7443 0 (by decide)) (h7727 s) (.inl rfl) (h9494 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9503 (s : Reads G) : Core.Red G.1 G.2 e7644 e7433 :=
  baseFull (.red_beta e6970 e7433 e7643 e7433 (by exact plugCorrect [e7643] rfl e7433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9508 (s : Reads G) : Core.DefEq G.1 G.2 e7644 e7433 true :=
  baseFull (.defeq_red e7644 e7433 e7433 true true false (h9503 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e7430,e7432]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9509 (s : Reads G) : Core.DefEq G.1 G.2 e7433 e7644 true :=
  baseFull (.defeq_symm e7433 e7644 true true (h9508 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9510 (s : Reads G) : Core.DefEq G.1 G.2 e7642 e7476 true :=
  baseFull (.defeq_pi e6968 e6968 e7433 e7475 e7433 e7644 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7581] rfl e7433 0 (by decide)) (by exact plugCorrect [e7581] rfl e7475 0 (by decide)) (fun _ => h9509 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h9512 (s : Reads G) : Core.Check G.1 G.2 e7473 e7579 :=
  baseFull (.check_app e7472 e7444 e7580 e7476 e7579 e7642 e7579 (h9337 s) (.inl rfl) (h9496 s) (fun _ => h9510 s) (by exact plugCorrect [e7444] rfl e7579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9522 (s : Reads G) : Core.Check G.1 G.2 e7446 e7649 :=
  baseFull (.check_app e485 e7430 e484 e9 e483 e9 e7649 (h4033 s) (.inl rfl) (h9053 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7430] rfl e483 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9525 (s : Reads G) : Core.Check G.1 G.2 e7447 e7650 :=
  baseFull (.check_app e7446 e7432 e7649 e9 e7648 e9 e7650 (h9522 s) (.inl rfl) (h9056 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7432] rfl e7648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9560 (s : Reads G) : Core.Check G.1 G.2 e1126 e7660 :=
  baseFull (.check_const 100 3 0 [Level.zero,Level.zero,Level.zero] e1120 e7660 rfl s.c70 (by lv) ⟨by decide, by decide⟩)

private theorem h9572 (s : Reads G) : Core.Check G.1 G.2 e1127 e7667 :=
  baseFull (.check_app e1126 e1 e7660 e0 e7659 e0 e7667 (h9560 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9582 (s : Reads G) : Core.Check G.1 G.2 e1128 e7672 :=
  baseFull (.check_app e1127 e1 e7667 e0 e7666 e0 e7672 (h9572 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9584 (s : Reads G) : Core.Red G.1 G.2 e7651 e7673 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e1104 e1103 e7673 rfl s.plain71 s.elim71 s.v71 s.c71 (by lv) ⟨by decide, by decide⟩)

private theorem h9585 (s : Reads G) : Core.Red G.1 G.2 e7652 e7674 :=
  baseFull (.red_app e7651 e7673 e0 (h9584 s) ⟨by decide, by decide⟩)

private theorem h9588 (s : Reads G) : Core.Red G.1 G.2 e7674 e0 :=
  baseFull (.red_beta e7509 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9591 (s : Reads G) : Core.DefEq G.1 G.2 e7674 e0 true :=
  baseFull (.defeq_red e7674 e0 e0 true true false (h9588 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9592 (s : Reads G) : Core.DefEq G.1 G.2 e7652 e0 true :=
  baseFull (.defeq_red e7652 e7674 e0 true true true (h9585 s) (fun _ => h9591 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9593 (s : Reads G) : Core.DefEq G.1 G.2 e0 e7652 true :=
  baseFull (.defeq_symm e0 e7652 true true (h9592 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h9600 (s : Reads G) : Core.Check G.1 G.2 e1129 e7676 :=
  baseFull (.check_app e1128 e1 e7672 e7652 e7671 e0 e7676 (h9582 s) (.inl rfl) (h1 s) (fun _ => h9593 s) (by exact plugCorrect [e1] rfl e7671 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9611 (s : Reads G) : Core.Check G.1 G.2 e1168 e7682 :=
  baseFull (.check_const 101 1 0 [Level.zero] e1137 e7682 rfl s.c73 (by lv) ⟨by decide, by decide⟩)

private theorem h9619 (s : Reads G) : Core.Check G.1 G.2 e1169 e7683 :=
  baseFull (.check_app e1168 e1 e7682 e0 e7681 e0 e7683 (h9611 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e7681 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9621 (s : Reads G) : Core.Check G.1 G.2 e1311 e1171 :=
  baseFull (.check_const 96 0 0 [] e1171 e1171 rfl s.c77 (by lv) ⟨by decide, by decide⟩)

private theorem h9623 (s : Reads G) : Core.Check G.1 G.2 e1312 e7675 :=
  baseFull (.check_app e1169 e1311 e7683 e1171 e7675 e1171 e7675 (h9619 s) (.inl rfl) (h9621 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1311] rfl e7675 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9625 (s : Reads G) : Core.Check G.1 G.2 e1313 e1179 :=
  baseFull (.check_app e1129 e1312 e7676 e7675 e1179 e7675 e1179 (h9600 s) (.inl rfl) (h9623 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1312] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9627 (s : Reads G) : Core.Check G.1 G.2 e7414 e31 :=
  baseFull (.check_app e1313 e4352 e1179 e1 e31 e1 e31 (h9625 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9628 (s : Reads G) : Core.Check G.1 G.2 e1315 e1 :=
  baseFull (.check_nat 1 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h9635 (s : Reads G) : Core.Check G.1 G.2 e1316 e7685 :=
  baseFull (.check_app e55 e1315 e4365 e1 e4364 e1 e7685 (h53 s) (.inl rfl) (h9628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1315] rfl e4364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9636 (s : Reads G) : Core.Check G.1 G.2 e1317 e7684 :=
  baseFull (.check_app e72 e1315 e61 e1 e60 e1 e7684 (h63 s) (.inl rfl) (h9628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1315] rfl e60 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9638 (s : Reads G) : Core.Check G.1 G.2 e1318 e1 :=
  baseFull (.check_app e1316 e1317 e7685 e7684 e1 e7684 e1 (h9635 s) (.inl rfl) (h9636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1317] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9640 (s : Reads G) : Core.Check G.1 G.2 e7415 e1 :=
  baseFull (.check_app e7414 e1318 e31 e1 e1 e1 e1 (h9627 s) (.inl rfl) (h9638 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1318] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9657 (s : Reads G) : Core.Check G.1 G.2 e7416 e7692 :=
  baseFull (.check_app e106 e7415 e105 e1 e104 e1 e7692 (h84 s) (.inl rfl) (h9640 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7415] rfl e104 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9663 (s : Reads G) : Core.Check G.1 G.2 e7448 e7695 :=
  baseFull (.check_app e7416 e4522 e7692 e1 e7691 e1 e7695 (h9657 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e7691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9664 (s : Reads G) : Core.Check G.1 G.2 e7645 e6180 :=
  baseFull (.check_fvar 2 e6180 ⟨by decide, by decide⟩)

private theorem h9665 (s : Reads G) : Core.Red G.1 G.2 e6180 e7696 :=
  baseFull (.red_app e5229 e5238 e4522 (h2753 s) ⟨by decide, by decide⟩)

private theorem h9666 (s : Reads G) : Core.Red G.1 G.2 e7686 e7697 :=
  baseFull (.red_app e97 e4385 e7415 (h131 s) ⟨by decide, by decide⟩)

private theorem h9667 (s : Reads G) : Core.Red G.1 G.2 e7693 e7698 :=
  baseFull (.red_app e7686 e7697 e4522 (h9666 s) ⟨by decide, by decide⟩)

private theorem h9668 (s : Reads G) : Core.Red G.1 G.2 e7697 e7699 :=
  baseFull (.red_app e4385 e4401 e7415 (h163 s) ⟨by decide, by decide⟩)

private theorem h9669 (s : Reads G) : Core.Red G.1 G.2 e7698 e7700 :=
  baseFull (.red_app e7697 e7699 e4522 (h9668 s) ⟨by decide, by decide⟩)

private theorem h9670 (s : Reads G) : Core.Red G.1 G.2 e7696 e7701 :=
  baseFull (.red_app e5238 e5244 e4522 (h2759 s) ⟨by decide, by decide⟩)

private theorem h9671 (s : Reads G) : Core.Red G.1 G.2 e7701 e7702 :=
  baseFull (.red_app e5244 e5246 e4522 (h2761 s) ⟨by decide, by decide⟩)

private theorem h9672 (s : Reads G) : Core.Red G.1 G.2 e7699 e7703 :=
  baseFull (.red_app e4401 e30 e7415 (h173 s) ⟨by decide, by decide⟩)

private theorem h9673 (s : Reads G) : Core.Red G.1 G.2 e7700 e7704 :=
  baseFull (.red_app e7699 e7703 e4522 (h9672 s) ⟨by decide, by decide⟩)

private theorem h9674 (s : Reads G) : Core.Red G.1 G.2 e7702 e7705 :=
  baseFull (.red_app e5246 e5250 e4522 (h2765 s) ⟨by decide, by decide⟩)

private theorem h9675 (s : Reads G) : Core.Red G.1 G.2 e7705 e7706 :=
  baseFull (.red_app e5250 e5253 e4522 (h2772 s) ⟨by decide, by decide⟩)

private theorem h9678 (s : Reads G) : Core.Red G.1 G.2 e7706 e7707 :=
  baseFull (.red_beta e1 e5252 e4522 e7707 (by exact plugCorrect [e4522] rfl e5252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9679 (s : Reads G) : Core.Red G.1 G.2 e7705 e7707 :=
  baseFull (.red_trans e7705 e7706 e7707 (h9675 s) (h9678 s) ⟨by decide, by decide⟩)

private theorem h9685 (s : Reads G) : Core.Red G.1 G.2 e1126 e7711 :=
  baseFull (.red_delta 100 3 0 [Level.zero,Level.zero,Level.zero] e1125 e1120 e7711 rfl s.plain70 s.elim70 s.v70 s.c70 (by lv) ⟨by decide, by decide⟩)

private theorem h9686 (s : Reads G) : Core.Red G.1 G.2 e1127 e7712 :=
  baseFull (.red_app e1126 e7711 e1 (h9685 s) ⟨by decide, by decide⟩)

private theorem h9687 (s : Reads G) : Core.Red G.1 G.2 e1128 e7713 :=
  baseFull (.red_app e1127 e7712 e1 (h9686 s) ⟨by decide, by decide⟩)

private theorem h9688 (s : Reads G) : Core.Red G.1 G.2 e1129 e7714 :=
  baseFull (.red_app e1128 e7713 e1 (h9687 s) ⟨by decide, by decide⟩)

private theorem h9689 (s : Reads G) : Core.Red G.1 G.2 e1313 e7715 :=
  baseFull (.red_app e1129 e7714 e1312 (h9688 s) ⟨by decide, by decide⟩)

private theorem h9690 (s : Reads G) : Core.Red G.1 G.2 e7414 e7716 :=
  baseFull (.red_app e1313 e7715 e4352 (h9689 s) ⟨by decide, by decide⟩)

private theorem h9691 (s : Reads G) : Core.Red G.1 G.2 e7415 e7717 :=
  baseFull (.red_app e7414 e7716 e1318 (h9690 s) ⟨by decide, by decide⟩)

private theorem h9696 (s : Reads G) : Core.Red G.1 G.2 e7712 e7720 :=
  baseFull (.red_beta e0 e7710 e1 e7720 (by exact plugCorrect [e1] rfl e7710 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9697 (s : Reads G) : Core.Red G.1 G.2 e7713 e7721 :=
  baseFull (.red_app e7712 e7720 e1 (h9696 s) ⟨by decide, by decide⟩)

private theorem h9701 (s : Reads G) : Core.Red G.1 G.2 e7721 e7723 :=
  baseFull (.red_beta e0 e7719 e1 e7723 (by exact plugCorrect [e1] rfl e7719 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9702 (s : Reads G) : Core.Red G.1 G.2 e7713 e7723 :=
  baseFull (.red_trans e7713 e7721 e7723 (h9697 s) (h9701 s) ⟨by decide, by decide⟩)

private theorem h9703 (s : Reads G) : Core.Red G.1 G.2 e7714 e7724 :=
  baseFull (.red_app e7713 e7723 e1 (h9702 s) ⟨by decide, by decide⟩)

private theorem h9706 (s : Reads G) : Core.Red G.1 G.2 e7724 e7725 :=
  baseFull (.red_beta e7652 e7722 e1 e7725 (by exact plugCorrect [e1] rfl e7722 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9707 (s : Reads G) : Core.Red G.1 G.2 e7714 e7725 :=
  baseFull (.red_trans e7714 e7724 e7725 (h9703 s) (h9706 s) ⟨by decide, by decide⟩)

private theorem h9708 (s : Reads G) : Core.Red G.1 G.2 e7715 e7726 :=
  baseFull (.red_app e7714 e7725 e1312 (h9707 s) ⟨by decide, by decide⟩)

private theorem h9712 (s : Reads G) : Core.Red G.1 G.2 e7726 e7727 :=
  baseFull (.red_beta e7675 e1121 e1312 e7727 (by exact plugCorrect [e1312] rfl e1121 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9713 (s : Reads G) : Core.Red G.1 G.2 e7715 e7727 :=
  baseFull (.red_trans e7715 e7726 e7727 (h9708 s) (h9712 s) ⟨by decide, by decide⟩)

private theorem h9714 (s : Reads G) : Core.Red G.1 G.2 e7716 e7728 :=
  baseFull (.red_app e7715 e7727 e4352 (h9713 s) ⟨by decide, by decide⟩)

private theorem h9715 (s : Reads G) : Core.Red G.1 G.2 e7717 e7729 :=
  baseFull (.red_app e7716 e7728 e1318 (h9714 s) ⟨by decide, by decide⟩)

private theorem h9731 (s : Reads G) : Core.Red G.1 G.2 e1168 e7743 :=
  baseFull (.red_delta 101 1 0 [Level.zero] e1167 e1137 e7743 rfl s.plain73 s.elim73 s.v73 s.c73 (by lv) ⟨by decide, by decide⟩)

private theorem h9732 (s : Reads G) : Core.Red G.1 G.2 e1169 e7744 :=
  baseFull (.red_app e1168 e7743 e1 (h9731 s) ⟨by decide, by decide⟩)

private theorem h9733 (s : Reads G) : Core.Red G.1 G.2 e1312 e7745 :=
  baseFull (.red_app e1169 e7744 e1311 (h9732 s) ⟨by decide, by decide⟩)

private theorem h9750 (s : Reads G) : Core.Red G.1 G.2 e7744 e7756 :=
  baseFull (.red_beta e0 e7742 e1 e7756 (by exact plugCorrect [e1] rfl e7742 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9751 (s : Reads G) : Core.Red G.1 G.2 e7745 e7757 :=
  baseFull (.red_app e7744 e7756 e1311 (h9750 s) ⟨by decide, by decide⟩)

private theorem h9766 (s : Reads G) : Core.Red G.1 G.2 e7757 e7763 :=
  baseFull (.red_beta e1171 e7755 e1311 e7763 (by exact plugCorrect [e1311] rfl e7755 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9767 (s : Reads G) : Core.Red G.1 G.2 e7745 e7763 :=
  baseFull (.red_trans e7745 e7757 e7763 (h9751 s) (h9766 s) ⟨by decide, by decide⟩)

private theorem h9768 (s : Reads G) : Core.Red G.1 G.2 e1312 e7763 :=
  baseFull (.red_trans e1312 e7745 e7763 (h9733 s) (h9767 s) ⟨by decide, by decide⟩)

private theorem h9776 (s : Reads G) : Core.Red G.1 G.2 e7727 e7762 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 97 0 e1312 e7763 e7762 (.inr (h9768 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨98,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e7762],s.hadd.fields,by decide,s.hadd.parent,IotaWitness.spine 98 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e7762],getOfLookup rfl,⟨rfl,⟨0,s.hadd.data⟩,rfl,s.hadd.universes.symm⟩⟩

private theorem h9777 (s : Reads G) : Core.Red G.1 G.2 e7728 e7764 :=
  baseFull (.red_app e7727 e7762 e4352 (h9776 s) ⟨by decide, by decide⟩)

private theorem h9782 (s : Reads G) : Core.Red G.1 G.2 e7764 e7767 :=
  baseFull (.red_beta e1 e7761 e4352 e7767 (by exact plugCorrect [e4352] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9783 (s : Reads G) : Core.Red G.1 G.2 e7728 e7767 :=
  baseFull (.red_trans e7728 e7764 e7767 (h9777 s) (h9782 s) ⟨by decide, by decide⟩)

private theorem h9784 (s : Reads G) : Core.Red G.1 G.2 e7729 e7768 :=
  baseFull (.red_app e7728 e7767 e1318 (h9783 s) ⟨by decide, by decide⟩)

private theorem h9789 (s : Reads G) : Core.Red G.1 G.2 e7768 e7769 :=
  baseFull (.red_beta e1 e7766 e1318 e7769 (by exact plugCorrect [e1318] rfl e7766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9790 (s : Reads G) : Core.Red G.1 G.2 e7729 e7769 :=
  baseFull (.red_trans e7729 e7768 e7769 (h9784 s) (h9789 s) ⟨by decide, by decide⟩)

private theorem h9794 (s : Reads G) : Core.Red G.1 G.2 e7734 e7771 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e1157 e1154 e7771 rfl s.plain76 s.elim76 s.v76 s.c76 (by lv) ⟨by decide, by decide⟩)

private theorem h9795 (s : Reads G) : Core.Red G.1 G.2 e7749 e7772 :=
  baseFull (.red_app e7734 e7771 e1 (h9794 s) ⟨by decide, by decide⟩)

private theorem h9796 (s : Reads G) : Core.Red G.1 G.2 e7758 e7773 :=
  baseFull (.red_app e7749 e7772 e1311 (h9795 s) ⟨by decide, by decide⟩)

private theorem h9797 (s : Reads G) : Core.Red G.1 G.2 e7765 e7774 :=
  baseFull (.red_app e7758 e7773 e4352 (h9796 s) ⟨by decide, by decide⟩)

private theorem h9798 (s : Reads G) : Core.Red G.1 G.2 e7769 e7775 :=
  baseFull (.red_app e7765 e7774 e1318 (h9797 s) ⟨by decide, by decide⟩)

private theorem h9801 (s : Reads G) : Core.Red G.1 G.2 e7772 e7776 :=
  baseFull (.red_beta e0 e7770 e1 e7776 (by exact plugCorrect [e1] rfl e7770 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9802 (s : Reads G) : Core.Red G.1 G.2 e7773 e7777 :=
  baseFull (.red_app e7772 e7776 e1311 (h9801 s) ⟨by decide, by decide⟩)

private theorem h9805 (s : Reads G) : Core.Red G.1 G.2 e7777 e7778 :=
  baseFull (.red_beta e1171 e1155 e1311 e7778 (by exact plugCorrect [e1311] rfl e1155 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9806 (s : Reads G) : Core.Red G.1 G.2 e7773 e7778 :=
  baseFull (.red_trans e7773 e7777 e7778 (h9802 s) (h9805 s) ⟨by decide, by decide⟩)

private theorem h9807 (s : Reads G) : Core.Red G.1 G.2 e7774 e7779 :=
  baseFull (.red_app e7773 e7778 e4352 (h9806 s) ⟨by decide, by decide⟩)

private theorem h9808 (s : Reads G) : Core.Red G.1 G.2 e7775 e7780 :=
  baseFull (.red_app e7774 e7779 e1318 (h9807 s) ⟨by decide, by decide⟩)

private theorem h9810 (s : Reads G) : Core.Red G.1 G.2 e1311 e1310 :=
  baseFull (.red_delta 96 0 0 [] e1310 e1171 e1310 rfl s.plain77 s.elim77 s.v77 s.c77 (by lv) ⟨by decide, by decide⟩)

private theorem h9816 (s : Reads G) : Core.Red G.1 G.2 e7778 e1309 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e1311 e1310 e1309 (.inr (h9810 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e1309],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e1309],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h9817 (s : Reads G) : Core.Red G.1 G.2 e7779 e7781 :=
  baseFull (.red_app e7778 e1309 e4352 (h9816 s) ⟨by decide, by decide⟩)

private theorem h9818 (s : Reads G) : Core.Red G.1 G.2 e7780 e7782 :=
  baseFull (.red_app e7779 e7781 e1318 (h9817 s) ⟨by decide, by decide⟩)

private theorem h9829 (s : Reads G) : Core.Red G.1 G.2 e7783 e7786 :=
  baseFull (.red_beta e1 e1307 e4352 e7786 (by exact plugCorrect [e4352] rfl e1307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9830 (s : Reads G) : Core.Red G.1 G.2 e7784 e7787 :=
  baseFull (.red_app e7783 e7786 e1318 (h9829 s) ⟨by decide, by decide⟩)

private theorem h9837 (s : Reads G) : Core.Red G.1 G.2 e7787 e7790 :=
  baseFull (.red_beta e1 e7785 e1318 e7790 (by exact plugCorrect [e1318] rfl e7785 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9838 (s : Reads G) : Core.Red G.1 G.2 e7784 e7790 :=
  baseFull (.red_trans e7784 e7787 e7790 (h9830 s) (h9837 s) ⟨by decide, by decide⟩)

private theorem h9855 (s : Reads G) : Core.Red G.1 G.2 e1244 e7802 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e1243 e1187 e7802 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h9856 (s : Reads G) : Core.Red G.1 G.2 e1246 e7803 :=
  baseFull (.red_app e1244 e7802 e1245 (h9855 s) ⟨by decide, by decide⟩)

private theorem h9857 (s : Reads G) : Core.Red G.1 G.2 e7788 e7804 :=
  baseFull (.red_app e1246 e7803 e1318 (h9856 s) ⟨by decide, by decide⟩)

private theorem h9858 (s : Reads G) : Core.Red G.1 G.2 e7789 e7805 :=
  baseFull (.red_app e7788 e7804 e1304 (h9857 s) ⟨by decide, by decide⟩)

private theorem h9859 (s : Reads G) : Core.Red G.1 G.2 e7790 e7806 :=
  baseFull (.red_app e7789 e7805 e4352 (h9858 s) ⟨by decide, by decide⟩)

private theorem h9881 (s : Reads G) : Core.Red G.1 G.2 e7803 e7815 :=
  baseFull (.red_beta e2359 e7801 e1245 e7815 (by exact plugCorrect [e1245] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9882 (s : Reads G) : Core.Red G.1 G.2 e7804 e7816 :=
  baseFull (.red_app e7803 e7815 e1318 (h9881 s) ⟨by decide, by decide⟩)

private theorem h9891 (s : Reads G) : Core.Red G.1 G.2 e7816 e7820 :=
  baseFull (.red_beta e1 e7814 e1318 e7820 (by exact plugCorrect [e1318] rfl e7814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9892 (s : Reads G) : Core.Red G.1 G.2 e7804 e7820 :=
  baseFull (.red_trans e7804 e7816 e7820 (h9882 s) (h9891 s) ⟨by decide, by decide⟩)

private theorem h9893 (s : Reads G) : Core.Red G.1 G.2 e7805 e7821 :=
  baseFull (.red_app e7804 e7820 e1304 (h9892 s) ⟨by decide, by decide⟩)

private theorem h9899 (s : Reads G) : Core.Red G.1 G.2 e7821 e7823 :=
  baseFull (.red_beta e7809 e7819 e1304 e7823 (by exact plugCorrect [e1304] rfl e7819 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9900 (s : Reads G) : Core.Red G.1 G.2 e7805 e7823 :=
  baseFull (.red_trans e7805 e7821 e7823 (h9893 s) (h9899 s) ⟨by decide, by decide⟩)

private theorem h9901 (s : Reads G) : Core.Red G.1 G.2 e7806 e7824 :=
  baseFull (.red_app e7805 e7823 e4352 (h9900 s) ⟨by decide, by decide⟩)

private theorem h9945 (s : Reads G) : Core.Red G.1 G.2 e7795 e7855 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e1235 e1193 e7855 rfl s.plain81 s.elim81 s.v81 s.c81 (by lv) ⟨by decide, by decide⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e7810 e7856 :=
  baseFull (.red_app e7795 e7855 e1245 (h9945 s) ⟨by decide, by decide⟩)

private theorem h9947 (s : Reads G) : Core.Red G.1 G.2 e7817 e7857 :=
  baseFull (.red_app e7810 e7856 e1318 (h9946 s) ⟨by decide, by decide⟩)

private theorem h9948 (s : Reads G) : Core.Red G.1 G.2 e7822 e7858 :=
  baseFull (.red_app e7817 e7857 e1304 (h9947 s) ⟨by decide, by decide⟩)

private theorem h9996 (s : Reads G) : Core.Red G.1 G.2 e7856 e7883 :=
  baseFull (.red_beta e2359 e7854 e1245 e7883 (by exact plugCorrect [e1245] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9997 (s : Reads G) : Core.Red G.1 G.2 e7857 e7884 :=
  baseFull (.red_app e7856 e7883 e1318 (h9996 s) ⟨by decide, by decide⟩)

private theorem h10001 (s : Reads G) : Core.Red G.1 G.2 e7884 e7886 :=
  baseFull (.red_beta e1 e7882 e1318 e7886 (by exact plugCorrect [e1318] rfl e7882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10002 (s : Reads G) : Core.Red G.1 G.2 e7857 e7886 :=
  baseFull (.red_trans e7857 e7884 e7886 (h9997 s) (h10001 s) ⟨by decide, by decide⟩)

private theorem h10003 (s : Reads G) : Core.Red G.1 G.2 e7858 e7887 :=
  baseFull (.red_app e7857 e7886 e1304 (h10002 s) ⟨by decide, by decide⟩)

private theorem h10028 (s : Reads G) : Core.Red G.1 G.2 e7887 e7900 :=
  baseFull (.red_beta e7809 e7885 e1304 e7900 (by exact plugCorrect [e1304] rfl e7885 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10029 (s : Reads G) : Core.Red G.1 G.2 e1316 e7901 :=
  baseFull (.red_app e55 e7289 e1315 (h8560 s) ⟨by decide, by decide⟩)

private theorem h10030 (s : Reads G) : Core.Red G.1 G.2 e1318 e7902 :=
  baseFull (.red_app e1316 e7901 e1317 (h10029 s) ⟨by decide, by decide⟩)

private theorem h10031 (s : Reads G) : Core.Red G.1 G.2 e7901 e7903 :=
  baseFull (.red_app e7289 e7293 e1315 (h8566 s) ⟨by decide, by decide⟩)

private theorem h10034 (s : Reads G) : Core.Red G.1 G.2 e7903 e7904 :=
  baseFull (.red_beta e1 e7292 e1315 e7904 (by exact plugCorrect [e1315] rfl e7292 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10035 (s : Reads G) : Core.Red G.1 G.2 e7901 e7904 :=
  baseFull (.red_trans e7901 e7903 e7904 (h10031 s) (h10034 s) ⟨by decide, by decide⟩)

private theorem h10036 (s : Reads G) : Core.Red G.1 G.2 e7902 e7905 :=
  baseFull (.red_app e7901 e7904 e1317 (h10035 s) ⟨by decide, by decide⟩)

private theorem h10040 (s : Reads G) : Core.Red G.1 G.2 e7905 e7906 :=
  baseFull (.red_beta e7684 e50 e1317 e7906 (by exact plugCorrect [e1317] rfl e50 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10041 (s : Reads G) : Core.Red G.1 G.2 e1317 e7907 :=
  baseFull (.red_app e72 e71 e1315 (h8579 s) ⟨by decide, by decide⟩)

private theorem h10045 (s : Reads G) : Core.Red G.1 G.2 e7907 e7909 :=
  baseFull (.red_beta e1 e70 e1315 e7909 (by exact plugCorrect [e1315] rfl e70 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10046 (s : Reads G) : Core.Red G.1 G.2 e1317 e7909 :=
  baseFull (.red_trans e1317 e7907 e7909 (h10041 s) (h10045 s) ⟨by decide, by decide⟩)

private theorem h10050 (s : Reads G) : Core.Red G.1 G.2 e7906 e1315 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e1317 e7909 e1315 (.inr (h10046 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e1315,e1315],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e1315,e1315],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h10051 (s : Reads G) : Core.Red G.1 G.2 e7905 e1315 :=
  baseFull (.red_trans e7905 e7906 e1315 (h10040 s) (h10050 s) ⟨by decide, by decide⟩)

private theorem h10052 (s : Reads G) : Core.Red G.1 G.2 e7902 e1315 :=
  baseFull (.red_trans e7902 e7905 e1315 (h10036 s) (h10051 s) ⟨by decide, by decide⟩)

private theorem h10053 (s : Reads G) : Core.Red G.1 G.2 e1318 e1315 :=
  baseFull (.red_trans e1318 e7902 e1315 (h10030 s) (h10052 s) ⟨by decide, by decide⟩)

private theorem h10056 (s : Reads G) : Core.Red G.1 G.2 e1315 e7910 :=
  NaturalLiteral.succLawOne s.literals

private theorem h10057 (s : Reads G) : Core.Red G.1 G.2 e1318 e7910 :=
  baseFull (.red_trans e1318 e1315 e7910 (h10053 s) (h10056 s) ⟨by decide, by decide⟩)

private theorem h10086 (s : Reads G) : Core.Red G.1 G.2 e7910 e1315 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e31 e56 e56 NaturalLiteral.boundedOne false (fun h => nomatch h) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h10087 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e7910 e1315 :=
  baseFull (.nat_safe_red e7910 e1315 (h10086 s) ⟨by decide, by decide⟩)

private theorem h10088 (s : Reads G) : Core.Red G.1 G.2 e7900 e7923 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e7862) (z := e7891) (s := e7898) (mj := e1318) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h10057 s)) (h10087 s)

private theorem h10116 (s : Reads G) : Core.Red G.1 G.2 e7920 e7935 :=
  baseFull (.red_beta e2359 e7918 e7862 e7935 (by exact plugCorrect [e7862] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10117 (s : Reads G) : Core.Red G.1 G.2 e7921 e7936 :=
  baseFull (.red_app e7920 e7935 e7891 (h10116 s) ⟨by decide, by decide⟩)

private theorem h10132 (s : Reads G) : Core.Red G.1 G.2 e7936 e7941 :=
  baseFull (.red_beta e7924 e7934 e7891 e7941 (by exact plugCorrect [e7891] rfl e7934 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10133 (s : Reads G) : Core.Red G.1 G.2 e7921 e7941 :=
  baseFull (.red_trans e7921 e7936 e7941 (h10117 s) (h10132 s) ⟨by decide, by decide⟩)

private theorem h10134 (s : Reads G) : Core.Red G.1 G.2 e7922 e7942 :=
  baseFull (.red_app e7921 e7941 e7898 (h10133 s) ⟨by decide, by decide⟩)

private theorem h10145 (s : Reads G) : Core.Red G.1 G.2 e7942 e7946 :=
  baseFull (.red_beta e7928 e7940 e7898 e7946 (by exact plugCorrect [e7898] rfl e7940 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10146 (s : Reads G) : Core.Red G.1 G.2 e7922 e7946 :=
  baseFull (.red_trans e7922 e7942 e7946 (h10134 s) (h10145 s) ⟨by decide, by decide⟩)

private theorem h10147 (s : Reads G) : Core.Red G.1 G.2 e7923 e7947 :=
  baseFull (.red_app e7922 e7946 e56 (h10146 s) ⟨by decide, by decide⟩)

private theorem h10153 (s : Reads G) : Core.Red G.1 G.2 e7947 e7950 :=
  baseFull (.red_beta e1 e7945 e56 e7950 (by exact plugCorrect [e56] rfl e7945 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10182 (s : Reads G) : Core.Red G.1 G.2 e7948 e7962 :=
  baseFull (.red_beta e1 e7897 e56 e7962 (by exact plugCorrect [e56] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10183 (s : Reads G) : Core.Red G.1 G.2 e7950 e7963 :=
  baseFull (.red_app e7948 e7962 e7949 (h10182 s) ⟨by decide, by decide⟩)

private theorem h10191 (s : Reads G) : Core.Red G.1 G.2 e7963 e7966 :=
  baseFull (.red_beta e7954 e7961 e7949 e7966 (by exact plugCorrect [e7949] rfl e7961 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10192 (s : Reads G) : Core.Red G.1 G.2 e7950 e7966 :=
  baseFull (.red_trans e7950 e7963 e7966 (h10183 s) (h10191 s) ⟨by decide, by decide⟩)

private theorem h10193 (s : Reads G) : Core.Red G.1 G.2 e7947 e7966 :=
  baseFull (.red_trans e7947 e7950 e7966 (h10153 s) (h10192 s) ⟨by decide, by decide⟩)

private theorem h10194 (s : Reads G) : Core.Red G.1 G.2 e7923 e7966 :=
  baseFull (.red_trans e7923 e7947 e7966 (h10147 s) (h10193 s) ⟨by decide, by decide⟩)

private theorem h10195 (s : Reads G) : Core.Red G.1 G.2 e7900 e7966 :=
  baseFull (.red_trans e7900 e7923 e7966 (h10088 s) (h10194 s) ⟨by decide, by decide⟩)

private theorem h10196 (s : Reads G) : Core.Red G.1 G.2 e7887 e7966 :=
  baseFull (.red_trans e7887 e7900 e7966 (h10028 s) (h10195 s) ⟨by decide, by decide⟩)

private theorem h10197 (s : Reads G) : Core.Red G.1 G.2 e7858 e7966 :=
  baseFull (.red_trans e7858 e7887 e7966 (h10003 s) (h10196 s) ⟨by decide, by decide⟩)

private theorem h10198 (s : Reads G) : Core.Red G.1 G.2 e7822 e7966 :=
  baseFull (.red_trans e7822 e7858 e7966 (h9948 s) (h10197 s) ⟨by decide, by decide⟩)

private theorem h10206 (s : Reads G) : Core.Red G.1 G.2 e7823 e7964 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e7822 e7966 e7964 (.inr (h10198 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e7955,e7954,e7964,e7949],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e7955,e7954,e7964,e7949],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h10207 (s : Reads G) : Core.Red G.1 G.2 e7824 e7967 :=
  baseFull (.red_app e7823 e7964 e4352 (h10206 s) ⟨by decide, by decide⟩)

private theorem h10209 (s : Reads G) : Core.Red G.1 G.2 e1304 e1303 :=
  baseFull (.red_delta 49 0 0 [] e1303 e1252 e1303 rfl s.plain84 s.elim84 s.v84 s.c84 (by lv) ⟨by decide, by decide⟩)

private theorem h10210 (s : Reads G) : Core.Red G.1 G.2 e7958 e7968 :=
  baseFull (.red_app e1304 e1303 e7910 (h10209 s) ⟨by decide, by decide⟩)

private theorem h10211 (s : Reads G) : Core.Red G.1 G.2 e7964 e7969 :=
  baseFull (.red_app e7958 e7968 e7949 (h10210 s) ⟨by decide, by decide⟩)

private theorem h10212 (s : Reads G) : Core.Red G.1 G.2 e7967 e7970 :=
  baseFull (.red_app e7964 e7969 e4352 (h10211 s) ⟨by decide, by decide⟩)

private theorem h10229 (s : Reads G) : Core.Red G.1 G.2 e7968 e7977 :=
  baseFull (.red_beta e1 e1302 e7910 e7977 (by exact plugCorrect [e7910] rfl e1302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10230 (s : Reads G) : Core.Red G.1 G.2 e7969 e7978 :=
  baseFull (.red_app e7968 e7977 e7949 (h10229 s) ⟨by decide, by decide⟩)

private theorem h10236 (s : Reads G) : Core.Red G.1 G.2 e7978 e7980 :=
  baseFull (.red_beta e7971 e7976 e7949 e7980 (by exact plugCorrect [e7949] rfl e7976 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10237 (s : Reads G) : Core.Red G.1 G.2 e7969 e7980 :=
  baseFull (.red_trans e7969 e7978 e7980 (h10230 s) (h10236 s) ⟨by decide, by decide⟩)

private theorem h10238 (s : Reads G) : Core.Red G.1 G.2 e7970 e7981 :=
  baseFull (.red_app e7969 e7980 e4352 (h10237 s) ⟨by decide, by decide⟩)

private theorem h10249 (s : Reads G) : Core.Red G.1 G.2 e7981 e7986 :=
  baseFull (.red_beta e1 e7979 e4352 e7986 (by exact plugCorrect [e4352] rfl e7979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10250 (s : Reads G) : Core.Red G.1 G.2 e7970 e7986 :=
  baseFull (.red_trans e7970 e7981 e7986 (h10238 s) (h10249 s) ⟨by decide, by decide⟩)

private theorem h10267 (s : Reads G) : Core.Red G.1 G.2 e1281 e7997 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e1280 e1263 e7997 rfl s.plain85 s.elim85 s.v85 s.c85 (by lv) ⟨by decide, by decide⟩)

private theorem h10268 (s : Reads G) : Core.Red G.1 G.2 e1285 e7998 :=
  baseFull (.red_app e1281 e7997 e1284 (h10267 s) ⟨by decide, by decide⟩)

private theorem h10269 (s : Reads G) : Core.Red G.1 G.2 e7982 e7999 :=
  baseFull (.red_app e1285 e7998 e4352 (h10268 s) ⟨by decide, by decide⟩)

private theorem h10270 (s : Reads G) : Core.Red G.1 G.2 e7983 e8000 :=
  baseFull (.red_app e7982 e7999 e7910 (h10269 s) ⟨by decide, by decide⟩)

private theorem h10271 (s : Reads G) : Core.Red G.1 G.2 e7984 e8001 :=
  baseFull (.red_app e7983 e8000 e1290 (h10270 s) ⟨by decide, by decide⟩)

private theorem h10272 (s : Reads G) : Core.Red G.1 G.2 e7985 e8002 :=
  baseFull (.red_app e7984 e8001 e1298 (h10271 s) ⟨by decide, by decide⟩)

private theorem h10273 (s : Reads G) : Core.Red G.1 G.2 e7986 e8003 :=
  baseFull (.red_app e7985 e8002 e7949 (h10272 s) ⟨by decide, by decide⟩)

private theorem h10310 (s : Reads G) : Core.Red G.1 G.2 e7998 e8021 :=
  baseFull (.red_beta e7987 e7996 e1284 e8021 (by exact plugCorrect [e1284] rfl e7996 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10311 (s : Reads G) : Core.Red G.1 G.2 e7999 e8022 :=
  baseFull (.red_app e7998 e8021 e4352 (h10310 s) ⟨by decide, by decide⟩)

private theorem h10332 (s : Reads G) : Core.Red G.1 G.2 e8022 e8035 :=
  baseFull (.red_beta e1 e8020 e4352 e8035 (by exact plugCorrect [e4352] rfl e8020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10333 (s : Reads G) : Core.Red G.1 G.2 e7999 e8035 :=
  baseFull (.red_trans e7999 e8022 e8035 (h10311 s) (h10332 s) ⟨by decide, by decide⟩)

private theorem h10334 (s : Reads G) : Core.Red G.1 G.2 e8000 e8036 :=
  baseFull (.red_app e7999 e8035 e7910 (h10333 s) ⟨by decide, by decide⟩)

private theorem h10345 (s : Reads G) : Core.Red G.1 G.2 e8036 e8041 :=
  baseFull (.red_beta e1 e8034 e7910 e8041 (by exact plugCorrect [e7910] rfl e8034 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10346 (s : Reads G) : Core.Red G.1 G.2 e8000 e8041 :=
  baseFull (.red_trans e8000 e8036 e8041 (h10334 s) (h10345 s) ⟨by decide, by decide⟩)

private theorem h10347 (s : Reads G) : Core.Red G.1 G.2 e8001 e8042 :=
  baseFull (.red_app e8000 e8041 e1290 (h10346 s) ⟨by decide, by decide⟩)

private theorem h10358 (s : Reads G) : Core.Red G.1 G.2 e8042 e8046 :=
  baseFull (.red_beta e8006 e8040 e1290 e8046 (by exact plugCorrect [e1290] rfl e8040 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10359 (s : Reads G) : Core.Red G.1 G.2 e8001 e8046 :=
  baseFull (.red_trans e8001 e8042 e8046 (h10347 s) (h10358 s) ⟨by decide, by decide⟩)

private theorem h10360 (s : Reads G) : Core.Red G.1 G.2 e8002 e8047 :=
  baseFull (.red_app e8001 e8046 e1298 (h10359 s) ⟨by decide, by decide⟩)

private theorem h10371 (s : Reads G) : Core.Red G.1 G.2 e8047 e8051 :=
  baseFull (.red_beta e8010 e8045 e1298 e8051 (by exact plugCorrect [e1298] rfl e8045 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10372 (s : Reads G) : Core.Red G.1 G.2 e8002 e8051 :=
  baseFull (.red_trans e8002 e8047 e8051 (h10360 s) (h10371 s) ⟨by decide, by decide⟩)

private theorem h10373 (s : Reads G) : Core.Red G.1 G.2 e8003 e8052 :=
  baseFull (.red_app e8002 e8051 e7949 (h10372 s) ⟨by decide, by decide⟩)

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e7988 e8059 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e644 e625 e8059 rfl s.plain52 s.elim52 s.v52 s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h10385 (s : Reads G) : Core.Red G.1 G.2 e8026 e8060 :=
  baseFull (.red_app e7988 e8059 e8025 (h10384 s) ⟨by decide, by decide⟩)

private theorem h10386 (s : Reads G) : Core.Red G.1 G.2 e8037 e8061 :=
  baseFull (.red_app e8026 e8060 e7910 (h10385 s) ⟨by decide, by decide⟩)

private theorem h10387 (s : Reads G) : Core.Red G.1 G.2 e8044 e8062 :=
  baseFull (.red_app e8037 e8061 e8043 (h10386 s) ⟨by decide, by decide⟩)

private theorem h10388 (s : Reads G) : Core.Red G.1 G.2 e8051 e8063 :=
  baseFull (.red_app e8044 e8062 e8050 (h10387 s) ⟨by decide, by decide⟩)

private theorem h10389 (s : Reads G) : Core.Red G.1 G.2 e8052 e8064 :=
  baseFull (.red_app e8051 e8063 e7949 (h10388 s) ⟨by decide, by decide⟩)

private theorem h10417 (s : Reads G) : Core.Red G.1 G.2 e8060 e8077 :=
  baseFull (.red_beta e2359 e8058 e8025 e8077 (by exact plugCorrect [e8025] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10418 (s : Reads G) : Core.Red G.1 G.2 e8061 e8078 :=
  baseFull (.red_app e8060 e8077 e7910 (h10417 s) ⟨by decide, by decide⟩)

private theorem h10425 (s : Reads G) : Core.Red G.1 G.2 e8078 e8081 :=
  baseFull (.red_beta e1 e8076 e7910 e8081 (by exact plugCorrect [e7910] rfl e8076 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10426 (s : Reads G) : Core.Red G.1 G.2 e8061 e8081 :=
  baseFull (.red_trans e8061 e8078 e8081 (h10418 s) (h10425 s) ⟨by decide, by decide⟩)

private theorem h10427 (s : Reads G) : Core.Red G.1 G.2 e8062 e8082 :=
  baseFull (.red_app e8061 e8081 e8043 (h10426 s) ⟨by decide, by decide⟩)

private theorem h10438 (s : Reads G) : Core.Red G.1 G.2 e8082 e8086 :=
  baseFull (.red_beta e8065 e8080 e8043 e8086 (by exact plugCorrect [e8043] rfl e8080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10439 (s : Reads G) : Core.Red G.1 G.2 e8062 e8086 :=
  baseFull (.red_trans e8062 e8082 e8086 (h10427 s) (h10438 s) ⟨by decide, by decide⟩)

private theorem h10440 (s : Reads G) : Core.Red G.1 G.2 e8063 e8087 :=
  baseFull (.red_app e8062 e8086 e8050 (h10439 s) ⟨by decide, by decide⟩)

private theorem h10453 (s : Reads G) : Core.Red G.1 G.2 e8087 e8092 :=
  baseFull (.red_beta e8067 e8085 e8050 e8092 (by exact plugCorrect [e8050] rfl e8085 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10466 (s : Reads G) : Core.Red G.1 G.2 e8092 e8096 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e8025) (z := e8043) (s := e8090) (mj := e7910) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h10087 s)

private theorem h10487 (s : Reads G) : Core.Red G.1 G.2 e8093 e8106 :=
  baseFull (.red_beta e2359 e7918 e8025 e8106 (by exact plugCorrect [e8025] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10488 (s : Reads G) : Core.Red G.1 G.2 e8094 e8107 :=
  baseFull (.red_app e8093 e8106 e8043 (h10487 s) ⟨by decide, by decide⟩)

private theorem h10502 (s : Reads G) : Core.Red G.1 G.2 e8107 e8112 :=
  baseFull (.red_beta e8065 e8105 e8043 e8112 (by exact plugCorrect [e8043] rfl e8105 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10503 (s : Reads G) : Core.Red G.1 G.2 e8094 e8112 :=
  baseFull (.red_trans e8094 e8107 e8112 (h10488 s) (h10502 s) ⟨by decide, by decide⟩)

private theorem h10504 (s : Reads G) : Core.Red G.1 G.2 e8095 e8113 :=
  baseFull (.red_app e8094 e8112 e8090 (h10503 s) ⟨by decide, by decide⟩)

private theorem h10515 (s : Reads G) : Core.Red G.1 G.2 e8113 e8117 :=
  baseFull (.red_beta e8099 e8111 e8090 e8117 (by exact plugCorrect [e8090] rfl e8111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10516 (s : Reads G) : Core.Red G.1 G.2 e8095 e8117 :=
  baseFull (.red_trans e8095 e8113 e8117 (h10504 s) (h10515 s) ⟨by decide, by decide⟩)

private theorem h10517 (s : Reads G) : Core.Red G.1 G.2 e8096 e8118 :=
  baseFull (.red_app e8095 e8117 e56 (h10516 s) ⟨by decide, by decide⟩)

private theorem h10523 (s : Reads G) : Core.Red G.1 G.2 e8118 e8121 :=
  baseFull (.red_beta e1 e8116 e56 e8121 (by exact plugCorrect [e56] rfl e8116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10529 (s : Reads G) : Core.Red G.1 G.2 e8119 e8124 :=
  baseFull (.red_beta e1 e8089 e56 e8124 (by exact plugCorrect [e56] rfl e8089 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10530 (s : Reads G) : Core.Red G.1 G.2 e8121 e8125 :=
  baseFull (.red_app e8119 e8124 e8120 (h10529 s) ⟨by decide, by decide⟩)

private theorem h10532 (s : Reads G) : Core.Red G.1 G.2 e8125 e8123 :=
  baseFull (.red_beta e8122 e8123 e8120 e8123 (by exact plugCorrect [e8120] rfl e8123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10535 (s : Reads G) : Core.Red G.1 G.2 e8123 e8126 :=
  baseFull (.red_beta e1 e8049 e56 e8126 (by exact plugCorrect [e56] rfl e8049 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10542 (s : Reads G) : Core.Red G.1 G.2 e8048 e8130 :=
  baseFull (.red_beta e1 e1297 e4352 e8130 (by exact plugCorrect [e4352] rfl e1297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10543 (s : Reads G) : Core.Red G.1 G.2 e8126 e8131 :=
  baseFull (.red_app e8048 e8130 e56 (h10542 s) ⟨by decide, by decide⟩)

private theorem h10549 (s : Reads G) : Core.Red G.1 G.2 e8131 e8132 :=
  baseFull (.red_beta e1 e8129 e56 e8132 (by exact plugCorrect [e56] rfl e8129 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10550 (s : Reads G) : Core.Red G.1 G.2 e8126 e8132 :=
  baseFull (.red_trans e8126 e8131 e8132 (h10543 s) (h10549 s) ⟨by decide, by decide⟩)

private theorem h10551 (s : Reads G) : Core.Red G.1 G.2 e8123 e8132 :=
  baseFull (.red_trans e8123 e8126 e8132 (h10535 s) (h10550 s) ⟨by decide, by decide⟩)

private theorem h10552 (s : Reads G) : Core.Red G.1 G.2 e8125 e8132 :=
  baseFull (.red_trans e8125 e8123 e8132 (h10532 s) (h10551 s) ⟨by decide, by decide⟩)

private theorem h10553 (s : Reads G) : Core.Red G.1 G.2 e8121 e8132 :=
  baseFull (.red_trans e8121 e8125 e8132 (h10530 s) (h10552 s) ⟨by decide, by decide⟩)

private theorem h10554 (s : Reads G) : Core.Red G.1 G.2 e8118 e8132 :=
  baseFull (.red_trans e8118 e8121 e8132 (h10523 s) (h10553 s) ⟨by decide, by decide⟩)

private theorem h10555 (s : Reads G) : Core.Red G.1 G.2 e8096 e8132 :=
  baseFull (.red_trans e8096 e8118 e8132 (h10517 s) (h10554 s) ⟨by decide, by decide⟩)

private theorem h10556 (s : Reads G) : Core.Red G.1 G.2 e8092 e8132 :=
  baseFull (.red_trans e8092 e8096 e8132 (h10466 s) (h10555 s) ⟨by decide, by decide⟩)

private theorem h10557 (s : Reads G) : Core.Red G.1 G.2 e8087 e8132 :=
  baseFull (.red_trans e8087 e8092 e8132 (h10453 s) (h10556 s) ⟨by decide, by decide⟩)

private theorem h10558 (s : Reads G) : Core.Red G.1 G.2 e8063 e8132 :=
  baseFull (.red_trans e8063 e8087 e8132 (h10440 s) (h10557 s) ⟨by decide, by decide⟩)

private theorem h10559 (s : Reads G) : Core.Red G.1 G.2 e8064 e8133 :=
  baseFull (.red_app e8063 e8132 e7949 (h10558 s) ⟨by decide, by decide⟩)

private theorem h10565 (s : Reads G) : Core.Red G.1 G.2 e8133 e8136 :=
  baseFull (.red_beta e7971 e8128 e7949 e8136 (by exact plugCorrect [e7949] rfl e8128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10566 (s : Reads G) : Core.Red G.1 G.2 e8064 e8136 :=
  baseFull (.red_trans e8064 e8133 e8136 (h10559 s) (h10565 s) ⟨by decide, by decide⟩)

private theorem h10577 (s : Reads G) : Core.Red G.1 G.2 e7949 e8143 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e7862) (z := e7891) (s := e7898) (mj := e56) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h8593 s))

private theorem h10581 (s : Reads G) : Core.Red G.1 G.2 e8141 e8145 :=
  baseFull (.red_beta e2359 e8138 e7862 e8145 (by exact plugCorrect [e7862] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10582 (s : Reads G) : Core.Red G.1 G.2 e8142 e8146 :=
  baseFull (.red_app e8141 e8145 e7891 (h10581 s) ⟨by decide, by decide⟩)

private theorem h10585 (s : Reads G) : Core.Red G.1 G.2 e8146 e8147 :=
  baseFull (.red_beta e7924 e8144 e7891 e8147 (by exact plugCorrect [e7891] rfl e8144 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10586 (s : Reads G) : Core.Red G.1 G.2 e8142 e8147 :=
  baseFull (.red_trans e8142 e8146 e8147 (h10582 s) (h10585 s) ⟨by decide, by decide⟩)

private theorem h10587 (s : Reads G) : Core.Red G.1 G.2 e8143 e8148 :=
  baseFull (.red_app e8142 e8147 e7898 (h10586 s) ⟨by decide, by decide⟩)

private theorem h10589 (s : Reads G) : Core.Red G.1 G.2 e8148 e7891 :=
  baseFull (.red_beta e7928 e7891 e7898 e7891 (by exact plugCorrect [e7898] rfl e7891 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10590 (s : Reads G) : Core.Red G.1 G.2 e8143 e7891 :=
  baseFull (.red_trans e8143 e8148 e7891 (h10587 s) (h10589 s) ⟨by decide, by decide⟩)

private theorem h10591 (s : Reads G) : Core.Red G.1 G.2 e7949 e7891 :=
  baseFull (.red_trans e7949 e8143 e7891 (h10577 s) (h10590 s) ⟨by decide, by decide⟩)

private theorem h10598 (s : Reads G) : Core.Red G.1 G.2 e8134 e7889 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e7949 e7891 e7889 (.inr (h10591 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e7864,e7486,e7889,e7836],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e7864,e7486,e7889,e7836],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h10599 (s : Reads G) : Core.Red G.1 G.2 e8135 e8149 :=
  baseFull (.red_app e8134 e7889 e4352 (h10598 s) ⟨by decide, by decide⟩)

private theorem h10600 (s : Reads G) : Core.Red G.1 G.2 e7888 e8150 :=
  baseFull (.red_app e1304 e1303 e612 (h10209 s) ⟨by decide, by decide⟩)

private theorem h10601 (s : Reads G) : Core.Red G.1 G.2 e7889 e8151 :=
  baseFull (.red_app e7888 e8150 e7836 (h10600 s) ⟨by decide, by decide⟩)

private theorem h10602 (s : Reads G) : Core.Red G.1 G.2 e8149 e8152 :=
  baseFull (.red_app e7889 e8151 e4352 (h10601 s) ⟨by decide, by decide⟩)

private theorem h10616 (s : Reads G) : Core.Red G.1 G.2 e8150 e8158 :=
  baseFull (.red_beta e1 e1302 e612 e8158 (by exact plugCorrect [e612] rfl e1302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10617 (s : Reads G) : Core.Red G.1 G.2 e8151 e8159 :=
  baseFull (.red_app e8150 e8158 e7836 (h10616 s) ⟨by decide, by decide⟩)

private theorem h10624 (s : Reads G) : Core.Red G.1 G.2 e8159 e8161 :=
  baseFull (.red_beta e1288 e8157 e7836 e8161 (by exact plugCorrect [e7836] rfl e8157 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10625 (s : Reads G) : Core.Red G.1 G.2 e8151 e8161 :=
  baseFull (.red_trans e8151 e8159 e8161 (h10617 s) (h10624 s) ⟨by decide, by decide⟩)

private theorem h10626 (s : Reads G) : Core.Red G.1 G.2 e8152 e8162 :=
  baseFull (.red_app e8151 e8161 e4352 (h10625 s) ⟨by decide, by decide⟩)

private theorem h10632 (s : Reads G) : Core.Red G.1 G.2 e8162 e8166 :=
  baseFull (.red_beta e1 e8160 e4352 e8166 (by exact plugCorrect [e4352] rfl e8160 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10633 (s : Reads G) : Core.Red G.1 G.2 e8152 e8166 :=
  baseFull (.red_trans e8152 e8162 e8166 (h10626 s) (h10632 s) ⟨by decide, by decide⟩)

private theorem h10634 (s : Reads G) : Core.Red G.1 G.2 e8163 e8167 :=
  baseFull (.red_app e7982 e7999 e612 (h10269 s) ⟨by decide, by decide⟩)

private theorem h10635 (s : Reads G) : Core.Red G.1 G.2 e8164 e8168 :=
  baseFull (.red_app e8163 e8167 e1290 (h10634 s) ⟨by decide, by decide⟩)

private theorem h10636 (s : Reads G) : Core.Red G.1 G.2 e8165 e8169 :=
  baseFull (.red_app e8164 e8168 e1298 (h10635 s) ⟨by decide, by decide⟩)

private theorem h10637 (s : Reads G) : Core.Red G.1 G.2 e8166 e8170 :=
  baseFull (.red_app e8165 e8169 e7836 (h10636 s) ⟨by decide, by decide⟩)

private theorem h10638 (s : Reads G) : Core.Red G.1 G.2 e8167 e8171 :=
  baseFull (.red_app e7999 e8035 e612 (h10333 s) ⟨by decide, by decide⟩)

private theorem h10649 (s : Reads G) : Core.Red G.1 G.2 e8171 e8176 :=
  baseFull (.red_beta e1 e8034 e612 e8176 (by exact plugCorrect [e612] rfl e8034 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10650 (s : Reads G) : Core.Red G.1 G.2 e8167 e8176 :=
  baseFull (.red_trans e8167 e8171 e8176 (h10638 s) (h10649 s) ⟨by decide, by decide⟩)

private theorem h10651 (s : Reads G) : Core.Red G.1 G.2 e8168 e8177 :=
  baseFull (.red_app e8167 e8176 e1290 (h10650 s) ⟨by decide, by decide⟩)

private theorem h10656 (s : Reads G) : Core.Red G.1 G.2 e8177 e8180 :=
  baseFull (.red_beta e8006 e8175 e1290 e8180 (by exact plugCorrect [e1290] rfl e8175 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10657 (s : Reads G) : Core.Red G.1 G.2 e8168 e8180 :=
  baseFull (.red_trans e8168 e8177 e8180 (h10651 s) (h10656 s) ⟨by decide, by decide⟩)

private theorem h10658 (s : Reads G) : Core.Red G.1 G.2 e8169 e8181 :=
  baseFull (.red_app e8168 e8180 e1298 (h10657 s) ⟨by decide, by decide⟩)

private theorem h10661 (s : Reads G) : Core.Red G.1 G.2 e8181 e8182 :=
  baseFull (.red_beta e8010 e8179 e1298 e8182 (by exact plugCorrect [e1298] rfl e8179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10662 (s : Reads G) : Core.Red G.1 G.2 e8169 e8182 :=
  baseFull (.red_trans e8169 e8181 e8182 (h10658 s) (h10661 s) ⟨by decide, by decide⟩)

private theorem h10663 (s : Reads G) : Core.Red G.1 G.2 e8170 e8183 :=
  baseFull (.red_app e8169 e8182 e7836 (h10662 s) ⟨by decide, by decide⟩)

private theorem h10664 (s : Reads G) : Core.Red G.1 G.2 e8172 e8184 :=
  baseFull (.red_app e8026 e8060 e612 (h10385 s) ⟨by decide, by decide⟩)

private theorem h10665 (s : Reads G) : Core.Red G.1 G.2 e8178 e8185 :=
  baseFull (.red_app e8172 e8184 e8043 (h10664 s) ⟨by decide, by decide⟩)

private theorem h10666 (s : Reads G) : Core.Red G.1 G.2 e8182 e8186 :=
  baseFull (.red_app e8178 e8185 e8050 (h10665 s) ⟨by decide, by decide⟩)

private theorem h10667 (s : Reads G) : Core.Red G.1 G.2 e8183 e8187 :=
  baseFull (.red_app e8182 e8186 e7836 (h10666 s) ⟨by decide, by decide⟩)

private theorem h10668 (s : Reads G) : Core.Red G.1 G.2 e8184 e8188 :=
  baseFull (.red_app e8060 e8077 e612 (h10417 s) ⟨by decide, by decide⟩)

private theorem h10675 (s : Reads G) : Core.Red G.1 G.2 e8188 e8191 :=
  baseFull (.red_beta e1 e8076 e612 e8191 (by exact plugCorrect [e612] rfl e8076 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10676 (s : Reads G) : Core.Red G.1 G.2 e8184 e8191 :=
  baseFull (.red_trans e8184 e8188 e8191 (h10668 s) (h10675 s) ⟨by decide, by decide⟩)

private theorem h10677 (s : Reads G) : Core.Red G.1 G.2 e8185 e8192 :=
  baseFull (.red_app e8184 e8191 e8043 (h10676 s) ⟨by decide, by decide⟩)

private theorem h10681 (s : Reads G) : Core.Red G.1 G.2 e8192 e8194 :=
  baseFull (.red_beta e8065 e8190 e8043 e8194 (by exact plugCorrect [e8043] rfl e8190 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10682 (s : Reads G) : Core.Red G.1 G.2 e8185 e8194 :=
  baseFull (.red_trans e8185 e8192 e8194 (h10677 s) (h10681 s) ⟨by decide, by decide⟩)

private theorem h10683 (s : Reads G) : Core.Red G.1 G.2 e8186 e8195 :=
  baseFull (.red_app e8185 e8194 e8050 (h10682 s) ⟨by decide, by decide⟩)

private theorem h10686 (s : Reads G) : Core.Red G.1 G.2 e8195 e8196 :=
  baseFull (.red_beta e8067 e8193 e8050 e8196 (by exact plugCorrect [e8050] rfl e8193 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10693 (s : Reads G) : Core.Red G.1 G.2 e8196 e8199 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e8025) (z := e8043) (s := e8090) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h10697 (s : Reads G) : Core.Red G.1 G.2 e8197 e8201 :=
  baseFull (.red_beta e2359 e8138 e8025 e8201 (by exact plugCorrect [e8025] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10698 (s : Reads G) : Core.Red G.1 G.2 e8198 e8202 :=
  baseFull (.red_app e8197 e8201 e8043 (h10697 s) ⟨by decide, by decide⟩)

private theorem h10700 (s : Reads G) : Core.Red G.1 G.2 e8202 e8203 :=
  baseFull (.red_beta e8065 e8200 e8043 e8203 (by exact plugCorrect [e8043] rfl e8200 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10701 (s : Reads G) : Core.Red G.1 G.2 e8198 e8203 :=
  baseFull (.red_trans e8198 e8202 e8203 (h10698 s) (h10700 s) ⟨by decide, by decide⟩)

private theorem h10702 (s : Reads G) : Core.Red G.1 G.2 e8199 e8204 :=
  baseFull (.red_app e8198 e8203 e8090 (h10701 s) ⟨by decide, by decide⟩)

private theorem h10704 (s : Reads G) : Core.Red G.1 G.2 e8204 e8043 :=
  baseFull (.red_beta e8099 e8043 e8090 e8043 (by exact plugCorrect [e8090] rfl e8043 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10707 (s : Reads G) : Core.Red G.1 G.2 e8043 e8205 :=
  baseFull (.red_beta e1 e1289 e4352 e8205 (by exact plugCorrect [e4352] rfl e1289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10708 (s : Reads G) : Core.Red G.1 G.2 e8204 e8205 :=
  baseFull (.red_trans e8204 e8043 e8205 (h10704 s) (h10707 s) ⟨by decide, by decide⟩)

private theorem h10709 (s : Reads G) : Core.Red G.1 G.2 e8199 e8205 :=
  baseFull (.red_trans e8199 e8204 e8205 (h10702 s) (h10708 s) ⟨by decide, by decide⟩)

private theorem h10710 (s : Reads G) : Core.Red G.1 G.2 e8196 e8205 :=
  baseFull (.red_trans e8196 e8199 e8205 (h10693 s) (h10709 s) ⟨by decide, by decide⟩)

private theorem h10711 (s : Reads G) : Core.Red G.1 G.2 e8195 e8205 :=
  baseFull (.red_trans e8195 e8196 e8205 (h10686 s) (h10710 s) ⟨by decide, by decide⟩)

private theorem h10712 (s : Reads G) : Core.Red G.1 G.2 e8186 e8205 :=
  baseFull (.red_trans e8186 e8195 e8205 (h10683 s) (h10711 s) ⟨by decide, by decide⟩)

private theorem h10713 (s : Reads G) : Core.Red G.1 G.2 e8187 e8206 :=
  baseFull (.red_app e8186 e8205 e7836 (h10712 s) ⟨by decide, by decide⟩)

private theorem h10715 (s : Reads G) : Core.Red G.1 G.2 e8206 e4352 :=
  baseFull (.red_beta e1288 e4352 e7836 e4352 (by exact plugCorrect [e7836] rfl e4352 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10716 (s : Reads G) : Core.Red G.1 G.2 e8187 e4352 :=
  baseFull (.red_trans e8187 e8206 e4352 (h10713 s) (h10715 s) ⟨by decide, by decide⟩)

private theorem h10718 (s : Reads G) : Core.DefEq G.1 G.2 e8187 e4352 true :=
  baseFull (.defeq_red e8187 e4352 e4352 true true false (h10716 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4352 [] (Spine.spine_head e4352 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10719 (s : Reads G) : Core.DefEq G.1 G.2 e8183 e4352 true :=
  baseFull (.defeq_red e8183 e8187 e4352 true true true (h10667 s) (fun _ => h10718 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10720 (s : Reads G) : Core.DefEq G.1 G.2 e8170 e4352 true :=
  baseFull (.defeq_red e8170 e8183 e4352 true true true (h10663 s) (fun _ => h10719 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10721 (s : Reads G) : Core.DefEq G.1 G.2 e8166 e4352 true :=
  baseFull (.defeq_red e8166 e8170 e4352 true true true (h10637 s) (fun _ => h10720 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10722 (s : Reads G) : Core.DefEq G.1 G.2 e8152 e4352 true :=
  baseFull (.defeq_red e8152 e8166 e4352 true true true (h10633 s) (fun _ => h10721 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10723 (s : Reads G) : Core.DefEq G.1 G.2 e8149 e4352 true :=
  baseFull (.defeq_red e8149 e8152 e4352 true true true (h10602 s) (fun _ => h10722 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10724 (s : Reads G) : Core.DefEq G.1 G.2 e8135 e4352 true :=
  baseFull (.defeq_red e8135 e8149 e4352 true true true (h10599 s) (fun _ => h10723 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10725 (s : Reads G) : Core.DefEq G.1 G.2 e8136 e4353 true :=
  baseFull (.defeq_app_ev e32 e8135 e32 e4352 e8136 e4353 true true (fun h => (h rfl).elim) (fun _ => h10724 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class8, s.class79,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class8, s.class79,Expr.fvb]⟩, (by simp [primitiveClass,s.class7, s.class8, s.class79]), (by simp [primitiveClass,s.class7, s.class8, s.class79])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h10726 (s : Reads G) : Core.DefEq G.1 G.2 e8064 e4353 true :=
  baseFull (.defeq_red e8064 e8136 e4353 true true true (h10566 s) (fun _ => h10725 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10727 (s : Reads G) : Core.DefEq G.1 G.2 e8052 e4353 true :=
  baseFull (.defeq_red e8052 e8064 e4353 true true true (h10389 s) (fun _ => h10726 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10728 (s : Reads G) : Core.DefEq G.1 G.2 e8003 e4353 true :=
  baseFull (.defeq_red e8003 e8052 e4353 true true true (h10373 s) (fun _ => h10727 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10729 (s : Reads G) : Core.DefEq G.1 G.2 e7986 e4353 true :=
  baseFull (.defeq_red e7986 e8003 e4353 true true true (h10273 s) (fun _ => h10728 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10730 (s : Reads G) : Core.DefEq G.1 G.2 e7970 e4353 true :=
  baseFull (.defeq_red e7970 e7986 e4353 true true true (h10250 s) (fun _ => h10729 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10731 (s : Reads G) : Core.DefEq G.1 G.2 e7967 e4353 true :=
  baseFull (.defeq_red e7967 e7970 e4353 true true true (h10212 s) (fun _ => h10730 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10732 (s : Reads G) : Core.DefEq G.1 G.2 e7824 e4353 true :=
  baseFull (.defeq_red e7824 e7967 e4353 true true true (h10207 s) (fun _ => h10731 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10733 (s : Reads G) : Core.DefEq G.1 G.2 e7806 e4353 true :=
  baseFull (.defeq_red e7806 e7824 e4353 true true true (h9901 s) (fun _ => h10732 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10734 (s : Reads G) : Core.DefEq G.1 G.2 e7790 e4353 true :=
  baseFull (.defeq_red e7790 e7806 e4353 true true true (h9859 s) (fun _ => h10733 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10735 (s : Reads G) : Core.DefEq G.1 G.2 e7784 e4353 true :=
  baseFull (.defeq_red e7784 e7790 e4353 true true true (h9838 s) (fun _ => h10734 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10736 (s : Reads G) : Core.DefEq G.1 G.2 e7782 e4353 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e7782 e4353 e4353 e4353 [e4352,e1318] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h10735 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class8, s.class79,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class8, s.class79]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10737 (s : Reads G) : Core.DefEq G.1 G.2 e7780 e4353 false :=
  baseFull (.defeq_red e7780 e7782 e4353 false false true (h9818 s) (fun _ => h10736 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10738 (s : Reads G) : Core.DefEq G.1 G.2 e7775 e4353 false :=
  baseFull (.defeq_red e7775 e7780 e4353 false false true (h9808 s) (fun _ => h10737 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10739 (s : Reads G) : Core.DefEq G.1 G.2 e7769 e4353 false :=
  baseFull (.defeq_red e7769 e7775 e4353 false false true (h9798 s) (fun _ => h10738 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10740 (s : Reads G) : Core.DefEq G.1 G.2 e7729 e4353 false :=
  baseFull (.defeq_red e7729 e7769 e4353 false false true (h9790 s) (fun _ => h10739 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10741 (s : Reads G) : Core.DefEq G.1 G.2 e7717 e4353 false :=
  baseFull (.defeq_red e7717 e7729 e4353 false false true (h9715 s) (fun _ => h10740 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10742 (s : Reads G) : Core.DefEq G.1 G.2 e7415 e4353 false :=
  baseFull (.defeq_red e7415 e7717 e4353 false false true (h9691 s) (fun _ => h10741 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10743 (s : Reads G) : Core.DefEq G.1 G.2 e4353 e7415 false :=
  baseFull (.defeq_symm e4353 e7415 false false (h10742 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10747 (s : Reads G) : Core.DefEq G.1 G.2 e5248 e7703 false :=
  baseFull (.defeq_app e30 e4353 e30 e7415 false false (fun h => (h rfl).elim) (fun _ => h10743 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e7415]) s.elim7 s.plain7) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10752 (s : Reads G) : Core.DefEq G.1 G.2 e7707 e7704 false :=
  baseFull (.defeq_app e5248 e4522 e7703 e4522 false false (fun _ => h10747 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353,e4522]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e7415,e4522]) s.elim7 s.plain7) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10753 (s : Reads G) : Core.DefEq G.1 G.2 e7705 e7704 false :=
  baseFull (.defeq_red e7705 e7707 e7704 false false true (h9679 s) (fun _ => h10752 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10754 (s : Reads G) : Core.DefEq G.1 G.2 e7702 e7704 false :=
  baseFull (.defeq_red e7702 e7705 e7704 false false true (h9674 s) (fun _ => h10753 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10755 (s : Reads G) : Core.DefEq G.1 G.2 e7704 e7702 false :=
  baseFull (.defeq_symm e7704 e7702 false false (h10754 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10756 (s : Reads G) : Core.DefEq G.1 G.2 e7700 e7702 false :=
  baseFull (.defeq_red e7700 e7704 e7702 false false true (h9673 s) (fun _ => h10755 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10757 (s : Reads G) : Core.DefEq G.1 G.2 e7702 e7700 false :=
  baseFull (.defeq_symm e7702 e7700 false false (h10756 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10758 (s : Reads G) : Core.DefEq G.1 G.2 e7701 e7700 false :=
  baseFull (.defeq_red e7701 e7702 e7700 false false true (h9671 s) (fun _ => h10757 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10759 (s : Reads G) : Core.DefEq G.1 G.2 e7696 e7700 false :=
  baseFull (.defeq_red e7696 e7701 e7700 false false true (h9670 s) (fun _ => h10758 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10760 (s : Reads G) : Core.DefEq G.1 G.2 e7700 e7696 false :=
  baseFull (.defeq_symm e7700 e7696 false false (h10759 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10761 (s : Reads G) : Core.DefEq G.1 G.2 e7698 e7696 false :=
  baseFull (.defeq_red e7698 e7700 e7696 false false true (h9669 s) (fun _ => h10760 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10762 (s : Reads G) : Core.DefEq G.1 G.2 e7693 e7696 false :=
  baseFull (.defeq_red e7693 e7698 e7696 false false true (h9667 s) (fun _ => h10761 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10763 (s : Reads G) : Core.DefEq G.1 G.2 e7696 e7693 false :=
  baseFull (.defeq_symm e7696 e7693 false false (h10762 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10764 (s : Reads G) : Core.DefEq G.1 G.2 e6180 e7693 false :=
  baseFull (.defeq_red e6180 e7696 e7693 false false true (h9665 s) (fun _ => h10763 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10766 (s : Reads G) : Core.Check G.1 G.2 e7646 e7694 :=
  baseFull (.check_app_open e7448 e7645 e7695 e7693 e7694 e6180 e7694 (h9663 s) (.inl rfl) (h9664 s) (fun _ => h10764 s) trivial (by exact plugCorrect [e7645] rfl e7694 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10767 (s : Reads G) : Core.Red G.1 G.2 e7689 e8207 :=
  baseFull (.red_app e97 e4385 e7688 (h131 s) ⟨by decide, by decide⟩)

private theorem h10768 (s : Reads G) : Core.Red G.1 G.2 e7694 e8208 :=
  baseFull (.red_app e7689 e8207 e6099 (h10767 s) ⟨by decide, by decide⟩)

private theorem h10769 (s : Reads G) : Core.Red G.1 G.2 e7338 e8209 :=
  baseFull (.red_app e41 e4391 e4353 (h139 s) ⟨by decide, by decide⟩)

private theorem h10770 (s : Reads G) : Core.Red G.1 G.2 e7432 e8210 :=
  baseFull (.red_app e7338 e8209 e6099 (h10769 s) ⟨by decide, by decide⟩)

private theorem h10771 (s : Reads G) : Core.Red G.1 G.2 e8209 e8211 :=
  baseFull (.red_app e4391 e4396 e4353 (h150 s) ⟨by decide, by decide⟩)

private theorem h10772 (s : Reads G) : Core.Red G.1 G.2 e8210 e8212 :=
  baseFull (.red_app e8209 e8211 e6099 (h10771 s) ⟨by decide, by decide⟩)

private theorem h10773 (s : Reads G) : Core.Red G.1 G.2 e8207 e8213 :=
  baseFull (.red_app e4385 e4401 e7688 (h163 s) ⟨by decide, by decide⟩)

private theorem h10774 (s : Reads G) : Core.Red G.1 G.2 e8208 e8214 :=
  baseFull (.red_app e8207 e8213 e6099 (h10773 s) ⟨by decide, by decide⟩)

private theorem h10775 (s : Reads G) : Core.Red G.1 G.2 e8213 e8215 :=
  baseFull (.red_app e4401 e30 e7688 (h173 s) ⟨by decide, by decide⟩)

private theorem h10776 (s : Reads G) : Core.Red G.1 G.2 e8214 e8216 :=
  baseFull (.red_app e8213 e8215 e6099 (h10775 s) ⟨by decide, by decide⟩)

private theorem h10777 (s : Reads G) : Core.Red G.1 G.2 e8211 e8217 :=
  baseFull (.red_app e4396 e38 e4353 (h183 s) ⟨by decide, by decide⟩)

private theorem h10778 (s : Reads G) : Core.Red G.1 G.2 e8212 e8218 :=
  baseFull (.red_app e8211 e8217 e6099 (h10777 s) ⟨by decide, by decide⟩)

private theorem h10779 (s : Reads G) : Core.Red G.1 G.2 e8217 e8219 :=
  baseFull (.red_app e38 e37 e4353 (h187 s) ⟨by decide, by decide⟩)

private theorem h10780 (s : Reads G) : Core.Red G.1 G.2 e8218 e8220 :=
  baseFull (.red_app e8217 e8219 e6099 (h10779 s) ⟨by decide, by decide⟩)

private theorem h10787 (s : Reads G) : Core.Red G.1 G.2 e8219 e8224 :=
  baseFull (.red_beta e1 e36 e4353 e8224 (by exact plugCorrect [e4353] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10788 (s : Reads G) : Core.Red G.1 G.2 e8220 e8225 :=
  baseFull (.red_app e8219 e8224 e6099 (h10787 s) ⟨by decide, by decide⟩)

private theorem h10791 (s : Reads G) : Core.Red G.1 G.2 e8225 e8226 :=
  baseFull (.red_beta e1 e8223 e6099 e8226 (by exact plugCorrect [e6099] rfl e8223 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10792 (s : Reads G) : Core.Red G.1 G.2 e8220 e8226 :=
  baseFull (.red_trans e8220 e8225 e8226 (h10788 s) (h10791 s) ⟨by decide, by decide⟩)

private theorem h10793 (s : Reads G) : Core.DefEq G.1 G.2 e8221 e7688 false :=
  baseFull (.defeq_app_ev e32 e4353 e32 e7415 e8221 e7688 false false (fun h => (h rfl).elim) (fun _ => h10743 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class8, s.class79,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class8, s.class79,Expr.fvb]⟩, (by simp [primitiveClass,s.class7, s.class8, s.class79]), (by simp [primitiveClass,s.class7, s.class8, s.class79])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h10798 (s : Reads G) : Core.DefEq G.1 G.2 e8222 e8215 false :=
  baseFull (.defeq_app e30 e8221 e30 e7688 false false (fun h => (h rfl).elim) (fun _ => h10793 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e8221]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e7688]) s.elim7 s.plain7) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10803 (s : Reads G) : Core.DefEq G.1 G.2 e8226 e8216 false :=
  baseFull (.defeq_app e8222 e6099 e8215 e6099 false false (fun _ => h10798 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e8221,e6099]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e7688,e6099]) s.elim7 s.plain7) ⟨by decide,by decide,.inl rfl⟩)

private theorem h10804 (s : Reads G) : Core.DefEq G.1 G.2 e8220 e8216 false :=
  baseFull (.defeq_red e8220 e8226 e8216 false false true (h10792 s) (fun _ => h10803 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10805 (s : Reads G) : Core.DefEq G.1 G.2 e8218 e8216 false :=
  baseFull (.defeq_red e8218 e8220 e8216 false false true (h10780 s) (fun _ => h10804 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10806 (s : Reads G) : Core.DefEq G.1 G.2 e8212 e8216 false :=
  baseFull (.defeq_red e8212 e8218 e8216 false false true (h10778 s) (fun _ => h10805 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10807 (s : Reads G) : Core.DefEq G.1 G.2 e8216 e8212 false :=
  baseFull (.defeq_symm e8216 e8212 false false (h10806 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10808 (s : Reads G) : Core.DefEq G.1 G.2 e8214 e8212 false :=
  baseFull (.defeq_red e8214 e8216 e8212 false false true (h10776 s) (fun _ => h10807 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10809 (s : Reads G) : Core.DefEq G.1 G.2 e8208 e8212 false :=
  baseFull (.defeq_red e8208 e8214 e8212 false false true (h10774 s) (fun _ => h10808 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10810 (s : Reads G) : Core.DefEq G.1 G.2 e8212 e8208 false :=
  baseFull (.defeq_symm e8212 e8208 false false (h10809 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10811 (s : Reads G) : Core.DefEq G.1 G.2 e8210 e8208 false :=
  baseFull (.defeq_red e8210 e8212 e8208 false false true (h10772 s) (fun _ => h10810 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10812 (s : Reads G) : Core.DefEq G.1 G.2 e7432 e8208 false :=
  baseFull (.defeq_red e7432 e8210 e8208 false false true (h10770 s) (fun _ => h10811 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10813 (s : Reads G) : Core.DefEq G.1 G.2 e8208 e7432 false :=
  baseFull (.defeq_symm e8208 e7432 false false (h10812 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10814 (s : Reads G) : Core.DefEq G.1 G.2 e7694 e7432 false :=
  baseFull (.defeq_red e7694 e8208 e7432 false false true (h10768 s) (fun _ => h10813 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h10816 (s : Reads G) : Core.Check G.1 G.2 e7647 e7433 :=
  baseFull (.check_app_open e7447 e7646 e7650 e7432 e7433 e7694 e7433 (h9525 s) (.inl rfl) (h10766 s) (fun _ => h10814 s) trivial (by exact plugCorrect [e7646] rfl e7433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10818 (s : Reads G) : Core.Check G.1 G.2 e7451 e8227 :=
  baseFull (.check_lam e6180 e7450 e7647 e7433 e7433 e9 2 Level.zero (by decide) (by exact plugCorrect [e7645] rfl e7450 0 (by decide)) (h5340 s) (.inl rfl) (h10816 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10825 (s : Reads G) : Core.Red G.1 G.2 e8229 e7433 :=
  baseFull (.red_beta e6970 e7433 e8228 e7433 (by exact plugCorrect [e8228] rfl e7433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10826 (s : Reads G) : Core.DefEq G.1 G.2 e8229 e7433 true :=
  baseFull (.defeq_red e8229 e7433 e7433 true true false (h10825 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e7430,e7432]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10827 (s : Reads G) : Core.DefEq G.1 G.2 e7433 e8229 true :=
  baseFull (.defeq_symm e7433 e8229 true true (h10826 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10828 (s : Reads G) : Core.DefEq G.1 G.2 e8227 e7478 true :=
  baseFull (.defeq_pi e6180 e6180 e7433 e7477 e7433 e8229 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7645] rfl e7433 0 (by decide)) (by exact plugCorrect [e7645] rfl e7477 0 (by decide)) (fun _ => h10827 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10830 (s : Reads G) : Core.Check G.1 G.2 e7474 e7578 :=
  baseFull (.check_app e7473 e7451 e7579 e7478 e7578 e8227 e7578 (h9512 s) (.inl rfl) (h10818 s) (fun _ => h10828 s) (by exact plugCorrect [e7451] rfl e7578 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10831 (s : Reads G) : Core.Check G.1 G.2 e7467 e7578 :=
  baseFull (.check_let e5281 e7457 e7466 e7474 e7578 e9 e5281 Level.zero (by exact plugCorrect [e7457] rfl e7466 0 (by decide)) (h2867 s) (.inl rfl) (h9037 s) (fun h => (h rfl).elim) (h10830 s) ⟨by decide, by decide⟩)

private theorem h10840 (s : Reads G) : Core.Check G.1 G.2 e7459 e8233 :=
  baseFull (.check_lam e7333 e7458 e7467 e7578 e8232 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7460] rfl e7458 0 (by decide)) (h8754 s) (.inl rfl) (h10831 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10850 (s : Reads G) : Core.Check G.1 G.2 e7455 e8237 :=
  baseFull (.check_lam e7426 e7454 e7459 e8233 e8236 e9 2 Level.zero (by decide) (by exact plugCorrect [e7456] rfl e7454 0 (by decide)) (h9002 s) (.inl rfl) (h10840 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10879 (s : Reads G) : Core.Check G.1 G.2 e7425 e8247 :=
  baseFull (.check_lam e1 e7424 e7455 e8237 e8246 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e7424 0 (by decide)) (h1 s) (.inl rfl) (h10850 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10908 (s : Reads G) : Core.Check G.1 G.2 e1330 e8260 :=
  baseFull (.check_lam e1 e1329 e7425 e8247 e8259 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1329 0 (by decide)) (h1 s) (.inl rfl) (h10879 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h10956 (s : Reads G) : Core.Red G.1 G.2 e8265 e8269 :=
  baseFull (.red_app e7367 e7379 e6099 (h8864 s) ⟨by decide, by decide⟩)

private theorem h10970 (s : Reads G) : Core.Red G.1 G.2 e8269 e8271 :=
  baseFull (.red_beta e1 e7378 e6099 e8271 (by exact plugCorrect [e6099] rfl e7378 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10971 (s : Reads G) : Core.Red G.1 G.2 e8265 e8271 :=
  baseFull (.red_trans e8265 e8269 e8271 (h10956 s) (h10970 s) ⟨by decide, by decide⟩)

private theorem h10972 (s : Reads G) : Core.Red G.1 G.2 e8268 e8272 :=
  baseFull (.red_app e8265 e8271 e7456 (h10971 s) ⟨by decide, by decide⟩)

private theorem h10974 (s : Reads G) : Core.Red G.1 G.2 e8272 e8270 :=
  baseFull (.red_beta e7426 e8270 e7456 e8270 (by exact plugCorrect [e7456] rfl e8270 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10975 (s : Reads G) : Core.Red G.1 G.2 e8268 e8270 :=
  baseFull (.red_trans e8268 e8272 e8270 (h10972 s) (h10974 s) ⟨by decide, by decide⟩)

private theorem h10985 (s : Reads G) : Core.Red G.1 G.2 e7578 e7433 :=
  baseFull (.red_beta e6970 e7433 e7471 e7433 (by exact plugCorrect [e7471] rfl e7433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10986 (s : Reads G) : Core.DefEq G.1 G.2 e7578 e7433 true :=
  baseFull (.defeq_red e7578 e7433 e7433 true true false (h10985 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e7430,e7432]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10987 (s : Reads G) : Core.DefEq G.1 G.2 e7433 e7578 true :=
  baseFull (.defeq_symm e7433 e7578 true true (h10986 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10988 (s : Reads G) : Core.DefEq G.1 G.2 e8270 e8233 true :=
  baseFull (.defeq_pi e7333 e7333 e7433 e8232 e7433 e7578 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7460] rfl e7433 0 (by decide)) (by exact plugCorrect [e7460] rfl e8232 0 (by decide)) (fun _ => h10987 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10989 (s : Reads G) : Core.DefEq G.1 G.2 e8268 e8233 true :=
  baseFull (.defeq_red e8268 e8270 e8233 true true true (h10975 s) (fun _ => h10988 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10990 (s : Reads G) : Core.DefEq G.1 G.2 e8233 e8268 true :=
  baseFull (.defeq_symm e8233 e8268 true true (h10989 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h10991 (s : Reads G) : Core.DefEq G.1 G.2 e8237 e8267 true :=
  baseFull (.defeq_pi e7426 e7426 e8236 e8266 e8233 e8268 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7456] rfl e8236 0 (by decide)) (by exact plugCorrect [e7456] rfl e8266 0 (by decide)) (fun _ => h10990 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10992 (s : Reads G) : Core.DefEq G.1 G.2 e8247 e8264 true :=
  baseFull (.defeq_pi e1 e1 e8246 e8263 e8237 e8267 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e8246 0 (by decide)) (by exact plugCorrect [e4522] rfl e8263 0 (by decide)) (fun _ => h10991 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10993 (s : Reads G) : Core.DefEq G.1 G.2 e8260 e7188 true :=
  baseFull (.defeq_pi e1 e1 e8259 e7187 e8247 e8264 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e8259 0 (by decide)) (by exact plugCorrect [e4352] rfl e7187 0 (by decide)) (fun _ => h10992 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h10995 (s : Reads G) : Core.Check G.1 G.2 e7160 e7215 :=
  baseFull (.check_app e7159 e1330 e7216 e7188 e7215 e8260 e7215 (h8889 s) (.inl rfl) (h10908 s) (fun _ => h10993 s) (by exact plugCorrect [e1330] rfl e7215 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10996 (s : Reads G) : Core.Red G.1 G.2 e7199 e7166 :=
  baseFull (.red_beta e1 e979 e4352 e7166 (by exact plugCorrect [e4352] rfl e979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10997 (s : Reads G) : Core.Red G.1 G.2 e7208 e8273 :=
  baseFull (.red_app e7199 e7166 e6602 (h10996 s) ⟨by decide, by decide⟩)

private theorem h11008 (s : Reads G) : Core.Red G.1 G.2 e8273 e8279 :=
  baseFull (.red_beta e1 e7165 e6602 e8279 (by exact plugCorrect [e6602] rfl e7165 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11009 (s : Reads G) : Core.Red G.1 G.2 e7208 e8279 :=
  baseFull (.red_trans e7208 e8273 e8279 (h10997 s) (h11008 s) ⟨by decide, by decide⟩)

private theorem h11010 (s : Reads G) : Core.Red G.1 G.2 e7215 e8280 :=
  baseFull (.red_app e7208 e8279 e7155 (h11009 s) ⟨by decide, by decide⟩)

private theorem h11012 (s : Reads G) : Core.Red G.1 G.2 e8280 e8278 :=
  baseFull (.red_beta e7146 e8278 e7155 e8278 (by exact plugCorrect [e7155] rfl e8278 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11013 (s : Reads G) : Core.Red G.1 G.2 e7215 e8278 :=
  baseFull (.red_trans e7215 e8280 e8278 (h11010 s) (h11012 s) ⟨by decide, by decide⟩)

private theorem h11014 (s : Reads G) : Core.Check G.1 G.2 e7131 e7125 :=
  baseFull (.check_fvar 1 e7125 ⟨by decide, by decide⟩)

private theorem h11016 (s : Reads G) : Core.Check G.1 G.2 e7161 e8277 :=
  baseFull (.check_app e7160 e7131 e7215 e7125 e8277 e7125 e8277 (h10995 s) (.inr (h11013 s)) (h11014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7131] rfl e8277 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11018 (s : Reads G) : Core.Check G.1 G.2 e7154 e8281 :=
  baseFull (.check_lam e7146 e7153 e7161 e8277 e8277 e9 3 Level.zero (by decide) (by exact plugCorrect [e7155] rfl e7153 0 (by decide)) (h8250 s) (.inl rfl) (h11016 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11030 (s : Reads G) : Core.Check G.1 G.2 e7145 e7127 :=
  baseFull (.check_lam e1 e7144 e7154 e8281 e7126 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6602] rfl e7144 0 (by decide)) (h1 s) (.inl rfl) (h11018 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11032 (s : Reads G) : Core.Check G.1 G.2 e7142 e7128 :=
  baseFull (.check_lam e7125 e7141 e7145 e7127 e7127 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e7131] rfl e7141 0 (by decide)) (h8206 s) (.inl rfl) (h11030 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11045 (s : Reads G) : Core.Check G.1 G.2 e1336 e972 :=
  baseFull (.check_lam e1 e1335 e7142 e7128 e971 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1335 0 (by decide)) (h1 s) (.inl rfl) (h11032 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e972
def declValue : Expr := e1336
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "eq_or_lt_of_le") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h8209 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h11045 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 172 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "rec")
  | 100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HAdd") "hAdd")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 987 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_of_succ_le_succ")
  | 990 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_succ_le_zero")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 958 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ_le_succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 945 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_le")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 338 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inl")
  | 339 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "inr")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 1125 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "eq_or_lt_of_le") "match_1_1")
  | 1126 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "eq_or_lt_of_le") "match_1_3")
  | 978 => (ConLeche.Name.str .anonymous "absurd")
  | 96 => (ConLeche.Name.str .anonymous "instAddNat")
  | 101 => (ConLeche.Name.str .anonymous "instHAdd")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 397 => (ConLeche.Name.str .anonymous "rfl")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1127).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1127)) := by decide

end VLean.TermAdmission.StringRealNatEq_or_lt_of_le_f
