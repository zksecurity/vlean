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

namespace VLean.TermAdmission.StringRealNatModCoreGo_lt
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
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e116 : Expr := (Expr.pi e9 e0)
private abbrev e122 : Expr := (Expr.const 15 [])
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e124 : Expr := (Expr.pi e122 e123)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e125 : Expr := (Expr.pi e9 e119)
private abbrev e126 : Expr := (Expr.pi e122 e125)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e128 : Expr := (Expr.const 16 [])
private abbrev e129 : Expr := (Expr.app e127 e128)
private abbrev e130 : Expr := (Expr.app e129 e5)
private abbrev e131 : Expr := (Expr.pi e9 e130)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e133 : Expr := (Expr.const 17 [])
private abbrev e134 : Expr := (Expr.app e132 e133)
private abbrev e135 : Expr := (Expr.app e134 e5)
private abbrev e136 : Expr := (Expr.pi e9 e135)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e139 : Expr := (Expr.pi e136 e138)
private abbrev e140 : Expr := (Expr.pi e131 e139)
private abbrev e141 : Expr := (Expr.pi e9 e140)
private abbrev e142 : Expr := (Expr.pi e122 e141)
private abbrev e143 : Expr := (Expr.pi e126 e142)
private abbrev e144 : Expr := (Expr.pi e122 e119)
private abbrev e145 : Expr := (Expr.app e7 e128)
private abbrev e146 : Expr := (Expr.app e8 e133)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e148 : Expr := (Expr.pi e146 e147)
private abbrev e149 : Expr := (Expr.pi e145 e148)
private abbrev e150 : Expr := (Expr.pi e122 e149)
private abbrev e151 : Expr := (Expr.pi e144 e150)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e388 : Expr := (Expr.app e41 e5)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e389 : Expr := (Expr.app e388 e74)
private abbrev e390 : Expr := (Expr.app e193 e389)
private abbrev e391 : Expr := (Expr.pi e1 e390)
private abbrev e117 : Expr := (Expr.const 162 [])
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e399 : Expr := (Expr.app e117 e99)
private abbrev e400 : Expr := (Expr.pi e399 e9)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e401 : Expr := (Expr.app e252 e7)
private abbrev e402 : Expr := (Expr.app e117 e401)
private abbrev e255 : Expr := (Expr.app e97 e127)
private abbrev e403 : Expr := (Expr.app e255 e8)
private abbrev e209 : Expr := (Expr.const 163 [])
private abbrev e264 : Expr := (Expr.app e97 e132)
private abbrev e404 : Expr := (Expr.app e264 e127)
private abbrev e405 : Expr := (Expr.app e209 e404)
private abbrev e406 : Expr := (Expr.app e405 e133)
private abbrev e407 : Expr := (Expr.app e406 e5)
private abbrev e408 : Expr := (Expr.app e8 e407)
private abbrev e409 : Expr := (Expr.pi e403 e408)
private abbrev e410 : Expr := (Expr.app e193 e404)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e285 : Expr := (Expr.app e97 e169)
private abbrev e411 : Expr := (Expr.app e285 e132)
private abbrev e412 : Expr := (Expr.app e209 e411)
private abbrev e413 : Expr := (Expr.app e412 e128)
private abbrev e414 : Expr := (Expr.app e413 e5)
private abbrev e415 : Expr := (Expr.app e127 e414)
private abbrev e416 : Expr := (Expr.pi e410 e415)
private abbrev e417 : Expr := (Expr.pi e416 e147)
private abbrev e418 : Expr := (Expr.pi e409 e417)
private abbrev e419 : Expr := (Expr.pi e402 e418)
private abbrev e420 : Expr := (Expr.pi e400 e419)
private abbrev e421 : Expr := (Expr.pi e1 e420)
private abbrev e422 : Expr := (Expr.pi e1 e421)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e459 : Expr := (Expr.pi e5 e121)
private abbrev e460 : Expr := (Expr.pi e9 e459)
private abbrev e586 : Expr := (Expr.app e193 e8)
private abbrev e587 : Expr := (Expr.pi e586 e8)
private abbrev e588 : Expr := (Expr.pi e7 e587)
private abbrev e589 : Expr := (Expr.pi e119 e588)
private abbrev e590 : Expr := (Expr.pi e9 e589)
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e622 : Expr := (Expr.app e7 e612)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e623 : Expr := (Expr.pi e622 e617)
private abbrev e624 : Expr := (Expr.pi e1 e623)
private abbrev e625 : Expr := (Expr.pi e621 e624)
private abbrev e626 : Expr := (Expr.app e5 e612)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e627 : Expr := (Expr.app e127 e33)
private abbrev e628 : Expr := (Expr.pi e228 e627)
private abbrev e629 : Expr := (Expr.pi e1 e628)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e630 : Expr := (Expr.pi e1 e154)
private abbrev e631 : Expr := (Expr.pi e629 e630)
private abbrev e632 : Expr := (Expr.pi e626 e631)
private abbrev e633 : Expr := (Expr.pi e621 e632)
private abbrev e936 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.param 0)))
private abbrev e937 : Expr := (Expr.pi e1 e936)
private abbrev e938 : Expr := (Expr.pi e621 e937)
private abbrev e944 : Expr := (Expr.sort (Level.param 1))
private abbrev e945 : Expr := (Expr.sort (Level.max (Level.max (Level.succ Level.zero) (Level.param 0)) (Level.param 1)))
private abbrev e946 : Expr := (Expr.pi e944 e945)
private abbrev e947 : Expr := (Expr.pi e119 e946)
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
private abbrev e949 : Expr := (Expr.app e127 e7)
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
private abbrev e1201 : Expr := (Expr.const 7 [(Level.param 0),(Level.param 1)])
private abbrev e1202 : Expr := (Expr.app e1201 e127)
private abbrev e1203 : Expr := (Expr.app e1202 e8)
private abbrev e1204 : Expr := (Expr.pi e7 e1203)
private abbrev e1205 : Expr := (Expr.pi e7 e1204)
private abbrev e1206 : Expr := (Expr.pi e944 e1205)
private abbrev e1207 : Expr := (Expr.pi e119 e1206)
private abbrev e1211 : Expr := (Expr.const 4 [(Level.param 0)])
private abbrev e1248 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e1245 : Expr := (Expr.lam e1 e31)
private abbrev e1249 : Expr := (Expr.app e1248 e1245)
private abbrev e1250 : Expr := (Expr.app e1249 e5)
private abbrev e1251 : Expr := (Expr.pi e1250 e31)
private abbrev e1252 : Expr := (Expr.pi e1 e1251)
private abbrev e1253 : Expr := (Expr.pi e1 e621)
private abbrev e1254 : Expr := (Expr.app e154 e612)
private abbrev e1255 : Expr := (Expr.pi e1 e1254)
private abbrev e850 : Expr := (Expr.app e169 e7)
private abbrev e1256 : Expr := (Expr.app e850 e76)
private abbrev e1257 : Expr := (Expr.pi e1 e1256)
private abbrev e1258 : Expr := (Expr.pi e1 e1257)
private abbrev e1259 : Expr := (Expr.pi e1258 e138)
private abbrev e1260 : Expr := (Expr.pi e1255 e1259)
private abbrev e1261 : Expr := (Expr.pi e1 e1260)
private abbrev e1262 : Expr := (Expr.pi e1 e1261)
private abbrev e1263 : Expr := (Expr.pi e1253 e1262)
private abbrev e1465 : Expr := (Expr.app e193 e99)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e747 : Expr := (Expr.app e658 e8)
private abbrev e1466 : Expr := (Expr.pi e1465 e747)
private abbrev e1467 : Expr := (Expr.pi e1 e1466)
private abbrev e1468 : Expr := (Expr.pi e1 e1467)
private abbrev e194 : Expr := (Expr.app e193 e5)
private abbrev e1481 : Expr := (Expr.pi e194 e121)
private abbrev e1482 : Expr := (Expr.pi e9 e1481)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e741 : Expr := (Expr.app e388 e7)
private abbrev e1488 : Expr := (Expr.pi e741 e1)
private abbrev e1489 : Expr := (Expr.pi e1 e1488)
private abbrev e1490 : Expr := (Expr.pi e1 e1489)
private abbrev e1491 : Expr := (Expr.pi e330 e1490)
private abbrev e1492 : Expr := (Expr.pi e1 e1491)
private abbrev e1493 : Expr := (Expr.lam e1 e1489)
private abbrev e1496 : Expr := (Expr.app e1248 e1493)
private abbrev e1497 : Expr := (Expr.app e1496 e5)
private abbrev e1498 : Expr := (Expr.app e388 e8)
private abbrev e1499 : Expr := (Expr.pi e1498 e1)
private abbrev e1500 : Expr := (Expr.pi e1 e1499)
private abbrev e1501 : Expr := (Expr.pi e1497 e1500)
private abbrev e1502 : Expr := (Expr.pi e1 e1501)
private abbrev e1503 : Expr := (Expr.pi e330 e1502)
private abbrev e1504 : Expr := (Expr.pi e1 e1503)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e1505 : Expr := (Expr.pi e659 e119)
private abbrev e1506 : Expr := (Expr.pi e1 e1505)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e1348 : Expr := (Expr.app e668 e5)
private abbrev e676 : Expr := (Expr.app e41 e132)
private abbrev e1507 : Expr := (Expr.app e676 e76)
private abbrev e1217 : Expr := (Expr.app e132 e33)
private abbrev e1508 : Expr := (Expr.app e1217 e5)
private abbrev e1509 : Expr := (Expr.pi e1507 e1508)
private abbrev e1510 : Expr := (Expr.pi e1 e1509)
private abbrev e1511 : Expr := (Expr.app e147 e7)
private abbrev e1512 : Expr := (Expr.pi e1510 e1511)
private abbrev e1513 : Expr := (Expr.pi e1348 e1512)
private abbrev e1514 : Expr := (Expr.pi e1 e1513)
private abbrev e1515 : Expr := (Expr.pi e1506 e1514)
private abbrev e1516 : Expr := (Expr.pi e1 e1515)
private abbrev e118 : Expr := (Expr.app e117 e5)
private abbrev e1675 : Expr := (Expr.pi e7 e127)
private abbrev e1676 : Expr := (Expr.pi e586 e132)
private abbrev e1677 : Expr := (Expr.pi e1676 e132)
private abbrev e1678 : Expr := (Expr.pi e1675 e1677)
private abbrev e1679 : Expr := (Expr.pi e118 e1678)
private abbrev e1680 : Expr := (Expr.pi e9 e1679)
private abbrev e1681 : Expr := (Expr.pi e119 e1680)
private abbrev e1685 : Expr := (Expr.pi e118 e122)
private abbrev e1686 : Expr := (Expr.pi e9 e1685)
private abbrev e201 : Expr := (Expr.const 159 [])
private abbrev e1690 : Expr := (Expr.const 165 [])
private abbrev e1696 : Expr := (Expr.app e1690 e7)
private abbrev e1697 : Expr := (Expr.app e1696 e5)
private abbrev e1698 : Expr := (Expr.app e201 e1697)
private abbrev e1699 : Expr := (Expr.app e1698 e7)
private abbrev e1700 : Expr := (Expr.pi e118 e1699)
private abbrev e1701 : Expr := (Expr.pi e9 e1700)
private abbrev e1715 : Expr := (Expr.pi e1 e399)
private abbrev e1716 : Expr := (Expr.pi e1 e1715)
private abbrev e1812 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e1813 : Expr := (Expr.app e1812 e8)
private abbrev e1814 : Expr := (Expr.app e1813 e7)
private abbrev e1815 : Expr := (Expr.app e1814 e5)
private abbrev e1816 : Expr := (Expr.pi e1815 e1116)
private abbrev e1817 : Expr := (Expr.pi e1107 e1816)
private abbrev e1818 : Expr := (Expr.pi e1102 e1817)
private abbrev e1819 : Expr := (Expr.pi e2 e1818)
private abbrev e1824 : Expr := (Expr.const 102 [(Level.param 0)])
private abbrev e1825 : Expr := (Expr.app e1824 e5)
private abbrev e1826 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e1827 : Expr := (Expr.app e1826 e7)
private abbrev e1828 : Expr := (Expr.app e1827 e7)
private abbrev e1829 : Expr := (Expr.app e1828 e7)
private abbrev e1830 : Expr := (Expr.pi e1825 e1829)
private abbrev e1831 : Expr := (Expr.pi e2 e1830)
private abbrev e1834 : Expr := (Expr.const 102 [Level.zero])
private abbrev e1835 : Expr := (Expr.app e1834 e1)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e1842 : Expr := (Expr.app e252 e127)
private abbrev e1126 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e1127 : Expr := (Expr.app e1126 e1)
private abbrev e1128 : Expr := (Expr.app e1127 e1)
private abbrev e1129 : Expr := (Expr.app e1128 e1)
private abbrev e1168 : Expr := (Expr.const 101 [Level.zero])
private abbrev e1169 : Expr := (Expr.app e1168 e1)
private abbrev e1311 : Expr := (Expr.const 96 [])
private abbrev e1312 : Expr := (Expr.app e1169 e1311)
private abbrev e1313 : Expr := (Expr.app e1129 e1312)
private abbrev e1843 : Expr := (Expr.app e1313 e8)
private abbrev e1315 : Expr := (Expr.natLit 1)
private abbrev e1316 : Expr := (Expr.app e55 e1315)
private abbrev e1317 : Expr := (Expr.app e72 e1315)
private abbrev e1318 : Expr := (Expr.app e1316 e1317)
private abbrev e1844 : Expr := (Expr.app e1843 e1318)
private abbrev e1845 : Expr := (Expr.app e676 e1844)
private abbrev e1820 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e1821 : Expr := (Expr.app e1820 e1)
private abbrev e1822 : Expr := (Expr.app e1821 e1)
private abbrev e1823 : Expr := (Expr.app e1822 e1)
private abbrev e1832 : Expr := (Expr.const 111 [Level.zero])
private abbrev e1833 : Expr := (Expr.app e1832 e1)
private abbrev e1836 : Expr := (Expr.const 106 [])
private abbrev e1837 : Expr := (Expr.app e1833 e1836)
private abbrev e1838 : Expr := (Expr.app e1823 e1837)
private abbrev e1839 : Expr := (Expr.app e1838 e169)
private abbrev e1846 : Expr := (Expr.app e1839 e132)
private abbrev e1847 : Expr := (Expr.app e41 e1846)
private abbrev e1848 : Expr := (Expr.app e1847 e127)
private abbrev e1849 : Expr := (Expr.pi e1845 e1848)
private abbrev e1850 : Expr := (Expr.pi e1842 e1849)
private abbrev e1851 : Expr := (Expr.pi e333 e1850)
private abbrev e1852 : Expr := (Expr.pi e1 e1851)
private abbrev e1853 : Expr := (Expr.pi e1 e1852)
private abbrev e1854 : Expr := (Expr.pi e1 e1853)
private abbrev e14 : Expr := (Expr.proj 76 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 77 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e38 : Expr := (Expr.const 70 [])
private abbrev e39 : Expr := (Expr.app e27 e38)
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
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e95 : Expr := (Expr.app e94 e30)
private abbrev e184 : Expr := (Expr.const 158 [(Level.succ Level.zero)])
private abbrev e185 : Expr := (Expr.lam e9 e9)
private abbrev e186 : Expr := (Expr.lam e122 e185)
private abbrev e187 : Expr := (Expr.app e184 e186)
private abbrev e188 : Expr := (Expr.app e187 e7)
private abbrev e189 : Expr := (Expr.app e188 e5)
private abbrev e195 : Expr := (Expr.lam e9 e194)
private abbrev e196 : Expr := (Expr.app e189 e195)
private abbrev e197 : Expr := (Expr.lam e9 e5)
private abbrev e198 : Expr := (Expr.app e196 e197)
private abbrev e199 : Expr := (Expr.lam e9 e198)
private abbrev e200 : Expr := (Expr.lam e122 e199)
private abbrev e168 : Expr := (Expr.const 157 [(Level.param 0)])
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e171 : Expr := (Expr.app e170 e127)
private abbrev e172 : Expr := (Expr.lam e122 e171)
private abbrev e173 : Expr := (Expr.app e168 e172)
private abbrev e174 : Expr := (Expr.app e173 e127)
private abbrev e175 : Expr := (Expr.app e7 e8)
private abbrev e176 : Expr := (Expr.app e174 e175)
private abbrev e177 : Expr := (Expr.app e5 e8)
private abbrev e178 : Expr := (Expr.app e176 e177)
private abbrev e179 : Expr := (Expr.lam e136 e178)
private abbrev e180 : Expr := (Expr.lam e131 e179)
private abbrev e181 : Expr := (Expr.lam e9 e180)
private abbrev e182 : Expr := (Expr.lam e122 e181)
private abbrev e183 : Expr := (Expr.lam e126 e182)
private abbrev e159 : Expr := (Expr.const 18 [(Level.param 0)])
private abbrev e160 : Expr := (Expr.app e159 e127)
private abbrev e161 : Expr := (Expr.app e160 e7)
private abbrev e162 : Expr := (Expr.app e161 e5)
private abbrev e163 : Expr := (Expr.app e162 e8)
private abbrev e164 : Expr := (Expr.lam e146 e163)
private abbrev e165 : Expr := (Expr.lam e145 e164)
private abbrev e166 : Expr := (Expr.lam e122 e165)
private abbrev e167 : Expr := (Expr.lam e144 e166)
private abbrev e461 : Expr := (Expr.app e209 e7)
private abbrev e462 : Expr := (Expr.app e461 e133)
private abbrev e463 : Expr := (Expr.app e462 e5)
private abbrev e464 : Expr := (Expr.lam e5 e463)
private abbrev e465 : Expr := (Expr.lam e9 e464)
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
private abbrev e1212 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e1213 : Expr := (Expr.app e626 e1212)
private abbrev e1214 : Expr := (Expr.app e1210 e1213)
private abbrev e1215 : Expr := (Expr.app e1214 e1212)
private abbrev e1216 : Expr := (Expr.app e1200 e1215)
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
private abbrev e1483 : Expr := (Expr.app e461 e128)
private abbrev e1484 : Expr := (Expr.app e1483 e5)
private abbrev e1485 : Expr := (Expr.lam e194 e1484)
private abbrev e1486 : Expr := (Expr.lam e9 e1485)
private abbrev e1494 : Expr := (Expr.app e1244 e1493)
private abbrev e1495 : Expr := (Expr.app e1494 e8)
private abbrev e1879 : Expr := (Expr.const 134 [])
private abbrev e1880 : Expr := (Expr.app e1879 e132)
private abbrev e1881 : Expr := (Expr.app e1880 e127)
private abbrev e1882 : Expr := (Expr.app e1495 e1881)
private abbrev e1883 : Expr := (Expr.app e1882 e7)
private abbrev e1884 : Expr := (Expr.app e1883 e5)
private abbrev e1885 : Expr := (Expr.lam e741 e1884)
private abbrev e1886 : Expr := (Expr.lam e1 e1885)
private abbrev e1887 : Expr := (Expr.lam e1 e1886)
private abbrev e1888 : Expr := (Expr.lam e330 e1887)
private abbrev e1889 : Expr := (Expr.lam e1 e1888)
private abbrev e1664 : Expr := (Expr.const 184 [(Level.succ Level.zero)])
private abbrev e1665 : Expr := (Expr.app e1664 e7)
private abbrev e1666 : Expr := (Expr.app e1496 e7)
private abbrev e1667 : Expr := (Expr.pi e1666 e1)
private abbrev e1668 : Expr := (Expr.lam e1348 e1667)
private abbrev e1669 : Expr := (Expr.lam e1 e1668)
private abbrev e1670 : Expr := (Expr.app e1665 e1669)
private abbrev e1671 : Expr := (Expr.app e1670 e127)
private abbrev e1672 : Expr := (Expr.app e1671 e5)
private abbrev e1673 : Expr := (Expr.app e668 e76)
private abbrev e1674 : Expr := (Expr.app e1496 e33)
private abbrev e1711 : Expr := (Expr.const 166 [(Level.succ Level.zero)])
private abbrev e1712 : Expr := (Expr.app e1711 e1)
private abbrev e293 : Expr := (Expr.bvar 8)
private abbrev e297 : Expr := (Expr.app e97 e293)
private abbrev e1713 : Expr := (Expr.app e297 e132)
private abbrev e1714 : Expr := (Expr.app e1712 e1713)
private abbrev e1808 : Expr := (Expr.const 177 [])
private abbrev e1809 : Expr := (Expr.app e1808 e293)
private abbrev e1810 : Expr := (Expr.app e1809 e132)
private abbrev e1811 : Expr := (Expr.app e1714 e1810)
private abbrev e1056 : Expr := (Expr.proj 7 0 e7)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e1840 : Expr := (Expr.app e1839 e298)
private abbrev e1841 : Expr := (Expr.app e1056 e1840)
private abbrev e1855 : Expr := (Expr.const 189 [])
private abbrev e1856 : Expr := (Expr.app e1855 e169)
private abbrev e1857 : Expr := (Expr.app e1856 e298)
private abbrev e1858 : Expr := (Expr.app e1857 e127)
private abbrev e1859 : Expr := (Expr.app e1858 e293)
private abbrev e1860 : Expr := (Expr.app e1859 e5)
private abbrev e1861 : Expr := (Expr.app e1860 e8)
private abbrev e1862 : Expr := (Expr.app e1841 e1861)
private abbrev e1863 : Expr := (Expr.lam e1713 e1862)
private abbrev e1864 : Expr := (Expr.app e1811 e1863)
private abbrev e1865 : Expr := (Expr.app e193 e1713)
private abbrev e1866 : Expr := (Expr.lam e1865 e169)
private abbrev e1867 : Expr := (Expr.app e1864 e1866)
private abbrev e1868 : Expr := (Expr.lam e1674 e1867)
private abbrev e1869 : Expr := (Expr.lam e1673 e1868)
private abbrev e1870 : Expr := (Expr.lam e1 e1869)
private abbrev e1871 : Expr := (Expr.app e1672 e1870)
private abbrev e1872 : Expr := (Expr.app e1871 e8)
private abbrev e1873 : Expr := (Expr.lam e1498 e1872)
private abbrev e1874 : Expr := (Expr.lam e1 e1873)
private abbrev e1875 : Expr := (Expr.lam e1497 e1874)
private abbrev e1876 : Expr := (Expr.lam e1 e1875)
private abbrev e1877 : Expr := (Expr.lam e330 e1876)
private abbrev e1878 : Expr := (Expr.lam e1 e1877)
private abbrev e685 : Expr := (Expr.app e41 e169)
private abbrev e1517 : Expr := (Expr.app e685 e5)
private abbrev e851 : Expr := (Expr.app e850 e5)
private abbrev e1518 : Expr := (Expr.pi e1517 e851)
private abbrev e1519 : Expr := (Expr.lam e1 e1518)
private abbrev e1520 : Expr := (Expr.app e1264 e1519)
private abbrev e1521 : Expr := (Expr.app e1520 e8)
private abbrev e1375 : Expr := (Expr.app e676 e612)
private abbrev e1524 : Expr := (Expr.const 156 [(Level.param 0)])
private abbrev e795 : Expr := (Expr.app e132 e612)
private abbrev e1525 : Expr := (Expr.app e795 e5)
private abbrev e1526 : Expr := (Expr.app e1524 e1525)
private abbrev e1552 : Expr := (Expr.const 69 [])
private abbrev e265 : Expr := (Expr.app e32 e169)
private abbrev e1553 : Expr := (Expr.app e1552 e265)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e287 : Expr := (Expr.app e32 e286)
private abbrev e1554 : Expr := (Expr.app e30 e287)
private abbrev e1555 : Expr := (Expr.app e1554 e5)
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e986 : Expr := (Expr.app e737 e612)
private abbrev e1556 : Expr := (Expr.app e986 e7)
private abbrev e1561 : Expr := (Expr.const 173 [Level.zero])
private abbrev e1562 : Expr := (Expr.app e41 e293)
private abbrev e1563 : Expr := (Expr.app e1562 e612)
private abbrev e1564 : Expr := (Expr.app e1561 e1563)
private abbrev e1565 : Expr := (Expr.app e1564 e127)
private abbrev e294 : Expr := (Expr.app e32 e293)
private abbrev e1566 : Expr := (Expr.app e30 e294)
private abbrev e1567 : Expr := (Expr.app e1566 e8)
private abbrev e1568 : Expr := (Expr.app e1565 e1567)
private abbrev e1569 : Expr := (Expr.app e1568 e7)
private abbrev e190 : Expr := (Expr.const 153 [])
private abbrev e1570 : Expr := (Expr.pi e1569 e190)
private abbrev e1571 : Expr := (Expr.pi e1556 e1570)
private abbrev e1572 : Expr := (Expr.lam e1555 e1571)
private abbrev e1573 : Expr := (Expr.lam e1 e1572)
private abbrev e1574 : Expr := (Expr.app e1553 e1573)
private abbrev e1575 : Expr := (Expr.app e1574 e612)
private abbrev e1576 : Expr := (Expr.app e1575 e5)
private abbrev e1577 : Expr := (Expr.app e986 e265)
private abbrev e1578 : Expr := (Expr.const 156 [Level.zero])
private abbrev e1411 : Expr := (Expr.app e41 e286)
private abbrev e1579 : Expr := (Expr.app e1411 e612)
private abbrev e1580 : Expr := (Expr.app e1561 e1579)
private abbrev e1581 : Expr := (Expr.app e1580 e7)
private abbrev e1582 : Expr := (Expr.app e1554 e287)
private abbrev e1583 : Expr := (Expr.app e1581 e1582)
private abbrev e1534 : Expr := (Expr.const 66 [])
private abbrev e1584 : Expr := (Expr.app e1534 e287)
private abbrev e1585 : Expr := (Expr.app e1583 e1584)
private abbrev e1586 : Expr := (Expr.pi e1585 e190)
private abbrev e1587 : Expr := (Expr.app e1578 e1586)
private abbrev e1609 : Expr := (Expr.const 192 [(Level.succ Level.zero)])
private abbrev e1610 : Expr := (Expr.app e1609 e1)
private abbrev e1611 : Expr := (Expr.const 179 [])
private abbrev e1612 : Expr := (Expr.app e1610 e1611)
private abbrev e1613 : Expr := (Expr.app e1612 e612)
private abbrev e1614 : Expr := (Expr.app e1613 e287)
private abbrev e1615 : Expr := (Expr.app e1614 e5)
private abbrev e1616 : Expr := (Expr.app e1587 e1615)
private abbrev e1617 : Expr := (Expr.lam e1577 e1616)
private abbrev e1618 : Expr := (Expr.app e1576 e1617)
private abbrev e1619 : Expr := (Expr.app e986 e33)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e1620 : Expr := (Expr.app e1566 e100)
private abbrev e1621 : Expr := (Expr.app e1565 e1620)
private abbrev e728 : Expr := (Expr.const 67 [])
private abbrev e1622 : Expr := (Expr.app e728 e294)
private abbrev e1623 : Expr := (Expr.app e1622 e8)
private abbrev e1624 : Expr := (Expr.app e1623 e7)
private abbrev e1625 : Expr := (Expr.app e1621 e1624)
private abbrev e1626 : Expr := (Expr.pi e1625 e190)
private abbrev e1627 : Expr := (Expr.app e1578 e1626)
private abbrev e1628 : Expr := (Expr.app e1613 e100)
private abbrev e1629 : Expr := (Expr.app e1628 e5)
private abbrev e1630 : Expr := (Expr.app e1627 e1629)
private abbrev e1631 : Expr := (Expr.lam e1619 e1630)
private abbrev e1632 : Expr := (Expr.lam e1555 e1631)
private abbrev e1633 : Expr := (Expr.lam e1 e1632)
private abbrev e1634 : Expr := (Expr.app e1618 e1633)
private abbrev e1635 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e1636 : Expr := (Expr.app e1635 e1)
private abbrev e1637 : Expr := (Expr.app e1636 e612)
private abbrev e1638 : Expr := (Expr.app e1634 e1637)
private abbrev e1646 : Expr := (Expr.const 174 [Level.zero])
private abbrev e1647 : Expr := (Expr.app e685 e612)
private abbrev e1648 : Expr := (Expr.app e1646 e1647)
private abbrev e1649 : Expr := (Expr.app e1648 e5)
private abbrev e1650 : Expr := (Expr.app e1638 e1649)
private abbrev e1651 : Expr := (Expr.app e1526 e1650)
private abbrev e1652 : Expr := (Expr.lam e1375 e1651)
private abbrev e1653 : Expr := (Expr.app e1521 e1652)
private abbrev e1654 : Expr := (Expr.app e685 e76)
private abbrev e237 : Expr := (Expr.app e216 e5)
private abbrev e1655 : Expr := (Expr.lam e1654 e237)
private abbrev e1656 : Expr := (Expr.lam e1 e1655)
private abbrev e1657 : Expr := (Expr.app e1653 e1656)
private abbrev e1658 : Expr := (Expr.app e1657 e7)
private abbrev e1659 : Expr := (Expr.lam e1510 e1658)
private abbrev e1660 : Expr := (Expr.lam e1348 e1659)
private abbrev e1661 : Expr := (Expr.lam e1 e1660)
private abbrev e1662 : Expr := (Expr.lam e1506 e1661)
private abbrev e1663 : Expr := (Expr.lam e1 e1662)
private abbrev e202 : Expr := (Expr.app e201 e5)
private abbrev e236 : Expr := (Expr.app e202 e132)
private abbrev e1682 : Expr := (Expr.pi e236 e286)
private abbrev e1683 : Expr := (Expr.lam e122 e1682)
private abbrev e1684 : Expr := (Expr.app e168 e1683)
private abbrev e1691 : Expr := (Expr.app e1690 e127)
private abbrev e1692 : Expr := (Expr.app e1691 e8)
private abbrev e1693 : Expr := (Expr.app e1684 e1692)
private abbrev e1694 : Expr := (Expr.app e1693 e5)
private abbrev e1695 : Expr := (Expr.app e1694 e7)
private abbrev e1702 : Expr := (Expr.const 182 [])
private abbrev e1703 : Expr := (Expr.app e1702 e127)
private abbrev e1704 : Expr := (Expr.app e1703 e8)
private abbrev e1705 : Expr := (Expr.app e1695 e1704)
private abbrev e1706 : Expr := (Expr.lam e1676 e1705)
private abbrev e1707 : Expr := (Expr.lam e1675 e1706)
private abbrev e1708 : Expr := (Expr.lam e118 e1707)
private abbrev e1709 : Expr := (Expr.lam e9 e1708)
private abbrev e1710 : Expr := (Expr.lam e119 e1709)
private abbrev e1687 : Expr := (Expr.proj 162 0 e5)
private abbrev e1688 : Expr := (Expr.lam e118 e1687)
private abbrev e1689 : Expr := (Expr.lam e9 e1688)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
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
private abbrev e4523 : Expr := (Expr.app e97 e4522)
private abbrev e4566 : Expr := (Expr.app e4385 e4522)
private abbrev e4579 : Expr := (Expr.app e4401 e4522)
private abbrev e4581 : Expr := (Expr.app e30 e4522)
private abbrev e4583 : Expr := (Expr.pi e122 e116)
private abbrev e4584 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e4585 : Expr := (Expr.app e4584 e172)
private abbrev e4586 : Expr := (Expr.app e4585 e127)
private abbrev e4587 : Expr := (Expr.app e4586 e175)
private abbrev e4588 : Expr := (Expr.app e4587 e177)
private abbrev e4589 : Expr := (Expr.lam e136 e4588)
private abbrev e4590 : Expr := (Expr.lam e131 e4589)
private abbrev e4591 : Expr := (Expr.lam e9 e4590)
private abbrev e4592 : Expr := (Expr.lam e122 e4591)
private abbrev e4593 : Expr := (Expr.lam e4583 e4592)
private abbrev e4594 : Expr := (Expr.app e4593 e186)
private abbrev e4599 : Expr := (Expr.app e186 e128)
private abbrev e4600 : Expr := (Expr.app e4599 e5)
private abbrev e4601 : Expr := (Expr.pi e9 e4600)
private abbrev e4602 : Expr := (Expr.app e186 e133)
private abbrev e4603 : Expr := (Expr.app e4602 e5)
private abbrev e4604 : Expr := (Expr.pi e9 e4603)
private abbrev e4605 : Expr := (Expr.app e186 e5)
private abbrev e4606 : Expr := (Expr.app e4605 e127)
private abbrev e4607 : Expr := (Expr.lam e122 e4606)
private abbrev e4608 : Expr := (Expr.app e4584 e4607)
private abbrev e4609 : Expr := (Expr.app e4608 e127)
private abbrev e4610 : Expr := (Expr.app e4609 e175)
private abbrev e4611 : Expr := (Expr.app e4610 e177)
private abbrev e4612 : Expr := (Expr.lam e4604 e4611)
private abbrev e4613 : Expr := (Expr.lam e4601 e4612)
private abbrev e4614 : Expr := (Expr.lam e9 e4613)
private abbrev e4615 : Expr := (Expr.lam e122 e4614)
private abbrev e4642 : Expr := (Expr.pi e122 e0)
private abbrev e1592 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e4643 : Expr := (Expr.app e1592 e127)
private abbrev e4644 : Expr := (Expr.app e4643 e7)
private abbrev e4645 : Expr := (Expr.app e4644 e5)
private abbrev e4646 : Expr := (Expr.app e4645 e8)
private abbrev e4647 : Expr := (Expr.lam e146 e4646)
private abbrev e4648 : Expr := (Expr.lam e145 e4647)
private abbrev e4649 : Expr := (Expr.lam e122 e4648)
private abbrev e4650 : Expr := (Expr.lam e4642 e4649)
private abbrev e6051 : Expr := (Expr.pi e9 e588)
private abbrev e6052 : Expr := (Expr.pi e9 e6051)
private abbrev e591 : Expr := (Expr.const 978 [Level.zero])
private abbrev e6135 : Expr := (Expr.fvar 4 e1)
private abbrev e6400 : Expr := (Expr.app e41 e4522)
private abbrev e6401 : Expr := (Expr.app e6400 e4352)
private abbrev e6792 : Expr := (Expr.fvar 3 e1)
private abbrev e7286 : Expr := (Expr.lam e4360 e50)
private abbrev e7287 : Expr := (Expr.lam e1 e7286)
private abbrev e7288 : Expr := (Expr.lam e0 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e1)
private abbrev e7290 : Expr := (Expr.app e7289 e56)
private abbrev e7291 : Expr := (Expr.app e7290 e73)
private abbrev e7292 : Expr := (Expr.lam e60 e50)
private abbrev e7293 : Expr := (Expr.lam e1 e7292)
private abbrev e7294 : Expr := (Expr.app e7293 e56)
private abbrev e7295 : Expr := (Expr.lam e4366 e50)
private abbrev e7296 : Expr := (Expr.app e7295 e73)
private abbrev e7297 : Expr := (Expr.proj 28 0 e73)
private abbrev e7298 : Expr := (Expr.app e71 e56)
private abbrev e7299 : Expr := (Expr.app e68 e56)
private abbrev e7300 : Expr := (Expr.app e7299 e56)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e7484 : Expr := (Expr.lam e1 e0)
private abbrev e7532 : Expr := (Expr.app e7484 e612)
private abbrev e7533 : Expr := (Expr.app e7484 e5)
private abbrev e7534 : Expr := (Expr.app e7484 e33)
private abbrev e7535 : Expr := (Expr.pi e7533 e7534)
private abbrev e7536 : Expr := (Expr.pi e1 e7535)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e7483 : Expr := (Expr.const 3 [(Level.succ (Level.succ Level.zero))])
private abbrev e7485 : Expr := (Expr.app e7483 e7484)
private abbrev e7537 : Expr := (Expr.app e7485 e8)
private abbrev e7538 : Expr := (Expr.app e7537 e7)
private abbrev e7539 : Expr := (Expr.app e7538 e5)
private abbrev e7540 : Expr := (Expr.app e521 e7539)
private abbrev e7541 : Expr := (Expr.lam e1 e7540)
private abbrev e7542 : Expr := (Expr.lam e7536 e7541)
private abbrev e7543 : Expr := (Expr.lam e7532 e7542)
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7510 : Expr := (Expr.pi e1 e7509)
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
private abbrev e7486 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e7544 : Expr := (Expr.app e7543 e7486)
private abbrev e7529 : Expr := (Expr.app e7528 e7486)
private abbrev e7487 : Expr := (Expr.app e7485 e7486)
private abbrev e7545 : Expr := (Expr.app e7487 e7)
private abbrev e7546 : Expr := (Expr.app e7545 e5)
private abbrev e7547 : Expr := (Expr.app e521 e7546)
private abbrev e7548 : Expr := (Expr.lam e1 e7547)
private abbrev e7549 : Expr := (Expr.lam e7536 e7548)
private abbrev e7673 : Expr := (Expr.lam e7509 e5)
private abbrev e7651 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e7674 : Expr := (Expr.app e7673 e0)
private abbrev e7652 : Expr := (Expr.app e7651 e0)
private abbrev e7653 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e7654 : Expr := (Expr.app e7653 e8)
private abbrev e7655 : Expr := (Expr.app e7654 e7)
private abbrev e7656 : Expr := (Expr.app e7655 e5)
private abbrev e7708 : Expr := (Expr.lam e7656 e1121)
private abbrev e7709 : Expr := (Expr.lam e7652 e7708)
private abbrev e7710 : Expr := (Expr.lam e0 e7709)
private abbrev e7711 : Expr := (Expr.lam e0 e7710)
private abbrev e7712 : Expr := (Expr.app e7711 e1)
private abbrev e7713 : Expr := (Expr.app e7712 e1)
private abbrev e7714 : Expr := (Expr.app e7713 e1)
private abbrev e7715 : Expr := (Expr.app e7714 e1312)
private abbrev e7661 : Expr := (Expr.app e7653 e1)
private abbrev e7662 : Expr := (Expr.app e7661 e7)
private abbrev e7663 : Expr := (Expr.app e7662 e5)
private abbrev e7718 : Expr := (Expr.lam e7663 e1121)
private abbrev e7719 : Expr := (Expr.lam e7652 e7718)
private abbrev e7720 : Expr := (Expr.lam e0 e7719)
private abbrev e7721 : Expr := (Expr.app e7720 e1)
private abbrev e7668 : Expr := (Expr.app e7661 e1)
private abbrev e7669 : Expr := (Expr.app e7668 e5)
private abbrev e7722 : Expr := (Expr.lam e7669 e1121)
private abbrev e7723 : Expr := (Expr.lam e7652 e7722)
private abbrev e7724 : Expr := (Expr.app e7723 e1)
private abbrev e7675 : Expr := (Expr.app e7668 e1)
private abbrev e7725 : Expr := (Expr.lam e7675 e1121)
private abbrev e7726 : Expr := (Expr.app e7725 e1312)
private abbrev e7727 : Expr := (Expr.proj 97 0 e1312)
private abbrev e7677 : Expr := (Expr.app e1170 e5)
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
private abbrev e7770 : Expr := (Expr.lam e7677 e1155)
private abbrev e7771 : Expr := (Expr.lam e0 e7770)
private abbrev e7772 : Expr := (Expr.app e7771 e1)
private abbrev e7773 : Expr := (Expr.app e7772 e1311)
private abbrev e7776 : Expr := (Expr.lam e1171 e1155)
private abbrev e7777 : Expr := (Expr.app e7776 e1311)
private abbrev e7778 : Expr := (Expr.proj 92 0 e1311)
private abbrev e2359 : Expr := (Expr.pi e1 e0)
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
private abbrev e7788 : Expr := (Expr.app e1246 e1318)
private abbrev e7805 : Expr := (Expr.app e7804 e1304)
private abbrev e7789 : Expr := (Expr.app e7788 e1304)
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
private abbrev e7684 : Expr := (Expr.app e59 e1315)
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
private abbrev e7968 : Expr := (Expr.app e1303 e7910)
private abbrev e7969 : Expr := (Expr.app e7968 e7949)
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
private abbrev e8053 : Expr := (Expr.app e7911 e7)
private abbrev e8054 : Expr := (Expr.app e8053 e638)
private abbrev e8055 : Expr := (Expr.app e8054 e8)
private abbrev e8056 : Expr := (Expr.lam e616 e8055)
private abbrev e8057 : Expr := (Expr.lam e622 e8056)
private abbrev e8058 : Expr := (Expr.lam e1 e8057)
private abbrev e8059 : Expr := (Expr.lam e2359 e8058)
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
private abbrev e8134 : Expr := (Expr.proj 7 0 e7949)
private abbrev e8150 : Expr := (Expr.app e1303 e612)
private abbrev e8151 : Expr := (Expr.app e8150 e7836)
private abbrev e8153 : Expr := (Expr.app e1286 e612)
private abbrev e8154 : Expr := (Expr.app e8153 e1290)
private abbrev e8155 : Expr := (Expr.app e8154 e1298)
private abbrev e8156 : Expr := (Expr.app e8155 e7)
private abbrev e8157 : Expr := (Expr.lam e1 e8156)
private abbrev e8158 : Expr := (Expr.lam e1288 e8157)
private abbrev e8159 : Expr := (Expr.app e8158 e7836)
private abbrev e8160 : Expr := (Expr.app e8155 e7836)
private abbrev e8161 : Expr := (Expr.lam e1 e8160)
private abbrev e8782 : Expr := (Expr.app e75 e4522)
private abbrev e8802 : Expr := (Expr.app e41 e6792)
private abbrev e8803 : Expr := (Expr.app e8802 e4352)
private abbrev e1890 : Expr := (Expr.const 135 [])
private abbrev e8813 : Expr := (Expr.pi e8782 e1490)
private abbrev e8783 : Expr := (Expr.app e1890 e4522)
private abbrev e8793 : Expr := (Expr.fvar 2 e8782)
private abbrev e8794 : Expr := (Expr.app e8783 e8793)
private abbrev e6370 : Expr := (Expr.app e388 e4352)
private abbrev e8814 : Expr := (Expr.pi e6370 e1)
private abbrev e8815 : Expr := (Expr.pi e1 e8814)
private abbrev e8795 : Expr := (Expr.app e8794 e4352)
private abbrev e8816 : Expr := (Expr.pi e8803 e1)
private abbrev e8804 : Expr := (Expr.app e8795 e6792)
private abbrev e8809 : Expr := (Expr.fvar 4 e8803)
private abbrev e8810 : Expr := (Expr.app e8804 e8809)
private abbrev e8811 : Expr := (Expr.app e41 e8810)
private abbrev e8812 : Expr := (Expr.app e8811 e4522)
private abbrev e8805 : Expr := (Expr.app e8804 e5)
private abbrev e8806 : Expr := (Expr.app e41 e8805)
private abbrev e8807 : Expr := (Expr.app e8806 e4522)
private abbrev e8808 : Expr := (Expr.pi e8803 e8807)
private abbrev e8796 : Expr := (Expr.app e8795 e7)
private abbrev e8797 : Expr := (Expr.app e8796 e5)
private abbrev e8798 : Expr := (Expr.app e41 e8797)
private abbrev e8799 : Expr := (Expr.app e8798 e4522)
private abbrev e8800 : Expr := (Expr.pi e6370 e8799)
private abbrev e8801 : Expr := (Expr.pi e1 e8800)
private abbrev e8784 : Expr := (Expr.app e8783 e8)
private abbrev e8785 : Expr := (Expr.app e8784 e4352)
private abbrev e8786 : Expr := (Expr.app e8785 e7)
private abbrev e8787 : Expr := (Expr.app e8786 e5)
private abbrev e8788 : Expr := (Expr.app e41 e8787)
private abbrev e8789 : Expr := (Expr.app e8788 e4522)
private abbrev e8790 : Expr := (Expr.pi e6370 e8789)
private abbrev e8791 : Expr := (Expr.pi e1 e8790)
private abbrev e8792 : Expr := (Expr.pi e8782 e8791)
private abbrev e1891 : Expr := (Expr.app e1890 e127)
private abbrev e1892 : Expr := (Expr.app e1891 e8)
private abbrev e8773 : Expr := (Expr.app e1892 e4352)
private abbrev e8774 : Expr := (Expr.app e8773 e7)
private abbrev e8775 : Expr := (Expr.app e8774 e5)
private abbrev e8776 : Expr := (Expr.app e41 e8775)
private abbrev e8777 : Expr := (Expr.app e8776 e127)
private abbrev e8778 : Expr := (Expr.pi e6370 e8777)
private abbrev e8779 : Expr := (Expr.pi e1 e8778)
private abbrev e8780 : Expr := (Expr.pi e330 e8779)
private abbrev e8781 : Expr := (Expr.pi e1 e8780)
private abbrev e1487 : Expr := (Expr.app e388 e127)
private abbrev e1893 : Expr := (Expr.app e1892 e132)
private abbrev e1894 : Expr := (Expr.app e1893 e7)
private abbrev e1895 : Expr := (Expr.app e1894 e5)
private abbrev e1896 : Expr := (Expr.app e41 e1895)
private abbrev e1897 : Expr := (Expr.app e1896 e127)
private abbrev e1898 : Expr := (Expr.pi e1487 e1897)
private abbrev e1899 : Expr := (Expr.pi e1 e1898)
private abbrev e1900 : Expr := (Expr.pi e330 e1899)
private abbrev e1901 : Expr := (Expr.pi e1 e1900)
private abbrev e1902 : Expr := (Expr.pi e1 e1901)
private abbrev e8980 : Expr := (Expr.pi e28 e632)
private abbrev e1903 : Expr := (Expr.const 3 [Level.zero])
private abbrev e8989 : Expr := (Expr.app e41 e6135)
private abbrev e8990 : Expr := (Expr.app e8989 e6792)
private abbrev e8981 : Expr := (Expr.app e388 e6792)
private abbrev e9000 : Expr := (Expr.pi e8981 e1)
private abbrev e9001 : Expr := (Expr.pi e1 e9000)
private abbrev e8982 : Expr := (Expr.app e8794 e6792)
private abbrev e9002 : Expr := (Expr.pi e8990 e1)
private abbrev e8991 : Expr := (Expr.app e8982 e6135)
private abbrev e8996 : Expr := (Expr.fvar 5 e8990)
private abbrev e8997 : Expr := (Expr.app e8991 e8996)
private abbrev e8998 : Expr := (Expr.app e41 e8997)
private abbrev e8999 : Expr := (Expr.app e8998 e4522)
private abbrev e8992 : Expr := (Expr.app e8991 e5)
private abbrev e8993 : Expr := (Expr.app e41 e8992)
private abbrev e8994 : Expr := (Expr.app e8993 e4522)
private abbrev e8995 : Expr := (Expr.pi e8990 e8994)
private abbrev e8983 : Expr := (Expr.app e8982 e7)
private abbrev e8984 : Expr := (Expr.app e8983 e5)
private abbrev e8985 : Expr := (Expr.app e41 e8984)
private abbrev e8986 : Expr := (Expr.app e8985 e4522)
private abbrev e8987 : Expr := (Expr.pi e8981 e8986)
private abbrev e8988 : Expr := (Expr.pi e1 e8987)
private abbrev e8917 : Expr := (Expr.app e8794 e8)
private abbrev e8918 : Expr := (Expr.app e8917 e7)
private abbrev e8919 : Expr := (Expr.app e8918 e5)
private abbrev e8920 : Expr := (Expr.app e41 e8919)
private abbrev e8921 : Expr := (Expr.app e8920 e4522)
private abbrev e8922 : Expr := (Expr.pi e741 e8921)
private abbrev e8923 : Expr := (Expr.pi e1 e8922)
private abbrev e8924 : Expr := (Expr.lam e1 e8923)
private abbrev e9003 : Expr := (Expr.app e8924 e612)
private abbrev e9004 : Expr := (Expr.app e8924 e5)
private abbrev e9005 : Expr := (Expr.app e8924 e33)
private abbrev e9006 : Expr := (Expr.pi e9004 e9005)
private abbrev e9007 : Expr := (Expr.pi e1 e9006)
private abbrev e9008 : Expr := (Expr.pi e1 e9004)
private abbrev e9009 : Expr := (Expr.pi e9007 e9008)
private abbrev e9010 : Expr := (Expr.pi e9003 e9009)
private abbrev e8925 : Expr := (Expr.app e1903 e8924)
private abbrev e9011 : Expr := (Expr.app e8802 e612)
private abbrev e9029 : Expr := (Expr.app e193 e9011)
private abbrev e9030 : Expr := (Expr.pi e9029 e8)
private abbrev e9031 : Expr := (Expr.pi e9011 e9030)
private abbrev e9032 : Expr := (Expr.pi e9 e9031)
private abbrev e9012 : Expr := (Expr.app e591 e9011)
private abbrev e1915 : Expr := (Expr.app e388 e612)
private abbrev e9033 : Expr := (Expr.pi e1915 e1)
private abbrev e9034 : Expr := (Expr.pi e1 e9033)
private abbrev e8926 : Expr := (Expr.app e8794 e612)
private abbrev e9035 : Expr := (Expr.pi e9011 e1)
private abbrev e9013 : Expr := (Expr.app e8926 e6792)
private abbrev e9022 : Expr := (Expr.fvar 4 e9011)
private abbrev e9023 : Expr := (Expr.app e9013 e9022)
private abbrev e9024 : Expr := (Expr.app e41 e9023)
private abbrev e9025 : Expr := (Expr.app e9024 e4522)
private abbrev e9036 : Expr := (Expr.pi e9029 e9025)
private abbrev e9037 : Expr := (Expr.pi e9011 e9036)
private abbrev e9026 : Expr := (Expr.app e9012 e9025)
private abbrev e9027 : Expr := (Expr.app e9026 e9022)
private abbrev e1925 : Expr := (Expr.const 1121 [])
private abbrev e9038 : Expr := (Expr.app e8802 e74)
private abbrev e9039 : Expr := (Expr.app e193 e9038)
private abbrev e9019 : Expr := (Expr.app e1925 e6792)
private abbrev e9040 : Expr := (Expr.app e4391 e6792)
private abbrev e9041 : Expr := (Expr.app e9040 e74)
private abbrev e9042 : Expr := (Expr.app e9040 e612)
private abbrev e9043 : Expr := (Expr.app e4396 e6792)
private abbrev e9044 : Expr := (Expr.app e9043 e612)
private abbrev e9045 : Expr := (Expr.app e9043 e74)
private abbrev e9046 : Expr := (Expr.app e38 e6792)
private abbrev e9047 : Expr := (Expr.app e9046 e74)
private abbrev e9048 : Expr := (Expr.app e9046 e612)
private abbrev e9028 : Expr := (Expr.app e9027 e9019)
private abbrev e9014 : Expr := (Expr.app e9013 e5)
private abbrev e9015 : Expr := (Expr.app e41 e9014)
private abbrev e9016 : Expr := (Expr.app e9015 e4522)
private abbrev e9049 : Expr := (Expr.pi e9011 e9016)
private abbrev e9017 : Expr := (Expr.app e9012 e9016)
private abbrev e9018 : Expr := (Expr.app e9017 e5)
private abbrev e9020 : Expr := (Expr.app e9018 e9019)
private abbrev e9021 : Expr := (Expr.lam e9011 e9020)
private abbrev e8927 : Expr := (Expr.app e8926 e7)
private abbrev e8928 : Expr := (Expr.app e8927 e5)
private abbrev e8929 : Expr := (Expr.app e41 e8928)
private abbrev e8930 : Expr := (Expr.app e8929 e4522)
private abbrev e9050 : Expr := (Expr.pi e1915 e8930)
private abbrev e9051 : Expr := (Expr.pi e1 e9050)
private abbrev e1916 : Expr := (Expr.app e658 e612)
private abbrev e1917 : Expr := (Expr.app e591 e1916)
private abbrev e8931 : Expr := (Expr.app e1917 e8930)
private abbrev e8932 : Expr := (Expr.app e8931 e5)
private abbrev e1926 : Expr := (Expr.app e1925 e7)
private abbrev e8933 : Expr := (Expr.app e8932 e1926)
private abbrev e8934 : Expr := (Expr.lam e1915 e8933)
private abbrev e8935 : Expr := (Expr.lam e1 e8934)
private abbrev e8936 : Expr := (Expr.app e8925 e8935)
private abbrev e9102 : Expr := (Expr.fvar 5 e1)
private abbrev e9103 : Expr := (Expr.app e41 e9102)
private abbrev e6932 : Expr := (Expr.app e32 e6792)
private abbrev e9104 : Expr := (Expr.app e9103 e6932)
private abbrev e9186 : Expr := (Expr.pi e0 e1680)
private abbrev e9187 : Expr := (Expr.pi e7 e1)
private abbrev e9188 : Expr := (Expr.pi e586 e1)
private abbrev e9189 : Expr := (Expr.pi e9188 e1)
private abbrev e9190 : Expr := (Expr.pi e9187 e9189)
private abbrev e9191 : Expr := (Expr.pi e118 e9190)
private abbrev e9192 : Expr := (Expr.pi e9 e9191)
private abbrev e9105 : Expr := (Expr.app e4523 e9102)
private abbrev e9127 : Expr := (Expr.app e117 e9105)
private abbrev e9193 : Expr := (Expr.pi e9105 e1)
private abbrev e9121 : Expr := (Expr.app e193 e9105)
private abbrev e9194 : Expr := (Expr.pi e9121 e1)
private abbrev e9195 : Expr := (Expr.pi e9194 e1)
private abbrev e9196 : Expr := (Expr.pi e9193 e9195)
private abbrev e9197 : Expr := (Expr.pi e9127 e9196)
private abbrev e9106 : Expr := (Expr.app e1712 e9105)
private abbrev e6592 : Expr := (Expr.app e4523 e5)
private abbrev e9198 : Expr := (Expr.app e117 e6592)
private abbrev e9199 : Expr := (Expr.pi e1 e9198)
private abbrev e8843 : Expr := (Expr.app e1808 e4522)
private abbrev e9107 : Expr := (Expr.app e8843 e9102)
private abbrev e9108 : Expr := (Expr.app e9106 e9107)
private abbrev e9204 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e9205 : Expr := (Expr.app e9204 e8)
private abbrev e9206 : Expr := (Expr.app e9205 e7)
private abbrev e9207 : Expr := (Expr.app e9206 e5)
private abbrev e9208 : Expr := (Expr.pi e9207 e1116)
private abbrev e9209 : Expr := (Expr.pi e7652 e9208)
private abbrev e9210 : Expr := (Expr.pi e0 e9209)
private abbrev e9211 : Expr := (Expr.pi e0 e9210)
private abbrev e9212 : Expr := (Expr.app e9204 e1)
private abbrev e9213 : Expr := (Expr.app e9212 e7)
private abbrev e9214 : Expr := (Expr.app e9213 e5)
private abbrev e7664 : Expr := (Expr.pi e1 e548)
private abbrev e9215 : Expr := (Expr.pi e9214 e7664)
private abbrev e9216 : Expr := (Expr.pi e7652 e9215)
private abbrev e9217 : Expr := (Expr.pi e0 e9216)
private abbrev e9218 : Expr := (Expr.app e9212 e1)
private abbrev e9219 : Expr := (Expr.app e9218 e5)
private abbrev e2790 : Expr := (Expr.pi e1 e127)
private abbrev e7670 : Expr := (Expr.pi e1 e2790)
private abbrev e9220 : Expr := (Expr.pi e9219 e7670)
private abbrev e9221 : Expr := (Expr.pi e7652 e9220)
private abbrev e9222 : Expr := (Expr.app e9218 e1)
private abbrev e9223 : Expr := (Expr.pi e9222 e1179)
private abbrev e9224 : Expr := (Expr.app e1834 e5)
private abbrev e9225 : Expr := (Expr.app e9204 e7)
private abbrev e9226 : Expr := (Expr.app e9225 e7)
private abbrev e9227 : Expr := (Expr.app e9226 e7)
private abbrev e9228 : Expr := (Expr.pi e9224 e9227)
private abbrev e9229 : Expr := (Expr.pi e0 e9228)
private abbrev e9230 : Expr := (Expr.pi e1835 e9222)
private abbrev e9109 : Expr := (Expr.app e1838 e9102)
private abbrev e9110 : Expr := (Expr.app e9109 e4522)
private abbrev e9231 : Expr := (Expr.app e41 e9110)
private abbrev e9232 : Expr := (Expr.app e9231 e6792)
private abbrev e9233 : Expr := (Expr.pi e9232 e1)
private abbrev e9111 : Expr := (Expr.app e8982 e9110)
private abbrev e9234 : Expr := (Expr.app e252 e9102)
private abbrev e9235 : Expr := (Expr.app e9103 e1844)
private abbrev e9236 : Expr := (Expr.app e9109 e132)
private abbrev e9237 : Expr := (Expr.app e41 e9236)
private abbrev e9238 : Expr := (Expr.app e9237 e127)
private abbrev e9239 : Expr := (Expr.pi e9235 e9238)
private abbrev e9240 : Expr := (Expr.pi e9234 e9239)
private abbrev e9241 : Expr := (Expr.pi e333 e9240)
private abbrev e9242 : Expr := (Expr.pi e1 e9241)
private abbrev e9243 : Expr := (Expr.pi e1 e9242)
private abbrev e9112 : Expr := (Expr.app e1855 e9102)
private abbrev e9244 : Expr := (Expr.app e9231 e127)
private abbrev e9245 : Expr := (Expr.pi e9235 e9244)
private abbrev e9246 : Expr := (Expr.pi e9105 e9245)
private abbrev e9247 : Expr := (Expr.pi e8782 e9246)
private abbrev e9248 : Expr := (Expr.pi e1 e9247)
private abbrev e9113 : Expr := (Expr.app e9112 e4522)
private abbrev e9249 : Expr := (Expr.app e1313 e6792)
private abbrev e9250 : Expr := (Expr.app e9249 e1318)
private abbrev e9251 : Expr := (Expr.app e9103 e9250)
private abbrev e9252 : Expr := (Expr.pi e9251 e9232)
private abbrev e9253 : Expr := (Expr.pi e9105 e9252)
private abbrev e9254 : Expr := (Expr.pi e8782 e9253)
private abbrev e9114 : Expr := (Expr.app e9113 e6792)
private abbrev e9115 : Expr := (Expr.app e9114 e8793)
private abbrev e9200 : Expr := (Expr.fvar 7 e9105)
private abbrev e9201 : Expr := (Expr.app e9115 e9200)
private abbrev e9160 : Expr := (Expr.fvar 6 e9104)
private abbrev e9255 : Expr := (Expr.app e4391 e9102)
private abbrev e9256 : Expr := (Expr.app e9255 e6932)
private abbrev e9257 : Expr := (Expr.app e9255 e9250)
private abbrev e9258 : Expr := (Expr.app e4396 e9102)
private abbrev e9259 : Expr := (Expr.app e9258 e9250)
private abbrev e9260 : Expr := (Expr.app e9258 e6932)
private abbrev e9261 : Expr := (Expr.app e38 e9102)
private abbrev e9262 : Expr := (Expr.app e9261 e6932)
private abbrev e9263 : Expr := (Expr.app e9261 e9250)
private abbrev e9264 : Expr := (Expr.app e7715 e6792)
private abbrev e9265 : Expr := (Expr.app e9264 e1318)
private abbrev e9266 : Expr := (Expr.app e7727 e6792)
private abbrev e9267 : Expr := (Expr.app e9266 e1318)
private abbrev e9268 : Expr := (Expr.app e7762 e6792)
private abbrev e9269 : Expr := (Expr.app e7758 e6792)
private abbrev e9270 : Expr := (Expr.app e9269 e5)
private abbrev e9271 : Expr := (Expr.lam e1 e9270)
private abbrev e9272 : Expr := (Expr.app e9271 e1318)
private abbrev e9273 : Expr := (Expr.app e9269 e1318)
private abbrev e9274 : Expr := (Expr.app e7773 e6792)
private abbrev e9275 : Expr := (Expr.app e9274 e1318)
private abbrev e9276 : Expr := (Expr.app e7778 e6792)
private abbrev e9277 : Expr := (Expr.app e9276 e1318)
private abbrev e9278 : Expr := (Expr.app e1309 e6792)
private abbrev e9279 : Expr := (Expr.app e9278 e1318)
private abbrev e9282 : Expr := (Expr.app e1305 e6792)
private abbrev e9283 : Expr := (Expr.lam e1 e9282)
private abbrev e9280 : Expr := (Expr.app e1308 e6792)
private abbrev e9284 : Expr := (Expr.app e9283 e1318)
private abbrev e9281 : Expr := (Expr.app e9280 e1318)
private abbrev e9285 : Expr := (Expr.app e7789 e6792)
private abbrev e9286 : Expr := (Expr.app e7805 e6792)
private abbrev e9287 : Expr := (Expr.app e7823 e6792)
private abbrev e9288 : Expr := (Expr.app e7964 e6792)
private abbrev e9289 : Expr := (Expr.app e7969 e6792)
private abbrev e9290 : Expr := (Expr.app e7980 e6792)
private abbrev e9291 : Expr := (Expr.app e1285 e6792)
private abbrev e9292 : Expr := (Expr.app e9291 e7910)
private abbrev e9293 : Expr := (Expr.app e9292 e1290)
private abbrev e9294 : Expr := (Expr.app e9293 e1298)
private abbrev e9295 : Expr := (Expr.app e9294 e7949)
private abbrev e9296 : Expr := (Expr.app e7998 e6792)
private abbrev e9297 : Expr := (Expr.app e9296 e7910)
private abbrev e9298 : Expr := (Expr.app e9297 e1290)
private abbrev e9299 : Expr := (Expr.app e9298 e1298)
private abbrev e9300 : Expr := (Expr.app e9299 e7949)
private abbrev e9301 : Expr := (Expr.app e8021 e6792)
private abbrev e9302 : Expr := (Expr.app e1284 e6792)
private abbrev e9303 : Expr := (Expr.app e9302 e5)
private abbrev e9304 : Expr := (Expr.lam e1 e9303)
private abbrev e9305 : Expr := (Expr.app e7988 e9304)
private abbrev e9306 : Expr := (Expr.app e9305 e8)
private abbrev e9307 : Expr := (Expr.app e7 e6792)
private abbrev e9308 : Expr := (Expr.app e9306 e9307)
private abbrev e9309 : Expr := (Expr.app e9307 e5)
private abbrev e9310 : Expr := (Expr.lam e1 e9309)
private abbrev e9311 : Expr := (Expr.app e9308 e9310)
private abbrev e9312 : Expr := (Expr.lam e8010 e9311)
private abbrev e9313 : Expr := (Expr.lam e8006 e9312)
private abbrev e9314 : Expr := (Expr.lam e1 e9313)
private abbrev e9315 : Expr := (Expr.app e9314 e7910)
private abbrev e9316 : Expr := (Expr.app e9305 e7910)
private abbrev e9317 : Expr := (Expr.app e9316 e9307)
private abbrev e9318 : Expr := (Expr.app e9317 e9310)
private abbrev e9319 : Expr := (Expr.lam e8010 e9318)
private abbrev e9320 : Expr := (Expr.lam e8006 e9319)
private abbrev e9321 : Expr := (Expr.app e9320 e1290)
private abbrev e9322 : Expr := (Expr.app e1290 e6792)
private abbrev e9323 : Expr := (Expr.app e9316 e9322)
private abbrev e9324 : Expr := (Expr.app e9323 e9310)
private abbrev e9325 : Expr := (Expr.lam e8010 e9324)
private abbrev e9326 : Expr := (Expr.app e9325 e1298)
private abbrev e9327 : Expr := (Expr.app e1298 e6792)
private abbrev e9328 : Expr := (Expr.app e9327 e5)
private abbrev e9329 : Expr := (Expr.lam e1 e9328)
private abbrev e9330 : Expr := (Expr.app e9323 e9329)
private abbrev e9331 : Expr := (Expr.app e9330 e7949)
private abbrev e9332 : Expr := (Expr.app e8059 e9304)
private abbrev e9333 : Expr := (Expr.app e9332 e7910)
private abbrev e9334 : Expr := (Expr.app e9333 e9322)
private abbrev e9335 : Expr := (Expr.app e9334 e9329)
private abbrev e9336 : Expr := (Expr.app e9335 e7949)
private abbrev e9337 : Expr := (Expr.app e9304 e612)
private abbrev e9338 : Expr := (Expr.app e9304 e76)
private abbrev e9339 : Expr := (Expr.pi e1 e9338)
private abbrev e9340 : Expr := (Expr.app e7825 e9304)
private abbrev e9341 : Expr := (Expr.app e9340 e7)
private abbrev e9342 : Expr := (Expr.app e9304 e5)
private abbrev e9343 : Expr := (Expr.lam e9342 e216)
private abbrev e9344 : Expr := (Expr.lam e1 e9343)
private abbrev e9345 : Expr := (Expr.app e9341 e9344)
private abbrev e9346 : Expr := (Expr.app e9345 e8)
private abbrev e9347 : Expr := (Expr.lam e9339 e9346)
private abbrev e9348 : Expr := (Expr.lam e9337 e9347)
private abbrev e9349 : Expr := (Expr.lam e1 e9348)
private abbrev e9350 : Expr := (Expr.app e9349 e7910)
private abbrev e9351 : Expr := (Expr.app e9345 e7910)
private abbrev e9352 : Expr := (Expr.lam e9339 e9351)
private abbrev e9353 : Expr := (Expr.lam e9337 e9352)
private abbrev e9354 : Expr := (Expr.app e9353 e9322)
private abbrev e9355 : Expr := (Expr.app e9340 e9322)
private abbrev e9356 : Expr := (Expr.app e9355 e9344)
private abbrev e9357 : Expr := (Expr.app e9356 e7910)
private abbrev e9358 : Expr := (Expr.lam e9339 e9357)
private abbrev e9359 : Expr := (Expr.app e9358 e9329)
private abbrev e9360 : Expr := (Expr.app e9329 e7)
private abbrev e9361 : Expr := (Expr.lam e9342 e9360)
private abbrev e9362 : Expr := (Expr.lam e1 e9361)
private abbrev e9363 : Expr := (Expr.app e9355 e9362)
private abbrev e9364 : Expr := (Expr.app e9363 e7910)
private abbrev e9365 : Expr := (Expr.app e7919 e9304)
private abbrev e9366 : Expr := (Expr.app e9365 e9322)
private abbrev e9367 : Expr := (Expr.app e9366 e9362)
private abbrev e9368 : Expr := (Expr.app e9367 e56)
private abbrev e9369 : Expr := (Expr.app e9304 e33)
private abbrev e9370 : Expr := (Expr.pi e9342 e9369)
private abbrev e9371 : Expr := (Expr.pi e1 e9370)
private abbrev e9372 : Expr := (Expr.app e9340 e8)
private abbrev e9373 : Expr := (Expr.app e9372 e7)
private abbrev e9374 : Expr := (Expr.app e9373 e5)
private abbrev e9375 : Expr := (Expr.app e521 e9374)
private abbrev e9376 : Expr := (Expr.lam e1 e9375)
private abbrev e9377 : Expr := (Expr.lam e9371 e9376)
private abbrev e9378 : Expr := (Expr.lam e9337 e9377)
private abbrev e9379 : Expr := (Expr.app e9378 e9322)
private abbrev e9380 : Expr := (Expr.app e9355 e7)
private abbrev e9381 : Expr := (Expr.app e9380 e5)
private abbrev e9382 : Expr := (Expr.app e521 e9381)
private abbrev e9383 : Expr := (Expr.lam e1 e9382)
private abbrev e9384 : Expr := (Expr.lam e9371 e9383)
private abbrev e9385 : Expr := (Expr.app e9384 e9362)
private abbrev e9386 : Expr := (Expr.app e9362 e5)
private abbrev e9387 : Expr := (Expr.app e9363 e5)
private abbrev e9388 : Expr := (Expr.app e9386 e9387)
private abbrev e9389 : Expr := (Expr.lam e1 e9388)
private abbrev e9390 : Expr := (Expr.app e9389 e56)
private abbrev e9391 : Expr := (Expr.app e9362 e56)
private abbrev e9392 : Expr := (Expr.app e9363 e56)
private abbrev e9393 : Expr := (Expr.app e9391 e9392)
private abbrev e9394 : Expr := (Expr.app e9304 e56)
private abbrev e9395 : Expr := (Expr.app e9329 e56)
private abbrev e9396 : Expr := (Expr.lam e9394 e9395)
private abbrev e9397 : Expr := (Expr.app e9396 e9392)
private abbrev e9398 : Expr := (Expr.app e9327 e56)
private abbrev e9399 : Expr := (Expr.app e1293 e6792)
private abbrev e9400 : Expr := (Expr.app e32 e9399)
private abbrev e9401 : Expr := (Expr.lam e1292 e9400)
private abbrev e9402 : Expr := (Expr.lam e1 e9401)
private abbrev e9403 : Expr := (Expr.app e9402 e56)
private abbrev e9404 : Expr := (Expr.lam e7971 e9400)
private abbrev e9405 : Expr := (Expr.app e9404 e7949)
private abbrev e9406 : Expr := (Expr.app e8134 e6792)
private abbrev e9407 : Expr := (Expr.app e32 e9406)
private abbrev e9408 : Expr := (Expr.app e7889 e6792)
private abbrev e9409 : Expr := (Expr.app e8151 e6792)
private abbrev e9410 : Expr := (Expr.app e8161 e6792)
private abbrev e9411 : Expr := (Expr.app e9291 e612)
private abbrev e9412 : Expr := (Expr.app e9411 e1290)
private abbrev e9413 : Expr := (Expr.app e9412 e1298)
private abbrev e9414 : Expr := (Expr.app e9413 e7836)
private abbrev e9415 : Expr := (Expr.app e9296 e612)
private abbrev e9416 : Expr := (Expr.app e9415 e1290)
private abbrev e9417 : Expr := (Expr.app e9416 e1298)
private abbrev e9418 : Expr := (Expr.app e9417 e7836)
private abbrev e9419 : Expr := (Expr.app e9314 e612)
private abbrev e9420 : Expr := (Expr.app e9305 e612)
private abbrev e9421 : Expr := (Expr.app e9420 e9307)
private abbrev e9422 : Expr := (Expr.app e9421 e9310)
private abbrev e9423 : Expr := (Expr.lam e8010 e9422)
private abbrev e9424 : Expr := (Expr.lam e8006 e9423)
private abbrev e9425 : Expr := (Expr.app e9424 e1290)
private abbrev e9426 : Expr := (Expr.app e9420 e9322)
private abbrev e9427 : Expr := (Expr.app e9426 e9310)
private abbrev e9428 : Expr := (Expr.lam e8010 e9427)
private abbrev e9429 : Expr := (Expr.app e9428 e1298)
private abbrev e9430 : Expr := (Expr.app e9426 e9329)
private abbrev e9431 : Expr := (Expr.app e9430 e7836)
private abbrev e9432 : Expr := (Expr.app e9332 e612)
private abbrev e9433 : Expr := (Expr.app e9432 e9322)
private abbrev e9434 : Expr := (Expr.app e9433 e9329)
private abbrev e9435 : Expr := (Expr.app e9434 e7836)
private abbrev e9436 : Expr := (Expr.app e9349 e612)
private abbrev e9437 : Expr := (Expr.app e9345 e612)
private abbrev e9438 : Expr := (Expr.lam e9339 e9437)
private abbrev e9439 : Expr := (Expr.lam e9337 e9438)
private abbrev e9440 : Expr := (Expr.app e9439 e9322)
private abbrev e9441 : Expr := (Expr.app e9356 e612)
private abbrev e9442 : Expr := (Expr.lam e9339 e9441)
private abbrev e9443 : Expr := (Expr.app e9442 e9329)
private abbrev e9444 : Expr := (Expr.app e9363 e612)
private abbrev e9445 : Expr := (Expr.app e8140 e9304)
private abbrev e9446 : Expr := (Expr.app e9445 e9322)
private abbrev e9447 : Expr := (Expr.app e9446 e9362)
private abbrev e9448 : Expr := (Expr.lam e9371 e7)
private abbrev e9449 : Expr := (Expr.lam e9337 e9448)
private abbrev e9450 : Expr := (Expr.app e9449 e9322)
private abbrev e9451 : Expr := (Expr.lam e9371 e9322)
private abbrev e9452 : Expr := (Expr.app e9451 e9362)
private abbrev e9453 : Expr := (Expr.lam e1288 e6792)
private abbrev e9454 : Expr := (Expr.app e9453 e7836)
private abbrev e9202 : Expr := (Expr.app e9201 e9160)
private abbrev e9203 : Expr := (Expr.app e9111 e9202)
private abbrev e9116 : Expr := (Expr.app e9115 e5)
private abbrev e9161 : Expr := (Expr.app e9116 e9160)
private abbrev e9162 : Expr := (Expr.app e9111 e9161)
private abbrev e9163 : Expr := (Expr.lam e9105 e9162)
private abbrev e9164 : Expr := (Expr.app e9108 e9163)
private abbrev e9122 : Expr := (Expr.lam e9121 e9102)
private abbrev e9455 : Expr := (Expr.fvar 6 e9121)
private abbrev e9165 : Expr := (Expr.app e9164 e9122)
private abbrev e9166 : Expr := (Expr.app e41 e9165)
private abbrev e9167 : Expr := (Expr.app e9166 e4522)
private abbrev e1957 : Expr := (Expr.const 1133 [])
private abbrev e9456 : Expr := (Expr.pi e9198 e9)
private abbrev e8841 : Expr := (Expr.app e4523 e7)
private abbrev e8865 : Expr := (Expr.app e117 e8841)
private abbrev e8866 : Expr := (Expr.app e4523 e8)
private abbrev e9457 : Expr := (Expr.app e4523 e127)
private abbrev e9458 : Expr := (Expr.app e209 e9457)
private abbrev e9459 : Expr := (Expr.app e9458 e133)
private abbrev e9460 : Expr := (Expr.app e9459 e5)
private abbrev e9461 : Expr := (Expr.app e8 e9460)
private abbrev e9462 : Expr := (Expr.pi e8866 e9461)
private abbrev e9463 : Expr := (Expr.app e193 e9457)
private abbrev e9464 : Expr := (Expr.app e4523 e132)
private abbrev e9465 : Expr := (Expr.app e209 e9464)
private abbrev e9466 : Expr := (Expr.app e9465 e128)
private abbrev e9467 : Expr := (Expr.app e9466 e5)
private abbrev e9468 : Expr := (Expr.app e127 e9467)
private abbrev e9469 : Expr := (Expr.pi e9463 e9468)
private abbrev e9470 : Expr := (Expr.pi e9469 e147)
private abbrev e9471 : Expr := (Expr.pi e9462 e9470)
private abbrev e9472 : Expr := (Expr.pi e8865 e9471)
private abbrev e9473 : Expr := (Expr.pi e9456 e9472)
private abbrev e9474 : Expr := (Expr.pi e1 e9473)
private abbrev e8863 : Expr := (Expr.app e1957 e4522)
private abbrev e9475 : Expr := (Expr.pi e9127 e9)
private abbrev e9476 : Expr := (Expr.app e209 e9105)
private abbrev e9477 : Expr := (Expr.app e9476 e133)
private abbrev e9478 : Expr := (Expr.app e9477 e5)
private abbrev e9479 : Expr := (Expr.app e8 e9478)
private abbrev e9480 : Expr := (Expr.pi e9105 e9479)
private abbrev e9481 : Expr := (Expr.app e9476 e128)
private abbrev e9482 : Expr := (Expr.app e9481 e5)
private abbrev e9483 : Expr := (Expr.app e127 e9482)
private abbrev e9484 : Expr := (Expr.pi e9121 e9483)
private abbrev e9485 : Expr := (Expr.pi e9484 e147)
private abbrev e9486 : Expr := (Expr.pi e9480 e9485)
private abbrev e9487 : Expr := (Expr.pi e9127 e9486)
private abbrev e9488 : Expr := (Expr.pi e9475 e9487)
private abbrev e9126 : Expr := (Expr.app e8863 e9102)
private abbrev e9489 : Expr := (Expr.fvar 7 e9127)
private abbrev e9490 : Expr := (Expr.app e9106 e9489)
private abbrev e9491 : Expr := (Expr.app e9490 e9163)
private abbrev e9492 : Expr := (Expr.app e9491 e9122)
private abbrev e9493 : Expr := (Expr.app e41 e9492)
private abbrev e9494 : Expr := (Expr.app e9493 e4522)
private abbrev e9128 : Expr := (Expr.app e9106 e5)
private abbrev e9168 : Expr := (Expr.app e9128 e9163)
private abbrev e9169 : Expr := (Expr.app e9168 e9122)
private abbrev e9170 : Expr := (Expr.app e41 e9169)
private abbrev e9171 : Expr := (Expr.app e9170 e4522)
private abbrev e9172 : Expr := (Expr.lam e9127 e9171)
private abbrev e9495 : Expr := (Expr.app e9172 e9478)
private abbrev e9496 : Expr := (Expr.pi e9105 e9495)
private abbrev e9497 : Expr := (Expr.app e9172 e9482)
private abbrev e9498 : Expr := (Expr.pi e9121 e9497)
private abbrev e9499 : Expr := (Expr.app e9172 e8)
private abbrev e9500 : Expr := (Expr.pi e9498 e9499)
private abbrev e9501 : Expr := (Expr.pi e9496 e9500)
private abbrev e9502 : Expr := (Expr.pi e9127 e9501)
private abbrev e9173 : Expr := (Expr.app e9126 e9172)
private abbrev e9503 : Expr := (Expr.app e9172 e9107)
private abbrev e9504 : Expr := (Expr.pi e9498 e9503)
private abbrev e9505 : Expr := (Expr.pi e9496 e9504)
private abbrev e9174 : Expr := (Expr.app e9173 e9107)
private abbrev e9093 : Expr := (Expr.fvar 4 e8988)
private abbrev e9511 : Expr := (Expr.app e9111 e5)
private abbrev e9512 : Expr := (Expr.app e41 e9511)
private abbrev e9513 : Expr := (Expr.app e9512 e4522)
private abbrev e9514 : Expr := (Expr.pi e9232 e9513)
private abbrev e9139 : Expr := (Expr.app e9093 e9110)
private abbrev e9515 : Expr := (Expr.app e1690 e9105)
private abbrev e9516 : Expr := (Expr.app e9515 e5)
private abbrev e9517 : Expr := (Expr.app e201 e9516)
private abbrev e9518 : Expr := (Expr.app e9517 e9105)
private abbrev e9519 : Expr := (Expr.pi e9127 e9518)
private abbrev e9140 : Expr := (Expr.app e1702 e9105)
private abbrev e1989 : Expr := (Expr.const 1109 [])
private abbrev e9520 : Expr := (Expr.pi e9105 e9127)
private abbrev e9141 : Expr := (Expr.app e1989 e9105)
private abbrev e9506 : Expr := (Expr.app e9141 e9200)
private abbrev e9521 : Expr := (Expr.app e9515 e9506)
private abbrev e9522 : Expr := (Expr.app e201 e9521)
private abbrev e9523 : Expr := (Expr.app e9522 e9105)
private abbrev e9507 : Expr := (Expr.app e9140 e9506)
private abbrev e9524 : Expr := (Expr.app e200 e9521)
private abbrev e9525 : Expr := (Expr.app e9524 e9105)
private abbrev e9526 : Expr := (Expr.app e4566 e9102)
private abbrev e9527 : Expr := (Expr.app e4579 e9102)
private abbrev e9528 : Expr := (Expr.app e187 e9521)
private abbrev e9529 : Expr := (Expr.app e9528 e5)
private abbrev e9530 : Expr := (Expr.app e9529 e195)
private abbrev e9531 : Expr := (Expr.app e9530 e197)
private abbrev e9532 : Expr := (Expr.lam e9 e9531)
private abbrev e9533 : Expr := (Expr.app e9532 e9105)
private abbrev e9534 : Expr := (Expr.app e9528 e9105)
private abbrev e9535 : Expr := (Expr.app e9534 e195)
private abbrev e9536 : Expr := (Expr.app e9535 e197)
private abbrev e9537 : Expr := (Expr.app e4581 e9102)
private abbrev e9538 : Expr := (Expr.app e4594 e9521)
private abbrev e9539 : Expr := (Expr.app e9538 e9105)
private abbrev e9540 : Expr := (Expr.app e9539 e195)
private abbrev e9541 : Expr := (Expr.app e9540 e197)
private abbrev e9542 : Expr := (Expr.app e4615 e9521)
private abbrev e9543 : Expr := (Expr.app e4608 e9521)
private abbrev e9544 : Expr := (Expr.app e9543 e175)
private abbrev e9545 : Expr := (Expr.app e9544 e177)
private abbrev e9546 : Expr := (Expr.lam e4604 e9545)
private abbrev e9547 : Expr := (Expr.lam e4601 e9546)
private abbrev e9548 : Expr := (Expr.lam e9 e9547)
private abbrev e9549 : Expr := (Expr.app e9548 e9105)
private abbrev e9550 : Expr := (Expr.app e4605 e9105)
private abbrev e9551 : Expr := (Expr.lam e122 e9550)
private abbrev e9552 : Expr := (Expr.app e4584 e9551)
private abbrev e9553 : Expr := (Expr.app e9552 e9521)
private abbrev e9554 : Expr := (Expr.app e7 e9105)
private abbrev e9555 : Expr := (Expr.app e9553 e9554)
private abbrev e9556 : Expr := (Expr.app e5 e9105)
private abbrev e9557 : Expr := (Expr.app e9555 e9556)
private abbrev e9558 : Expr := (Expr.lam e4604 e9557)
private abbrev e9559 : Expr := (Expr.lam e4601 e9558)
private abbrev e9560 : Expr := (Expr.app e9559 e195)
private abbrev e9561 : Expr := (Expr.app e195 e9105)
private abbrev e9562 : Expr := (Expr.app e9553 e9561)
private abbrev e9563 : Expr := (Expr.app e9562 e9556)
private abbrev e9564 : Expr := (Expr.lam e4604 e9563)
private abbrev e9565 : Expr := (Expr.app e9564 e197)
private abbrev e9566 : Expr := (Expr.app e197 e9105)
private abbrev e9567 : Expr := (Expr.app e9562 e9566)
private abbrev e9568 : Expr := (Expr.app e4650 e9551)
private abbrev e9569 : Expr := (Expr.app e9568 e9521)
private abbrev e9570 : Expr := (Expr.app e9569 e9561)
private abbrev e9571 : Expr := (Expr.app e9570 e9566)
private abbrev e9572 : Expr := (Expr.app e9551 e128)
private abbrev e9573 : Expr := (Expr.app e9551 e133)
private abbrev e9574 : Expr := (Expr.app e1592 e9551)
private abbrev e9575 : Expr := (Expr.app e9574 e7)
private abbrev e9576 : Expr := (Expr.app e9575 e5)
private abbrev e9577 : Expr := (Expr.app e9576 e8)
private abbrev e9578 : Expr := (Expr.lam e9573 e9577)
private abbrev e9579 : Expr := (Expr.lam e9572 e9578)
private abbrev e9580 : Expr := (Expr.lam e122 e9579)
private abbrev e9581 : Expr := (Expr.app e9580 e9521)
private abbrev e9582 : Expr := (Expr.app e9576 e9521)
private abbrev e9583 : Expr := (Expr.lam e9573 e9582)
private abbrev e9584 : Expr := (Expr.lam e9572 e9583)
private abbrev e9585 : Expr := (Expr.app e9584 e9561)
private abbrev e9586 : Expr := (Expr.app e9574 e9561)
private abbrev e9587 : Expr := (Expr.app e9586 e5)
private abbrev e9588 : Expr := (Expr.app e9587 e9521)
private abbrev e9589 : Expr := (Expr.lam e9573 e9588)
private abbrev e9590 : Expr := (Expr.app e9589 e9566)
private abbrev e9591 : Expr := (Expr.app e9586 e9566)
private abbrev e9592 : Expr := (Expr.app e9591 e9521)
private abbrev e9593 : Expr := (Expr.app e1689 e9105)
private abbrev e9594 : Expr := (Expr.app e9593 e9506)
private abbrev e9595 : Expr := (Expr.lam e9127 e1687)
private abbrev e9596 : Expr := (Expr.app e9595 e9506)
private abbrev e9597 : Expr := (Expr.proj 162 0 e9506)
private abbrev e9598 : Expr := (Expr.app e465 e9105)
private abbrev e9599 : Expr := (Expr.app e9598 e9200)
private abbrev e9600 : Expr := (Expr.lam e9105 e9478)
private abbrev e9601 : Expr := (Expr.app e9600 e9200)
private abbrev e9602 : Expr := (Expr.app e9477 e9200)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e9603 : Expr := (Expr.app e4679 e9551)
private abbrev e9604 : Expr := (Expr.app e9603 e9561)
private abbrev e9605 : Expr := (Expr.app e9604 e9566)
private abbrev e9606 : Expr := (Expr.lam e9573 e5)
private abbrev e9607 : Expr := (Expr.lam e9572 e9606)
private abbrev e9608 : Expr := (Expr.app e9607 e9561)
private abbrev e9609 : Expr := (Expr.app e9606 e9566)
private abbrev e9508 : Expr := (Expr.app e9115 e9507)
private abbrev e9509 : Expr := (Expr.app e9508 e9160)
private abbrev e9610 : Expr := (Expr.app e9111 e9509)
private abbrev e9611 : Expr := (Expr.app e41 e9610)
private abbrev e9612 : Expr := (Expr.app e9611 e4522)
private abbrev e9510 : Expr := (Expr.app e9139 e9509)
private abbrev e9142 : Expr := (Expr.app e9141 e5)
private abbrev e9143 : Expr := (Expr.app e9140 e9142)
private abbrev e9144 : Expr := (Expr.app e9115 e9143)
private abbrev e9175 : Expr := (Expr.app e9144 e9160)
private abbrev e9613 : Expr := (Expr.app e9111 e9175)
private abbrev e9614 : Expr := (Expr.app e41 e9613)
private abbrev e9615 : Expr := (Expr.app e9614 e4522)
private abbrev e9616 : Expr := (Expr.pi e9105 e9615)
private abbrev e9176 : Expr := (Expr.app e9139 e9175)
private abbrev e9177 : Expr := (Expr.lam e9105 e9176)
private abbrev e9618 : Expr := (Expr.app e9106 e9602)
private abbrev e9619 : Expr := (Expr.app e9618 e9163)
private abbrev e9620 : Expr := (Expr.app e9619 e9122)
private abbrev e9621 : Expr := (Expr.app e41 e9620)
private abbrev e9622 : Expr := (Expr.app e9621 e4522)
private abbrev e9617 : Expr := (Expr.app e9172 e9602)
private abbrev e9623 : Expr := (Expr.app e4391 e9620)
private abbrev e9624 : Expr := (Expr.app e9623 e4522)
private abbrev e9625 : Expr := (Expr.app e4391 e9610)
private abbrev e9626 : Expr := (Expr.app e9625 e4522)
private abbrev e9627 : Expr := (Expr.app e4396 e9610)
private abbrev e9628 : Expr := (Expr.app e9627 e4522)
private abbrev e9629 : Expr := (Expr.app e4396 e9620)
private abbrev e9630 : Expr := (Expr.app e9629 e4522)
private abbrev e9631 : Expr := (Expr.app e38 e9620)
private abbrev e9632 : Expr := (Expr.app e9631 e4522)
private abbrev e9633 : Expr := (Expr.app e38 e9610)
private abbrev e9634 : Expr := (Expr.app e9633 e4522)
private abbrev e9635 : Expr := (Expr.app e1889 e4522)
private abbrev e9636 : Expr := (Expr.app e9635 e8793)
private abbrev e9637 : Expr := (Expr.app e9636 e6792)
private abbrev e9638 : Expr := (Expr.app e9637 e9110)
private abbrev e9639 : Expr := (Expr.app e9638 e9509)
private abbrev e9640 : Expr := (Expr.app e1879 e4522)
private abbrev e9641 : Expr := (Expr.app e9640 e127)
private abbrev e9642 : Expr := (Expr.app e1495 e9641)
private abbrev e9643 : Expr := (Expr.app e9642 e7)
private abbrev e9644 : Expr := (Expr.app e9643 e5)
private abbrev e9645 : Expr := (Expr.lam e741 e9644)
private abbrev e9646 : Expr := (Expr.lam e1 e9645)
private abbrev e9647 : Expr := (Expr.lam e1 e9646)
private abbrev e9648 : Expr := (Expr.lam e8782 e9647)
private abbrev e9649 : Expr := (Expr.app e9648 e8793)
private abbrev e9650 : Expr := (Expr.app e9640 e8793)
private abbrev e9651 : Expr := (Expr.app e1495 e9650)
private abbrev e9652 : Expr := (Expr.app e9651 e7)
private abbrev e9653 : Expr := (Expr.app e9652 e5)
private abbrev e9654 : Expr := (Expr.lam e741 e9653)
private abbrev e9655 : Expr := (Expr.lam e1 e9654)
private abbrev e9656 : Expr := (Expr.lam e1 e9655)
private abbrev e9657 : Expr := (Expr.app e9656 e6792)
private abbrev e9658 : Expr := (Expr.app e1494 e6792)
private abbrev e9659 : Expr := (Expr.app e9658 e9650)
private abbrev e9660 : Expr := (Expr.app e9659 e7)
private abbrev e9661 : Expr := (Expr.app e9660 e5)
private abbrev e9662 : Expr := (Expr.lam e8981 e9661)
private abbrev e9663 : Expr := (Expr.lam e1 e9662)
private abbrev e9664 : Expr := (Expr.app e9663 e9110)
private abbrev e9665 : Expr := (Expr.app e9659 e9110)
private abbrev e9666 : Expr := (Expr.app e9665 e5)
private abbrev e9667 : Expr := (Expr.lam e9232 e9666)
private abbrev e9668 : Expr := (Expr.app e9667 e9509)
private abbrev e9669 : Expr := (Expr.app e9665 e9509)
private abbrev e9670 : Expr := (Expr.app e7802 e1493)
private abbrev e9671 : Expr := (Expr.app e9670 e6792)
private abbrev e9672 : Expr := (Expr.app e9671 e9650)
private abbrev e9673 : Expr := (Expr.app e9672 e9110)
private abbrev e9674 : Expr := (Expr.app e9673 e9509)
private abbrev e9675 : Expr := (Expr.app e1493 e7)
private abbrev e9676 : Expr := (Expr.pi e1497 e9675)
private abbrev e9677 : Expr := (Expr.pi e1 e9676)
private abbrev e9678 : Expr := (Expr.app e7795 e1493)
private abbrev e9679 : Expr := (Expr.app e9678 e7)
private abbrev e9680 : Expr := (Expr.app e9679 e5)
private abbrev e9681 : Expr := (Expr.proj 7 0 e9680)
private abbrev e9682 : Expr := (Expr.lam e9677 e9681)
private abbrev e9683 : Expr := (Expr.lam e1 e9682)
private abbrev e9684 : Expr := (Expr.app e9683 e6792)
private abbrev e9685 : Expr := (Expr.app e9678 e6792)
private abbrev e9686 : Expr := (Expr.app e9685 e5)
private abbrev e9687 : Expr := (Expr.proj 7 0 e9686)
private abbrev e9688 : Expr := (Expr.lam e9677 e9687)
private abbrev e9689 : Expr := (Expr.app e9688 e9650)
private abbrev e9690 : Expr := (Expr.app e9685 e9650)
private abbrev e9691 : Expr := (Expr.proj 7 0 e9690)
private abbrev e9692 : Expr := (Expr.app e9691 e9110)
private abbrev e9693 : Expr := (Expr.app e9692 e9509)
private abbrev e9694 : Expr := (Expr.app e4584 e1683)
private abbrev e9695 : Expr := (Expr.app e9694 e1692)
private abbrev e9696 : Expr := (Expr.app e9695 e5)
private abbrev e9697 : Expr := (Expr.app e9696 e7)
private abbrev e9698 : Expr := (Expr.app e9697 e1704)
private abbrev e9699 : Expr := (Expr.lam e1676 e9698)
private abbrev e9700 : Expr := (Expr.lam e1675 e9699)
private abbrev e9701 : Expr := (Expr.lam e118 e9700)
private abbrev e9702 : Expr := (Expr.lam e9 e9701)
private abbrev e9703 : Expr := (Expr.lam e0 e9702)
private abbrev e9704 : Expr := (Expr.app e9703 e1)
private abbrev e9705 : Expr := (Expr.app e9704 e9105)
private abbrev e9706 : Expr := (Expr.app e9705 e9602)
private abbrev e9707 : Expr := (Expr.app e9706 e9163)
private abbrev e9708 : Expr := (Expr.app e9707 e9122)
private abbrev e9709 : Expr := (Expr.pi e236 e1)
private abbrev e9710 : Expr := (Expr.lam e122 e9709)
private abbrev e9711 : Expr := (Expr.app e4584 e9710)
private abbrev e9712 : Expr := (Expr.app e9711 e1692)
private abbrev e9713 : Expr := (Expr.app e9712 e5)
private abbrev e9714 : Expr := (Expr.app e9713 e7)
private abbrev e9715 : Expr := (Expr.app e9714 e1704)
private abbrev e9716 : Expr := (Expr.lam e9188 e9715)
private abbrev e9717 : Expr := (Expr.lam e9187 e9716)
private abbrev e9718 : Expr := (Expr.lam e118 e9717)
private abbrev e9719 : Expr := (Expr.lam e9 e9718)
private abbrev e9720 : Expr := (Expr.app e9719 e9105)
private abbrev e9721 : Expr := (Expr.app e202 e9105)
private abbrev e9722 : Expr := (Expr.pi e9721 e1)
private abbrev e9723 : Expr := (Expr.lam e122 e9722)
private abbrev e9724 : Expr := (Expr.app e4584 e9723)
private abbrev e9725 : Expr := (Expr.app e9515 e8)
private abbrev e9726 : Expr := (Expr.app e9724 e9725)
private abbrev e9727 : Expr := (Expr.app e9726 e5)
private abbrev e9728 : Expr := (Expr.app e9727 e7)
private abbrev e9729 : Expr := (Expr.app e9140 e8)
private abbrev e9730 : Expr := (Expr.app e9728 e9729)
private abbrev e9731 : Expr := (Expr.lam e9194 e9730)
private abbrev e9732 : Expr := (Expr.lam e9193 e9731)
private abbrev e9733 : Expr := (Expr.lam e9127 e9732)
private abbrev e9734 : Expr := (Expr.app e9733 e9602)
private abbrev e9735 : Expr := (Expr.app e9515 e9602)
private abbrev e9736 : Expr := (Expr.app e9724 e9735)
private abbrev e9737 : Expr := (Expr.app e9736 e5)
private abbrev e9738 : Expr := (Expr.app e9737 e7)
private abbrev e9739 : Expr := (Expr.app e9140 e9602)
private abbrev e9740 : Expr := (Expr.app e9738 e9739)
private abbrev e9741 : Expr := (Expr.lam e9194 e9740)
private abbrev e9742 : Expr := (Expr.lam e9193 e9741)
private abbrev e9743 : Expr := (Expr.app e9742 e9163)
private abbrev e9744 : Expr := (Expr.app e9737 e9163)
private abbrev e9745 : Expr := (Expr.app e9744 e9739)
private abbrev e9746 : Expr := (Expr.lam e9194 e9745)
private abbrev e9747 : Expr := (Expr.app e9746 e9122)
private abbrev e9748 : Expr := (Expr.app e9736 e9122)
private abbrev e9749 : Expr := (Expr.app e9748 e9163)
private abbrev e9750 : Expr := (Expr.app e9749 e9739)
private abbrev e9751 : Expr := (Expr.app e4650 e9723)
private abbrev e9752 : Expr := (Expr.app e9751 e9735)
private abbrev e9753 : Expr := (Expr.app e9752 e9122)
private abbrev e9754 : Expr := (Expr.app e9753 e9163)
private abbrev e9755 : Expr := (Expr.app e9754 e9739)
private abbrev e9756 : Expr := (Expr.app e9723 e128)
private abbrev e9757 : Expr := (Expr.app e9723 e133)
private abbrev e9758 : Expr := (Expr.app e1592 e9723)
private abbrev e9759 : Expr := (Expr.app e9758 e7)
private abbrev e9760 : Expr := (Expr.app e9759 e5)
private abbrev e9761 : Expr := (Expr.app e9760 e8)
private abbrev e9762 : Expr := (Expr.lam e9757 e9761)
private abbrev e9763 : Expr := (Expr.lam e9756 e9762)
private abbrev e9764 : Expr := (Expr.lam e122 e9763)
private abbrev e9765 : Expr := (Expr.app e9764 e9735)
private abbrev e9766 : Expr := (Expr.app e9760 e9735)
private abbrev e9767 : Expr := (Expr.lam e9757 e9766)
private abbrev e9768 : Expr := (Expr.lam e9756 e9767)
private abbrev e9769 : Expr := (Expr.app e9768 e9122)
private abbrev e9770 : Expr := (Expr.app e9758 e9122)
private abbrev e9771 : Expr := (Expr.app e9770 e5)
private abbrev e9772 : Expr := (Expr.app e9771 e9735)
private abbrev e9773 : Expr := (Expr.lam e9757 e9772)
private abbrev e9774 : Expr := (Expr.app e9773 e9163)
private abbrev e9775 : Expr := (Expr.app e9770 e9163)
private abbrev e9776 : Expr := (Expr.app e9775 e9735)
private abbrev e9777 : Expr := (Expr.app e9593 e9602)
private abbrev e9778 : Expr := (Expr.app e9595 e9602)
private abbrev e9779 : Expr := (Expr.proj 162 0 e9602)
private abbrev e9780 : Expr := (Expr.app e4679 e9723)
private abbrev e9781 : Expr := (Expr.app e9780 e9122)
private abbrev e9782 : Expr := (Expr.app e9781 e9163)
private abbrev e9783 : Expr := (Expr.lam e9757 e5)
private abbrev e9784 : Expr := (Expr.lam e9756 e9783)
private abbrev e9785 : Expr := (Expr.app e9784 e9122)
private abbrev e9786 : Expr := (Expr.app e9783 e9163)
private abbrev e9787 : Expr := (Expr.app e9163 e9739)
private abbrev e9788 : Expr := (Expr.app e9115 e9739)
private abbrev e9789 : Expr := (Expr.app e9788 e9160)
private abbrev e9790 : Expr := (Expr.app e9111 e9789)
private abbrev e9791 : Expr := (Expr.app e9638 e9789)
private abbrev e9792 : Expr := (Expr.app e9667 e9789)
private abbrev e9793 : Expr := (Expr.app e9665 e9789)
private abbrev e9794 : Expr := (Expr.app e9673 e9789)
private abbrev e9795 : Expr := (Expr.app e9692 e9789)
private abbrev e9796 : Expr := (Expr.app e7855 e1493)
private abbrev e9797 : Expr := (Expr.app e9796 e6792)
private abbrev e9798 : Expr := (Expr.app e9797 e9650)
private abbrev e9799 : Expr := (Expr.app e1493 e5)
private abbrev e9800 : Expr := (Expr.app e7826 e9799)
private abbrev e9801 : Expr := (Expr.app e9800 e1497)
private abbrev e9802 : Expr := (Expr.lam e1 e9801)
private abbrev e9803 : Expr := (Expr.app e7825 e9802)
private abbrev e9804 : Expr := (Expr.app e1493 e612)
private abbrev e9805 : Expr := (Expr.app e7833 e9804)
private abbrev e9806 : Expr := (Expr.app e9805 e7486)
private abbrev e9807 : Expr := (Expr.app e9806 e7837)
private abbrev e9808 : Expr := (Expr.app e9807 e7836)
private abbrev e9809 : Expr := (Expr.app e9803 e9808)
private abbrev e9810 : Expr := (Expr.app e1493 e33)
private abbrev e9811 : Expr := (Expr.app e7833 e9810)
private abbrev e9812 : Expr := (Expr.app e7826 e9675)
private abbrev e9813 : Expr := (Expr.app e9812 e1666)
private abbrev e9814 : Expr := (Expr.app e9811 e9813)
private abbrev e9815 : Expr := (Expr.app e9814 e1226)
private abbrev e9816 : Expr := (Expr.app e9815 e5)
private abbrev e9817 : Expr := (Expr.lam e9801 e9816)
private abbrev e9818 : Expr := (Expr.lam e1 e9817)
private abbrev e9819 : Expr := (Expr.app e9809 e9818)
private abbrev e9820 : Expr := (Expr.app e9819 e7)
private abbrev e9821 : Expr := (Expr.lam e9677 e9820)
private abbrev e9822 : Expr := (Expr.lam e1 e9821)
private abbrev e9823 : Expr := (Expr.app e9822 e6792)
private abbrev e9824 : Expr := (Expr.app e9819 e6792)
private abbrev e9825 : Expr := (Expr.lam e9677 e9824)
private abbrev e9826 : Expr := (Expr.app e9825 e9650)
private abbrev e9827 : Expr := (Expr.app e9650 e612)
private abbrev e9828 : Expr := (Expr.app e9827 e7836)
private abbrev e9829 : Expr := (Expr.app e9806 e9828)
private abbrev e9830 : Expr := (Expr.app e9829 e7836)
private abbrev e9831 : Expr := (Expr.app e9803 e9830)
private abbrev e9832 : Expr := (Expr.app e9650 e33)
private abbrev e9833 : Expr := (Expr.app e9832 e5)
private abbrev e9834 : Expr := (Expr.app e9814 e9833)
private abbrev e9835 : Expr := (Expr.app e9834 e5)
private abbrev e9836 : Expr := (Expr.lam e9801 e9835)
private abbrev e9837 : Expr := (Expr.lam e1 e9836)
private abbrev e9838 : Expr := (Expr.app e9831 e9837)
private abbrev e9839 : Expr := (Expr.app e9838 e6792)
private abbrev e9178 : Expr := (Expr.app e9174 e9177)
private abbrev e1998 : Expr := (Expr.const 1132 [])
private abbrev e9847 : Expr := (Expr.app e193 e6592)
private abbrev e9848 : Expr := (Expr.app e658 e4522)
private abbrev e9849 : Expr := (Expr.pi e9847 e9848)
private abbrev e9850 : Expr := (Expr.pi e1 e9849)
private abbrev e8899 : Expr := (Expr.app e1998 e4522)
private abbrev e2000 : Expr := (Expr.const 1110 [])
private abbrev e9851 : Expr := (Expr.pi e9121 e9127)
private abbrev e9149 : Expr := (Expr.app e2000 e9105)
private abbrev e9840 : Expr := (Expr.fvar 7 e9121)
private abbrev e9841 : Expr := (Expr.app e9149 e9840)
private abbrev e9842 : Expr := (Expr.app e9106 e9841)
private abbrev e9843 : Expr := (Expr.app e9842 e9163)
private abbrev e9844 : Expr := (Expr.app e9843 e9122)
private abbrev e9852 : Expr := (Expr.app e4523 e9844)
private abbrev e9853 : Expr := (Expr.app e193 e9852)
private abbrev e9854 : Expr := (Expr.app e41 e9844)
private abbrev e9855 : Expr := (Expr.app e9854 e4522)
private abbrev e9856 : Expr := (Expr.pi e9853 e9855)
private abbrev e9845 : Expr := (Expr.app e8899 e9844)
private abbrev e9857 : Expr := (Expr.app e4566 e9844)
private abbrev e9858 : Expr := (Expr.app e4579 e9844)
private abbrev e9859 : Expr := (Expr.app e4581 e9844)
private abbrev e9860 : Expr := (Expr.app e9705 e9841)
private abbrev e9861 : Expr := (Expr.app e9860 e9163)
private abbrev e9862 : Expr := (Expr.app e9861 e9122)
private abbrev e9863 : Expr := (Expr.app e9733 e9841)
private abbrev e9864 : Expr := (Expr.app e9515 e9841)
private abbrev e9865 : Expr := (Expr.app e9724 e9864)
private abbrev e9866 : Expr := (Expr.app e9865 e5)
private abbrev e9867 : Expr := (Expr.app e9866 e7)
private abbrev e9868 : Expr := (Expr.app e9140 e9841)
private abbrev e9869 : Expr := (Expr.app e9867 e9868)
private abbrev e9870 : Expr := (Expr.lam e9194 e9869)
private abbrev e9871 : Expr := (Expr.lam e9193 e9870)
private abbrev e9872 : Expr := (Expr.app e9871 e9163)
private abbrev e9873 : Expr := (Expr.app e9866 e9163)
private abbrev e9874 : Expr := (Expr.app e9873 e9868)
private abbrev e9875 : Expr := (Expr.lam e9194 e9874)
private abbrev e9876 : Expr := (Expr.app e9875 e9122)
private abbrev e9877 : Expr := (Expr.app e9865 e9122)
private abbrev e9878 : Expr := (Expr.app e9877 e9163)
private abbrev e9879 : Expr := (Expr.app e9878 e9868)
private abbrev e9880 : Expr := (Expr.app e9751 e9864)
private abbrev e9881 : Expr := (Expr.app e9880 e9122)
private abbrev e9882 : Expr := (Expr.app e9881 e9163)
private abbrev e9883 : Expr := (Expr.app e9882 e9868)
private abbrev e9884 : Expr := (Expr.app e9764 e9864)
private abbrev e9885 : Expr := (Expr.app e9760 e9864)
private abbrev e9886 : Expr := (Expr.lam e9757 e9885)
private abbrev e9887 : Expr := (Expr.lam e9756 e9886)
private abbrev e9888 : Expr := (Expr.app e9887 e9122)
private abbrev e9889 : Expr := (Expr.app e9771 e9864)
private abbrev e9890 : Expr := (Expr.lam e9757 e9889)
private abbrev e9891 : Expr := (Expr.app e9890 e9163)
private abbrev e9892 : Expr := (Expr.app e9775 e9864)
private abbrev e9893 : Expr := (Expr.app e9593 e9841)
private abbrev e9894 : Expr := (Expr.app e9595 e9841)
private abbrev e9895 : Expr := (Expr.proj 162 0 e9841)
private abbrev e9896 : Expr := (Expr.app e1486 e9105)
private abbrev e9897 : Expr := (Expr.app e9896 e9840)
private abbrev e9898 : Expr := (Expr.lam e9121 e9482)
private abbrev e9899 : Expr := (Expr.app e9898 e9840)
private abbrev e9900 : Expr := (Expr.app e9481 e9840)
private abbrev e4739 : Expr := (Expr.lam e153 e7)
private abbrev e4740 : Expr := (Expr.lam e152 e4739)
private abbrev e4742 : Expr := (Expr.lam e4642 e4740)
private abbrev e9901 : Expr := (Expr.app e4742 e9723)
private abbrev e9902 : Expr := (Expr.app e9901 e9122)
private abbrev e9903 : Expr := (Expr.app e9902 e9163)
private abbrev e9904 : Expr := (Expr.lam e9757 e7)
private abbrev e9905 : Expr := (Expr.lam e9756 e9904)
private abbrev e9906 : Expr := (Expr.app e9905 e9122)
private abbrev e9907 : Expr := (Expr.lam e9757 e9122)
private abbrev e9908 : Expr := (Expr.app e9907 e9163)
private abbrev e9909 : Expr := (Expr.app e9122 e9868)
private abbrev e9846 : Expr := (Expr.app e9845 e9840)
private abbrev e9150 : Expr := (Expr.app e9149 e5)
private abbrev e9151 : Expr := (Expr.app e9106 e9150)
private abbrev e9179 : Expr := (Expr.app e9151 e9163)
private abbrev e9180 : Expr := (Expr.app e9179 e9122)
private abbrev e9910 : Expr := (Expr.app e41 e9180)
private abbrev e9911 : Expr := (Expr.app e9910 e4522)
private abbrev e9912 : Expr := (Expr.pi e9121 e9911)
private abbrev e9181 : Expr := (Expr.app e8899 e9180)
private abbrev e9182 : Expr := (Expr.app e9181 e5)
private abbrev e9183 : Expr := (Expr.lam e9121 e9182)
private abbrev e9914 : Expr := (Expr.app e9106 e9900)
private abbrev e9915 : Expr := (Expr.app e9914 e9163)
private abbrev e9916 : Expr := (Expr.app e9915 e9122)
private abbrev e9917 : Expr := (Expr.app e41 e9916)
private abbrev e9918 : Expr := (Expr.app e9917 e4522)
private abbrev e9913 : Expr := (Expr.app e9172 e9900)
private abbrev e9919 : Expr := (Expr.app e4391 e9916)
private abbrev e9920 : Expr := (Expr.app e9919 e4522)
private abbrev e9921 : Expr := (Expr.app e4391 e9844)
private abbrev e9922 : Expr := (Expr.app e9921 e4522)
private abbrev e9923 : Expr := (Expr.app e4396 e9844)
private abbrev e9924 : Expr := (Expr.app e9923 e4522)
private abbrev e9925 : Expr := (Expr.app e4396 e9916)
private abbrev e9926 : Expr := (Expr.app e9925 e4522)
private abbrev e9927 : Expr := (Expr.app e38 e9916)
private abbrev e9928 : Expr := (Expr.app e9927 e4522)
private abbrev e9929 : Expr := (Expr.app e38 e9844)
private abbrev e9930 : Expr := (Expr.app e9929 e4522)
private abbrev e9184 : Expr := (Expr.app e9178 e9183)
private abbrev e9185 : Expr := (Expr.letE e9167 e9184 e5)
private abbrev e9129 : Expr := (Expr.app e9116 e8)
private abbrev e9130 : Expr := (Expr.app e9111 e9129)
private abbrev e9131 : Expr := (Expr.lam e9105 e9130)
private abbrev e9132 : Expr := (Expr.app e9128 e9131)
private abbrev e9133 : Expr := (Expr.app e9132 e9122)
private abbrev e9134 : Expr := (Expr.app e41 e9133)
private abbrev e9135 : Expr := (Expr.app e9134 e4522)
private abbrev e9136 : Expr := (Expr.lam e9127 e9135)
private abbrev e9931 : Expr := (Expr.app e9136 e9107)
private abbrev e9932 : Expr := (Expr.pi e9104 e9931)
private abbrev e9117 : Expr := (Expr.app e9116 e7)
private abbrev e9118 : Expr := (Expr.app e9111 e9117)
private abbrev e9119 : Expr := (Expr.lam e9105 e9118)
private abbrev e9120 : Expr := (Expr.app e9108 e9119)
private abbrev e9123 : Expr := (Expr.app e9120 e9122)
private abbrev e9124 : Expr := (Expr.app e41 e9123)
private abbrev e9125 : Expr := (Expr.app e9124 e4522)
private abbrev e9137 : Expr := (Expr.app e9126 e9136)
private abbrev e9138 : Expr := (Expr.app e9137 e9107)
private abbrev e9145 : Expr := (Expr.app e9144 e7)
private abbrev e9146 : Expr := (Expr.app e9139 e9145)
private abbrev e9147 : Expr := (Expr.lam e9105 e9146)
private abbrev e9148 : Expr := (Expr.app e9138 e9147)
private abbrev e9152 : Expr := (Expr.app e9151 e9131)
private abbrev e9153 : Expr := (Expr.app e9152 e9122)
private abbrev e9154 : Expr := (Expr.app e8899 e9153)
private abbrev e9155 : Expr := (Expr.app e9154 e5)
private abbrev e9156 : Expr := (Expr.lam e9121 e9155)
private abbrev e9157 : Expr := (Expr.app e9148 e9156)
private abbrev e9158 : Expr := (Expr.letE e9125 e9157 e5)
private abbrev e9159 : Expr := (Expr.lam e9104 e9158)
private abbrev e9052 : Expr := (Expr.app e388 e6932)
private abbrev e8867 : Expr := (Expr.app e1712 e8866)
private abbrev e8868 : Expr := (Expr.app e8867 e5)
private abbrev e1967 : Expr := (Expr.app e1838 e127)
private abbrev e8871 : Expr := (Expr.app e1967 e4522)
private abbrev e9064 : Expr := (Expr.app e8982 e8871)
private abbrev e1970 : Expr := (Expr.app e1855 e127)
private abbrev e8873 : Expr := (Expr.app e1970 e4522)
private abbrev e9065 : Expr := (Expr.app e8873 e6792)
private abbrev e9066 : Expr := (Expr.app e9065 e8793)
private abbrev e9067 : Expr := (Expr.app e9066 e5)
private abbrev e9068 : Expr := (Expr.app e9067 e8)
private abbrev e9069 : Expr := (Expr.app e9064 e9068)
private abbrev e9070 : Expr := (Expr.lam e8866 e9069)
private abbrev e9071 : Expr := (Expr.app e8868 e9070)
private abbrev e8881 : Expr := (Expr.app e193 e8866)
private abbrev e8882 : Expr := (Expr.lam e8881 e127)
private abbrev e9072 : Expr := (Expr.app e9071 e8882)
private abbrev e9073 : Expr := (Expr.app e41 e9072)
private abbrev e9074 : Expr := (Expr.app e9073 e4522)
private abbrev e9075 : Expr := (Expr.lam e8865 e9074)
private abbrev e8844 : Expr := (Expr.app e8843 e7)
private abbrev e9933 : Expr := (Expr.app e9075 e8844)
private abbrev e9934 : Expr := (Expr.pi e9052 e9933)
private abbrev e9935 : Expr := (Expr.pi e1 e9934)
private abbrev e8842 : Expr := (Expr.app e1712 e8841)
private abbrev e8845 : Expr := (Expr.app e8842 e8844)
private abbrev e1940 : Expr := (Expr.app e1838 e8)
private abbrev e8848 : Expr := (Expr.app e1940 e4522)
private abbrev e9053 : Expr := (Expr.app e8982 e8848)
private abbrev e1943 : Expr := (Expr.app e1855 e8)
private abbrev e8850 : Expr := (Expr.app e1943 e4522)
private abbrev e9054 : Expr := (Expr.app e8850 e6792)
private abbrev e9055 : Expr := (Expr.app e9054 e8793)
private abbrev e9056 : Expr := (Expr.app e9055 e5)
private abbrev e9057 : Expr := (Expr.app e9056 e7)
private abbrev e9058 : Expr := (Expr.app e9053 e9057)
private abbrev e9059 : Expr := (Expr.lam e8841 e9058)
private abbrev e9060 : Expr := (Expr.app e8845 e9059)
private abbrev e8858 : Expr := (Expr.app e193 e8841)
private abbrev e8859 : Expr := (Expr.lam e8858 e8)
private abbrev e9061 : Expr := (Expr.app e9060 e8859)
private abbrev e9062 : Expr := (Expr.app e41 e9061)
private abbrev e9063 : Expr := (Expr.app e9062 e4522)
private abbrev e8864 : Expr := (Expr.app e8863 e7)
private abbrev e9076 : Expr := (Expr.app e8864 e9075)
private abbrev e9077 : Expr := (Expr.app e9076 e8844)
private abbrev e9094 : Expr := (Expr.app e9093 e8848)
private abbrev e8890 : Expr := (Expr.app e1702 e8866)
private abbrev e8891 : Expr := (Expr.app e1989 e8866)
private abbrev e8892 : Expr := (Expr.app e8891 e5)
private abbrev e8893 : Expr := (Expr.app e8890 e8892)
private abbrev e9078 : Expr := (Expr.app e9055 e8893)
private abbrev e9079 : Expr := (Expr.app e9078 e7)
private abbrev e9095 : Expr := (Expr.app e9094 e9079)
private abbrev e9096 : Expr := (Expr.lam e8841 e9095)
private abbrev e9097 : Expr := (Expr.app e9077 e9096)
private abbrev e8900 : Expr := (Expr.app e2000 e8866)
private abbrev e8901 : Expr := (Expr.app e8900 e5)
private abbrev e8902 : Expr := (Expr.app e8867 e8901)
private abbrev e9083 : Expr := (Expr.app e8902 e9070)
private abbrev e9084 : Expr := (Expr.app e9083 e8882)
private abbrev e9085 : Expr := (Expr.app e8899 e9084)
private abbrev e9086 : Expr := (Expr.app e9085 e5)
private abbrev e9087 : Expr := (Expr.lam e8858 e9086)
private abbrev e9098 : Expr := (Expr.app e9097 e9087)
private abbrev e9099 : Expr := (Expr.letE e9063 e9098 e5)
private abbrev e9100 : Expr := (Expr.lam e9052 e9099)
private abbrev e9101 : Expr := (Expr.lam e1 e9100)
private abbrev e9936 : Expr := (Expr.pi e8988 e9935)
private abbrev e8889 : Expr := (Expr.app e127 e8848)
private abbrev e9080 : Expr := (Expr.app e8889 e9079)
private abbrev e9081 : Expr := (Expr.lam e8841 e9080)
private abbrev e9082 : Expr := (Expr.app e9077 e9081)
private abbrev e9088 : Expr := (Expr.app e9082 e9087)
private abbrev e9089 : Expr := (Expr.letE e9063 e9088 e5)
private abbrev e9090 : Expr := (Expr.lam e9052 e9089)
private abbrev e9091 : Expr := (Expr.lam e1 e9090)
private abbrev e9092 : Expr := (Expr.lam e8988 e9091)
private abbrev e1931 : Expr := (Expr.app e388 e100)
private abbrev e8948 : Expr := (Expr.app e8794 e169)
private abbrev e8949 : Expr := (Expr.app e8948 e8871)
private abbrev e8874 : Expr := (Expr.app e8873 e169)
private abbrev e8950 : Expr := (Expr.app e8874 e8793)
private abbrev e8951 : Expr := (Expr.app e8950 e5)
private abbrev e8952 : Expr := (Expr.app e8951 e8)
private abbrev e8953 : Expr := (Expr.app e8949 e8952)
private abbrev e8954 : Expr := (Expr.lam e8866 e8953)
private abbrev e8955 : Expr := (Expr.app e8868 e8954)
private abbrev e8956 : Expr := (Expr.app e8955 e8882)
private abbrev e8957 : Expr := (Expr.app e41 e8956)
private abbrev e8958 : Expr := (Expr.app e8957 e4522)
private abbrev e8959 : Expr := (Expr.lam e8865 e8958)
private abbrev e9937 : Expr := (Expr.app e8959 e8844)
private abbrev e9938 : Expr := (Expr.pi e1931 e9937)
private abbrev e9939 : Expr := (Expr.pi e1 e9938)
private abbrev e9940 : Expr := (Expr.pi e8923 e9939)
private abbrev e9941 : Expr := (Expr.pi e1 e9940)
private abbrev e8937 : Expr := (Expr.app e8794 e132)
private abbrev e8938 : Expr := (Expr.app e8937 e8848)
private abbrev e8851 : Expr := (Expr.app e8850 e132)
private abbrev e8939 : Expr := (Expr.app e8851 e8793)
private abbrev e8940 : Expr := (Expr.app e8939 e5)
private abbrev e8941 : Expr := (Expr.app e8940 e7)
private abbrev e8942 : Expr := (Expr.app e8938 e8941)
private abbrev e8943 : Expr := (Expr.lam e8841 e8942)
private abbrev e8944 : Expr := (Expr.app e8845 e8943)
private abbrev e8945 : Expr := (Expr.app e8944 e8859)
private abbrev e8946 : Expr := (Expr.app e41 e8945)
private abbrev e8947 : Expr := (Expr.app e8946 e4522)
private abbrev e8960 : Expr := (Expr.app e8864 e8959)
private abbrev e8961 : Expr := (Expr.app e8960 e8844)
private abbrev e8962 : Expr := (Expr.app e8939 e8893)
private abbrev e8963 : Expr := (Expr.app e8962 e7)
private abbrev e8964 : Expr := (Expr.app e8889 e8963)
private abbrev e8965 : Expr := (Expr.lam e8841 e8964)
private abbrev e8966 : Expr := (Expr.app e8961 e8965)
private abbrev e8967 : Expr := (Expr.app e8902 e8954)
private abbrev e8968 : Expr := (Expr.app e8967 e8882)
private abbrev e8969 : Expr := (Expr.app e8899 e8968)
private abbrev e8970 : Expr := (Expr.app e8969 e5)
private abbrev e8971 : Expr := (Expr.lam e8858 e8970)
private abbrev e8972 : Expr := (Expr.app e8966 e8971)
private abbrev e8973 : Expr := (Expr.letE e8947 e8972 e5)
private abbrev e8974 : Expr := (Expr.lam e1931 e8973)
private abbrev e8975 : Expr := (Expr.lam e1 e8974)
private abbrev e8976 : Expr := (Expr.lam e8923 e8975)
private abbrev e8977 : Expr := (Expr.lam e1 e8976)
private abbrev e9942 : Expr := (Expr.app e8924 e6792)
private abbrev e9945 : Expr := (Expr.app e8794 e6932)
private abbrev e9946 : Expr := (Expr.app e9945 e7)
private abbrev e9947 : Expr := (Expr.app e9946 e5)
private abbrev e9948 : Expr := (Expr.app e41 e9947)
private abbrev e9949 : Expr := (Expr.app e9948 e4522)
private abbrev e9950 : Expr := (Expr.pi e9052 e9949)
private abbrev e9951 : Expr := (Expr.pi e1 e9950)
private abbrev e9943 : Expr := (Expr.app e8924 e6932)
private abbrev e9958 : Expr := (Expr.app e4523 e6135)
private abbrev e9960 : Expr := (Expr.app e1712 e9958)
private abbrev e9980 : Expr := (Expr.app e8843 e6135)
private abbrev e9996 : Expr := (Expr.app e9960 e9980)
private abbrev e9962 : Expr := (Expr.app e1838 e6135)
private abbrev e9963 : Expr := (Expr.app e9962 e4522)
private abbrev e9964 : Expr := (Expr.app e8982 e9963)
private abbrev e9965 : Expr := (Expr.app e1855 e6135)
private abbrev e9966 : Expr := (Expr.app e9965 e4522)
private abbrev e9967 : Expr := (Expr.app e9966 e6792)
private abbrev e9968 : Expr := (Expr.app e9967 e8793)
private abbrev e9969 : Expr := (Expr.app e9968 e5)
private abbrev e9952 : Expr := (Expr.app e8989 e6932)
private abbrev e9983 : Expr := (Expr.fvar 5 e9952)
private abbrev e9987 : Expr := (Expr.app e9969 e9983)
private abbrev e9988 : Expr := (Expr.app e9964 e9987)
private abbrev e9989 : Expr := (Expr.lam e9958 e9988)
private abbrev e9997 : Expr := (Expr.app e9996 e9989)
private abbrev e9974 : Expr := (Expr.app e193 e9958)
private abbrev e9975 : Expr := (Expr.lam e9974 e6135)
private abbrev e9998 : Expr := (Expr.app e9997 e9975)
private abbrev e9999 : Expr := (Expr.app e41 e9998)
private abbrev e10000 : Expr := (Expr.app e9999 e4522)
private abbrev e9959 : Expr := (Expr.app e117 e9958)
private abbrev e9961 : Expr := (Expr.app e9960 e5)
private abbrev e9990 : Expr := (Expr.app e9961 e9989)
private abbrev e9991 : Expr := (Expr.app e9990 e9975)
private abbrev e9992 : Expr := (Expr.app e41 e9991)
private abbrev e9993 : Expr := (Expr.app e9992 e4522)
private abbrev e9994 : Expr := (Expr.lam e9959 e9993)
private abbrev e9995 : Expr := (Expr.app e9994 e9980)
private abbrev e10001 : Expr := (Expr.app e4391 e9998)
private abbrev e10002 : Expr := (Expr.app e10001 e4522)
private abbrev e9953 : Expr := (Expr.app e9945 e6135)
private abbrev e9984 : Expr := (Expr.app e9953 e9983)
private abbrev e10003 : Expr := (Expr.app e4391 e9984)
private abbrev e9985 : Expr := (Expr.app e41 e9984)
private abbrev e10004 : Expr := (Expr.app e10003 e4522)
private abbrev e9986 : Expr := (Expr.app e9985 e4522)
private abbrev e10005 : Expr := (Expr.app e4396 e9984)
private abbrev e10006 : Expr := (Expr.app e10005 e4522)
private abbrev e10007 : Expr := (Expr.app e4396 e9998)
private abbrev e10008 : Expr := (Expr.app e10007 e4522)
private abbrev e10009 : Expr := (Expr.app e38 e9998)
private abbrev e10010 : Expr := (Expr.app e10009 e4522)
private abbrev e10011 : Expr := (Expr.app e38 e9984)
private abbrev e10012 : Expr := (Expr.app e10011 e4522)
private abbrev e10013 : Expr := (Expr.app e9636 e6932)
private abbrev e10014 : Expr := (Expr.app e10013 e6135)
private abbrev e10015 : Expr := (Expr.app e10014 e9983)
private abbrev e10016 : Expr := (Expr.app e9656 e6932)
private abbrev e10017 : Expr := (Expr.app e1494 e6932)
private abbrev e10018 : Expr := (Expr.app e10017 e9650)
private abbrev e10019 : Expr := (Expr.app e10018 e7)
private abbrev e10020 : Expr := (Expr.app e10019 e5)
private abbrev e10021 : Expr := (Expr.lam e9052 e10020)
private abbrev e10022 : Expr := (Expr.lam e1 e10021)
private abbrev e10023 : Expr := (Expr.app e10022 e6135)
private abbrev e10024 : Expr := (Expr.app e10018 e6135)
private abbrev e10025 : Expr := (Expr.app e10024 e5)
private abbrev e10026 : Expr := (Expr.lam e9952 e10025)
private abbrev e10027 : Expr := (Expr.app e10026 e9983)
private abbrev e10028 : Expr := (Expr.app e10024 e9983)
private abbrev e10029 : Expr := (Expr.app e9670 e6932)
private abbrev e10030 : Expr := (Expr.app e10029 e9650)
private abbrev e10031 : Expr := (Expr.app e10030 e6135)
private abbrev e10032 : Expr := (Expr.app e10031 e9983)
private abbrev e10033 : Expr := (Expr.app e9683 e6932)
private abbrev e10034 : Expr := (Expr.app e9678 e6932)
private abbrev e10035 : Expr := (Expr.app e10034 e5)
private abbrev e10036 : Expr := (Expr.proj 7 0 e10035)
private abbrev e10037 : Expr := (Expr.lam e9677 e10036)
private abbrev e10038 : Expr := (Expr.app e10037 e9650)
private abbrev e10039 : Expr := (Expr.app e10034 e9650)
private abbrev e10040 : Expr := (Expr.proj 7 0 e10039)
private abbrev e10041 : Expr := (Expr.app e10040 e6135)
private abbrev e10042 : Expr := (Expr.app e10041 e9983)
private abbrev e10043 : Expr := (Expr.app e9796 e6932)
private abbrev e10044 : Expr := (Expr.app e10043 e9650)
private abbrev e10045 : Expr := (Expr.app e9822 e6932)
private abbrev e10046 : Expr := (Expr.app e9819 e6932)
private abbrev e10047 : Expr := (Expr.lam e9677 e10046)
private abbrev e10048 : Expr := (Expr.app e10047 e9650)
private abbrev e10049 : Expr := (Expr.app e9838 e6932)
private abbrev e10050 : Expr := (Expr.app e7919 e9802)
private abbrev e10051 : Expr := (Expr.app e10050 e9830)
private abbrev e10052 : Expr := (Expr.app e10051 e9837)
private abbrev e10053 : Expr := (Expr.app e10052 e6792)
private abbrev e10054 : Expr := (Expr.app e9802 e612)
private abbrev e10055 : Expr := (Expr.app e9802 e5)
private abbrev e10056 : Expr := (Expr.app e9802 e33)
private abbrev e10057 : Expr := (Expr.pi e10055 e10056)
private abbrev e10058 : Expr := (Expr.pi e1 e10057)
private abbrev e10059 : Expr := (Expr.app e9803 e8)
private abbrev e10060 : Expr := (Expr.app e10059 e7)
private abbrev e10061 : Expr := (Expr.app e10060 e5)
private abbrev e10062 : Expr := (Expr.app e521 e10061)
private abbrev e10063 : Expr := (Expr.lam e1 e10062)
private abbrev e10064 : Expr := (Expr.lam e10058 e10063)
private abbrev e10065 : Expr := (Expr.lam e10054 e10064)
private abbrev e10066 : Expr := (Expr.app e10065 e9830)
private abbrev e10067 : Expr := (Expr.app e9831 e7)
private abbrev e10068 : Expr := (Expr.app e10067 e5)
private abbrev e10069 : Expr := (Expr.app e521 e10068)
private abbrev e10070 : Expr := (Expr.lam e1 e10069)
private abbrev e10071 : Expr := (Expr.lam e10058 e10070)
private abbrev e10072 : Expr := (Expr.app e10071 e9837)
private abbrev e10073 : Expr := (Expr.app e9837 e5)
private abbrev e10074 : Expr := (Expr.app e9838 e5)
private abbrev e10075 : Expr := (Expr.app e10073 e10074)
private abbrev e10076 : Expr := (Expr.lam e1 e10075)
private abbrev e10077 : Expr := (Expr.app e10076 e6792)
private abbrev e10078 : Expr := (Expr.app e9837 e6792)
private abbrev e10079 : Expr := (Expr.app e10078 e9839)
private abbrev e10080 : Expr := (Expr.app e1493 e6792)
private abbrev e10081 : Expr := (Expr.app e7826 e10080)
private abbrev e10082 : Expr := (Expr.app e1496 e6792)
private abbrev e10083 : Expr := (Expr.app e10081 e10082)
private abbrev e10084 : Expr := (Expr.app e1493 e6932)
private abbrev e10085 : Expr := (Expr.app e7833 e10084)
private abbrev e10086 : Expr := (Expr.app e10085 e10083)
private abbrev e10087 : Expr := (Expr.app e9650 e6932)
private abbrev e10088 : Expr := (Expr.app e10087 e5)
private abbrev e10089 : Expr := (Expr.app e10086 e10088)
private abbrev e10090 : Expr := (Expr.app e10089 e5)
private abbrev e10091 : Expr := (Expr.lam e10083 e10090)
private abbrev e10092 : Expr := (Expr.app e10091 e9839)
private abbrev e10093 : Expr := (Expr.app e10087 e9839)
private abbrev e10094 : Expr := (Expr.app e10086 e10093)
private abbrev e10095 : Expr := (Expr.app e10094 e9839)
private abbrev e10096 : Expr := (Expr.app e10093 e6135)
private abbrev e10097 : Expr := (Expr.app e10096 e9983)
private abbrev e10098 : Expr := (Expr.app e1878 e4522)
private abbrev e10099 : Expr := (Expr.app e10098 e8793)
private abbrev e10100 : Expr := (Expr.app e10099 e6932)
private abbrev e10101 : Expr := (Expr.app e10100 e9839)
private abbrev e10102 : Expr := (Expr.app e10101 e6135)
private abbrev e10103 : Expr := (Expr.app e10102 e9983)
private abbrev e10104 : Expr := (Expr.app e1712 e9464)
private abbrev e10105 : Expr := (Expr.app e8843 e132)
private abbrev e10106 : Expr := (Expr.app e10104 e10105)
private abbrev e10107 : Expr := (Expr.app e1839 e4522)
private abbrev e10108 : Expr := (Expr.app e1056 e10107)
private abbrev e10109 : Expr := (Expr.app e1856 e4522)
private abbrev e10110 : Expr := (Expr.app e10109 e127)
private abbrev e10111 : Expr := (Expr.app e10110 e293)
private abbrev e10112 : Expr := (Expr.app e10111 e5)
private abbrev e10113 : Expr := (Expr.app e10112 e8)
private abbrev e10114 : Expr := (Expr.app e10108 e10113)
private abbrev e10115 : Expr := (Expr.lam e9464 e10114)
private abbrev e10116 : Expr := (Expr.app e10106 e10115)
private abbrev e10117 : Expr := (Expr.app e193 e9464)
private abbrev e10118 : Expr := (Expr.lam e10117 e169)
private abbrev e10119 : Expr := (Expr.app e10116 e10118)
private abbrev e10120 : Expr := (Expr.lam e1674 e10119)
private abbrev e10121 : Expr := (Expr.lam e1673 e10120)
private abbrev e10122 : Expr := (Expr.lam e1 e10121)
private abbrev e10123 : Expr := (Expr.app e1672 e10122)
private abbrev e10124 : Expr := (Expr.app e10123 e8)
private abbrev e10125 : Expr := (Expr.lam e1498 e10124)
private abbrev e10126 : Expr := (Expr.lam e1 e10125)
private abbrev e10127 : Expr := (Expr.lam e1497 e10126)
private abbrev e10128 : Expr := (Expr.lam e1 e10127)
private abbrev e10129 : Expr := (Expr.lam e8782 e10128)
private abbrev e10130 : Expr := (Expr.app e10129 e8793)
private abbrev e10131 : Expr := (Expr.app e10110 e8793)
private abbrev e10132 : Expr := (Expr.app e10131 e5)
private abbrev e10133 : Expr := (Expr.app e10132 e8)
private abbrev e10134 : Expr := (Expr.app e10108 e10133)
private abbrev e10135 : Expr := (Expr.lam e9464 e10134)
private abbrev e10136 : Expr := (Expr.app e10106 e10135)
private abbrev e10137 : Expr := (Expr.app e10136 e10118)
private abbrev e10138 : Expr := (Expr.lam e1674 e10137)
private abbrev e10139 : Expr := (Expr.lam e1673 e10138)
private abbrev e10140 : Expr := (Expr.lam e1 e10139)
private abbrev e10141 : Expr := (Expr.app e1672 e10140)
private abbrev e10142 : Expr := (Expr.app e10141 e8)
private abbrev e10143 : Expr := (Expr.lam e1498 e10142)
private abbrev e10144 : Expr := (Expr.lam e1 e10143)
private abbrev e10145 : Expr := (Expr.lam e1497 e10144)
private abbrev e10146 : Expr := (Expr.lam e1 e10145)
private abbrev e10147 : Expr := (Expr.app e10146 e6932)
private abbrev e10148 : Expr := (Expr.app e1496 e6932)
private abbrev e10149 : Expr := (Expr.app e1670 e6932)
private abbrev e10150 : Expr := (Expr.app e10149 e5)
private abbrev e10151 : Expr := (Expr.app e10150 e10140)
private abbrev e10152 : Expr := (Expr.app e10151 e8)
private abbrev e10153 : Expr := (Expr.lam e9052 e10152)
private abbrev e10154 : Expr := (Expr.lam e1 e10153)
private abbrev e10155 : Expr := (Expr.lam e10148 e10154)
private abbrev e10156 : Expr := (Expr.app e10155 e9839)
private abbrev e10157 : Expr := (Expr.app e10151 e9839)
private abbrev e10158 : Expr := (Expr.lam e9052 e10157)
private abbrev e10159 : Expr := (Expr.lam e1 e10158)
private abbrev e10160 : Expr := (Expr.app e10159 e6135)
private abbrev e10161 : Expr := (Expr.app e1664 e6135)
private abbrev e10162 : Expr := (Expr.app e8989 e5)
private abbrev e10163 : Expr := (Expr.lam e10162 e1667)
private abbrev e10164 : Expr := (Expr.lam e1 e10163)
private abbrev e10165 : Expr := (Expr.app e10161 e10164)
private abbrev e10166 : Expr := (Expr.app e10165 e6932)
private abbrev e10167 : Expr := (Expr.app e10166 e5)
private abbrev e10168 : Expr := (Expr.app e8989 e76)
private abbrev e10169 : Expr := (Expr.app e1056 e9963)
private abbrev e10170 : Expr := (Expr.app e9966 e127)
private abbrev e10171 : Expr := (Expr.app e10170 e8793)
private abbrev e10172 : Expr := (Expr.app e10171 e5)
private abbrev e10173 : Expr := (Expr.app e10172 e8)
private abbrev e10174 : Expr := (Expr.app e10169 e10173)
private abbrev e10175 : Expr := (Expr.lam e9958 e10174)
private abbrev e10176 : Expr := (Expr.app e9996 e10175)
private abbrev e10177 : Expr := (Expr.app e10176 e9975)
private abbrev e10178 : Expr := (Expr.lam e1674 e10177)
private abbrev e10179 : Expr := (Expr.lam e10168 e10178)
private abbrev e10180 : Expr := (Expr.lam e1 e10179)
private abbrev e10181 : Expr := (Expr.app e10167 e10180)
private abbrev e10182 : Expr := (Expr.app e10181 e9839)
private abbrev e10183 : Expr := (Expr.lam e9952 e10182)
private abbrev e10184 : Expr := (Expr.app e10183 e9983)
private abbrev e10185 : Expr := (Expr.app e10166 e9983)
private abbrev e10186 : Expr := (Expr.app e10185 e10180)
private abbrev e10187 : Expr := (Expr.app e10186 e9839)
private abbrev e10188 : Expr := (Expr.pi e659 e0)
private abbrev e10189 : Expr := (Expr.pi e1 e10188)
private abbrev e10190 : Expr := (Expr.app e7988 e1519)
private abbrev e10191 : Expr := (Expr.app e10190 e8)
private abbrev e10192 : Expr := (Expr.const 156 [(Level.succ Level.zero)])
private abbrev e10193 : Expr := (Expr.app e10192 e1525)
private abbrev e10194 : Expr := (Expr.app e10193 e1650)
private abbrev e10195 : Expr := (Expr.lam e1375 e10194)
private abbrev e10196 : Expr := (Expr.app e10191 e10195)
private abbrev e10197 : Expr := (Expr.app e10196 e1656)
private abbrev e10198 : Expr := (Expr.app e10197 e7)
private abbrev e10199 : Expr := (Expr.lam e1510 e10198)
private abbrev e10200 : Expr := (Expr.lam e1348 e10199)
private abbrev e10201 : Expr := (Expr.lam e1 e10200)
private abbrev e10202 : Expr := (Expr.lam e10189 e10201)
private abbrev e10203 : Expr := (Expr.lam e1 e10202)
private abbrev e10204 : Expr := (Expr.app e10203 e6135)
private abbrev e10205 : Expr := (Expr.app e10204 e10164)
private abbrev e10206 : Expr := (Expr.app e10205 e6932)
private abbrev e10207 : Expr := (Expr.app e10206 e9983)
private abbrev e10208 : Expr := (Expr.app e10207 e10180)
private abbrev e10209 : Expr := (Expr.app e10208 e9839)
private abbrev e10210 : Expr := (Expr.pi e10162 e0)
private abbrev e10211 : Expr := (Expr.pi e1 e10210)
private abbrev e10212 : Expr := (Expr.pi e10168 e1508)
private abbrev e10213 : Expr := (Expr.pi e1 e10212)
private abbrev e10214 : Expr := (Expr.pi e10162 e851)
private abbrev e10215 : Expr := (Expr.lam e1 e10214)
private abbrev e10216 : Expr := (Expr.app e7988 e10215)
private abbrev e10217 : Expr := (Expr.app e10216 e8)
private abbrev e10218 : Expr := (Expr.app e8989 e612)
private abbrev e6137 : Expr := (Expr.app e32 e6135)
private abbrev e10219 : Expr := (Expr.app e1552 e6137)
private abbrev e10220 : Expr := (Expr.app e30 e6137)
private abbrev e10221 : Expr := (Expr.app e10220 e5)
private abbrev e10222 : Expr := (Expr.app e1561 e10218)
private abbrev e10223 : Expr := (Expr.app e10222 e127)
private abbrev e10224 : Expr := (Expr.app e10220 e8)
private abbrev e10225 : Expr := (Expr.app e10223 e10224)
private abbrev e10226 : Expr := (Expr.app e10225 e7)
private abbrev e10227 : Expr := (Expr.pi e10226 e190)
private abbrev e10228 : Expr := (Expr.pi e1556 e10227)
private abbrev e10229 : Expr := (Expr.lam e10221 e10228)
private abbrev e10230 : Expr := (Expr.lam e1 e10229)
private abbrev e10231 : Expr := (Expr.app e10219 e10230)
private abbrev e10232 : Expr := (Expr.app e10231 e612)
private abbrev e10233 : Expr := (Expr.app e10232 e5)
private abbrev e10234 : Expr := (Expr.app e986 e6137)
private abbrev e10235 : Expr := (Expr.app e10222 e7)
private abbrev e10236 : Expr := (Expr.app e10220 e6137)
private abbrev e10237 : Expr := (Expr.app e10235 e10236)
private abbrev e10238 : Expr := (Expr.app e1534 e6137)
private abbrev e10239 : Expr := (Expr.app e10237 e10238)
private abbrev e10240 : Expr := (Expr.pi e10239 e190)
private abbrev e10241 : Expr := (Expr.app e1578 e10240)
private abbrev e10242 : Expr := (Expr.app e1613 e6137)
private abbrev e10243 : Expr := (Expr.app e10242 e5)
private abbrev e10244 : Expr := (Expr.app e10241 e10243)
private abbrev e10245 : Expr := (Expr.lam e10234 e10244)
private abbrev e10246 : Expr := (Expr.app e10233 e10245)
private abbrev e10247 : Expr := (Expr.app e10220 e100)
private abbrev e10248 : Expr := (Expr.app e10223 e10247)
private abbrev e10249 : Expr := (Expr.app e728 e6137)
private abbrev e10250 : Expr := (Expr.app e10249 e8)
private abbrev e10251 : Expr := (Expr.app e10250 e7)
private abbrev e10252 : Expr := (Expr.app e10248 e10251)
private abbrev e10253 : Expr := (Expr.pi e10252 e190)
private abbrev e10254 : Expr := (Expr.app e1578 e10253)
private abbrev e10255 : Expr := (Expr.app e10254 e1629)
private abbrev e10256 : Expr := (Expr.lam e1619 e10255)
private abbrev e10257 : Expr := (Expr.lam e10221 e10256)
private abbrev e10258 : Expr := (Expr.lam e1 e10257)
private abbrev e10259 : Expr := (Expr.app e10246 e10258)
private abbrev e10260 : Expr := (Expr.app e10259 e1637)
private abbrev e10261 : Expr := (Expr.app e1646 e10218)
private abbrev e10262 : Expr := (Expr.app e10261 e5)
private abbrev e10263 : Expr := (Expr.app e10260 e10262)
private abbrev e10264 : Expr := (Expr.app e10193 e10263)
private abbrev e10265 : Expr := (Expr.lam e10218 e10264)
private abbrev e10266 : Expr := (Expr.app e10217 e10265)
private abbrev e10267 : Expr := (Expr.lam e10168 e237)
private abbrev e10268 : Expr := (Expr.lam e1 e10267)
private abbrev e10269 : Expr := (Expr.app e10266 e10268)
private abbrev e10270 : Expr := (Expr.app e10269 e7)
private abbrev e10271 : Expr := (Expr.lam e10213 e10270)
private abbrev e10272 : Expr := (Expr.lam e10162 e10271)
private abbrev e10273 : Expr := (Expr.lam e1 e10272)
private abbrev e10274 : Expr := (Expr.lam e10211 e10273)
private abbrev e10275 : Expr := (Expr.app e10274 e10164)
private abbrev e10276 : Expr := (Expr.app e10164 e33)
private abbrev e10277 : Expr := (Expr.app e10276 e5)
private abbrev e10278 : Expr := (Expr.pi e10168 e10277)
private abbrev e10279 : Expr := (Expr.pi e1 e10278)
private abbrev e10280 : Expr := (Expr.app e10164 e7)
private abbrev e10281 : Expr := (Expr.app e10280 e5)
private abbrev e10282 : Expr := (Expr.pi e10162 e10281)
private abbrev e10283 : Expr := (Expr.lam e1 e10282)
private abbrev e10284 : Expr := (Expr.app e7988 e10283)
private abbrev e10285 : Expr := (Expr.app e10284 e8)
private abbrev e10286 : Expr := (Expr.app e10164 e612)
private abbrev e10287 : Expr := (Expr.app e10286 e5)
private abbrev e10288 : Expr := (Expr.app e10192 e10287)
private abbrev e10289 : Expr := (Expr.app e10288 e10263)
private abbrev e10290 : Expr := (Expr.lam e10218 e10289)
private abbrev e10291 : Expr := (Expr.app e10285 e10290)
private abbrev e10292 : Expr := (Expr.app e10291 e10268)
private abbrev e10293 : Expr := (Expr.app e10292 e7)
private abbrev e10294 : Expr := (Expr.lam e10279 e10293)
private abbrev e10295 : Expr := (Expr.lam e10162 e10294)
private abbrev e10296 : Expr := (Expr.lam e1 e10295)
private abbrev e10297 : Expr := (Expr.app e10296 e6932)
private abbrev e10298 : Expr := (Expr.app e10284 e6932)
private abbrev e10299 : Expr := (Expr.app e10298 e10290)
private abbrev e10300 : Expr := (Expr.app e10299 e10268)
private abbrev e10301 : Expr := (Expr.app e10300 e7)
private abbrev e10302 : Expr := (Expr.lam e10279 e10301)
private abbrev e10303 : Expr := (Expr.lam e9952 e10302)
private abbrev e10304 : Expr := (Expr.app e10303 e9983)
private abbrev e10305 : Expr := (Expr.app e10300 e9983)
private abbrev e10306 : Expr := (Expr.lam e10279 e10305)
private abbrev e10307 : Expr := (Expr.app e10306 e10180)
private abbrev e10308 : Expr := (Expr.app e10180 e7)
private abbrev e10309 : Expr := (Expr.app e10308 e5)
private abbrev e10310 : Expr := (Expr.lam e10168 e10309)
private abbrev e10311 : Expr := (Expr.lam e1 e10310)
private abbrev e10312 : Expr := (Expr.app e10299 e10311)
private abbrev e10313 : Expr := (Expr.app e10312 e9983)
private abbrev e10314 : Expr := (Expr.app e10313 e9839)
private abbrev e10315 : Expr := (Expr.app e8059 e10283)
private abbrev e10316 : Expr := (Expr.app e10315 e6932)
private abbrev e10317 : Expr := (Expr.app e10316 e10290)
private abbrev e10318 : Expr := (Expr.app e10317 e10311)
private abbrev e10319 : Expr := (Expr.app e10318 e9983)
private abbrev e10320 : Expr := (Expr.app e10319 e9839)
private abbrev e10321 : Expr := (Expr.app e10283 e612)
private abbrev e10322 : Expr := (Expr.app e10283 e76)
private abbrev e10323 : Expr := (Expr.pi e1 e10322)
private abbrev e10324 : Expr := (Expr.app e7825 e10283)
private abbrev e10325 : Expr := (Expr.app e10324 e7)
private abbrev e10326 : Expr := (Expr.app e10283 e5)
private abbrev e10327 : Expr := (Expr.lam e10326 e216)
private abbrev e10328 : Expr := (Expr.lam e1 e10327)
private abbrev e10329 : Expr := (Expr.app e10325 e10328)
private abbrev e10330 : Expr := (Expr.app e10329 e8)
private abbrev e10331 : Expr := (Expr.lam e10323 e10330)
private abbrev e10332 : Expr := (Expr.lam e10321 e10331)
private abbrev e10333 : Expr := (Expr.lam e1 e10332)
private abbrev e10334 : Expr := (Expr.app e10333 e6932)
private abbrev e10335 : Expr := (Expr.app e10329 e6932)
private abbrev e10336 : Expr := (Expr.lam e10323 e10335)
private abbrev e10337 : Expr := (Expr.lam e10321 e10336)
private abbrev e10338 : Expr := (Expr.app e10337 e10290)
private abbrev e10339 : Expr := (Expr.app e10324 e10290)
private abbrev e10340 : Expr := (Expr.app e10339 e10328)
private abbrev e10341 : Expr := (Expr.app e10340 e6932)
private abbrev e10342 : Expr := (Expr.lam e10323 e10341)
private abbrev e10343 : Expr := (Expr.app e10342 e10311)
private abbrev e10344 : Expr := (Expr.app e10311 e7)
private abbrev e10345 : Expr := (Expr.lam e10326 e10344)
private abbrev e10346 : Expr := (Expr.lam e1 e10345)
private abbrev e10347 : Expr := (Expr.app e10339 e10346)
private abbrev e10348 : Expr := (Expr.app e10347 e6932)
private abbrev e10349 : Expr := (Expr.app e7919 e10283)
private abbrev e10350 : Expr := (Expr.app e10349 e10290)
private abbrev e10351 : Expr := (Expr.app e10350 e10346)
private abbrev e10352 : Expr := (Expr.app e10351 e6792)
private abbrev e10353 : Expr := (Expr.app e10283 e33)
private abbrev e10354 : Expr := (Expr.pi e10326 e10353)
private abbrev e10355 : Expr := (Expr.pi e1 e10354)
private abbrev e10356 : Expr := (Expr.app e10324 e8)
private abbrev e10357 : Expr := (Expr.app e10356 e7)
private abbrev e10358 : Expr := (Expr.app e10357 e5)
private abbrev e10359 : Expr := (Expr.app e521 e10358)
private abbrev e10360 : Expr := (Expr.lam e1 e10359)
private abbrev e10361 : Expr := (Expr.lam e10355 e10360)
private abbrev e10362 : Expr := (Expr.lam e10321 e10361)
private abbrev e10363 : Expr := (Expr.app e10362 e10290)
private abbrev e10364 : Expr := (Expr.app e10339 e7)
private abbrev e10365 : Expr := (Expr.app e10364 e5)
private abbrev e10366 : Expr := (Expr.app e521 e10365)
private abbrev e10367 : Expr := (Expr.lam e1 e10366)
private abbrev e10368 : Expr := (Expr.lam e10355 e10367)
private abbrev e10369 : Expr := (Expr.app e10368 e10346)
private abbrev e10370 : Expr := (Expr.app e10346 e5)
private abbrev e10371 : Expr := (Expr.app e10347 e5)
private abbrev e10372 : Expr := (Expr.app e10370 e10371)
private abbrev e10373 : Expr := (Expr.lam e1 e10372)
private abbrev e10374 : Expr := (Expr.app e10373 e6792)
private abbrev e10375 : Expr := (Expr.app e10346 e6792)
private abbrev e10376 : Expr := (Expr.app e10347 e6792)
private abbrev e10377 : Expr := (Expr.app e10375 e10376)
private abbrev e10378 : Expr := (Expr.app e10283 e6792)
private abbrev e10379 : Expr := (Expr.app e10311 e6792)
private abbrev e10380 : Expr := (Expr.lam e10378 e10379)
private abbrev e10381 : Expr := (Expr.app e10380 e10376)
private abbrev e10382 : Expr := (Expr.app e10180 e6792)
private abbrev e10383 : Expr := (Expr.app e10382 e5)
private abbrev e10384 : Expr := (Expr.lam e9952 e10383)
private abbrev e10385 : Expr := (Expr.app e10384 e9983)
private abbrev e10386 : Expr := (Expr.app e10382 e9983)
private abbrev e9970 : Expr := (Expr.app e9969 e8)
private abbrev e10387 : Expr := (Expr.app e10169 e9970)
private abbrev e10388 : Expr := (Expr.lam e9958 e10387)
private abbrev e10389 : Expr := (Expr.app e9996 e10388)
private abbrev e10390 : Expr := (Expr.app e10389 e9975)
private abbrev e10391 : Expr := (Expr.lam e10148 e10390)
private abbrev e10392 : Expr := (Expr.lam e9952 e10391)
private abbrev e10393 : Expr := (Expr.app e10392 e9983)
private abbrev e10394 : Expr := (Expr.app e10169 e9987)
private abbrev e10395 : Expr := (Expr.lam e9958 e10394)
private abbrev e10396 : Expr := (Expr.app e9996 e10395)
private abbrev e10397 : Expr := (Expr.app e10396 e9975)
private abbrev e10398 : Expr := (Expr.lam e10148 e10397)
private abbrev e10399 : Expr := (Expr.app e10398 e9839)
private abbrev e10400 : Expr := (Expr.proj 7 0 e9839)
private abbrev e10401 : Expr := (Expr.app e10400 e9963)
private abbrev e10402 : Expr := (Expr.app e10401 e9987)
private abbrev e10403 : Expr := (Expr.lam e9958 e10402)
private abbrev e10404 : Expr := (Expr.app e9996 e10403)
private abbrev e10405 : Expr := (Expr.app e10404 e9975)
private abbrev e10411 : Expr := (Expr.app e9637 e9963)
private abbrev e10406 : Expr := (Expr.fvar 6 e9958)
private abbrev e10407 : Expr := (Expr.app e9968 e10406)
private abbrev e10408 : Expr := (Expr.app e10407 e9983)
private abbrev e10412 : Expr := (Expr.app e10411 e10408)
private abbrev e10410 : Expr := (Expr.app e9964 e10408)
private abbrev e10413 : Expr := (Expr.app e9663 e9963)
private abbrev e10414 : Expr := (Expr.app e41 e9963)
private abbrev e10415 : Expr := (Expr.app e10414 e6792)
private abbrev e10416 : Expr := (Expr.app e9659 e9963)
private abbrev e10417 : Expr := (Expr.app e10416 e5)
private abbrev e10418 : Expr := (Expr.lam e10415 e10417)
private abbrev e10419 : Expr := (Expr.app e10418 e10408)
private abbrev e10420 : Expr := (Expr.app e10416 e10408)
private abbrev e10421 : Expr := (Expr.app e9672 e9963)
private abbrev e10422 : Expr := (Expr.app e10421 e10408)
private abbrev e10423 : Expr := (Expr.app e9691 e9963)
private abbrev e10424 : Expr := (Expr.app e10423 e10408)
private abbrev e10409 : Expr := (Expr.app e10401 e10408)
private abbrev e10425 : Expr := (Expr.pi e2359 e632)
private abbrev e7570 : Expr := (Expr.pi e0 e0)
private abbrev e10430 : Expr := (Expr.pi e0 e7570)
private abbrev e10431 : Expr := (Expr.pi e6401 e1)
private abbrev e8632 : Expr := (Expr.fvar 2 e6401)
private abbrev e10426 : Expr := (Expr.app e1493 e4352)
private abbrev e10427 : Expr := (Expr.app e7826 e10426)
private abbrev e10432 : Expr := (Expr.pi e2359 e2359)
private abbrev e10428 : Expr := (Expr.app e1496 e4352)
private abbrev e10429 : Expr := (Expr.app e10427 e10428)
private abbrev e10433 : Expr := (Expr.pi e1 e10055)
private abbrev e10434 : Expr := (Expr.pi e10058 e10433)
private abbrev e10435 : Expr := (Expr.pi e10054 e10434)
private abbrev e10436 : Expr := (Expr.app e7826 e127)
private abbrev e10437 : Expr := (Expr.app e10436 e8)
private abbrev e10438 : Expr := (Expr.pi e7 e10437)
private abbrev e10439 : Expr := (Expr.pi e7 e10438)
private abbrev e10440 : Expr := (Expr.pi e0 e10439)
private abbrev e10441 : Expr := (Expr.pi e0 e10440)
private abbrev e10442 : Expr := (Expr.app e7826 e9804)
private abbrev e10443 : Expr := (Expr.app e10442 e8)
private abbrev e10444 : Expr := (Expr.pi e7 e10443)
private abbrev e10445 : Expr := (Expr.pi e9804 e10444)
private abbrev e10446 : Expr := (Expr.pi e0 e10445)
private abbrev e10447 : Expr := (Expr.app e10442 e7486)
private abbrev e10448 : Expr := (Expr.pi e7486 e10447)
private abbrev e10449 : Expr := (Expr.pi e9804 e10448)
private abbrev e10450 : Expr := (Expr.pi e8782 e1502)
private abbrev e10451 : Expr := (Expr.app e1496 e612)
private abbrev e10452 : Expr := (Expr.pi e10451 e9034)
private abbrev e10453 : Expr := (Expr.app e7826 e949)
private abbrev e10454 : Expr := (Expr.app e10453 e5)
private abbrev e10455 : Expr := (Expr.lam e0 e10454)
private abbrev e10456 : Expr := (Expr.lam e1 e10455)
private abbrev e10457 : Expr := (Expr.app e7487 e10456)
private abbrev e10458 : Expr := (Expr.app e10457 e5)
private abbrev e10459 : Expr := (Expr.lam e1 e10458)
private abbrev e10460 : Expr := (Expr.lam e2359 e10459)
private abbrev e10461 : Expr := (Expr.app e10460 e1493)
private abbrev e10462 : Expr := (Expr.app e10461 e612)
private abbrev e10463 : Expr := (Expr.app e9812 e5)
private abbrev e10464 : Expr := (Expr.lam e0 e10463)
private abbrev e10465 : Expr := (Expr.lam e1 e10464)
private abbrev e10466 : Expr := (Expr.app e7487 e10465)
private abbrev e10467 : Expr := (Expr.app e10466 e5)
private abbrev e10468 : Expr := (Expr.lam e1 e10467)
private abbrev e10469 : Expr := (Expr.app e10468 e612)
private abbrev e10470 : Expr := (Expr.app e10466 e612)
private abbrev e10471 : Expr := (Expr.lam e7510 e8138)
private abbrev e10472 : Expr := (Expr.app e10471 e7484)
private abbrev e10473 : Expr := (Expr.app e10472 e7486)
private abbrev e10474 : Expr := (Expr.app e10473 e10465)
private abbrev e10475 : Expr := (Expr.lam e7536 e7)
private abbrev e10476 : Expr := (Expr.lam e7532 e10475)
private abbrev e10477 : Expr := (Expr.app e10476 e7486)
private abbrev e10478 : Expr := (Expr.lam e7536 e7486)
private abbrev e10479 : Expr := (Expr.app e10478 e10465)
private abbrev e10480 : Expr := (Expr.app e10442 e10451)
private abbrev e10485 : Expr := (Expr.app e7826 e10084)
private abbrev e10486 : Expr := (Expr.app e10485 e8)
private abbrev e10487 : Expr := (Expr.pi e7 e10486)
private abbrev e10488 : Expr := (Expr.pi e10084 e10487)
private abbrev e10489 : Expr := (Expr.pi e0 e10488)
private abbrev e10490 : Expr := (Expr.app e10485 e10083)
private abbrev e10491 : Expr := (Expr.pi e10083 e10490)
private abbrev e10492 : Expr := (Expr.pi e10084 e10491)
private abbrev e10493 : Expr := (Expr.pi e9052 e1)
private abbrev e10494 : Expr := (Expr.pi e1 e10493)
private abbrev e10495 : Expr := (Expr.pi e10148 e10494)
private abbrev e10481 : Expr := (Expr.fvar 4 e10083)
private abbrev e10496 : Expr := (Expr.app e10461 e6932)
private abbrev e10497 : Expr := (Expr.app e10468 e6932)
private abbrev e10498 : Expr := (Expr.app e10466 e6932)
private abbrev e10499 : Expr := (Expr.app e7529 e10465)
private abbrev e10500 : Expr := (Expr.app e10499 e6792)
private abbrev e10501 : Expr := (Expr.app e7549 e10465)
private abbrev e10502 : Expr := (Expr.app e10465 e5)
private abbrev e10503 : Expr := (Expr.app e10502 e10467)
private abbrev e10504 : Expr := (Expr.lam e1 e10503)
private abbrev e10505 : Expr := (Expr.app e10504 e6792)
private abbrev e10506 : Expr := (Expr.app e10465 e6792)
private abbrev e10507 : Expr := (Expr.app e10466 e6792)
private abbrev e10508 : Expr := (Expr.app e10506 e10507)
private abbrev e10509 : Expr := (Expr.app e10081 e5)
private abbrev e10510 : Expr := (Expr.lam e0 e10509)
private abbrev e10511 : Expr := (Expr.app e10510 e10507)
private abbrev e10512 : Expr := (Expr.app e10081 e10507)
private abbrev e10513 : Expr := (Expr.app e10461 e6792)
private abbrev e10514 : Expr := (Expr.app e10468 e6792)
private abbrev e10482 : Expr := (Expr.app e10087 e10481)
private abbrev e10483 : Expr := (Expr.app e10086 e10482)
private abbrev e10484 : Expr := (Expr.app e10483 e10481)
private abbrev e10515 : Expr := (Expr.app e7826 e9810)
private abbrev e10516 : Expr := (Expr.app e10515 e9813)
private abbrev e10517 : Expr := (Expr.pi e9801 e10516)
private abbrev e10518 : Expr := (Expr.pi e1 e10517)
private abbrev e10523 : Expr := (Expr.app e9802 e4352)
private abbrev e10519 : Expr := (Expr.app e1493 e4353)
private abbrev e10520 : Expr := (Expr.app e7826 e10519)
private abbrev e10527 : Expr := (Expr.app e1496 e4353)
private abbrev e10528 : Expr := (Expr.app e10520 e10527)
private abbrev e10524 : Expr := (Expr.app e9802 e4353)
private abbrev e10529 : Expr := (Expr.app e10461 e4353)
private abbrev e10530 : Expr := (Expr.app e10468 e4353)
private abbrev e10531 : Expr := (Expr.app e10466 e4353)
private abbrev e10532 : Expr := (Expr.app e10499 e4352)
private abbrev e10533 : Expr := (Expr.app e10504 e4352)
private abbrev e10534 : Expr := (Expr.app e10465 e4352)
private abbrev e10535 : Expr := (Expr.app e10466 e4352)
private abbrev e10536 : Expr := (Expr.app e10534 e10535)
private abbrev e10537 : Expr := (Expr.app e10427 e5)
private abbrev e10538 : Expr := (Expr.lam e0 e10537)
private abbrev e10539 : Expr := (Expr.app e10538 e10535)
private abbrev e10540 : Expr := (Expr.app e10427 e10535)
private abbrev e10541 : Expr := (Expr.app e10461 e4352)
private abbrev e10542 : Expr := (Expr.app e10468 e4352)
private abbrev e10521 : Expr := (Expr.app e10520 e10429)
private abbrev e10525 : Expr := (Expr.pi e10523 e10524)
private abbrev e10522 : Expr := (Expr.pi e10429 e10521)
private abbrev e10526 : Expr := (Expr.fvar 1 e10429)
private abbrev e10543 : Expr := (Expr.app e9802 e6792)
private abbrev e10550 : Expr := (Expr.pi e10415 e1)
private abbrev e10551 : Expr := (Expr.app e252 e6135)
private abbrev e10552 : Expr := (Expr.app e8989 e1844)
private abbrev e10553 : Expr := (Expr.app e9962 e132)
private abbrev e10554 : Expr := (Expr.app e41 e10553)
private abbrev e10555 : Expr := (Expr.app e10554 e127)
private abbrev e10556 : Expr := (Expr.pi e10552 e10555)
private abbrev e10557 : Expr := (Expr.pi e10551 e10556)
private abbrev e10558 : Expr := (Expr.pi e333 e10557)
private abbrev e10559 : Expr := (Expr.pi e1 e10558)
private abbrev e10560 : Expr := (Expr.pi e1 e10559)
private abbrev e10561 : Expr := (Expr.app e10414 e127)
private abbrev e10562 : Expr := (Expr.pi e10552 e10561)
private abbrev e10563 : Expr := (Expr.pi e9958 e10562)
private abbrev e10564 : Expr := (Expr.pi e8782 e10563)
private abbrev e10565 : Expr := (Expr.pi e1 e10564)
private abbrev e10566 : Expr := (Expr.app e8989 e9250)
private abbrev e10567 : Expr := (Expr.pi e10566 e10415)
private abbrev e10568 : Expr := (Expr.pi e9958 e10567)
private abbrev e10569 : Expr := (Expr.pi e8782 e10568)
private abbrev e10570 : Expr := (Expr.app e4391 e6135)
private abbrev e10571 : Expr := (Expr.app e10570 e6932)
private abbrev e10572 : Expr := (Expr.app e10570 e9250)
private abbrev e10573 : Expr := (Expr.app e4396 e6135)
private abbrev e10574 : Expr := (Expr.app e10573 e9250)
private abbrev e10575 : Expr := (Expr.app e10573 e6932)
private abbrev e10576 : Expr := (Expr.app e38 e6135)
private abbrev e10577 : Expr := (Expr.app e10576 e6932)
private abbrev e10578 : Expr := (Expr.app e10576 e9250)
private abbrev e9971 : Expr := (Expr.app e9964 e9970)
private abbrev e9972 : Expr := (Expr.lam e9958 e9971)
private abbrev e9973 : Expr := (Expr.app e9961 e9972)
private abbrev e9976 : Expr := (Expr.app e9973 e9975)
private abbrev e9977 : Expr := (Expr.app e41 e9976)
private abbrev e9978 : Expr := (Expr.app e9977 e4522)
private abbrev e9979 : Expr := (Expr.lam e9959 e9978)
private abbrev e9981 : Expr := (Expr.app e9979 e9980)
private abbrev e9982 : Expr := (Expr.pi e9952 e9981)
private abbrev e9954 : Expr := (Expr.app e9953 e5)
private abbrev e9955 : Expr := (Expr.app e41 e9954)
private abbrev e9956 : Expr := (Expr.app e9955 e4522)
private abbrev e9957 : Expr := (Expr.pi e9952 e9956)
private abbrev e9944 : Expr := (Expr.pi e9942 e9943)
private abbrev e8978 : Expr := (Expr.app e8936 e8977)
private abbrev e10579 : Expr := (Expr.app e8924 e4352)
private abbrev e8979 : Expr := (Expr.app e8978 e4352)
private abbrev e8820 : Expr := (Expr.app e8783 e127)
private abbrev e8821 : Expr := (Expr.app e8820 e8)
private abbrev e8822 : Expr := (Expr.app e8821 e7)
private abbrev e8823 : Expr := (Expr.app e8822 e5)
private abbrev e8824 : Expr := (Expr.app e41 e8823)
private abbrev e8825 : Expr := (Expr.app e8824 e4522)
private abbrev e8826 : Expr := (Expr.pi e741 e8825)
private abbrev e8827 : Expr := (Expr.pi e1 e8826)
private abbrev e8828 : Expr := (Expr.lam e1 e8827)
private abbrev e10580 : Expr := (Expr.app e8828 e4352)
private abbrev e10581 : Expr := (Expr.pi e8782 e10580)
private abbrev e8829 : Expr := (Expr.app e1903 e8828)
private abbrev e8830 : Expr := (Expr.app e8784 e612)
private abbrev e8831 : Expr := (Expr.app e8830 e7)
private abbrev e8832 : Expr := (Expr.app e8831 e5)
private abbrev e8833 : Expr := (Expr.app e41 e8832)
private abbrev e8834 : Expr := (Expr.app e8833 e4522)
private abbrev e8835 : Expr := (Expr.app e1917 e8834)
private abbrev e8836 : Expr := (Expr.app e8835 e5)
private abbrev e8837 : Expr := (Expr.app e8836 e1926)
private abbrev e8838 : Expr := (Expr.lam e1915 e8837)
private abbrev e8839 : Expr := (Expr.lam e1 e8838)
private abbrev e8840 : Expr := (Expr.app e8829 e8839)
private abbrev e8846 : Expr := (Expr.app e8783 e169)
private abbrev e8847 : Expr := (Expr.app e8846 e132)
private abbrev e8849 : Expr := (Expr.app e8847 e8848)
private abbrev e8852 : Expr := (Expr.app e8851 e169)
private abbrev e8853 : Expr := (Expr.app e8852 e5)
private abbrev e8854 : Expr := (Expr.app e8853 e7)
private abbrev e8855 : Expr := (Expr.app e8849 e8854)
private abbrev e8856 : Expr := (Expr.lam e8841 e8855)
private abbrev e8857 : Expr := (Expr.app e8845 e8856)
private abbrev e8860 : Expr := (Expr.app e8857 e8859)
private abbrev e8861 : Expr := (Expr.app e41 e8860)
private abbrev e8862 : Expr := (Expr.app e8861 e4522)
private abbrev e8869 : Expr := (Expr.app e8783 e286)
private abbrev e8870 : Expr := (Expr.app e8869 e169)
private abbrev e8872 : Expr := (Expr.app e8870 e8871)
private abbrev e8875 : Expr := (Expr.app e8874 e286)
private abbrev e8876 : Expr := (Expr.app e8875 e5)
private abbrev e8877 : Expr := (Expr.app e8876 e8)
private abbrev e8878 : Expr := (Expr.app e8872 e8877)
private abbrev e8879 : Expr := (Expr.lam e8866 e8878)
private abbrev e8880 : Expr := (Expr.app e8868 e8879)
private abbrev e8883 : Expr := (Expr.app e8880 e8882)
private abbrev e8884 : Expr := (Expr.app e41 e8883)
private abbrev e8885 : Expr := (Expr.app e8884 e4522)
private abbrev e8886 : Expr := (Expr.lam e8865 e8885)
private abbrev e8887 : Expr := (Expr.app e8864 e8886)
private abbrev e8888 : Expr := (Expr.app e8887 e8844)
private abbrev e8894 : Expr := (Expr.app e8852 e8893)
private abbrev e8895 : Expr := (Expr.app e8894 e7)
private abbrev e8896 : Expr := (Expr.app e8889 e8895)
private abbrev e8897 : Expr := (Expr.lam e8841 e8896)
private abbrev e8898 : Expr := (Expr.app e8888 e8897)
private abbrev e8903 : Expr := (Expr.app e8902 e8879)
private abbrev e8904 : Expr := (Expr.app e8903 e8882)
private abbrev e8905 : Expr := (Expr.app e8899 e8904)
private abbrev e8906 : Expr := (Expr.app e8905 e5)
private abbrev e8907 : Expr := (Expr.lam e8858 e8906)
private abbrev e8908 : Expr := (Expr.app e8898 e8907)
private abbrev e8909 : Expr := (Expr.letE e8862 e8908 e5)
private abbrev e8910 : Expr := (Expr.lam e1931 e8909)
private abbrev e8911 : Expr := (Expr.lam e1 e8910)
private abbrev e8912 : Expr := (Expr.lam e8827 e8911)
private abbrev e8913 : Expr := (Expr.lam e1 e8912)
private abbrev e8914 : Expr := (Expr.app e8840 e8913)
private abbrev e8915 : Expr := (Expr.app e8914 e4352)
private abbrev e8916 : Expr := (Expr.lam e8782 e8915)
private abbrev e1904 : Expr := (Expr.app e1890 e132)
private abbrev e1905 : Expr := (Expr.app e1904 e127)
private abbrev e1906 : Expr := (Expr.app e1905 e8)
private abbrev e1907 : Expr := (Expr.app e1906 e7)
private abbrev e1908 : Expr := (Expr.app e1907 e5)
private abbrev e1909 : Expr := (Expr.app e41 e1908)
private abbrev e1910 : Expr := (Expr.app e1909 e132)
private abbrev e1911 : Expr := (Expr.pi e741 e1910)
private abbrev e1912 : Expr := (Expr.pi e1 e1911)
private abbrev e1913 : Expr := (Expr.lam e1 e1912)
private abbrev e10582 : Expr := (Expr.app e1913 e4352)
private abbrev e10583 : Expr := (Expr.pi e330 e10582)
private abbrev e10584 : Expr := (Expr.pi e1 e10583)
private abbrev e1914 : Expr := (Expr.app e1903 e1913)
private abbrev e1918 : Expr := (Expr.app e1892 e612)
private abbrev e1919 : Expr := (Expr.app e1918 e7)
private abbrev e1920 : Expr := (Expr.app e1919 e5)
private abbrev e1921 : Expr := (Expr.app e41 e1920)
private abbrev e1922 : Expr := (Expr.app e1921 e127)
private abbrev e1923 : Expr := (Expr.app e1917 e1922)
private abbrev e1924 : Expr := (Expr.app e1923 e5)
private abbrev e1927 : Expr := (Expr.app e1924 e1926)
private abbrev e1928 : Expr := (Expr.lam e1915 e1927)
private abbrev e1929 : Expr := (Expr.lam e1 e1928)
private abbrev e1930 : Expr := (Expr.app e1914 e1929)
private abbrev e1932 : Expr := (Expr.app e285 e7)
private abbrev e1933 : Expr := (Expr.app e1712 e1932)
private abbrev e1934 : Expr := (Expr.app e1808 e169)
private abbrev e1935 : Expr := (Expr.app e1934 e7)
private abbrev e1936 : Expr := (Expr.app e1933 e1935)
private abbrev e1937 : Expr := (Expr.app e1890 e286)
private abbrev e1938 : Expr := (Expr.app e1937 e169)
private abbrev e1939 : Expr := (Expr.app e1938 e132)
private abbrev e1941 : Expr := (Expr.app e1940 e286)
private abbrev e1942 : Expr := (Expr.app e1939 e1941)
private abbrev e1944 : Expr := (Expr.app e1943 e286)
private abbrev e1945 : Expr := (Expr.app e1944 e132)
private abbrev e1946 : Expr := (Expr.app e1945 e169)
private abbrev e1947 : Expr := (Expr.app e1946 e5)
private abbrev e1948 : Expr := (Expr.app e1947 e7)
private abbrev e1949 : Expr := (Expr.app e1942 e1948)
private abbrev e1950 : Expr := (Expr.lam e1932 e1949)
private abbrev e1951 : Expr := (Expr.app e1936 e1950)
private abbrev e1952 : Expr := (Expr.app e193 e1932)
private abbrev e1953 : Expr := (Expr.lam e1952 e8)
private abbrev e1954 : Expr := (Expr.app e1951 e1953)
private abbrev e1955 : Expr := (Expr.app e41 e1954)
private abbrev e1956 : Expr := (Expr.app e1955 e169)
private abbrev e1958 : Expr := (Expr.app e1957 e169)
private abbrev e1959 : Expr := (Expr.app e1958 e7)
private abbrev e1960 : Expr := (Expr.app e117 e1932)
private abbrev e310 : Expr := (Expr.app e97 e286)
private abbrev e1961 : Expr := (Expr.app e310 e8)
private abbrev e1962 : Expr := (Expr.app e1712 e1961)
private abbrev e1963 : Expr := (Expr.app e1962 e5)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e1964 : Expr := (Expr.app e1890 e291)
private abbrev e1965 : Expr := (Expr.app e1964 e286)
private abbrev e1966 : Expr := (Expr.app e1965 e169)
private abbrev e1968 : Expr := (Expr.app e1967 e291)
private abbrev e1969 : Expr := (Expr.app e1966 e1968)
private abbrev e1971 : Expr := (Expr.app e1970 e291)
private abbrev e1972 : Expr := (Expr.app e1971 e169)
private abbrev e1973 : Expr := (Expr.app e1972 e286)
private abbrev e1974 : Expr := (Expr.app e1973 e5)
private abbrev e1975 : Expr := (Expr.app e1974 e8)
private abbrev e1976 : Expr := (Expr.app e1969 e1975)
private abbrev e1977 : Expr := (Expr.lam e1961 e1976)
private abbrev e1978 : Expr := (Expr.app e1963 e1977)
private abbrev e1979 : Expr := (Expr.app e193 e1961)
private abbrev e1980 : Expr := (Expr.lam e1979 e127)
private abbrev e1981 : Expr := (Expr.app e1978 e1980)
private abbrev e1982 : Expr := (Expr.app e41 e1981)
private abbrev e1983 : Expr := (Expr.app e1982 e286)
private abbrev e1984 : Expr := (Expr.lam e1960 e1983)
private abbrev e1985 : Expr := (Expr.app e1959 e1984)
private abbrev e1986 : Expr := (Expr.app e1985 e1935)
private abbrev e1987 : Expr := (Expr.app e127 e1941)
private abbrev e1988 : Expr := (Expr.app e1702 e1961)
private abbrev e1990 : Expr := (Expr.app e1989 e1961)
private abbrev e1991 : Expr := (Expr.app e1990 e5)
private abbrev e1992 : Expr := (Expr.app e1988 e1991)
private abbrev e1993 : Expr := (Expr.app e1946 e1992)
private abbrev e1994 : Expr := (Expr.app e1993 e7)
private abbrev e1995 : Expr := (Expr.app e1987 e1994)
private abbrev e1996 : Expr := (Expr.lam e1932 e1995)
private abbrev e1997 : Expr := (Expr.app e1986 e1996)
private abbrev e1999 : Expr := (Expr.app e1998 e286)
private abbrev e2001 : Expr := (Expr.app e2000 e1961)
private abbrev e2002 : Expr := (Expr.app e2001 e5)
private abbrev e2003 : Expr := (Expr.app e1962 e2002)
private abbrev e2004 : Expr := (Expr.app e2003 e1977)
private abbrev e2005 : Expr := (Expr.app e2004 e1980)
private abbrev e2006 : Expr := (Expr.app e1999 e2005)
private abbrev e2007 : Expr := (Expr.app e2006 e5)
private abbrev e2008 : Expr := (Expr.lam e1952 e2007)
private abbrev e2009 : Expr := (Expr.app e1997 e2008)
private abbrev e2010 : Expr := (Expr.letE e1956 e2009 e5)
private abbrev e2011 : Expr := (Expr.lam e1931 e2010)
private abbrev e2012 : Expr := (Expr.lam e1 e2011)
private abbrev e2013 : Expr := (Expr.lam e1912 e2012)
private abbrev e2014 : Expr := (Expr.lam e1 e2013)
private abbrev e2015 : Expr := (Expr.app e1930 e2014)
private abbrev e8817 : Expr := (Expr.app e2015 e4352)
private abbrev e8818 : Expr := (Expr.lam e330 e8817)
private abbrev e8819 : Expr := (Expr.lam e1 e8818)
private abbrev e10585 : Expr := (Expr.app e1913 e8)
private abbrev e10586 : Expr := (Expr.pi e330 e10585)
private abbrev e10587 : Expr := (Expr.pi e1 e10586)
private abbrev e10588 : Expr := (Expr.pi e1 e10587)
private abbrev e2016 : Expr := (Expr.app e2015 e8)
private abbrev e2017 : Expr := (Expr.lam e330 e2016)
private abbrev e2018 : Expr := (Expr.lam e1 e2017)
private abbrev e2019 : Expr := (Expr.lam e1 e2018)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c20 : G.1.constType 162 0 e116 0
  c22 : G.1.constType 159 0 e124 0
  c23 : G.1.constType 158 1 e143 0
  c26 : G.1.constType 157 1 e151 0
  c28 : G.1.constType 155 0 e123 0
  c34 : G.1.constType 1121 0 e391 0
  c36 : G.1.constType 1133 0 e422 0
  c37 : G.1.constType 1109 0 e460 0
  c47 : G.1.constType 978 1 e590 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  c53 : G.1.constType 3 1 e633 0
  c63 : G.1.constType 10 1 e938 0
  c64 : G.1.constType 4 1 e119 0
  c65 : G.1.constType 7 2 e947 0
  c70 : G.1.constType 100 3 e1120 0
  c71 : G.1.constType 81 1 e1103 0
  c73 : G.1.constType 101 1 e1137 0
  c76 : G.1.constType 95 1 e1154 0
  c77 : G.1.constType 96 0 e1171 0
  c79 : G.1.constType 50 0 e1179 0
  c80 : G.1.constType 14 1 e1187 0
  c81 : G.1.constType 13 1 e1193 0
  c82 : G.1.constType 8 2 e1207 0
  c83 : G.1.constType 5 1 e1211 0
  c84 : G.1.constType 49 0 e1252 0
  c85 : G.1.constType 12 1 e1263 0
  c90 : G.1.constType 1132 0 e1468 0
  c91 : G.1.constType 1110 0 e1482 0
  c93 : G.1.constType 135 0 e1492 0
  c94 : G.1.constType 134 0 e1504 0
  c95 : G.1.constType 184 1 e1516 0
  c105 : G.1.constType 166 1 e1681 0
  c106 : G.1.constType 165 0 e1686 0
  c107 : G.1.constType 182 0 e1701 0
  c108 : G.1.constType 177 0 e1716 0
  c113 : G.1.constType 110 3 e1819 0
  c115 : G.1.constType 111 1 e1831 0
  c117 : G.1.constType 106 0 e1835 0
  c118 : G.1.constType 189 0 e1854 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v22 : G.1.constValue 159 e200 0
  v23 : G.1.constValue 158 e183 0
  v26 : G.1.constValue 157 e167 0
  v37 : G.1.constValue 1109 e465 0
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
  v91 : G.1.constValue 1110 e1486 0
  v93 : G.1.constValue 135 e1889 0
  v94 : G.1.constValue 134 e1878 0
  v95 : G.1.constValue 184 e1663 0
  v105 : G.1.constValue 166 e1710 0
  v106 : G.1.constValue 165 e1689 0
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
  plain22 : G.1.natOpClass 159 = 0
  elim22 : G.1.eliminator 159 = false
  plain23 : G.1.natOpClass 158 = 0
  elim23 : G.1.eliminator 158 = false
  plain26 : G.1.natOpClass 157 = 0
  elim26 : G.1.eliminator 157 = false
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
  plain30 : G.1.natOpClass 163 = 0
  elim30 : G.1.eliminator 163 = false
  plain37 : G.1.natOpClass 1109 = 0
  elim37 : G.1.eliminator 1109 = false
  plain51 : G.1.natOpClass 1 = 0
  elim51 : G.1.eliminator 1 = false
  plain52 : G.1.natOpClass 11 = 0
  elim52 : G.1.eliminator 11 = false
  plain63 : G.1.natOpClass 10 = 0
  elim63 : G.1.eliminator 10 = false
  plain64 : G.1.natOpClass 4 = 0
  elim64 : G.1.eliminator 4 = false
  plain65 : G.1.natOpClass 7 = 0
  elim65 : G.1.eliminator 7 = false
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
  plain91 : G.1.natOpClass 1110 = 0
  elim91 : G.1.eliminator 1110 = false
  plain93 : G.1.natOpClass 135 = 0
  elim93 : G.1.eliminator 135 = false
  plain94 : G.1.natOpClass 134 = 0
  elim94 : G.1.eliminator 134 = false
  plain95 : G.1.natOpClass 184 = 0
  elim95 : G.1.eliminator 184 = false
  plain105 : G.1.natOpClass 166 = 0
  elim105 : G.1.eliminator 166 = false
  plain106 : G.1.natOpClass 165 = 0
  elim106 : G.1.eliminator 165 = false
  plain118 : G.1.natOpClass 189 = 0
  elim118 : G.1.eliminator 189 = false
  bool : NatReflectsReduction.BoolColumns G
  add : NatWitnessAdd.Slots G
  decidable : DecidableClass.Slots G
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
  class6 : G.1.natOpClass 70 = 0
  class7 : G.1.natOpClass 65 = 0
  class8 : G.1.natOpClass 2 = 15
  class28 : G.1.natOpClass 155 = 0
  class53 : G.1.natOpClass 3 = 0
  class65 : G.1.natOpClass 7 = 0
  class79 : G.1.natOpClass 50 = 1
  class81 : G.1.natOpClass 13 = 0
  class105 : G.1.natOpClass 166 = 0
  class118 : G.1.natOpClass 189 = 0
  recKind53 : G.1.kind 3 = .recursorSlot
  recPrivate53 : G.1.slotPrivate 3 = false
  recData53 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false
  notCtor16258 : G.1.kind 13 ≠ .ctorSlot
  notCtor16261 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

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

private theorem h724 (s : Reads G) : Core.Red G.1 G.2 e4523 e4566 :=
  baseFull (.red_app e97 e4385 e4522 (h131 s) ⟨by decide, by decide⟩)

private theorem h727 (s : Reads G) : Core.Red G.1 G.2 e201 e200 :=
  baseFull (.red_delta 159 0 0 [] e200 e124 e200 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h752 (s : Reads G) : Core.Red G.1 G.2 e4566 e4579 :=
  baseFull (.red_app e4385 e4401 e4522 (h163 s) ⟨by decide, by decide⟩)

private theorem h754 (s : Reads G) : Core.Red G.1 G.2 e4579 e4581 :=
  baseFull (.red_app e4401 e30 e4522 (h173 s) ⟨by decide, by decide⟩)

private theorem h781 (s : Reads G) : Core.Red G.1 G.2 e184 e4593 :=
  baseFull (.red_delta 158 1 0 [(Level.succ Level.zero)] e183 e143 e4593 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h782 (s : Reads G) : Core.Red G.1 G.2 e187 e4594 :=
  baseFull (.red_app e184 e4593 e186 (h781 s) ⟨by decide, by decide⟩)

private theorem h823 (s : Reads G) : Core.Red G.1 G.2 e4594 e4615 :=
  baseFull (.red_beta e4583 e4592 e186 e4615 (by exact plugCorrect [e186] rfl e4592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h898 (s : Reads G) : Core.Red G.1 G.2 e4584 e4650 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e167 e151 e4650 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h4887 (s : Reads G) : Core.Check G.1 G.2 e591 e6052 :=
  baseFull (.check_const 978 1 0 [Level.zero] e590 e6052 rfl s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5172 (s : Reads G) : Core.Check G.1 G.2 e6135 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h6020 (s : Reads G) : Core.Check G.1 G.2 e6400 e28 :=
  baseFull (.check_app e41 e4522 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6021 (s : Reads G) : Core.Check G.1 G.2 e6401 e9 :=
  baseFull (.check_app e6400 e4352 e28 e1 e9 e1 e9 (h6020 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7014 (s : Reads G) : Core.Check G.1 G.2 e6792 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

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

private theorem h9167 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4352 true :=
  baseFull (.stuck_fvar e4352 e1 0 [] (by decide) (Spine.spine_head e4352 (fun _ _ h => nomatch h)))

private theorem h9168 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4353 false :=
  baseFull (.stuck_succ 2 e4352 e4352 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h9167 s))

private theorem h9169 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4353 e4352 :=
  baseFull (.nat_safe_stuck e32 e4352 (h9168 s) ⟨by decide, by decide⟩)

private theorem h9204 (s : Reads G) : Core.Red G.1 G.2 e7528 e7543 :=
  baseFull (.red_beta e7510 e7525 e7484 e7543 (by exact plugCorrect [e7484] rfl e7525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9205 (s : Reads G) : Core.Red G.1 G.2 e7529 e7544 :=
  baseFull (.red_app e7528 e7543 e7486 (h9204 s) ⟨by decide, by decide⟩)

private theorem h9220 (s : Reads G) : Core.Red G.1 G.2 e7544 e7549 :=
  baseFull (.red_beta e7532 e7542 e7486 e7549 (by exact plugCorrect [e7486] rfl e7542 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9221 (s : Reads G) : Core.Red G.1 G.2 e7529 e7549 :=
  baseFull (.red_trans e7529 e7544 e7549 (h9205 s) (h9220 s) ⟨by decide, by decide⟩)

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

private theorem h9794 (s : Reads G) : Core.Red G.1 G.2 e7734 e7771 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e1157 e1154 e7771 rfl s.plain76 s.elim76 s.v76 s.c76 (by lv) ⟨by decide, by decide⟩)

private theorem h9795 (s : Reads G) : Core.Red G.1 G.2 e7749 e7772 :=
  baseFull (.red_app e7734 e7771 e1 (h9794 s) ⟨by decide, by decide⟩)

private theorem h9796 (s : Reads G) : Core.Red G.1 G.2 e7758 e7773 :=
  baseFull (.red_app e7749 e7772 e1311 (h9795 s) ⟨by decide, by decide⟩)

private theorem h9801 (s : Reads G) : Core.Red G.1 G.2 e7772 e7776 :=
  baseFull (.red_beta e0 e7770 e1 e7776 (by exact plugCorrect [e1] rfl e7770 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9802 (s : Reads G) : Core.Red G.1 G.2 e7773 e7777 :=
  baseFull (.red_app e7772 e7776 e1311 (h9801 s) ⟨by decide, by decide⟩)

private theorem h9805 (s : Reads G) : Core.Red G.1 G.2 e7777 e7778 :=
  baseFull (.red_beta e1171 e1155 e1311 e7778 (by exact plugCorrect [e1311] rfl e1155 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9806 (s : Reads G) : Core.Red G.1 G.2 e7773 e7778 :=
  baseFull (.red_trans e7773 e7777 e7778 (h9802 s) (h9805 s) ⟨by decide, by decide⟩)

private theorem h9810 (s : Reads G) : Core.Red G.1 G.2 e1311 e1310 :=
  baseFull (.red_delta 96 0 0 [] e1310 e1171 e1310 rfl s.plain77 s.elim77 s.v77 s.c77 (by lv) ⟨by decide, by decide⟩)

private theorem h9816 (s : Reads G) : Core.Red G.1 G.2 e7778 e1309 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e1311 e1310 e1309 (.inr (h9810 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e1309],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e1309],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h9855 (s : Reads G) : Core.Red G.1 G.2 e1244 e7802 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e1243 e1187 e7802 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h9856 (s : Reads G) : Core.Red G.1 G.2 e1246 e7803 :=
  baseFull (.red_app e1244 e7802 e1245 (h9855 s) ⟨by decide, by decide⟩)

private theorem h9857 (s : Reads G) : Core.Red G.1 G.2 e7788 e7804 :=
  baseFull (.red_app e1246 e7803 e1318 (h9856 s) ⟨by decide, by decide⟩)

private theorem h9858 (s : Reads G) : Core.Red G.1 G.2 e7789 e7805 :=
  baseFull (.red_app e7788 e7804 e1304 (h9857 s) ⟨by decide, by decide⟩)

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

private theorem h10209 (s : Reads G) : Core.Red G.1 G.2 e1304 e1303 :=
  baseFull (.red_delta 49 0 0 [] e1303 e1252 e1303 rfl s.plain84 s.elim84 s.v84 s.c84 (by lv) ⟨by decide, by decide⟩)

private theorem h10210 (s : Reads G) : Core.Red G.1 G.2 e7958 e7968 :=
  baseFull (.red_app e1304 e1303 e7910 (h10209 s) ⟨by decide, by decide⟩)

private theorem h10211 (s : Reads G) : Core.Red G.1 G.2 e7964 e7969 :=
  baseFull (.red_app e7958 e7968 e7949 (h10210 s) ⟨by decide, by decide⟩)

private theorem h10229 (s : Reads G) : Core.Red G.1 G.2 e7968 e7977 :=
  baseFull (.red_beta e1 e1302 e7910 e7977 (by exact plugCorrect [e7910] rfl e1302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10230 (s : Reads G) : Core.Red G.1 G.2 e7969 e7978 :=
  baseFull (.red_app e7968 e7977 e7949 (h10229 s) ⟨by decide, by decide⟩)

private theorem h10236 (s : Reads G) : Core.Red G.1 G.2 e7978 e7980 :=
  baseFull (.red_beta e7971 e7976 e7949 e7980 (by exact plugCorrect [e7949] rfl e7976 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10237 (s : Reads G) : Core.Red G.1 G.2 e7969 e7980 :=
  baseFull (.red_trans e7969 e7978 e7980 (h10230 s) (h10236 s) ⟨by decide, by decide⟩)

private theorem h10267 (s : Reads G) : Core.Red G.1 G.2 e1281 e7997 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e1280 e1263 e7997 rfl s.plain85 s.elim85 s.v85 s.c85 (by lv) ⟨by decide, by decide⟩)

private theorem h10268 (s : Reads G) : Core.Red G.1 G.2 e1285 e7998 :=
  baseFull (.red_app e1281 e7997 e1284 (h10267 s) ⟨by decide, by decide⟩)

private theorem h10310 (s : Reads G) : Core.Red G.1 G.2 e7998 e8021 :=
  baseFull (.red_beta e7987 e7996 e1284 e8021 (by exact plugCorrect [e1284] rfl e7996 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e7988 e8059 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e644 e625 e8059 rfl s.plain52 s.elim52 s.v52 s.c52 (by lv) ⟨by decide, by decide⟩)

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

private theorem h10600 (s : Reads G) : Core.Red G.1 G.2 e7888 e8150 :=
  baseFull (.red_app e1304 e1303 e612 (h10209 s) ⟨by decide, by decide⟩)

private theorem h10601 (s : Reads G) : Core.Red G.1 G.2 e7889 e8151 :=
  baseFull (.red_app e7888 e8150 e7836 (h10600 s) ⟨by decide, by decide⟩)

private theorem h10616 (s : Reads G) : Core.Red G.1 G.2 e8150 e8158 :=
  baseFull (.red_beta e1 e1302 e612 e8158 (by exact plugCorrect [e612] rfl e1302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10617 (s : Reads G) : Core.Red G.1 G.2 e8151 e8159 :=
  baseFull (.red_app e8150 e8158 e7836 (h10616 s) ⟨by decide, by decide⟩)

private theorem h10624 (s : Reads G) : Core.Red G.1 G.2 e8159 e8161 :=
  baseFull (.red_beta e1288 e8157 e7836 e8161 (by exact plugCorrect [e7836] rfl e8157 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10625 (s : Reads G) : Core.Red G.1 G.2 e8151 e8161 :=
  baseFull (.red_trans e8151 e8159 e8161 (h10617 s) (h10624 s) ⟨by decide, by decide⟩)

private theorem h12419 (s : Reads G) : Core.Check G.1 G.2 e8782 e9 :=
  baseFull (.check_app e75 e4522 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12450 (s : Reads G) : Core.Check G.1 G.2 e8802 e28 :=
  baseFull (.check_app e41 e6792 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12451 (s : Reads G) : Core.Check G.1 G.2 e8803 e9 :=
  baseFull (.check_app e8802 e4352 e28 e1 e9 e1 e9 (h12450 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12461 (s : Reads G) : Core.Check G.1 G.2 e1890 e1492 :=
  baseFull (.check_const 135 0 0 [] e1492 e1492 rfl s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h12464 (s : Reads G) : Core.Check G.1 G.2 e8783 e8813 :=
  baseFull (.check_app e1890 e4522 e1492 e1 e1491 e1 e8813 (h12461 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1491 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12465 (s : Reads G) : Core.Check G.1 G.2 e8793 e8782 :=
  baseFull (.check_fvar 2 e8782 ⟨by decide, by decide⟩)

private theorem h12467 (s : Reads G) : Core.Check G.1 G.2 e8794 e1490 :=
  baseFull (.check_app e8783 e8793 e8813 e8782 e1490 e8782 e1490 (h12464 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e1490 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12470 (s : Reads G) : Core.Check G.1 G.2 e8795 e8815 :=
  baseFull (.check_app e8794 e4352 e1490 e1 e1489 e1 e8815 (h12467 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12473 (s : Reads G) : Core.Check G.1 G.2 e8804 e8816 :=
  baseFull (.check_app e8795 e6792 e8815 e1 e8814 e1 e8816 (h12470 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e8814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12474 (s : Reads G) : Core.Check G.1 G.2 e8809 e8803 :=
  baseFull (.check_fvar 4 e8803 ⟨by decide, by decide⟩)

private theorem h12476 (s : Reads G) : Core.Check G.1 G.2 e8810 e1 :=
  baseFull (.check_app e8804 e8809 e8816 e8803 e1 e8803 e1 (h12473 s) (.inl rfl) (h12474 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8809] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12478 (s : Reads G) : Core.Check G.1 G.2 e8811 e28 :=
  baseFull (.check_app e41 e8810 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h12476 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8810] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12479 (s : Reads G) : Core.Check G.1 G.2 e8812 e9 :=
  baseFull (.check_app e8811 e4522 e28 e1 e9 e1 e9 (h12478 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12480 (s : Reads G) : Core.Check G.1 G.2 e8808 e9 :=
  baseFull (.check_pi e8803 e8807 e8812 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8809] rfl e8807 0 (by decide)) (h12451 s) (.inl rfl) (h12479 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12481 (s : Reads G) : Core.Check G.1 G.2 e8801 e9 :=
  baseFull (.check_pi e1 e8800 e8808 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6792] rfl e8800 0 (by decide)) (h1 s) (.inl rfl) (h12480 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12482 (s : Reads G) : Core.Check G.1 G.2 e8792 e9 :=
  baseFull (.check_pi e8782 e8791 e8801 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8793] rfl e8791 0 (by decide)) (h12419 s) (.inl rfl) (h12481 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12483 (s : Reads G) : Core.Check G.1 G.2 e8781 e9 :=
  baseFull (.check_pi e1 e8780 e8792 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e8780 0 (by decide)) (h1 s) (.inl rfl) (h12482 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12484 (s : Reads G) : Core.Check G.1 G.2 e1902 e9 :=
  baseFull (.check_pi e1 e1901 e8781 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e1901 0 (by decide)) (h1 s) (.inl rfl) (h12483 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12742 (s : Reads G) : Core.Check G.1 G.2 e1903 e8980 :=
  baseFull (.check_const 3 1 0 [Level.zero] e633 e8980 rfl s.c53 (by lv) ⟨by decide, by decide⟩)

private theorem h12773 (s : Reads G) : Core.Check G.1 G.2 e8989 e28 :=
  baseFull (.check_app e41 e6135 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12775 (s : Reads G) : Core.Check G.1 G.2 e8990 e9 :=
  baseFull (.check_app e8989 e6792 e28 e1 e9 e1 e9 (h12773 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12787 (s : Reads G) : Core.Check G.1 G.2 e8982 e9001 :=
  baseFull (.check_app e8794 e6792 e1490 e1 e1489 e1 e9001 (h12467 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12790 (s : Reads G) : Core.Check G.1 G.2 e8991 e9002 :=
  baseFull (.check_app e8982 e6135 e9001 e1 e9000 e1 e9002 (h12787 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e9000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12791 (s : Reads G) : Core.Check G.1 G.2 e8996 e8990 :=
  baseFull (.check_fvar 5 e8990 ⟨by decide, by decide⟩)

private theorem h12793 (s : Reads G) : Core.Check G.1 G.2 e8997 e1 :=
  baseFull (.check_app e8991 e8996 e9002 e8990 e1 e8990 e1 (h12790 s) (.inl rfl) (h12791 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8996] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12795 (s : Reads G) : Core.Check G.1 G.2 e8998 e28 :=
  baseFull (.check_app e41 e8997 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h12793 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8997] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12796 (s : Reads G) : Core.Check G.1 G.2 e8999 e9 :=
  baseFull (.check_app e8998 e4522 e28 e1 e9 e1 e9 (h12795 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12797 (s : Reads G) : Core.Check G.1 G.2 e8995 e9 :=
  baseFull (.check_pi e8990 e8994 e8999 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8996] rfl e8994 0 (by decide)) (h12775 s) (.inl rfl) (h12796 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12798 (s : Reads G) : Core.Check G.1 G.2 e8988 e9 :=
  baseFull (.check_pi e1 e8987 e8995 e0 e9 4 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6135] rfl e8987 0 (by decide)) (h1 s) (.inl rfl) (h12797 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12799 (s : Reads G) : Core.Check G.1 G.2 e8924 e28 :=
  baseFull (.check_lam e1 e8923 e8988 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6792] rfl e8923 0 (by decide)) (h1 s) (.inl rfl) (h12798 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12819 (s : Reads G) : Core.Check G.1 G.2 e8925 e9010 :=
  baseFull (.check_app e1903 e8924 e8980 e28 e632 e28 e9010 (h12742 s) (.inl rfl) (h12799 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8924] rfl e632 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12838 (s : Reads G) : Core.Check G.1 G.2 e9011 e9 :=
  baseFull (.check_app e8802 e612 e28 e1 e9 e1 e9 (h12450 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12862 (s : Reads G) : Core.Check G.1 G.2 e9012 e9032 :=
  baseFull (.check_app e591 e9011 e6052 e9 e6051 e9 e9032 (h4887 s) (.inl rfl) (h12838 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9011] rfl e6051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12868 (s : Reads G) : Core.Check G.1 G.2 e8926 e9034 :=
  baseFull (.check_app e8794 e612 e1490 e1 e1489 e1 e9034 (h12467 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12870 (s : Reads G) : Core.Check G.1 G.2 e9013 e9035 :=
  baseFull (.check_app e8926 e6792 e9034 e1 e9033 e1 e9035 (h12868 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e9033 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12871 (s : Reads G) : Core.Check G.1 G.2 e9022 e9011 :=
  baseFull (.check_fvar 4 e9011 ⟨by decide, by decide⟩)

private theorem h12873 (s : Reads G) : Core.Check G.1 G.2 e9023 e1 :=
  baseFull (.check_app e9013 e9022 e9035 e9011 e1 e9011 e1 (h12870 s) (.inl rfl) (h12871 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9022] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12875 (s : Reads G) : Core.Check G.1 G.2 e9024 e28 :=
  baseFull (.check_app e41 e9023 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h12873 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9023] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12876 (s : Reads G) : Core.Check G.1 G.2 e9025 e9 :=
  baseFull (.check_app e9024 e4522 e28 e1 e9 e1 e9 (h12875 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12883 (s : Reads G) : Core.Check G.1 G.2 e9026 e9037 :=
  baseFull (.check_app e9012 e9025 e9032 e9 e9031 e9 e9037 (h12862 s) (.inl rfl) (h12876 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9025] rfl e9031 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12885 (s : Reads G) : Core.Check G.1 G.2 e9027 e9036 :=
  baseFull (.check_app e9026 e9022 e9037 e9011 e9036 e9011 e9036 (h12883 s) (.inl rfl) (h12871 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9022] rfl e9036 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12887 (s : Reads G) : Core.Check G.1 G.2 e1925 e391 :=
  baseFull (.check_const 1121 0 0 [] e391 e391 rfl s.c34 (by lv) ⟨by decide, by decide⟩)

private theorem h12892 (s : Reads G) : Core.Check G.1 G.2 e9019 e9039 :=
  baseFull (.check_app e1925 e6792 e391 e1 e390 e1 e9039 (h12887 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e390 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12893 (s : Reads G) : Core.Red G.1 G.2 e8802 e9040 :=
  baseFull (.red_app e41 e4391 e6792 (h139 s) ⟨by decide, by decide⟩)

private theorem h12894 (s : Reads G) : Core.Red G.1 G.2 e9038 e9041 :=
  baseFull (.red_app e8802 e9040 e74 (h12893 s) ⟨by decide, by decide⟩)

private theorem h12895 (s : Reads G) : Core.Red G.1 G.2 e9011 e9042 :=
  baseFull (.red_app e8802 e9040 e612 (h12893 s) ⟨by decide, by decide⟩)

private theorem h12896 (s : Reads G) : Core.Red G.1 G.2 e9040 e9043 :=
  baseFull (.red_app e4391 e4396 e6792 (h150 s) ⟨by decide, by decide⟩)

private theorem h12897 (s : Reads G) : Core.Red G.1 G.2 e9042 e9044 :=
  baseFull (.red_app e9040 e9043 e612 (h12896 s) ⟨by decide, by decide⟩)

private theorem h12898 (s : Reads G) : Core.Red G.1 G.2 e9041 e9045 :=
  baseFull (.red_app e9040 e9043 e74 (h12896 s) ⟨by decide, by decide⟩)

private theorem h12899 (s : Reads G) : Core.Red G.1 G.2 e9043 e9046 :=
  baseFull (.red_app e4396 e38 e6792 (h183 s) ⟨by decide, by decide⟩)

private theorem h12900 (s : Reads G) : Core.Red G.1 G.2 e9045 e9047 :=
  baseFull (.red_app e9043 e9046 e74 (h12899 s) ⟨by decide, by decide⟩)

private theorem h12901 (s : Reads G) : Core.Red G.1 G.2 e9044 e9048 :=
  baseFull (.red_app e9043 e9046 e612 (h12899 s) ⟨by decide, by decide⟩)

private theorem h12907 (s : Reads G) : Core.DefEq G.1 G.2 e9048 e9047 true :=
  baseFull (.defeq_app e9046 e612 e9046 e74 true true (fun h => (h rfl).elim) (fun _ => h8600 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6792,e612]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6792,e74]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12908 (s : Reads G) : Core.DefEq G.1 G.2 e9044 e9047 true :=
  baseFull (.defeq_red e9044 e9048 e9047 true true true (h12901 s) (fun _ => h12907 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12909 (s : Reads G) : Core.DefEq G.1 G.2 e9047 e9044 true :=
  baseFull (.defeq_symm e9047 e9044 true true (h12908 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12910 (s : Reads G) : Core.DefEq G.1 G.2 e9045 e9044 true :=
  baseFull (.defeq_red e9045 e9047 e9044 true true true (h12900 s) (fun _ => h12909 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12911 (s : Reads G) : Core.DefEq G.1 G.2 e9041 e9044 true :=
  baseFull (.defeq_red e9041 e9045 e9044 true true true (h12898 s) (fun _ => h12910 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12912 (s : Reads G) : Core.DefEq G.1 G.2 e9044 e9041 true :=
  baseFull (.defeq_symm e9044 e9041 true true (h12911 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12913 (s : Reads G) : Core.DefEq G.1 G.2 e9042 e9041 true :=
  baseFull (.defeq_red e9042 e9044 e9041 true true true (h12897 s) (fun _ => h12912 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12914 (s : Reads G) : Core.DefEq G.1 G.2 e9011 e9041 true :=
  baseFull (.defeq_red e9011 e9042 e9041 true true true (h12895 s) (fun _ => h12913 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12915 (s : Reads G) : Core.DefEq G.1 G.2 e9041 e9011 true :=
  baseFull (.defeq_symm e9041 e9011 true true (h12914 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12916 (s : Reads G) : Core.DefEq G.1 G.2 e9038 e9011 true :=
  baseFull (.defeq_red e9038 e9041 e9011 true true true (h12894 s) (fun _ => h12915 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12921 (s : Reads G) : Core.DefEq G.1 G.2 e9039 e9029 true :=
  baseFull (.defeq_app e193 e9038 e193 e9011 true true (fun h => (h rfl).elim) (fun _ => h12916 s) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e9038]) s.elim28 s.plain28) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e9011]) s.elim28 s.plain28) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12923 (s : Reads G) : Core.Check G.1 G.2 e9028 e9025 :=
  baseFull (.check_app e9027 e9019 e9036 e9029 e9025 e9039 e9025 (h12885 s) (.inl rfl) (h12892 s) (fun _ => h12921 s) (by exact plugCorrect [e9019] rfl e9025 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12931 (s : Reads G) : Core.Check G.1 G.2 e9021 e9049 :=
  baseFull (.check_lam e9011 e9020 e9028 e9025 e9016 e9 4 Level.zero (by decide) (by exact plugCorrect [e9022] rfl e9020 0 (by decide)) (h12838 s) (.inl rfl) (h12923 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12947 (s : Reads G) : Core.Check G.1 G.2 e8935 e9051 :=
  baseFull (.check_lam e1 e8934 e9021 e9049 e9050 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6792] rfl e8934 0 (by decide)) (h1 s) (.inl rfl) (h12931 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12959 (s : Reads G) : Core.Red G.1 G.2 e9003 e9051 :=
  baseFull (.red_beta e1 e8923 e612 e9051 (by exact plugCorrect [e612] rfl e8923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12962 (s : Reads G) : Core.DefEq G.1 G.2 e9003 e9051 true :=
  baseFull (.defeq_red e9003 e9051 e9051 true true false (h12959 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9051 [] (Spine.spine_head e9051 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12963 (s : Reads G) : Core.DefEq G.1 G.2 e9051 e9003 true :=
  baseFull (.defeq_symm e9051 e9003 true true (h12962 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12965 (s : Reads G) : Core.Check G.1 G.2 e8936 e9009 :=
  baseFull (.check_app e8925 e8935 e9010 e9003 e9009 e9051 e9009 (h12819 s) (.inl rfl) (h12947 s) (fun _ => h12963 s) (by exact plugCorrect [e8935] rfl e9009 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13172 (s : Reads G) : Core.Check G.1 G.2 e9102 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h13174 (s : Reads G) : Core.Check G.1 G.2 e9103 e28 :=
  baseFull (.check_app e41 e9102 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13175 (s : Reads G) : Core.Check G.1 G.2 e6932 e1 :=
  baseFull (.check_app e32 e6792 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13177 (s : Reads G) : Core.Check G.1 G.2 e9104 e9 :=
  baseFull (.check_app e9103 e6932 e28 e1 e9 e1 e9 (h13174 s) (.inl rfl) (h13175 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6932] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13234 (s : Reads G) : Core.Check G.1 G.2 e1711 e9186 :=
  baseFull (.check_const 166 1 0 [(Level.succ Level.zero)] e1681 e9186 rfl s.c105 (by lv) ⟨by decide, by decide⟩)

private theorem h13244 (s : Reads G) : Core.Check G.1 G.2 e1712 e9192 :=
  baseFull (.check_app e1711 e1 e9186 e0 e1680 e0 e9192 (h13234 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e1680 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13246 (s : Reads G) : Core.Check G.1 G.2 e9105 e9 :=
  baseFull (.check_app e4523 e9102 e28 e1 e9 e1 e9 (h661 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13262 (s : Reads G) : Core.Check G.1 G.2 e9106 e9197 :=
  baseFull (.check_app e1712 e9105 e9192 e9 e9191 e9 e9197 (h13244 s) (.inl rfl) (h13246 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9105] rfl e9191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13264 (s : Reads G) : Core.Check G.1 G.2 e1808 e1716 :=
  baseFull (.check_const 177 0 0 [] e1716 e1716 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h13267 (s : Reads G) : Core.Check G.1 G.2 e8843 e9199 :=
  baseFull (.check_app e1808 e4522 e1716 e1 e1715 e1 e9199 (h13264 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13272 (s : Reads G) : Core.Check G.1 G.2 e9107 e9127 :=
  baseFull (.check_app e8843 e9102 e9199 e1 e9198 e1 e9127 (h13267 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e9198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13274 (s : Reads G) : Core.Check G.1 G.2 e9108 e9196 :=
  baseFull (.check_app e9106 e9107 e9197 e9127 e9196 e9127 e9196 (h13262 s) (.inl rfl) (h13272 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9107] rfl e9196 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13291 (s : Reads G) : Core.Check G.1 G.2 e1820 e9211 :=
  baseFull (.check_const 110 3 0 [Level.zero,Level.zero,Level.zero] e1819 e9211 rfl s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h13299 (s : Reads G) : Core.Check G.1 G.2 e1821 e9217 :=
  baseFull (.check_app e1820 e1 e9211 e0 e9210 e0 e9217 (h13291 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e9210 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13305 (s : Reads G) : Core.Check G.1 G.2 e1822 e9221 :=
  baseFull (.check_app e1821 e1 e9217 e0 e9216 e0 e9221 (h13299 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e9216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13309 (s : Reads G) : Core.Check G.1 G.2 e1823 e9223 :=
  baseFull (.check_app e1822 e1 e9221 e7652 e9220 e0 e9223 (h13305 s) (.inl rfl) (h1 s) (fun _ => h9593 s) (by exact plugCorrect [e1] rfl e9220 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13318 (s : Reads G) : Core.Check G.1 G.2 e1832 e9229 :=
  baseFull (.check_const 111 1 0 [Level.zero] e1831 e9229 rfl s.c115 (by lv) ⟨by decide, by decide⟩)

private theorem h13326 (s : Reads G) : Core.Check G.1 G.2 e1833 e9230 :=
  baseFull (.check_app e1832 e1 e9229 e0 e9228 e0 e9230 (h13318 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e9228 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13328 (s : Reads G) : Core.Check G.1 G.2 e1836 e1835 :=
  baseFull (.check_const 106 0 0 [] e1835 e1835 rfl s.c117 (by lv) ⟨by decide, by decide⟩)

private theorem h13330 (s : Reads G) : Core.Check G.1 G.2 e1837 e9222 :=
  baseFull (.check_app e1833 e1836 e9230 e1835 e9222 e1835 e9222 (h13326 s) (.inl rfl) (h13328 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1836] rfl e9222 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13332 (s : Reads G) : Core.Check G.1 G.2 e1838 e1179 :=
  baseFull (.check_app e1823 e1837 e9223 e9222 e1179 e9222 e1179 (h13309 s) (.inl rfl) (h13330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1837] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13334 (s : Reads G) : Core.Check G.1 G.2 e9109 e31 :=
  baseFull (.check_app e1838 e9102 e1179 e1 e31 e1 e31 (h13332 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13335 (s : Reads G) : Core.Check G.1 G.2 e9110 e1 :=
  baseFull (.check_app e9109 e4522 e31 e1 e1 e1 e1 (h13334 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13344 (s : Reads G) : Core.Check G.1 G.2 e9111 e9233 :=
  baseFull (.check_app e8982 e9110 e9001 e1 e9000 e1 e9233 (h12787 s) (.inl rfl) (h13335 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9110] rfl e9000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13346 (s : Reads G) : Core.Check G.1 G.2 e1855 e1854 :=
  baseFull (.check_const 189 0 0 [] e1854 e1854 rfl s.c118 (by lv) ⟨by decide, by decide⟩)

private theorem h13371 (s : Reads G) : Core.Check G.1 G.2 e9112 e9243 :=
  baseFull (.check_app e1855 e9102 e1854 e1 e1853 e1 e9243 (h13346 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13385 (s : Reads G) : Core.Check G.1 G.2 e9113 e9248 :=
  baseFull (.check_app e9112 e4522 e9243 e1 e9242 e1 e9248 (h13371 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9242 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13400 (s : Reads G) : Core.Check G.1 G.2 e9114 e9254 :=
  baseFull (.check_app e9113 e6792 e9248 e1 e9247 e1 e9254 (h13385 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e9247 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13402 (s : Reads G) : Core.Check G.1 G.2 e9115 e9253 :=
  baseFull (.check_app e9114 e8793 e9254 e8782 e9253 e8782 e9253 (h13400 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e9253 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13403 (s : Reads G) : Core.Check G.1 G.2 e9200 e9105 :=
  baseFull (.check_fvar 7 e9105 ⟨by decide, by decide⟩)

private theorem h13405 (s : Reads G) : Core.Check G.1 G.2 e9201 e9252 :=
  baseFull (.check_app e9115 e9200 e9253 e9105 e9252 e9105 e9252 (h13402 s) (.inl rfl) (h13403 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9200] rfl e9252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13406 (s : Reads G) : Core.Check G.1 G.2 e9160 e9104 :=
  baseFull (.check_fvar 6 e9104 ⟨by decide, by decide⟩)

private theorem h13407 (s : Reads G) : Core.Red G.1 G.2 e9103 e9255 :=
  baseFull (.red_app e41 e4391 e9102 (h139 s) ⟨by decide, by decide⟩)

private theorem h13408 (s : Reads G) : Core.Red G.1 G.2 e9104 e9256 :=
  baseFull (.red_app e9103 e9255 e6932 (h13407 s) ⟨by decide, by decide⟩)

private theorem h13409 (s : Reads G) : Core.Red G.1 G.2 e9251 e9257 :=
  baseFull (.red_app e9103 e9255 e9250 (h13407 s) ⟨by decide, by decide⟩)

private theorem h13410 (s : Reads G) : Core.Red G.1 G.2 e9255 e9258 :=
  baseFull (.red_app e4391 e4396 e9102 (h150 s) ⟨by decide, by decide⟩)

private theorem h13411 (s : Reads G) : Core.Red G.1 G.2 e9257 e9259 :=
  baseFull (.red_app e9255 e9258 e9250 (h13410 s) ⟨by decide, by decide⟩)

private theorem h13412 (s : Reads G) : Core.Red G.1 G.2 e9256 e9260 :=
  baseFull (.red_app e9255 e9258 e6932 (h13410 s) ⟨by decide, by decide⟩)

private theorem h13413 (s : Reads G) : Core.Red G.1 G.2 e9258 e9261 :=
  baseFull (.red_app e4396 e38 e9102 (h183 s) ⟨by decide, by decide⟩)

private theorem h13414 (s : Reads G) : Core.Red G.1 G.2 e9260 e9262 :=
  baseFull (.red_app e9258 e9261 e6932 (h13413 s) ⟨by decide, by decide⟩)

private theorem h13415 (s : Reads G) : Core.Red G.1 G.2 e9259 e9263 :=
  baseFull (.red_app e9258 e9261 e9250 (h13413 s) ⟨by decide, by decide⟩)

private theorem h13416 (s : Reads G) : Core.Red G.1 G.2 e9249 e9264 :=
  baseFull (.red_app e1313 e7715 e6792 (h9689 s) ⟨by decide, by decide⟩)

private theorem h13417 (s : Reads G) : Core.Red G.1 G.2 e9250 e9265 :=
  baseFull (.red_app e9249 e9264 e1318 (h13416 s) ⟨by decide, by decide⟩)

private theorem h13418 (s : Reads G) : Core.Red G.1 G.2 e9264 e9266 :=
  baseFull (.red_app e7715 e7727 e6792 (h9713 s) ⟨by decide, by decide⟩)

private theorem h13419 (s : Reads G) : Core.Red G.1 G.2 e9265 e9267 :=
  baseFull (.red_app e9264 e9266 e1318 (h13418 s) ⟨by decide, by decide⟩)

private theorem h13420 (s : Reads G) : Core.Red G.1 G.2 e9266 e9268 :=
  baseFull (.red_app e7727 e7762 e6792 (h9776 s) ⟨by decide, by decide⟩)

private theorem h13425 (s : Reads G) : Core.Red G.1 G.2 e9268 e9271 :=
  baseFull (.red_beta e1 e7761 e6792 e9271 (by exact plugCorrect [e6792] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13426 (s : Reads G) : Core.Red G.1 G.2 e9266 e9271 :=
  baseFull (.red_trans e9266 e9268 e9271 (h13420 s) (h13425 s) ⟨by decide, by decide⟩)

private theorem h13427 (s : Reads G) : Core.Red G.1 G.2 e9267 e9272 :=
  baseFull (.red_app e9266 e9271 e1318 (h13426 s) ⟨by decide, by decide⟩)

private theorem h13430 (s : Reads G) : Core.Red G.1 G.2 e9272 e9273 :=
  baseFull (.red_beta e1 e9270 e1318 e9273 (by exact plugCorrect [e1318] rfl e9270 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13431 (s : Reads G) : Core.Red G.1 G.2 e9267 e9273 :=
  baseFull (.red_trans e9267 e9272 e9273 (h13427 s) (h13430 s) ⟨by decide, by decide⟩)

private theorem h13432 (s : Reads G) : Core.Red G.1 G.2 e9269 e9274 :=
  baseFull (.red_app e7758 e7773 e6792 (h9796 s) ⟨by decide, by decide⟩)

private theorem h13433 (s : Reads G) : Core.Red G.1 G.2 e9273 e9275 :=
  baseFull (.red_app e9269 e9274 e1318 (h13432 s) ⟨by decide, by decide⟩)

private theorem h13434 (s : Reads G) : Core.Red G.1 G.2 e9274 e9276 :=
  baseFull (.red_app e7773 e7778 e6792 (h9806 s) ⟨by decide, by decide⟩)

private theorem h13435 (s : Reads G) : Core.Red G.1 G.2 e9275 e9277 :=
  baseFull (.red_app e9274 e9276 e1318 (h13434 s) ⟨by decide, by decide⟩)

private theorem h13436 (s : Reads G) : Core.Red G.1 G.2 e9276 e9278 :=
  baseFull (.red_app e7778 e1309 e6792 (h9816 s) ⟨by decide, by decide⟩)

private theorem h13437 (s : Reads G) : Core.Red G.1 G.2 e9277 e9279 :=
  baseFull (.red_app e9276 e9278 e1318 (h13436 s) ⟨by decide, by decide⟩)

private theorem h13445 (s : Reads G) : Core.Red G.1 G.2 e9280 e9283 :=
  baseFull (.red_beta e1 e1307 e6792 e9283 (by exact plugCorrect [e6792] rfl e1307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13446 (s : Reads G) : Core.Red G.1 G.2 e9281 e9284 :=
  baseFull (.red_app e9280 e9283 e1318 (h13445 s) ⟨by decide, by decide⟩)

private theorem h13449 (s : Reads G) : Core.Red G.1 G.2 e9284 e9285 :=
  baseFull (.red_beta e1 e9282 e1318 e9285 (by exact plugCorrect [e1318] rfl e9282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13450 (s : Reads G) : Core.Red G.1 G.2 e9281 e9285 :=
  baseFull (.red_trans e9281 e9284 e9285 (h13446 s) (h13449 s) ⟨by decide, by decide⟩)

private theorem h13451 (s : Reads G) : Core.Red G.1 G.2 e9285 e9286 :=
  baseFull (.red_app e7789 e7805 e6792 (h9858 s) ⟨by decide, by decide⟩)

private theorem h13452 (s : Reads G) : Core.Red G.1 G.2 e9286 e9287 :=
  baseFull (.red_app e7805 e7823 e6792 (h9900 s) ⟨by decide, by decide⟩)

private theorem h13453 (s : Reads G) : Core.Red G.1 G.2 e9287 e9288 :=
  baseFull (.red_app e7823 e7964 e6792 (h10206 s) ⟨by decide, by decide⟩)

private theorem h13454 (s : Reads G) : Core.Red G.1 G.2 e9288 e9289 :=
  baseFull (.red_app e7964 e7969 e6792 (h10211 s) ⟨by decide, by decide⟩)

private theorem h13455 (s : Reads G) : Core.Red G.1 G.2 e9289 e9290 :=
  baseFull (.red_app e7969 e7980 e6792 (h10237 s) ⟨by decide, by decide⟩)

private theorem h13466 (s : Reads G) : Core.Red G.1 G.2 e9290 e9295 :=
  baseFull (.red_beta e1 e7979 e6792 e9295 (by exact plugCorrect [e6792] rfl e7979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13467 (s : Reads G) : Core.Red G.1 G.2 e9289 e9295 :=
  baseFull (.red_trans e9289 e9290 e9295 (h13455 s) (h13466 s) ⟨by decide, by decide⟩)

private theorem h13468 (s : Reads G) : Core.Red G.1 G.2 e9291 e9296 :=
  baseFull (.red_app e1285 e7998 e6792 (h10268 s) ⟨by decide, by decide⟩)

private theorem h13469 (s : Reads G) : Core.Red G.1 G.2 e9292 e9297 :=
  baseFull (.red_app e9291 e9296 e7910 (h13468 s) ⟨by decide, by decide⟩)

private theorem h13470 (s : Reads G) : Core.Red G.1 G.2 e9293 e9298 :=
  baseFull (.red_app e9292 e9297 e1290 (h13469 s) ⟨by decide, by decide⟩)

private theorem h13471 (s : Reads G) : Core.Red G.1 G.2 e9294 e9299 :=
  baseFull (.red_app e9293 e9298 e1298 (h13470 s) ⟨by decide, by decide⟩)

private theorem h13472 (s : Reads G) : Core.Red G.1 G.2 e9295 e9300 :=
  baseFull (.red_app e9294 e9299 e7949 (h13471 s) ⟨by decide, by decide⟩)

private theorem h13473 (s : Reads G) : Core.Red G.1 G.2 e9296 e9301 :=
  baseFull (.red_app e7998 e8021 e6792 (h10310 s) ⟨by decide, by decide⟩)

private theorem h13495 (s : Reads G) : Core.Red G.1 G.2 e9301 e9314 :=
  baseFull (.red_beta e1 e8020 e6792 e9314 (by exact plugCorrect [e6792] rfl e8020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13496 (s : Reads G) : Core.Red G.1 G.2 e9296 e9314 :=
  baseFull (.red_trans e9296 e9301 e9314 (h13473 s) (h13495 s) ⟨by decide, by decide⟩)

private theorem h13497 (s : Reads G) : Core.Red G.1 G.2 e9297 e9315 :=
  baseFull (.red_app e9296 e9314 e7910 (h13496 s) ⟨by decide, by decide⟩)

private theorem h13506 (s : Reads G) : Core.Red G.1 G.2 e9315 e9320 :=
  baseFull (.red_beta e1 e9313 e7910 e9320 (by exact plugCorrect [e7910] rfl e9313 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13507 (s : Reads G) : Core.Red G.1 G.2 e9297 e9320 :=
  baseFull (.red_trans e9297 e9315 e9320 (h13497 s) (h13506 s) ⟨by decide, by decide⟩)

private theorem h13508 (s : Reads G) : Core.Red G.1 G.2 e9298 e9321 :=
  baseFull (.red_app e9297 e9320 e1290 (h13507 s) ⟨by decide, by decide⟩)

private theorem h13516 (s : Reads G) : Core.Red G.1 G.2 e9321 e9325 :=
  baseFull (.red_beta e8006 e9319 e1290 e9325 (by exact plugCorrect [e1290] rfl e9319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13517 (s : Reads G) : Core.Red G.1 G.2 e9298 e9325 :=
  baseFull (.red_trans e9298 e9321 e9325 (h13508 s) (h13516 s) ⟨by decide, by decide⟩)

private theorem h13518 (s : Reads G) : Core.Red G.1 G.2 e9299 e9326 :=
  baseFull (.red_app e9298 e9325 e1298 (h13517 s) ⟨by decide, by decide⟩)

private theorem h13525 (s : Reads G) : Core.Red G.1 G.2 e9326 e9330 :=
  baseFull (.red_beta e8010 e9324 e1298 e9330 (by exact plugCorrect [e1298] rfl e9324 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13526 (s : Reads G) : Core.Red G.1 G.2 e9299 e9330 :=
  baseFull (.red_trans e9299 e9326 e9330 (h13518 s) (h13525 s) ⟨by decide, by decide⟩)

private theorem h13527 (s : Reads G) : Core.Red G.1 G.2 e9300 e9331 :=
  baseFull (.red_app e9299 e9330 e7949 (h13526 s) ⟨by decide, by decide⟩)

private theorem h13528 (s : Reads G) : Core.Red G.1 G.2 e9305 e9332 :=
  baseFull (.red_app e7988 e8059 e9304 (h10384 s) ⟨by decide, by decide⟩)

private theorem h13529 (s : Reads G) : Core.Red G.1 G.2 e9316 e9333 :=
  baseFull (.red_app e9305 e9332 e7910 (h13528 s) ⟨by decide, by decide⟩)

private theorem h13530 (s : Reads G) : Core.Red G.1 G.2 e9323 e9334 :=
  baseFull (.red_app e9316 e9333 e9322 (h13529 s) ⟨by decide, by decide⟩)

private theorem h13531 (s : Reads G) : Core.Red G.1 G.2 e9330 e9335 :=
  baseFull (.red_app e9323 e9334 e9329 (h13530 s) ⟨by decide, by decide⟩)

private theorem h13532 (s : Reads G) : Core.Red G.1 G.2 e9331 e9336 :=
  baseFull (.red_app e9330 e9335 e7949 (h13531 s) ⟨by decide, by decide⟩)

private theorem h13560 (s : Reads G) : Core.Red G.1 G.2 e9332 e9349 :=
  baseFull (.red_beta e2359 e8058 e9304 e9349 (by exact plugCorrect [e9304] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13561 (s : Reads G) : Core.Red G.1 G.2 e9333 e9350 :=
  baseFull (.red_app e9332 e9349 e7910 (h13560 s) ⟨by decide, by decide⟩)

private theorem h13568 (s : Reads G) : Core.Red G.1 G.2 e9350 e9353 :=
  baseFull (.red_beta e1 e9348 e7910 e9353 (by exact plugCorrect [e7910] rfl e9348 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13569 (s : Reads G) : Core.Red G.1 G.2 e9333 e9353 :=
  baseFull (.red_trans e9333 e9350 e9353 (h13561 s) (h13568 s) ⟨by decide, by decide⟩)

private theorem h13570 (s : Reads G) : Core.Red G.1 G.2 e9334 e9354 :=
  baseFull (.red_app e9333 e9353 e9322 (h13569 s) ⟨by decide, by decide⟩)

private theorem h13581 (s : Reads G) : Core.Red G.1 G.2 e9354 e9358 :=
  baseFull (.red_beta e9337 e9352 e9322 e9358 (by exact plugCorrect [e9322] rfl e9352 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13582 (s : Reads G) : Core.Red G.1 G.2 e9334 e9358 :=
  baseFull (.red_trans e9334 e9354 e9358 (h13570 s) (h13581 s) ⟨by decide, by decide⟩)

private theorem h13583 (s : Reads G) : Core.Red G.1 G.2 e9335 e9359 :=
  baseFull (.red_app e9334 e9358 e9329 (h13582 s) ⟨by decide, by decide⟩)

private theorem h13596 (s : Reads G) : Core.Red G.1 G.2 e9359 e9364 :=
  baseFull (.red_beta e9339 e9357 e9329 e9364 (by exact plugCorrect [e9329] rfl e9357 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13609 (s : Reads G) : Core.Red G.1 G.2 e9364 e9368 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e9304) (z := e9322) (s := e9362) (mj := e7910) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h10087 s)

private theorem h13630 (s : Reads G) : Core.Red G.1 G.2 e9365 e9378 :=
  baseFull (.red_beta e2359 e7918 e9304 e9378 (by exact plugCorrect [e9304] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13631 (s : Reads G) : Core.Red G.1 G.2 e9366 e9379 :=
  baseFull (.red_app e9365 e9378 e9322 (h13630 s) ⟨by decide, by decide⟩)

private theorem h13645 (s : Reads G) : Core.Red G.1 G.2 e9379 e9384 :=
  baseFull (.red_beta e9337 e9377 e9322 e9384 (by exact plugCorrect [e9322] rfl e9377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13646 (s : Reads G) : Core.Red G.1 G.2 e9366 e9384 :=
  baseFull (.red_trans e9366 e9379 e9384 (h13631 s) (h13645 s) ⟨by decide, by decide⟩)

private theorem h13647 (s : Reads G) : Core.Red G.1 G.2 e9367 e9385 :=
  baseFull (.red_app e9366 e9384 e9362 (h13646 s) ⟨by decide, by decide⟩)

private theorem h13658 (s : Reads G) : Core.Red G.1 G.2 e9385 e9389 :=
  baseFull (.red_beta e9371 e9383 e9362 e9389 (by exact plugCorrect [e9362] rfl e9383 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13659 (s : Reads G) : Core.Red G.1 G.2 e9367 e9389 :=
  baseFull (.red_trans e9367 e9385 e9389 (h13647 s) (h13658 s) ⟨by decide, by decide⟩)

private theorem h13660 (s : Reads G) : Core.Red G.1 G.2 e9368 e9390 :=
  baseFull (.red_app e9367 e9389 e56 (h13659 s) ⟨by decide, by decide⟩)

private theorem h13666 (s : Reads G) : Core.Red G.1 G.2 e9390 e9393 :=
  baseFull (.red_beta e1 e9388 e56 e9393 (by exact plugCorrect [e56] rfl e9388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13672 (s : Reads G) : Core.Red G.1 G.2 e9391 e9396 :=
  baseFull (.red_beta e1 e9361 e56 e9396 (by exact plugCorrect [e56] rfl e9361 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13673 (s : Reads G) : Core.Red G.1 G.2 e9393 e9397 :=
  baseFull (.red_app e9391 e9396 e9392 (h13672 s) ⟨by decide, by decide⟩)

private theorem h13675 (s : Reads G) : Core.Red G.1 G.2 e9397 e9395 :=
  baseFull (.red_beta e9394 e9395 e9392 e9395 (by exact plugCorrect [e9392] rfl e9395 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13678 (s : Reads G) : Core.Red G.1 G.2 e9395 e9398 :=
  baseFull (.red_beta e1 e9328 e56 e9398 (by exact plugCorrect [e56] rfl e9328 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13685 (s : Reads G) : Core.Red G.1 G.2 e9327 e9402 :=
  baseFull (.red_beta e1 e1297 e6792 e9402 (by exact plugCorrect [e6792] rfl e1297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13686 (s : Reads G) : Core.Red G.1 G.2 e9398 e9403 :=
  baseFull (.red_app e9327 e9402 e56 (h13685 s) ⟨by decide, by decide⟩)

private theorem h13689 (s : Reads G) : Core.Red G.1 G.2 e9403 e9404 :=
  baseFull (.red_beta e1 e9401 e56 e9404 (by exact plugCorrect [e56] rfl e9401 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13690 (s : Reads G) : Core.Red G.1 G.2 e9398 e9404 :=
  baseFull (.red_trans e9398 e9403 e9404 (h13686 s) (h13689 s) ⟨by decide, by decide⟩)

private theorem h13691 (s : Reads G) : Core.Red G.1 G.2 e9395 e9404 :=
  baseFull (.red_trans e9395 e9398 e9404 (h13678 s) (h13690 s) ⟨by decide, by decide⟩)

private theorem h13692 (s : Reads G) : Core.Red G.1 G.2 e9397 e9404 :=
  baseFull (.red_trans e9397 e9395 e9404 (h13675 s) (h13691 s) ⟨by decide, by decide⟩)

private theorem h13693 (s : Reads G) : Core.Red G.1 G.2 e9393 e9404 :=
  baseFull (.red_trans e9393 e9397 e9404 (h13673 s) (h13692 s) ⟨by decide, by decide⟩)

private theorem h13694 (s : Reads G) : Core.Red G.1 G.2 e9390 e9404 :=
  baseFull (.red_trans e9390 e9393 e9404 (h13666 s) (h13693 s) ⟨by decide, by decide⟩)

private theorem h13695 (s : Reads G) : Core.Red G.1 G.2 e9368 e9404 :=
  baseFull (.red_trans e9368 e9390 e9404 (h13660 s) (h13694 s) ⟨by decide, by decide⟩)

private theorem h13696 (s : Reads G) : Core.Red G.1 G.2 e9364 e9404 :=
  baseFull (.red_trans e9364 e9368 e9404 (h13609 s) (h13695 s) ⟨by decide, by decide⟩)

private theorem h13697 (s : Reads G) : Core.Red G.1 G.2 e9359 e9404 :=
  baseFull (.red_trans e9359 e9364 e9404 (h13596 s) (h13696 s) ⟨by decide, by decide⟩)

private theorem h13698 (s : Reads G) : Core.Red G.1 G.2 e9335 e9404 :=
  baseFull (.red_trans e9335 e9359 e9404 (h13583 s) (h13697 s) ⟨by decide, by decide⟩)

private theorem h13699 (s : Reads G) : Core.Red G.1 G.2 e9336 e9405 :=
  baseFull (.red_app e9335 e9404 e7949 (h13698 s) ⟨by decide, by decide⟩)

private theorem h13703 (s : Reads G) : Core.Red G.1 G.2 e9405 e9407 :=
  baseFull (.red_beta e7971 e9400 e7949 e9407 (by exact plugCorrect [e7949] rfl e9400 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13704 (s : Reads G) : Core.Red G.1 G.2 e9336 e9407 :=
  baseFull (.red_trans e9336 e9405 e9407 (h13699 s) (h13703 s) ⟨by decide, by decide⟩)

private theorem h13705 (s : Reads G) : Core.Red G.1 G.2 e9406 e9408 :=
  baseFull (.red_app e8134 e7889 e6792 (h10598 s) ⟨by decide, by decide⟩)

private theorem h13706 (s : Reads G) : Core.Red G.1 G.2 e9408 e9409 :=
  baseFull (.red_app e7889 e8151 e6792 (h10601 s) ⟨by decide, by decide⟩)

private theorem h13707 (s : Reads G) : Core.Red G.1 G.2 e9409 e9410 :=
  baseFull (.red_app e8151 e8161 e6792 (h10625 s) ⟨by decide, by decide⟩)

private theorem h13713 (s : Reads G) : Core.Red G.1 G.2 e9410 e9414 :=
  baseFull (.red_beta e1 e8160 e6792 e9414 (by exact plugCorrect [e6792] rfl e8160 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13714 (s : Reads G) : Core.Red G.1 G.2 e9409 e9414 :=
  baseFull (.red_trans e9409 e9410 e9414 (h13707 s) (h13713 s) ⟨by decide, by decide⟩)

private theorem h13715 (s : Reads G) : Core.Red G.1 G.2 e9411 e9415 :=
  baseFull (.red_app e9291 e9296 e612 (h13468 s) ⟨by decide, by decide⟩)

private theorem h13716 (s : Reads G) : Core.Red G.1 G.2 e9412 e9416 :=
  baseFull (.red_app e9411 e9415 e1290 (h13715 s) ⟨by decide, by decide⟩)

private theorem h13717 (s : Reads G) : Core.Red G.1 G.2 e9413 e9417 :=
  baseFull (.red_app e9412 e9416 e1298 (h13716 s) ⟨by decide, by decide⟩)

private theorem h13718 (s : Reads G) : Core.Red G.1 G.2 e9414 e9418 :=
  baseFull (.red_app e9413 e9417 e7836 (h13717 s) ⟨by decide, by decide⟩)

private theorem h13719 (s : Reads G) : Core.Red G.1 G.2 e9415 e9419 :=
  baseFull (.red_app e9296 e9314 e612 (h13496 s) ⟨by decide, by decide⟩)

private theorem h13728 (s : Reads G) : Core.Red G.1 G.2 e9419 e9424 :=
  baseFull (.red_beta e1 e9313 e612 e9424 (by exact plugCorrect [e612] rfl e9313 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13729 (s : Reads G) : Core.Red G.1 G.2 e9415 e9424 :=
  baseFull (.red_trans e9415 e9419 e9424 (h13719 s) (h13728 s) ⟨by decide, by decide⟩)

private theorem h13730 (s : Reads G) : Core.Red G.1 G.2 e9416 e9425 :=
  baseFull (.red_app e9415 e9424 e1290 (h13729 s) ⟨by decide, by decide⟩)

private theorem h13735 (s : Reads G) : Core.Red G.1 G.2 e9425 e9428 :=
  baseFull (.red_beta e8006 e9423 e1290 e9428 (by exact plugCorrect [e1290] rfl e9423 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13736 (s : Reads G) : Core.Red G.1 G.2 e9416 e9428 :=
  baseFull (.red_trans e9416 e9425 e9428 (h13730 s) (h13735 s) ⟨by decide, by decide⟩)

private theorem h13737 (s : Reads G) : Core.Red G.1 G.2 e9417 e9429 :=
  baseFull (.red_app e9416 e9428 e1298 (h13736 s) ⟨by decide, by decide⟩)

private theorem h13740 (s : Reads G) : Core.Red G.1 G.2 e9429 e9430 :=
  baseFull (.red_beta e8010 e9427 e1298 e9430 (by exact plugCorrect [e1298] rfl e9427 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13741 (s : Reads G) : Core.Red G.1 G.2 e9417 e9430 :=
  baseFull (.red_trans e9417 e9429 e9430 (h13737 s) (h13740 s) ⟨by decide, by decide⟩)

private theorem h13742 (s : Reads G) : Core.Red G.1 G.2 e9418 e9431 :=
  baseFull (.red_app e9417 e9430 e7836 (h13741 s) ⟨by decide, by decide⟩)

private theorem h13743 (s : Reads G) : Core.Red G.1 G.2 e9420 e9432 :=
  baseFull (.red_app e9305 e9332 e612 (h13528 s) ⟨by decide, by decide⟩)

private theorem h13744 (s : Reads G) : Core.Red G.1 G.2 e9426 e9433 :=
  baseFull (.red_app e9420 e9432 e9322 (h13743 s) ⟨by decide, by decide⟩)

private theorem h13745 (s : Reads G) : Core.Red G.1 G.2 e9430 e9434 :=
  baseFull (.red_app e9426 e9433 e9329 (h13744 s) ⟨by decide, by decide⟩)

private theorem h13746 (s : Reads G) : Core.Red G.1 G.2 e9431 e9435 :=
  baseFull (.red_app e9430 e9434 e7836 (h13745 s) ⟨by decide, by decide⟩)

private theorem h13747 (s : Reads G) : Core.Red G.1 G.2 e9432 e9436 :=
  baseFull (.red_app e9332 e9349 e612 (h13560 s) ⟨by decide, by decide⟩)

private theorem h13754 (s : Reads G) : Core.Red G.1 G.2 e9436 e9439 :=
  baseFull (.red_beta e1 e9348 e612 e9439 (by exact plugCorrect [e612] rfl e9348 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13755 (s : Reads G) : Core.Red G.1 G.2 e9432 e9439 :=
  baseFull (.red_trans e9432 e9436 e9439 (h13747 s) (h13754 s) ⟨by decide, by decide⟩)

private theorem h13756 (s : Reads G) : Core.Red G.1 G.2 e9433 e9440 :=
  baseFull (.red_app e9432 e9439 e9322 (h13755 s) ⟨by decide, by decide⟩)

private theorem h13760 (s : Reads G) : Core.Red G.1 G.2 e9440 e9442 :=
  baseFull (.red_beta e9337 e9438 e9322 e9442 (by exact plugCorrect [e9322] rfl e9438 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13761 (s : Reads G) : Core.Red G.1 G.2 e9433 e9442 :=
  baseFull (.red_trans e9433 e9440 e9442 (h13756 s) (h13760 s) ⟨by decide, by decide⟩)

private theorem h13762 (s : Reads G) : Core.Red G.1 G.2 e9434 e9443 :=
  baseFull (.red_app e9433 e9442 e9329 (h13761 s) ⟨by decide, by decide⟩)

private theorem h13765 (s : Reads G) : Core.Red G.1 G.2 e9443 e9444 :=
  baseFull (.red_beta e9339 e9441 e9329 e9444 (by exact plugCorrect [e9329] rfl e9441 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13772 (s : Reads G) : Core.Red G.1 G.2 e9444 e9447 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e9304) (z := e9322) (s := e9362) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h13776 (s : Reads G) : Core.Red G.1 G.2 e9445 e9449 :=
  baseFull (.red_beta e2359 e8138 e9304 e9449 (by exact plugCorrect [e9304] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13777 (s : Reads G) : Core.Red G.1 G.2 e9446 e9450 :=
  baseFull (.red_app e9445 e9449 e9322 (h13776 s) ⟨by decide, by decide⟩)

private theorem h13779 (s : Reads G) : Core.Red G.1 G.2 e9450 e9451 :=
  baseFull (.red_beta e9337 e9448 e9322 e9451 (by exact plugCorrect [e9322] rfl e9448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13780 (s : Reads G) : Core.Red G.1 G.2 e9446 e9451 :=
  baseFull (.red_trans e9446 e9450 e9451 (h13777 s) (h13779 s) ⟨by decide, by decide⟩)

private theorem h13781 (s : Reads G) : Core.Red G.1 G.2 e9447 e9452 :=
  baseFull (.red_app e9446 e9451 e9362 (h13780 s) ⟨by decide, by decide⟩)

private theorem h13783 (s : Reads G) : Core.Red G.1 G.2 e9452 e9322 :=
  baseFull (.red_beta e9371 e9322 e9362 e9322 (by exact plugCorrect [e9362] rfl e9322 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13786 (s : Reads G) : Core.Red G.1 G.2 e9322 e9453 :=
  baseFull (.red_beta e1 e1289 e6792 e9453 (by exact plugCorrect [e6792] rfl e1289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13787 (s : Reads G) : Core.Red G.1 G.2 e9452 e9453 :=
  baseFull (.red_trans e9452 e9322 e9453 (h13783 s) (h13786 s) ⟨by decide, by decide⟩)

private theorem h13788 (s : Reads G) : Core.Red G.1 G.2 e9447 e9453 :=
  baseFull (.red_trans e9447 e9452 e9453 (h13781 s) (h13787 s) ⟨by decide, by decide⟩)

private theorem h13789 (s : Reads G) : Core.Red G.1 G.2 e9444 e9453 :=
  baseFull (.red_trans e9444 e9447 e9453 (h13772 s) (h13788 s) ⟨by decide, by decide⟩)

private theorem h13790 (s : Reads G) : Core.Red G.1 G.2 e9443 e9453 :=
  baseFull (.red_trans e9443 e9444 e9453 (h13765 s) (h13789 s) ⟨by decide, by decide⟩)

private theorem h13791 (s : Reads G) : Core.Red G.1 G.2 e9434 e9453 :=
  baseFull (.red_trans e9434 e9443 e9453 (h13762 s) (h13790 s) ⟨by decide, by decide⟩)

private theorem h13792 (s : Reads G) : Core.Red G.1 G.2 e9435 e9454 :=
  baseFull (.red_app e9434 e9453 e7836 (h13791 s) ⟨by decide, by decide⟩)

private theorem h13794 (s : Reads G) : Core.Red G.1 G.2 e9454 e6792 :=
  baseFull (.red_beta e1288 e6792 e7836 e6792 (by exact plugCorrect [e7836] rfl e6792 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13795 (s : Reads G) : Core.Red G.1 G.2 e9435 e6792 :=
  baseFull (.red_trans e9435 e9454 e6792 (h13792 s) (h13794 s) ⟨by decide, by decide⟩)

private theorem h13798 (s : Reads G) : Core.DefEq G.1 G.2 e9435 e6792 true :=
  baseFull (.defeq_red e9435 e6792 e6792 true true false (h13795 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6792 [] (Spine.spine_head e6792 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13799 (s : Reads G) : Core.DefEq G.1 G.2 e9431 e6792 true :=
  baseFull (.defeq_red e9431 e9435 e6792 true true true (h13746 s) (fun _ => h13798 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13800 (s : Reads G) : Core.DefEq G.1 G.2 e9418 e6792 true :=
  baseFull (.defeq_red e9418 e9431 e6792 true true true (h13742 s) (fun _ => h13799 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13801 (s : Reads G) : Core.DefEq G.1 G.2 e9414 e6792 true :=
  baseFull (.defeq_red e9414 e9418 e6792 true true true (h13718 s) (fun _ => h13800 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13802 (s : Reads G) : Core.DefEq G.1 G.2 e9409 e6792 true :=
  baseFull (.defeq_red e9409 e9414 e6792 true true true (h13714 s) (fun _ => h13801 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13803 (s : Reads G) : Core.DefEq G.1 G.2 e9408 e6792 true :=
  baseFull (.defeq_red e9408 e9409 e6792 true true true (h13706 s) (fun _ => h13802 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13804 (s : Reads G) : Core.DefEq G.1 G.2 e9406 e6792 true :=
  baseFull (.defeq_red e9406 e9408 e6792 true true true (h13705 s) (fun _ => h13803 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13805 (s : Reads G) : Core.DefEq G.1 G.2 e9407 e6932 true :=
  baseFull (.defeq_app_ev e32 e9406 e32 e6792 e9407 e6932 true true (fun h => (h rfl).elim) (fun _ => h13804 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, (by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81]), (by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h13806 (s : Reads G) : Core.DefEq G.1 G.2 e9336 e6932 true :=
  baseFull (.defeq_red e9336 e9407 e6932 true true true (h13704 s) (fun _ => h13805 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13807 (s : Reads G) : Core.DefEq G.1 G.2 e9331 e6932 true :=
  baseFull (.defeq_red e9331 e9336 e6932 true true true (h13532 s) (fun _ => h13806 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13808 (s : Reads G) : Core.DefEq G.1 G.2 e9300 e6932 true :=
  baseFull (.defeq_red e9300 e9331 e6932 true true true (h13527 s) (fun _ => h13807 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13809 (s : Reads G) : Core.DefEq G.1 G.2 e9295 e6932 true :=
  baseFull (.defeq_red e9295 e9300 e6932 true true true (h13472 s) (fun _ => h13808 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13810 (s : Reads G) : Core.DefEq G.1 G.2 e9289 e6932 true :=
  baseFull (.defeq_red e9289 e9295 e6932 true true true (h13467 s) (fun _ => h13809 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13811 (s : Reads G) : Core.DefEq G.1 G.2 e9288 e6932 true :=
  baseFull (.defeq_red e9288 e9289 e6932 true true true (h13454 s) (fun _ => h13810 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13812 (s : Reads G) : Core.DefEq G.1 G.2 e9287 e6932 true :=
  baseFull (.defeq_red e9287 e9288 e6932 true true true (h13453 s) (fun _ => h13811 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13813 (s : Reads G) : Core.DefEq G.1 G.2 e9286 e6932 true :=
  baseFull (.defeq_red e9286 e9287 e6932 true true true (h13452 s) (fun _ => h13812 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13814 (s : Reads G) : Core.DefEq G.1 G.2 e9285 e6932 true :=
  baseFull (.defeq_red e9285 e9286 e6932 true true true (h13451 s) (fun _ => h13813 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13815 (s : Reads G) : Core.DefEq G.1 G.2 e9281 e6932 true :=
  baseFull (.defeq_red e9281 e9285 e6932 true true true (h13450 s) (fun _ => h13814 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h13816 (s : Reads G) : Core.DefEq G.1 G.2 e9279 e6932 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e9279 e6932 e6932 e6932 [e6792,e1318] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h13815 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]) (by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13817 (s : Reads G) : Core.DefEq G.1 G.2 e9277 e6932 false :=
  baseFull (.defeq_red e9277 e9279 e6932 false false true (h13437 s) (fun _ => h13816 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13818 (s : Reads G) : Core.DefEq G.1 G.2 e9275 e6932 false :=
  baseFull (.defeq_red e9275 e9277 e6932 false false true (h13435 s) (fun _ => h13817 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13819 (s : Reads G) : Core.DefEq G.1 G.2 e9273 e6932 false :=
  baseFull (.defeq_red e9273 e9275 e6932 false false true (h13433 s) (fun _ => h13818 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13820 (s : Reads G) : Core.DefEq G.1 G.2 e9267 e6932 false :=
  baseFull (.defeq_red e9267 e9273 e6932 false false true (h13431 s) (fun _ => h13819 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13821 (s : Reads G) : Core.DefEq G.1 G.2 e9265 e6932 false :=
  baseFull (.defeq_red e9265 e9267 e6932 false false true (h13419 s) (fun _ => h13820 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13822 (s : Reads G) : Core.DefEq G.1 G.2 e9250 e6932 false :=
  baseFull (.defeq_red e9250 e9265 e6932 false false true (h13417 s) (fun _ => h13821 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13828 (s : Reads G) : Core.DefEq G.1 G.2 e9263 e9262 false :=
  baseFull (.defeq_app e9261 e9250 e9261 e6932 false false (fun h => (h rfl).elim) (fun _ => h13822 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9102,e9250]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9102,e6932]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h13829 (s : Reads G) : Core.DefEq G.1 G.2 e9259 e9262 false :=
  baseFull (.defeq_red e9259 e9263 e9262 false false true (h13415 s) (fun _ => h13828 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13830 (s : Reads G) : Core.DefEq G.1 G.2 e9262 e9259 false :=
  baseFull (.defeq_symm e9262 e9259 false false (h13829 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13831 (s : Reads G) : Core.DefEq G.1 G.2 e9260 e9259 false :=
  baseFull (.defeq_red e9260 e9262 e9259 false false true (h13414 s) (fun _ => h13830 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13832 (s : Reads G) : Core.DefEq G.1 G.2 e9256 e9259 false :=
  baseFull (.defeq_red e9256 e9260 e9259 false false true (h13412 s) (fun _ => h13831 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13833 (s : Reads G) : Core.DefEq G.1 G.2 e9259 e9256 false :=
  baseFull (.defeq_symm e9259 e9256 false false (h13832 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13834 (s : Reads G) : Core.DefEq G.1 G.2 e9257 e9256 false :=
  baseFull (.defeq_red e9257 e9259 e9256 false false true (h13411 s) (fun _ => h13833 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13835 (s : Reads G) : Core.DefEq G.1 G.2 e9251 e9256 false :=
  baseFull (.defeq_red e9251 e9257 e9256 false false true (h13409 s) (fun _ => h13834 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13836 (s : Reads G) : Core.DefEq G.1 G.2 e9256 e9251 false :=
  baseFull (.defeq_symm e9256 e9251 false false (h13835 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13837 (s : Reads G) : Core.DefEq G.1 G.2 e9104 e9251 false :=
  baseFull (.defeq_red e9104 e9256 e9251 false false true (h13408 s) (fun _ => h13836 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h13839 (s : Reads G) : Core.Check G.1 G.2 e9202 e9232 :=
  baseFull (.check_app_open e9201 e9160 e9252 e9251 e9232 e9104 e9232 (h13405 s) (.inl rfl) (h13406 s) (fun _ => h13837 s) trivial (by exact plugCorrect [e9160] rfl e9232 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13841 (s : Reads G) : Core.Check G.1 G.2 e9203 e1 :=
  baseFull (.check_app e9111 e9202 e9233 e9232 e1 e9232 e1 (h13344 s) (.inl rfl) (h13839 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9202] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13843 (s : Reads G) : Core.Check G.1 G.2 e9163 e9193 :=
  baseFull (.check_lam e9105 e9162 e9203 e1 e1 e9 7 Level.zero (by decide) (by exact plugCorrect [e9200] rfl e9162 0 (by decide)) (h13246 s) (.inl rfl) (h13841 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13845 (s : Reads G) : Core.Check G.1 G.2 e9164 e9195 :=
  baseFull (.check_app e9108 e9163 e9196 e9193 e9195 e9193 e9195 (h13274 s) (.inl rfl) (h13843 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9163] rfl e9195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13847 (s : Reads G) : Core.Check G.1 G.2 e9121 e9 :=
  baseFull (.check_app e193 e9105 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h13246 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9105] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13850 (s : Reads G) : Core.Check G.1 G.2 e9122 e9194 :=
  baseFull (.check_lam e9121 e9102 e9102 e1 e1 e9 6 Level.zero (by decide) (by exact plugCorrect [e9455] rfl e9102 0 (by decide)) (h13847 s) (.inl rfl) (h13172 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13852 (s : Reads G) : Core.Check G.1 G.2 e9165 e1 :=
  baseFull (.check_app e9164 e9122 e9195 e9194 e1 e9194 e1 (h13845 s) (.inl rfl) (h13850 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9122] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13854 (s : Reads G) : Core.Check G.1 G.2 e9166 e28 :=
  baseFull (.check_app e41 e9165 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h13852 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9165] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13855 (s : Reads G) : Core.Check G.1 G.2 e9167 e9 :=
  baseFull (.check_app e9166 e4522 e28 e1 e9 e1 e9 (h13854 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13857 (s : Reads G) : Core.Check G.1 G.2 e1957 e422 :=
  baseFull (.check_const 1133 0 0 [] e422 e422 rfl s.c36 (by lv) ⟨by decide, by decide⟩)

private theorem h13889 (s : Reads G) : Core.Check G.1 G.2 e8863 e9474 :=
  baseFull (.check_app e1957 e4522 e422 e1 e421 e1 e9474 (h13857 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e421 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13919 (s : Reads G) : Core.Check G.1 G.2 e9126 e9488 :=
  baseFull (.check_app e8863 e9102 e9474 e1 e9473 e1 e9488 (h13889 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e9473 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13921 (s : Reads G) : Core.Check G.1 G.2 e9127 e0 :=
  baseFull (.check_app e117 e9105 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h13246 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9105] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13934 (s : Reads G) : Core.Check G.1 G.2 e9489 e9127 :=
  baseFull (.check_fvar 7 e9127 ⟨by decide, by decide⟩)

private theorem h13936 (s : Reads G) : Core.Check G.1 G.2 e9490 e9196 :=
  baseFull (.check_app e9106 e9489 e9197 e9127 e9196 e9127 e9196 (h13262 s) (.inl rfl) (h13934 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9489] rfl e9196 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13937 (s : Reads G) : Core.Check G.1 G.2 e9491 e9195 :=
  baseFull (.check_app e9490 e9163 e9196 e9193 e9195 e9193 e9195 (h13936 s) (.inl rfl) (h13843 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9163] rfl e9195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13938 (s : Reads G) : Core.Check G.1 G.2 e9492 e1 :=
  baseFull (.check_app e9491 e9122 e9195 e9194 e1 e9194 e1 (h13937 s) (.inl rfl) (h13850 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9122] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13940 (s : Reads G) : Core.Check G.1 G.2 e9493 e28 :=
  baseFull (.check_app e41 e9492 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h13938 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9492] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13941 (s : Reads G) : Core.Check G.1 G.2 e9494 e9 :=
  baseFull (.check_app e9493 e4522 e28 e1 e9 e1 e9 (h13940 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13943 (s : Reads G) : Core.Check G.1 G.2 e9172 e9475 :=
  baseFull (.check_lam e9127 e9171 e9494 e9 e9 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9489] rfl e9171 0 (by decide)) (h13921 s) (.inl rfl) (h13941 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h13961 (s : Reads G) : Core.Check G.1 G.2 e9173 e9502 :=
  baseFull (.check_app e9126 e9172 e9488 e9475 e9487 e9475 e9502 (h13919 s) (.inl rfl) (h13943 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9172] rfl e9487 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13970 (s : Reads G) : Core.Check G.1 G.2 e9174 e9505 :=
  baseFull (.check_app e9173 e9107 e9502 e9127 e9501 e9127 e9505 (h13961 s) (.inl rfl) (h13272 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9107] rfl e9501 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13979 (s : Reads G) : Core.Check G.1 G.2 e9093 e8988 :=
  baseFull (.check_fvar 4 e8988 ⟨by decide, by decide⟩)

private theorem h13990 (s : Reads G) : Core.Check G.1 G.2 e9139 e9514 :=
  baseFull (.check_app e9093 e9110 e8988 e1 e8987 e1 e9514 (h13979 s) (.inl rfl) (h13335 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9110] rfl e8987 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13992 (s : Reads G) : Core.Check G.1 G.2 e1702 e1701 :=
  baseFull (.check_const 182 0 0 [] e1701 e1701 rfl s.c107 (by lv) ⟨by decide, by decide⟩)

private theorem h14001 (s : Reads G) : Core.Check G.1 G.2 e9140 e9519 :=
  baseFull (.check_app e1702 e9105 e1701 e9 e1700 e9 e9519 (h13992 s) (.inl rfl) (h13246 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9105] rfl e1700 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14003 (s : Reads G) : Core.Check G.1 G.2 e1989 e460 :=
  baseFull (.check_const 1109 0 0 [] e460 e460 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h14007 (s : Reads G) : Core.Check G.1 G.2 e9141 e9520 :=
  baseFull (.check_app e1989 e9105 e460 e9 e459 e9 e9520 (h14003 s) (.inl rfl) (h13246 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9105] rfl e459 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14009 (s : Reads G) : Core.Check G.1 G.2 e9506 e9127 :=
  baseFull (.check_app e9141 e9200 e9520 e9105 e9127 e9105 e9127 (h14007 s) (.inl rfl) (h13403 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9200] rfl e9127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14018 (s : Reads G) : Core.Check G.1 G.2 e9507 e9523 :=
  baseFull (.check_app e9140 e9506 e9519 e9127 e9518 e9127 e9523 (h14001 s) (.inl rfl) (h14009 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9506] rfl e9518 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14019 (s : Reads G) : Core.Red G.1 G.2 e9522 e9524 :=
  baseFull (.red_app e201 e200 e9521 (h727 s) ⟨by decide, by decide⟩)

private theorem h14020 (s : Reads G) : Core.Red G.1 G.2 e9523 e9525 :=
  baseFull (.red_app e9522 e9524 e9105 (h14019 s) ⟨by decide, by decide⟩)

private theorem h14021 (s : Reads G) : Core.Red G.1 G.2 e9105 e9526 :=
  baseFull (.red_app e4523 e4566 e9102 (h724 s) ⟨by decide, by decide⟩)

private theorem h14022 (s : Reads G) : Core.Red G.1 G.2 e9526 e9527 :=
  baseFull (.red_app e4566 e4579 e9102 (h752 s) ⟨by decide, by decide⟩)

private theorem h14035 (s : Reads G) : Core.Red G.1 G.2 e9524 e9532 :=
  baseFull (.red_beta e122 e199 e9521 e9532 (by exact plugCorrect [e9521] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14036 (s : Reads G) : Core.Red G.1 G.2 e9525 e9533 :=
  baseFull (.red_app e9524 e9532 e9105 (h14035 s) ⟨by decide, by decide⟩)

private theorem h14043 (s : Reads G) : Core.Red G.1 G.2 e9533 e9536 :=
  baseFull (.red_beta e9 e9531 e9105 e9536 (by exact plugCorrect [e9105] rfl e9531 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14044 (s : Reads G) : Core.Red G.1 G.2 e9525 e9536 :=
  baseFull (.red_trans e9525 e9533 e9536 (h14036 s) (h14043 s) ⟨by decide, by decide⟩)

private theorem h14045 (s : Reads G) : Core.Red G.1 G.2 e9527 e9537 :=
  baseFull (.red_app e4579 e4581 e9102 (h754 s) ⟨by decide, by decide⟩)

private theorem h14046 (s : Reads G) : Core.Red G.1 G.2 e9528 e9538 :=
  baseFull (.red_app e187 e4594 e9521 (h782 s) ⟨by decide, by decide⟩)

private theorem h14047 (s : Reads G) : Core.Red G.1 G.2 e9534 e9539 :=
  baseFull (.red_app e9528 e9538 e9105 (h14046 s) ⟨by decide, by decide⟩)

private theorem h14048 (s : Reads G) : Core.Red G.1 G.2 e9535 e9540 :=
  baseFull (.red_app e9534 e9539 e195 (h14047 s) ⟨by decide, by decide⟩)

private theorem h14049 (s : Reads G) : Core.Red G.1 G.2 e9536 e9541 :=
  baseFull (.red_app e9535 e9540 e197 (h14048 s) ⟨by decide, by decide⟩)

private theorem h14050 (s : Reads G) : Core.Red G.1 G.2 e9538 e9542 :=
  baseFull (.red_app e4594 e4615 e9521 (h823 s) ⟨by decide, by decide⟩)

private theorem h14063 (s : Reads G) : Core.Red G.1 G.2 e9542 e9548 :=
  baseFull (.red_beta e122 e4614 e9521 e9548 (by exact plugCorrect [e9521] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14064 (s : Reads G) : Core.Red G.1 G.2 e9538 e9548 :=
  baseFull (.red_trans e9538 e9542 e9548 (h14050 s) (h14063 s) ⟨by decide, by decide⟩)

private theorem h14065 (s : Reads G) : Core.Red G.1 G.2 e9539 e9549 :=
  baseFull (.red_app e9538 e9548 e9105 (h14064 s) ⟨by decide, by decide⟩)

private theorem h14085 (s : Reads G) : Core.Red G.1 G.2 e9549 e9559 :=
  baseFull (.red_beta e9 e9547 e9105 e9559 (by exact plugCorrect [e9105] rfl e9547 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14086 (s : Reads G) : Core.Red G.1 G.2 e9539 e9559 :=
  baseFull (.red_trans e9539 e9549 e9559 (h14065 s) (h14085 s) ⟨by decide, by decide⟩)

private theorem h14087 (s : Reads G) : Core.Red G.1 G.2 e9540 e9560 :=
  baseFull (.red_app e9539 e9559 e195 (h14086 s) ⟨by decide, by decide⟩)

private theorem h14095 (s : Reads G) : Core.Red G.1 G.2 e9560 e9564 :=
  baseFull (.red_beta e4601 e9558 e195 e9564 (by exact plugCorrect [e195] rfl e9558 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14096 (s : Reads G) : Core.Red G.1 G.2 e9540 e9564 :=
  baseFull (.red_trans e9540 e9560 e9564 (h14087 s) (h14095 s) ⟨by decide, by decide⟩)

private theorem h14097 (s : Reads G) : Core.Red G.1 G.2 e9541 e9565 :=
  baseFull (.red_app e9540 e9564 e197 (h14096 s) ⟨by decide, by decide⟩)

private theorem h14102 (s : Reads G) : Core.Red G.1 G.2 e9565 e9567 :=
  baseFull (.red_beta e4604 e9563 e197 e9567 (by exact plugCorrect [e197] rfl e9563 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14103 (s : Reads G) : Core.Red G.1 G.2 e9541 e9567 :=
  baseFull (.red_trans e9541 e9565 e9567 (h14097 s) (h14102 s) ⟨by decide, by decide⟩)

private theorem h14104 (s : Reads G) : Core.Red G.1 G.2 e9552 e9568 :=
  baseFull (.red_app e4584 e4650 e9551 (h898 s) ⟨by decide, by decide⟩)

private theorem h14105 (s : Reads G) : Core.Red G.1 G.2 e9553 e9569 :=
  baseFull (.red_app e9552 e9568 e9521 (h14104 s) ⟨by decide, by decide⟩)

private theorem h14106 (s : Reads G) : Core.Red G.1 G.2 e9562 e9570 :=
  baseFull (.red_app e9553 e9569 e9561 (h14105 s) ⟨by decide, by decide⟩)

private theorem h14107 (s : Reads G) : Core.Red G.1 G.2 e9567 e9571 :=
  baseFull (.red_app e9562 e9570 e9566 (h14106 s) ⟨by decide, by decide⟩)

private theorem h14128 (s : Reads G) : Core.Red G.1 G.2 e9568 e9580 :=
  baseFull (.red_beta e4642 e4649 e9551 e9580 (by exact plugCorrect [e9551] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14129 (s : Reads G) : Core.Red G.1 G.2 e9569 e9581 :=
  baseFull (.red_app e9568 e9580 e9521 (h14128 s) ⟨by decide, by decide⟩)

private theorem h14137 (s : Reads G) : Core.Red G.1 G.2 e9581 e9584 :=
  baseFull (.red_beta e122 e9579 e9521 e9584 (by exact plugCorrect [e9521] rfl e9579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14138 (s : Reads G) : Core.Red G.1 G.2 e9569 e9584 :=
  baseFull (.red_trans e9569 e9581 e9584 (h14129 s) (h14137 s) ⟨by decide, by decide⟩)

private theorem h14139 (s : Reads G) : Core.Red G.1 G.2 e9570 e9585 :=
  baseFull (.red_app e9569 e9584 e9561 (h14138 s) ⟨by decide, by decide⟩)

private theorem h14150 (s : Reads G) : Core.Red G.1 G.2 e9585 e9589 :=
  baseFull (.red_beta e9572 e9583 e9561 e9589 (by exact plugCorrect [e9561] rfl e9583 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14151 (s : Reads G) : Core.Red G.1 G.2 e9570 e9589 :=
  baseFull (.red_trans e9570 e9585 e9589 (h14139 s) (h14150 s) ⟨by decide, by decide⟩)

private theorem h14152 (s : Reads G) : Core.Red G.1 G.2 e9571 e9590 :=
  baseFull (.red_app e9570 e9589 e9566 (h14151 s) ⟨by decide, by decide⟩)

private theorem h14159 (s : Reads G) : Core.Red G.1 G.2 e9590 e9592 :=
  baseFull (.red_beta e9573 e9588 e9566 e9592 (by exact plugCorrect [e9566] rfl e9588 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14161 (s : Reads G) : Core.Red G.1 G.2 e1690 e1689 :=
  baseFull (.red_delta 165 0 0 [] e1689 e1686 e1689 rfl s.plain106 s.elim106 s.v106 s.c106 (by lv) ⟨by decide, by decide⟩)

private theorem h14162 (s : Reads G) : Core.Red G.1 G.2 e9515 e9593 :=
  baseFull (.red_app e1690 e1689 e9105 (h14161 s) ⟨by decide, by decide⟩)

private theorem h14163 (s : Reads G) : Core.Red G.1 G.2 e9521 e9594 :=
  baseFull (.red_app e9515 e9593 e9506 (h14162 s) ⟨by decide, by decide⟩)

private theorem h14166 (s : Reads G) : Core.Red G.1 G.2 e9593 e9595 :=
  baseFull (.red_beta e9 e1688 e9105 e9595 (by exact plugCorrect [e9105] rfl e1688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14167 (s : Reads G) : Core.Red G.1 G.2 e9594 e9596 :=
  baseFull (.red_app e9593 e9595 e9506 (h14166 s) ⟨by decide, by decide⟩)

private theorem h14169 (s : Reads G) : Core.Red G.1 G.2 e9596 e9597 :=
  baseFull (.red_beta e9127 e1687 e9506 e9597 (by exact plugCorrect [e9506] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14171 (s : Reads G) : Core.Red G.1 G.2 e1989 e465 :=
  baseFull (.red_delta 1109 0 0 [] e465 e460 e465 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h14172 (s : Reads G) : Core.Red G.1 G.2 e9141 e9598 :=
  baseFull (.red_app e1989 e465 e9105 (h14171 s) ⟨by decide, by decide⟩)

private theorem h14173 (s : Reads G) : Core.Red G.1 G.2 e9506 e9599 :=
  baseFull (.red_app e9141 e9598 e9200 (h14172 s) ⟨by decide, by decide⟩)

private theorem h14180 (s : Reads G) : Core.Red G.1 G.2 e9598 e9600 :=
  baseFull (.red_beta e9 e464 e9105 e9600 (by exact plugCorrect [e9105] rfl e464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14181 (s : Reads G) : Core.Red G.1 G.2 e9599 e9601 :=
  baseFull (.red_app e9598 e9600 e9200 (h14180 s) ⟨by decide, by decide⟩)

private theorem h14184 (s : Reads G) : Core.Red G.1 G.2 e9601 e9602 :=
  baseFull (.red_beta e9105 e9478 e9200 e9602 (by exact plugCorrect [e9200] rfl e9478 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14185 (s : Reads G) : Core.Red G.1 G.2 e9599 e9602 :=
  baseFull (.red_trans e9599 e9601 e9602 (h14181 s) (h14184 s) ⟨by decide, by decide⟩)

private theorem h14186 (s : Reads G) : Core.Red G.1 G.2 e9506 e9602 :=
  baseFull (.red_trans e9506 e9599 e9602 (h14173 s) (h14185 s) ⟨by decide, by decide⟩)

private theorem h14194 (s : Reads G) : Core.Red G.1 G.2 e9597 e133 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e9506 e9602 e133 (.inr (h14186 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e9105,e133,e9200],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e9105,e133,e9200],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h14195 (s : Reads G) : Core.Red G.1 G.2 e9596 e133 :=
  baseFull (.red_trans e9596 e9597 e133 (h14169 s) (h14194 s) ⟨by decide, by decide⟩)

private theorem h14196 (s : Reads G) : Core.Red G.1 G.2 e9594 e133 :=
  baseFull (.red_trans e9594 e9596 e133 (h14167 s) (h14195 s) ⟨by decide, by decide⟩)

private theorem h14197 (s : Reads G) : Core.Red G.1 G.2 e9521 e133 :=
  baseFull (.red_trans e9521 e9594 e133 (h14163 s) (h14196 s) ⟨by decide, by decide⟩)

private theorem h14208 (s : Reads G) : Core.Red G.1 G.2 e9592 e9605 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e9551) (l := e9561) (r := e9566) (major := e9521) (.inr (h14197 s)) rfl rfl rfl rfl

private theorem h14217 (s : Reads G) : Core.Red G.1 G.2 e9603 e9607 :=
  baseFull (.red_beta e4642 e4677 e9551 e9607 (by exact plugCorrect [e9551] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14218 (s : Reads G) : Core.Red G.1 G.2 e9604 e9608 :=
  baseFull (.red_app e9603 e9607 e9561 (h14217 s) ⟨by decide, by decide⟩)

private theorem h14220 (s : Reads G) : Core.Red G.1 G.2 e9608 e9606 :=
  baseFull (.red_beta e9572 e9606 e9561 e9606 (by exact plugCorrect [e9561] rfl e9606 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14221 (s : Reads G) : Core.Red G.1 G.2 e9604 e9606 :=
  baseFull (.red_trans e9604 e9608 e9606 (h14218 s) (h14220 s) ⟨by decide, by decide⟩)

private theorem h14222 (s : Reads G) : Core.Red G.1 G.2 e9605 e9609 :=
  baseFull (.red_app e9604 e9606 e9566 (h14221 s) ⟨by decide, by decide⟩)

private theorem h14223 (s : Reads G) : Core.Red G.1 G.2 e9609 e9566 :=
  baseFull (.red_beta e9573 e5 e9566 e9566 (by exact plugCorrect [e9566] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14224 (s : Reads G) : Core.Red G.1 G.2 e9566 e9105 :=
  baseFull (.red_beta e9 e5 e9105 e9105 (by exact plugCorrect [e9105] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14225 (s : Reads G) : Core.Red G.1 G.2 e9609 e9105 :=
  baseFull (.red_trans e9609 e9566 e9105 (h14223 s) (h14224 s) ⟨by decide, by decide⟩)

private theorem h14226 (s : Reads G) : Core.Red G.1 G.2 e9605 e9105 :=
  baseFull (.red_trans e9605 e9609 e9105 (h14222 s) (h14225 s) ⟨by decide, by decide⟩)

private theorem h14227 (s : Reads G) : Core.Red G.1 G.2 e9592 e9105 :=
  baseFull (.red_trans e9592 e9605 e9105 (h14208 s) (h14226 s) ⟨by decide, by decide⟩)

private theorem h14228 (s : Reads G) : Core.Red G.1 G.2 e9590 e9105 :=
  baseFull (.red_trans e9590 e9592 e9105 (h14159 s) (h14227 s) ⟨by decide, by decide⟩)

private theorem h14229 (s : Reads G) : Core.Red G.1 G.2 e9571 e9105 :=
  baseFull (.red_trans e9571 e9590 e9105 (h14152 s) (h14228 s) ⟨by decide, by decide⟩)

private theorem h14232 (s : Reads G) : Core.DefEq G.1 G.2 e9527 e9537 true :=
  baseFull (.defeq_red e9527 e9537 e9537 true true false (h14045 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e9102]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14233 (s : Reads G) : Core.DefEq G.1 G.2 e9526 e9537 true :=
  baseFull (.defeq_red e9526 e9527 e9537 true true true (h14022 s) (fun _ => h14232 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14234 (s : Reads G) : Core.DefEq G.1 G.2 e9105 e9537 true :=
  baseFull (.defeq_red e9105 e9526 e9537 true true true (h14021 s) (fun _ => h14233 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14235 (s : Reads G) : Core.DefEq G.1 G.2 e9571 e9537 true :=
  baseFull (.defeq_red e9571 e9105 e9537 true true true (h14229 s) (fun _ => h14234 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14236 (s : Reads G) : Core.DefEq G.1 G.2 e9567 e9537 true :=
  baseFull (.defeq_red e9567 e9571 e9537 true true true (h14107 s) (fun _ => h14235 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14237 (s : Reads G) : Core.DefEq G.1 G.2 e9541 e9537 true :=
  baseFull (.defeq_red e9541 e9567 e9537 true true true (h14103 s) (fun _ => h14236 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14238 (s : Reads G) : Core.DefEq G.1 G.2 e9536 e9537 true :=
  baseFull (.defeq_red e9536 e9541 e9537 true true true (h14049 s) (fun _ => h14237 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14239 (s : Reads G) : Core.DefEq G.1 G.2 e9537 e9536 true :=
  baseFull (.defeq_symm e9537 e9536 true true (h14238 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14240 (s : Reads G) : Core.DefEq G.1 G.2 e9527 e9536 true :=
  baseFull (.defeq_red e9527 e9537 e9536 true true true (h14045 s) (fun _ => h14239 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14241 (s : Reads G) : Core.DefEq G.1 G.2 e9536 e9527 true :=
  baseFull (.defeq_symm e9536 e9527 true true (h14240 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14242 (s : Reads G) : Core.DefEq G.1 G.2 e9525 e9527 true :=
  baseFull (.defeq_red e9525 e9536 e9527 true true true (h14044 s) (fun _ => h14241 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14243 (s : Reads G) : Core.DefEq G.1 G.2 e9527 e9525 true :=
  baseFull (.defeq_symm e9527 e9525 true true (h14242 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14244 (s : Reads G) : Core.DefEq G.1 G.2 e9526 e9525 true :=
  baseFull (.defeq_red e9526 e9527 e9525 true true true (h14022 s) (fun _ => h14243 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14245 (s : Reads G) : Core.DefEq G.1 G.2 e9105 e9525 true :=
  baseFull (.defeq_red e9105 e9526 e9525 true true true (h14021 s) (fun _ => h14244 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14246 (s : Reads G) : Core.DefEq G.1 G.2 e9525 e9105 true :=
  baseFull (.defeq_symm e9525 e9105 true true (h14245 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14247 (s : Reads G) : Core.DefEq G.1 G.2 e9523 e9105 true :=
  baseFull (.defeq_red e9523 e9525 e9105 true true true (h14020 s) (fun _ => h14246 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14249 (s : Reads G) : Core.Check G.1 G.2 e9508 e9252 :=
  baseFull (.check_app e9115 e9507 e9253 e9105 e9252 e9523 e9252 (h13402 s) (.inl rfl) (h14018 s) (fun _ => h14247 s) (by exact plugCorrect [e9507] rfl e9252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14250 (s : Reads G) : Core.Check G.1 G.2 e9509 e9232 :=
  baseFull (.check_app_open e9508 e9160 e9252 e9251 e9232 e9104 e9232 (h14249 s) (.inl rfl) (h13406 s) (fun _ => h13837 s) trivial (by exact plugCorrect [e9160] rfl e9232 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14259 (s : Reads G) : Core.Check G.1 G.2 e9510 e9612 :=
  baseFull (.check_app e9139 e9509 e9514 e9232 e9513 e9232 e9612 (h13990 s) (.inl rfl) (h14250 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9509] rfl e9513 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14275 (s : Reads G) : Core.Check G.1 G.2 e9177 e9616 :=
  baseFull (.check_lam e9105 e9176 e9510 e9612 e9615 e9 7 Level.zero (by decide) (by exact plugCorrect [e9200] rfl e9176 0 (by decide)) (h13246 s) (.inl rfl) (h14259 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h14295 (s : Reads G) : Core.Red G.1 G.2 e9617 e9622 :=
  baseFull (.red_beta e9127 e9171 e9602 e9622 (by exact plugCorrect [e9602] rfl e9171 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14296 (s : Reads G) : Core.Red G.1 G.2 e9621 e9623 :=
  baseFull (.red_app e41 e4391 e9620 (h139 s) ⟨by decide, by decide⟩)

private theorem h14297 (s : Reads G) : Core.Red G.1 G.2 e9622 e9624 :=
  baseFull (.red_app e9621 e9623 e4522 (h14296 s) ⟨by decide, by decide⟩)

private theorem h14298 (s : Reads G) : Core.Red G.1 G.2 e9611 e9625 :=
  baseFull (.red_app e41 e4391 e9610 (h139 s) ⟨by decide, by decide⟩)

private theorem h14299 (s : Reads G) : Core.Red G.1 G.2 e9612 e9626 :=
  baseFull (.red_app e9611 e9625 e4522 (h14298 s) ⟨by decide, by decide⟩)

private theorem h14300 (s : Reads G) : Core.Red G.1 G.2 e9625 e9627 :=
  baseFull (.red_app e4391 e4396 e9610 (h150 s) ⟨by decide, by decide⟩)

private theorem h14301 (s : Reads G) : Core.Red G.1 G.2 e9626 e9628 :=
  baseFull (.red_app e9625 e9627 e4522 (h14300 s) ⟨by decide, by decide⟩)

private theorem h14302 (s : Reads G) : Core.Red G.1 G.2 e9623 e9629 :=
  baseFull (.red_app e4391 e4396 e9620 (h150 s) ⟨by decide, by decide⟩)

private theorem h14303 (s : Reads G) : Core.Red G.1 G.2 e9624 e9630 :=
  baseFull (.red_app e9623 e9629 e4522 (h14302 s) ⟨by decide, by decide⟩)

private theorem h14304 (s : Reads G) : Core.Red G.1 G.2 e9629 e9631 :=
  baseFull (.red_app e4396 e38 e9620 (h183 s) ⟨by decide, by decide⟩)

private theorem h14305 (s : Reads G) : Core.Red G.1 G.2 e9630 e9632 :=
  baseFull (.red_app e9629 e9631 e4522 (h14304 s) ⟨by decide, by decide⟩)

private theorem h14306 (s : Reads G) : Core.Red G.1 G.2 e9627 e9633 :=
  baseFull (.red_app e4396 e38 e9610 (h183 s) ⟨by decide, by decide⟩)

private theorem h14307 (s : Reads G) : Core.Red G.1 G.2 e9628 e9634 :=
  baseFull (.red_app e9627 e9633 e4522 (h14306 s) ⟨by decide, by decide⟩)

private theorem h14309 (s : Reads G) : Core.Red G.1 G.2 e1890 e1889 :=
  baseFull (.red_delta 135 0 0 [] e1889 e1492 e1889 rfl s.plain93 s.elim93 s.v93 s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h14310 (s : Reads G) : Core.Red G.1 G.2 e8783 e9635 :=
  baseFull (.red_app e1890 e1889 e4522 (h14309 s) ⟨by decide, by decide⟩)

private theorem h14311 (s : Reads G) : Core.Red G.1 G.2 e8794 e9636 :=
  baseFull (.red_app e8783 e9635 e8793 (h14310 s) ⟨by decide, by decide⟩)

private theorem h14312 (s : Reads G) : Core.Red G.1 G.2 e8982 e9637 :=
  baseFull (.red_app e8794 e9636 e6792 (h14311 s) ⟨by decide, by decide⟩)

private theorem h14313 (s : Reads G) : Core.Red G.1 G.2 e9111 e9638 :=
  baseFull (.red_app e8982 e9637 e9110 (h14312 s) ⟨by decide, by decide⟩)

private theorem h14314 (s : Reads G) : Core.Red G.1 G.2 e9610 e9639 :=
  baseFull (.red_app e9111 e9638 e9509 (h14313 s) ⟨by decide, by decide⟩)

private theorem h14326 (s : Reads G) : Core.Red G.1 G.2 e9635 e9648 :=
  baseFull (.red_beta e1 e1888 e4522 e9648 (by exact plugCorrect [e4522] rfl e1888 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14327 (s : Reads G) : Core.Red G.1 G.2 e9636 e9649 :=
  baseFull (.red_app e9635 e9648 e8793 (h14326 s) ⟨by decide, by decide⟩)

private theorem h14337 (s : Reads G) : Core.Red G.1 G.2 e9649 e9656 :=
  baseFull (.red_beta e8782 e9647 e8793 e9656 (by exact plugCorrect [e8793] rfl e9647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14338 (s : Reads G) : Core.Red G.1 G.2 e9636 e9656 :=
  baseFull (.red_trans e9636 e9649 e9656 (h14327 s) (h14337 s) ⟨by decide, by decide⟩)

private theorem h14339 (s : Reads G) : Core.Red G.1 G.2 e9637 e9657 :=
  baseFull (.red_app e9636 e9656 e6792 (h14338 s) ⟨by decide, by decide⟩)

private theorem h14348 (s : Reads G) : Core.Red G.1 G.2 e9657 e9663 :=
  baseFull (.red_beta e1 e9655 e6792 e9663 (by exact plugCorrect [e6792] rfl e9655 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14349 (s : Reads G) : Core.Red G.1 G.2 e9637 e9663 :=
  baseFull (.red_trans e9637 e9657 e9663 (h14339 s) (h14348 s) ⟨by decide, by decide⟩)

private theorem h14350 (s : Reads G) : Core.Red G.1 G.2 e9638 e9664 :=
  baseFull (.red_app e9637 e9663 e9110 (h14349 s) ⟨by decide, by decide⟩)

private theorem h14355 (s : Reads G) : Core.Red G.1 G.2 e9664 e9667 :=
  baseFull (.red_beta e1 e9662 e9110 e9667 (by exact plugCorrect [e9110] rfl e9662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14356 (s : Reads G) : Core.Red G.1 G.2 e9638 e9667 :=
  baseFull (.red_trans e9638 e9664 e9667 (h14350 s) (h14355 s) ⟨by decide, by decide⟩)

private theorem h14357 (s : Reads G) : Core.Red G.1 G.2 e9639 e9668 :=
  baseFull (.red_app e9638 e9667 e9509 (h14356 s) ⟨by decide, by decide⟩)

private theorem h14360 (s : Reads G) : Core.Red G.1 G.2 e9668 e9669 :=
  baseFull (.red_beta e9232 e9666 e9509 e9669 (by exact plugCorrect [e9509] rfl e9666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14361 (s : Reads G) : Core.Red G.1 G.2 e9639 e9669 :=
  baseFull (.red_trans e9639 e9668 e9669 (h14357 s) (h14360 s) ⟨by decide, by decide⟩)

private theorem h14362 (s : Reads G) : Core.Red G.1 G.2 e1494 e9670 :=
  baseFull (.red_app e1244 e7802 e1493 (h9855 s) ⟨by decide, by decide⟩)

private theorem h14363 (s : Reads G) : Core.Red G.1 G.2 e9658 e9671 :=
  baseFull (.red_app e1494 e9670 e6792 (h14362 s) ⟨by decide, by decide⟩)

private theorem h14364 (s : Reads G) : Core.Red G.1 G.2 e9659 e9672 :=
  baseFull (.red_app e9658 e9671 e9650 (h14363 s) ⟨by decide, by decide⟩)

private theorem h14365 (s : Reads G) : Core.Red G.1 G.2 e9665 e9673 :=
  baseFull (.red_app e9659 e9672 e9110 (h14364 s) ⟨by decide, by decide⟩)

private theorem h14366 (s : Reads G) : Core.Red G.1 G.2 e9669 e9674 :=
  baseFull (.red_app e9665 e9673 e9509 (h14365 s) ⟨by decide, by decide⟩)

private theorem h14388 (s : Reads G) : Core.Red G.1 G.2 e9670 e9683 :=
  baseFull (.red_beta e2359 e7801 e1493 e9683 (by exact plugCorrect [e1493] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14389 (s : Reads G) : Core.Red G.1 G.2 e9671 e9684 :=
  baseFull (.red_app e9670 e9683 e6792 (h14388 s) ⟨by decide, by decide⟩)

private theorem h14396 (s : Reads G) : Core.Red G.1 G.2 e9684 e9688 :=
  baseFull (.red_beta e1 e9682 e6792 e9688 (by exact plugCorrect [e6792] rfl e9682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14397 (s : Reads G) : Core.Red G.1 G.2 e9671 e9688 :=
  baseFull (.red_trans e9671 e9684 e9688 (h14389 s) (h14396 s) ⟨by decide, by decide⟩)

private theorem h14398 (s : Reads G) : Core.Red G.1 G.2 e9672 e9689 :=
  baseFull (.red_app e9671 e9688 e9650 (h14397 s) ⟨by decide, by decide⟩)

private theorem h14404 (s : Reads G) : Core.Red G.1 G.2 e9689 e9691 :=
  baseFull (.red_beta e9677 e9687 e9650 e9691 (by exact plugCorrect [e9650] rfl e9687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14405 (s : Reads G) : Core.Red G.1 G.2 e9672 e9691 :=
  baseFull (.red_trans e9672 e9689 e9691 (h14398 s) (h14404 s) ⟨by decide, by decide⟩)

private theorem h14406 (s : Reads G) : Core.Red G.1 G.2 e9673 e9692 :=
  baseFull (.red_app e9672 e9691 e9110 (h14405 s) ⟨by decide, by decide⟩)

private theorem h14407 (s : Reads G) : Core.Red G.1 G.2 e9674 e9693 :=
  baseFull (.red_app e9673 e9692 e9509 (h14406 s) ⟨by decide, by decide⟩)

private theorem h14424 (s : Reads G) : Core.Red G.1 G.2 e1711 e9703 :=
  baseFull (.red_delta 166 1 0 [(Level.succ Level.zero)] e1710 e1681 e9703 rfl s.plain105 s.elim105 s.v105 s.c105 (by lv) ⟨by decide, by decide⟩)

private theorem h14425 (s : Reads G) : Core.Red G.1 G.2 e1712 e9704 :=
  baseFull (.red_app e1711 e9703 e1 (h14424 s) ⟨by decide, by decide⟩)

private theorem h14426 (s : Reads G) : Core.Red G.1 G.2 e9106 e9705 :=
  baseFull (.red_app e1712 e9704 e9105 (h14425 s) ⟨by decide, by decide⟩)

private theorem h14427 (s : Reads G) : Core.Red G.1 G.2 e9618 e9706 :=
  baseFull (.red_app e9106 e9705 e9602 (h14426 s) ⟨by decide, by decide⟩)

private theorem h14428 (s : Reads G) : Core.Red G.1 G.2 e9619 e9707 :=
  baseFull (.red_app e9618 e9706 e9163 (h14427 s) ⟨by decide, by decide⟩)

private theorem h14429 (s : Reads G) : Core.Red G.1 G.2 e9620 e9708 :=
  baseFull (.red_app e9619 e9707 e9122 (h14428 s) ⟨by decide, by decide⟩)

private theorem h14448 (s : Reads G) : Core.Red G.1 G.2 e9704 e9719 :=
  baseFull (.red_beta e0 e9702 e1 e9719 (by exact plugCorrect [e1] rfl e9702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14449 (s : Reads G) : Core.Red G.1 G.2 e9705 e9720 :=
  baseFull (.red_app e9704 e9719 e9105 (h14448 s) ⟨by decide, by decide⟩)

private theorem h14475 (s : Reads G) : Core.Red G.1 G.2 e9720 e9733 :=
  baseFull (.red_beta e9 e9718 e9105 e9733 (by exact plugCorrect [e9105] rfl e9718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14476 (s : Reads G) : Core.Red G.1 G.2 e9705 e9733 :=
  baseFull (.red_trans e9705 e9720 e9733 (h14449 s) (h14475 s) ⟨by decide, by decide⟩)

private theorem h14477 (s : Reads G) : Core.Red G.1 G.2 e9706 e9734 :=
  baseFull (.red_app e9705 e9733 e9602 (h14476 s) ⟨by decide, by decide⟩)

private theorem h14494 (s : Reads G) : Core.Red G.1 G.2 e9734 e9742 :=
  baseFull (.red_beta e9127 e9732 e9602 e9742 (by exact plugCorrect [e9602] rfl e9732 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14495 (s : Reads G) : Core.Red G.1 G.2 e9706 e9742 :=
  baseFull (.red_trans e9706 e9734 e9742 (h14477 s) (h14494 s) ⟨by decide, by decide⟩)

private theorem h14496 (s : Reads G) : Core.Red G.1 G.2 e9707 e9743 :=
  baseFull (.red_app e9706 e9742 e9163 (h14495 s) ⟨by decide, by decide⟩)

private theorem h14505 (s : Reads G) : Core.Red G.1 G.2 e9743 e9746 :=
  baseFull (.red_beta e9193 e9741 e9163 e9746 (by exact plugCorrect [e9163] rfl e9741 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14506 (s : Reads G) : Core.Red G.1 G.2 e9707 e9746 :=
  baseFull (.red_trans e9707 e9743 e9746 (h14496 s) (h14505 s) ⟨by decide, by decide⟩)

private theorem h14507 (s : Reads G) : Core.Red G.1 G.2 e9708 e9747 :=
  baseFull (.red_app e9707 e9746 e9122 (h14506 s) ⟨by decide, by decide⟩)

private theorem h14516 (s : Reads G) : Core.Red G.1 G.2 e9747 e9750 :=
  baseFull (.red_beta e9194 e9745 e9122 e9750 (by exact plugCorrect [e9122] rfl e9745 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14517 (s : Reads G) : Core.Red G.1 G.2 e9708 e9750 :=
  baseFull (.red_trans e9708 e9747 e9750 (h14507 s) (h14516 s) ⟨by decide, by decide⟩)

private theorem h14518 (s : Reads G) : Core.Red G.1 G.2 e9724 e9751 :=
  baseFull (.red_app e4584 e4650 e9723 (h898 s) ⟨by decide, by decide⟩)

private theorem h14519 (s : Reads G) : Core.Red G.1 G.2 e9736 e9752 :=
  baseFull (.red_app e9724 e9751 e9735 (h14518 s) ⟨by decide, by decide⟩)

private theorem h14520 (s : Reads G) : Core.Red G.1 G.2 e9748 e9753 :=
  baseFull (.red_app e9736 e9752 e9122 (h14519 s) ⟨by decide, by decide⟩)

private theorem h14521 (s : Reads G) : Core.Red G.1 G.2 e9749 e9754 :=
  baseFull (.red_app e9748 e9753 e9163 (h14520 s) ⟨by decide, by decide⟩)

private theorem h14522 (s : Reads G) : Core.Red G.1 G.2 e9750 e9755 :=
  baseFull (.red_app e9749 e9754 e9739 (h14521 s) ⟨by decide, by decide⟩)

private theorem h14543 (s : Reads G) : Core.Red G.1 G.2 e9751 e9764 :=
  baseFull (.red_beta e4642 e4649 e9723 e9764 (by exact plugCorrect [e9723] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14544 (s : Reads G) : Core.Red G.1 G.2 e9752 e9765 :=
  baseFull (.red_app e9751 e9764 e9735 (h14543 s) ⟨by decide, by decide⟩)

private theorem h14553 (s : Reads G) : Core.Red G.1 G.2 e9765 e9768 :=
  baseFull (.red_beta e122 e9763 e9735 e9768 (by exact plugCorrect [e9735] rfl e9763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14554 (s : Reads G) : Core.Red G.1 G.2 e9752 e9768 :=
  baseFull (.red_trans e9752 e9765 e9768 (h14544 s) (h14553 s) ⟨by decide, by decide⟩)

private theorem h14555 (s : Reads G) : Core.Red G.1 G.2 e9753 e9769 :=
  baseFull (.red_app e9752 e9768 e9122 (h14554 s) ⟨by decide, by decide⟩)

private theorem h14565 (s : Reads G) : Core.Red G.1 G.2 e9769 e9773 :=
  baseFull (.red_beta e9756 e9767 e9122 e9773 (by exact plugCorrect [e9122] rfl e9767 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14566 (s : Reads G) : Core.Red G.1 G.2 e9753 e9773 :=
  baseFull (.red_trans e9753 e9769 e9773 (h14555 s) (h14565 s) ⟨by decide, by decide⟩)

private theorem h14567 (s : Reads G) : Core.Red G.1 G.2 e9754 e9774 :=
  baseFull (.red_app e9753 e9773 e9163 (h14566 s) ⟨by decide, by decide⟩)

private theorem h14573 (s : Reads G) : Core.Red G.1 G.2 e9774 e9776 :=
  baseFull (.red_beta e9757 e9772 e9163 e9776 (by exact plugCorrect [e9163] rfl e9772 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14574 (s : Reads G) : Core.Red G.1 G.2 e9735 e9777 :=
  baseFull (.red_app e9515 e9593 e9602 (h14162 s) ⟨by decide, by decide⟩)

private theorem h14575 (s : Reads G) : Core.Red G.1 G.2 e9777 e9778 :=
  baseFull (.red_app e9593 e9595 e9602 (h14166 s) ⟨by decide, by decide⟩)

private theorem h14577 (s : Reads G) : Core.Red G.1 G.2 e9778 e9779 :=
  baseFull (.red_beta e9127 e1687 e9602 e9779 (by exact plugCorrect [e9602] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14578 (s : Reads G) : Core.Red G.1 G.2 e9779 e133 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e9602 e9602 e133 (.inl rfl) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e9105,e133,e9200],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e9105,e133,e9200],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h14579 (s : Reads G) : Core.Red G.1 G.2 e9778 e133 :=
  baseFull (.red_trans e9778 e9779 e133 (h14577 s) (h14578 s) ⟨by decide, by decide⟩)

private theorem h14580 (s : Reads G) : Core.Red G.1 G.2 e9777 e133 :=
  baseFull (.red_trans e9777 e9778 e133 (h14575 s) (h14579 s) ⟨by decide, by decide⟩)

private theorem h14581 (s : Reads G) : Core.Red G.1 G.2 e9735 e133 :=
  baseFull (.red_trans e9735 e9777 e133 (h14574 s) (h14580 s) ⟨by decide, by decide⟩)

private theorem h14592 (s : Reads G) : Core.Red G.1 G.2 e9776 e9782 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e9723) (l := e9122) (r := e9163) (major := e9735) (.inr (h14581 s)) rfl rfl rfl rfl

private theorem h14601 (s : Reads G) : Core.Red G.1 G.2 e9780 e9784 :=
  baseFull (.red_beta e4642 e4677 e9723 e9784 (by exact plugCorrect [e9723] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14602 (s : Reads G) : Core.Red G.1 G.2 e9781 e9785 :=
  baseFull (.red_app e9780 e9784 e9122 (h14601 s) ⟨by decide, by decide⟩)

private theorem h14604 (s : Reads G) : Core.Red G.1 G.2 e9785 e9783 :=
  baseFull (.red_beta e9756 e9783 e9122 e9783 (by exact plugCorrect [e9122] rfl e9783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14605 (s : Reads G) : Core.Red G.1 G.2 e9781 e9783 :=
  baseFull (.red_trans e9781 e9785 e9783 (h14602 s) (h14604 s) ⟨by decide, by decide⟩)

private theorem h14606 (s : Reads G) : Core.Red G.1 G.2 e9782 e9786 :=
  baseFull (.red_app e9781 e9783 e9163 (h14605 s) ⟨by decide, by decide⟩)

private theorem h14607 (s : Reads G) : Core.Red G.1 G.2 e9786 e9163 :=
  baseFull (.red_beta e9757 e5 e9163 e9163 (by exact plugCorrect [e9163] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14608 (s : Reads G) : Core.Red G.1 G.2 e9782 e9163 :=
  baseFull (.red_trans e9782 e9786 e9163 (h14606 s) (h14607 s) ⟨by decide, by decide⟩)

private theorem h14609 (s : Reads G) : Core.Red G.1 G.2 e9776 e9163 :=
  baseFull (.red_trans e9776 e9782 e9163 (h14592 s) (h14608 s) ⟨by decide, by decide⟩)

private theorem h14610 (s : Reads G) : Core.Red G.1 G.2 e9774 e9163 :=
  baseFull (.red_trans e9774 e9776 e9163 (h14573 s) (h14609 s) ⟨by decide, by decide⟩)

private theorem h14611 (s : Reads G) : Core.Red G.1 G.2 e9754 e9163 :=
  baseFull (.red_trans e9754 e9774 e9163 (h14567 s) (h14610 s) ⟨by decide, by decide⟩)

private theorem h14612 (s : Reads G) : Core.Red G.1 G.2 e9755 e9787 :=
  baseFull (.red_app e9754 e9163 e9739 (h14611 s) ⟨by decide, by decide⟩)

private theorem h14621 (s : Reads G) : Core.Red G.1 G.2 e9787 e9790 :=
  baseFull (.red_beta e9105 e9162 e9739 e9790 (by exact plugCorrect [e9739] rfl e9162 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14622 (s : Reads G) : Core.Red G.1 G.2 e9755 e9790 :=
  baseFull (.red_trans e9755 e9787 e9790 (h14612 s) (h14621 s) ⟨by decide, by decide⟩)

private theorem h14623 (s : Reads G) : Core.Red G.1 G.2 e9790 e9791 :=
  baseFull (.red_app e9111 e9638 e9789 (h14313 s) ⟨by decide, by decide⟩)

private theorem h14624 (s : Reads G) : Core.Red G.1 G.2 e9791 e9792 :=
  baseFull (.red_app e9638 e9667 e9789 (h14356 s) ⟨by decide, by decide⟩)

private theorem h14629 (s : Reads G) : Core.Red G.1 G.2 e9792 e9793 :=
  baseFull (.red_beta e9232 e9666 e9789 e9793 (by exact plugCorrect [e9789] rfl e9666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14630 (s : Reads G) : Core.Red G.1 G.2 e9791 e9793 :=
  baseFull (.red_trans e9791 e9792 e9793 (h14624 s) (h14629 s) ⟨by decide, by decide⟩)

private theorem h14631 (s : Reads G) : Core.Red G.1 G.2 e9793 e9794 :=
  baseFull (.red_app e9665 e9673 e9789 (h14365 s) ⟨by decide, by decide⟩)

private theorem h14632 (s : Reads G) : Core.Red G.1 G.2 e9794 e9795 :=
  baseFull (.red_app e9673 e9692 e9789 (h14406 s) ⟨by decide, by decide⟩)

private theorem h14633 (s : Reads G) : Core.Infer G.1 G.2 e1855 e1854 :=
  baseFull (.infer_const 189 0 0 [] e1854 e1854 rfl s.c118 (by lv) ⟨by decide, by decide⟩)

private theorem h14634 (s : Reads G) : Core.Infer G.1 G.2 e9112 e9243 :=
  baseFull (.infer_app e1855 e9102 e1854 e1 e1853 e9243 (h14633 s) (.inl rfl) (by exact plugCorrect [e9102] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14635 (s : Reads G) : Core.Infer G.1 G.2 e9113 e9248 :=
  baseFull (.infer_app e9112 e4522 e9243 e1 e9242 e9248 (h14634 s) (.inl rfl) (by exact plugCorrect [e4522] rfl e9242 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14636 (s : Reads G) : Core.Infer G.1 G.2 e9114 e9254 :=
  baseFull (.infer_app e9113 e6792 e9248 e1 e9247 e9254 (h14635 s) (.inl rfl) (by exact plugCorrect [e6792] rfl e9247 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14637 (s : Reads G) : Core.Infer G.1 G.2 e9115 e9253 :=
  baseFull (.infer_app e9114 e8793 e9254 e8782 e9253 e9253 (h14636 s) (.inl rfl) (by exact plugCorrect [e8793] rfl e9253 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14639 (s : Reads G) : Core.Infer G.1 G.2 e9788 e9252 :=
  baseFull (.infer_app e9115 e9739 e9253 e9105 e9252 e9252 (h14637 s) (.inl rfl) (by exact plugCorrect [e9739] rfl e9252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14640 (s : Reads G) : Core.Infer G.1 G.2 e9789 e9232 :=
  baseFull (.infer_app e9788 e9160 e9252 e9251 e9232 e9232 (h14639 s) (.inl rfl) (by exact plugCorrect [e9160] rfl e9232 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14641 (s : Reads G) : Core.Infer G.1 G.2 e17 e4357 :=
  baseFull (.infer_const 79 1 0 [Level.zero] e13 e4357 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h14642 (s : Reads G) : Core.Infer G.1 G.2 e18 e4358 :=
  baseFull (.infer_app e17 e1 e4357 e0 e4356 e4358 (h14641 s) (.inl rfl) (by exact plugCorrect [e1] rfl e4356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14643 (s : Reads G) : Core.Infer G.1 G.2 e41 e29 :=
  baseFull (.infer_app e18 e40 e4358 e20 e29 e29 (h14642 s) (.inl rfl) (by exact plugCorrect [e40] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14645 (s : Reads G) : Core.Infer G.1 G.2 e9231 e28 :=
  baseFull (.infer_app e41 e9110 e29 e1 e28 e28 (h14643 s) (.inl rfl) (by exact plugCorrect [e9110] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14646 (s : Reads G) : Core.Infer G.1 G.2 e9232 e9 :=
  baseFull (.infer_app e9231 e6792 e28 e1 e9 e9 (h14645 s) (.inl rfl) (by exact plugCorrect [e6792] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14647 (s : Reads G) : Core.Infer G.1 G.2 e9508 e9252 :=
  baseFull (.infer_app e9115 e9507 e9253 e9105 e9252 e9252 (h14637 s) (.inl rfl) (by exact plugCorrect [e9507] rfl e9252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14648 (s : Reads G) : Core.Infer G.1 G.2 e9509 e9232 :=
  baseFull (.infer_app e9508 e9160 e9252 e9251 e9232 e9232 (h14647 s) (.inl rfl) (by exact plugCorrect [e9160] rfl e9232 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14657 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9789 1 :=
  baseFull (.normal_shape e9789 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 189 [] [e9102,e4522,e6792,e8793,e9739,e9160]) s.elim118 s.plain118))

private theorem h14661 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9509 1 :=
  baseFull (.normal_shape e9509 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 189 [] [e9102,e4522,e6792,e8793,e9507,e9160]) s.elim118 s.plain118))

private theorem h14662 (s : Reads G) : Core.DefEq G.1 G.2 e9789 e9509 true :=
  baseFull (.defeq_irrel e9789 e9509 e9232 e9 e9232 Level.zero true true (by decide) (by decide) (h14640 s) (h14646 s) (.inl rfl) rfl (h14648 s) (fun h => (h rfl).elim) (h14657 s) (h14661 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14663 (s : Reads G) : Core.Red G.1 G.2 e9678 e9796 :=
  baseFull (.red_app e7795 e7855 e1493 (h9945 s) ⟨by decide, by decide⟩)

private theorem h14664 (s : Reads G) : Core.Red G.1 G.2 e9685 e9797 :=
  baseFull (.red_app e9678 e9796 e6792 (h14663 s) ⟨by decide, by decide⟩)

private theorem h14665 (s : Reads G) : Core.Red G.1 G.2 e9690 e9798 :=
  baseFull (.red_app e9685 e9797 e9650 (h14664 s) ⟨by decide, by decide⟩)

private theorem h14713 (s : Reads G) : Core.Red G.1 G.2 e9796 e9822 :=
  baseFull (.red_beta e2359 e7854 e1493 e9822 (by exact plugCorrect [e1493] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14714 (s : Reads G) : Core.Red G.1 G.2 e9797 e9823 :=
  baseFull (.red_app e9796 e9822 e6792 (h14713 s) ⟨by decide, by decide⟩)

private theorem h14718 (s : Reads G) : Core.Red G.1 G.2 e9823 e9825 :=
  baseFull (.red_beta e1 e9821 e6792 e9825 (by exact plugCorrect [e6792] rfl e9821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14719 (s : Reads G) : Core.Red G.1 G.2 e9797 e9825 :=
  baseFull (.red_trans e9797 e9823 e9825 (h14714 s) (h14718 s) ⟨by decide, by decide⟩)

private theorem h14720 (s : Reads G) : Core.Red G.1 G.2 e9798 e9826 :=
  baseFull (.red_app e9797 e9825 e9650 (h14719 s) ⟨by decide, by decide⟩)

private theorem h14745 (s : Reads G) : Core.Red G.1 G.2 e9826 e9839 :=
  baseFull (.red_beta e9677 e9824 e9650 e9839 (by exact plugCorrect [e9650] rfl e9824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14746 (s : Reads G) : Core.Red G.1 G.2 e9798 e9839 :=
  baseFull (.red_trans e9798 e9826 e9839 (h14720 s) (h14745 s) ⟨by decide, by decide⟩)

private theorem h14747 (s : Reads G) : Core.Red G.1 G.2 e9690 e9839 :=
  baseFull (.red_trans e9690 e9798 e9839 (h14665 s) (h14746 s) ⟨by decide, by decide⟩)

private theorem h14748 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6792 true :=
  baseFull (.stuck_fvar e6792 e1 3 [] (by decide) (Spine.spine_head e6792 (fun _ _ h => nomatch h)))

private theorem h14749 (s : Reads G) : Core.Infer G.1 G.2 e6792 e1 :=
  baseFull (.infer_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h14757 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e9839 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e9839 e6792 e6792 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e9802,e9830,e9837,e6792],[e9802,e9830,e9837],[],[],0,(Spine.spine_app _ e6792 _ [e9802,e9830,e9837] (Spine.spine_app _ e9837 _ [e9802,e9830] (Spine.spine_app _ e9830 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h14748 s) ⟨e1,[],[],(h14749 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h14761 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e9795 true :=
  baseFull (.stuck_proj e9795 e9690 e9839 7 0 [e9110,e9789] (by decide) (Spine.spine_app _ e9789 _ [e9110] (Spine.spine_app _ e9110 _ [] (Spine.spine_head e9691 (fun _ _ h => nomatch h)))) true (fun _ => h14747 s) (by intro h; first | rfl | cases h) (h14757 s))

private theorem h14762 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9795 2 :=
  baseFull (.normal_stuck e9795 2 true (.inr rfl) (h14761 s))

private theorem h14764 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e9693 true :=
  baseFull (.stuck_proj e9693 e9690 e9839 7 0 [e9110,e9509] (by decide) (Spine.spine_app _ e9509 _ [e9110] (Spine.spine_app _ e9110 _ [] (Spine.spine_head e9691 (fun _ _ h => nomatch h)))) true (fun _ => h14747 s) (by intro h; first | rfl | cases h) (h14757 s))

private theorem h14765 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9693 2 :=
  baseFull (.normal_stuck e9693 2 true (.inr rfl) (h14764 s))

private theorem h14766 (s : Reads G) : Core.DefEq G.1 G.2 e9795 e9693 true :=
  baseFull (.defeq_app_ev e9692 e9789 e9692 e9509 e9795 e9693 true true (fun h => (h rfl).elim) (fun _ => h14662 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, (fun _ => h14762 s), (fun _ => h14765 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h14767 (s : Reads G) : Core.DefEq G.1 G.2 e9794 e9693 true :=
  baseFull (.defeq_red e9794 e9795 e9693 true true true (h14632 s) (fun _ => h14766 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14768 (s : Reads G) : Core.DefEq G.1 G.2 e9793 e9693 true :=
  baseFull (.defeq_red e9793 e9794 e9693 true true true (h14631 s) (fun _ => h14767 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14769 (s : Reads G) : Core.DefEq G.1 G.2 e9791 e9693 true :=
  baseFull (.defeq_red e9791 e9793 e9693 true true true (h14630 s) (fun _ => h14768 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14770 (s : Reads G) : Core.DefEq G.1 G.2 e9790 e9693 true :=
  baseFull (.defeq_red e9790 e9791 e9693 true true true (h14623 s) (fun _ => h14769 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14771 (s : Reads G) : Core.DefEq G.1 G.2 e9755 e9693 true :=
  baseFull (.defeq_red e9755 e9790 e9693 true true true (h14622 s) (fun _ => h14770 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14772 (s : Reads G) : Core.DefEq G.1 G.2 e9750 e9693 true :=
  baseFull (.defeq_red e9750 e9755 e9693 true true true (h14522 s) (fun _ => h14771 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14773 (s : Reads G) : Core.DefEq G.1 G.2 e9708 e9693 true :=
  baseFull (.defeq_red e9708 e9750 e9693 true true true (h14517 s) (fun _ => h14772 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14774 (s : Reads G) : Core.DefEq G.1 G.2 e9620 e9693 true :=
  baseFull (.defeq_red e9620 e9708 e9693 true true true (h14429 s) (fun _ => h14773 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14775 (s : Reads G) : Core.DefEq G.1 G.2 e9693 e9620 true :=
  baseFull (.defeq_symm e9693 e9620 true true (h14774 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14776 (s : Reads G) : Core.DefEq G.1 G.2 e9674 e9620 true :=
  baseFull (.defeq_red e9674 e9693 e9620 true true true (h14407 s) (fun _ => h14775 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14777 (s : Reads G) : Core.DefEq G.1 G.2 e9669 e9620 true :=
  baseFull (.defeq_red e9669 e9674 e9620 true true true (h14366 s) (fun _ => h14776 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14778 (s : Reads G) : Core.DefEq G.1 G.2 e9639 e9620 true :=
  baseFull (.defeq_red e9639 e9669 e9620 true true true (h14361 s) (fun _ => h14777 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14779 (s : Reads G) : Core.DefEq G.1 G.2 e9610 e9620 true :=
  baseFull (.defeq_red e9610 e9639 e9620 true true true (h14314 s) (fun _ => h14778 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14784 (s : Reads G) : Core.DefEq G.1 G.2 e9633 e9631 true :=
  baseFull (.defeq_app e38 e9610 e38 e9620 true true (fun h => (h rfl).elim) (fun _ => h14779 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9610]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9620]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14789 (s : Reads G) : Core.DefEq G.1 G.2 e9634 e9632 true :=
  baseFull (.defeq_app e9633 e4522 e9631 e4522 true true (fun _ => h14784 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9610,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9620,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14790 (s : Reads G) : Core.DefEq G.1 G.2 e9628 e9632 true :=
  baseFull (.defeq_red e9628 e9634 e9632 true true true (h14307 s) (fun _ => h14789 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14791 (s : Reads G) : Core.DefEq G.1 G.2 e9632 e9628 true :=
  baseFull (.defeq_symm e9632 e9628 true true (h14790 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14792 (s : Reads G) : Core.DefEq G.1 G.2 e9630 e9628 true :=
  baseFull (.defeq_red e9630 e9632 e9628 true true true (h14305 s) (fun _ => h14791 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14793 (s : Reads G) : Core.DefEq G.1 G.2 e9624 e9628 true :=
  baseFull (.defeq_red e9624 e9630 e9628 true true true (h14303 s) (fun _ => h14792 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14794 (s : Reads G) : Core.DefEq G.1 G.2 e9628 e9624 true :=
  baseFull (.defeq_symm e9628 e9624 true true (h14793 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14795 (s : Reads G) : Core.DefEq G.1 G.2 e9626 e9624 true :=
  baseFull (.defeq_red e9626 e9628 e9624 true true true (h14301 s) (fun _ => h14794 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14796 (s : Reads G) : Core.DefEq G.1 G.2 e9612 e9624 true :=
  baseFull (.defeq_red e9612 e9626 e9624 true true true (h14299 s) (fun _ => h14795 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14797 (s : Reads G) : Core.DefEq G.1 G.2 e9624 e9612 true :=
  baseFull (.defeq_symm e9624 e9612 true true (h14796 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14798 (s : Reads G) : Core.DefEq G.1 G.2 e9622 e9612 true :=
  baseFull (.defeq_red e9622 e9624 e9612 true true true (h14297 s) (fun _ => h14797 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14799 (s : Reads G) : Core.DefEq G.1 G.2 e9617 e9612 true :=
  baseFull (.defeq_red e9617 e9622 e9612 true true true (h14295 s) (fun _ => h14798 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14800 (s : Reads G) : Core.DefEq G.1 G.2 e9612 e9617 true :=
  baseFull (.defeq_symm e9612 e9617 true true (h14799 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14801 (s : Reads G) : Core.DefEq G.1 G.2 e9616 e9496 true :=
  baseFull (.defeq_pi e9105 e9105 e9615 e9495 e9612 e9617 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9200] rfl e9615 0 (by decide)) (by exact plugCorrect [e9200] rfl e9495 0 (by decide)) (fun _ => h14800 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14803 (s : Reads G) : Core.Check G.1 G.2 e9178 e9504 :=
  baseFull (.check_app e9174 e9177 e9505 e9496 e9504 e9616 e9504 (h13970 s) (.inl rfl) (h14275 s) (fun _ => h14801 s) (by exact plugCorrect [e9177] rfl e9504 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14818 (s : Reads G) : Core.Check G.1 G.2 e1998 e1468 :=
  baseFull (.check_const 1132 0 0 [] e1468 e1468 rfl s.c90 (by lv) ⟨by decide, by decide⟩)

private theorem h14825 (s : Reads G) : Core.Check G.1 G.2 e8899 e9850 :=
  baseFull (.check_app e1998 e4522 e1468 e1 e1467 e1 e9850 (h14818 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14827 (s : Reads G) : Core.Check G.1 G.2 e2000 e1482 :=
  baseFull (.check_const 1110 0 0 [] e1482 e1482 rfl s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h14831 (s : Reads G) : Core.Check G.1 G.2 e9149 e9851 :=
  baseFull (.check_app e2000 e9105 e1482 e9 e1481 e9 e9851 (h14827 s) (.inl rfl) (h13246 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9105] rfl e1481 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14832 (s : Reads G) : Core.Check G.1 G.2 e9840 e9121 :=
  baseFull (.check_fvar 7 e9121 ⟨by decide, by decide⟩)

private theorem h14834 (s : Reads G) : Core.Check G.1 G.2 e9841 e9127 :=
  baseFull (.check_app e9149 e9840 e9851 e9121 e9127 e9121 e9127 (h14831 s) (.inl rfl) (h14832 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9840] rfl e9127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14836 (s : Reads G) : Core.Check G.1 G.2 e9842 e9196 :=
  baseFull (.check_app e9106 e9841 e9197 e9127 e9196 e9127 e9196 (h13262 s) (.inl rfl) (h14834 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9841] rfl e9196 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14837 (s : Reads G) : Core.Check G.1 G.2 e9843 e9195 :=
  baseFull (.check_app e9842 e9163 e9196 e9193 e9195 e9193 e9195 (h14836 s) (.inl rfl) (h13843 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9163] rfl e9195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14838 (s : Reads G) : Core.Check G.1 G.2 e9844 e1 :=
  baseFull (.check_app e9843 e9122 e9195 e9194 e1 e9194 e1 (h14837 s) (.inl rfl) (h13850 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9122] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14851 (s : Reads G) : Core.Check G.1 G.2 e9845 e9856 :=
  baseFull (.check_app e8899 e9844 e9850 e1 e9849 e1 e9856 (h14825 s) (.inl rfl) (h14838 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9844] rfl e9849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14852 (s : Reads G) : Core.Red G.1 G.2 e9852 e9857 :=
  baseFull (.red_app e4523 e4566 e9844 (h724 s) ⟨by decide, by decide⟩)

private theorem h14853 (s : Reads G) : Core.Red G.1 G.2 e9857 e9858 :=
  baseFull (.red_app e4566 e4579 e9844 (h752 s) ⟨by decide, by decide⟩)

private theorem h14854 (s : Reads G) : Core.Red G.1 G.2 e9858 e9859 :=
  baseFull (.red_app e4579 e4581 e9844 (h754 s) ⟨by decide, by decide⟩)

private theorem h14855 (s : Reads G) : Core.Red G.1 G.2 e9842 e9860 :=
  baseFull (.red_app e9106 e9705 e9841 (h14426 s) ⟨by decide, by decide⟩)

private theorem h14856 (s : Reads G) : Core.Red G.1 G.2 e9843 e9861 :=
  baseFull (.red_app e9842 e9860 e9163 (h14855 s) ⟨by decide, by decide⟩)

private theorem h14857 (s : Reads G) : Core.Red G.1 G.2 e9844 e9862 :=
  baseFull (.red_app e9843 e9861 e9122 (h14856 s) ⟨by decide, by decide⟩)

private theorem h14858 (s : Reads G) : Core.Red G.1 G.2 e9860 e9863 :=
  baseFull (.red_app e9705 e9733 e9841 (h14476 s) ⟨by decide, by decide⟩)

private theorem h14876 (s : Reads G) : Core.Red G.1 G.2 e9863 e9871 :=
  baseFull (.red_beta e9127 e9732 e9841 e9871 (by exact plugCorrect [e9841] rfl e9732 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14877 (s : Reads G) : Core.Red G.1 G.2 e9860 e9871 :=
  baseFull (.red_trans e9860 e9863 e9871 (h14858 s) (h14876 s) ⟨by decide, by decide⟩)

private theorem h14878 (s : Reads G) : Core.Red G.1 G.2 e9861 e9872 :=
  baseFull (.red_app e9860 e9871 e9163 (h14877 s) ⟨by decide, by decide⟩)

private theorem h14884 (s : Reads G) : Core.Red G.1 G.2 e9872 e9875 :=
  baseFull (.red_beta e9193 e9870 e9163 e9875 (by exact plugCorrect [e9163] rfl e9870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14885 (s : Reads G) : Core.Red G.1 G.2 e9861 e9875 :=
  baseFull (.red_trans e9861 e9872 e9875 (h14878 s) (h14884 s) ⟨by decide, by decide⟩)

private theorem h14886 (s : Reads G) : Core.Red G.1 G.2 e9862 e9876 :=
  baseFull (.red_app e9861 e9875 e9122 (h14885 s) ⟨by decide, by decide⟩)

private theorem h14892 (s : Reads G) : Core.Red G.1 G.2 e9876 e9879 :=
  baseFull (.red_beta e9194 e9874 e9122 e9879 (by exact plugCorrect [e9122] rfl e9874 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14893 (s : Reads G) : Core.Red G.1 G.2 e9862 e9879 :=
  baseFull (.red_trans e9862 e9876 e9879 (h14886 s) (h14892 s) ⟨by decide, by decide⟩)

private theorem h14894 (s : Reads G) : Core.Red G.1 G.2 e9865 e9880 :=
  baseFull (.red_app e9724 e9751 e9864 (h14518 s) ⟨by decide, by decide⟩)

private theorem h14895 (s : Reads G) : Core.Red G.1 G.2 e9877 e9881 :=
  baseFull (.red_app e9865 e9880 e9122 (h14894 s) ⟨by decide, by decide⟩)

private theorem h14896 (s : Reads G) : Core.Red G.1 G.2 e9878 e9882 :=
  baseFull (.red_app e9877 e9881 e9163 (h14895 s) ⟨by decide, by decide⟩)

private theorem h14897 (s : Reads G) : Core.Red G.1 G.2 e9879 e9883 :=
  baseFull (.red_app e9878 e9882 e9868 (h14896 s) ⟨by decide, by decide⟩)

private theorem h14898 (s : Reads G) : Core.Red G.1 G.2 e9880 e9884 :=
  baseFull (.red_app e9751 e9764 e9864 (h14543 s) ⟨by decide, by decide⟩)

private theorem h14907 (s : Reads G) : Core.Red G.1 G.2 e9884 e9887 :=
  baseFull (.red_beta e122 e9763 e9864 e9887 (by exact plugCorrect [e9864] rfl e9763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14908 (s : Reads G) : Core.Red G.1 G.2 e9880 e9887 :=
  baseFull (.red_trans e9880 e9884 e9887 (h14898 s) (h14907 s) ⟨by decide, by decide⟩)

private theorem h14909 (s : Reads G) : Core.Red G.1 G.2 e9881 e9888 :=
  baseFull (.red_app e9880 e9887 e9122 (h14908 s) ⟨by decide, by decide⟩)

private theorem h14913 (s : Reads G) : Core.Red G.1 G.2 e9888 e9890 :=
  baseFull (.red_beta e9756 e9886 e9122 e9890 (by exact plugCorrect [e9122] rfl e9886 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14914 (s : Reads G) : Core.Red G.1 G.2 e9881 e9890 :=
  baseFull (.red_trans e9881 e9888 e9890 (h14909 s) (h14913 s) ⟨by decide, by decide⟩)

private theorem h14915 (s : Reads G) : Core.Red G.1 G.2 e9882 e9891 :=
  baseFull (.red_app e9881 e9890 e9163 (h14914 s) ⟨by decide, by decide⟩)

private theorem h14918 (s : Reads G) : Core.Red G.1 G.2 e9891 e9892 :=
  baseFull (.red_beta e9757 e9889 e9163 e9892 (by exact plugCorrect [e9163] rfl e9889 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14919 (s : Reads G) : Core.Red G.1 G.2 e9864 e9893 :=
  baseFull (.red_app e9515 e9593 e9841 (h14162 s) ⟨by decide, by decide⟩)

private theorem h14920 (s : Reads G) : Core.Red G.1 G.2 e9893 e9894 :=
  baseFull (.red_app e9593 e9595 e9841 (h14166 s) ⟨by decide, by decide⟩)

private theorem h14923 (s : Reads G) : Core.Red G.1 G.2 e9894 e9895 :=
  baseFull (.red_beta e9127 e1687 e9841 e9895 (by exact plugCorrect [e9841] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14925 (s : Reads G) : Core.Red G.1 G.2 e2000 e1486 :=
  baseFull (.red_delta 1110 0 0 [] e1486 e1482 e1486 rfl s.plain91 s.elim91 s.v91 s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h14926 (s : Reads G) : Core.Red G.1 G.2 e9149 e9896 :=
  baseFull (.red_app e2000 e1486 e9105 (h14925 s) ⟨by decide, by decide⟩)

private theorem h14927 (s : Reads G) : Core.Red G.1 G.2 e9841 e9897 :=
  baseFull (.red_app e9149 e9896 e9840 (h14926 s) ⟨by decide, by decide⟩)

private theorem h14932 (s : Reads G) : Core.Red G.1 G.2 e9896 e9898 :=
  baseFull (.red_beta e9 e1485 e9105 e9898 (by exact plugCorrect [e9105] rfl e1485 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14933 (s : Reads G) : Core.Red G.1 G.2 e9897 e9899 :=
  baseFull (.red_app e9896 e9898 e9840 (h14932 s) ⟨by decide, by decide⟩)

private theorem h14936 (s : Reads G) : Core.Red G.1 G.2 e9899 e9900 :=
  baseFull (.red_beta e9121 e9482 e9840 e9900 (by exact plugCorrect [e9840] rfl e9482 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14937 (s : Reads G) : Core.Red G.1 G.2 e9897 e9900 :=
  baseFull (.red_trans e9897 e9899 e9900 (h14933 s) (h14936 s) ⟨by decide, by decide⟩)

private theorem h14938 (s : Reads G) : Core.Red G.1 G.2 e9841 e9900 :=
  baseFull (.red_trans e9841 e9897 e9900 (h14927 s) (h14937 s) ⟨by decide, by decide⟩)

private theorem h14943 (s : Reads G) : Core.Red G.1 G.2 e9895 e128 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e9841 e9900 e128 (.inr (h14938 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e9105,e128,e9840],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e9105,e128,e9840],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h14944 (s : Reads G) : Core.Red G.1 G.2 e9894 e128 :=
  baseFull (.red_trans e9894 e9895 e128 (h14923 s) (h14943 s) ⟨by decide, by decide⟩)

private theorem h14945 (s : Reads G) : Core.Red G.1 G.2 e9893 e128 :=
  baseFull (.red_trans e9893 e9894 e128 (h14920 s) (h14944 s) ⟨by decide, by decide⟩)

private theorem h14946 (s : Reads G) : Core.Red G.1 G.2 e9864 e128 :=
  baseFull (.red_trans e9864 e9893 e128 (h14919 s) (h14945 s) ⟨by decide, by decide⟩)

private theorem h14953 (s : Reads G) : Core.Red G.1 G.2 e9892 e9903 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e9723) (l := e9122) (r := e9163) (major := e9864) (.inr (h14946 s)) rfl rfl rfl rfl

private theorem h14957 (s : Reads G) : Core.Red G.1 G.2 e9901 e9905 :=
  baseFull (.red_beta e4642 e4740 e9723 e9905 (by exact plugCorrect [e9723] rfl e4740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14958 (s : Reads G) : Core.Red G.1 G.2 e9902 e9906 :=
  baseFull (.red_app e9901 e9905 e9122 (h14957 s) ⟨by decide, by decide⟩)

private theorem h14960 (s : Reads G) : Core.Red G.1 G.2 e9906 e9907 :=
  baseFull (.red_beta e9756 e9904 e9122 e9907 (by exact plugCorrect [e9122] rfl e9904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14961 (s : Reads G) : Core.Red G.1 G.2 e9902 e9907 :=
  baseFull (.red_trans e9902 e9906 e9907 (h14958 s) (h14960 s) ⟨by decide, by decide⟩)

private theorem h14962 (s : Reads G) : Core.Red G.1 G.2 e9903 e9908 :=
  baseFull (.red_app e9902 e9907 e9163 (h14961 s) ⟨by decide, by decide⟩)

private theorem h14964 (s : Reads G) : Core.Red G.1 G.2 e9908 e9122 :=
  baseFull (.red_beta e9757 e9122 e9163 e9122 (by exact plugCorrect [e9163] rfl e9122 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14965 (s : Reads G) : Core.Red G.1 G.2 e9903 e9122 :=
  baseFull (.red_trans e9903 e9908 e9122 (h14962 s) (h14964 s) ⟨by decide, by decide⟩)

private theorem h14966 (s : Reads G) : Core.Red G.1 G.2 e9892 e9122 :=
  baseFull (.red_trans e9892 e9903 e9122 (h14953 s) (h14965 s) ⟨by decide, by decide⟩)

private theorem h14967 (s : Reads G) : Core.Red G.1 G.2 e9891 e9122 :=
  baseFull (.red_trans e9891 e9892 e9122 (h14918 s) (h14966 s) ⟨by decide, by decide⟩)

private theorem h14968 (s : Reads G) : Core.Red G.1 G.2 e9882 e9122 :=
  baseFull (.red_trans e9882 e9891 e9122 (h14915 s) (h14967 s) ⟨by decide, by decide⟩)

private theorem h14969 (s : Reads G) : Core.Red G.1 G.2 e9883 e9909 :=
  baseFull (.red_app e9882 e9122 e9868 (h14968 s) ⟨by decide, by decide⟩)

private theorem h14971 (s : Reads G) : Core.Red G.1 G.2 e9909 e9102 :=
  baseFull (.red_beta e9121 e9102 e9868 e9102 (by exact plugCorrect [e9868] rfl e9102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14972 (s : Reads G) : Core.Red G.1 G.2 e9883 e9102 :=
  baseFull (.red_trans e9883 e9909 e9102 (h14969 s) (h14971 s) ⟨by decide, by decide⟩)

private theorem h14975 (s : Reads G) : Core.DefEq G.1 G.2 e9883 e9102 true :=
  baseFull (.defeq_red e9883 e9102 e9102 true true false (h14972 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9102 [] (Spine.spine_head e9102 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14976 (s : Reads G) : Core.DefEq G.1 G.2 e9879 e9102 true :=
  baseFull (.defeq_red e9879 e9883 e9102 true true true (h14897 s) (fun _ => h14975 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14977 (s : Reads G) : Core.DefEq G.1 G.2 e9862 e9102 true :=
  baseFull (.defeq_red e9862 e9879 e9102 true true true (h14893 s) (fun _ => h14976 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14978 (s : Reads G) : Core.DefEq G.1 G.2 e9844 e9102 true :=
  baseFull (.defeq_red e9844 e9862 e9102 true true true (h14857 s) (fun _ => h14977 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14981 (s : Reads G) : Core.DefEq G.1 G.2 e9859 e9537 true :=
  baseFull (.defeq_app e4581 e9844 e4581 e9102 true true (fun h => (h rfl).elim) (fun _ => h14978 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e9844]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e9102]) s.elim7 s.plain7) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14982 (s : Reads G) : Core.DefEq G.1 G.2 e9858 e9537 true :=
  baseFull (.defeq_red e9858 e9859 e9537 true true true (h14854 s) (fun _ => h14981 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14983 (s : Reads G) : Core.DefEq G.1 G.2 e9537 e9858 true :=
  baseFull (.defeq_symm e9537 e9858 true true (h14982 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14984 (s : Reads G) : Core.DefEq G.1 G.2 e9527 e9858 true :=
  baseFull (.defeq_red e9527 e9537 e9858 true true true (h14045 s) (fun _ => h14983 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14985 (s : Reads G) : Core.DefEq G.1 G.2 e9526 e9858 true :=
  baseFull (.defeq_red e9526 e9527 e9858 true true true (h14022 s) (fun _ => h14984 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14986 (s : Reads G) : Core.DefEq G.1 G.2 e9858 e9526 true :=
  baseFull (.defeq_symm e9858 e9526 true true (h14985 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14987 (s : Reads G) : Core.DefEq G.1 G.2 e9857 e9526 true :=
  baseFull (.defeq_red e9857 e9858 e9526 true true true (h14853 s) (fun _ => h14986 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14988 (s : Reads G) : Core.DefEq G.1 G.2 e9852 e9526 true :=
  baseFull (.defeq_red e9852 e9857 e9526 true true true (h14852 s) (fun _ => h14987 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14989 (s : Reads G) : Core.DefEq G.1 G.2 e9526 e9852 true :=
  baseFull (.defeq_symm e9526 e9852 true true (h14988 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14990 (s : Reads G) : Core.DefEq G.1 G.2 e9105 e9852 true :=
  baseFull (.defeq_red e9105 e9526 e9852 true true true (h14021 s) (fun _ => h14989 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h14995 (s : Reads G) : Core.DefEq G.1 G.2 e9121 e9853 true :=
  baseFull (.defeq_app e193 e9105 e193 e9852 true true (fun h => (h rfl).elim) (fun _ => h14990 s) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e9105]) s.elim28 s.plain28) (NatAddGo.shapeConst (IotaWitness.spine 155 [] [e9852]) s.elim28 s.plain28) ⟨by decide,by decide,.inr rfl⟩)

private theorem h14997 (s : Reads G) : Core.Check G.1 G.2 e9846 e9855 :=
  baseFull (.check_app e9845 e9840 e9856 e9853 e9855 e9121 e9855 (h14851 s) (.inl rfl) (h14832 s) (fun _ => h14995 s) (by exact plugCorrect [e9840] rfl e9855 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15011 (s : Reads G) : Core.Check G.1 G.2 e9183 e9912 :=
  baseFull (.check_lam e9121 e9182 e9846 e9855 e9911 e9 7 Level.zero (by decide) (by exact plugCorrect [e9840] rfl e9182 0 (by decide)) (h13847 s) (.inl rfl) (h14997 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15030 (s : Reads G) : Core.Red G.1 G.2 e9913 e9918 :=
  baseFull (.red_beta e9127 e9171 e9900 e9918 (by exact plugCorrect [e9900] rfl e9171 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15031 (s : Reads G) : Core.Red G.1 G.2 e9917 e9919 :=
  baseFull (.red_app e41 e4391 e9916 (h139 s) ⟨by decide, by decide⟩)

private theorem h15032 (s : Reads G) : Core.Red G.1 G.2 e9918 e9920 :=
  baseFull (.red_app e9917 e9919 e4522 (h15031 s) ⟨by decide, by decide⟩)

private theorem h15033 (s : Reads G) : Core.Red G.1 G.2 e9854 e9921 :=
  baseFull (.red_app e41 e4391 e9844 (h139 s) ⟨by decide, by decide⟩)

private theorem h15034 (s : Reads G) : Core.Red G.1 G.2 e9855 e9922 :=
  baseFull (.red_app e9854 e9921 e4522 (h15033 s) ⟨by decide, by decide⟩)

private theorem h15035 (s : Reads G) : Core.Red G.1 G.2 e9921 e9923 :=
  baseFull (.red_app e4391 e4396 e9844 (h150 s) ⟨by decide, by decide⟩)

private theorem h15036 (s : Reads G) : Core.Red G.1 G.2 e9922 e9924 :=
  baseFull (.red_app e9921 e9923 e4522 (h15035 s) ⟨by decide, by decide⟩)

private theorem h15037 (s : Reads G) : Core.Red G.1 G.2 e9919 e9925 :=
  baseFull (.red_app e4391 e4396 e9916 (h150 s) ⟨by decide, by decide⟩)

private theorem h15038 (s : Reads G) : Core.Red G.1 G.2 e9920 e9926 :=
  baseFull (.red_app e9919 e9925 e4522 (h15037 s) ⟨by decide, by decide⟩)

private theorem h15039 (s : Reads G) : Core.Red G.1 G.2 e9925 e9927 :=
  baseFull (.red_app e4396 e38 e9916 (h183 s) ⟨by decide, by decide⟩)

private theorem h15040 (s : Reads G) : Core.Red G.1 G.2 e9926 e9928 :=
  baseFull (.red_app e9925 e9927 e4522 (h15039 s) ⟨by decide, by decide⟩)

private theorem h15041 (s : Reads G) : Core.Red G.1 G.2 e9923 e9929 :=
  baseFull (.red_app e4396 e38 e9844 (h183 s) ⟨by decide, by decide⟩)

private theorem h15042 (s : Reads G) : Core.Red G.1 G.2 e9924 e9930 :=
  baseFull (.red_app e9923 e9929 e4522 (h15041 s) ⟨by decide, by decide⟩)

private theorem h15044 (s : Reads G) : Core.DefEq G.1 G.2 e9897 e9900 true :=
  baseFull (.defeq_red e9897 e9900 e9900 true true false (h14937 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 163 [] [e9105,e128,e9840]) s.elim30 s.plain30) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15045 (s : Reads G) : Core.DefEq G.1 G.2 e9841 e9900 true :=
  baseFull (.defeq_red e9841 e9897 e9900 true true true (h14927 s) (fun _ => h15044 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15053 (s : Reads G) : Core.DefEq G.1 G.2 e9842 e9914 true :=
  baseFull (.defeq_app e9106 e9841 e9106 e9900 true true (fun h => (h rfl).elim) (fun _ => h15045 s) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9105,e9841]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9105,e9900]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15058 (s : Reads G) : Core.DefEq G.1 G.2 e9843 e9915 true :=
  baseFull (.defeq_app e9842 e9163 e9914 e9163 true true (fun _ => h15053 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9105,e9841,e9163]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9105,e9900,e9163]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15063 (s : Reads G) : Core.DefEq G.1 G.2 e9844 e9916 true :=
  baseFull (.defeq_app e9843 e9122 e9915 e9122 true true (fun _ => h15058 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9105,e9841,e9163,e9122]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9105,e9900,e9163,e9122]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15068 (s : Reads G) : Core.DefEq G.1 G.2 e9929 e9927 true :=
  baseFull (.defeq_app e38 e9844 e38 e9916 true true (fun h => (h rfl).elim) (fun _ => h15063 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9844]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9916]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15073 (s : Reads G) : Core.DefEq G.1 G.2 e9930 e9928 true :=
  baseFull (.defeq_app e9929 e4522 e9927 e4522 true true (fun _ => h15068 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9844,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9916,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15074 (s : Reads G) : Core.DefEq G.1 G.2 e9924 e9928 true :=
  baseFull (.defeq_red e9924 e9930 e9928 true true true (h15042 s) (fun _ => h15073 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15075 (s : Reads G) : Core.DefEq G.1 G.2 e9928 e9924 true :=
  baseFull (.defeq_symm e9928 e9924 true true (h15074 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15076 (s : Reads G) : Core.DefEq G.1 G.2 e9926 e9924 true :=
  baseFull (.defeq_red e9926 e9928 e9924 true true true (h15040 s) (fun _ => h15075 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15077 (s : Reads G) : Core.DefEq G.1 G.2 e9920 e9924 true :=
  baseFull (.defeq_red e9920 e9926 e9924 true true true (h15038 s) (fun _ => h15076 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15078 (s : Reads G) : Core.DefEq G.1 G.2 e9924 e9920 true :=
  baseFull (.defeq_symm e9924 e9920 true true (h15077 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15079 (s : Reads G) : Core.DefEq G.1 G.2 e9922 e9920 true :=
  baseFull (.defeq_red e9922 e9924 e9920 true true true (h15036 s) (fun _ => h15078 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15080 (s : Reads G) : Core.DefEq G.1 G.2 e9855 e9920 true :=
  baseFull (.defeq_red e9855 e9922 e9920 true true true (h15034 s) (fun _ => h15079 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15081 (s : Reads G) : Core.DefEq G.1 G.2 e9920 e9855 true :=
  baseFull (.defeq_symm e9920 e9855 true true (h15080 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15082 (s : Reads G) : Core.DefEq G.1 G.2 e9918 e9855 true :=
  baseFull (.defeq_red e9918 e9920 e9855 true true true (h15032 s) (fun _ => h15081 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15083 (s : Reads G) : Core.DefEq G.1 G.2 e9913 e9855 true :=
  baseFull (.defeq_red e9913 e9918 e9855 true true true (h15030 s) (fun _ => h15082 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15084 (s : Reads G) : Core.DefEq G.1 G.2 e9855 e9913 true :=
  baseFull (.defeq_symm e9855 e9913 true true (h15083 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15085 (s : Reads G) : Core.DefEq G.1 G.2 e9912 e9498 true :=
  baseFull (.defeq_pi e9121 e9121 e9911 e9497 e9855 e9913 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9840] rfl e9911 0 (by decide)) (by exact plugCorrect [e9840] rfl e9497 0 (by decide)) (fun _ => h15084 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h15087 (s : Reads G) : Core.Check G.1 G.2 e9184 e9503 :=
  baseFull (.check_app e9178 e9183 e9504 e9498 e9503 e9912 e9503 (h14803 s) (.inl rfl) (h15011 s) (fun _ => h15085 s) (by exact plugCorrect [e9183] rfl e9503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15099 (s : Reads G) : Core.Red G.1 G.2 e9503 e9167 :=
  baseFull (.red_beta e9127 e9171 e9107 e9167 (by exact plugCorrect [e9107] rfl e9171 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15103 (s : Reads G) : Core.DefEq G.1 G.2 e9503 e9167 true :=
  baseFull (.defeq_red e9503 e9167 e9167 true true false (h15099 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e9165,e4522]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15106 (s : Reads G) : Core.Check G.1 G.2 e9185 e9503 :=
  baseFull (.check_let e9167 e9184 e5 e9184 e9503 e9 e9503 Level.zero (by exact plugCorrect [e9184] rfl e5 0 (by decide)) (h13855 s) (.inl rfl) (h15087 s) (fun _ => relax (h15103 s) (by decide) (by decide)) (h15087 s) ⟨by decide, by decide⟩)

private theorem h15126 (s : Reads G) : Core.Check G.1 G.2 e9159 e9932 :=
  baseFull (.check_lam e9104 e9158 e9185 e9503 e9931 e9 6 Level.zero (by decide) (by exact plugCorrect [e9160] rfl e9158 0 (by decide)) (h13177 s) (.inl rfl) (h15106 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15178 (s : Reads G) : Core.Check G.1 G.2 e9101 e9935 :=
  baseFull (.check_lam e1 e9100 e9159 e9932 e9934 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9102] rfl e9100 0 (by decide)) (h1 s) (.inl rfl) (h15126 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15180 (s : Reads G) : Core.Check G.1 G.2 e9092 e9936 :=
  baseFull (.check_lam e8988 e9091 e9101 e9935 e9935 e9 4 Level.zero (by decide) (by exact plugCorrect [e9093] rfl e9091 0 (by decide)) (h12798 s) (.inl rfl) (h15178 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15233 (s : Reads G) : Core.Check G.1 G.2 e8977 e9941 :=
  baseFull (.check_lam e1 e8976 e9092 e9936 e9940 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6792] rfl e8976 0 (by decide)) (h1 s) (.inl rfl) (h15180 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h15243 (s : Reads G) : Core.Red G.1 G.2 e9942 e8988 :=
  baseFull (.red_beta e1 e8923 e6792 e8988 (by exact plugCorrect [e6792] rfl e8923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15246 (s : Reads G) : Core.DefEq G.1 G.2 e9942 e8988 true :=
  baseFull (.defeq_red e9942 e8988 e8988 true true false (h15243 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8988 [] (Spine.spine_head e8988 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15247 (s : Reads G) : Core.DefEq G.1 G.2 e8988 e9942 true :=
  baseFull (.defeq_symm e8988 e9942 true true (h15246 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h15266 (s : Reads G) : Core.Red G.1 G.2 e9943 e9951 :=
  baseFull (.red_beta e1 e8923 e6932 e9951 (by exact plugCorrect [e6932] rfl e8923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15359 (s : Reads G) : Core.Red G.1 G.2 e9995 e10000 :=
  baseFull (.red_beta e9959 e9993 e9980 e10000 (by exact plugCorrect [e9980] rfl e9993 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15360 (s : Reads G) : Core.Red G.1 G.2 e9999 e10001 :=
  baseFull (.red_app e41 e4391 e9998 (h139 s) ⟨by decide, by decide⟩)

private theorem h15361 (s : Reads G) : Core.Red G.1 G.2 e10000 e10002 :=
  baseFull (.red_app e9999 e10001 e4522 (h15360 s) ⟨by decide, by decide⟩)

private theorem h15362 (s : Reads G) : Core.Red G.1 G.2 e9985 e10003 :=
  baseFull (.red_app e41 e4391 e9984 (h139 s) ⟨by decide, by decide⟩)

private theorem h15363 (s : Reads G) : Core.Red G.1 G.2 e9986 e10004 :=
  baseFull (.red_app e9985 e10003 e4522 (h15362 s) ⟨by decide, by decide⟩)

private theorem h15364 (s : Reads G) : Core.Red G.1 G.2 e10003 e10005 :=
  baseFull (.red_app e4391 e4396 e9984 (h150 s) ⟨by decide, by decide⟩)

private theorem h15365 (s : Reads G) : Core.Red G.1 G.2 e10004 e10006 :=
  baseFull (.red_app e10003 e10005 e4522 (h15364 s) ⟨by decide, by decide⟩)

private theorem h15366 (s : Reads G) : Core.Red G.1 G.2 e10001 e10007 :=
  baseFull (.red_app e4391 e4396 e9998 (h150 s) ⟨by decide, by decide⟩)

private theorem h15367 (s : Reads G) : Core.Red G.1 G.2 e10002 e10008 :=
  baseFull (.red_app e10001 e10007 e4522 (h15366 s) ⟨by decide, by decide⟩)

private theorem h15368 (s : Reads G) : Core.Red G.1 G.2 e10007 e10009 :=
  baseFull (.red_app e4396 e38 e9998 (h183 s) ⟨by decide, by decide⟩)

private theorem h15369 (s : Reads G) : Core.Red G.1 G.2 e10008 e10010 :=
  baseFull (.red_app e10007 e10009 e4522 (h15368 s) ⟨by decide, by decide⟩)

private theorem h15370 (s : Reads G) : Core.Red G.1 G.2 e10005 e10011 :=
  baseFull (.red_app e4396 e38 e9984 (h183 s) ⟨by decide, by decide⟩)

private theorem h15371 (s : Reads G) : Core.Red G.1 G.2 e10006 e10012 :=
  baseFull (.red_app e10005 e10011 e4522 (h15370 s) ⟨by decide, by decide⟩)

private theorem h15372 (s : Reads G) : Core.Red G.1 G.2 e9945 e10013 :=
  baseFull (.red_app e8794 e9636 e6932 (h14311 s) ⟨by decide, by decide⟩)

private theorem h15373 (s : Reads G) : Core.Red G.1 G.2 e9953 e10014 :=
  baseFull (.red_app e9945 e10013 e6135 (h15372 s) ⟨by decide, by decide⟩)

private theorem h15374 (s : Reads G) : Core.Red G.1 G.2 e9984 e10015 :=
  baseFull (.red_app e9953 e10014 e9983 (h15373 s) ⟨by decide, by decide⟩)

private theorem h15375 (s : Reads G) : Core.Red G.1 G.2 e10013 e10016 :=
  baseFull (.red_app e9636 e9656 e6932 (h14338 s) ⟨by decide, by decide⟩)

private theorem h15384 (s : Reads G) : Core.Red G.1 G.2 e10016 e10022 :=
  baseFull (.red_beta e1 e9655 e6932 e10022 (by exact plugCorrect [e6932] rfl e9655 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15385 (s : Reads G) : Core.Red G.1 G.2 e10013 e10022 :=
  baseFull (.red_trans e10013 e10016 e10022 (h15375 s) (h15384 s) ⟨by decide, by decide⟩)

private theorem h15386 (s : Reads G) : Core.Red G.1 G.2 e10014 e10023 :=
  baseFull (.red_app e10013 e10022 e6135 (h15385 s) ⟨by decide, by decide⟩)

private theorem h15391 (s : Reads G) : Core.Red G.1 G.2 e10023 e10026 :=
  baseFull (.red_beta e1 e10021 e6135 e10026 (by exact plugCorrect [e6135] rfl e10021 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15392 (s : Reads G) : Core.Red G.1 G.2 e10014 e10026 :=
  baseFull (.red_trans e10014 e10023 e10026 (h15386 s) (h15391 s) ⟨by decide, by decide⟩)

private theorem h15393 (s : Reads G) : Core.Red G.1 G.2 e10015 e10027 :=
  baseFull (.red_app e10014 e10026 e9983 (h15392 s) ⟨by decide, by decide⟩)

private theorem h15396 (s : Reads G) : Core.Red G.1 G.2 e10027 e10028 :=
  baseFull (.red_beta e9952 e10025 e9983 e10028 (by exact plugCorrect [e9983] rfl e10025 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15397 (s : Reads G) : Core.Red G.1 G.2 e10015 e10028 :=
  baseFull (.red_trans e10015 e10027 e10028 (h15393 s) (h15396 s) ⟨by decide, by decide⟩)

private theorem h15398 (s : Reads G) : Core.Red G.1 G.2 e10017 e10029 :=
  baseFull (.red_app e1494 e9670 e6932 (h14362 s) ⟨by decide, by decide⟩)

private theorem h15399 (s : Reads G) : Core.Red G.1 G.2 e10018 e10030 :=
  baseFull (.red_app e10017 e10029 e9650 (h15398 s) ⟨by decide, by decide⟩)

private theorem h15400 (s : Reads G) : Core.Red G.1 G.2 e10024 e10031 :=
  baseFull (.red_app e10018 e10030 e6135 (h15399 s) ⟨by decide, by decide⟩)

private theorem h15401 (s : Reads G) : Core.Red G.1 G.2 e10028 e10032 :=
  baseFull (.red_app e10024 e10031 e9983 (h15400 s) ⟨by decide, by decide⟩)

private theorem h15402 (s : Reads G) : Core.Red G.1 G.2 e10029 e10033 :=
  baseFull (.red_app e9670 e9683 e6932 (h14388 s) ⟨by decide, by decide⟩)

private theorem h15409 (s : Reads G) : Core.Red G.1 G.2 e10033 e10037 :=
  baseFull (.red_beta e1 e9682 e6932 e10037 (by exact plugCorrect [e6932] rfl e9682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15410 (s : Reads G) : Core.Red G.1 G.2 e10029 e10037 :=
  baseFull (.red_trans e10029 e10033 e10037 (h15402 s) (h15409 s) ⟨by decide, by decide⟩)

private theorem h15411 (s : Reads G) : Core.Red G.1 G.2 e10030 e10038 :=
  baseFull (.red_app e10029 e10037 e9650 (h15410 s) ⟨by decide, by decide⟩)

private theorem h15415 (s : Reads G) : Core.Red G.1 G.2 e10038 e10040 :=
  baseFull (.red_beta e9677 e10036 e9650 e10040 (by exact plugCorrect [e9650] rfl e10036 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15416 (s : Reads G) : Core.Red G.1 G.2 e10030 e10040 :=
  baseFull (.red_trans e10030 e10038 e10040 (h15411 s) (h15415 s) ⟨by decide, by decide⟩)

private theorem h15417 (s : Reads G) : Core.Red G.1 G.2 e10031 e10041 :=
  baseFull (.red_app e10030 e10040 e6135 (h15416 s) ⟨by decide, by decide⟩)

private theorem h15418 (s : Reads G) : Core.Red G.1 G.2 e10032 e10042 :=
  baseFull (.red_app e10031 e10041 e9983 (h15417 s) ⟨by decide, by decide⟩)

private theorem h15419 (s : Reads G) : Core.Red G.1 G.2 e10034 e10043 :=
  baseFull (.red_app e9678 e9796 e6932 (h14663 s) ⟨by decide, by decide⟩)

private theorem h15420 (s : Reads G) : Core.Red G.1 G.2 e10039 e10044 :=
  baseFull (.red_app e10034 e10043 e9650 (h15419 s) ⟨by decide, by decide⟩)

private theorem h15421 (s : Reads G) : Core.Red G.1 G.2 e10043 e10045 :=
  baseFull (.red_app e9796 e9822 e6932 (h14713 s) ⟨by decide, by decide⟩)

private theorem h15425 (s : Reads G) : Core.Red G.1 G.2 e10045 e10047 :=
  baseFull (.red_beta e1 e9821 e6932 e10047 (by exact plugCorrect [e6932] rfl e9821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15426 (s : Reads G) : Core.Red G.1 G.2 e10043 e10047 :=
  baseFull (.red_trans e10043 e10045 e10047 (h15421 s) (h15425 s) ⟨by decide, by decide⟩)

private theorem h15427 (s : Reads G) : Core.Red G.1 G.2 e10044 e10048 :=
  baseFull (.red_app e10043 e10047 e9650 (h15426 s) ⟨by decide, by decide⟩)

private theorem h15430 (s : Reads G) : Core.Red G.1 G.2 e10048 e10049 :=
  baseFull (.red_beta e9677 e10046 e9650 e10049 (by exact plugCorrect [e9650] rfl e10046 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15441 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6932 false :=
  baseFull (.stuck_succ 2 e6792 e6792 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h14748 s))

private theorem h15442 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6932 e6792 :=
  baseFull (.nat_safe_stuck e32 e6792 (h15441 s) ⟨by decide, by decide⟩)

private theorem h15443 (s : Reads G) : Core.Red G.1 G.2 e10049 e10053 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e9802) (z := e9830) (s := e9837) (mj := e6932) (ts := []) (x := e6792) (safe := e6792) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h15442 s)

private theorem h15471 (s : Reads G) : Core.Red G.1 G.2 e10050 e10065 :=
  baseFull (.red_beta e2359 e7918 e9802 e10065 (by exact plugCorrect [e9802] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15472 (s : Reads G) : Core.Red G.1 G.2 e10051 e10066 :=
  baseFull (.red_app e10050 e10065 e9830 (h15471 s) ⟨by decide, by decide⟩)

private theorem h15487 (s : Reads G) : Core.Red G.1 G.2 e10066 e10071 :=
  baseFull (.red_beta e10054 e10064 e9830 e10071 (by exact plugCorrect [e9830] rfl e10064 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15488 (s : Reads G) : Core.Red G.1 G.2 e10051 e10071 :=
  baseFull (.red_trans e10051 e10066 e10071 (h15472 s) (h15487 s) ⟨by decide, by decide⟩)

private theorem h15489 (s : Reads G) : Core.Red G.1 G.2 e10052 e10072 :=
  baseFull (.red_app e10051 e10071 e9837 (h15488 s) ⟨by decide, by decide⟩)

private theorem h15500 (s : Reads G) : Core.Red G.1 G.2 e10072 e10076 :=
  baseFull (.red_beta e10058 e10070 e9837 e10076 (by exact plugCorrect [e9837] rfl e10070 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15501 (s : Reads G) : Core.Red G.1 G.2 e10052 e10076 :=
  baseFull (.red_trans e10052 e10072 e10076 (h15489 s) (h15500 s) ⟨by decide, by decide⟩)

private theorem h15502 (s : Reads G) : Core.Red G.1 G.2 e10053 e10077 :=
  baseFull (.red_app e10052 e10076 e6792 (h15501 s) ⟨by decide, by decide⟩)

private theorem h15508 (s : Reads G) : Core.Red G.1 G.2 e10077 e10079 :=
  baseFull (.red_beta e1 e10075 e6792 e10079 (by exact plugCorrect [e6792] rfl e10075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15533 (s : Reads G) : Core.Red G.1 G.2 e10078 e10091 :=
  baseFull (.red_beta e1 e9836 e6792 e10091 (by exact plugCorrect [e6792] rfl e9836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15534 (s : Reads G) : Core.Red G.1 G.2 e10079 e10092 :=
  baseFull (.red_app e10078 e10091 e9839 (h15533 s) ⟨by decide, by decide⟩)

private theorem h15542 (s : Reads G) : Core.Red G.1 G.2 e10092 e10095 :=
  baseFull (.red_beta e10083 e10090 e9839 e10095 (by exact plugCorrect [e9839] rfl e10090 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15543 (s : Reads G) : Core.Red G.1 G.2 e10079 e10095 :=
  baseFull (.red_trans e10079 e10092 e10095 (h15534 s) (h15542 s) ⟨by decide, by decide⟩)

private theorem h15544 (s : Reads G) : Core.Red G.1 G.2 e10077 e10095 :=
  baseFull (.red_trans e10077 e10079 e10095 (h15508 s) (h15543 s) ⟨by decide, by decide⟩)

private theorem h15545 (s : Reads G) : Core.Red G.1 G.2 e10053 e10095 :=
  baseFull (.red_trans e10053 e10077 e10095 (h15502 s) (h15544 s) ⟨by decide, by decide⟩)

private theorem h15546 (s : Reads G) : Core.Red G.1 G.2 e10049 e10095 :=
  baseFull (.red_trans e10049 e10053 e10095 (h15443 s) (h15545 s) ⟨by decide, by decide⟩)

private theorem h15547 (s : Reads G) : Core.Red G.1 G.2 e10048 e10095 :=
  baseFull (.red_trans e10048 e10049 e10095 (h15430 s) (h15546 s) ⟨by decide, by decide⟩)

private theorem h15548 (s : Reads G) : Core.Red G.1 G.2 e10044 e10095 :=
  baseFull (.red_trans e10044 e10048 e10095 (h15427 s) (h15547 s) ⟨by decide, by decide⟩)

private theorem h15549 (s : Reads G) : Core.Red G.1 G.2 e10039 e10095 :=
  baseFull (.red_trans e10039 e10044 e10095 (h15420 s) (h15548 s) ⟨by decide, by decide⟩)

private theorem h15556 (s : Reads G) : Core.Red G.1 G.2 e10040 e10093 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e10039 e10095 e10093 (.inr (h15549 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e10084,e10083,e10093,e9839],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10084,e10083,e10093,e9839],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h15557 (s : Reads G) : Core.Red G.1 G.2 e10041 e10096 :=
  baseFull (.red_app e10040 e10093 e6135 (h15556 s) ⟨by decide, by decide⟩)

private theorem h15558 (s : Reads G) : Core.Red G.1 G.2 e10042 e10097 :=
  baseFull (.red_app e10041 e10096 e9983 (h15557 s) ⟨by decide, by decide⟩)

private theorem h15560 (s : Reads G) : Core.Red G.1 G.2 e1879 e1878 :=
  baseFull (.red_delta 134 0 0 [] e1878 e1504 e1878 rfl s.plain94 s.elim94 s.v94 s.c94 (by lv) ⟨by decide, by decide⟩)

private theorem h15561 (s : Reads G) : Core.Red G.1 G.2 e9640 e10098 :=
  baseFull (.red_app e1879 e1878 e4522 (h15560 s) ⟨by decide, by decide⟩)

private theorem h15562 (s : Reads G) : Core.Red G.1 G.2 e9650 e10099 :=
  baseFull (.red_app e9640 e10098 e8793 (h15561 s) ⟨by decide, by decide⟩)

private theorem h15563 (s : Reads G) : Core.Red G.1 G.2 e10087 e10100 :=
  baseFull (.red_app e9650 e10099 e6932 (h15562 s) ⟨by decide, by decide⟩)

private theorem h15564 (s : Reads G) : Core.Red G.1 G.2 e10093 e10101 :=
  baseFull (.red_app e10087 e10100 e9839 (h15563 s) ⟨by decide, by decide⟩)

private theorem h15565 (s : Reads G) : Core.Red G.1 G.2 e10096 e10102 :=
  baseFull (.red_app e10093 e10101 e6135 (h15564 s) ⟨by decide, by decide⟩)

private theorem h15566 (s : Reads G) : Core.Red G.1 G.2 e10097 e10103 :=
  baseFull (.red_app e10096 e10102 e9983 (h15565 s) ⟨by decide, by decide⟩)

private theorem h15615 (s : Reads G) : Core.Red G.1 G.2 e10098 e10129 :=
  baseFull (.red_beta e1 e1877 e4522 e10129 (by exact plugCorrect [e4522] rfl e1877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15616 (s : Reads G) : Core.Red G.1 G.2 e10099 e10130 :=
  baseFull (.red_app e10098 e10129 e8793 (h15615 s) ⟨by decide, by decide⟩)

private theorem h15648 (s : Reads G) : Core.Red G.1 G.2 e10130 e10146 :=
  baseFull (.red_beta e8782 e10128 e8793 e10146 (by exact plugCorrect [e8793] rfl e10128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15649 (s : Reads G) : Core.Red G.1 G.2 e10099 e10146 :=
  baseFull (.red_trans e10099 e10130 e10146 (h15616 s) (h15648 s) ⟨by decide, by decide⟩)

private theorem h15650 (s : Reads G) : Core.Red G.1 G.2 e10100 e10147 :=
  baseFull (.red_app e10099 e10146 e6932 (h15649 s) ⟨by decide, by decide⟩)

private theorem h15668 (s : Reads G) : Core.Red G.1 G.2 e10147 e10155 :=
  baseFull (.red_beta e1 e10145 e6932 e10155 (by exact plugCorrect [e6932] rfl e10145 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15669 (s : Reads G) : Core.Red G.1 G.2 e10100 e10155 :=
  baseFull (.red_trans e10100 e10147 e10155 (h15650 s) (h15668 s) ⟨by decide, by decide⟩)

private theorem h15670 (s : Reads G) : Core.Red G.1 G.2 e10101 e10156 :=
  baseFull (.red_app e10100 e10155 e9839 (h15669 s) ⟨by decide, by decide⟩)

private theorem h15678 (s : Reads G) : Core.Red G.1 G.2 e10156 e10159 :=
  baseFull (.red_beta e10148 e10154 e9839 e10159 (by exact plugCorrect [e9839] rfl e10154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15679 (s : Reads G) : Core.Red G.1 G.2 e10101 e10159 :=
  baseFull (.red_trans e10101 e10156 e10159 (h15670 s) (h15678 s) ⟨by decide, by decide⟩)

private theorem h15680 (s : Reads G) : Core.Red G.1 G.2 e10102 e10160 :=
  baseFull (.red_app e10101 e10159 e6135 (h15679 s) ⟨by decide, by decide⟩)

private theorem h15735 (s : Reads G) : Core.Red G.1 G.2 e10160 e10183 :=
  baseFull (.red_beta e1 e10158 e6135 e10183 (by exact plugCorrect [e6135] rfl e10158 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15736 (s : Reads G) : Core.Red G.1 G.2 e10102 e10183 :=
  baseFull (.red_trans e10102 e10160 e10183 (h15680 s) (h15735 s) ⟨by decide, by decide⟩)

private theorem h15737 (s : Reads G) : Core.Red G.1 G.2 e10103 e10184 :=
  baseFull (.red_app e10102 e10183 e9983 (h15736 s) ⟨by decide, by decide⟩)

private theorem h15744 (s : Reads G) : Core.Red G.1 G.2 e10184 e10187 :=
  baseFull (.red_beta e9952 e10182 e9983 e10187 (by exact plugCorrect [e9983] rfl e10182 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15745 (s : Reads G) : Core.Red G.1 G.2 e10103 e10187 :=
  baseFull (.red_trans e10103 e10184 e10187 (h15737 s) (h15744 s) ⟨by decide, by decide⟩)

private theorem h15770 (s : Reads G) : Core.Red G.1 G.2 e1664 e10203 :=
  baseFull (.red_delta 184 1 0 [(Level.succ Level.zero)] e1663 e1516 e10203 rfl s.plain95 s.elim95 s.v95 s.c95 (by lv) ⟨by decide, by decide⟩)

private theorem h15771 (s : Reads G) : Core.Red G.1 G.2 e10161 e10204 :=
  baseFull (.red_app e1664 e10203 e6135 (h15770 s) ⟨by decide, by decide⟩)

private theorem h15772 (s : Reads G) : Core.Red G.1 G.2 e10165 e10205 :=
  baseFull (.red_app e10161 e10204 e10164 (h15771 s) ⟨by decide, by decide⟩)

private theorem h15773 (s : Reads G) : Core.Red G.1 G.2 e10166 e10206 :=
  baseFull (.red_app e10165 e10205 e6932 (h15772 s) ⟨by decide, by decide⟩)

private theorem h15774 (s : Reads G) : Core.Red G.1 G.2 e10185 e10207 :=
  baseFull (.red_app e10166 e10206 e9983 (h15773 s) ⟨by decide, by decide⟩)

private theorem h15775 (s : Reads G) : Core.Red G.1 G.2 e10186 e10208 :=
  baseFull (.red_app e10185 e10207 e10180 (h15774 s) ⟨by decide, by decide⟩)

private theorem h15776 (s : Reads G) : Core.Red G.1 G.2 e10187 e10209 :=
  baseFull (.red_app e10186 e10208 e9839 (h15775 s) ⟨by decide, by decide⟩)

private theorem h15910 (s : Reads G) : Core.Red G.1 G.2 e10204 e10274 :=
  baseFull (.red_beta e1 e10202 e6135 e10274 (by exact plugCorrect [e6135] rfl e10202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15911 (s : Reads G) : Core.Red G.1 G.2 e10205 e10275 :=
  baseFull (.red_app e10204 e10274 e10164 (h15910 s) ⟨by decide, by decide⟩)

private theorem h15954 (s : Reads G) : Core.Red G.1 G.2 e10275 e10296 :=
  baseFull (.red_beta e10211 e10273 e10164 e10296 (by exact plugCorrect [e10164] rfl e10273 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15955 (s : Reads G) : Core.Red G.1 G.2 e10205 e10296 :=
  baseFull (.red_trans e10205 e10275 e10296 (h15911 s) (h15954 s) ⟨by decide, by decide⟩)

private theorem h15956 (s : Reads G) : Core.Red G.1 G.2 e10206 e10297 :=
  baseFull (.red_app e10205 e10296 e6932 (h15955 s) ⟨by decide, by decide⟩)

private theorem h15969 (s : Reads G) : Core.Red G.1 G.2 e10297 e10303 :=
  baseFull (.red_beta e1 e10295 e6932 e10303 (by exact plugCorrect [e6932] rfl e10295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15970 (s : Reads G) : Core.Red G.1 G.2 e10206 e10303 :=
  baseFull (.red_trans e10206 e10297 e10303 (h15956 s) (h15969 s) ⟨by decide, by decide⟩)

private theorem h15971 (s : Reads G) : Core.Red G.1 G.2 e10207 e10304 :=
  baseFull (.red_app e10206 e10303 e9983 (h15970 s) ⟨by decide, by decide⟩)

private theorem h15977 (s : Reads G) : Core.Red G.1 G.2 e10304 e10306 :=
  baseFull (.red_beta e9952 e10302 e9983 e10306 (by exact plugCorrect [e9983] rfl e10302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15978 (s : Reads G) : Core.Red G.1 G.2 e10207 e10306 :=
  baseFull (.red_trans e10207 e10304 e10306 (h15971 s) (h15977 s) ⟨by decide, by decide⟩)

private theorem h15979 (s : Reads G) : Core.Red G.1 G.2 e10208 e10307 :=
  baseFull (.red_app e10207 e10306 e10180 (h15978 s) ⟨by decide, by decide⟩)

private theorem h15994 (s : Reads G) : Core.Red G.1 G.2 e10307 e10313 :=
  baseFull (.red_beta e10279 e10305 e10180 e10313 (by exact plugCorrect [e10180] rfl e10305 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15995 (s : Reads G) : Core.Red G.1 G.2 e10208 e10313 :=
  baseFull (.red_trans e10208 e10307 e10313 (h15979 s) (h15994 s) ⟨by decide, by decide⟩)

private theorem h15996 (s : Reads G) : Core.Red G.1 G.2 e10209 e10314 :=
  baseFull (.red_app e10208 e10313 e9839 (h15995 s) ⟨by decide, by decide⟩)

private theorem h15997 (s : Reads G) : Core.Red G.1 G.2 e10284 e10315 :=
  baseFull (.red_app e7988 e8059 e10283 (h10384 s) ⟨by decide, by decide⟩)

private theorem h15998 (s : Reads G) : Core.Red G.1 G.2 e10298 e10316 :=
  baseFull (.red_app e10284 e10315 e6932 (h15997 s) ⟨by decide, by decide⟩)

private theorem h15999 (s : Reads G) : Core.Red G.1 G.2 e10299 e10317 :=
  baseFull (.red_app e10298 e10316 e10290 (h15998 s) ⟨by decide, by decide⟩)

private theorem h16000 (s : Reads G) : Core.Red G.1 G.2 e10312 e10318 :=
  baseFull (.red_app e10299 e10317 e10311 (h15999 s) ⟨by decide, by decide⟩)

private theorem h16001 (s : Reads G) : Core.Red G.1 G.2 e10313 e10319 :=
  baseFull (.red_app e10312 e10318 e9983 (h16000 s) ⟨by decide, by decide⟩)

private theorem h16002 (s : Reads G) : Core.Red G.1 G.2 e10314 e10320 :=
  baseFull (.red_app e10313 e10319 e9839 (h16001 s) ⟨by decide, by decide⟩)

private theorem h16030 (s : Reads G) : Core.Red G.1 G.2 e10315 e10333 :=
  baseFull (.red_beta e2359 e8058 e10283 e10333 (by exact plugCorrect [e10283] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16031 (s : Reads G) : Core.Red G.1 G.2 e10316 e10334 :=
  baseFull (.red_app e10315 e10333 e6932 (h16030 s) ⟨by decide, by decide⟩)

private theorem h16038 (s : Reads G) : Core.Red G.1 G.2 e10334 e10337 :=
  baseFull (.red_beta e1 e10332 e6932 e10337 (by exact plugCorrect [e6932] rfl e10332 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16039 (s : Reads G) : Core.Red G.1 G.2 e10316 e10337 :=
  baseFull (.red_trans e10316 e10334 e10337 (h16031 s) (h16038 s) ⟨by decide, by decide⟩)

private theorem h16040 (s : Reads G) : Core.Red G.1 G.2 e10317 e10338 :=
  baseFull (.red_app e10316 e10337 e10290 (h16039 s) ⟨by decide, by decide⟩)

private theorem h16051 (s : Reads G) : Core.Red G.1 G.2 e10338 e10342 :=
  baseFull (.red_beta e10321 e10336 e10290 e10342 (by exact plugCorrect [e10290] rfl e10336 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16052 (s : Reads G) : Core.Red G.1 G.2 e10317 e10342 :=
  baseFull (.red_trans e10317 e10338 e10342 (h16040 s) (h16051 s) ⟨by decide, by decide⟩)

private theorem h16053 (s : Reads G) : Core.Red G.1 G.2 e10318 e10343 :=
  baseFull (.red_app e10317 e10342 e10311 (h16052 s) ⟨by decide, by decide⟩)

private theorem h16066 (s : Reads G) : Core.Red G.1 G.2 e10343 e10348 :=
  baseFull (.red_beta e10323 e10341 e10311 e10348 (by exact plugCorrect [e10311] rfl e10341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16079 (s : Reads G) : Core.Red G.1 G.2 e10348 e10352 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e10283) (z := e10290) (s := e10346) (mj := e6932) (ts := []) (x := e6792) (safe := e6792) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h15442 s)

private theorem h16100 (s : Reads G) : Core.Red G.1 G.2 e10349 e10362 :=
  baseFull (.red_beta e2359 e7918 e10283 e10362 (by exact plugCorrect [e10283] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16101 (s : Reads G) : Core.Red G.1 G.2 e10350 e10363 :=
  baseFull (.red_app e10349 e10362 e10290 (h16100 s) ⟨by decide, by decide⟩)

private theorem h16115 (s : Reads G) : Core.Red G.1 G.2 e10363 e10368 :=
  baseFull (.red_beta e10321 e10361 e10290 e10368 (by exact plugCorrect [e10290] rfl e10361 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16116 (s : Reads G) : Core.Red G.1 G.2 e10350 e10368 :=
  baseFull (.red_trans e10350 e10363 e10368 (h16101 s) (h16115 s) ⟨by decide, by decide⟩)

private theorem h16117 (s : Reads G) : Core.Red G.1 G.2 e10351 e10369 :=
  baseFull (.red_app e10350 e10368 e10346 (h16116 s) ⟨by decide, by decide⟩)

private theorem h16128 (s : Reads G) : Core.Red G.1 G.2 e10369 e10373 :=
  baseFull (.red_beta e10355 e10367 e10346 e10373 (by exact plugCorrect [e10346] rfl e10367 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16129 (s : Reads G) : Core.Red G.1 G.2 e10351 e10373 :=
  baseFull (.red_trans e10351 e10369 e10373 (h16117 s) (h16128 s) ⟨by decide, by decide⟩)

private theorem h16130 (s : Reads G) : Core.Red G.1 G.2 e10352 e10374 :=
  baseFull (.red_app e10351 e10373 e6792 (h16129 s) ⟨by decide, by decide⟩)

private theorem h16136 (s : Reads G) : Core.Red G.1 G.2 e10374 e10377 :=
  baseFull (.red_beta e1 e10372 e6792 e10377 (by exact plugCorrect [e6792] rfl e10372 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16142 (s : Reads G) : Core.Red G.1 G.2 e10375 e10380 :=
  baseFull (.red_beta e1 e10345 e6792 e10380 (by exact plugCorrect [e6792] rfl e10345 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16143 (s : Reads G) : Core.Red G.1 G.2 e10377 e10381 :=
  baseFull (.red_app e10375 e10380 e10376 (h16142 s) ⟨by decide, by decide⟩)

private theorem h16145 (s : Reads G) : Core.Red G.1 G.2 e10381 e10379 :=
  baseFull (.red_beta e10378 e10379 e10376 e10379 (by exact plugCorrect [e10376] rfl e10379 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16152 (s : Reads G) : Core.Red G.1 G.2 e10379 e10384 :=
  baseFull (.red_beta e1 e10310 e6792 e10384 (by exact plugCorrect [e6792] rfl e10310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16153 (s : Reads G) : Core.Red G.1 G.2 e10381 e10384 :=
  baseFull (.red_trans e10381 e10379 e10384 (h16145 s) (h16152 s) ⟨by decide, by decide⟩)

private theorem h16154 (s : Reads G) : Core.Red G.1 G.2 e10377 e10384 :=
  baseFull (.red_trans e10377 e10381 e10384 (h16143 s) (h16153 s) ⟨by decide, by decide⟩)

private theorem h16155 (s : Reads G) : Core.Red G.1 G.2 e10374 e10384 :=
  baseFull (.red_trans e10374 e10377 e10384 (h16136 s) (h16154 s) ⟨by decide, by decide⟩)

private theorem h16156 (s : Reads G) : Core.Red G.1 G.2 e10352 e10384 :=
  baseFull (.red_trans e10352 e10374 e10384 (h16130 s) (h16155 s) ⟨by decide, by decide⟩)

private theorem h16157 (s : Reads G) : Core.Red G.1 G.2 e10348 e10384 :=
  baseFull (.red_trans e10348 e10352 e10384 (h16079 s) (h16156 s) ⟨by decide, by decide⟩)

private theorem h16158 (s : Reads G) : Core.Red G.1 G.2 e10343 e10384 :=
  baseFull (.red_trans e10343 e10348 e10384 (h16066 s) (h16157 s) ⟨by decide, by decide⟩)

private theorem h16159 (s : Reads G) : Core.Red G.1 G.2 e10318 e10384 :=
  baseFull (.red_trans e10318 e10343 e10384 (h16053 s) (h16158 s) ⟨by decide, by decide⟩)

private theorem h16160 (s : Reads G) : Core.Red G.1 G.2 e10319 e10385 :=
  baseFull (.red_app e10318 e10384 e9983 (h16159 s) ⟨by decide, by decide⟩)

private theorem h16163 (s : Reads G) : Core.Red G.1 G.2 e10385 e10386 :=
  baseFull (.red_beta e9952 e10383 e9983 e10386 (by exact plugCorrect [e9983] rfl e10383 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16182 (s : Reads G) : Core.Red G.1 G.2 e10382 e10392 :=
  baseFull (.red_beta e1 e10179 e6792 e10392 (by exact plugCorrect [e6792] rfl e10179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16183 (s : Reads G) : Core.Red G.1 G.2 e10386 e10393 :=
  baseFull (.red_app e10382 e10392 e9983 (h16182 s) ⟨by decide, by decide⟩)

private theorem h16192 (s : Reads G) : Core.Red G.1 G.2 e10393 e10398 :=
  baseFull (.red_beta e9952 e10391 e9983 e10398 (by exact plugCorrect [e9983] rfl e10391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16193 (s : Reads G) : Core.Red G.1 G.2 e10386 e10398 :=
  baseFull (.red_trans e10386 e10393 e10398 (h16183 s) (h16192 s) ⟨by decide, by decide⟩)

private theorem h16194 (s : Reads G) : Core.Red G.1 G.2 e10385 e10398 :=
  baseFull (.red_trans e10385 e10386 e10398 (h16163 s) (h16193 s) ⟨by decide, by decide⟩)

private theorem h16195 (s : Reads G) : Core.Red G.1 G.2 e10319 e10398 :=
  baseFull (.red_trans e10319 e10385 e10398 (h16160 s) (h16194 s) ⟨by decide, by decide⟩)

private theorem h16196 (s : Reads G) : Core.Red G.1 G.2 e10320 e10399 :=
  baseFull (.red_app e10319 e10398 e9839 (h16195 s) ⟨by decide, by decide⟩)

private theorem h16209 (s : Reads G) : Core.Red G.1 G.2 e10399 e10405 :=
  baseFull (.red_beta e10148 e10397 e9839 e10405 (by exact plugCorrect [e9839] rfl e10397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16210 (s : Reads G) : Core.Red G.1 G.2 e10320 e10405 :=
  baseFull (.red_trans e10320 e10399 e10405 (h16196 s) (h16209 s) ⟨by decide, by decide⟩)

private theorem h16221 (s : Reads G) : Core.Red G.1 G.2 e9964 e10411 :=
  baseFull (.red_app e8982 e9637 e9963 (h14312 s) ⟨by decide, by decide⟩)

private theorem h16222 (s : Reads G) : Core.Red G.1 G.2 e10410 e10412 :=
  baseFull (.red_app e9964 e10411 e10408 (h16221 s) ⟨by decide, by decide⟩)

private theorem h16223 (s : Reads G) : Core.Red G.1 G.2 e10411 e10413 :=
  baseFull (.red_app e9637 e9663 e9963 (h14349 s) ⟨by decide, by decide⟩)

private theorem h16236 (s : Reads G) : Core.Red G.1 G.2 e10413 e10418 :=
  baseFull (.red_beta e1 e9662 e9963 e10418 (by exact plugCorrect [e9963] rfl e9662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16237 (s : Reads G) : Core.Red G.1 G.2 e10411 e10418 :=
  baseFull (.red_trans e10411 e10413 e10418 (h16223 s) (h16236 s) ⟨by decide, by decide⟩)

private theorem h16238 (s : Reads G) : Core.Red G.1 G.2 e10412 e10419 :=
  baseFull (.red_app e10411 e10418 e10408 (h16237 s) ⟨by decide, by decide⟩)

private theorem h16243 (s : Reads G) : Core.Red G.1 G.2 e10419 e10420 :=
  baseFull (.red_beta e10415 e10417 e10408 e10420 (by exact plugCorrect [e10408] rfl e10417 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16244 (s : Reads G) : Core.Red G.1 G.2 e10412 e10420 :=
  baseFull (.red_trans e10412 e10419 e10420 (h16238 s) (h16243 s) ⟨by decide, by decide⟩)

private theorem h16245 (s : Reads G) : Core.Red G.1 G.2 e10416 e10421 :=
  baseFull (.red_app e9659 e9672 e9963 (h14364 s) ⟨by decide, by decide⟩)

private theorem h16246 (s : Reads G) : Core.Red G.1 G.2 e10420 e10422 :=
  baseFull (.red_app e10416 e10421 e10408 (h16245 s) ⟨by decide, by decide⟩)

private theorem h16247 (s : Reads G) : Core.Red G.1 G.2 e10421 e10423 :=
  baseFull (.red_app e9672 e9691 e9963 (h14405 s) ⟨by decide, by decide⟩)

private theorem h16248 (s : Reads G) : Core.Red G.1 G.2 e10422 e10424 :=
  baseFull (.red_app e10421 e10423 e10408 (h16247 s) ⟨by decide, by decide⟩)

private theorem h16249 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9839 2 :=
  baseFull (.normal_stuck e9839 2 true (.inr rfl) (h14757 s))

private theorem h16250 (s : Reads G) : Core.DefEq G.1 G.2 e9798 e9839 true :=
  baseFull (.defeq_red_ev e9798 e9839 e9839 e9839 e9839 e9839 e9839 e9839 Level.zero true true false false (h14746 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,positiveLiteral,Expr.fvb]⟩) (fun _ => h16249 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16251 (s : Reads G) : Core.DefEq G.1 G.2 e9690 e9839 true :=
  baseFull (.defeq_red e9690 e9798 e9839 true true true (h14665 s) (fun _ => h16250 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16257 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9690 1 :=
  baseFull (.normal_shape e9690 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e1493,e6792,e9650]) s.elim81 s.plain81))

private theorem h16258 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9691 1 :=
  baseFull (.normal_proj e9691 e9690 e7795 7 0 [] [e1493,e6792,e9650] (Spine.spine_head e9691 (fun _ _ h => nomatch h)) (h16257 s) (Spine.spine_app _ e9650 _ [e1493,e6792] (Spine.spine_app _ e6792 _ [e1493] (Spine.spine_app _ e1493 _ [] (Spine.spine_head e7795 (fun _ _ h => nomatch h))))) s.notCtor16258)

private theorem h16259 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9839 1 :=
  baseFull (.normal_stuck e9839 1 true (.inl rfl) (h14757 s))

private theorem h16261 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10400 1 :=
  baseFull (.normal_proj e10400 e9839 e7825 7 0 [] [e9802,e9830,e9837,e6792] (Spine.spine_head e10400 (fun _ _ h => nomatch h)) (h16259 s) (Spine.spine_app _ e6792 _ [e9802,e9830,e9837] (Spine.spine_app _ e9837 _ [e9802,e9830] (Spine.spine_app _ e9830 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))) s.notCtor16261)

private theorem h16262 (s : Reads G) : Core.DefEq G.1 G.2 e9691 e10400 true :=
  baseFull (.defeq_proj 7 0 e9690 e9839 true true (fun _ => h16251 s) (h16258 s) (h16261 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16264 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10423 true :=
  baseFull (.stuck_proj e10423 e9690 e9839 7 0 [e9963] (by decide) (Spine.spine_app _ e9963 _ [] (Spine.spine_head e9691 (fun _ _ h => nomatch h))) true (fun _ => h14747 s) (by intro h; first | rfl | cases h) (h14757 s))

private theorem h16265 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10423 2 :=
  baseFull (.normal_stuck e10423 2 true (.inr rfl) (h16264 s))

private theorem h16267 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10401 true :=
  baseFull (.stuck_proj e10401 e9839 e9839 7 0 [e9963] (by decide) (Spine.spine_app _ e9963 _ [] (Spine.spine_head e10400 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h14757 s))

private theorem h16268 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10401 2 :=
  baseFull (.normal_stuck e10401 2 true (.inr rfl) (h16267 s))

private theorem h16269 (s : Reads G) : Core.DefEq G.1 G.2 e10423 e10401 true :=
  baseFull (.defeq_app_ev e9691 e9963 e10400 e9963 e10423 e10401 true true (fun _ => h16262 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, (fun _ => h16265 s), (fun _ => h16268 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h16271 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10424 true :=
  baseFull (.stuck_proj e10424 e9690 e9839 7 0 [e9963,e10408] (by decide) (Spine.spine_app _ e10408 _ [e9963] (Spine.spine_app _ e9963 _ [] (Spine.spine_head e9691 (fun _ _ h => nomatch h)))) true (fun _ => h14747 s) (by intro h; first | rfl | cases h) (h14757 s))

private theorem h16272 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10424 2 :=
  baseFull (.normal_stuck e10424 2 true (.inr rfl) (h16271 s))

private theorem h16274 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10409 true :=
  baseFull (.stuck_proj e10409 e9839 e9839 7 0 [e9963,e10408] (by decide) (Spine.spine_app _ e10408 _ [e9963] (Spine.spine_app _ e9963 _ [] (Spine.spine_head e10400 (fun _ _ h => nomatch h)))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h14757 s))

private theorem h16275 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10409 2 :=
  baseFull (.normal_stuck e10409 2 true (.inr rfl) (h16274 s))

private theorem h16276 (s : Reads G) : Core.DefEq G.1 G.2 e10424 e10409 true :=
  baseFull (.defeq_app_ev e10423 e10408 e10401 e10408 e10424 e10409 true true (fun _ => h16269 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,Expr.fvb]⟩, (fun _ => h16272 s), (fun _ => h16275 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h16277 (s : Reads G) : Core.DefEq G.1 G.2 e10422 e10409 true :=
  baseFull (.defeq_red e10422 e10424 e10409 true true true (h16248 s) (fun _ => h16276 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16278 (s : Reads G) : Core.DefEq G.1 G.2 e10420 e10409 true :=
  baseFull (.defeq_red e10420 e10422 e10409 true true true (h16246 s) (fun _ => h16277 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16279 (s : Reads G) : Core.DefEq G.1 G.2 e10412 e10409 true :=
  baseFull (.defeq_red e10412 e10420 e10409 true true true (h16244 s) (fun _ => h16278 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16280 (s : Reads G) : Core.DefEq G.1 G.2 e10410 e10409 true :=
  baseFull (.defeq_red e10410 e10412 e10409 true true true (h16222 s) (fun _ => h16279 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16281 (s : Reads G) : Core.DefEq G.1 G.2 e10409 e10410 true :=
  baseFull (.defeq_symm e10409 e10410 true true (h16280 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16284 (s : Reads G) : Core.Check G.1 G.2 e7825 e10425 :=
  baseFull (.check_const 3 1 0 [(Level.succ Level.zero)] e633 e10425 rfl s.c53 (by lv) ⟨by decide, by decide⟩)

private theorem h16304 (s : Reads G) : Core.Check G.1 G.2 e7826 e10430 :=
  baseFull (.check_const 7 2 0 [(Level.succ Level.zero),(Level.succ Level.zero)] e947 e10430 rfl s.c65 (by lv) ⟨by decide, by decide⟩)

private theorem h16307 (s : Reads G) : Core.Check G.1 G.2 e10431 e0 :=
  baseFull (.check_pi e6401 e1 e1 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8632] rfl e1 0 (by decide)) (h6021 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16308 (s : Reads G) : Core.Check G.1 G.2 e8815 e0 :=
  baseFull (.check_pi e1 e8814 e10431 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8814 0 (by decide)) (h1 s) (.inl rfl) (h16307 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16310 (s : Reads G) : Core.Check G.1 G.2 e1493 e2359 :=
  baseFull (.check_lam e1 e1489 e8815 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1489 0 (by decide)) (h1 s) (.inl rfl) (h16308 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16311 (s : Reads G) : Core.Check G.1 G.2 e10426 e0 :=
  baseFull (.check_app e1493 e4352 e2359 e1 e0 e1 e0 (h16310 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16313 (s : Reads G) : Core.Check G.1 G.2 e10427 e7570 :=
  baseFull (.check_app e7826 e10426 e10430 e0 e7570 e0 e7570 (h16304 s) (.inl rfl) (h16311 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10426] rfl e7570 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16317 (s : Reads G) : Core.Check G.1 G.2 e1248 e10432 :=
  baseFull (.check_const 10 1 0 [(Level.succ Level.zero)] e938 e10432 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h16319 (s : Reads G) : Core.Check G.1 G.2 e1496 e2359 :=
  baseFull (.check_app e1248 e1493 e10432 e2359 e2359 e2359 e2359 (h16317 s) (.inl rfl) (h16310 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1493] rfl e2359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16320 (s : Reads G) : Core.Check G.1 G.2 e10428 e0 :=
  baseFull (.check_app e1496 e4352 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16322 (s : Reads G) : Core.Check G.1 G.2 e10429 e0 :=
  baseFull (.check_app e10427 e10428 e7570 e0 e0 e0 e0 (h16313 s) (.inl rfl) (h16320 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10428] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16323 (s : Reads G) : Core.Check G.1 G.2 e9802 e2359 :=
  baseFull (.check_lam e1 e9801 e10429 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e9801 0 (by decide)) (h1 s) (.inl rfl) (h16322 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16328 (s : Reads G) : Core.Check G.1 G.2 e9803 e10435 :=
  baseFull (.check_app e7825 e9802 e10425 e2359 e632 e2359 e10435 (h16284 s) (.inl rfl) (h16323 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9802] rfl e632 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16342 (s : Reads G) : Core.Check G.1 G.2 e7833 e10441 :=
  baseFull (.check_const 8 2 0 [(Level.succ Level.zero),(Level.succ Level.zero)] e1207 e10441 rfl s.c82 (by lv) ⟨by decide, by decide⟩)

private theorem h16343 (s : Reads G) : Core.Check G.1 G.2 e9804 e0 :=
  baseFull (.check_app e1493 e612 e2359 e1 e0 e1 e0 (h16310 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16356 (s : Reads G) : Core.Check G.1 G.2 e9805 e10446 :=
  baseFull (.check_app e7833 e9804 e10441 e0 e10440 e0 e10446 (h16342 s) (.inl rfl) (h16343 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9804] rfl e10440 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16357 (s : Reads G) : Core.Check G.1 G.2 e7486 e0 :=
  baseFull (.check_const 4 1 0 [(Level.succ Level.zero)] e119 e0 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h16364 (s : Reads G) : Core.Check G.1 G.2 e9806 e10449 :=
  baseFull (.check_app e9805 e7486 e10446 e0 e10445 e0 e10449 (h16356 s) (.inl rfl) (h16357 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7486] rfl e10445 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16366 (s : Reads G) : Core.Check G.1 G.2 e1879 e1504 :=
  baseFull (.check_const 134 0 0 [] e1504 e1504 rfl s.c94 (by lv) ⟨by decide, by decide⟩)

private theorem h16369 (s : Reads G) : Core.Check G.1 G.2 e9640 e10450 :=
  baseFull (.check_app e1879 e4522 e1504 e1 e1503 e1 e10450 (h16366 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16371 (s : Reads G) : Core.Check G.1 G.2 e9650 e1502 :=
  baseFull (.check_app e9640 e8793 e10450 e8782 e1502 e8782 e1502 (h16369 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e1502 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16380 (s : Reads G) : Core.Check G.1 G.2 e9827 e10452 :=
  baseFull (.check_app e9650 e612 e1502 e1 e1501 e1 e10452 (h16371 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e1501 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16382 (s : Reads G) : Core.Check G.1 G.2 e7836 e7486 :=
  baseFull (.check_const 5 1 0 [(Level.succ Level.zero)] e1211 e7486 rfl s.c83 (by lv) ⟨by decide, by decide⟩)

private theorem h16397 (s : Reads G) : Core.Red G.1 G.2 e1248 e10460 :=
  baseFull (.red_delta 10 1 0 [(Level.succ Level.zero)] e957 e938 e10460 rfl s.plain63 s.elim63 s.v63 s.c63 (by lv) ⟨by decide, by decide⟩)

private theorem h16398 (s : Reads G) : Core.Red G.1 G.2 e1496 e10461 :=
  baseFull (.red_app e1248 e10460 e1493 (h16397 s) ⟨by decide, by decide⟩)

private theorem h16399 (s : Reads G) : Core.Red G.1 G.2 e10451 e10462 :=
  baseFull (.red_app e1496 e10461 e612 (h16398 s) ⟨by decide, by decide⟩)

private theorem h16410 (s : Reads G) : Core.Red G.1 G.2 e10461 e10468 :=
  baseFull (.red_beta e2359 e10459 e1493 e10468 (by exact plugCorrect [e1493] rfl e10459 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16411 (s : Reads G) : Core.Red G.1 G.2 e10462 e10469 :=
  baseFull (.red_app e10461 e10468 e612 (h16410 s) ⟨by decide, by decide⟩)

private theorem h16414 (s : Reads G) : Core.Red G.1 G.2 e10469 e10470 :=
  baseFull (.red_beta e1 e10467 e612 e10470 (by exact plugCorrect [e612] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16426 (s : Reads G) : Core.Red G.1 G.2 e10470 e10474 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e10465) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h16430 (s : Reads G) : Core.Red G.1 G.2 e10472 e10476 :=
  baseFull (.red_beta e7510 e8138 e7484 e10476 (by exact plugCorrect [e7484] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16431 (s : Reads G) : Core.Red G.1 G.2 e10473 e10477 :=
  baseFull (.red_app e10472 e10476 e7486 (h16430 s) ⟨by decide, by decide⟩)

private theorem h16433 (s : Reads G) : Core.Red G.1 G.2 e10477 e10478 :=
  baseFull (.red_beta e7532 e10475 e7486 e10478 (by exact plugCorrect [e7486] rfl e10475 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16434 (s : Reads G) : Core.Red G.1 G.2 e10473 e10478 :=
  baseFull (.red_trans e10473 e10477 e10478 (h16431 s) (h16433 s) ⟨by decide, by decide⟩)

private theorem h16435 (s : Reads G) : Core.Red G.1 G.2 e10474 e10479 :=
  baseFull (.red_app e10473 e10478 e10465 (h16434 s) ⟨by decide, by decide⟩)

private theorem h16437 (s : Reads G) : Core.Red G.1 G.2 e10479 e7486 :=
  baseFull (.red_beta e7536 e7486 e10465 e7486 (by exact plugCorrect [e10465] rfl e7486 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16438 (s : Reads G) : Core.Red G.1 G.2 e10474 e7486 :=
  baseFull (.red_trans e10474 e10479 e7486 (h16435 s) (h16437 s) ⟨by decide, by decide⟩)

private theorem h16439 (s : Reads G) : Core.Red G.1 G.2 e10470 e7486 :=
  baseFull (.red_trans e10470 e10474 e7486 (h16426 s) (h16438 s) ⟨by decide, by decide⟩)

private theorem h16440 (s : Reads G) : Core.Red G.1 G.2 e10469 e7486 :=
  baseFull (.red_trans e10469 e10470 e7486 (h16414 s) (h16439 s) ⟨by decide, by decide⟩)

private theorem h16441 (s : Reads G) : Core.Red G.1 G.2 e10462 e7486 :=
  baseFull (.red_trans e10462 e10469 e7486 (h16411 s) (h16440 s) ⟨by decide, by decide⟩)

private theorem h16444 (s : Reads G) : Core.DefEq G.1 G.2 e10462 e7486 true :=
  baseFull (.defeq_red e10462 e7486 e7486 true true false (h16441 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 4 [(Level.succ Level.zero)] []) s.elim64 s.plain64) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16445 (s : Reads G) : Core.DefEq G.1 G.2 e10451 e7486 true :=
  baseFull (.defeq_red e10451 e10462 e7486 true true true (h16399 s) (fun _ => h16444 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16446 (s : Reads G) : Core.DefEq G.1 G.2 e7486 e10451 true :=
  baseFull (.defeq_symm e7486 e10451 true true (h16445 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16448 (s : Reads G) : Core.Check G.1 G.2 e9828 e9034 :=
  baseFull (.check_app e9827 e7836 e10452 e10451 e9034 e7486 e9034 (h16380 s) (.inl rfl) (h16382 s) (fun _ => h16446 s) (by exact plugCorrect [e7836] rfl e9034 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16449 (s : Reads G) : Core.Red G.1 G.2 e9804 e9034 :=
  baseFull (.red_beta e1 e1489 e612 e9034 (by exact plugCorrect [e612] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16452 (s : Reads G) : Core.DefEq G.1 G.2 e9804 e9034 true :=
  baseFull (.defeq_red e9804 e9034 e9034 true true false (h16449 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9034 [] (Spine.spine_head e9034 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16453 (s : Reads G) : Core.DefEq G.1 G.2 e9034 e9804 true :=
  baseFull (.defeq_symm e9034 e9804 true true (h16452 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16455 (s : Reads G) : Core.Check G.1 G.2 e9829 e10448 :=
  baseFull (.check_app e9806 e9828 e10449 e9804 e10448 e9034 e10448 (h16364 s) (.inl rfl) (h16448 s) (fun _ => h16453 s) (by exact plugCorrect [e9828] rfl e10448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16457 (s : Reads G) : Core.Check G.1 G.2 e9830 e10447 :=
  baseFull (.check_app e9829 e7836 e10448 e7486 e10447 e7486 e10447 (h16455 s) (.inl rfl) (h16382 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7836] rfl e10447 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16463 (s : Reads G) : Core.Red G.1 G.2 e10054 e10480 :=
  baseFull (.red_beta e1 e9801 e612 e10480 (by exact plugCorrect [e612] rfl e9801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16470 (s : Reads G) : Core.DefEq G.1 G.2 e10480 e10447 true :=
  baseFull (.defeq_app e10442 e10451 e10442 e7486 true true (fun h => (h rfl).elim) (fun _ => h16445 s) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9804,e10451]) s.elim65 s.plain65) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9804,e7486]) s.elim65 s.plain65) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16471 (s : Reads G) : Core.DefEq G.1 G.2 e10054 e10447 true :=
  baseFull (.defeq_red e10054 e10480 e10447 true true true (h16463 s) (fun _ => h16470 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16472 (s : Reads G) : Core.DefEq G.1 G.2 e10447 e10054 true :=
  baseFull (.defeq_symm e10447 e10054 true true (h16471 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16474 (s : Reads G) : Core.Check G.1 G.2 e9831 e10434 :=
  baseFull (.check_app e9803 e9830 e10435 e10054 e10434 e10447 e10434 (h16328 s) (.inl rfl) (h16457 s) (fun _ => h16472 s) (by exact plugCorrect [e9830] rfl e10434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16476 (s : Reads G) : Core.Check G.1 G.2 e10080 e0 :=
  baseFull (.check_app e1493 e6792 e2359 e1 e0 e1 e0 (h16310 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16478 (s : Reads G) : Core.Check G.1 G.2 e10081 e7570 :=
  baseFull (.check_app e7826 e10080 e10430 e0 e7570 e0 e7570 (h16304 s) (.inl rfl) (h16476 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10080] rfl e7570 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16479 (s : Reads G) : Core.Check G.1 G.2 e10082 e0 :=
  baseFull (.check_app e1496 e6792 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16481 (s : Reads G) : Core.Check G.1 G.2 e10083 e0 :=
  baseFull (.check_app e10081 e10082 e7570 e0 e0 e0 e0 (h16478 s) (.inl rfl) (h16479 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10082] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16490 (s : Reads G) : Core.Check G.1 G.2 e10084 e0 :=
  baseFull (.check_app e1493 e6932 e2359 e1 e0 e1 e0 (h16310 s) (.inl rfl) (h13175 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6932] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16503 (s : Reads G) : Core.Check G.1 G.2 e10085 e10489 :=
  baseFull (.check_app e7833 e10084 e10441 e0 e10440 e0 e10489 (h16342 s) (.inl rfl) (h16490 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10084] rfl e10440 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16512 (s : Reads G) : Core.Check G.1 G.2 e10086 e10492 :=
  baseFull (.check_app e10085 e10083 e10489 e0 e10488 e0 e10492 (h16503 s) (.inl rfl) (h16481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10083] rfl e10488 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16517 (s : Reads G) : Core.Check G.1 G.2 e10087 e10495 :=
  baseFull (.check_app e9650 e6932 e1502 e1 e1501 e1 e10495 (h16371 s) (.inl rfl) (h13175 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6932] rfl e1501 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16518 (s : Reads G) : Core.Check G.1 G.2 e10481 e10083 :=
  baseFull (.check_fvar 4 e10083 ⟨by decide, by decide⟩)

private theorem h16519 (s : Reads G) : Core.Red G.1 G.2 e10148 e10496 :=
  baseFull (.red_app e1496 e10461 e6932 (h16398 s) ⟨by decide, by decide⟩)

private theorem h16520 (s : Reads G) : Core.Red G.1 G.2 e10496 e10497 :=
  baseFull (.red_app e10461 e10468 e6932 (h16410 s) ⟨by decide, by decide⟩)

private theorem h16523 (s : Reads G) : Core.Red G.1 G.2 e10497 e10498 :=
  baseFull (.red_beta e1 e10467 e6932 e10498 (by exact plugCorrect [e6932] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16530 (s : Reads G) : Core.Red G.1 G.2 e10498 e10500 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e10465) (mj := e6932) (ts := []) (x := e6792) (safe := e6792) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h15442 s)

private theorem h16531 (s : Reads G) : Core.Red G.1 G.2 e10499 e10501 :=
  baseFull (.red_app e7529 e7549 e10465 (h9221 s) ⟨by decide, by decide⟩)

private theorem h16542 (s : Reads G) : Core.Red G.1 G.2 e10501 e10504 :=
  baseFull (.red_beta e7536 e7548 e10465 e10504 (by exact plugCorrect [e10465] rfl e7548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16543 (s : Reads G) : Core.Red G.1 G.2 e10499 e10504 :=
  baseFull (.red_trans e10499 e10501 e10504 (h16531 s) (h16542 s) ⟨by decide, by decide⟩)

private theorem h16544 (s : Reads G) : Core.Red G.1 G.2 e10500 e10505 :=
  baseFull (.red_app e10499 e10504 e6792 (h16543 s) ⟨by decide, by decide⟩)

private theorem h16550 (s : Reads G) : Core.Red G.1 G.2 e10505 e10508 :=
  baseFull (.red_beta e1 e10503 e6792 e10508 (by exact plugCorrect [e6792] rfl e10503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16553 (s : Reads G) : Core.Red G.1 G.2 e10506 e10510 :=
  baseFull (.red_beta e1 e10464 e6792 e10510 (by exact plugCorrect [e6792] rfl e10464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16554 (s : Reads G) : Core.Red G.1 G.2 e10508 e10511 :=
  baseFull (.red_app e10506 e10510 e10507 (h16553 s) ⟨by decide, by decide⟩)

private theorem h16559 (s : Reads G) : Core.Red G.1 G.2 e10511 e10512 :=
  baseFull (.red_beta e0 e10509 e10507 e10512 (by exact plugCorrect [e10507] rfl e10509 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16560 (s : Reads G) : Core.Red G.1 G.2 e10508 e10512 :=
  baseFull (.red_trans e10508 e10511 e10512 (h16554 s) (h16559 s) ⟨by decide, by decide⟩)

private theorem h16561 (s : Reads G) : Core.Red G.1 G.2 e10505 e10512 :=
  baseFull (.red_trans e10505 e10508 e10512 (h16550 s) (h16560 s) ⟨by decide, by decide⟩)

private theorem h16562 (s : Reads G) : Core.Red G.1 G.2 e10500 e10512 :=
  baseFull (.red_trans e10500 e10505 e10512 (h16544 s) (h16561 s) ⟨by decide, by decide⟩)

private theorem h16563 (s : Reads G) : Core.Red G.1 G.2 e10498 e10512 :=
  baseFull (.red_trans e10498 e10500 e10512 (h16530 s) (h16562 s) ⟨by decide, by decide⟩)

private theorem h16564 (s : Reads G) : Core.Red G.1 G.2 e10497 e10512 :=
  baseFull (.red_trans e10497 e10498 e10512 (h16523 s) (h16563 s) ⟨by decide, by decide⟩)

private theorem h16565 (s : Reads G) : Core.Red G.1 G.2 e10496 e10512 :=
  baseFull (.red_trans e10496 e10497 e10512 (h16520 s) (h16564 s) ⟨by decide, by decide⟩)

private theorem h16566 (s : Reads G) : Core.Red G.1 G.2 e10082 e10513 :=
  baseFull (.red_app e1496 e10461 e6792 (h16398 s) ⟨by decide, by decide⟩)

private theorem h16567 (s : Reads G) : Core.Red G.1 G.2 e10513 e10514 :=
  baseFull (.red_app e10461 e10468 e6792 (h16410 s) ⟨by decide, by decide⟩)

private theorem h16568 (s : Reads G) : Core.Red G.1 G.2 e10514 e10507 :=
  baseFull (.red_beta e1 e10467 e6792 e10507 (by exact plugCorrect [e6792] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16569 (s : Reads G) : Core.Red G.1 G.2 e10513 e10507 :=
  baseFull (.red_trans e10513 e10514 e10507 (h16567 s) (h16568 s) ⟨by decide, by decide⟩)

private theorem h16572 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10507 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e10507 e6792 e6792 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ (Level.succ Level.zero))],[e7484,e7486,e10465,e6792],[e7484,e7486,e10465],[],[],0,(Spine.spine_app _ e6792 _ [e7484,e7486,e10465] (Spine.spine_app _ e10465 _ [e7484,e7486] (Spine.spine_app _ e7486 _ [e7484] (Spine.spine_app _ e7484 _ [] (Spine.spine_head e7483 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h14748 s) ⟨e1,[],[],(h14749 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h16573 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10507 2 :=
  baseFull (.normal_stuck e10507 2 true (.inr rfl) (h16572 s))

private theorem h16574 (s : Reads G) : Core.DefEq G.1 G.2 e10513 e10507 true :=
  baseFull (.defeq_red_ev e10513 e10507 e10507 e10507 e10507 e10507 e10507 e10507 Level.zero true true false false (h16569 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,positiveLiteral,Expr.fvb]⟩) (fun _ => h16573 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16575 (s : Reads G) : Core.DefEq G.1 G.2 e10082 e10507 true :=
  baseFull (.defeq_red e10082 e10513 e10507 true true true (h16566 s) (fun _ => h16574 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16576 (s : Reads G) : Core.DefEq G.1 G.2 e10507 e10082 true :=
  baseFull (.defeq_symm e10507 e10082 true true (h16575 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16582 (s : Reads G) : Core.DefEq G.1 G.2 e10512 e10083 true :=
  baseFull (.defeq_app e10081 e10507 e10081 e10082 true true (fun h => (h rfl).elim) (fun _ => h16576 s) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10080,e10507]) s.elim65 s.plain65) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10080,e10082]) s.elim65 s.plain65) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16583 (s : Reads G) : Core.DefEq G.1 G.2 e10496 e10083 true :=
  baseFull (.defeq_red e10496 e10512 e10083 true true true (h16565 s) (fun _ => h16582 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16584 (s : Reads G) : Core.DefEq G.1 G.2 e10148 e10083 true :=
  baseFull (.defeq_red e10148 e10496 e10083 true true true (h16519 s) (fun _ => h16583 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16585 (s : Reads G) : Core.DefEq G.1 G.2 e10083 e10148 true :=
  baseFull (.defeq_symm e10083 e10148 true true (h16584 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16587 (s : Reads G) : Core.Check G.1 G.2 e10482 e10494 :=
  baseFull (.check_app e10087 e10481 e10495 e10148 e10494 e10083 e10494 (h16517 s) (.inl rfl) (h16518 s) (fun _ => h16585 s) (by exact plugCorrect [e10481] rfl e10494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16591 (s : Reads G) : Core.Red G.1 G.2 e10084 e10494 :=
  baseFull (.red_beta e1 e1489 e6932 e10494 (by exact plugCorrect [e6932] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16594 (s : Reads G) : Core.DefEq G.1 G.2 e10084 e10494 true :=
  baseFull (.defeq_red e10084 e10494 e10494 true true false (h16591 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e10494 [] (Spine.spine_head e10494 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16595 (s : Reads G) : Core.DefEq G.1 G.2 e10494 e10084 true :=
  baseFull (.defeq_symm e10494 e10084 true true (h16594 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16597 (s : Reads G) : Core.Check G.1 G.2 e10483 e10491 :=
  baseFull (.check_app e10086 e10482 e10492 e10084 e10491 e10494 e10491 (h16512 s) (.inl rfl) (h16587 s) (fun _ => h16595 s) (by exact plugCorrect [e10482] rfl e10491 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16599 (s : Reads G) : Core.Check G.1 G.2 e10484 e10490 :=
  baseFull (.check_app e10483 e10481 e10491 e10083 e10490 e10083 e10490 (h16597 s) (.inl rfl) (h16518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10481] rfl e10490 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16601 (s : Reads G) : Core.Check G.1 G.2 e10091 e10491 :=
  baseFull (.check_lam e10083 e10090 e10484 e10490 e10490 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10481] rfl e10090 0 (by decide)) (h16481 s) (.inl rfl) (h16599 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16622 (s : Reads G) : Core.Check G.1 G.2 e9837 e10518 :=
  baseFull (.check_lam e1 e9836 e10091 e10491 e10517 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6792] rfl e9836 0 (by decide)) (h1 s) (.inl rfl) (h16601 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16639 (s : Reads G) : Core.Red G.1 G.2 e10523 e10429 :=
  baseFull (.red_beta e1 e9801 e4352 e10429 (by exact plugCorrect [e4352] rfl e9801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16643 (s : Reads G) : Core.DefEq G.1 G.2 e10523 e10429 true :=
  baseFull (.defeq_red e10523 e10429 e10429 true true false (h16639 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10426,e10428]) s.elim65 s.plain65) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16644 (s : Reads G) : Core.DefEq G.1 G.2 e10429 e10523 true :=
  baseFull (.defeq_symm e10429 e10523 true true (h16643 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16654 (s : Reads G) : Core.Red G.1 G.2 e10524 e10528 :=
  baseFull (.red_beta e1 e9801 e4353 e10528 (by exact plugCorrect [e4353] rfl e9801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16655 (s : Reads G) : Core.Red G.1 G.2 e10527 e10529 :=
  baseFull (.red_app e1496 e10461 e4353 (h16398 s) ⟨by decide, by decide⟩)

private theorem h16656 (s : Reads G) : Core.Red G.1 G.2 e10529 e10530 :=
  baseFull (.red_app e10461 e10468 e4353 (h16410 s) ⟨by decide, by decide⟩)

private theorem h16659 (s : Reads G) : Core.Red G.1 G.2 e10530 e10531 :=
  baseFull (.red_beta e1 e10467 e4353 e10531 (by exact plugCorrect [e4353] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16664 (s : Reads G) : Core.Red G.1 G.2 e10531 e10532 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e10465) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h16665 (s : Reads G) : Core.Red G.1 G.2 e10532 e10533 :=
  baseFull (.red_app e10499 e10504 e4352 (h16543 s) ⟨by decide, by decide⟩)

private theorem h16671 (s : Reads G) : Core.Red G.1 G.2 e10533 e10536 :=
  baseFull (.red_beta e1 e10503 e4352 e10536 (by exact plugCorrect [e4352] rfl e10503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16674 (s : Reads G) : Core.Red G.1 G.2 e10534 e10538 :=
  baseFull (.red_beta e1 e10464 e4352 e10538 (by exact plugCorrect [e4352] rfl e10464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16675 (s : Reads G) : Core.Red G.1 G.2 e10536 e10539 :=
  baseFull (.red_app e10534 e10538 e10535 (h16674 s) ⟨by decide, by decide⟩)

private theorem h16680 (s : Reads G) : Core.Red G.1 G.2 e10539 e10540 :=
  baseFull (.red_beta e0 e10537 e10535 e10540 (by exact plugCorrect [e10535] rfl e10537 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16681 (s : Reads G) : Core.Red G.1 G.2 e10536 e10540 :=
  baseFull (.red_trans e10536 e10539 e10540 (h16675 s) (h16680 s) ⟨by decide, by decide⟩)

private theorem h16682 (s : Reads G) : Core.Red G.1 G.2 e10533 e10540 :=
  baseFull (.red_trans e10533 e10536 e10540 (h16671 s) (h16681 s) ⟨by decide, by decide⟩)

private theorem h16683 (s : Reads G) : Core.Red G.1 G.2 e10532 e10540 :=
  baseFull (.red_trans e10532 e10533 e10540 (h16665 s) (h16682 s) ⟨by decide, by decide⟩)

private theorem h16684 (s : Reads G) : Core.Red G.1 G.2 e10531 e10540 :=
  baseFull (.red_trans e10531 e10532 e10540 (h16664 s) (h16683 s) ⟨by decide, by decide⟩)

private theorem h16685 (s : Reads G) : Core.Red G.1 G.2 e10530 e10540 :=
  baseFull (.red_trans e10530 e10531 e10540 (h16659 s) (h16684 s) ⟨by decide, by decide⟩)

private theorem h16686 (s : Reads G) : Core.Red G.1 G.2 e10529 e10540 :=
  baseFull (.red_trans e10529 e10530 e10540 (h16656 s) (h16685 s) ⟨by decide, by decide⟩)

private theorem h16687 (s : Reads G) : Core.Red G.1 G.2 e10428 e10541 :=
  baseFull (.red_app e1496 e10461 e4352 (h16398 s) ⟨by decide, by decide⟩)

private theorem h16688 (s : Reads G) : Core.Red G.1 G.2 e10541 e10542 :=
  baseFull (.red_app e10461 e10468 e4352 (h16410 s) ⟨by decide, by decide⟩)

private theorem h16689 (s : Reads G) : Core.Red G.1 G.2 e10542 e10535 :=
  baseFull (.red_beta e1 e10467 e4352 e10535 (by exact plugCorrect [e4352] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16690 (s : Reads G) : Core.Red G.1 G.2 e10541 e10535 :=
  baseFull (.red_trans e10541 e10542 e10535 (h16688 s) (h16689 s) ⟨by decide, by decide⟩)

private theorem h16691 (s : Reads G) : Core.Infer G.1 G.2 e4352 e1 :=
  baseFull (.infer_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h16694 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10535 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e10535 e4352 e4352 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ (Level.succ Level.zero))],[e7484,e7486,e10465,e4352],[e7484,e7486,e10465],[],[],0,(Spine.spine_app _ e4352 _ [e7484,e7486,e10465] (Spine.spine_app _ e10465 _ [e7484,e7486] (Spine.spine_app _ e7486 _ [e7484] (Spine.spine_app _ e7484 _ [] (Spine.spine_head e7483 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h9167 s) ⟨e1,[],[],(h16691 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h16695 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10535 2 :=
  baseFull (.normal_stuck e10535 2 true (.inr rfl) (h16694 s))

private theorem h16696 (s : Reads G) : Core.DefEq G.1 G.2 e10541 e10535 true :=
  baseFull (.defeq_red_ev e10541 e10535 e10535 e10535 e10535 e10535 e10535 e10535 Level.zero true true false false (h16690 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class6, s.class105, s.class8, s.class28, s.class79, s.class118, s.class7, s.class81,positiveLiteral,Expr.fvb]⟩) (fun _ => h16695 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16697 (s : Reads G) : Core.DefEq G.1 G.2 e10428 e10535 true :=
  baseFull (.defeq_red e10428 e10541 e10535 true true true (h16687 s) (fun _ => h16696 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16698 (s : Reads G) : Core.DefEq G.1 G.2 e10535 e10428 true :=
  baseFull (.defeq_symm e10535 e10428 true true (h16697 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16701 (s : Reads G) : Core.DefEq G.1 G.2 e10540 e10429 true :=
  baseFull (.defeq_app e10427 e10535 e10427 e10428 true true (fun h => (h rfl).elim) (fun _ => h16698 s) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10426,e10535]) s.elim65 s.plain65) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10426,e10428]) s.elim65 s.plain65) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16702 (s : Reads G) : Core.DefEq G.1 G.2 e10529 e10429 true :=
  baseFull (.defeq_red e10529 e10540 e10429 true true true (h16686 s) (fun _ => h16701 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16703 (s : Reads G) : Core.DefEq G.1 G.2 e10527 e10429 true :=
  baseFull (.defeq_red e10527 e10529 e10429 true true true (h16655 s) (fun _ => h16702 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16709 (s : Reads G) : Core.DefEq G.1 G.2 e10528 e10521 true :=
  baseFull (.defeq_app e10520 e10527 e10520 e10429 true true (fun h => (h rfl).elim) (fun _ => h16703 s) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10519,e10527]) s.elim65 s.plain65) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10519,e10429]) s.elim65 s.plain65) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16710 (s : Reads G) : Core.DefEq G.1 G.2 e10524 e10521 true :=
  baseFull (.defeq_red e10524 e10528 e10521 true true true (h16654 s) (fun _ => h16709 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16711 (s : Reads G) : Core.DefEq G.1 G.2 e10521 e10524 true :=
  baseFull (.defeq_symm e10521 e10524 true true (h16710 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16712 (s : Reads G) : Core.DefEq G.1 G.2 e10522 e10525 true :=
  baseFull (.defeq_pi e10429 e10523 e10521 e10524 e10521 e10524 1 true true (fun _ => h16644 s) (by decide) (by decide) (by exact plugCorrect [e10526] rfl e10521 0 (by decide)) (by exact plugCorrect [e10526] rfl e10524 0 (by decide)) (fun _ => h16711 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16713 (s : Reads G) : Core.DefEq G.1 G.2 e10518 e10058 true :=
  baseFull (.defeq_pi e1 e1 e10517 e10057 e10522 e10525 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e10517 0 (by decide)) (by exact plugCorrect [e4352] rfl e10057 0 (by decide)) (fun _ => h16712 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16715 (s : Reads G) : Core.Check G.1 G.2 e9838 e10433 :=
  baseFull (.check_app e9831 e9837 e10434 e10058 e10433 e10518 e10433 (h16474 s) (.inl rfl) (h16622 s) (fun _ => h16713 s) (by exact plugCorrect [e9837] rfl e10433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16718 (s : Reads G) : Core.Check G.1 G.2 e9839 e10543 :=
  baseFull (.check_app e9838 e6792 e10433 e1 e10055 e1 e10543 (h16715 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e10055 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16719 (s : Reads G) : Core.Red G.1 G.2 e10543 e10083 :=
  baseFull (.red_beta e1 e9801 e6792 e10083 (by exact plugCorrect [e6792] rfl e9801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Check G.1 G.2 e10400 e10080 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e10080) (b := e10082) (h16718 s) (.inr (h16719 s)) rfl rfl rfl

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e10080 e9001 :=
  baseFull (.red_beta e1 e1489 e6792 e9001 (by exact plugCorrect [e6792] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16752 (s : Reads G) : Core.Check G.1 G.2 e9962 e31 :=
  baseFull (.check_app e1838 e6135 e1179 e1 e31 e1 e31 (h13332 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16753 (s : Reads G) : Core.Check G.1 G.2 e9963 e1 :=
  baseFull (.check_app e9962 e4522 e31 e1 e1 e1 e1 (h16752 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16756 (s : Reads G) : Core.Check G.1 G.2 e10401 e10550 :=
  baseFull (.check_app e10400 e9963 e10080 e1 e9000 e1 e10550 (h16749 s) (.inr (h16750 s)) (h16753 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9963] rfl e9000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16771 (s : Reads G) : Core.Check G.1 G.2 e9965 e10560 :=
  baseFull (.check_app e1855 e6135 e1854 e1 e1853 e1 e10560 (h13346 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16783 (s : Reads G) : Core.Check G.1 G.2 e9966 e10565 :=
  baseFull (.check_app e9965 e4522 e10560 e1 e10559 e1 e10565 (h16771 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e10559 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16792 (s : Reads G) : Core.Check G.1 G.2 e9967 e10569 :=
  baseFull (.check_app e9966 e6792 e10565 e1 e10564 e1 e10569 (h16783 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e10564 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16794 (s : Reads G) : Core.Check G.1 G.2 e9968 e10568 :=
  baseFull (.check_app e9967 e8793 e10569 e8782 e10568 e8782 e10568 (h16792 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e10568 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16795 (s : Reads G) : Core.Check G.1 G.2 e10406 e9958 :=
  baseFull (.check_fvar 6 e9958 ⟨by decide, by decide⟩)

private theorem h16797 (s : Reads G) : Core.Check G.1 G.2 e10407 e10567 :=
  baseFull (.check_app e9968 e10406 e10568 e9958 e10567 e9958 e10567 (h16794 s) (.inl rfl) (h16795 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10406] rfl e10567 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16798 (s : Reads G) : Core.Check G.1 G.2 e9983 e9952 :=
  baseFull (.check_fvar 5 e9952 ⟨by decide, by decide⟩)

private theorem h16799 (s : Reads G) : Core.Red G.1 G.2 e8989 e10570 :=
  baseFull (.red_app e41 e4391 e6135 (h139 s) ⟨by decide, by decide⟩)

private theorem h16800 (s : Reads G) : Core.Red G.1 G.2 e9952 e10571 :=
  baseFull (.red_app e8989 e10570 e6932 (h16799 s) ⟨by decide, by decide⟩)

private theorem h16801 (s : Reads G) : Core.Red G.1 G.2 e10566 e10572 :=
  baseFull (.red_app e8989 e10570 e9250 (h16799 s) ⟨by decide, by decide⟩)

private theorem h16802 (s : Reads G) : Core.Red G.1 G.2 e10570 e10573 :=
  baseFull (.red_app e4391 e4396 e6135 (h150 s) ⟨by decide, by decide⟩)

private theorem h16803 (s : Reads G) : Core.Red G.1 G.2 e10572 e10574 :=
  baseFull (.red_app e10570 e10573 e9250 (h16802 s) ⟨by decide, by decide⟩)

private theorem h16804 (s : Reads G) : Core.Red G.1 G.2 e10571 e10575 :=
  baseFull (.red_app e10570 e10573 e6932 (h16802 s) ⟨by decide, by decide⟩)

private theorem h16805 (s : Reads G) : Core.Red G.1 G.2 e10573 e10576 :=
  baseFull (.red_app e4396 e38 e6135 (h183 s) ⟨by decide, by decide⟩)

private theorem h16806 (s : Reads G) : Core.Red G.1 G.2 e10575 e10577 :=
  baseFull (.red_app e10573 e10576 e6932 (h16805 s) ⟨by decide, by decide⟩)

private theorem h16807 (s : Reads G) : Core.Red G.1 G.2 e10574 e10578 :=
  baseFull (.red_app e10573 e10576 e9250 (h16805 s) ⟨by decide, by decide⟩)

private theorem h16813 (s : Reads G) : Core.DefEq G.1 G.2 e10578 e10577 false :=
  baseFull (.defeq_app e10576 e9250 e10576 e6932 false false (fun h => (h rfl).elim) (fun _ => h13822 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6135,e9250]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6135,e6932]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h16814 (s : Reads G) : Core.DefEq G.1 G.2 e10574 e10577 false :=
  baseFull (.defeq_red e10574 e10578 e10577 false false true (h16807 s) (fun _ => h16813 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16815 (s : Reads G) : Core.DefEq G.1 G.2 e10577 e10574 false :=
  baseFull (.defeq_symm e10577 e10574 false false (h16814 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16816 (s : Reads G) : Core.DefEq G.1 G.2 e10575 e10574 false :=
  baseFull (.defeq_red e10575 e10577 e10574 false false true (h16806 s) (fun _ => h16815 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16817 (s : Reads G) : Core.DefEq G.1 G.2 e10571 e10574 false :=
  baseFull (.defeq_red e10571 e10575 e10574 false false true (h16804 s) (fun _ => h16816 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16818 (s : Reads G) : Core.DefEq G.1 G.2 e10574 e10571 false :=
  baseFull (.defeq_symm e10574 e10571 false false (h16817 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16819 (s : Reads G) : Core.DefEq G.1 G.2 e10572 e10571 false :=
  baseFull (.defeq_red e10572 e10574 e10571 false false true (h16803 s) (fun _ => h16818 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16820 (s : Reads G) : Core.DefEq G.1 G.2 e10566 e10571 false :=
  baseFull (.defeq_red e10566 e10572 e10571 false false true (h16801 s) (fun _ => h16819 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16821 (s : Reads G) : Core.DefEq G.1 G.2 e10571 e10566 false :=
  baseFull (.defeq_symm e10571 e10566 false false (h16820 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16822 (s : Reads G) : Core.DefEq G.1 G.2 e9952 e10566 false :=
  baseFull (.defeq_red e9952 e10571 e10566 false false true (h16800 s) (fun _ => h16821 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h16824 (s : Reads G) : Core.Check G.1 G.2 e10408 e10415 :=
  baseFull (.check_app_open e10407 e9983 e10567 e10566 e10415 e9952 e10415 (h16797 s) (.inl rfl) (h16798 s) (fun _ => h16822 s) trivial (by exact plugCorrect [e9983] rfl e10415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16826 (s : Reads G) : Core.Check G.1 G.2 e10409 e1 :=
  baseFull (.check_app e10401 e10408 e10550 e10415 e1 e10415 e1 (h16756 s) (.inl rfl) (h16824 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10408] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16827 (s : Reads G) : Core.Check G.1 G.2 e9964 e10550 :=
  baseFull (.check_app e8982 e9963 e9001 e1 e9000 e1 e10550 (h12787 s) (.inl rfl) (h16753 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9963] rfl e9000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16828 (s : Reads G) : Core.Check G.1 G.2 e10410 e1 :=
  baseFull (.check_app e9964 e10408 e10550 e10415 e1 e10415 e1 (h16827 s) (.inl rfl) (h16824 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10408] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16829 (s : Reads G) : Core.DefEq G.1 G.2 e10403 e9989 true :=
  baseFull (.defeq_lam e9958 e9958 e10402 e9988 e10409 e10410 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10406] rfl e10402 0 (by decide)) (by exact plugCorrect [e10406] rfl e9988 0 (by decide)) (fun _ => h16281 s) ⟨e1,e1,false,(fun _ => h16826 s),(fun _ => h16828 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h16836 (s : Reads G) : Core.DefEq G.1 G.2 e10404 e9997 true :=
  baseFull (.defeq_app e9996 e10403 e9996 e9989 true true (fun h => (h rfl).elim) (fun _ => h16829 s) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9958,e9980,e10403]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9958,e9980,e9989]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16841 (s : Reads G) : Core.DefEq G.1 G.2 e10405 e9998 true :=
  baseFull (.defeq_app e10404 e9975 e9997 e9975 true true (fun _ => h16836 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9958,e9980,e10403,e9975]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e9958,e9980,e9989,e9975]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16842 (s : Reads G) : Core.DefEq G.1 G.2 e10320 e9998 true :=
  baseFull (.defeq_red e10320 e10405 e9998 true true true (h16210 s) (fun _ => h16841 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16843 (s : Reads G) : Core.DefEq G.1 G.2 e10314 e9998 true :=
  baseFull (.defeq_red e10314 e10320 e9998 true true true (h16002 s) (fun _ => h16842 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16844 (s : Reads G) : Core.DefEq G.1 G.2 e10209 e9998 true :=
  baseFull (.defeq_red e10209 e10314 e9998 true true true (h15996 s) (fun _ => h16843 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16845 (s : Reads G) : Core.DefEq G.1 G.2 e10187 e9998 true :=
  baseFull (.defeq_red e10187 e10209 e9998 true true true (h15776 s) (fun _ => h16844 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16846 (s : Reads G) : Core.DefEq G.1 G.2 e10103 e9998 true :=
  baseFull (.defeq_red e10103 e10187 e9998 true true true (h15745 s) (fun _ => h16845 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16847 (s : Reads G) : Core.DefEq G.1 G.2 e10097 e9998 true :=
  baseFull (.defeq_red e10097 e10103 e9998 true true true (h15566 s) (fun _ => h16846 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16848 (s : Reads G) : Core.DefEq G.1 G.2 e10042 e9998 true :=
  baseFull (.defeq_red e10042 e10097 e9998 true true true (h15558 s) (fun _ => h16847 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16849 (s : Reads G) : Core.DefEq G.1 G.2 e10032 e9998 true :=
  baseFull (.defeq_red e10032 e10042 e9998 true true true (h15418 s) (fun _ => h16848 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16850 (s : Reads G) : Core.DefEq G.1 G.2 e10028 e9998 true :=
  baseFull (.defeq_red e10028 e10032 e9998 true true true (h15401 s) (fun _ => h16849 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16851 (s : Reads G) : Core.DefEq G.1 G.2 e10015 e9998 true :=
  baseFull (.defeq_red e10015 e10028 e9998 true true true (h15397 s) (fun _ => h16850 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16852 (s : Reads G) : Core.DefEq G.1 G.2 e9984 e9998 true :=
  baseFull (.defeq_red e9984 e10015 e9998 true true true (h15374 s) (fun _ => h16851 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16857 (s : Reads G) : Core.DefEq G.1 G.2 e10011 e10009 true :=
  baseFull (.defeq_app e38 e9984 e38 e9998 true true (fun h => (h rfl).elim) (fun _ => h16852 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9984]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9998]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16862 (s : Reads G) : Core.DefEq G.1 G.2 e10012 e10010 true :=
  baseFull (.defeq_app e10011 e4522 e10009 e4522 true true (fun _ => h16857 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9984,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e9998,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16863 (s : Reads G) : Core.DefEq G.1 G.2 e10006 e10010 true :=
  baseFull (.defeq_red e10006 e10012 e10010 true true true (h15371 s) (fun _ => h16862 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16864 (s : Reads G) : Core.DefEq G.1 G.2 e10010 e10006 true :=
  baseFull (.defeq_symm e10010 e10006 true true (h16863 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16865 (s : Reads G) : Core.DefEq G.1 G.2 e10008 e10006 true :=
  baseFull (.defeq_red e10008 e10010 e10006 true true true (h15369 s) (fun _ => h16864 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16866 (s : Reads G) : Core.DefEq G.1 G.2 e10002 e10006 true :=
  baseFull (.defeq_red e10002 e10008 e10006 true true true (h15367 s) (fun _ => h16865 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16867 (s : Reads G) : Core.DefEq G.1 G.2 e10006 e10002 true :=
  baseFull (.defeq_symm e10006 e10002 true true (h16866 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16868 (s : Reads G) : Core.DefEq G.1 G.2 e10004 e10002 true :=
  baseFull (.defeq_red e10004 e10006 e10002 true true true (h15365 s) (fun _ => h16867 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16869 (s : Reads G) : Core.DefEq G.1 G.2 e9986 e10002 true :=
  baseFull (.defeq_red e9986 e10004 e10002 true true true (h15363 s) (fun _ => h16868 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16870 (s : Reads G) : Core.DefEq G.1 G.2 e10002 e9986 true :=
  baseFull (.defeq_symm e10002 e9986 true true (h16869 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16871 (s : Reads G) : Core.DefEq G.1 G.2 e10000 e9986 true :=
  baseFull (.defeq_red e10000 e10002 e9986 true true true (h15361 s) (fun _ => h16870 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16872 (s : Reads G) : Core.DefEq G.1 G.2 e9995 e9986 true :=
  baseFull (.defeq_red e9995 e10000 e9986 true true true (h15359 s) (fun _ => h16871 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16873 (s : Reads G) : Core.DefEq G.1 G.2 e9986 e9995 true :=
  baseFull (.defeq_symm e9986 e9995 true true (h16872 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16874 (s : Reads G) : Core.DefEq G.1 G.2 e9957 e9982 true :=
  baseFull (.defeq_pi e9952 e9952 e9956 e9981 e9986 e9995 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9983] rfl e9956 0 (by decide)) (by exact plugCorrect [e9983] rfl e9981 0 (by decide)) (fun _ => h16873 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16875 (s : Reads G) : Core.DefEq G.1 G.2 e9951 e9935 true :=
  baseFull (.defeq_pi e1 e1 e9950 e9934 e9957 e9982 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6135] rfl e9950 0 (by decide)) (by exact plugCorrect [e6135] rfl e9934 0 (by decide)) (fun _ => h16874 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16876 (s : Reads G) : Core.DefEq G.1 G.2 e9943 e9935 true :=
  baseFull (.defeq_red e9943 e9951 e9935 true true true (h15266 s) (fun _ => h16875 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16877 (s : Reads G) : Core.DefEq G.1 G.2 e9935 e9943 true :=
  baseFull (.defeq_symm e9935 e9943 true true (h16876 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16878 (s : Reads G) : Core.DefEq G.1 G.2 e9936 e9944 true :=
  baseFull (.defeq_pi e8988 e9942 e9935 e9943 e9935 e9943 4 true true (fun _ => h15247 s) (by decide) (by decide) (by exact plugCorrect [e9093] rfl e9935 0 (by decide)) (by exact plugCorrect [e9093] rfl e9943 0 (by decide)) (fun _ => h16877 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16879 (s : Reads G) : Core.DefEq G.1 G.2 e9941 e9007 true :=
  baseFull (.defeq_pi e1 e1 e9940 e9006 e9936 e9944 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6792] rfl e9940 0 (by decide)) (by exact plugCorrect [e6792] rfl e9006 0 (by decide)) (fun _ => h16878 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16881 (s : Reads G) : Core.Check G.1 G.2 e8978 e9008 :=
  baseFull (.check_app e8936 e8977 e9009 e9007 e9008 e9941 e9008 (h12965 s) (.inl rfl) (h15233 s) (fun _ => h16879 s) (by exact plugCorrect [e8977] rfl e9008 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16884 (s : Reads G) : Core.Check G.1 G.2 e8979 e10579 :=
  baseFull (.check_app e8978 e4352 e9008 e1 e9004 e1 e10579 (h16881 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16906 (s : Reads G) : Core.Check G.1 G.2 e8916 e10581 :=
  baseFull (.check_lam e8782 e8915 e8979 e10579 e10580 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e8915 0 (by decide)) (h12419 s) (.inl rfl) (h16884 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16926 (s : Reads G) : Core.Check G.1 G.2 e8819 e10584 :=
  baseFull (.check_lam e1 e8818 e8916 e10581 e10583 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8818 0 (by decide)) (h1 s) (.inl rfl) (h16906 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16932 (s : Reads G) : Core.Check G.1 G.2 e2019 e10588 :=
  baseFull (.check_lam e1 e2018 e8819 e10584 e10587 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2018 0 (by decide)) (h1 s) (.inl rfl) (h16926 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16949 (s : Reads G) : Core.Red G.1 G.2 e10579 e8801 :=
  baseFull (.red_beta e1 e8923 e4352 e8801 (by exact plugCorrect [e4352] rfl e8923 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16952 (s : Reads G) : Core.DefEq G.1 G.2 e10579 e8801 true :=
  baseFull (.defeq_red e10579 e8801 e8801 true true false (h16949 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e8801 [] (Spine.spine_head e8801 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16953 (s : Reads G) : Core.DefEq G.1 G.2 e10581 e8792 true :=
  baseFull (.defeq_pi e8782 e8782 e10580 e8791 e10579 e8801 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8793] rfl e10580 0 (by decide)) (by exact plugCorrect [e8793] rfl e8791 0 (by decide)) (fun _ => h16952 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16954 (s : Reads G) : Core.DefEq G.1 G.2 e10584 e8781 true :=
  baseFull (.defeq_pi e1 e1 e10583 e8780 e10581 e8792 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e10583 0 (by decide)) (by exact plugCorrect [e4522] rfl e8780 0 (by decide)) (fun _ => h16953 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16955 (s : Reads G) : Core.DefEq G.1 G.2 e10588 e1902 true :=
  baseFull (.defeq_pi e1 e1 e10587 e1901 e10584 e8781 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e10587 0 (by decide)) (by exact plugCorrect [e4352] rfl e1901 0 (by decide)) (fun _ => h16954 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1902
def declValue : Expr := e2019
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCoreGo_lt"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h12484 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h16932 s,.inr (relax (h16955 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 1110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "isFalse")
  | 1109 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "isTrue")
  | 182 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "reflects_decide")
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 177 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe")
  | 189 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div_rec_fuel_lemma")
  | 1132 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_of_not_le")
  | 135 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore") "go")
  | 1121 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_lt_zero")
  | 3 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "rec")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 1133 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "modCoreGo_lt") "match_1_1")
  | 978 => (ConLeche.Name.str .anonymous "absurd")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1135).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1135)) := by decide

end VLean.TermAdmission.StringRealNatModCoreGo_lt
