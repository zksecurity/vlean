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

namespace VLean.TermAdmission.StringRealNatModCore_lt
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
private abbrev e201 : Expr := (Expr.const 159 [])
private abbrev e202 : Expr := (Expr.app e201 e5)
private abbrev e204 : Expr := (Expr.app e202 e7)
private abbrev e117 : Expr := (Expr.const 162 [])
private abbrev e205 : Expr := (Expr.app e117 e8)
private abbrev e206 : Expr := (Expr.pi e204 e205)
private abbrev e207 : Expr := (Expr.pi e122 e206)
private abbrev e208 : Expr := (Expr.pi e9 e207)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e331 : Expr := (Expr.app e117 e330)
private abbrev e332 : Expr := (Expr.pi e331 e9)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e334 : Expr := (Expr.app e117 e333)
private abbrev e335 : Expr := (Expr.app e75 e8)
private abbrev e209 : Expr := (Expr.const 163 [])
private abbrev e336 : Expr := (Expr.app e75 e127)
private abbrev e337 : Expr := (Expr.app e209 e336)
private abbrev e338 : Expr := (Expr.app e337 e133)
private abbrev e339 : Expr := (Expr.app e338 e5)
private abbrev e340 : Expr := (Expr.app e8 e339)
private abbrev e341 : Expr := (Expr.pi e335 e340)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e342 : Expr := (Expr.app e193 e336)
private abbrev e343 : Expr := (Expr.app e75 e132)
private abbrev e344 : Expr := (Expr.app e209 e343)
private abbrev e345 : Expr := (Expr.app e344 e128)
private abbrev e346 : Expr := (Expr.app e345 e5)
private abbrev e347 : Expr := (Expr.app e127 e346)
private abbrev e348 : Expr := (Expr.pi e342 e347)
private abbrev e349 : Expr := (Expr.pi e348 e147)
private abbrev e350 : Expr := (Expr.pi e341 e349)
private abbrev e351 : Expr := (Expr.pi e334 e350)
private abbrev e352 : Expr := (Expr.pi e332 e351)
private abbrev e353 : Expr := (Expr.pi e1 e352)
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
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e850 : Expr := (Expr.app e169 e7)
private abbrev e1256 : Expr := (Expr.app e850 e76)
private abbrev e1257 : Expr := (Expr.pi e1 e1256)
private abbrev e1258 : Expr := (Expr.pi e1 e1257)
private abbrev e1259 : Expr := (Expr.pi e1258 e138)
private abbrev e1260 : Expr := (Expr.pi e1255 e1259)
private abbrev e1261 : Expr := (Expr.pi e1 e1260)
private abbrev e1262 : Expr := (Expr.pi e1 e1261)
private abbrev e1263 : Expr := (Expr.pi e1253 e1262)
private abbrev e194 : Expr := (Expr.app e193 e5)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e1481 : Expr := (Expr.pi e194 e121)
private abbrev e1482 : Expr := (Expr.pi e9 e1481)
private abbrev e388 : Expr := (Expr.app e41 e5)
private abbrev e1487 : Expr := (Expr.app e388 e127)
private abbrev e1890 : Expr := (Expr.const 135 [])
private abbrev e1891 : Expr := (Expr.app e1890 e127)
private abbrev e1892 : Expr := (Expr.app e1891 e8)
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
private abbrev e658 : Expr := (Expr.app e41 e7)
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
private abbrev e1690 : Expr := (Expr.const 165 [])
private abbrev e1696 : Expr := (Expr.app e1690 e7)
private abbrev e1697 : Expr := (Expr.app e1696 e5)
private abbrev e1698 : Expr := (Expr.app e201 e1697)
private abbrev e1699 : Expr := (Expr.app e1698 e7)
private abbrev e1700 : Expr := (Expr.pi e118 e1699)
private abbrev e1701 : Expr := (Expr.pi e9 e1700)
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e399 : Expr := (Expr.app e117 e99)
private abbrev e1715 : Expr := (Expr.pi e1 e399)
private abbrev e1716 : Expr := (Expr.pi e1 e1715)
private abbrev e1598 : Expr := (Expr.pi e1 e122)
private abbrev e1599 : Expr := (Expr.pi e1 e1598)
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
private abbrev e252 : Expr := (Expr.app e97 e8)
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
private abbrev e2021 : Expr := (Expr.app e117 e659)
private abbrev e2022 : Expr := (Expr.pi e1 e2021)
private abbrev e2023 : Expr := (Expr.pi e1 e2022)
private abbrev e2036 : Expr := (Expr.app e388 e76)
private abbrev e2037 : Expr := (Expr.pi e1 e2036)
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
private abbrev e461 : Expr := (Expr.app e209 e7)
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
private abbrev e30 : Expr := (Expr.const 65 [])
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
private abbrev e1717 : Expr := (Expr.app e209 e99)
private abbrev e1794 : Expr := (Expr.const 21 [])
private abbrev e1795 : Expr := (Expr.app e1794 e7)
private abbrev e1796 : Expr := (Expr.app e1795 e5)
private abbrev e1797 : Expr := (Expr.app e1717 e1796)
private abbrev e1802 : Expr := (Expr.const 176 [])
private abbrev e1803 : Expr := (Expr.app e1802 e7)
private abbrev e1804 : Expr := (Expr.app e1803 e5)
private abbrev e1805 : Expr := (Expr.app e1797 e1804)
private abbrev e1806 : Expr := (Expr.lam e1 e1805)
private abbrev e1807 : Expr := (Expr.lam e1 e1806)
private abbrev e1718 : Expr := (Expr.lam e1 e1598)
private abbrev e1719 : Expr := (Expr.app e1244 e1718)
private abbrev e1720 : Expr := (Expr.app e1719 e7)
private abbrev e1789 : Expr := (Expr.const 20 [])
private abbrev e1790 : Expr := (Expr.app e1720 e1789)
private abbrev e1791 : Expr := (Expr.app e1790 e5)
private abbrev e1792 : Expr := (Expr.lam e1 e1791)
private abbrev e1793 : Expr := (Expr.lam e1 e1792)
private abbrev e2020 : Expr := (Expr.app e1712 e330)
private abbrev e2028 : Expr := (Expr.const 178 [])
private abbrev e2029 : Expr := (Expr.app e2028 e74)
private abbrev e2030 : Expr := (Expr.app e2029 e5)
private abbrev e2031 : Expr := (Expr.app e2020 e2030)
private abbrev e2032 : Expr := (Expr.app e1890 e7)
private abbrev e2033 : Expr := (Expr.app e2032 e5)
private abbrev e2034 : Expr := (Expr.app e2033 e100)
private abbrev e2035 : Expr := (Expr.app e2034 e8)
private abbrev e2038 : Expr := (Expr.const 188 [])
private abbrev e2039 : Expr := (Expr.app e2038 e8)
private abbrev e2040 : Expr := (Expr.app e2035 e2039)
private abbrev e2041 : Expr := (Expr.lam e330 e2040)
private abbrev e2042 : Expr := (Expr.app e2031 e2041)
private abbrev e2043 : Expr := (Expr.app e193 e330)
private abbrev e2044 : Expr := (Expr.lam e2043 e8)
private abbrev e2045 : Expr := (Expr.app e2042 e2044)
private abbrev e2046 : Expr := (Expr.lam e1 e2045)
private abbrev e2047 : Expr := (Expr.lam e1 e2046)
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
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e4388 : Expr := (Expr.lam e4355 e14)
private abbrev e4389 : Expr := (Expr.lam e0 e4388)
private abbrev e4390 : Expr := (Expr.app e4389 e1)
private abbrev e4391 : Expr := (Expr.app e4390 e40)
private abbrev e4392 : Expr := (Expr.app e4391 e74)
private abbrev e4394 : Expr := (Expr.lam e20 e14)
private abbrev e4395 : Expr := (Expr.app e4394 e40)
private abbrev e4396 : Expr := (Expr.proj 76 0 e40)
private abbrev e4397 : Expr := (Expr.app e4396 e74)
private abbrev e4406 : Expr := (Expr.app e38 e74)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4523 : Expr := (Expr.app e97 e4522)
private abbrev e4568 : Expr := (Expr.app e200 e133)
private abbrev e316 : Expr := (Expr.app e201 e133)
private abbrev e4570 : Expr := (Expr.app e187 e133)
private abbrev e4571 : Expr := (Expr.app e4570 e5)
private abbrev e4572 : Expr := (Expr.app e4571 e195)
private abbrev e4573 : Expr := (Expr.app e4572 e197)
private abbrev e4574 : Expr := (Expr.lam e9 e4573)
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
private abbrev e4595 : Expr := (Expr.app e4594 e133)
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
private abbrev e4616 : Expr := (Expr.app e4615 e133)
private abbrev e4617 : Expr := (Expr.app e4608 e133)
private abbrev e4618 : Expr := (Expr.app e4617 e175)
private abbrev e4619 : Expr := (Expr.app e4618 e177)
private abbrev e4620 : Expr := (Expr.lam e4604 e4619)
private abbrev e4621 : Expr := (Expr.lam e4601 e4620)
private abbrev e4622 : Expr := (Expr.lam e9 e4621)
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
private abbrev e5238 : Expr := (Expr.app e4391 e4352)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e5244 : Expr := (Expr.app e4396 e4352)
private abbrev e5246 : Expr := (Expr.app e38 e4352)
private abbrev e6051 : Expr := (Expr.pi e9 e588)
private abbrev e6052 : Expr := (Expr.pi e9 e6051)
private abbrev e591 : Expr := (Expr.const 978 [Level.zero])
private abbrev e6135 : Expr := (Expr.fvar 4 e1)
private abbrev e6400 : Expr := (Expr.app e41 e4522)
private abbrev e6401 : Expr := (Expr.app e6400 e4352)
private abbrev e6792 : Expr := (Expr.fvar 3 e1)
private abbrev e6837 : Expr := (Expr.fvar 6 e1)
private abbrev e7286 : Expr := (Expr.lam e4360 e50)
private abbrev e7287 : Expr := (Expr.lam e1 e7286)
private abbrev e7288 : Expr := (Expr.lam e0 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e1)
private abbrev e7292 : Expr := (Expr.lam e60 e50)
private abbrev e7293 : Expr := (Expr.lam e1 e7292)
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
private abbrev e7716 : Expr := (Expr.app e7715 e4352)
private abbrev e7414 : Expr := (Expr.app e1313 e4352)
private abbrev e7717 : Expr := (Expr.app e7716 e1318)
private abbrev e7415 : Expr := (Expr.app e7414 e1318)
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
private abbrev e7728 : Expr := (Expr.app e7727 e4352)
private abbrev e7729 : Expr := (Expr.app e7728 e1318)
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
private abbrev e8782 : Expr := (Expr.app e75 e4522)
private abbrev e8813 : Expr := (Expr.pi e8782 e1490)
private abbrev e8783 : Expr := (Expr.app e1890 e4522)
private abbrev e8793 : Expr := (Expr.fvar 2 e8782)
private abbrev e8794 : Expr := (Expr.app e8783 e8793)
private abbrev e8989 : Expr := (Expr.app e41 e6135)
private abbrev e9102 : Expr := (Expr.fvar 5 e1)
private abbrev e6932 : Expr := (Expr.app e32 e6792)
private abbrev e9186 : Expr := (Expr.pi e0 e1680)
private abbrev e9187 : Expr := (Expr.pi e7 e1)
private abbrev e9188 : Expr := (Expr.pi e586 e1)
private abbrev e9189 : Expr := (Expr.pi e9188 e1)
private abbrev e9190 : Expr := (Expr.pi e9187 e9189)
private abbrev e9191 : Expr := (Expr.pi e118 e9190)
private abbrev e9192 : Expr := (Expr.pi e9 e9191)
private abbrev e6592 : Expr := (Expr.app e4523 e5)
private abbrev e9198 : Expr := (Expr.app e117 e6592)
private abbrev e9199 : Expr := (Expr.pi e1 e9198)
private abbrev e8843 : Expr := (Expr.app e1808 e4522)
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
private abbrev e9635 : Expr := (Expr.app e1889 e4522)
private abbrev e9636 : Expr := (Expr.app e9635 e8793)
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
private abbrev e9670 : Expr := (Expr.app e7802 e1493)
private abbrev e9675 : Expr := (Expr.app e1493 e7)
private abbrev e9676 : Expr := (Expr.pi e1497 e9675)
private abbrev e9677 : Expr := (Expr.pi e1 e9676)
private abbrev e9678 : Expr := (Expr.app e7795 e1493)
private abbrev e9679 : Expr := (Expr.app e9678 e7)
private abbrev e9680 : Expr := (Expr.app e9679 e5)
private abbrev e9681 : Expr := (Expr.proj 7 0 e9680)
private abbrev e9682 : Expr := (Expr.lam e9677 e9681)
private abbrev e9683 : Expr := (Expr.lam e1 e9682)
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
private abbrev e9796 : Expr := (Expr.app e7855 e1493)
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
private abbrev e2000 : Expr := (Expr.const 1110 [])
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
private abbrev e10050 : Expr := (Expr.app e7919 e9802)
private abbrev e9827 : Expr := (Expr.app e9650 e612)
private abbrev e9828 : Expr := (Expr.app e9827 e7836)
private abbrev e9829 : Expr := (Expr.app e9806 e9828)
private abbrev e9830 : Expr := (Expr.app e9829 e7836)
private abbrev e10066 : Expr := (Expr.app e10065 e9830)
private abbrev e10051 : Expr := (Expr.app e10050 e9830)
private abbrev e9831 : Expr := (Expr.app e9803 e9830)
private abbrev e10067 : Expr := (Expr.app e9831 e7)
private abbrev e10068 : Expr := (Expr.app e10067 e5)
private abbrev e10069 : Expr := (Expr.app e521 e10068)
private abbrev e10070 : Expr := (Expr.lam e1 e10069)
private abbrev e10071 : Expr := (Expr.lam e10058 e10070)
private abbrev e9832 : Expr := (Expr.app e9650 e33)
private abbrev e9833 : Expr := (Expr.app e9832 e5)
private abbrev e9834 : Expr := (Expr.app e9814 e9833)
private abbrev e9835 : Expr := (Expr.app e9834 e5)
private abbrev e9836 : Expr := (Expr.lam e9801 e9835)
private abbrev e9837 : Expr := (Expr.lam e1 e9836)
private abbrev e10072 : Expr := (Expr.app e10071 e9837)
private abbrev e10052 : Expr := (Expr.app e10051 e9837)
private abbrev e10073 : Expr := (Expr.app e9837 e5)
private abbrev e9838 : Expr := (Expr.app e9831 e9837)
private abbrev e10074 : Expr := (Expr.app e9838 e5)
private abbrev e10075 : Expr := (Expr.app e10073 e10074)
private abbrev e10076 : Expr := (Expr.lam e1 e10075)
private abbrev e10098 : Expr := (Expr.app e1878 e4522)
private abbrev e10099 : Expr := (Expr.app e10098 e8793)
private abbrev e9464 : Expr := (Expr.app e4523 e132)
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
private abbrev e10161 : Expr := (Expr.app e1664 e6135)
private abbrev e10162 : Expr := (Expr.app e8989 e5)
private abbrev e10163 : Expr := (Expr.lam e10162 e1667)
private abbrev e10164 : Expr := (Expr.lam e1 e10163)
private abbrev e10205 : Expr := (Expr.app e10204 e10164)
private abbrev e10165 : Expr := (Expr.app e10161 e10164)
private abbrev e10210 : Expr := (Expr.pi e10162 e0)
private abbrev e10211 : Expr := (Expr.pi e1 e10210)
private abbrev e10168 : Expr := (Expr.app e8989 e76)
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
private abbrev e10315 : Expr := (Expr.app e8059 e10283)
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
private abbrev e10425 : Expr := (Expr.pi e2359 e632)
private abbrev e7570 : Expr := (Expr.pi e0 e0)
private abbrev e10430 : Expr := (Expr.pi e0 e7570)
private abbrev e10431 : Expr := (Expr.pi e6401 e1)
private abbrev e8632 : Expr := (Expr.fvar 2 e6401)
private abbrev e6370 : Expr := (Expr.app e388 e4352)
private abbrev e8814 : Expr := (Expr.pi e6370 e1)
private abbrev e8815 : Expr := (Expr.pi e1 e8814)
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
private abbrev e1915 : Expr := (Expr.app e388 e612)
private abbrev e9033 : Expr := (Expr.pi e1915 e1)
private abbrev e9034 : Expr := (Expr.pi e1 e9033)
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
private abbrev e10080 : Expr := (Expr.app e1493 e6792)
private abbrev e10081 : Expr := (Expr.app e7826 e10080)
private abbrev e10082 : Expr := (Expr.app e1496 e6792)
private abbrev e10083 : Expr := (Expr.app e10081 e10082)
private abbrev e10084 : Expr := (Expr.app e1493 e6932)
private abbrev e10485 : Expr := (Expr.app e7826 e10084)
private abbrev e10486 : Expr := (Expr.app e10485 e8)
private abbrev e10487 : Expr := (Expr.pi e7 e10486)
private abbrev e10488 : Expr := (Expr.pi e10084 e10487)
private abbrev e10489 : Expr := (Expr.pi e0 e10488)
private abbrev e10085 : Expr := (Expr.app e7833 e10084)
private abbrev e10490 : Expr := (Expr.app e10485 e10083)
private abbrev e10491 : Expr := (Expr.pi e10083 e10490)
private abbrev e10492 : Expr := (Expr.pi e10084 e10491)
private abbrev e10086 : Expr := (Expr.app e10085 e10083)
private abbrev e10148 : Expr := (Expr.app e1496 e6932)
private abbrev e9052 : Expr := (Expr.app e388 e6932)
private abbrev e10493 : Expr := (Expr.pi e9052 e1)
private abbrev e10494 : Expr := (Expr.pi e1 e10493)
private abbrev e10495 : Expr := (Expr.pi e10148 e10494)
private abbrev e10087 : Expr := (Expr.app e9650 e6932)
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
private abbrev e10088 : Expr := (Expr.app e10087 e5)
private abbrev e10089 : Expr := (Expr.app e10086 e10088)
private abbrev e10090 : Expr := (Expr.app e10089 e5)
private abbrev e10091 : Expr := (Expr.lam e10083 e10090)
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
private abbrev e9962 : Expr := (Expr.app e1838 e6135)
private abbrev e9963 : Expr := (Expr.app e9962 e4522)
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
private abbrev e9965 : Expr := (Expr.app e1855 e6135)
private abbrev e9958 : Expr := (Expr.app e4523 e6135)
private abbrev e10414 : Expr := (Expr.app e41 e9963)
private abbrev e10561 : Expr := (Expr.app e10414 e127)
private abbrev e10562 : Expr := (Expr.pi e10552 e10561)
private abbrev e10563 : Expr := (Expr.pi e9958 e10562)
private abbrev e10564 : Expr := (Expr.pi e8782 e10563)
private abbrev e10565 : Expr := (Expr.pi e1 e10564)
private abbrev e9966 : Expr := (Expr.app e9965 e4522)
private abbrev e10570 : Expr := (Expr.app e4391 e6135)
private abbrev e10573 : Expr := (Expr.app e4396 e6135)
private abbrev e10576 : Expr := (Expr.app e38 e6135)
private abbrev e2048 : Expr := (Expr.const 136 [])
private abbrev e10589 : Expr := (Expr.app e2048 e4352)
private abbrev e10595 : Expr := (Expr.app e10589 e4522)
private abbrev e10596 : Expr := (Expr.app e41 e10595)
private abbrev e10597 : Expr := (Expr.app e10596 e4522)
private abbrev e10598 : Expr := (Expr.pi e8782 e10597)
private abbrev e10590 : Expr := (Expr.app e10589 e7)
private abbrev e10591 : Expr := (Expr.app e41 e10590)
private abbrev e10592 : Expr := (Expr.app e10591 e7)
private abbrev e10593 : Expr := (Expr.pi e330 e10592)
private abbrev e10594 : Expr := (Expr.pi e1 e10593)
private abbrev e2049 : Expr := (Expr.app e2048 e8)
private abbrev e2050 : Expr := (Expr.app e2049 e7)
private abbrev e2051 : Expr := (Expr.app e41 e2050)
private abbrev e2052 : Expr := (Expr.app e2051 e7)
private abbrev e2053 : Expr := (Expr.pi e330 e2052)
private abbrev e2054 : Expr := (Expr.pi e1 e2053)
private abbrev e2055 : Expr := (Expr.pi e1 e2054)
private abbrev e10655 : Expr := (Expr.app e117 e8782)
private abbrev e10695 : Expr := (Expr.pi e8782 e1)
private abbrev e10649 : Expr := (Expr.app e193 e8782)
private abbrev e10696 : Expr := (Expr.pi e10649 e1)
private abbrev e10697 : Expr := (Expr.pi e10696 e1)
private abbrev e10698 : Expr := (Expr.pi e10695 e10697)
private abbrev e10699 : Expr := (Expr.pi e10655 e10698)
private abbrev e10640 : Expr := (Expr.app e1712 e8782)
private abbrev e10700 : Expr := (Expr.pi e1 e331)
private abbrev e10641 : Expr := (Expr.app e2029 e4522)
private abbrev e10642 : Expr := (Expr.app e10640 e10641)
private abbrev e10704 : Expr := (Expr.app e388 e4353)
private abbrev e10705 : Expr := (Expr.pi e10704 e1)
private abbrev e10706 : Expr := (Expr.pi e1 e10705)
private abbrev e10701 : Expr := (Expr.app e8794 e4353)
private abbrev e10707 : Expr := (Expr.app e5229 e4353)
private abbrev e10708 : Expr := (Expr.pi e10707 e1)
private abbrev e10702 : Expr := (Expr.app e10701 e4352)
private abbrev e10601 : Expr := (Expr.app e2038 e4352)
private abbrev e10703 : Expr := (Expr.app e10702 e10601)
private abbrev e10643 : Expr := (Expr.app e8783 e5)
private abbrev e10644 : Expr := (Expr.app e10643 e4353)
private abbrev e10645 : Expr := (Expr.app e10644 e4352)
private abbrev e10646 : Expr := (Expr.app e10645 e10601)
private abbrev e10647 : Expr := (Expr.lam e8782 e10646)
private abbrev e10648 : Expr := (Expr.app e10642 e10647)
private abbrev e10650 : Expr := (Expr.lam e10649 e4352)
private abbrev e10709 : Expr := (Expr.fvar 2 e10649)
private abbrev e10651 : Expr := (Expr.app e10648 e10650)
private abbrev e10652 : Expr := (Expr.app e41 e10651)
private abbrev e10653 : Expr := (Expr.app e10652 e4522)
private abbrev e2072 : Expr := (Expr.const 1134 [])
private abbrev e10710 : Expr := (Expr.pi e10655 e9)
private abbrev e10711 : Expr := (Expr.app e209 e8782)
private abbrev e10712 : Expr := (Expr.app e10711 e133)
private abbrev e10713 : Expr := (Expr.app e10712 e5)
private abbrev e10714 : Expr := (Expr.app e8 e10713)
private abbrev e10715 : Expr := (Expr.pi e8782 e10714)
private abbrev e10716 : Expr := (Expr.app e10711 e128)
private abbrev e10717 : Expr := (Expr.app e10716 e5)
private abbrev e10718 : Expr := (Expr.app e127 e10717)
private abbrev e10719 : Expr := (Expr.pi e10649 e10718)
private abbrev e10720 : Expr := (Expr.pi e10719 e147)
private abbrev e10721 : Expr := (Expr.pi e10715 e10720)
private abbrev e10722 : Expr := (Expr.pi e10655 e10721)
private abbrev e10723 : Expr := (Expr.pi e10710 e10722)
private abbrev e10654 : Expr := (Expr.app e2072 e4522)
private abbrev e10724 : Expr := (Expr.fvar 2 e10655)
private abbrev e10725 : Expr := (Expr.app e10640 e10724)
private abbrev e10726 : Expr := (Expr.app e10725 e10647)
private abbrev e10727 : Expr := (Expr.app e10726 e10650)
private abbrev e10728 : Expr := (Expr.app e41 e10727)
private abbrev e10729 : Expr := (Expr.app e10728 e4522)
private abbrev e10656 : Expr := (Expr.app e10640 e5)
private abbrev e10657 : Expr := (Expr.app e10656 e10647)
private abbrev e10658 : Expr := (Expr.app e10657 e10650)
private abbrev e10659 : Expr := (Expr.app e41 e10658)
private abbrev e10660 : Expr := (Expr.app e10659 e4522)
private abbrev e10661 : Expr := (Expr.lam e10655 e10660)
private abbrev e10730 : Expr := (Expr.app e10661 e10713)
private abbrev e10731 : Expr := (Expr.pi e8782 e10730)
private abbrev e10732 : Expr := (Expr.app e10661 e10717)
private abbrev e10733 : Expr := (Expr.pi e10649 e10732)
private abbrev e10734 : Expr := (Expr.app e10661 e8)
private abbrev e10735 : Expr := (Expr.pi e10733 e10734)
private abbrev e10736 : Expr := (Expr.pi e10731 e10735)
private abbrev e10737 : Expr := (Expr.pi e10655 e10736)
private abbrev e10662 : Expr := (Expr.app e10654 e10661)
private abbrev e10738 : Expr := (Expr.app e10661 e10641)
private abbrev e10739 : Expr := (Expr.pi e10733 e10738)
private abbrev e10740 : Expr := (Expr.pi e10731 e10739)
private abbrev e10663 : Expr := (Expr.app e10662 e10641)
private abbrev e2091 : Expr := (Expr.const 1135 [])
private abbrev e10742 : Expr := (Expr.app e1892 e4353)
private abbrev e10743 : Expr := (Expr.app e10742 e7)
private abbrev e10744 : Expr := (Expr.app e10743 e5)
private abbrev e10745 : Expr := (Expr.app e41 e10744)
private abbrev e10746 : Expr := (Expr.app e10745 e127)
private abbrev e10747 : Expr := (Expr.pi e10704 e10746)
private abbrev e10748 : Expr := (Expr.pi e1 e10747)
private abbrev e10749 : Expr := (Expr.pi e330 e10748)
private abbrev e10750 : Expr := (Expr.pi e1 e10749)
private abbrev e10621 : Expr := (Expr.app e2091 e4353)
private abbrev e8784 : Expr := (Expr.app e8783 e8)
private abbrev e10751 : Expr := (Expr.app e8784 e4353)
private abbrev e10752 : Expr := (Expr.app e10751 e7)
private abbrev e10753 : Expr := (Expr.app e10752 e5)
private abbrev e10754 : Expr := (Expr.app e41 e10753)
private abbrev e10755 : Expr := (Expr.app e10754 e4522)
private abbrev e10756 : Expr := (Expr.pi e10704 e10755)
private abbrev e10757 : Expr := (Expr.pi e1 e10756)
private abbrev e10758 : Expr := (Expr.pi e8782 e10757)
private abbrev e10664 : Expr := (Expr.app e10621 e4522)
private abbrev e10759 : Expr := (Expr.app e10701 e7)
private abbrev e10760 : Expr := (Expr.app e10759 e5)
private abbrev e10761 : Expr := (Expr.app e41 e10760)
private abbrev e10762 : Expr := (Expr.app e10761 e4522)
private abbrev e10763 : Expr := (Expr.pi e10704 e10762)
private abbrev e10764 : Expr := (Expr.pi e1 e10763)
private abbrev e10685 : Expr := (Expr.app e10664 e8793)
private abbrev e10765 : Expr := (Expr.app e10702 e5)
private abbrev e10766 : Expr := (Expr.app e41 e10765)
private abbrev e10767 : Expr := (Expr.app e10766 e4522)
private abbrev e10768 : Expr := (Expr.pi e10707 e10767)
private abbrev e10686 : Expr := (Expr.app e10685 e4352)
private abbrev e10769 : Expr := (Expr.app e41 e10703)
private abbrev e10770 : Expr := (Expr.app e10769 e4522)
private abbrev e10687 : Expr := (Expr.app e10686 e10601)
private abbrev e10771 : Expr := (Expr.pi e8782 e10770)
private abbrev e10688 : Expr := (Expr.lam e8782 e10687)
private abbrev e10741 : Expr := (Expr.fvar 3 e8782)
private abbrev e10772 : Expr := (Expr.app e10712 e10741)
private abbrev e10774 : Expr := (Expr.app e10640 e10772)
private abbrev e10775 : Expr := (Expr.app e10774 e10647)
private abbrev e10776 : Expr := (Expr.app e10775 e10650)
private abbrev e10777 : Expr := (Expr.app e41 e10776)
private abbrev e10778 : Expr := (Expr.app e10777 e4522)
private abbrev e10773 : Expr := (Expr.app e10661 e10772)
private abbrev e10779 : Expr := (Expr.app e4391 e10776)
private abbrev e10780 : Expr := (Expr.app e10779 e4522)
private abbrev e10781 : Expr := (Expr.app e4391 e10703)
private abbrev e10782 : Expr := (Expr.app e10781 e4522)
private abbrev e10783 : Expr := (Expr.app e4396 e10703)
private abbrev e10784 : Expr := (Expr.app e10783 e4522)
private abbrev e10785 : Expr := (Expr.app e4396 e10776)
private abbrev e10786 : Expr := (Expr.app e10785 e4522)
private abbrev e10787 : Expr := (Expr.app e38 e10776)
private abbrev e10788 : Expr := (Expr.app e10787 e4522)
private abbrev e10789 : Expr := (Expr.app e38 e10703)
private abbrev e10790 : Expr := (Expr.app e10789 e4522)
private abbrev e10791 : Expr := (Expr.app e9636 e4353)
private abbrev e10792 : Expr := (Expr.app e10791 e4352)
private abbrev e10793 : Expr := (Expr.app e10792 e10601)
private abbrev e10794 : Expr := (Expr.app e9656 e4353)
private abbrev e10795 : Expr := (Expr.app e1494 e4353)
private abbrev e10796 : Expr := (Expr.app e10795 e9650)
private abbrev e10797 : Expr := (Expr.app e10796 e7)
private abbrev e10798 : Expr := (Expr.app e10797 e5)
private abbrev e10799 : Expr := (Expr.lam e10704 e10798)
private abbrev e10800 : Expr := (Expr.lam e1 e10799)
private abbrev e10801 : Expr := (Expr.app e10800 e4352)
private abbrev e10802 : Expr := (Expr.app e10796 e4352)
private abbrev e10803 : Expr := (Expr.app e10802 e5)
private abbrev e10804 : Expr := (Expr.lam e10707 e10803)
private abbrev e10805 : Expr := (Expr.app e10804 e10601)
private abbrev e10806 : Expr := (Expr.app e10802 e10601)
private abbrev e10807 : Expr := (Expr.app e9670 e4353)
private abbrev e10808 : Expr := (Expr.app e10807 e9650)
private abbrev e10809 : Expr := (Expr.app e10808 e4352)
private abbrev e10810 : Expr := (Expr.app e10809 e10601)
private abbrev e10811 : Expr := (Expr.app e9683 e4353)
private abbrev e10812 : Expr := (Expr.app e9678 e4353)
private abbrev e10813 : Expr := (Expr.app e10812 e5)
private abbrev e10814 : Expr := (Expr.proj 7 0 e10813)
private abbrev e10815 : Expr := (Expr.lam e9677 e10814)
private abbrev e10816 : Expr := (Expr.app e10815 e9650)
private abbrev e10817 : Expr := (Expr.app e10812 e9650)
private abbrev e10818 : Expr := (Expr.proj 7 0 e10817)
private abbrev e10819 : Expr := (Expr.app e10818 e4352)
private abbrev e10820 : Expr := (Expr.app e10819 e10601)
private abbrev e10821 : Expr := (Expr.app e9796 e4353)
private abbrev e10822 : Expr := (Expr.app e10821 e9650)
private abbrev e10823 : Expr := (Expr.app e9822 e4353)
private abbrev e10824 : Expr := (Expr.app e9819 e4353)
private abbrev e10825 : Expr := (Expr.lam e9677 e10824)
private abbrev e10826 : Expr := (Expr.app e10825 e9650)
private abbrev e10827 : Expr := (Expr.app e9838 e4353)
private abbrev e10828 : Expr := (Expr.app e10052 e4352)
private abbrev e10829 : Expr := (Expr.app e10076 e4352)
private abbrev e10830 : Expr := (Expr.app e9837 e4352)
private abbrev e10831 : Expr := (Expr.app e9838 e4352)
private abbrev e10832 : Expr := (Expr.app e10830 e10831)
private abbrev e10833 : Expr := (Expr.app e7833 e10519)
private abbrev e10834 : Expr := (Expr.app e10833 e10429)
private abbrev e10835 : Expr := (Expr.app e9650 e4353)
private abbrev e10836 : Expr := (Expr.app e10835 e5)
private abbrev e10837 : Expr := (Expr.app e10834 e10836)
private abbrev e10838 : Expr := (Expr.app e10837 e5)
private abbrev e10839 : Expr := (Expr.lam e10429 e10838)
private abbrev e10840 : Expr := (Expr.app e10839 e10831)
private abbrev e10841 : Expr := (Expr.app e10835 e10831)
private abbrev e10842 : Expr := (Expr.app e10834 e10841)
private abbrev e10843 : Expr := (Expr.app e10842 e10831)
private abbrev e10844 : Expr := (Expr.app e10841 e4352)
private abbrev e10845 : Expr := (Expr.app e10844 e10601)
private abbrev e10846 : Expr := (Expr.app e10099 e4353)
private abbrev e10847 : Expr := (Expr.app e10846 e10831)
private abbrev e10848 : Expr := (Expr.app e10847 e4352)
private abbrev e10849 : Expr := (Expr.app e10848 e10601)
private abbrev e10850 : Expr := (Expr.app e10146 e4353)
private abbrev e10851 : Expr := (Expr.app e1670 e4353)
private abbrev e10852 : Expr := (Expr.app e10851 e5)
private abbrev e10853 : Expr := (Expr.app e10852 e10140)
private abbrev e10854 : Expr := (Expr.app e10853 e8)
private abbrev e10855 : Expr := (Expr.lam e10704 e10854)
private abbrev e10856 : Expr := (Expr.lam e1 e10855)
private abbrev e10857 : Expr := (Expr.lam e10527 e10856)
private abbrev e10858 : Expr := (Expr.app e10857 e10831)
private abbrev e10859 : Expr := (Expr.app e10853 e10831)
private abbrev e10860 : Expr := (Expr.lam e10704 e10859)
private abbrev e10861 : Expr := (Expr.lam e1 e10860)
private abbrev e10862 : Expr := (Expr.app e10861 e4352)
private abbrev e10863 : Expr := (Expr.app e1664 e4352)
private abbrev e6150 : Expr := (Expr.app e5229 e5)
private abbrev e10864 : Expr := (Expr.lam e6150 e1667)
private abbrev e10865 : Expr := (Expr.lam e1 e10864)
private abbrev e10866 : Expr := (Expr.app e10863 e10865)
private abbrev e10867 : Expr := (Expr.app e10866 e4353)
private abbrev e10868 : Expr := (Expr.app e10867 e5)
private abbrev e10869 : Expr := (Expr.app e5229 e76)
private abbrev e8566 : Expr := (Expr.app e4523 e4352)
private abbrev e10870 : Expr := (Expr.app e1712 e8566)
private abbrev e10871 : Expr := (Expr.app e8843 e4352)
private abbrev e10872 : Expr := (Expr.app e10870 e10871)
private abbrev e10873 : Expr := (Expr.app e1838 e4352)
private abbrev e10874 : Expr := (Expr.app e10873 e4522)
private abbrev e10875 : Expr := (Expr.app e1056 e10874)
private abbrev e10876 : Expr := (Expr.app e1855 e4352)
private abbrev e10877 : Expr := (Expr.app e10876 e4522)
private abbrev e10878 : Expr := (Expr.app e10877 e127)
private abbrev e10879 : Expr := (Expr.app e10878 e8793)
private abbrev e10880 : Expr := (Expr.app e10879 e5)
private abbrev e10881 : Expr := (Expr.app e10880 e8)
private abbrev e10882 : Expr := (Expr.app e10875 e10881)
private abbrev e10883 : Expr := (Expr.lam e8566 e10882)
private abbrev e10884 : Expr := (Expr.app e10872 e10883)
private abbrev e10885 : Expr := (Expr.app e193 e8566)
private abbrev e10886 : Expr := (Expr.lam e10885 e4352)
private abbrev e10887 : Expr := (Expr.app e10884 e10886)
private abbrev e10888 : Expr := (Expr.lam e1674 e10887)
private abbrev e10889 : Expr := (Expr.lam e10869 e10888)
private abbrev e10890 : Expr := (Expr.lam e1 e10889)
private abbrev e10891 : Expr := (Expr.app e10868 e10890)
private abbrev e10892 : Expr := (Expr.app e10891 e10831)
private abbrev e10893 : Expr := (Expr.lam e10707 e10892)
private abbrev e10894 : Expr := (Expr.app e10893 e10601)
private abbrev e10895 : Expr := (Expr.app e10867 e10601)
private abbrev e10896 : Expr := (Expr.app e10895 e10890)
private abbrev e10897 : Expr := (Expr.app e10896 e10831)
private abbrev e10898 : Expr := (Expr.app e10203 e4352)
private abbrev e10899 : Expr := (Expr.app e10898 e10865)
private abbrev e10900 : Expr := (Expr.app e10899 e4353)
private abbrev e10901 : Expr := (Expr.app e10900 e10601)
private abbrev e10902 : Expr := (Expr.app e10901 e10890)
private abbrev e10903 : Expr := (Expr.app e10902 e10831)
private abbrev e10904 : Expr := (Expr.pi e6150 e0)
private abbrev e10905 : Expr := (Expr.pi e1 e10904)
private abbrev e10906 : Expr := (Expr.pi e10869 e1508)
private abbrev e10907 : Expr := (Expr.pi e1 e10906)
private abbrev e10908 : Expr := (Expr.pi e6150 e851)
private abbrev e10909 : Expr := (Expr.lam e1 e10908)
private abbrev e10910 : Expr := (Expr.app e7988 e10909)
private abbrev e10911 : Expr := (Expr.app e10910 e8)
private abbrev e8317 : Expr := (Expr.app e5229 e612)
private abbrev e10912 : Expr := (Expr.app e1552 e4353)
private abbrev e5248 : Expr := (Expr.app e30 e4353)
private abbrev e5252 : Expr := (Expr.app e5248 e5)
private abbrev e10913 : Expr := (Expr.app e1561 e8317)
private abbrev e10914 : Expr := (Expr.app e10913 e127)
private abbrev e10915 : Expr := (Expr.app e5248 e8)
private abbrev e10916 : Expr := (Expr.app e10914 e10915)
private abbrev e10917 : Expr := (Expr.app e10916 e7)
private abbrev e10918 : Expr := (Expr.pi e10917 e190)
private abbrev e10919 : Expr := (Expr.pi e1556 e10918)
private abbrev e10920 : Expr := (Expr.lam e5252 e10919)
private abbrev e10921 : Expr := (Expr.lam e1 e10920)
private abbrev e10922 : Expr := (Expr.app e10912 e10921)
private abbrev e10923 : Expr := (Expr.app e10922 e612)
private abbrev e10924 : Expr := (Expr.app e10923 e5)
private abbrev e7249 : Expr := (Expr.app e986 e4353)
private abbrev e10925 : Expr := (Expr.app e10913 e7)
private abbrev e10926 : Expr := (Expr.app e5248 e4353)
private abbrev e10927 : Expr := (Expr.app e10925 e10926)
private abbrev e10928 : Expr := (Expr.app e1534 e4353)
private abbrev e10929 : Expr := (Expr.app e10927 e10928)
private abbrev e10930 : Expr := (Expr.pi e10929 e190)
private abbrev e10931 : Expr := (Expr.app e1578 e10930)
private abbrev e10932 : Expr := (Expr.app e1613 e4353)
private abbrev e10933 : Expr := (Expr.app e10932 e5)
private abbrev e10934 : Expr := (Expr.app e10931 e10933)
private abbrev e10935 : Expr := (Expr.lam e7249 e10934)
private abbrev e10936 : Expr := (Expr.app e10924 e10935)
private abbrev e10937 : Expr := (Expr.app e5248 e100)
private abbrev e10938 : Expr := (Expr.app e10914 e10937)
private abbrev e10939 : Expr := (Expr.app e728 e4353)
private abbrev e10940 : Expr := (Expr.app e10939 e8)
private abbrev e10941 : Expr := (Expr.app e10940 e7)
private abbrev e10942 : Expr := (Expr.app e10938 e10941)
private abbrev e10943 : Expr := (Expr.pi e10942 e190)
private abbrev e10944 : Expr := (Expr.app e1578 e10943)
private abbrev e10945 : Expr := (Expr.app e10944 e1629)
private abbrev e10946 : Expr := (Expr.lam e1619 e10945)
private abbrev e10947 : Expr := (Expr.lam e5252 e10946)
private abbrev e10948 : Expr := (Expr.lam e1 e10947)
private abbrev e10949 : Expr := (Expr.app e10936 e10948)
private abbrev e10950 : Expr := (Expr.app e10949 e1637)
private abbrev e10951 : Expr := (Expr.app e1646 e8317)
private abbrev e10952 : Expr := (Expr.app e10951 e5)
private abbrev e10953 : Expr := (Expr.app e10950 e10952)
private abbrev e10954 : Expr := (Expr.app e10193 e10953)
private abbrev e10955 : Expr := (Expr.lam e8317 e10954)
private abbrev e10956 : Expr := (Expr.app e10911 e10955)
private abbrev e10957 : Expr := (Expr.lam e10869 e237)
private abbrev e10958 : Expr := (Expr.lam e1 e10957)
private abbrev e10959 : Expr := (Expr.app e10956 e10958)
private abbrev e10960 : Expr := (Expr.app e10959 e7)
private abbrev e10961 : Expr := (Expr.lam e10907 e10960)
private abbrev e10962 : Expr := (Expr.lam e6150 e10961)
private abbrev e10963 : Expr := (Expr.lam e1 e10962)
private abbrev e10964 : Expr := (Expr.lam e10905 e10963)
private abbrev e10965 : Expr := (Expr.app e10964 e10865)
private abbrev e10966 : Expr := (Expr.app e10865 e33)
private abbrev e10967 : Expr := (Expr.app e10966 e5)
private abbrev e10968 : Expr := (Expr.pi e10869 e10967)
private abbrev e10969 : Expr := (Expr.pi e1 e10968)
private abbrev e10970 : Expr := (Expr.app e10865 e7)
private abbrev e10971 : Expr := (Expr.app e10970 e5)
private abbrev e10972 : Expr := (Expr.pi e6150 e10971)
private abbrev e10973 : Expr := (Expr.lam e1 e10972)
private abbrev e10974 : Expr := (Expr.app e7988 e10973)
private abbrev e10975 : Expr := (Expr.app e10974 e8)
private abbrev e10976 : Expr := (Expr.app e10865 e612)
private abbrev e10977 : Expr := (Expr.app e10976 e5)
private abbrev e10978 : Expr := (Expr.app e10192 e10977)
private abbrev e10979 : Expr := (Expr.app e10978 e10953)
private abbrev e10980 : Expr := (Expr.lam e8317 e10979)
private abbrev e10981 : Expr := (Expr.app e10975 e10980)
private abbrev e10982 : Expr := (Expr.app e10981 e10958)
private abbrev e10983 : Expr := (Expr.app e10982 e7)
private abbrev e10984 : Expr := (Expr.lam e10969 e10983)
private abbrev e10985 : Expr := (Expr.lam e6150 e10984)
private abbrev e10986 : Expr := (Expr.lam e1 e10985)
private abbrev e10987 : Expr := (Expr.app e10986 e4353)
private abbrev e10988 : Expr := (Expr.app e10974 e4353)
private abbrev e10989 : Expr := (Expr.app e10988 e10980)
private abbrev e10990 : Expr := (Expr.app e10989 e10958)
private abbrev e10991 : Expr := (Expr.app e10990 e7)
private abbrev e10992 : Expr := (Expr.lam e10969 e10991)
private abbrev e10993 : Expr := (Expr.lam e10707 e10992)
private abbrev e10994 : Expr := (Expr.app e10993 e10601)
private abbrev e10995 : Expr := (Expr.app e10990 e10601)
private abbrev e10996 : Expr := (Expr.lam e10969 e10995)
private abbrev e10997 : Expr := (Expr.app e10996 e10890)
private abbrev e10998 : Expr := (Expr.app e10890 e7)
private abbrev e10999 : Expr := (Expr.app e10998 e5)
private abbrev e11000 : Expr := (Expr.lam e10869 e10999)
private abbrev e11001 : Expr := (Expr.lam e1 e11000)
private abbrev e11002 : Expr := (Expr.app e10989 e11001)
private abbrev e11003 : Expr := (Expr.app e11002 e10601)
private abbrev e11004 : Expr := (Expr.app e11003 e10831)
private abbrev e11005 : Expr := (Expr.app e8059 e10973)
private abbrev e11006 : Expr := (Expr.app e11005 e4353)
private abbrev e11007 : Expr := (Expr.app e11006 e10980)
private abbrev e11008 : Expr := (Expr.app e11007 e11001)
private abbrev e11009 : Expr := (Expr.app e11008 e10601)
private abbrev e11010 : Expr := (Expr.app e11009 e10831)
private abbrev e11011 : Expr := (Expr.app e10973 e612)
private abbrev e11012 : Expr := (Expr.app e10973 e76)
private abbrev e11013 : Expr := (Expr.pi e1 e11012)
private abbrev e11014 : Expr := (Expr.app e7825 e10973)
private abbrev e11015 : Expr := (Expr.app e11014 e7)
private abbrev e11016 : Expr := (Expr.app e10973 e5)
private abbrev e11017 : Expr := (Expr.lam e11016 e216)
private abbrev e11018 : Expr := (Expr.lam e1 e11017)
private abbrev e11019 : Expr := (Expr.app e11015 e11018)
private abbrev e11020 : Expr := (Expr.app e11019 e8)
private abbrev e11021 : Expr := (Expr.lam e11013 e11020)
private abbrev e11022 : Expr := (Expr.lam e11011 e11021)
private abbrev e11023 : Expr := (Expr.lam e1 e11022)
private abbrev e11024 : Expr := (Expr.app e11023 e4353)
private abbrev e11025 : Expr := (Expr.app e11019 e4353)
private abbrev e11026 : Expr := (Expr.lam e11013 e11025)
private abbrev e11027 : Expr := (Expr.lam e11011 e11026)
private abbrev e11028 : Expr := (Expr.app e11027 e10980)
private abbrev e11029 : Expr := (Expr.app e11014 e10980)
private abbrev e11030 : Expr := (Expr.app e11029 e11018)
private abbrev e11031 : Expr := (Expr.app e11030 e4353)
private abbrev e11032 : Expr := (Expr.lam e11013 e11031)
private abbrev e11033 : Expr := (Expr.app e11032 e11001)
private abbrev e11034 : Expr := (Expr.app e11001 e7)
private abbrev e11035 : Expr := (Expr.lam e11016 e11034)
private abbrev e11036 : Expr := (Expr.lam e1 e11035)
private abbrev e11037 : Expr := (Expr.app e11029 e11036)
private abbrev e11038 : Expr := (Expr.app e11037 e4353)
private abbrev e11039 : Expr := (Expr.app e7919 e10973)
private abbrev e11040 : Expr := (Expr.app e11039 e10980)
private abbrev e11041 : Expr := (Expr.app e11040 e11036)
private abbrev e11042 : Expr := (Expr.app e11041 e4352)
private abbrev e11043 : Expr := (Expr.app e10973 e33)
private abbrev e11044 : Expr := (Expr.pi e11016 e11043)
private abbrev e11045 : Expr := (Expr.pi e1 e11044)
private abbrev e11046 : Expr := (Expr.app e11014 e8)
private abbrev e11047 : Expr := (Expr.app e11046 e7)
private abbrev e11048 : Expr := (Expr.app e11047 e5)
private abbrev e11049 : Expr := (Expr.app e521 e11048)
private abbrev e11050 : Expr := (Expr.lam e1 e11049)
private abbrev e11051 : Expr := (Expr.lam e11045 e11050)
private abbrev e11052 : Expr := (Expr.lam e11011 e11051)
private abbrev e11053 : Expr := (Expr.app e11052 e10980)
private abbrev e11054 : Expr := (Expr.app e11029 e7)
private abbrev e11055 : Expr := (Expr.app e11054 e5)
private abbrev e11056 : Expr := (Expr.app e521 e11055)
private abbrev e11057 : Expr := (Expr.lam e1 e11056)
private abbrev e11058 : Expr := (Expr.lam e11045 e11057)
private abbrev e11059 : Expr := (Expr.app e11058 e11036)
private abbrev e11060 : Expr := (Expr.app e11036 e5)
private abbrev e11061 : Expr := (Expr.app e11037 e5)
private abbrev e11062 : Expr := (Expr.app e11060 e11061)
private abbrev e11063 : Expr := (Expr.lam e1 e11062)
private abbrev e11064 : Expr := (Expr.app e11063 e4352)
private abbrev e11065 : Expr := (Expr.app e11036 e4352)
private abbrev e11066 : Expr := (Expr.app e11037 e4352)
private abbrev e11067 : Expr := (Expr.app e11065 e11066)
private abbrev e11068 : Expr := (Expr.app e10973 e4352)
private abbrev e11069 : Expr := (Expr.app e11001 e4352)
private abbrev e11070 : Expr := (Expr.lam e11068 e11069)
private abbrev e11071 : Expr := (Expr.app e11070 e11066)
private abbrev e11072 : Expr := (Expr.app e10890 e4352)
private abbrev e11073 : Expr := (Expr.app e11072 e5)
private abbrev e11074 : Expr := (Expr.lam e10707 e11073)
private abbrev e11075 : Expr := (Expr.app e11074 e10601)
private abbrev e11076 : Expr := (Expr.app e11072 e10601)
private abbrev e11077 : Expr := (Expr.app e10877 e4352)
private abbrev e11078 : Expr := (Expr.app e11077 e8793)
private abbrev e11079 : Expr := (Expr.app e11078 e5)
private abbrev e11080 : Expr := (Expr.app e11079 e8)
private abbrev e11081 : Expr := (Expr.app e10875 e11080)
private abbrev e11082 : Expr := (Expr.lam e8566 e11081)
private abbrev e11083 : Expr := (Expr.app e10872 e11082)
private abbrev e11084 : Expr := (Expr.app e11083 e10886)
private abbrev e11085 : Expr := (Expr.lam e10527 e11084)
private abbrev e11086 : Expr := (Expr.lam e10707 e11085)
private abbrev e11087 : Expr := (Expr.app e11086 e10601)
private abbrev e11088 : Expr := (Expr.app e11079 e10601)
private abbrev e11089 : Expr := (Expr.app e10875 e11088)
private abbrev e11090 : Expr := (Expr.lam e8566 e11089)
private abbrev e11091 : Expr := (Expr.app e10872 e11090)
private abbrev e11092 : Expr := (Expr.app e11091 e10886)
private abbrev e11093 : Expr := (Expr.lam e10527 e11092)
private abbrev e11094 : Expr := (Expr.app e11093 e10831)
private abbrev e11095 : Expr := (Expr.proj 7 0 e10831)
private abbrev e11096 : Expr := (Expr.app e11095 e10874)
private abbrev e11097 : Expr := (Expr.app e11096 e11088)
private abbrev e11098 : Expr := (Expr.lam e8566 e11097)
private abbrev e11099 : Expr := (Expr.app e10872 e11098)
private abbrev e11100 : Expr := (Expr.app e11099 e10886)
private abbrev e11101 : Expr := (Expr.app e9704 e8566)
private abbrev e11102 : Expr := (Expr.app e11101 e10871)
private abbrev e11103 : Expr := (Expr.app e11102 e11098)
private abbrev e11104 : Expr := (Expr.app e11103 e10886)
private abbrev e11105 : Expr := (Expr.app e9704 e8782)
private abbrev e11106 : Expr := (Expr.app e11105 e10772)
private abbrev e11107 : Expr := (Expr.app e11106 e10647)
private abbrev e11108 : Expr := (Expr.app e11107 e10650)
private abbrev e11109 : Expr := (Expr.app e9719 e8782)
private abbrev e11110 : Expr := (Expr.app e202 e8782)
private abbrev e11111 : Expr := (Expr.pi e11110 e1)
private abbrev e11112 : Expr := (Expr.lam e122 e11111)
private abbrev e11113 : Expr := (Expr.app e4584 e11112)
private abbrev e11114 : Expr := (Expr.app e1690 e8782)
private abbrev e11115 : Expr := (Expr.app e11114 e8)
private abbrev e11116 : Expr := (Expr.app e11113 e11115)
private abbrev e11117 : Expr := (Expr.app e11116 e5)
private abbrev e11118 : Expr := (Expr.app e11117 e7)
private abbrev e11119 : Expr := (Expr.app e1702 e8782)
private abbrev e11120 : Expr := (Expr.app e11119 e8)
private abbrev e11121 : Expr := (Expr.app e11118 e11120)
private abbrev e11122 : Expr := (Expr.lam e10696 e11121)
private abbrev e11123 : Expr := (Expr.lam e10695 e11122)
private abbrev e11124 : Expr := (Expr.lam e10655 e11123)
private abbrev e11125 : Expr := (Expr.app e11124 e10772)
private abbrev e11126 : Expr := (Expr.app e11114 e10772)
private abbrev e11127 : Expr := (Expr.app e11113 e11126)
private abbrev e11128 : Expr := (Expr.app e11127 e5)
private abbrev e11129 : Expr := (Expr.app e11128 e7)
private abbrev e11130 : Expr := (Expr.app e11119 e10772)
private abbrev e11131 : Expr := (Expr.app e11129 e11130)
private abbrev e11132 : Expr := (Expr.lam e10696 e11131)
private abbrev e11133 : Expr := (Expr.lam e10695 e11132)
private abbrev e11134 : Expr := (Expr.app e11133 e10647)
private abbrev e11135 : Expr := (Expr.app e11128 e10647)
private abbrev e11136 : Expr := (Expr.app e11135 e11130)
private abbrev e11137 : Expr := (Expr.lam e10696 e11136)
private abbrev e11138 : Expr := (Expr.app e11137 e10650)
private abbrev e11139 : Expr := (Expr.app e11127 e10650)
private abbrev e11140 : Expr := (Expr.app e11139 e10647)
private abbrev e11141 : Expr := (Expr.app e11140 e11130)
private abbrev e11142 : Expr := (Expr.app e9719 e8566)
private abbrev e11143 : Expr := (Expr.app e117 e8566)
private abbrev e11144 : Expr := (Expr.pi e8566 e1)
private abbrev e11145 : Expr := (Expr.pi e10885 e1)
private abbrev e11146 : Expr := (Expr.app e202 e8566)
private abbrev e11147 : Expr := (Expr.pi e11146 e1)
private abbrev e11148 : Expr := (Expr.lam e122 e11147)
private abbrev e11149 : Expr := (Expr.app e4584 e11148)
private abbrev e11150 : Expr := (Expr.app e1690 e8566)
private abbrev e11151 : Expr := (Expr.app e11150 e8)
private abbrev e11152 : Expr := (Expr.app e11149 e11151)
private abbrev e11153 : Expr := (Expr.app e11152 e5)
private abbrev e11154 : Expr := (Expr.app e11153 e7)
private abbrev e11155 : Expr := (Expr.app e1702 e8566)
private abbrev e11156 : Expr := (Expr.app e11155 e8)
private abbrev e11157 : Expr := (Expr.app e11154 e11156)
private abbrev e11158 : Expr := (Expr.lam e11145 e11157)
private abbrev e11159 : Expr := (Expr.lam e11144 e11158)
private abbrev e11160 : Expr := (Expr.lam e11143 e11159)
private abbrev e11161 : Expr := (Expr.app e11160 e10871)
private abbrev e11162 : Expr := (Expr.app e11150 e10871)
private abbrev e11163 : Expr := (Expr.app e11149 e11162)
private abbrev e11164 : Expr := (Expr.app e11163 e5)
private abbrev e11165 : Expr := (Expr.app e11164 e7)
private abbrev e11166 : Expr := (Expr.app e11155 e10871)
private abbrev e11167 : Expr := (Expr.app e11165 e11166)
private abbrev e11168 : Expr := (Expr.lam e11145 e11167)
private abbrev e11169 : Expr := (Expr.lam e11144 e11168)
private abbrev e11170 : Expr := (Expr.app e11169 e11098)
private abbrev e11171 : Expr := (Expr.app e11164 e11098)
private abbrev e11172 : Expr := (Expr.app e11171 e11166)
private abbrev e11173 : Expr := (Expr.lam e11145 e11172)
private abbrev e11174 : Expr := (Expr.app e11173 e10886)
private abbrev e11175 : Expr := (Expr.app e11163 e10886)
private abbrev e11176 : Expr := (Expr.app e11175 e11098)
private abbrev e11177 : Expr := (Expr.app e11176 e11166)
private abbrev e11178 : Expr := (Expr.app e4650 e11148)
private abbrev e11179 : Expr := (Expr.app e11178 e11162)
private abbrev e11180 : Expr := (Expr.app e11179 e10886)
private abbrev e11181 : Expr := (Expr.app e11180 e11098)
private abbrev e11182 : Expr := (Expr.app e11181 e11166)
private abbrev e11183 : Expr := (Expr.app e4650 e11112)
private abbrev e11184 : Expr := (Expr.app e11183 e11126)
private abbrev e11185 : Expr := (Expr.app e11184 e10650)
private abbrev e11186 : Expr := (Expr.app e11185 e10647)
private abbrev e11187 : Expr := (Expr.app e11186 e11130)
private abbrev e11188 : Expr := (Expr.app e11112 e128)
private abbrev e11189 : Expr := (Expr.app e11112 e133)
private abbrev e11190 : Expr := (Expr.app e1592 e11112)
private abbrev e11191 : Expr := (Expr.app e11190 e7)
private abbrev e11192 : Expr := (Expr.app e11191 e5)
private abbrev e11193 : Expr := (Expr.app e11192 e8)
private abbrev e11194 : Expr := (Expr.lam e11189 e11193)
private abbrev e11195 : Expr := (Expr.lam e11188 e11194)
private abbrev e11196 : Expr := (Expr.lam e122 e11195)
private abbrev e11197 : Expr := (Expr.app e11196 e11126)
private abbrev e11198 : Expr := (Expr.app e11192 e11126)
private abbrev e11199 : Expr := (Expr.lam e11189 e11198)
private abbrev e11200 : Expr := (Expr.lam e11188 e11199)
private abbrev e11201 : Expr := (Expr.app e11200 e10650)
private abbrev e11202 : Expr := (Expr.app e11190 e10650)
private abbrev e11203 : Expr := (Expr.app e11202 e5)
private abbrev e11204 : Expr := (Expr.app e11203 e11126)
private abbrev e11205 : Expr := (Expr.lam e11189 e11204)
private abbrev e11206 : Expr := (Expr.app e11205 e10647)
private abbrev e11207 : Expr := (Expr.app e11202 e10647)
private abbrev e11208 : Expr := (Expr.app e11207 e11126)
private abbrev e11209 : Expr := (Expr.app e1689 e8782)
private abbrev e11210 : Expr := (Expr.app e11209 e10772)
private abbrev e11211 : Expr := (Expr.lam e10655 e1687)
private abbrev e11212 : Expr := (Expr.app e11211 e10772)
private abbrev e11213 : Expr := (Expr.proj 162 0 e10772)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e11214 : Expr := (Expr.app e4679 e11112)
private abbrev e11215 : Expr := (Expr.app e11214 e10650)
private abbrev e11216 : Expr := (Expr.app e11215 e10647)
private abbrev e11217 : Expr := (Expr.lam e11189 e5)
private abbrev e11218 : Expr := (Expr.lam e11188 e11217)
private abbrev e11219 : Expr := (Expr.app e11218 e10650)
private abbrev e11220 : Expr := (Expr.app e11217 e10647)
private abbrev e11221 : Expr := (Expr.app e10647 e11130)
private abbrev e11222 : Expr := (Expr.app e8783 e11130)
private abbrev e11223 : Expr := (Expr.app e11222 e4353)
private abbrev e11224 : Expr := (Expr.app e11223 e4352)
private abbrev e11225 : Expr := (Expr.app e11224 e10601)
private abbrev e11226 : Expr := (Expr.app e11148 e128)
private abbrev e11227 : Expr := (Expr.app e11148 e133)
private abbrev e11228 : Expr := (Expr.app e1592 e11148)
private abbrev e11229 : Expr := (Expr.app e11228 e7)
private abbrev e11230 : Expr := (Expr.app e11229 e5)
private abbrev e11231 : Expr := (Expr.app e11230 e8)
private abbrev e11232 : Expr := (Expr.lam e11227 e11231)
private abbrev e11233 : Expr := (Expr.lam e11226 e11232)
private abbrev e11234 : Expr := (Expr.lam e122 e11233)
private abbrev e11235 : Expr := (Expr.app e11234 e11162)
private abbrev e11236 : Expr := (Expr.app e11230 e11162)
private abbrev e11237 : Expr := (Expr.lam e11227 e11236)
private abbrev e11238 : Expr := (Expr.lam e11226 e11237)
private abbrev e11239 : Expr := (Expr.app e11238 e10886)
private abbrev e11240 : Expr := (Expr.app e11228 e10886)
private abbrev e11241 : Expr := (Expr.app e11240 e5)
private abbrev e11242 : Expr := (Expr.app e11241 e11162)
private abbrev e11243 : Expr := (Expr.lam e11227 e11242)
private abbrev e11244 : Expr := (Expr.app e11243 e11098)
private abbrev e11245 : Expr := (Expr.app e11240 e11098)
private abbrev e11246 : Expr := (Expr.app e11245 e11162)
private abbrev e11247 : Expr := (Expr.app e11246 e11166)
private abbrev e11248 : Expr := (Expr.app e9635 e11130)
private abbrev e11249 : Expr := (Expr.app e11248 e4353)
private abbrev e11250 : Expr := (Expr.app e11249 e4352)
private abbrev e11251 : Expr := (Expr.app e11250 e10601)
private abbrev e11252 : Expr := (Expr.app e9648 e11130)
private abbrev e11253 : Expr := (Expr.app e9640 e11130)
private abbrev e11254 : Expr := (Expr.app e1495 e11253)
private abbrev e11255 : Expr := (Expr.app e11254 e7)
private abbrev e11256 : Expr := (Expr.app e11255 e5)
private abbrev e11257 : Expr := (Expr.lam e741 e11256)
private abbrev e11258 : Expr := (Expr.lam e1 e11257)
private abbrev e11259 : Expr := (Expr.lam e1 e11258)
private abbrev e11260 : Expr := (Expr.app e11259 e4353)
private abbrev e11261 : Expr := (Expr.app e10795 e11253)
private abbrev e11262 : Expr := (Expr.app e11261 e7)
private abbrev e11263 : Expr := (Expr.app e11262 e5)
private abbrev e11264 : Expr := (Expr.lam e10704 e11263)
private abbrev e11265 : Expr := (Expr.lam e1 e11264)
private abbrev e11266 : Expr := (Expr.app e11265 e4352)
private abbrev e11267 : Expr := (Expr.app e11261 e4352)
private abbrev e11268 : Expr := (Expr.app e11267 e5)
private abbrev e11269 : Expr := (Expr.lam e10707 e11268)
private abbrev e11270 : Expr := (Expr.app e11269 e10601)
private abbrev e11271 : Expr := (Expr.app e11267 e10601)
private abbrev e11272 : Expr := (Expr.app e10807 e11253)
private abbrev e11273 : Expr := (Expr.app e11272 e4352)
private abbrev e11274 : Expr := (Expr.app e11273 e10601)
private abbrev e11275 : Expr := (Expr.app e10815 e11253)
private abbrev e11276 : Expr := (Expr.app e10812 e11253)
private abbrev e11277 : Expr := (Expr.proj 7 0 e11276)
private abbrev e11278 : Expr := (Expr.app e11277 e4352)
private abbrev e11279 : Expr := (Expr.app e11278 e10601)
private abbrev e11280 : Expr := (Expr.app e10821 e11253)
private abbrev e11281 : Expr := (Expr.app e10825 e11253)
private abbrev e11282 : Expr := (Expr.app e11253 e612)
private abbrev e11283 : Expr := (Expr.app e11282 e7836)
private abbrev e11284 : Expr := (Expr.app e9806 e11283)
private abbrev e11285 : Expr := (Expr.app e11284 e7836)
private abbrev e11286 : Expr := (Expr.app e9803 e11285)
private abbrev e11287 : Expr := (Expr.app e11253 e33)
private abbrev e11288 : Expr := (Expr.app e11287 e5)
private abbrev e11289 : Expr := (Expr.app e9814 e11288)
private abbrev e11290 : Expr := (Expr.app e11289 e5)
private abbrev e11291 : Expr := (Expr.lam e9801 e11290)
private abbrev e11292 : Expr := (Expr.lam e1 e11291)
private abbrev e11293 : Expr := (Expr.app e11286 e11292)
private abbrev e11294 : Expr := (Expr.app e11293 e4353)
private abbrev e11295 : Expr := (Expr.app e10050 e11285)
private abbrev e11296 : Expr := (Expr.app e11295 e11292)
private abbrev e11297 : Expr := (Expr.app e11296 e4352)
private abbrev e11298 : Expr := (Expr.app e10065 e11285)
private abbrev e11299 : Expr := (Expr.app e11286 e7)
private abbrev e11300 : Expr := (Expr.app e11299 e5)
private abbrev e11301 : Expr := (Expr.app e521 e11300)
private abbrev e11302 : Expr := (Expr.lam e1 e11301)
private abbrev e11303 : Expr := (Expr.lam e10058 e11302)
private abbrev e11304 : Expr := (Expr.app e11303 e11292)
private abbrev e11305 : Expr := (Expr.app e11292 e5)
private abbrev e11306 : Expr := (Expr.app e11293 e5)
private abbrev e11307 : Expr := (Expr.app e11305 e11306)
private abbrev e11308 : Expr := (Expr.lam e1 e11307)
private abbrev e11309 : Expr := (Expr.app e11308 e4352)
private abbrev e11310 : Expr := (Expr.app e11292 e4352)
private abbrev e11311 : Expr := (Expr.app e11293 e4352)
private abbrev e11312 : Expr := (Expr.app e11310 e11311)
private abbrev e11313 : Expr := (Expr.app e11253 e4353)
private abbrev e11314 : Expr := (Expr.app e11313 e5)
private abbrev e11315 : Expr := (Expr.app e10834 e11314)
private abbrev e11316 : Expr := (Expr.app e11315 e5)
private abbrev e11317 : Expr := (Expr.lam e10429 e11316)
private abbrev e11318 : Expr := (Expr.app e11317 e11311)
private abbrev e11319 : Expr := (Expr.app e11313 e11311)
private abbrev e11320 : Expr := (Expr.app e10834 e11319)
private abbrev e11321 : Expr := (Expr.app e11320 e11311)
private abbrev e11322 : Expr := (Expr.app e11319 e4352)
private abbrev e11323 : Expr := (Expr.app e11322 e10601)
private abbrev e11324 : Expr := (Expr.app e10098 e11130)
private abbrev e11325 : Expr := (Expr.app e11324 e4353)
private abbrev e11326 : Expr := (Expr.app e11325 e11311)
private abbrev e11327 : Expr := (Expr.app e11326 e4352)
private abbrev e11328 : Expr := (Expr.app e11327 e10601)
private abbrev e11329 : Expr := (Expr.app e10129 e11130)
private abbrev e11330 : Expr := (Expr.app e10110 e11130)
private abbrev e11331 : Expr := (Expr.app e11330 e5)
private abbrev e11332 : Expr := (Expr.app e11331 e8)
private abbrev e11333 : Expr := (Expr.app e10108 e11332)
private abbrev e11334 : Expr := (Expr.lam e9464 e11333)
private abbrev e11335 : Expr := (Expr.app e10106 e11334)
private abbrev e11336 : Expr := (Expr.app e11335 e10118)
private abbrev e11337 : Expr := (Expr.lam e1674 e11336)
private abbrev e11338 : Expr := (Expr.lam e1673 e11337)
private abbrev e11339 : Expr := (Expr.lam e1 e11338)
private abbrev e11340 : Expr := (Expr.app e1672 e11339)
private abbrev e11341 : Expr := (Expr.app e11340 e8)
private abbrev e11342 : Expr := (Expr.lam e1498 e11341)
private abbrev e11343 : Expr := (Expr.lam e1 e11342)
private abbrev e11344 : Expr := (Expr.lam e1497 e11343)
private abbrev e11345 : Expr := (Expr.lam e1 e11344)
private abbrev e11346 : Expr := (Expr.app e11345 e4353)
private abbrev e11347 : Expr := (Expr.app e10852 e11339)
private abbrev e11348 : Expr := (Expr.app e11347 e8)
private abbrev e11349 : Expr := (Expr.lam e10704 e11348)
private abbrev e11350 : Expr := (Expr.lam e1 e11349)
private abbrev e11351 : Expr := (Expr.lam e10527 e11350)
private abbrev e11352 : Expr := (Expr.app e11351 e11311)
private abbrev e11353 : Expr := (Expr.app e11347 e11311)
private abbrev e11354 : Expr := (Expr.lam e10704 e11353)
private abbrev e11355 : Expr := (Expr.lam e1 e11354)
private abbrev e11356 : Expr := (Expr.app e11355 e4352)
private abbrev e11357 : Expr := (Expr.app e10878 e11130)
private abbrev e11358 : Expr := (Expr.app e11357 e5)
private abbrev e11359 : Expr := (Expr.app e11358 e8)
private abbrev e11360 : Expr := (Expr.app e10875 e11359)
private abbrev e11361 : Expr := (Expr.lam e8566 e11360)
private abbrev e11362 : Expr := (Expr.app e10872 e11361)
private abbrev e11363 : Expr := (Expr.app e11362 e10886)
private abbrev e11364 : Expr := (Expr.lam e1674 e11363)
private abbrev e11365 : Expr := (Expr.lam e10869 e11364)
private abbrev e11366 : Expr := (Expr.lam e1 e11365)
private abbrev e11367 : Expr := (Expr.app e10868 e11366)
private abbrev e11368 : Expr := (Expr.app e11367 e11311)
private abbrev e11369 : Expr := (Expr.lam e10707 e11368)
private abbrev e11370 : Expr := (Expr.app e11369 e10601)
private abbrev e11371 : Expr := (Expr.app e10895 e11366)
private abbrev e11372 : Expr := (Expr.app e11371 e11311)
private abbrev e11373 : Expr := (Expr.app e10901 e11366)
private abbrev e11374 : Expr := (Expr.app e11373 e11311)
private abbrev e11375 : Expr := (Expr.app e10996 e11366)
private abbrev e11376 : Expr := (Expr.app e11366 e7)
private abbrev e11377 : Expr := (Expr.app e11376 e5)
private abbrev e11378 : Expr := (Expr.lam e10869 e11377)
private abbrev e11379 : Expr := (Expr.lam e1 e11378)
private abbrev e11380 : Expr := (Expr.app e10989 e11379)
private abbrev e11381 : Expr := (Expr.app e11380 e10601)
private abbrev e11382 : Expr := (Expr.app e11381 e11311)
private abbrev e11383 : Expr := (Expr.app e11007 e11379)
private abbrev e11384 : Expr := (Expr.app e11383 e10601)
private abbrev e11385 : Expr := (Expr.app e11384 e11311)
private abbrev e11386 : Expr := (Expr.app e11032 e11379)
private abbrev e11387 : Expr := (Expr.app e11379 e7)
private abbrev e11388 : Expr := (Expr.lam e11016 e11387)
private abbrev e11389 : Expr := (Expr.lam e1 e11388)
private abbrev e11390 : Expr := (Expr.app e11029 e11389)
private abbrev e11391 : Expr := (Expr.app e11390 e4353)
private abbrev e11392 : Expr := (Expr.app e11040 e11389)
private abbrev e11393 : Expr := (Expr.app e11392 e4352)
private abbrev e11394 : Expr := (Expr.app e11058 e11389)
private abbrev e11395 : Expr := (Expr.app e11389 e5)
private abbrev e11396 : Expr := (Expr.app e11390 e5)
private abbrev e11397 : Expr := (Expr.app e11395 e11396)
private abbrev e11398 : Expr := (Expr.lam e1 e11397)
private abbrev e11399 : Expr := (Expr.app e11398 e4352)
private abbrev e11400 : Expr := (Expr.app e11389 e4352)
private abbrev e11401 : Expr := (Expr.app e11390 e4352)
private abbrev e11402 : Expr := (Expr.app e11400 e11401)
private abbrev e11403 : Expr := (Expr.app e11379 e4352)
private abbrev e11404 : Expr := (Expr.lam e11068 e11403)
private abbrev e11405 : Expr := (Expr.app e11404 e11401)
private abbrev e11406 : Expr := (Expr.app e11366 e4352)
private abbrev e11407 : Expr := (Expr.app e11406 e5)
private abbrev e11408 : Expr := (Expr.lam e10707 e11407)
private abbrev e11409 : Expr := (Expr.app e11408 e10601)
private abbrev e11410 : Expr := (Expr.app e11406 e10601)
private abbrev e11411 : Expr := (Expr.app e11077 e11130)
private abbrev e11412 : Expr := (Expr.app e11411 e5)
private abbrev e11413 : Expr := (Expr.app e11412 e8)
private abbrev e11414 : Expr := (Expr.app e10875 e11413)
private abbrev e11415 : Expr := (Expr.lam e8566 e11414)
private abbrev e11416 : Expr := (Expr.app e10872 e11415)
private abbrev e11417 : Expr := (Expr.app e11416 e10886)
private abbrev e11418 : Expr := (Expr.lam e10527 e11417)
private abbrev e11419 : Expr := (Expr.lam e10707 e11418)
private abbrev e11420 : Expr := (Expr.app e11419 e10601)
private abbrev e11421 : Expr := (Expr.app e11412 e10601)
private abbrev e11422 : Expr := (Expr.app e10875 e11421)
private abbrev e11423 : Expr := (Expr.lam e8566 e11422)
private abbrev e11424 : Expr := (Expr.app e10872 e11423)
private abbrev e11425 : Expr := (Expr.app e11424 e10886)
private abbrev e11426 : Expr := (Expr.lam e10527 e11425)
private abbrev e11427 : Expr := (Expr.app e11426 e11311)
private abbrev e11428 : Expr := (Expr.proj 7 0 e11311)
private abbrev e11429 : Expr := (Expr.app e11428 e10874)
private abbrev e11430 : Expr := (Expr.app e11429 e11421)
private abbrev e11431 : Expr := (Expr.lam e8566 e11430)
private abbrev e11432 : Expr := (Expr.app e10872 e11431)
private abbrev e11433 : Expr := (Expr.app e11432 e10886)
private abbrev e11434 : Expr := (Expr.app e11102 e11431)
private abbrev e11435 : Expr := (Expr.app e11434 e10886)
private abbrev e11436 : Expr := (Expr.app e11169 e11431)
private abbrev e11437 : Expr := (Expr.app e11164 e11431)
private abbrev e11438 : Expr := (Expr.app e11437 e11166)
private abbrev e11439 : Expr := (Expr.lam e11145 e11438)
private abbrev e11440 : Expr := (Expr.app e11439 e10886)
private abbrev e11441 : Expr := (Expr.app e11175 e11431)
private abbrev e11442 : Expr := (Expr.app e11441 e11166)
private abbrev e11443 : Expr := (Expr.app e11180 e11431)
private abbrev e11444 : Expr := (Expr.app e11443 e11166)
private abbrev e11445 : Expr := (Expr.app e11243 e11431)
private abbrev e11446 : Expr := (Expr.app e11240 e11431)
private abbrev e11447 : Expr := (Expr.app e11446 e11162)
private abbrev e11448 : Expr := (Expr.app e11447 e11166)
private abbrev e11456 : Expr := (Expr.app e11324 e612)
private abbrev e11457 : Expr := (Expr.app e11456 e7836)
private abbrev e11458 : Expr := (Expr.app e10099 e612)
private abbrev e11459 : Expr := (Expr.app e11458 e7836)
private abbrev e11460 : Expr := (Expr.app e10146 e612)
private abbrev e11461 : Expr := (Expr.app e1670 e612)
private abbrev e11462 : Expr := (Expr.app e11461 e5)
private abbrev e11463 : Expr := (Expr.app e11462 e10140)
private abbrev e11464 : Expr := (Expr.app e11463 e8)
private abbrev e11465 : Expr := (Expr.lam e1915 e11464)
private abbrev e11466 : Expr := (Expr.lam e1 e11465)
private abbrev e11467 : Expr := (Expr.lam e10451 e11466)
private abbrev e11468 : Expr := (Expr.app e11467 e7836)
private abbrev e11469 : Expr := (Expr.app e11463 e7836)
private abbrev e11470 : Expr := (Expr.lam e1915 e11469)
private abbrev e11471 : Expr := (Expr.lam e1 e11470)
private abbrev e11472 : Expr := (Expr.app e11345 e612)
private abbrev e11473 : Expr := (Expr.app e11462 e11339)
private abbrev e11474 : Expr := (Expr.app e11473 e8)
private abbrev e11475 : Expr := (Expr.lam e1915 e11474)
private abbrev e11476 : Expr := (Expr.lam e1 e11475)
private abbrev e11477 : Expr := (Expr.lam e10451 e11476)
private abbrev e11478 : Expr := (Expr.app e11477 e7836)
private abbrev e11479 : Expr := (Expr.app e11473 e7836)
private abbrev e11480 : Expr := (Expr.lam e1915 e11479)
private abbrev e11481 : Expr := (Expr.lam e1 e11480)
private abbrev e11506 : Expr := (Expr.app e10205 e612)
private abbrev e11482 : Expr := (Expr.app e10165 e612)
private abbrev e11500 : Expr := (Expr.fvar 5 e10218)
private abbrev e11507 : Expr := (Expr.app e11506 e11500)
private abbrev e11501 : Expr := (Expr.app e11482 e11500)
private abbrev e9960 : Expr := (Expr.app e1712 e9958)
private abbrev e9980 : Expr := (Expr.app e8843 e6135)
private abbrev e9996 : Expr := (Expr.app e9960 e9980)
private abbrev e10169 : Expr := (Expr.app e1056 e9963)
private abbrev e10170 : Expr := (Expr.app e9966 e127)
private abbrev e11484 : Expr := (Expr.app e10170 e11130)
private abbrev e11485 : Expr := (Expr.app e11484 e5)
private abbrev e11486 : Expr := (Expr.app e11485 e8)
private abbrev e11487 : Expr := (Expr.app e10169 e11486)
private abbrev e11488 : Expr := (Expr.lam e9958 e11487)
private abbrev e11489 : Expr := (Expr.app e9996 e11488)
private abbrev e9974 : Expr := (Expr.app e193 e9958)
private abbrev e9975 : Expr := (Expr.lam e9974 e6135)
private abbrev e11490 : Expr := (Expr.app e11489 e9975)
private abbrev e11491 : Expr := (Expr.lam e1674 e11490)
private abbrev e11492 : Expr := (Expr.lam e10168 e11491)
private abbrev e11493 : Expr := (Expr.lam e1 e11492)
private abbrev e11508 : Expr := (Expr.app e11507 e11493)
private abbrev e11502 : Expr := (Expr.app e11501 e11493)
private abbrev e11509 : Expr := (Expr.app e11508 e7836)
private abbrev e11503 : Expr := (Expr.app e11502 e7836)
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
private abbrev e11510 : Expr := (Expr.app e11507 e10180)
private abbrev e11504 : Expr := (Expr.app e11501 e10180)
private abbrev e11511 : Expr := (Expr.app e11510 e7836)
private abbrev e11505 : Expr := (Expr.app e11504 e7836)
private abbrev e11512 : Expr := (Expr.app e10296 e612)
private abbrev e11513 : Expr := (Expr.app e10284 e612)
private abbrev e11514 : Expr := (Expr.app e11513 e10290)
private abbrev e11515 : Expr := (Expr.app e11514 e10268)
private abbrev e11516 : Expr := (Expr.app e11515 e7)
private abbrev e11517 : Expr := (Expr.lam e10279 e11516)
private abbrev e11518 : Expr := (Expr.lam e10218 e11517)
private abbrev e11519 : Expr := (Expr.app e11518 e11500)
private abbrev e11520 : Expr := (Expr.app e11515 e11500)
private abbrev e11521 : Expr := (Expr.lam e10279 e11520)
private abbrev e11522 : Expr := (Expr.app e11521 e10180)
private abbrev e10308 : Expr := (Expr.app e10180 e7)
private abbrev e10309 : Expr := (Expr.app e10308 e5)
private abbrev e10310 : Expr := (Expr.lam e10168 e10309)
private abbrev e10311 : Expr := (Expr.lam e1 e10310)
private abbrev e11523 : Expr := (Expr.app e11514 e10311)
private abbrev e11524 : Expr := (Expr.app e11523 e11500)
private abbrev e11525 : Expr := (Expr.app e11524 e7836)
private abbrev e11526 : Expr := (Expr.app e11521 e11493)
private abbrev e11527 : Expr := (Expr.app e11493 e7)
private abbrev e11528 : Expr := (Expr.app e11527 e5)
private abbrev e11529 : Expr := (Expr.lam e10168 e11528)
private abbrev e11530 : Expr := (Expr.lam e1 e11529)
private abbrev e11531 : Expr := (Expr.app e11514 e11530)
private abbrev e11532 : Expr := (Expr.app e11531 e11500)
private abbrev e11533 : Expr := (Expr.app e11532 e7836)
private abbrev e11534 : Expr := (Expr.app e10315 e612)
private abbrev e11535 : Expr := (Expr.app e11534 e10290)
private abbrev e11536 : Expr := (Expr.app e11535 e11530)
private abbrev e11537 : Expr := (Expr.app e11536 e11500)
private abbrev e11538 : Expr := (Expr.app e11537 e7836)
private abbrev e11539 : Expr := (Expr.app e11535 e10311)
private abbrev e11540 : Expr := (Expr.app e11539 e11500)
private abbrev e11541 : Expr := (Expr.app e11540 e7836)
private abbrev e11542 : Expr := (Expr.app e10333 e612)
private abbrev e11543 : Expr := (Expr.app e10329 e612)
private abbrev e11544 : Expr := (Expr.lam e10323 e11543)
private abbrev e11545 : Expr := (Expr.lam e10321 e11544)
private abbrev e11546 : Expr := (Expr.app e11545 e10290)
private abbrev e10339 : Expr := (Expr.app e10324 e10290)
private abbrev e10340 : Expr := (Expr.app e10339 e10328)
private abbrev e11547 : Expr := (Expr.app e10340 e612)
private abbrev e11548 : Expr := (Expr.lam e10323 e11547)
private abbrev e11549 : Expr := (Expr.app e11548 e10311)
private abbrev e10344 : Expr := (Expr.app e10311 e7)
private abbrev e10345 : Expr := (Expr.lam e10326 e10344)
private abbrev e10346 : Expr := (Expr.lam e1 e10345)
private abbrev e10347 : Expr := (Expr.app e10339 e10346)
private abbrev e11550 : Expr := (Expr.app e10347 e612)
private abbrev e11551 : Expr := (Expr.app e8140 e10283)
private abbrev e11552 : Expr := (Expr.app e11551 e10290)
private abbrev e11553 : Expr := (Expr.app e11552 e10346)
private abbrev e10353 : Expr := (Expr.app e10283 e33)
private abbrev e10354 : Expr := (Expr.pi e10326 e10353)
private abbrev e10355 : Expr := (Expr.pi e1 e10354)
private abbrev e11554 : Expr := (Expr.lam e10355 e7)
private abbrev e11555 : Expr := (Expr.lam e10321 e11554)
private abbrev e11556 : Expr := (Expr.app e11555 e10290)
private abbrev e11557 : Expr := (Expr.lam e10355 e10290)
private abbrev e11558 : Expr := (Expr.app e11557 e10346)
private abbrev e11559 : Expr := (Expr.app e10290 e11500)
private abbrev e11560 : Expr := (Expr.app e10286 e11500)
private abbrev e11561 : Expr := (Expr.app e10192 e11560)
private abbrev e11562 : Expr := (Expr.app e10222 e11500)
private abbrev e11563 : Expr := (Expr.app e11562 e10224)
private abbrev e11564 : Expr := (Expr.app e11563 e7)
private abbrev e11565 : Expr := (Expr.pi e11564 e190)
private abbrev e11566 : Expr := (Expr.pi e1556 e11565)
private abbrev e11567 : Expr := (Expr.lam e10221 e11566)
private abbrev e11568 : Expr := (Expr.lam e1 e11567)
private abbrev e11569 : Expr := (Expr.app e10219 e11568)
private abbrev e11570 : Expr := (Expr.app e11569 e612)
private abbrev e11571 : Expr := (Expr.app e11570 e11500)
private abbrev e11572 : Expr := (Expr.app e11562 e10236)
private abbrev e11573 : Expr := (Expr.app e11572 e10238)
private abbrev e11574 : Expr := (Expr.pi e11573 e190)
private abbrev e11575 : Expr := (Expr.app e1578 e11574)
private abbrev e11576 : Expr := (Expr.app e11575 e10243)
private abbrev e11577 : Expr := (Expr.lam e10234 e11576)
private abbrev e11578 : Expr := (Expr.app e11571 e11577)
private abbrev e11579 : Expr := (Expr.app e11562 e10247)
private abbrev e11580 : Expr := (Expr.app e11579 e10251)
private abbrev e11581 : Expr := (Expr.pi e11580 e190)
private abbrev e11582 : Expr := (Expr.app e1578 e11581)
private abbrev e11583 : Expr := (Expr.app e11582 e1629)
private abbrev e11584 : Expr := (Expr.lam e1619 e11583)
private abbrev e11585 : Expr := (Expr.lam e10221 e11584)
private abbrev e11586 : Expr := (Expr.lam e1 e11585)
private abbrev e11587 : Expr := (Expr.app e11578 e11586)
private abbrev e11588 : Expr := (Expr.app e11587 e1637)
private abbrev e11589 : Expr := (Expr.app e10261 e11500)
private abbrev e11590 : Expr := (Expr.app e11588 e11589)
private abbrev e11591 : Expr := (Expr.app e11561 e11590)
private abbrev e11592 : Expr := (Expr.app e11591 e7836)
private abbrev e11593 : Expr := (Expr.app e11548 e11530)
private abbrev e11594 : Expr := (Expr.app e11530 e7)
private abbrev e11595 : Expr := (Expr.lam e10326 e11594)
private abbrev e11596 : Expr := (Expr.lam e1 e11595)
private abbrev e11597 : Expr := (Expr.app e10339 e11596)
private abbrev e11598 : Expr := (Expr.app e11597 e612)
private abbrev e11599 : Expr := (Expr.app e11552 e11596)
private abbrev e11600 : Expr := (Expr.app e11557 e11596)
private abbrev e11601 : Expr := (Expr.pi e10189 e1514)
private abbrev e11602 : Expr := (Expr.pi e1 e11601)
private abbrev e11603 : Expr := (Expr.pi e10213 e1511)
private abbrev e11604 : Expr := (Expr.pi e10162 e11603)
private abbrev e11605 : Expr := (Expr.pi e1 e11604)
private abbrev e11606 : Expr := (Expr.pi e10211 e11605)
private abbrev e11607 : Expr := (Expr.app e8989 e9102)
private abbrev e11608 : Expr := (Expr.app e1496 e9102)
private abbrev e11609 : Expr := (Expr.pi e11608 e1)
private abbrev e11612 : Expr := (Expr.fvar 6 e11608)
private abbrev e11613 : Expr := (Expr.pi e11607 e0)
private abbrev e11610 : Expr := (Expr.lam e11607 e11609)
private abbrev e11611 : Expr := (Expr.fvar 6 e11607)
private abbrev e11614 : Expr := (Expr.app e10164 e8)
private abbrev e11615 : Expr := (Expr.app e11614 e7)
private abbrev e11616 : Expr := (Expr.pi e10279 e11615)
private abbrev e11617 : Expr := (Expr.pi e10162 e11616)
private abbrev e11618 : Expr := (Expr.pi e1 e11617)
private abbrev e11619 : Expr := (Expr.app e10286 e7)
private abbrev e11620 : Expr := (Expr.pi e10279 e11619)
private abbrev e11621 : Expr := (Expr.pi e10218 e11620)
private abbrev e11622 : Expr := (Expr.pi e10279 e11560)
private abbrev e11623 : Expr := (Expr.app e32 e9102)
private abbrev e11624 : Expr := (Expr.app e8989 e11623)
private abbrev e11625 : Expr := (Expr.app e1496 e11623)
private abbrev e9959 : Expr := (Expr.app e117 e9958)
private abbrev e11650 : Expr := (Expr.pi e9958 e1)
private abbrev e11651 : Expr := (Expr.pi e9974 e1)
private abbrev e11652 : Expr := (Expr.pi e11651 e1)
private abbrev e11653 : Expr := (Expr.pi e11650 e11652)
private abbrev e11654 : Expr := (Expr.pi e9959 e11653)
private abbrev e11643 : Expr := (Expr.fvar 7 e11625)
private abbrev e11659 : Expr := (Expr.app e10461 e11623)
private abbrev e11660 : Expr := (Expr.app e10468 e11623)
private abbrev e11661 : Expr := (Expr.app e10466 e11623)
private abbrev e11662 : Expr := (Expr.app e10499 e9102)
private abbrev e11663 : Expr := (Expr.app e10504 e9102)
private abbrev e11664 : Expr := (Expr.app e10465 e9102)
private abbrev e11665 : Expr := (Expr.app e10466 e9102)
private abbrev e11666 : Expr := (Expr.app e11664 e11665)
private abbrev e11667 : Expr := (Expr.app e1493 e9102)
private abbrev e11668 : Expr := (Expr.app e7826 e11667)
private abbrev e11669 : Expr := (Expr.app e11668 e5)
private abbrev e11670 : Expr := (Expr.lam e0 e11669)
private abbrev e11671 : Expr := (Expr.app e11670 e11665)
private abbrev e11672 : Expr := (Expr.app e11668 e11665)
private abbrev e11644 : Expr := (Expr.proj 7 0 e11643)
private abbrev e11679 : Expr := (Expr.app e388 e9102)
private abbrev e11680 : Expr := (Expr.pi e11679 e1)
private abbrev e11681 : Expr := (Expr.pi e1 e11680)
private abbrev e11682 : Expr := (Expr.app e10414 e9102)
private abbrev e11683 : Expr := (Expr.pi e11682 e1)
private abbrev e11645 : Expr := (Expr.app e11644 e9963)
private abbrev e11684 : Expr := (Expr.app e1313 e9102)
private abbrev e11685 : Expr := (Expr.app e11684 e1318)
private abbrev e11686 : Expr := (Expr.app e8989 e11685)
private abbrev e11687 : Expr := (Expr.pi e11686 e11682)
private abbrev e11688 : Expr := (Expr.pi e9958 e11687)
private abbrev e11689 : Expr := (Expr.pi e8782 e11688)
private abbrev e11626 : Expr := (Expr.app e9966 e9102)
private abbrev e11690 : Expr := (Expr.app e11114 e5)
private abbrev e11691 : Expr := (Expr.app e201 e11690)
private abbrev e11692 : Expr := (Expr.app e11691 e8782)
private abbrev e11693 : Expr := (Expr.pi e10655 e11692)
private abbrev e11694 : Expr := (Expr.pi e11110 e10655)
private abbrev e11695 : Expr := (Expr.pi e122 e11694)
private abbrev e11696 : Expr := (Expr.app e316 e8782)
private abbrev e11697 : Expr := (Expr.pi e11696 e10655)
private abbrev e11698 : Expr := (Expr.app e4392 e4522)
private abbrev e11699 : Expr := (Expr.app e4568 e8782)
private abbrev e11700 : Expr := (Expr.app e4574 e8782)
private abbrev e11701 : Expr := (Expr.app e4570 e8782)
private abbrev e11702 : Expr := (Expr.app e11701 e195)
private abbrev e11703 : Expr := (Expr.app e11702 e197)
private abbrev e11704 : Expr := (Expr.app e4397 e4522)
private abbrev e11705 : Expr := (Expr.app e4406 e4522)
private abbrev e11706 : Expr := (Expr.app e4595 e8782)
private abbrev e11707 : Expr := (Expr.app e11706 e195)
private abbrev e11708 : Expr := (Expr.app e11707 e197)
private abbrev e11709 : Expr := (Expr.app e4622 e8782)
private abbrev e11710 : Expr := (Expr.app e4605 e8782)
private abbrev e11711 : Expr := (Expr.lam e122 e11710)
private abbrev e11712 : Expr := (Expr.app e4584 e11711)
private abbrev e11713 : Expr := (Expr.app e11712 e133)
private abbrev e11714 : Expr := (Expr.app e7 e8782)
private abbrev e11715 : Expr := (Expr.app e11713 e11714)
private abbrev e11716 : Expr := (Expr.app e5 e8782)
private abbrev e11717 : Expr := (Expr.app e11715 e11716)
private abbrev e11718 : Expr := (Expr.lam e4604 e11717)
private abbrev e11719 : Expr := (Expr.lam e4601 e11718)
private abbrev e11720 : Expr := (Expr.app e11719 e195)
private abbrev e11721 : Expr := (Expr.app e195 e8782)
private abbrev e11722 : Expr := (Expr.app e11713 e11721)
private abbrev e11723 : Expr := (Expr.app e11722 e11716)
private abbrev e11724 : Expr := (Expr.lam e4604 e11723)
private abbrev e11725 : Expr := (Expr.app e11724 e197)
private abbrev e11726 : Expr := (Expr.app e197 e8782)
private abbrev e11727 : Expr := (Expr.app e11722 e11726)
private abbrev e11728 : Expr := (Expr.app e4650 e11711)
private abbrev e11729 : Expr := (Expr.app e11728 e133)
private abbrev e11730 : Expr := (Expr.app e11729 e11721)
private abbrev e11731 : Expr := (Expr.app e11730 e11726)
private abbrev e11732 : Expr := (Expr.app e11711 e128)
private abbrev e11733 : Expr := (Expr.app e11711 e133)
private abbrev e11734 : Expr := (Expr.app e1592 e11711)
private abbrev e11735 : Expr := (Expr.app e11734 e7)
private abbrev e11736 : Expr := (Expr.app e11735 e5)
private abbrev e11737 : Expr := (Expr.app e11736 e8)
private abbrev e11738 : Expr := (Expr.lam e11733 e11737)
private abbrev e11739 : Expr := (Expr.lam e11732 e11738)
private abbrev e11740 : Expr := (Expr.lam e122 e11739)
private abbrev e11741 : Expr := (Expr.app e11740 e133)
private abbrev e11742 : Expr := (Expr.app e11736 e133)
private abbrev e11743 : Expr := (Expr.lam e11733 e11742)
private abbrev e11744 : Expr := (Expr.lam e11732 e11743)
private abbrev e11745 : Expr := (Expr.app e11744 e11721)
private abbrev e11746 : Expr := (Expr.app e11734 e11721)
private abbrev e11747 : Expr := (Expr.app e11746 e5)
private abbrev e11748 : Expr := (Expr.app e11747 e133)
private abbrev e11749 : Expr := (Expr.lam e11733 e11748)
private abbrev e11750 : Expr := (Expr.app e11749 e11726)
private abbrev e11751 : Expr := (Expr.app e11746 e11726)
private abbrev e11752 : Expr := (Expr.app e11751 e133)
private abbrev e11753 : Expr := (Expr.app e4679 e11711)
private abbrev e11754 : Expr := (Expr.app e11753 e11721)
private abbrev e11755 : Expr := (Expr.app e11754 e11726)
private abbrev e11756 : Expr := (Expr.lam e11733 e5)
private abbrev e11757 : Expr := (Expr.lam e11732 e11756)
private abbrev e11758 : Expr := (Expr.app e11757 e11721)
private abbrev e11759 : Expr := (Expr.app e11756 e11726)
private abbrev e11760 : Expr := (Expr.app e201 e11126)
private abbrev e11761 : Expr := (Expr.app e11760 e8782)
private abbrev e11762 : Expr := (Expr.app e200 e11126)
private abbrev e11763 : Expr := (Expr.app e11762 e8782)
private abbrev e11764 : Expr := (Expr.app e187 e11126)
private abbrev e11765 : Expr := (Expr.app e11764 e5)
private abbrev e11766 : Expr := (Expr.app e11765 e195)
private abbrev e11767 : Expr := (Expr.app e11766 e197)
private abbrev e11768 : Expr := (Expr.lam e9 e11767)
private abbrev e11769 : Expr := (Expr.app e11768 e8782)
private abbrev e11770 : Expr := (Expr.app e11764 e8782)
private abbrev e11771 : Expr := (Expr.app e11770 e195)
private abbrev e11772 : Expr := (Expr.app e11771 e197)
private abbrev e11773 : Expr := (Expr.app e4594 e11126)
private abbrev e11774 : Expr := (Expr.app e11773 e8782)
private abbrev e11775 : Expr := (Expr.app e11774 e195)
private abbrev e11776 : Expr := (Expr.app e11775 e197)
private abbrev e11777 : Expr := (Expr.app e4615 e11126)
private abbrev e11778 : Expr := (Expr.app e4608 e11126)
private abbrev e11779 : Expr := (Expr.app e11778 e175)
private abbrev e11780 : Expr := (Expr.app e11779 e177)
private abbrev e11781 : Expr := (Expr.lam e4604 e11780)
private abbrev e11782 : Expr := (Expr.lam e4601 e11781)
private abbrev e11783 : Expr := (Expr.lam e9 e11782)
private abbrev e11784 : Expr := (Expr.app e11783 e8782)
private abbrev e11785 : Expr := (Expr.app e11712 e11126)
private abbrev e11786 : Expr := (Expr.app e11785 e11714)
private abbrev e11787 : Expr := (Expr.app e11786 e11716)
private abbrev e11788 : Expr := (Expr.lam e4604 e11787)
private abbrev e11789 : Expr := (Expr.lam e4601 e11788)
private abbrev e11790 : Expr := (Expr.app e11789 e195)
private abbrev e11791 : Expr := (Expr.app e11785 e11721)
private abbrev e11792 : Expr := (Expr.app e11791 e11716)
private abbrev e11793 : Expr := (Expr.lam e4604 e11792)
private abbrev e11794 : Expr := (Expr.app e11793 e197)
private abbrev e11795 : Expr := (Expr.app e11791 e11726)
private abbrev e11796 : Expr := (Expr.app e11728 e11126)
private abbrev e11797 : Expr := (Expr.app e11796 e11721)
private abbrev e11798 : Expr := (Expr.app e11797 e11726)
private abbrev e11799 : Expr := (Expr.app e11740 e11126)
private abbrev e11800 : Expr := (Expr.app e11736 e11126)
private abbrev e11801 : Expr := (Expr.lam e11733 e11800)
private abbrev e11802 : Expr := (Expr.lam e11732 e11801)
private abbrev e11803 : Expr := (Expr.app e11802 e11721)
private abbrev e11804 : Expr := (Expr.app e11747 e11126)
private abbrev e11805 : Expr := (Expr.lam e11733 e11804)
private abbrev e11806 : Expr := (Expr.app e11805 e11726)
private abbrev e11807 : Expr := (Expr.app e11751 e11126)
private abbrev e11627 : Expr := (Expr.app e11626 e11130)
private abbrev e11655 : Expr := (Expr.fvar 8 e9958)
private abbrev e11656 : Expr := (Expr.app e11627 e11655)
private abbrev e11636 : Expr := (Expr.fvar 6 e11624)
private abbrev e11808 : Expr := (Expr.app e10570 e11623)
private abbrev e11809 : Expr := (Expr.app e10570 e11685)
private abbrev e11810 : Expr := (Expr.app e10573 e11685)
private abbrev e11811 : Expr := (Expr.app e10573 e11623)
private abbrev e11812 : Expr := (Expr.app e10576 e11623)
private abbrev e11813 : Expr := (Expr.app e10576 e11685)
private abbrev e11814 : Expr := (Expr.app e7715 e9102)
private abbrev e11815 : Expr := (Expr.app e11814 e1318)
private abbrev e11816 : Expr := (Expr.app e7727 e9102)
private abbrev e11817 : Expr := (Expr.app e11816 e1318)
private abbrev e11818 : Expr := (Expr.app e7762 e9102)
private abbrev e11819 : Expr := (Expr.app e7758 e9102)
private abbrev e11820 : Expr := (Expr.app e11819 e5)
private abbrev e11821 : Expr := (Expr.lam e1 e11820)
private abbrev e11822 : Expr := (Expr.app e11821 e1318)
private abbrev e11823 : Expr := (Expr.app e11819 e1318)
private abbrev e11824 : Expr := (Expr.app e7773 e9102)
private abbrev e11825 : Expr := (Expr.app e11824 e1318)
private abbrev e11826 : Expr := (Expr.app e7778 e9102)
private abbrev e11827 : Expr := (Expr.app e11826 e1318)
private abbrev e11828 : Expr := (Expr.app e1309 e9102)
private abbrev e11829 : Expr := (Expr.app e11828 e1318)
private abbrev e11832 : Expr := (Expr.app e1305 e9102)
private abbrev e11833 : Expr := (Expr.lam e1 e11832)
private abbrev e11830 : Expr := (Expr.app e1308 e9102)
private abbrev e11834 : Expr := (Expr.app e11833 e1318)
private abbrev e11831 : Expr := (Expr.app e11830 e1318)
private abbrev e11835 : Expr := (Expr.app e7789 e9102)
private abbrev e11836 : Expr := (Expr.app e7805 e9102)
private abbrev e11837 : Expr := (Expr.app e7823 e9102)
private abbrev e11838 : Expr := (Expr.app e7964 e9102)
private abbrev e11839 : Expr := (Expr.app e7969 e9102)
private abbrev e11840 : Expr := (Expr.app e7980 e9102)
private abbrev e11841 : Expr := (Expr.app e1285 e9102)
private abbrev e11842 : Expr := (Expr.app e11841 e7910)
private abbrev e11843 : Expr := (Expr.app e11842 e1290)
private abbrev e11844 : Expr := (Expr.app e11843 e1298)
private abbrev e11845 : Expr := (Expr.app e11844 e7949)
private abbrev e11846 : Expr := (Expr.app e7998 e9102)
private abbrev e11847 : Expr := (Expr.app e11846 e7910)
private abbrev e11848 : Expr := (Expr.app e11847 e1290)
private abbrev e11849 : Expr := (Expr.app e11848 e1298)
private abbrev e11850 : Expr := (Expr.app e11849 e7949)
private abbrev e11851 : Expr := (Expr.app e8021 e9102)
private abbrev e11852 : Expr := (Expr.app e1284 e9102)
private abbrev e11853 : Expr := (Expr.app e11852 e5)
private abbrev e11854 : Expr := (Expr.lam e1 e11853)
private abbrev e11855 : Expr := (Expr.app e7988 e11854)
private abbrev e11856 : Expr := (Expr.app e11855 e8)
private abbrev e11857 : Expr := (Expr.app e7 e9102)
private abbrev e11858 : Expr := (Expr.app e11856 e11857)
private abbrev e11859 : Expr := (Expr.app e11857 e5)
private abbrev e11860 : Expr := (Expr.lam e1 e11859)
private abbrev e11861 : Expr := (Expr.app e11858 e11860)
private abbrev e11862 : Expr := (Expr.lam e8010 e11861)
private abbrev e11863 : Expr := (Expr.lam e8006 e11862)
private abbrev e11864 : Expr := (Expr.lam e1 e11863)
private abbrev e11865 : Expr := (Expr.app e11864 e7910)
private abbrev e11866 : Expr := (Expr.app e11855 e7910)
private abbrev e11867 : Expr := (Expr.app e11866 e11857)
private abbrev e11868 : Expr := (Expr.app e11867 e11860)
private abbrev e11869 : Expr := (Expr.lam e8010 e11868)
private abbrev e11870 : Expr := (Expr.lam e8006 e11869)
private abbrev e11871 : Expr := (Expr.app e11870 e1290)
private abbrev e11872 : Expr := (Expr.app e1290 e9102)
private abbrev e11873 : Expr := (Expr.app e11866 e11872)
private abbrev e11874 : Expr := (Expr.app e11873 e11860)
private abbrev e11875 : Expr := (Expr.lam e8010 e11874)
private abbrev e11876 : Expr := (Expr.app e11875 e1298)
private abbrev e11877 : Expr := (Expr.app e1298 e9102)
private abbrev e11878 : Expr := (Expr.app e11877 e5)
private abbrev e11879 : Expr := (Expr.lam e1 e11878)
private abbrev e11880 : Expr := (Expr.app e11873 e11879)
private abbrev e11881 : Expr := (Expr.app e11880 e7949)
private abbrev e11882 : Expr := (Expr.app e8059 e11854)
private abbrev e11883 : Expr := (Expr.app e11882 e7910)
private abbrev e11884 : Expr := (Expr.app e11883 e11872)
private abbrev e11885 : Expr := (Expr.app e11884 e11879)
private abbrev e11886 : Expr := (Expr.app e11885 e7949)
private abbrev e11887 : Expr := (Expr.app e11854 e612)
private abbrev e11888 : Expr := (Expr.app e11854 e76)
private abbrev e11889 : Expr := (Expr.pi e1 e11888)
private abbrev e11890 : Expr := (Expr.app e7825 e11854)
private abbrev e11891 : Expr := (Expr.app e11890 e7)
private abbrev e11892 : Expr := (Expr.app e11854 e5)
private abbrev e11893 : Expr := (Expr.lam e11892 e216)
private abbrev e11894 : Expr := (Expr.lam e1 e11893)
private abbrev e11895 : Expr := (Expr.app e11891 e11894)
private abbrev e11896 : Expr := (Expr.app e11895 e8)
private abbrev e11897 : Expr := (Expr.lam e11889 e11896)
private abbrev e11898 : Expr := (Expr.lam e11887 e11897)
private abbrev e11899 : Expr := (Expr.lam e1 e11898)
private abbrev e11900 : Expr := (Expr.app e11899 e7910)
private abbrev e11901 : Expr := (Expr.app e11895 e7910)
private abbrev e11902 : Expr := (Expr.lam e11889 e11901)
private abbrev e11903 : Expr := (Expr.lam e11887 e11902)
private abbrev e11904 : Expr := (Expr.app e11903 e11872)
private abbrev e11905 : Expr := (Expr.app e11890 e11872)
private abbrev e11906 : Expr := (Expr.app e11905 e11894)
private abbrev e11907 : Expr := (Expr.app e11906 e7910)
private abbrev e11908 : Expr := (Expr.lam e11889 e11907)
private abbrev e11909 : Expr := (Expr.app e11908 e11879)
private abbrev e11910 : Expr := (Expr.app e11879 e7)
private abbrev e11911 : Expr := (Expr.lam e11892 e11910)
private abbrev e11912 : Expr := (Expr.lam e1 e11911)
private abbrev e11913 : Expr := (Expr.app e11905 e11912)
private abbrev e11914 : Expr := (Expr.app e11913 e7910)
private abbrev e11915 : Expr := (Expr.app e7919 e11854)
private abbrev e11916 : Expr := (Expr.app e11915 e11872)
private abbrev e11917 : Expr := (Expr.app e11916 e11912)
private abbrev e11918 : Expr := (Expr.app e11917 e56)
private abbrev e11919 : Expr := (Expr.app e11854 e33)
private abbrev e11920 : Expr := (Expr.pi e11892 e11919)
private abbrev e11921 : Expr := (Expr.pi e1 e11920)
private abbrev e11922 : Expr := (Expr.app e11890 e8)
private abbrev e11923 : Expr := (Expr.app e11922 e7)
private abbrev e11924 : Expr := (Expr.app e11923 e5)
private abbrev e11925 : Expr := (Expr.app e521 e11924)
private abbrev e11926 : Expr := (Expr.lam e1 e11925)
private abbrev e11927 : Expr := (Expr.lam e11921 e11926)
private abbrev e11928 : Expr := (Expr.lam e11887 e11927)
private abbrev e11929 : Expr := (Expr.app e11928 e11872)
private abbrev e11930 : Expr := (Expr.app e11905 e7)
private abbrev e11931 : Expr := (Expr.app e11930 e5)
private abbrev e11932 : Expr := (Expr.app e521 e11931)
private abbrev e11933 : Expr := (Expr.lam e1 e11932)
private abbrev e11934 : Expr := (Expr.lam e11921 e11933)
private abbrev e11935 : Expr := (Expr.app e11934 e11912)
private abbrev e11936 : Expr := (Expr.app e11912 e5)
private abbrev e11937 : Expr := (Expr.app e11913 e5)
private abbrev e11938 : Expr := (Expr.app e11936 e11937)
private abbrev e11939 : Expr := (Expr.lam e1 e11938)
private abbrev e11940 : Expr := (Expr.app e11939 e56)
private abbrev e11941 : Expr := (Expr.app e11912 e56)
private abbrev e11942 : Expr := (Expr.app e11913 e56)
private abbrev e11943 : Expr := (Expr.app e11941 e11942)
private abbrev e11944 : Expr := (Expr.app e11854 e56)
private abbrev e11945 : Expr := (Expr.app e11879 e56)
private abbrev e11946 : Expr := (Expr.lam e11944 e11945)
private abbrev e11947 : Expr := (Expr.app e11946 e11942)
private abbrev e11948 : Expr := (Expr.app e11877 e56)
private abbrev e11949 : Expr := (Expr.app e1293 e9102)
private abbrev e11950 : Expr := (Expr.app e32 e11949)
private abbrev e11951 : Expr := (Expr.lam e1292 e11950)
private abbrev e11952 : Expr := (Expr.lam e1 e11951)
private abbrev e11953 : Expr := (Expr.app e11952 e56)
private abbrev e11954 : Expr := (Expr.lam e7971 e11950)
private abbrev e11955 : Expr := (Expr.app e11954 e7949)
private abbrev e11956 : Expr := (Expr.app e8134 e9102)
private abbrev e11957 : Expr := (Expr.app e32 e11956)
private abbrev e11958 : Expr := (Expr.app e7889 e9102)
private abbrev e11959 : Expr := (Expr.app e8151 e9102)
private abbrev e11960 : Expr := (Expr.app e8161 e9102)
private abbrev e11961 : Expr := (Expr.app e11841 e612)
private abbrev e11962 : Expr := (Expr.app e11961 e1290)
private abbrev e11963 : Expr := (Expr.app e11962 e1298)
private abbrev e11964 : Expr := (Expr.app e11963 e7836)
private abbrev e11965 : Expr := (Expr.app e11846 e612)
private abbrev e11966 : Expr := (Expr.app e11965 e1290)
private abbrev e11967 : Expr := (Expr.app e11966 e1298)
private abbrev e11968 : Expr := (Expr.app e11967 e7836)
private abbrev e11969 : Expr := (Expr.app e11864 e612)
private abbrev e11970 : Expr := (Expr.app e11855 e612)
private abbrev e11971 : Expr := (Expr.app e11970 e11857)
private abbrev e11972 : Expr := (Expr.app e11971 e11860)
private abbrev e11973 : Expr := (Expr.lam e8010 e11972)
private abbrev e11974 : Expr := (Expr.lam e8006 e11973)
private abbrev e11975 : Expr := (Expr.app e11974 e1290)
private abbrev e11976 : Expr := (Expr.app e11970 e11872)
private abbrev e11977 : Expr := (Expr.app e11976 e11860)
private abbrev e11978 : Expr := (Expr.lam e8010 e11977)
private abbrev e11979 : Expr := (Expr.app e11978 e1298)
private abbrev e11980 : Expr := (Expr.app e11976 e11879)
private abbrev e11981 : Expr := (Expr.app e11980 e7836)
private abbrev e11982 : Expr := (Expr.app e11882 e612)
private abbrev e11983 : Expr := (Expr.app e11982 e11872)
private abbrev e11984 : Expr := (Expr.app e11983 e11879)
private abbrev e11985 : Expr := (Expr.app e11984 e7836)
private abbrev e11986 : Expr := (Expr.app e11899 e612)
private abbrev e11987 : Expr := (Expr.app e11895 e612)
private abbrev e11988 : Expr := (Expr.lam e11889 e11987)
private abbrev e11989 : Expr := (Expr.lam e11887 e11988)
private abbrev e11990 : Expr := (Expr.app e11989 e11872)
private abbrev e11991 : Expr := (Expr.app e11906 e612)
private abbrev e11992 : Expr := (Expr.lam e11889 e11991)
private abbrev e11993 : Expr := (Expr.app e11992 e11879)
private abbrev e11994 : Expr := (Expr.app e11913 e612)
private abbrev e11995 : Expr := (Expr.app e8140 e11854)
private abbrev e11996 : Expr := (Expr.app e11995 e11872)
private abbrev e11997 : Expr := (Expr.app e11996 e11912)
private abbrev e11998 : Expr := (Expr.lam e11921 e7)
private abbrev e11999 : Expr := (Expr.lam e11887 e11998)
private abbrev e12000 : Expr := (Expr.app e11999 e11872)
private abbrev e12001 : Expr := (Expr.lam e11921 e11872)
private abbrev e12002 : Expr := (Expr.app e12001 e11912)
private abbrev e12003 : Expr := (Expr.lam e1288 e9102)
private abbrev e12004 : Expr := (Expr.app e12003 e7836)
private abbrev e11657 : Expr := (Expr.app e11656 e11636)
private abbrev e11658 : Expr := (Expr.app e11645 e11657)
private abbrev e11628 : Expr := (Expr.app e11627 e5)
private abbrev e11637 : Expr := (Expr.app e11628 e11636)
private abbrev e11646 : Expr := (Expr.app e11645 e11637)
private abbrev e11647 : Expr := (Expr.lam e9958 e11646)
private abbrev e11648 : Expr := (Expr.app e9996 e11647)
private abbrev e12005 : Expr := (Expr.fvar 5 e9974)
private abbrev e11649 : Expr := (Expr.app e11648 e9975)
private abbrev e12006 : Expr := (Expr.pi e11625 e1)
private abbrev e11638 : Expr := (Expr.app e10169 e11637)
private abbrev e11639 : Expr := (Expr.lam e9958 e11638)
private abbrev e11640 : Expr := (Expr.app e9996 e11639)
private abbrev e11641 : Expr := (Expr.app e11640 e9975)
private abbrev e11642 : Expr := (Expr.lam e11625 e11641)
private abbrev e12007 : Expr := (Expr.pi e11624 e12006)
private abbrev e11629 : Expr := (Expr.app e11628 e8)
private abbrev e11630 : Expr := (Expr.app e10169 e11629)
private abbrev e11631 : Expr := (Expr.lam e9958 e11630)
private abbrev e11632 : Expr := (Expr.app e9996 e11631)
private abbrev e11633 : Expr := (Expr.app e11632 e9975)
private abbrev e11634 : Expr := (Expr.lam e11625 e11633)
private abbrev e11635 : Expr := (Expr.lam e11624 e11634)
private abbrev e12008 : Expr := (Expr.pi e1674 e1)
private abbrev e12009 : Expr := (Expr.pi e10168 e12008)
private abbrev e12010 : Expr := (Expr.pi e1 e12009)
private abbrev e12015 : Expr := (Expr.lam e11624 e12006)
private abbrev e12011 : Expr := (Expr.app e10164 e11623)
private abbrev e12016 : Expr := (Expr.app e12015 e11636)
private abbrev e12014 : Expr := (Expr.app e12011 e11636)
private abbrev e12012 : Expr := (Expr.app e12011 e5)
private abbrev e12013 : Expr := (Expr.pi e11624 e12012)
private abbrev e12017 : Expr := (Expr.pi e10451 e1)
private abbrev e12018 : Expr := (Expr.lam e10218 e12017)
private abbrev e12019 : Expr := (Expr.app e12018 e11500)
private abbrev e12020 : Expr := (Expr.app e11626 e8793)
private abbrev e12039 : Expr := (Expr.app e12020 e11655)
private abbrev e12040 : Expr := (Expr.app e12039 e11636)
private abbrev e12041 : Expr := (Expr.app e11645 e12040)
private abbrev e12021 : Expr := (Expr.app e12020 e5)
private abbrev e12029 : Expr := (Expr.app e12021 e11636)
private abbrev e12035 : Expr := (Expr.app e11645 e12029)
private abbrev e12036 : Expr := (Expr.lam e9958 e12035)
private abbrev e12037 : Expr := (Expr.app e9996 e12036)
private abbrev e12038 : Expr := (Expr.app e12037 e9975)
private abbrev e12030 : Expr := (Expr.app e10169 e12029)
private abbrev e12031 : Expr := (Expr.lam e9958 e12030)
private abbrev e12032 : Expr := (Expr.app e9996 e12031)
private abbrev e12033 : Expr := (Expr.app e12032 e9975)
private abbrev e12034 : Expr := (Expr.lam e11625 e12033)
private abbrev e12022 : Expr := (Expr.app e12021 e8)
private abbrev e12023 : Expr := (Expr.app e10169 e12022)
private abbrev e12024 : Expr := (Expr.lam e9958 e12023)
private abbrev e12025 : Expr := (Expr.app e9996 e12024)
private abbrev e12026 : Expr := (Expr.app e12025 e9975)
private abbrev e12027 : Expr := (Expr.lam e11625 e12026)
private abbrev e12028 : Expr := (Expr.lam e11624 e12027)
private abbrev e11483 : Expr := (Expr.app e11482 e5)
private abbrev e11497 : Expr := (Expr.app e11483 e10180)
private abbrev e11498 : Expr := (Expr.app e11497 e7836)
private abbrev e11499 : Expr := (Expr.lam e10218 e11498)
private abbrev e11494 : Expr := (Expr.app e11483 e11493)
private abbrev e11495 : Expr := (Expr.app e11494 e7836)
private abbrev e11496 : Expr := (Expr.lam e10218 e11495)
private abbrev e12042 : Expr := (Expr.pi e10218 e1)
private abbrev e12067 : Expr := (Expr.app e11324 e6137)
private abbrev e12050 : Expr := (Expr.app e11253 e6137)
private abbrev e12043 : Expr := (Expr.app e1493 e6135)
private abbrev e12044 : Expr := (Expr.app e7826 e12043)
private abbrev e12045 : Expr := (Expr.app e1496 e6135)
private abbrev e12046 : Expr := (Expr.app e12044 e12045)
private abbrev e12060 : Expr := (Expr.fvar 5 e12046)
private abbrev e12068 : Expr := (Expr.app e12067 e12060)
private abbrev e12061 : Expr := (Expr.app e12050 e12060)
private abbrev e12069 : Expr := (Expr.app e10099 e6137)
private abbrev e12055 : Expr := (Expr.app e9650 e6137)
private abbrev e12070 : Expr := (Expr.app e12069 e12060)
private abbrev e12064 : Expr := (Expr.app e12055 e12060)
private abbrev e12071 : Expr := (Expr.app e10146 e6137)
private abbrev e12072 : Expr := (Expr.app e1496 e6137)
private abbrev e12073 : Expr := (Expr.app e388 e6137)
private abbrev e12074 : Expr := (Expr.app e1670 e6137)
private abbrev e12075 : Expr := (Expr.app e12074 e5)
private abbrev e12076 : Expr := (Expr.app e12075 e10140)
private abbrev e12077 : Expr := (Expr.app e12076 e8)
private abbrev e12078 : Expr := (Expr.lam e12073 e12077)
private abbrev e12079 : Expr := (Expr.lam e1 e12078)
private abbrev e12080 : Expr := (Expr.lam e12072 e12079)
private abbrev e12081 : Expr := (Expr.app e12080 e12060)
private abbrev e12082 : Expr := (Expr.app e12076 e12060)
private abbrev e12083 : Expr := (Expr.lam e12073 e12082)
private abbrev e12084 : Expr := (Expr.lam e1 e12083)
private abbrev e12085 : Expr := (Expr.app e11345 e6137)
private abbrev e12086 : Expr := (Expr.app e12075 e11339)
private abbrev e12087 : Expr := (Expr.app e12086 e8)
private abbrev e12088 : Expr := (Expr.lam e12073 e12087)
private abbrev e12089 : Expr := (Expr.lam e1 e12088)
private abbrev e12090 : Expr := (Expr.lam e12072 e12089)
private abbrev e12091 : Expr := (Expr.app e12090 e12060)
private abbrev e12092 : Expr := (Expr.app e12086 e12060)
private abbrev e12093 : Expr := (Expr.lam e12073 e12092)
private abbrev e12094 : Expr := (Expr.lam e1 e12093)
private abbrev e12149 : Expr := (Expr.app e10203 e6837)
private abbrev e12097 : Expr := (Expr.app e1664 e6837)
private abbrev e12095 : Expr := (Expr.app e41 e6837)
private abbrev e12098 : Expr := (Expr.app e12095 e5)
private abbrev e12099 : Expr := (Expr.lam e12098 e1667)
private abbrev e12100 : Expr := (Expr.lam e1 e12099)
private abbrev e12150 : Expr := (Expr.app e12149 e12100)
private abbrev e12101 : Expr := (Expr.app e12097 e12100)
private abbrev e12151 : Expr := (Expr.app e12150 e6137)
private abbrev e12102 : Expr := (Expr.app e12101 e6137)
private abbrev e12096 : Expr := (Expr.app e12095 e6137)
private abbrev e12143 : Expr := (Expr.fvar 7 e12096)
private abbrev e12152 : Expr := (Expr.app e12151 e12143)
private abbrev e12144 : Expr := (Expr.app e12102 e12143)
private abbrev e12104 : Expr := (Expr.app e12095 e76)
private abbrev e12105 : Expr := (Expr.app e4523 e6837)
private abbrev e12106 : Expr := (Expr.app e1712 e12105)
private abbrev e12107 : Expr := (Expr.app e8843 e6837)
private abbrev e12108 : Expr := (Expr.app e12106 e12107)
private abbrev e12109 : Expr := (Expr.app e1838 e6837)
private abbrev e12110 : Expr := (Expr.app e12109 e4522)
private abbrev e12111 : Expr := (Expr.app e1056 e12110)
private abbrev e12112 : Expr := (Expr.app e1855 e6837)
private abbrev e12113 : Expr := (Expr.app e12112 e4522)
private abbrev e12114 : Expr := (Expr.app e12113 e127)
private abbrev e12115 : Expr := (Expr.app e12114 e11130)
private abbrev e12116 : Expr := (Expr.app e12115 e5)
private abbrev e12117 : Expr := (Expr.app e12116 e8)
private abbrev e12118 : Expr := (Expr.app e12111 e12117)
private abbrev e12119 : Expr := (Expr.lam e12105 e12118)
private abbrev e12120 : Expr := (Expr.app e12108 e12119)
private abbrev e12121 : Expr := (Expr.app e193 e12105)
private abbrev e12122 : Expr := (Expr.lam e12121 e6837)
private abbrev e12123 : Expr := (Expr.app e12120 e12122)
private abbrev e12124 : Expr := (Expr.lam e1674 e12123)
private abbrev e12125 : Expr := (Expr.lam e12104 e12124)
private abbrev e12126 : Expr := (Expr.lam e1 e12125)
private abbrev e12153 : Expr := (Expr.app e12152 e12126)
private abbrev e12145 : Expr := (Expr.app e12144 e12126)
private abbrev e12154 : Expr := (Expr.app e12153 e12060)
private abbrev e12146 : Expr := (Expr.app e12145 e12060)
private abbrev e12130 : Expr := (Expr.app e12114 e8793)
private abbrev e12131 : Expr := (Expr.app e12130 e5)
private abbrev e12132 : Expr := (Expr.app e12131 e8)
private abbrev e12133 : Expr := (Expr.app e12111 e12132)
private abbrev e12134 : Expr := (Expr.lam e12105 e12133)
private abbrev e12135 : Expr := (Expr.app e12108 e12134)
private abbrev e12136 : Expr := (Expr.app e12135 e12122)
private abbrev e12137 : Expr := (Expr.lam e1674 e12136)
private abbrev e12138 : Expr := (Expr.lam e12104 e12137)
private abbrev e12139 : Expr := (Expr.lam e1 e12138)
private abbrev e12155 : Expr := (Expr.app e12152 e12139)
private abbrev e12147 : Expr := (Expr.app e12144 e12139)
private abbrev e12156 : Expr := (Expr.app e12155 e12060)
private abbrev e12148 : Expr := (Expr.app e12147 e12060)
private abbrev e12157 : Expr := (Expr.pi e12098 e0)
private abbrev e12158 : Expr := (Expr.pi e1 e12157)
private abbrev e12159 : Expr := (Expr.pi e12104 e1508)
private abbrev e12160 : Expr := (Expr.pi e1 e12159)
private abbrev e12161 : Expr := (Expr.pi e12098 e851)
private abbrev e12162 : Expr := (Expr.lam e1 e12161)
private abbrev e12163 : Expr := (Expr.app e7988 e12162)
private abbrev e12164 : Expr := (Expr.app e12163 e8)
private abbrev e12165 : Expr := (Expr.app e12095 e612)
private abbrev e6838 : Expr := (Expr.app e32 e6837)
private abbrev e12166 : Expr := (Expr.app e1552 e6838)
private abbrev e12167 : Expr := (Expr.app e30 e6838)
private abbrev e12168 : Expr := (Expr.app e12167 e5)
private abbrev e12169 : Expr := (Expr.app e1561 e12165)
private abbrev e12170 : Expr := (Expr.app e12169 e127)
private abbrev e12171 : Expr := (Expr.app e12167 e8)
private abbrev e12172 : Expr := (Expr.app e12170 e12171)
private abbrev e12173 : Expr := (Expr.app e12172 e7)
private abbrev e12174 : Expr := (Expr.pi e12173 e190)
private abbrev e12175 : Expr := (Expr.pi e1556 e12174)
private abbrev e12176 : Expr := (Expr.lam e12168 e12175)
private abbrev e12177 : Expr := (Expr.lam e1 e12176)
private abbrev e12178 : Expr := (Expr.app e12166 e12177)
private abbrev e12179 : Expr := (Expr.app e12178 e612)
private abbrev e12180 : Expr := (Expr.app e12179 e5)
private abbrev e12181 : Expr := (Expr.app e986 e6838)
private abbrev e12182 : Expr := (Expr.app e12169 e7)
private abbrev e12183 : Expr := (Expr.app e12167 e6838)
private abbrev e12184 : Expr := (Expr.app e12182 e12183)
private abbrev e12185 : Expr := (Expr.app e1534 e6838)
private abbrev e12186 : Expr := (Expr.app e12184 e12185)
private abbrev e12187 : Expr := (Expr.pi e12186 e190)
private abbrev e12188 : Expr := (Expr.app e1578 e12187)
private abbrev e12189 : Expr := (Expr.app e1613 e6838)
private abbrev e12190 : Expr := (Expr.app e12189 e5)
private abbrev e12191 : Expr := (Expr.app e12188 e12190)
private abbrev e12192 : Expr := (Expr.lam e12181 e12191)
private abbrev e12193 : Expr := (Expr.app e12180 e12192)
private abbrev e12194 : Expr := (Expr.app e12167 e100)
private abbrev e12195 : Expr := (Expr.app e12170 e12194)
private abbrev e12196 : Expr := (Expr.app e728 e6838)
private abbrev e12197 : Expr := (Expr.app e12196 e8)
private abbrev e12198 : Expr := (Expr.app e12197 e7)
private abbrev e12199 : Expr := (Expr.app e12195 e12198)
private abbrev e12200 : Expr := (Expr.pi e12199 e190)
private abbrev e12201 : Expr := (Expr.app e1578 e12200)
private abbrev e12202 : Expr := (Expr.app e12201 e1629)
private abbrev e12203 : Expr := (Expr.lam e1619 e12202)
private abbrev e12204 : Expr := (Expr.lam e12168 e12203)
private abbrev e12205 : Expr := (Expr.lam e1 e12204)
private abbrev e12206 : Expr := (Expr.app e12193 e12205)
private abbrev e12207 : Expr := (Expr.app e12206 e1637)
private abbrev e12208 : Expr := (Expr.app e1646 e12165)
private abbrev e12209 : Expr := (Expr.app e12208 e5)
private abbrev e12210 : Expr := (Expr.app e12207 e12209)
private abbrev e12211 : Expr := (Expr.app e10193 e12210)
private abbrev e12212 : Expr := (Expr.lam e12165 e12211)
private abbrev e12213 : Expr := (Expr.app e12164 e12212)
private abbrev e12214 : Expr := (Expr.lam e12104 e237)
private abbrev e12215 : Expr := (Expr.lam e1 e12214)
private abbrev e12216 : Expr := (Expr.app e12213 e12215)
private abbrev e12217 : Expr := (Expr.app e12216 e7)
private abbrev e12218 : Expr := (Expr.lam e12160 e12217)
private abbrev e12219 : Expr := (Expr.lam e12098 e12218)
private abbrev e12220 : Expr := (Expr.lam e1 e12219)
private abbrev e12221 : Expr := (Expr.lam e12158 e12220)
private abbrev e12222 : Expr := (Expr.app e12221 e12100)
private abbrev e12223 : Expr := (Expr.app e12100 e33)
private abbrev e12224 : Expr := (Expr.app e12223 e5)
private abbrev e12225 : Expr := (Expr.pi e12104 e12224)
private abbrev e12226 : Expr := (Expr.pi e1 e12225)
private abbrev e12227 : Expr := (Expr.app e12100 e7)
private abbrev e12228 : Expr := (Expr.app e12227 e5)
private abbrev e12229 : Expr := (Expr.pi e12098 e12228)
private abbrev e12230 : Expr := (Expr.lam e1 e12229)
private abbrev e12231 : Expr := (Expr.app e7988 e12230)
private abbrev e12232 : Expr := (Expr.app e12231 e8)
private abbrev e12233 : Expr := (Expr.app e12100 e612)
private abbrev e12234 : Expr := (Expr.app e12233 e5)
private abbrev e12235 : Expr := (Expr.app e10192 e12234)
private abbrev e12236 : Expr := (Expr.app e12235 e12210)
private abbrev e12237 : Expr := (Expr.lam e12165 e12236)
private abbrev e12238 : Expr := (Expr.app e12232 e12237)
private abbrev e12239 : Expr := (Expr.app e12238 e12215)
private abbrev e12240 : Expr := (Expr.app e12239 e7)
private abbrev e12241 : Expr := (Expr.lam e12226 e12240)
private abbrev e12242 : Expr := (Expr.lam e12098 e12241)
private abbrev e12243 : Expr := (Expr.lam e1 e12242)
private abbrev e12244 : Expr := (Expr.app e12243 e6137)
private abbrev e12245 : Expr := (Expr.app e12231 e6137)
private abbrev e12246 : Expr := (Expr.app e12245 e12237)
private abbrev e12247 : Expr := (Expr.app e12246 e12215)
private abbrev e12248 : Expr := (Expr.app e12247 e7)
private abbrev e12249 : Expr := (Expr.lam e12226 e12248)
private abbrev e12250 : Expr := (Expr.lam e12096 e12249)
private abbrev e12251 : Expr := (Expr.app e12250 e12143)
private abbrev e12252 : Expr := (Expr.app e12247 e12143)
private abbrev e12253 : Expr := (Expr.lam e12226 e12252)
private abbrev e12254 : Expr := (Expr.app e12253 e12139)
private abbrev e12255 : Expr := (Expr.app e12139 e7)
private abbrev e12256 : Expr := (Expr.app e12255 e5)
private abbrev e12257 : Expr := (Expr.lam e12104 e12256)
private abbrev e12258 : Expr := (Expr.lam e1 e12257)
private abbrev e12259 : Expr := (Expr.app e12246 e12258)
private abbrev e12260 : Expr := (Expr.app e12259 e12143)
private abbrev e12261 : Expr := (Expr.app e12260 e12060)
private abbrev e12262 : Expr := (Expr.app e12253 e12126)
private abbrev e12263 : Expr := (Expr.app e12126 e7)
private abbrev e12264 : Expr := (Expr.app e12263 e5)
private abbrev e12265 : Expr := (Expr.lam e12104 e12264)
private abbrev e12266 : Expr := (Expr.lam e1 e12265)
private abbrev e12267 : Expr := (Expr.app e12246 e12266)
private abbrev e12268 : Expr := (Expr.app e12267 e12143)
private abbrev e12269 : Expr := (Expr.app e12268 e12060)
private abbrev e12270 : Expr := (Expr.app e8059 e12230)
private abbrev e12271 : Expr := (Expr.app e12270 e6137)
private abbrev e12272 : Expr := (Expr.app e12271 e12237)
private abbrev e12273 : Expr := (Expr.app e12272 e12266)
private abbrev e12274 : Expr := (Expr.app e12273 e12143)
private abbrev e12275 : Expr := (Expr.app e12274 e12060)
private abbrev e12276 : Expr := (Expr.app e12272 e12258)
private abbrev e12277 : Expr := (Expr.app e12276 e12143)
private abbrev e12278 : Expr := (Expr.app e12277 e12060)
private abbrev e12279 : Expr := (Expr.app e12230 e612)
private abbrev e12280 : Expr := (Expr.app e12230 e76)
private abbrev e12281 : Expr := (Expr.pi e1 e12280)
private abbrev e12282 : Expr := (Expr.app e7825 e12230)
private abbrev e12283 : Expr := (Expr.app e12282 e7)
private abbrev e12284 : Expr := (Expr.app e12230 e5)
private abbrev e12285 : Expr := (Expr.lam e12284 e216)
private abbrev e12286 : Expr := (Expr.lam e1 e12285)
private abbrev e12287 : Expr := (Expr.app e12283 e12286)
private abbrev e12288 : Expr := (Expr.app e12287 e8)
private abbrev e12289 : Expr := (Expr.lam e12281 e12288)
private abbrev e12290 : Expr := (Expr.lam e12279 e12289)
private abbrev e12291 : Expr := (Expr.lam e1 e12290)
private abbrev e12292 : Expr := (Expr.app e12291 e6137)
private abbrev e12293 : Expr := (Expr.app e12287 e6137)
private abbrev e12294 : Expr := (Expr.lam e12281 e12293)
private abbrev e12295 : Expr := (Expr.lam e12279 e12294)
private abbrev e12296 : Expr := (Expr.app e12295 e12237)
private abbrev e12297 : Expr := (Expr.app e12282 e12237)
private abbrev e12298 : Expr := (Expr.app e12297 e12286)
private abbrev e12299 : Expr := (Expr.app e12298 e6137)
private abbrev e12300 : Expr := (Expr.lam e12281 e12299)
private abbrev e12301 : Expr := (Expr.app e12300 e12258)
private abbrev e12302 : Expr := (Expr.app e12258 e7)
private abbrev e12303 : Expr := (Expr.lam e12284 e12302)
private abbrev e12304 : Expr := (Expr.lam e1 e12303)
private abbrev e12305 : Expr := (Expr.app e12297 e12304)
private abbrev e12306 : Expr := (Expr.app e12305 e6137)
private abbrev e12307 : Expr := (Expr.app e7919 e12230)
private abbrev e12308 : Expr := (Expr.app e12307 e12237)
private abbrev e12309 : Expr := (Expr.app e12308 e12304)
private abbrev e12310 : Expr := (Expr.app e12309 e6135)
private abbrev e12311 : Expr := (Expr.app e12230 e33)
private abbrev e12312 : Expr := (Expr.pi e12284 e12311)
private abbrev e12313 : Expr := (Expr.pi e1 e12312)
private abbrev e12314 : Expr := (Expr.app e12282 e8)
private abbrev e12315 : Expr := (Expr.app e12314 e7)
private abbrev e12316 : Expr := (Expr.app e12315 e5)
private abbrev e12317 : Expr := (Expr.app e521 e12316)
private abbrev e12318 : Expr := (Expr.lam e1 e12317)
private abbrev e12319 : Expr := (Expr.lam e12313 e12318)
private abbrev e12320 : Expr := (Expr.lam e12279 e12319)
private abbrev e12321 : Expr := (Expr.app e12320 e12237)
private abbrev e12322 : Expr := (Expr.app e12297 e7)
private abbrev e12323 : Expr := (Expr.app e12322 e5)
private abbrev e12324 : Expr := (Expr.app e521 e12323)
private abbrev e12325 : Expr := (Expr.lam e1 e12324)
private abbrev e12326 : Expr := (Expr.lam e12313 e12325)
private abbrev e12327 : Expr := (Expr.app e12326 e12304)
private abbrev e12328 : Expr := (Expr.app e12304 e5)
private abbrev e12329 : Expr := (Expr.app e12305 e5)
private abbrev e12330 : Expr := (Expr.app e12328 e12329)
private abbrev e12331 : Expr := (Expr.lam e1 e12330)
private abbrev e12332 : Expr := (Expr.app e12331 e6135)
private abbrev e12333 : Expr := (Expr.app e12304 e6135)
private abbrev e12334 : Expr := (Expr.app e12305 e6135)
private abbrev e12335 : Expr := (Expr.app e12333 e12334)
private abbrev e12336 : Expr := (Expr.app e12230 e6135)
private abbrev e12337 : Expr := (Expr.app e12258 e6135)
private abbrev e12338 : Expr := (Expr.lam e12336 e12337)
private abbrev e12339 : Expr := (Expr.app e12338 e12334)
private abbrev e12340 : Expr := (Expr.app e12139 e6135)
private abbrev e12341 : Expr := (Expr.app e12340 e5)
private abbrev e12342 : Expr := (Expr.lam e12096 e12341)
private abbrev e12343 : Expr := (Expr.app e12342 e12143)
private abbrev e12344 : Expr := (Expr.app e12340 e12143)
private abbrev e12345 : Expr := (Expr.app e12113 e6135)
private abbrev e12346 : Expr := (Expr.app e12345 e8793)
private abbrev e12347 : Expr := (Expr.app e12346 e5)
private abbrev e12348 : Expr := (Expr.app e12347 e8)
private abbrev e12349 : Expr := (Expr.app e12111 e12348)
private abbrev e12350 : Expr := (Expr.lam e12105 e12349)
private abbrev e12351 : Expr := (Expr.app e12108 e12350)
private abbrev e12352 : Expr := (Expr.app e12351 e12122)
private abbrev e12353 : Expr := (Expr.lam e12072 e12352)
private abbrev e12354 : Expr := (Expr.lam e12096 e12353)
private abbrev e12355 : Expr := (Expr.app e12354 e12143)
private abbrev e12356 : Expr := (Expr.app e12347 e12143)
private abbrev e12357 : Expr := (Expr.app e12111 e12356)
private abbrev e12358 : Expr := (Expr.lam e12105 e12357)
private abbrev e12359 : Expr := (Expr.app e12108 e12358)
private abbrev e12360 : Expr := (Expr.app e12359 e12122)
private abbrev e12361 : Expr := (Expr.lam e12072 e12360)
private abbrev e12362 : Expr := (Expr.app e12361 e12060)
private abbrev e12363 : Expr := (Expr.proj 7 0 e12060)
private abbrev e12364 : Expr := (Expr.app e12363 e12110)
private abbrev e12365 : Expr := (Expr.app e12364 e12356)
private abbrev e12366 : Expr := (Expr.lam e12105 e12365)
private abbrev e12367 : Expr := (Expr.app e12108 e12366)
private abbrev e12368 : Expr := (Expr.app e12367 e12122)
private abbrev e12369 : Expr := (Expr.app e12300 e12266)
private abbrev e12370 : Expr := (Expr.app e12266 e7)
private abbrev e12371 : Expr := (Expr.lam e12284 e12370)
private abbrev e12372 : Expr := (Expr.lam e1 e12371)
private abbrev e12373 : Expr := (Expr.app e12297 e12372)
private abbrev e12374 : Expr := (Expr.app e12373 e6137)
private abbrev e12375 : Expr := (Expr.app e12308 e12372)
private abbrev e12376 : Expr := (Expr.app e12375 e6135)
private abbrev e12377 : Expr := (Expr.app e12326 e12372)
private abbrev e12378 : Expr := (Expr.app e12372 e5)
private abbrev e12379 : Expr := (Expr.app e12373 e5)
private abbrev e12380 : Expr := (Expr.app e12378 e12379)
private abbrev e12381 : Expr := (Expr.lam e1 e12380)
private abbrev e12382 : Expr := (Expr.app e12381 e6135)
private abbrev e12383 : Expr := (Expr.app e12372 e6135)
private abbrev e12384 : Expr := (Expr.app e12373 e6135)
private abbrev e12385 : Expr := (Expr.app e12383 e12384)
private abbrev e12386 : Expr := (Expr.app e12266 e6135)
private abbrev e12387 : Expr := (Expr.lam e12336 e12386)
private abbrev e12388 : Expr := (Expr.app e12387 e12384)
private abbrev e12389 : Expr := (Expr.app e12126 e6135)
private abbrev e12390 : Expr := (Expr.app e12389 e5)
private abbrev e12391 : Expr := (Expr.lam e12096 e12390)
private abbrev e12392 : Expr := (Expr.app e12391 e12143)
private abbrev e12393 : Expr := (Expr.app e12389 e12143)
private abbrev e12394 : Expr := (Expr.app e12345 e11130)
private abbrev e12395 : Expr := (Expr.app e12394 e5)
private abbrev e12396 : Expr := (Expr.app e12395 e8)
private abbrev e12397 : Expr := (Expr.app e12111 e12396)
private abbrev e12398 : Expr := (Expr.lam e12105 e12397)
private abbrev e12399 : Expr := (Expr.app e12108 e12398)
private abbrev e12400 : Expr := (Expr.app e12399 e12122)
private abbrev e12401 : Expr := (Expr.lam e12072 e12400)
private abbrev e12402 : Expr := (Expr.lam e12096 e12401)
private abbrev e12403 : Expr := (Expr.app e12402 e12143)
private abbrev e12404 : Expr := (Expr.app e12395 e12143)
private abbrev e12405 : Expr := (Expr.app e12111 e12404)
private abbrev e12406 : Expr := (Expr.lam e12105 e12405)
private abbrev e12407 : Expr := (Expr.app e12108 e12406)
private abbrev e12408 : Expr := (Expr.app e12407 e12122)
private abbrev e12409 : Expr := (Expr.lam e12072 e12408)
private abbrev e12410 : Expr := (Expr.app e12409 e12060)
private abbrev e12411 : Expr := (Expr.app e12364 e12404)
private abbrev e12412 : Expr := (Expr.lam e12105 e12411)
private abbrev e12413 : Expr := (Expr.app e12108 e12412)
private abbrev e12414 : Expr := (Expr.app e12413 e12122)
private abbrev e12422 : Expr := (Expr.app e252 e6837)
private abbrev e12423 : Expr := (Expr.app e12095 e1844)
private abbrev e12424 : Expr := (Expr.app e12109 e132)
private abbrev e12425 : Expr := (Expr.app e41 e12424)
private abbrev e12426 : Expr := (Expr.app e12425 e127)
private abbrev e12427 : Expr := (Expr.pi e12423 e12426)
private abbrev e12428 : Expr := (Expr.pi e12422 e12427)
private abbrev e12429 : Expr := (Expr.pi e333 e12428)
private abbrev e12430 : Expr := (Expr.pi e1 e12429)
private abbrev e12431 : Expr := (Expr.pi e1 e12430)
private abbrev e12432 : Expr := (Expr.app e41 e12110)
private abbrev e12433 : Expr := (Expr.app e12432 e127)
private abbrev e12434 : Expr := (Expr.pi e12423 e12433)
private abbrev e12435 : Expr := (Expr.pi e12105 e12434)
private abbrev e12436 : Expr := (Expr.pi e8782 e12435)
private abbrev e12437 : Expr := (Expr.pi e1 e12436)
private abbrev e12438 : Expr := (Expr.app e1313 e6135)
private abbrev e12439 : Expr := (Expr.app e12438 e1318)
private abbrev e12440 : Expr := (Expr.app e12095 e12439)
private abbrev e12441 : Expr := (Expr.app e12432 e6135)
private abbrev e12442 : Expr := (Expr.pi e12440 e12441)
private abbrev e12443 : Expr := (Expr.pi e12105 e12442)
private abbrev e12444 : Expr := (Expr.pi e8782 e12443)
private abbrev e12415 : Expr := (Expr.fvar 8 e12105)
private abbrev e12416 : Expr := (Expr.app e12394 e12415)
private abbrev e12417 : Expr := (Expr.app e12416 e12143)
private abbrev e12419 : Expr := (Expr.app e12346 e12415)
private abbrev e12420 : Expr := (Expr.app e12419 e12143)
private abbrev e12418 : Expr := (Expr.app e12364 e12417)
private abbrev e12421 : Expr := (Expr.app e12364 e12420)
private abbrev e12451 : Expr := (Expr.app e388 e6135)
private abbrev e12452 : Expr := (Expr.pi e12451 e1)
private abbrev e12453 : Expr := (Expr.pi e1 e12452)
private abbrev e12454 : Expr := (Expr.pi e12441 e1)
private abbrev e12455 : Expr := (Expr.app e4391 e6837)
private abbrev e12456 : Expr := (Expr.app e12455 e6137)
private abbrev e12457 : Expr := (Expr.app e12455 e12439)
private abbrev e12458 : Expr := (Expr.app e4396 e6837)
private abbrev e12459 : Expr := (Expr.app e12458 e12439)
private abbrev e12460 : Expr := (Expr.app e12458 e6137)
private abbrev e12461 : Expr := (Expr.app e38 e6837)
private abbrev e12462 : Expr := (Expr.app e12461 e6137)
private abbrev e12463 : Expr := (Expr.app e12461 e12439)
private abbrev e12464 : Expr := (Expr.app e7715 e6135)
private abbrev e12465 : Expr := (Expr.app e12464 e1318)
private abbrev e12466 : Expr := (Expr.app e7727 e6135)
private abbrev e12467 : Expr := (Expr.app e12466 e1318)
private abbrev e12468 : Expr := (Expr.app e7762 e6135)
private abbrev e12469 : Expr := (Expr.app e7758 e6135)
private abbrev e12470 : Expr := (Expr.app e12469 e5)
private abbrev e12471 : Expr := (Expr.lam e1 e12470)
private abbrev e12472 : Expr := (Expr.app e12471 e1318)
private abbrev e12473 : Expr := (Expr.app e12469 e1318)
private abbrev e12474 : Expr := (Expr.app e7773 e6135)
private abbrev e12475 : Expr := (Expr.app e12474 e1318)
private abbrev e12476 : Expr := (Expr.app e7778 e6135)
private abbrev e12477 : Expr := (Expr.app e12476 e1318)
private abbrev e12478 : Expr := (Expr.app e1309 e6135)
private abbrev e12479 : Expr := (Expr.app e12478 e1318)
private abbrev e12482 : Expr := (Expr.app e1305 e6135)
private abbrev e12483 : Expr := (Expr.lam e1 e12482)
private abbrev e12480 : Expr := (Expr.app e1308 e6135)
private abbrev e12484 : Expr := (Expr.app e12483 e1318)
private abbrev e12481 : Expr := (Expr.app e12480 e1318)
private abbrev e12485 : Expr := (Expr.app e7789 e6135)
private abbrev e12486 : Expr := (Expr.app e7805 e6135)
private abbrev e12487 : Expr := (Expr.app e7823 e6135)
private abbrev e12488 : Expr := (Expr.app e7964 e6135)
private abbrev e12489 : Expr := (Expr.app e7969 e6135)
private abbrev e12490 : Expr := (Expr.app e7980 e6135)
private abbrev e12491 : Expr := (Expr.app e1285 e6135)
private abbrev e12492 : Expr := (Expr.app e12491 e7910)
private abbrev e12493 : Expr := (Expr.app e12492 e1290)
private abbrev e12494 : Expr := (Expr.app e12493 e1298)
private abbrev e12495 : Expr := (Expr.app e12494 e7949)
private abbrev e12496 : Expr := (Expr.app e7998 e6135)
private abbrev e12497 : Expr := (Expr.app e12496 e7910)
private abbrev e12498 : Expr := (Expr.app e12497 e1290)
private abbrev e12499 : Expr := (Expr.app e12498 e1298)
private abbrev e12500 : Expr := (Expr.app e12499 e7949)
private abbrev e12501 : Expr := (Expr.app e8021 e6135)
private abbrev e12502 : Expr := (Expr.app e1284 e6135)
private abbrev e12503 : Expr := (Expr.app e12502 e5)
private abbrev e12504 : Expr := (Expr.lam e1 e12503)
private abbrev e12505 : Expr := (Expr.app e7988 e12504)
private abbrev e12506 : Expr := (Expr.app e12505 e8)
private abbrev e12507 : Expr := (Expr.app e7 e6135)
private abbrev e12508 : Expr := (Expr.app e12506 e12507)
private abbrev e12509 : Expr := (Expr.app e12507 e5)
private abbrev e12510 : Expr := (Expr.lam e1 e12509)
private abbrev e12511 : Expr := (Expr.app e12508 e12510)
private abbrev e12512 : Expr := (Expr.lam e8010 e12511)
private abbrev e12513 : Expr := (Expr.lam e8006 e12512)
private abbrev e12514 : Expr := (Expr.lam e1 e12513)
private abbrev e12515 : Expr := (Expr.app e12514 e7910)
private abbrev e12516 : Expr := (Expr.app e12505 e7910)
private abbrev e12517 : Expr := (Expr.app e12516 e12507)
private abbrev e12518 : Expr := (Expr.app e12517 e12510)
private abbrev e12519 : Expr := (Expr.lam e8010 e12518)
private abbrev e12520 : Expr := (Expr.lam e8006 e12519)
private abbrev e12521 : Expr := (Expr.app e12520 e1290)
private abbrev e12522 : Expr := (Expr.app e1290 e6135)
private abbrev e12523 : Expr := (Expr.app e12516 e12522)
private abbrev e12524 : Expr := (Expr.app e12523 e12510)
private abbrev e12525 : Expr := (Expr.lam e8010 e12524)
private abbrev e12526 : Expr := (Expr.app e12525 e1298)
private abbrev e12527 : Expr := (Expr.app e1298 e6135)
private abbrev e12528 : Expr := (Expr.app e12527 e5)
private abbrev e12529 : Expr := (Expr.lam e1 e12528)
private abbrev e12530 : Expr := (Expr.app e12523 e12529)
private abbrev e12531 : Expr := (Expr.app e12530 e7949)
private abbrev e12532 : Expr := (Expr.app e8059 e12504)
private abbrev e12533 : Expr := (Expr.app e12532 e7910)
private abbrev e12534 : Expr := (Expr.app e12533 e12522)
private abbrev e12535 : Expr := (Expr.app e12534 e12529)
private abbrev e12536 : Expr := (Expr.app e12535 e7949)
private abbrev e12537 : Expr := (Expr.app e12504 e612)
private abbrev e12538 : Expr := (Expr.app e12504 e76)
private abbrev e12539 : Expr := (Expr.pi e1 e12538)
private abbrev e12540 : Expr := (Expr.app e7825 e12504)
private abbrev e12541 : Expr := (Expr.app e12540 e7)
private abbrev e12542 : Expr := (Expr.app e12504 e5)
private abbrev e12543 : Expr := (Expr.lam e12542 e216)
private abbrev e12544 : Expr := (Expr.lam e1 e12543)
private abbrev e12545 : Expr := (Expr.app e12541 e12544)
private abbrev e12546 : Expr := (Expr.app e12545 e8)
private abbrev e12547 : Expr := (Expr.lam e12539 e12546)
private abbrev e12548 : Expr := (Expr.lam e12537 e12547)
private abbrev e12549 : Expr := (Expr.lam e1 e12548)
private abbrev e12550 : Expr := (Expr.app e12549 e7910)
private abbrev e12551 : Expr := (Expr.app e12545 e7910)
private abbrev e12552 : Expr := (Expr.lam e12539 e12551)
private abbrev e12553 : Expr := (Expr.lam e12537 e12552)
private abbrev e12554 : Expr := (Expr.app e12553 e12522)
private abbrev e12555 : Expr := (Expr.app e12540 e12522)
private abbrev e12556 : Expr := (Expr.app e12555 e12544)
private abbrev e12557 : Expr := (Expr.app e12556 e7910)
private abbrev e12558 : Expr := (Expr.lam e12539 e12557)
private abbrev e12559 : Expr := (Expr.app e12558 e12529)
private abbrev e12560 : Expr := (Expr.app e12529 e7)
private abbrev e12561 : Expr := (Expr.lam e12542 e12560)
private abbrev e12562 : Expr := (Expr.lam e1 e12561)
private abbrev e12563 : Expr := (Expr.app e12555 e12562)
private abbrev e12564 : Expr := (Expr.app e12563 e7910)
private abbrev e12565 : Expr := (Expr.app e7919 e12504)
private abbrev e12566 : Expr := (Expr.app e12565 e12522)
private abbrev e12567 : Expr := (Expr.app e12566 e12562)
private abbrev e12568 : Expr := (Expr.app e12567 e56)
private abbrev e12569 : Expr := (Expr.app e12504 e33)
private abbrev e12570 : Expr := (Expr.pi e12542 e12569)
private abbrev e12571 : Expr := (Expr.pi e1 e12570)
private abbrev e12572 : Expr := (Expr.app e12540 e8)
private abbrev e12573 : Expr := (Expr.app e12572 e7)
private abbrev e12574 : Expr := (Expr.app e12573 e5)
private abbrev e12575 : Expr := (Expr.app e521 e12574)
private abbrev e12576 : Expr := (Expr.lam e1 e12575)
private abbrev e12577 : Expr := (Expr.lam e12571 e12576)
private abbrev e12578 : Expr := (Expr.lam e12537 e12577)
private abbrev e12579 : Expr := (Expr.app e12578 e12522)
private abbrev e12580 : Expr := (Expr.app e12555 e7)
private abbrev e12581 : Expr := (Expr.app e12580 e5)
private abbrev e12582 : Expr := (Expr.app e521 e12581)
private abbrev e12583 : Expr := (Expr.lam e1 e12582)
private abbrev e12584 : Expr := (Expr.lam e12571 e12583)
private abbrev e12585 : Expr := (Expr.app e12584 e12562)
private abbrev e12586 : Expr := (Expr.app e12562 e5)
private abbrev e12587 : Expr := (Expr.app e12563 e5)
private abbrev e12588 : Expr := (Expr.app e12586 e12587)
private abbrev e12589 : Expr := (Expr.lam e1 e12588)
private abbrev e12590 : Expr := (Expr.app e12589 e56)
private abbrev e12591 : Expr := (Expr.app e12562 e56)
private abbrev e12592 : Expr := (Expr.app e12563 e56)
private abbrev e12593 : Expr := (Expr.app e12591 e12592)
private abbrev e12594 : Expr := (Expr.app e12504 e56)
private abbrev e12595 : Expr := (Expr.app e12529 e56)
private abbrev e12596 : Expr := (Expr.lam e12594 e12595)
private abbrev e12597 : Expr := (Expr.app e12596 e12592)
private abbrev e12598 : Expr := (Expr.app e12527 e56)
private abbrev e12599 : Expr := (Expr.app e1293 e6135)
private abbrev e12600 : Expr := (Expr.app e32 e12599)
private abbrev e12601 : Expr := (Expr.lam e1292 e12600)
private abbrev e12602 : Expr := (Expr.lam e1 e12601)
private abbrev e12603 : Expr := (Expr.app e12602 e56)
private abbrev e12604 : Expr := (Expr.lam e7971 e12600)
private abbrev e12605 : Expr := (Expr.app e12604 e7949)
private abbrev e12606 : Expr := (Expr.app e8134 e6135)
private abbrev e12607 : Expr := (Expr.app e32 e12606)
private abbrev e12608 : Expr := (Expr.app e7889 e6135)
private abbrev e12609 : Expr := (Expr.app e8151 e6135)
private abbrev e12610 : Expr := (Expr.app e8161 e6135)
private abbrev e12611 : Expr := (Expr.app e12491 e612)
private abbrev e12612 : Expr := (Expr.app e12611 e1290)
private abbrev e12613 : Expr := (Expr.app e12612 e1298)
private abbrev e12614 : Expr := (Expr.app e12613 e7836)
private abbrev e12615 : Expr := (Expr.app e12496 e612)
private abbrev e12616 : Expr := (Expr.app e12615 e1290)
private abbrev e12617 : Expr := (Expr.app e12616 e1298)
private abbrev e12618 : Expr := (Expr.app e12617 e7836)
private abbrev e12619 : Expr := (Expr.app e12514 e612)
private abbrev e12620 : Expr := (Expr.app e12505 e612)
private abbrev e12621 : Expr := (Expr.app e12620 e12507)
private abbrev e12622 : Expr := (Expr.app e12621 e12510)
private abbrev e12623 : Expr := (Expr.lam e8010 e12622)
private abbrev e12624 : Expr := (Expr.lam e8006 e12623)
private abbrev e12625 : Expr := (Expr.app e12624 e1290)
private abbrev e12626 : Expr := (Expr.app e12620 e12522)
private abbrev e12627 : Expr := (Expr.app e12626 e12510)
private abbrev e12628 : Expr := (Expr.lam e8010 e12627)
private abbrev e12629 : Expr := (Expr.app e12628 e1298)
private abbrev e12630 : Expr := (Expr.app e12626 e12529)
private abbrev e12631 : Expr := (Expr.app e12630 e7836)
private abbrev e12632 : Expr := (Expr.app e12532 e612)
private abbrev e12633 : Expr := (Expr.app e12632 e12522)
private abbrev e12634 : Expr := (Expr.app e12633 e12529)
private abbrev e12635 : Expr := (Expr.app e12634 e7836)
private abbrev e12636 : Expr := (Expr.app e12549 e612)
private abbrev e12637 : Expr := (Expr.app e12545 e612)
private abbrev e12638 : Expr := (Expr.lam e12539 e12637)
private abbrev e12639 : Expr := (Expr.lam e12537 e12638)
private abbrev e12640 : Expr := (Expr.app e12639 e12522)
private abbrev e12641 : Expr := (Expr.app e12556 e612)
private abbrev e12642 : Expr := (Expr.lam e12539 e12641)
private abbrev e12643 : Expr := (Expr.app e12642 e12529)
private abbrev e12644 : Expr := (Expr.app e12563 e612)
private abbrev e12645 : Expr := (Expr.app e8140 e12504)
private abbrev e12646 : Expr := (Expr.app e12645 e12522)
private abbrev e12647 : Expr := (Expr.app e12646 e12562)
private abbrev e12648 : Expr := (Expr.lam e12571 e7)
private abbrev e12649 : Expr := (Expr.lam e12537 e12648)
private abbrev e12650 : Expr := (Expr.app e12649 e12522)
private abbrev e12651 : Expr := (Expr.lam e12571 e12522)
private abbrev e12652 : Expr := (Expr.app e12651 e12562)
private abbrev e12653 : Expr := (Expr.lam e1288 e6135)
private abbrev e12654 : Expr := (Expr.app e12653 e7836)
private abbrev e12655 : Expr := (Expr.pi e12160 e1511)
private abbrev e12656 : Expr := (Expr.pi e12098 e12655)
private abbrev e12657 : Expr := (Expr.pi e1 e12656)
private abbrev e12658 : Expr := (Expr.pi e12158 e12657)
private abbrev e12659 : Expr := (Expr.fvar 7 e1)
private abbrev e12660 : Expr := (Expr.app e12095 e12659)
private abbrev e12661 : Expr := (Expr.app e1496 e12659)
private abbrev e12662 : Expr := (Expr.pi e12661 e1)
private abbrev e12665 : Expr := (Expr.fvar 8 e12661)
private abbrev e12666 : Expr := (Expr.pi e12660 e0)
private abbrev e12663 : Expr := (Expr.lam e12660 e12662)
private abbrev e12664 : Expr := (Expr.fvar 8 e12660)
private abbrev e12667 : Expr := (Expr.app e12100 e8)
private abbrev e12668 : Expr := (Expr.app e12667 e7)
private abbrev e12669 : Expr := (Expr.pi e12226 e12668)
private abbrev e12670 : Expr := (Expr.pi e12098 e12669)
private abbrev e12671 : Expr := (Expr.pi e1 e12670)
private abbrev e12672 : Expr := (Expr.app e12100 e6137)
private abbrev e12673 : Expr := (Expr.app e12672 e7)
private abbrev e12674 : Expr := (Expr.pi e12226 e12673)
private abbrev e12675 : Expr := (Expr.pi e12096 e12674)
private abbrev e12676 : Expr := (Expr.app e12672 e12143)
private abbrev e12677 : Expr := (Expr.pi e12226 e12676)
private abbrev e12678 : Expr := (Expr.app e32 e12659)
private abbrev e12679 : Expr := (Expr.app e12095 e12678)
private abbrev e12680 : Expr := (Expr.app e1496 e12678)
private abbrev e12705 : Expr := (Expr.app e117 e12105)
private abbrev e12706 : Expr := (Expr.pi e12105 e1)
private abbrev e12707 : Expr := (Expr.pi e12121 e1)
private abbrev e12708 : Expr := (Expr.pi e12707 e1)
private abbrev e12709 : Expr := (Expr.pi e12706 e12708)
private abbrev e12710 : Expr := (Expr.pi e12705 e12709)
private abbrev e12698 : Expr := (Expr.fvar 9 e12680)
private abbrev e12715 : Expr := (Expr.app e10461 e12678)
private abbrev e12716 : Expr := (Expr.app e10468 e12678)
private abbrev e12717 : Expr := (Expr.app e10466 e12678)
private abbrev e12718 : Expr := (Expr.app e10499 e12659)
private abbrev e12719 : Expr := (Expr.app e10504 e12659)
private abbrev e12720 : Expr := (Expr.app e10465 e12659)
private abbrev e12721 : Expr := (Expr.app e10466 e12659)
private abbrev e12722 : Expr := (Expr.app e12720 e12721)
private abbrev e12723 : Expr := (Expr.app e1493 e12659)
private abbrev e12724 : Expr := (Expr.app e7826 e12723)
private abbrev e12725 : Expr := (Expr.app e12724 e5)
private abbrev e12726 : Expr := (Expr.lam e0 e12725)
private abbrev e12727 : Expr := (Expr.app e12726 e12721)
private abbrev e12728 : Expr := (Expr.app e12724 e12721)
private abbrev e12699 : Expr := (Expr.proj 7 0 e12698)
private abbrev e12735 : Expr := (Expr.app e388 e12659)
private abbrev e12736 : Expr := (Expr.pi e12735 e1)
private abbrev e12737 : Expr := (Expr.pi e1 e12736)
private abbrev e12738 : Expr := (Expr.app e12432 e12659)
private abbrev e12739 : Expr := (Expr.pi e12738 e1)
private abbrev e12700 : Expr := (Expr.app e12699 e12110)
private abbrev e12740 : Expr := (Expr.app e1313 e12659)
private abbrev e12741 : Expr := (Expr.app e12740 e1318)
private abbrev e12742 : Expr := (Expr.app e12095 e12741)
private abbrev e12743 : Expr := (Expr.pi e12742 e12738)
private abbrev e12744 : Expr := (Expr.pi e12105 e12743)
private abbrev e12745 : Expr := (Expr.pi e8782 e12744)
private abbrev e12681 : Expr := (Expr.app e12113 e12659)
private abbrev e12682 : Expr := (Expr.app e12681 e11130)
private abbrev e12711 : Expr := (Expr.fvar 10 e12105)
private abbrev e12712 : Expr := (Expr.app e12682 e12711)
private abbrev e12691 : Expr := (Expr.fvar 8 e12679)
private abbrev e12746 : Expr := (Expr.app e12455 e12678)
private abbrev e12747 : Expr := (Expr.app e12455 e12741)
private abbrev e12748 : Expr := (Expr.app e12458 e12741)
private abbrev e12749 : Expr := (Expr.app e12458 e12678)
private abbrev e12750 : Expr := (Expr.app e12461 e12678)
private abbrev e12751 : Expr := (Expr.app e12461 e12741)
private abbrev e12752 : Expr := (Expr.app e7715 e12659)
private abbrev e12753 : Expr := (Expr.app e12752 e1318)
private abbrev e12754 : Expr := (Expr.app e7727 e12659)
private abbrev e12755 : Expr := (Expr.app e12754 e1318)
private abbrev e12756 : Expr := (Expr.app e7762 e12659)
private abbrev e12757 : Expr := (Expr.app e7758 e12659)
private abbrev e12758 : Expr := (Expr.app e12757 e5)
private abbrev e12759 : Expr := (Expr.lam e1 e12758)
private abbrev e12760 : Expr := (Expr.app e12759 e1318)
private abbrev e12761 : Expr := (Expr.app e12757 e1318)
private abbrev e12762 : Expr := (Expr.app e7773 e12659)
private abbrev e12763 : Expr := (Expr.app e12762 e1318)
private abbrev e12764 : Expr := (Expr.app e7778 e12659)
private abbrev e12765 : Expr := (Expr.app e12764 e1318)
private abbrev e12766 : Expr := (Expr.app e1309 e12659)
private abbrev e12767 : Expr := (Expr.app e12766 e1318)
private abbrev e12770 : Expr := (Expr.app e1305 e12659)
private abbrev e12771 : Expr := (Expr.lam e1 e12770)
private abbrev e12768 : Expr := (Expr.app e1308 e12659)
private abbrev e12772 : Expr := (Expr.app e12771 e1318)
private abbrev e12769 : Expr := (Expr.app e12768 e1318)
private abbrev e12773 : Expr := (Expr.app e7789 e12659)
private abbrev e12774 : Expr := (Expr.app e7805 e12659)
private abbrev e12775 : Expr := (Expr.app e7823 e12659)
private abbrev e12776 : Expr := (Expr.app e7964 e12659)
private abbrev e12777 : Expr := (Expr.app e7969 e12659)
private abbrev e12778 : Expr := (Expr.app e7980 e12659)
private abbrev e12779 : Expr := (Expr.app e1285 e12659)
private abbrev e12780 : Expr := (Expr.app e12779 e7910)
private abbrev e12781 : Expr := (Expr.app e12780 e1290)
private abbrev e12782 : Expr := (Expr.app e12781 e1298)
private abbrev e12783 : Expr := (Expr.app e12782 e7949)
private abbrev e12784 : Expr := (Expr.app e7998 e12659)
private abbrev e12785 : Expr := (Expr.app e12784 e7910)
private abbrev e12786 : Expr := (Expr.app e12785 e1290)
private abbrev e12787 : Expr := (Expr.app e12786 e1298)
private abbrev e12788 : Expr := (Expr.app e12787 e7949)
private abbrev e12789 : Expr := (Expr.app e8021 e12659)
private abbrev e12790 : Expr := (Expr.app e1284 e12659)
private abbrev e12791 : Expr := (Expr.app e12790 e5)
private abbrev e12792 : Expr := (Expr.lam e1 e12791)
private abbrev e12793 : Expr := (Expr.app e7988 e12792)
private abbrev e12794 : Expr := (Expr.app e12793 e8)
private abbrev e12795 : Expr := (Expr.app e7 e12659)
private abbrev e12796 : Expr := (Expr.app e12794 e12795)
private abbrev e12797 : Expr := (Expr.app e12795 e5)
private abbrev e12798 : Expr := (Expr.lam e1 e12797)
private abbrev e12799 : Expr := (Expr.app e12796 e12798)
private abbrev e12800 : Expr := (Expr.lam e8010 e12799)
private abbrev e12801 : Expr := (Expr.lam e8006 e12800)
private abbrev e12802 : Expr := (Expr.lam e1 e12801)
private abbrev e12803 : Expr := (Expr.app e12802 e7910)
private abbrev e12804 : Expr := (Expr.app e12793 e7910)
private abbrev e12805 : Expr := (Expr.app e12804 e12795)
private abbrev e12806 : Expr := (Expr.app e12805 e12798)
private abbrev e12807 : Expr := (Expr.lam e8010 e12806)
private abbrev e12808 : Expr := (Expr.lam e8006 e12807)
private abbrev e12809 : Expr := (Expr.app e12808 e1290)
private abbrev e12810 : Expr := (Expr.app e1290 e12659)
private abbrev e12811 : Expr := (Expr.app e12804 e12810)
private abbrev e12812 : Expr := (Expr.app e12811 e12798)
private abbrev e12813 : Expr := (Expr.lam e8010 e12812)
private abbrev e12814 : Expr := (Expr.app e12813 e1298)
private abbrev e12815 : Expr := (Expr.app e1298 e12659)
private abbrev e12816 : Expr := (Expr.app e12815 e5)
private abbrev e12817 : Expr := (Expr.lam e1 e12816)
private abbrev e12818 : Expr := (Expr.app e12811 e12817)
private abbrev e12819 : Expr := (Expr.app e12818 e7949)
private abbrev e12820 : Expr := (Expr.app e8059 e12792)
private abbrev e12821 : Expr := (Expr.app e12820 e7910)
private abbrev e12822 : Expr := (Expr.app e12821 e12810)
private abbrev e12823 : Expr := (Expr.app e12822 e12817)
private abbrev e12824 : Expr := (Expr.app e12823 e7949)
private abbrev e12825 : Expr := (Expr.app e12792 e612)
private abbrev e12826 : Expr := (Expr.app e12792 e76)
private abbrev e12827 : Expr := (Expr.pi e1 e12826)
private abbrev e12828 : Expr := (Expr.app e7825 e12792)
private abbrev e12829 : Expr := (Expr.app e12828 e7)
private abbrev e12830 : Expr := (Expr.app e12792 e5)
private abbrev e12831 : Expr := (Expr.lam e12830 e216)
private abbrev e12832 : Expr := (Expr.lam e1 e12831)
private abbrev e12833 : Expr := (Expr.app e12829 e12832)
private abbrev e12834 : Expr := (Expr.app e12833 e8)
private abbrev e12835 : Expr := (Expr.lam e12827 e12834)
private abbrev e12836 : Expr := (Expr.lam e12825 e12835)
private abbrev e12837 : Expr := (Expr.lam e1 e12836)
private abbrev e12838 : Expr := (Expr.app e12837 e7910)
private abbrev e12839 : Expr := (Expr.app e12833 e7910)
private abbrev e12840 : Expr := (Expr.lam e12827 e12839)
private abbrev e12841 : Expr := (Expr.lam e12825 e12840)
private abbrev e12842 : Expr := (Expr.app e12841 e12810)
private abbrev e12843 : Expr := (Expr.app e12828 e12810)
private abbrev e12844 : Expr := (Expr.app e12843 e12832)
private abbrev e12845 : Expr := (Expr.app e12844 e7910)
private abbrev e12846 : Expr := (Expr.lam e12827 e12845)
private abbrev e12847 : Expr := (Expr.app e12846 e12817)
private abbrev e12848 : Expr := (Expr.app e12817 e7)
private abbrev e12849 : Expr := (Expr.lam e12830 e12848)
private abbrev e12850 : Expr := (Expr.lam e1 e12849)
private abbrev e12851 : Expr := (Expr.app e12843 e12850)
private abbrev e12852 : Expr := (Expr.app e12851 e7910)
private abbrev e12853 : Expr := (Expr.app e7919 e12792)
private abbrev e12854 : Expr := (Expr.app e12853 e12810)
private abbrev e12855 : Expr := (Expr.app e12854 e12850)
private abbrev e12856 : Expr := (Expr.app e12855 e56)
private abbrev e12857 : Expr := (Expr.app e12792 e33)
private abbrev e12858 : Expr := (Expr.pi e12830 e12857)
private abbrev e12859 : Expr := (Expr.pi e1 e12858)
private abbrev e12860 : Expr := (Expr.app e12828 e8)
private abbrev e12861 : Expr := (Expr.app e12860 e7)
private abbrev e12862 : Expr := (Expr.app e12861 e5)
private abbrev e12863 : Expr := (Expr.app e521 e12862)
private abbrev e12864 : Expr := (Expr.lam e1 e12863)
private abbrev e12865 : Expr := (Expr.lam e12859 e12864)
private abbrev e12866 : Expr := (Expr.lam e12825 e12865)
private abbrev e12867 : Expr := (Expr.app e12866 e12810)
private abbrev e12868 : Expr := (Expr.app e12843 e7)
private abbrev e12869 : Expr := (Expr.app e12868 e5)
private abbrev e12870 : Expr := (Expr.app e521 e12869)
private abbrev e12871 : Expr := (Expr.lam e1 e12870)
private abbrev e12872 : Expr := (Expr.lam e12859 e12871)
private abbrev e12873 : Expr := (Expr.app e12872 e12850)
private abbrev e12874 : Expr := (Expr.app e12850 e5)
private abbrev e12875 : Expr := (Expr.app e12851 e5)
private abbrev e12876 : Expr := (Expr.app e12874 e12875)
private abbrev e12877 : Expr := (Expr.lam e1 e12876)
private abbrev e12878 : Expr := (Expr.app e12877 e56)
private abbrev e12879 : Expr := (Expr.app e12850 e56)
private abbrev e12880 : Expr := (Expr.app e12851 e56)
private abbrev e12881 : Expr := (Expr.app e12879 e12880)
private abbrev e12882 : Expr := (Expr.app e12792 e56)
private abbrev e12883 : Expr := (Expr.app e12817 e56)
private abbrev e12884 : Expr := (Expr.lam e12882 e12883)
private abbrev e12885 : Expr := (Expr.app e12884 e12880)
private abbrev e12886 : Expr := (Expr.app e12815 e56)
private abbrev e12887 : Expr := (Expr.app e1293 e12659)
private abbrev e12888 : Expr := (Expr.app e32 e12887)
private abbrev e12889 : Expr := (Expr.lam e1292 e12888)
private abbrev e12890 : Expr := (Expr.lam e1 e12889)
private abbrev e12891 : Expr := (Expr.app e12890 e56)
private abbrev e12892 : Expr := (Expr.lam e7971 e12888)
private abbrev e12893 : Expr := (Expr.app e12892 e7949)
private abbrev e12894 : Expr := (Expr.app e8134 e12659)
private abbrev e12895 : Expr := (Expr.app e32 e12894)
private abbrev e12896 : Expr := (Expr.app e7889 e12659)
private abbrev e12897 : Expr := (Expr.app e8151 e12659)
private abbrev e12898 : Expr := (Expr.app e8161 e12659)
private abbrev e12899 : Expr := (Expr.app e12779 e612)
private abbrev e12900 : Expr := (Expr.app e12899 e1290)
private abbrev e12901 : Expr := (Expr.app e12900 e1298)
private abbrev e12902 : Expr := (Expr.app e12901 e7836)
private abbrev e12903 : Expr := (Expr.app e12784 e612)
private abbrev e12904 : Expr := (Expr.app e12903 e1290)
private abbrev e12905 : Expr := (Expr.app e12904 e1298)
private abbrev e12906 : Expr := (Expr.app e12905 e7836)
private abbrev e12907 : Expr := (Expr.app e12802 e612)
private abbrev e12908 : Expr := (Expr.app e12793 e612)
private abbrev e12909 : Expr := (Expr.app e12908 e12795)
private abbrev e12910 : Expr := (Expr.app e12909 e12798)
private abbrev e12911 : Expr := (Expr.lam e8010 e12910)
private abbrev e12912 : Expr := (Expr.lam e8006 e12911)
private abbrev e12913 : Expr := (Expr.app e12912 e1290)
private abbrev e12914 : Expr := (Expr.app e12908 e12810)
private abbrev e12915 : Expr := (Expr.app e12914 e12798)
private abbrev e12916 : Expr := (Expr.lam e8010 e12915)
private abbrev e12917 : Expr := (Expr.app e12916 e1298)
private abbrev e12918 : Expr := (Expr.app e12914 e12817)
private abbrev e12919 : Expr := (Expr.app e12918 e7836)
private abbrev e12920 : Expr := (Expr.app e12820 e612)
private abbrev e12921 : Expr := (Expr.app e12920 e12810)
private abbrev e12922 : Expr := (Expr.app e12921 e12817)
private abbrev e12923 : Expr := (Expr.app e12922 e7836)
private abbrev e12924 : Expr := (Expr.app e12837 e612)
private abbrev e12925 : Expr := (Expr.app e12833 e612)
private abbrev e12926 : Expr := (Expr.lam e12827 e12925)
private abbrev e12927 : Expr := (Expr.lam e12825 e12926)
private abbrev e12928 : Expr := (Expr.app e12927 e12810)
private abbrev e12929 : Expr := (Expr.app e12844 e612)
private abbrev e12930 : Expr := (Expr.lam e12827 e12929)
private abbrev e12931 : Expr := (Expr.app e12930 e12817)
private abbrev e12932 : Expr := (Expr.app e12851 e612)
private abbrev e12933 : Expr := (Expr.app e8140 e12792)
private abbrev e12934 : Expr := (Expr.app e12933 e12810)
private abbrev e12935 : Expr := (Expr.app e12934 e12850)
private abbrev e12936 : Expr := (Expr.lam e12859 e7)
private abbrev e12937 : Expr := (Expr.lam e12825 e12936)
private abbrev e12938 : Expr := (Expr.app e12937 e12810)
private abbrev e12939 : Expr := (Expr.lam e12859 e12810)
private abbrev e12940 : Expr := (Expr.app e12939 e12850)
private abbrev e12941 : Expr := (Expr.lam e1288 e12659)
private abbrev e12942 : Expr := (Expr.app e12941 e7836)
private abbrev e12713 : Expr := (Expr.app e12712 e12691)
private abbrev e12714 : Expr := (Expr.app e12700 e12713)
private abbrev e12683 : Expr := (Expr.app e12682 e5)
private abbrev e12692 : Expr := (Expr.app e12683 e12691)
private abbrev e12701 : Expr := (Expr.app e12700 e12692)
private abbrev e12702 : Expr := (Expr.lam e12105 e12701)
private abbrev e12703 : Expr := (Expr.app e12108 e12702)
private abbrev e12943 : Expr := (Expr.fvar 7 e12121)
private abbrev e12704 : Expr := (Expr.app e12703 e12122)
private abbrev e12944 : Expr := (Expr.pi e12680 e1)
private abbrev e12693 : Expr := (Expr.app e12111 e12692)
private abbrev e12694 : Expr := (Expr.lam e12105 e12693)
private abbrev e12695 : Expr := (Expr.app e12108 e12694)
private abbrev e12696 : Expr := (Expr.app e12695 e12122)
private abbrev e12697 : Expr := (Expr.lam e12680 e12696)
private abbrev e12945 : Expr := (Expr.pi e12679 e12944)
private abbrev e12684 : Expr := (Expr.app e12683 e8)
private abbrev e12685 : Expr := (Expr.app e12111 e12684)
private abbrev e12686 : Expr := (Expr.lam e12105 e12685)
private abbrev e12687 : Expr := (Expr.app e12108 e12686)
private abbrev e12688 : Expr := (Expr.app e12687 e12122)
private abbrev e12689 : Expr := (Expr.lam e12680 e12688)
private abbrev e12690 : Expr := (Expr.lam e12679 e12689)
private abbrev e12946 : Expr := (Expr.pi e12104 e12008)
private abbrev e12947 : Expr := (Expr.pi e1 e12946)
private abbrev e12952 : Expr := (Expr.lam e12679 e12944)
private abbrev e12948 : Expr := (Expr.app e12100 e12678)
private abbrev e12953 : Expr := (Expr.app e12952 e12691)
private abbrev e12951 : Expr := (Expr.app e12948 e12691)
private abbrev e12949 : Expr := (Expr.app e12948 e5)
private abbrev e12950 : Expr := (Expr.pi e12679 e12949)
private abbrev e12954 : Expr := (Expr.pi e12072 e1)
private abbrev e12955 : Expr := (Expr.lam e12096 e12954)
private abbrev e12956 : Expr := (Expr.app e12955 e12143)
private abbrev e12957 : Expr := (Expr.app e10461 e6137)
private abbrev e12958 : Expr := (Expr.app e10468 e6137)
private abbrev e12959 : Expr := (Expr.app e10466 e6137)
private abbrev e12960 : Expr := (Expr.app e10499 e6135)
private abbrev e12961 : Expr := (Expr.app e10504 e6135)
private abbrev e12962 : Expr := (Expr.app e10465 e6135)
private abbrev e12963 : Expr := (Expr.app e10466 e6135)
private abbrev e12964 : Expr := (Expr.app e12962 e12963)
private abbrev e12965 : Expr := (Expr.app e12044 e5)
private abbrev e12966 : Expr := (Expr.lam e0 e12965)
private abbrev e12967 : Expr := (Expr.app e12966 e12963)
private abbrev e12968 : Expr := (Expr.app e12044 e12963)
private abbrev e12969 : Expr := (Expr.app e10461 e6135)
private abbrev e12970 : Expr := (Expr.app e10468 e6135)
private abbrev e12971 : Expr := (Expr.app e12681 e8793)
private abbrev e12990 : Expr := (Expr.app e12971 e12711)
private abbrev e12991 : Expr := (Expr.app e12990 e12691)
private abbrev e12992 : Expr := (Expr.app e12700 e12991)
private abbrev e12972 : Expr := (Expr.app e12971 e5)
private abbrev e12980 : Expr := (Expr.app e12972 e12691)
private abbrev e12986 : Expr := (Expr.app e12700 e12980)
private abbrev e12987 : Expr := (Expr.lam e12105 e12986)
private abbrev e12988 : Expr := (Expr.app e12108 e12987)
private abbrev e12989 : Expr := (Expr.app e12988 e12122)
private abbrev e12981 : Expr := (Expr.app e12111 e12980)
private abbrev e12982 : Expr := (Expr.lam e12105 e12981)
private abbrev e12983 : Expr := (Expr.app e12108 e12982)
private abbrev e12984 : Expr := (Expr.app e12983 e12122)
private abbrev e12985 : Expr := (Expr.lam e12680 e12984)
private abbrev e12973 : Expr := (Expr.app e12972 e8)
private abbrev e12974 : Expr := (Expr.app e12111 e12973)
private abbrev e12975 : Expr := (Expr.lam e12105 e12974)
private abbrev e12976 : Expr := (Expr.app e12108 e12975)
private abbrev e12977 : Expr := (Expr.app e12976 e12122)
private abbrev e12978 : Expr := (Expr.lam e12680 e12977)
private abbrev e12979 : Expr := (Expr.lam e12679 e12978)
private abbrev e12103 : Expr := (Expr.app e12102 e5)
private abbrev e12140 : Expr := (Expr.app e12103 e12139)
private abbrev e12141 : Expr := (Expr.app e12140 e12060)
private abbrev e12142 : Expr := (Expr.lam e12096 e12141)
private abbrev e12127 : Expr := (Expr.app e12103 e12126)
private abbrev e12128 : Expr := (Expr.app e12127 e12060)
private abbrev e12129 : Expr := (Expr.lam e12096 e12128)
private abbrev e12993 : Expr := (Expr.pi e12096 e1)
private abbrev e12047 : Expr := (Expr.app e1493 e6137)
private abbrev e12048 : Expr := (Expr.app e7833 e12047)
private abbrev e12049 : Expr := (Expr.app e12048 e12046)
private abbrev e12065 : Expr := (Expr.app e12049 e12064)
private abbrev e12062 : Expr := (Expr.app e12049 e12061)
private abbrev e12066 : Expr := (Expr.app e12065 e12060)
private abbrev e12063 : Expr := (Expr.app e12062 e12060)
private abbrev e12994 : Expr := (Expr.app e7826 e12047)
private abbrev e12995 : Expr := (Expr.app e12994 e8)
private abbrev e12996 : Expr := (Expr.pi e7 e12995)
private abbrev e12997 : Expr := (Expr.pi e12047 e12996)
private abbrev e12998 : Expr := (Expr.pi e0 e12997)
private abbrev e12999 : Expr := (Expr.app e12994 e12046)
private abbrev e13000 : Expr := (Expr.pi e12046 e12999)
private abbrev e13001 : Expr := (Expr.pi e12047 e13000)
private abbrev e13002 : Expr := (Expr.pi e12073 e1)
private abbrev e13003 : Expr := (Expr.pi e1 e13002)
private abbrev e13004 : Expr := (Expr.pi e12072 e13003)
private abbrev e12056 : Expr := (Expr.app e12055 e5)
private abbrev e12057 : Expr := (Expr.app e12049 e12056)
private abbrev e12058 : Expr := (Expr.app e12057 e5)
private abbrev e12059 : Expr := (Expr.lam e12046 e12058)
private abbrev e12051 : Expr := (Expr.app e12050 e5)
private abbrev e12052 : Expr := (Expr.app e12049 e12051)
private abbrev e12053 : Expr := (Expr.app e12052 e5)
private abbrev e12054 : Expr := (Expr.lam e12046 e12053)
private abbrev e13005 : Expr := (Expr.app e252 e4352)
private abbrev e13006 : Expr := (Expr.app e5229 e1844)
private abbrev e13007 : Expr := (Expr.app e10873 e132)
private abbrev e13008 : Expr := (Expr.app e41 e13007)
private abbrev e13009 : Expr := (Expr.app e13008 e127)
private abbrev e13010 : Expr := (Expr.pi e13006 e13009)
private abbrev e13011 : Expr := (Expr.pi e13005 e13010)
private abbrev e13012 : Expr := (Expr.pi e333 e13011)
private abbrev e13013 : Expr := (Expr.pi e1 e13012)
private abbrev e13014 : Expr := (Expr.pi e1 e13013)
private abbrev e13015 : Expr := (Expr.app e41 e10874)
private abbrev e13016 : Expr := (Expr.app e13015 e127)
private abbrev e13017 : Expr := (Expr.pi e13006 e13016)
private abbrev e13018 : Expr := (Expr.pi e8566 e13017)
private abbrev e13019 : Expr := (Expr.pi e8782 e13018)
private abbrev e13020 : Expr := (Expr.pi e1 e13019)
private abbrev e13021 : Expr := (Expr.app e5229 e7415)
private abbrev e13022 : Expr := (Expr.app e13015 e4352)
private abbrev e13023 : Expr := (Expr.pi e13021 e13022)
private abbrev e13024 : Expr := (Expr.pi e8566 e13023)
private abbrev e13025 : Expr := (Expr.pi e8782 e13024)
private abbrev e11449 : Expr := (Expr.fvar 4 e8566)
private abbrev e11450 : Expr := (Expr.app e11411 e11449)
private abbrev e11451 : Expr := (Expr.app e11450 e10601)
private abbrev e11453 : Expr := (Expr.app e11078 e11449)
private abbrev e11454 : Expr := (Expr.app e11453 e10601)
private abbrev e11452 : Expr := (Expr.app e11429 e11451)
private abbrev e11455 : Expr := (Expr.app e11096 e11454)
private abbrev e13032 : Expr := (Expr.pi e13022 e1)
private abbrev e13033 : Expr := (Expr.app e5238 e4353)
private abbrev e13034 : Expr := (Expr.app e5238 e7415)
private abbrev e13035 : Expr := (Expr.app e5244 e7415)
private abbrev e13036 : Expr := (Expr.app e5244 e4353)
private abbrev e13037 : Expr := (Expr.app e5246 e4353)
private abbrev e13038 : Expr := (Expr.app e5246 e7415)
private abbrev e13039 : Expr := (Expr.app e1689 e8566)
private abbrev e13040 : Expr := (Expr.app e13039 e10871)
private abbrev e13041 : Expr := (Expr.lam e11143 e1687)
private abbrev e13042 : Expr := (Expr.app e13041 e10871)
private abbrev e13043 : Expr := (Expr.proj 162 0 e10871)
private abbrev e13044 : Expr := (Expr.app e1807 e4522)
private abbrev e13045 : Expr := (Expr.app e13044 e4352)
private abbrev e13046 : Expr := (Expr.app e209 e6592)
private abbrev e13047 : Expr := (Expr.app e1794 e4522)
private abbrev e13048 : Expr := (Expr.app e13047 e5)
private abbrev e13049 : Expr := (Expr.app e13046 e13048)
private abbrev e13050 : Expr := (Expr.app e1802 e4522)
private abbrev e13051 : Expr := (Expr.app e13050 e5)
private abbrev e13052 : Expr := (Expr.app e13049 e13051)
private abbrev e13053 : Expr := (Expr.lam e1 e13052)
private abbrev e13054 : Expr := (Expr.app e13053 e4352)
private abbrev e13055 : Expr := (Expr.app e209 e8566)
private abbrev e13056 : Expr := (Expr.app e13047 e4352)
private abbrev e13057 : Expr := (Expr.app e13055 e13056)
private abbrev e13058 : Expr := (Expr.app e13050 e4352)
private abbrev e13059 : Expr := (Expr.app e13057 e13058)
private abbrev e13060 : Expr := (Expr.app e1793 e4522)
private abbrev e13061 : Expr := (Expr.app e13060 e4352)
private abbrev e13062 : Expr := (Expr.app e1719 e4522)
private abbrev e13063 : Expr := (Expr.app e13062 e1789)
private abbrev e13064 : Expr := (Expr.app e13063 e5)
private abbrev e13065 : Expr := (Expr.lam e1 e13064)
private abbrev e13066 : Expr := (Expr.app e13065 e4352)
private abbrev e13067 : Expr := (Expr.app e13063 e4352)
private abbrev e13068 : Expr := (Expr.app e7802 e1718)
private abbrev e13069 : Expr := (Expr.app e13068 e4522)
private abbrev e13070 : Expr := (Expr.app e13069 e1789)
private abbrev e13071 : Expr := (Expr.app e13070 e4352)
private abbrev e1721 : Expr := (Expr.app e1248 e1718)
private abbrev e1722 : Expr := (Expr.app e1721 e5)
private abbrev e13072 : Expr := (Expr.app e1718 e7)
private abbrev e13073 : Expr := (Expr.pi e1722 e13072)
private abbrev e13074 : Expr := (Expr.pi e1 e13073)
private abbrev e13075 : Expr := (Expr.app e7795 e1718)
private abbrev e13076 : Expr := (Expr.app e13075 e7)
private abbrev e13077 : Expr := (Expr.app e13076 e5)
private abbrev e13078 : Expr := (Expr.proj 7 0 e13077)
private abbrev e13079 : Expr := (Expr.lam e13074 e13078)
private abbrev e13080 : Expr := (Expr.lam e1 e13079)
private abbrev e13081 : Expr := (Expr.app e13080 e4522)
private abbrev e13082 : Expr := (Expr.app e13075 e4522)
private abbrev e13083 : Expr := (Expr.app e13082 e5)
private abbrev e13084 : Expr := (Expr.proj 7 0 e13083)
private abbrev e13085 : Expr := (Expr.lam e13074 e13084)
private abbrev e13086 : Expr := (Expr.app e13085 e1789)
private abbrev e13087 : Expr := (Expr.app e13082 e1789)
private abbrev e13088 : Expr := (Expr.proj 7 0 e13087)
private abbrev e13089 : Expr := (Expr.app e13088 e4352)
private abbrev e13090 : Expr := (Expr.app e7855 e1718)
private abbrev e13091 : Expr := (Expr.app e13090 e4522)
private abbrev e13092 : Expr := (Expr.app e13091 e1789)
private abbrev e13093 : Expr := (Expr.app e1718 e5)
private abbrev e13094 : Expr := (Expr.app e7826 e13093)
private abbrev e13095 : Expr := (Expr.app e13094 e1722)
private abbrev e13096 : Expr := (Expr.lam e1 e13095)
private abbrev e13097 : Expr := (Expr.app e7825 e13096)
private abbrev e13098 : Expr := (Expr.app e1718 e612)
private abbrev e13099 : Expr := (Expr.app e7833 e13098)
private abbrev e13100 : Expr := (Expr.app e13099 e7486)
private abbrev e13101 : Expr := (Expr.app e13100 e7837)
private abbrev e13102 : Expr := (Expr.app e13101 e7836)
private abbrev e13103 : Expr := (Expr.app e13097 e13102)
private abbrev e13104 : Expr := (Expr.app e1718 e33)
private abbrev e13105 : Expr := (Expr.app e7833 e13104)
private abbrev e13106 : Expr := (Expr.app e7826 e13072)
private abbrev e1764 : Expr := (Expr.app e1721 e7)
private abbrev e13107 : Expr := (Expr.app e13106 e1764)
private abbrev e13108 : Expr := (Expr.app e13105 e13107)
private abbrev e13109 : Expr := (Expr.app e13108 e1226)
private abbrev e13110 : Expr := (Expr.app e13109 e5)
private abbrev e13111 : Expr := (Expr.lam e13095 e13110)
private abbrev e13112 : Expr := (Expr.lam e1 e13111)
private abbrev e13113 : Expr := (Expr.app e13103 e13112)
private abbrev e13114 : Expr := (Expr.app e13113 e7)
private abbrev e13115 : Expr := (Expr.lam e13074 e13114)
private abbrev e13116 : Expr := (Expr.lam e1 e13115)
private abbrev e13117 : Expr := (Expr.app e13116 e4522)
private abbrev e13118 : Expr := (Expr.app e13113 e4522)
private abbrev e13119 : Expr := (Expr.lam e13074 e13118)
private abbrev e13120 : Expr := (Expr.app e13119 e1789)
private abbrev e13121 : Expr := (Expr.app e1789 e612)
private abbrev e13122 : Expr := (Expr.app e13121 e7836)
private abbrev e13123 : Expr := (Expr.app e13100 e13122)
private abbrev e13124 : Expr := (Expr.app e13123 e7836)
private abbrev e13125 : Expr := (Expr.app e13097 e13124)
private abbrev e13126 : Expr := (Expr.app e1789 e33)
private abbrev e13127 : Expr := (Expr.app e13126 e5)
private abbrev e13128 : Expr := (Expr.app e13108 e13127)
private abbrev e13129 : Expr := (Expr.app e13128 e5)
private abbrev e13130 : Expr := (Expr.lam e13095 e13129)
private abbrev e13131 : Expr := (Expr.lam e1 e13130)
private abbrev e13132 : Expr := (Expr.app e13125 e13131)
private abbrev e13133 : Expr := (Expr.app e13132 e4522)
private abbrev e13134 : Expr := (Expr.pi e11143 e122)
private abbrev e10689 : Expr := (Expr.app e10663 e10688)
private abbrev e13145 : Expr := (Expr.pi e10649 e8)
private abbrev e13146 : Expr := (Expr.pi e8782 e13145)
private abbrev e13147 : Expr := (Expr.pi e9 e13146)
private abbrev e10670 : Expr := (Expr.app e591 e8782)
private abbrev e13148 : Expr := (Expr.pi e10649 e10655)
private abbrev e10671 : Expr := (Expr.app e2000 e8782)
private abbrev e13135 : Expr := (Expr.fvar 3 e10649)
private abbrev e13136 : Expr := (Expr.app e10671 e13135)
private abbrev e13137 : Expr := (Expr.app e10640 e13136)
private abbrev e13138 : Expr := (Expr.app e13137 e10647)
private abbrev e13139 : Expr := (Expr.app e13138 e10650)
private abbrev e13140 : Expr := (Expr.app e41 e13139)
private abbrev e13141 : Expr := (Expr.app e13140 e4522)
private abbrev e13149 : Expr := (Expr.pi e10649 e13141)
private abbrev e13150 : Expr := (Expr.pi e8782 e13149)
private abbrev e13142 : Expr := (Expr.app e10670 e13141)
private abbrev e13143 : Expr := (Expr.app e13142 e8793)
private abbrev e13144 : Expr := (Expr.app e13143 e13135)
private abbrev e10672 : Expr := (Expr.app e10671 e5)
private abbrev e10673 : Expr := (Expr.app e10640 e10672)
private abbrev e10674 : Expr := (Expr.app e10673 e10647)
private abbrev e10675 : Expr := (Expr.app e10674 e10650)
private abbrev e10676 : Expr := (Expr.app e41 e10675)
private abbrev e10677 : Expr := (Expr.app e10676 e4522)
private abbrev e13151 : Expr := (Expr.pi e10649 e10677)
private abbrev e10678 : Expr := (Expr.app e10670 e10677)
private abbrev e10690 : Expr := (Expr.app e10678 e8793)
private abbrev e10691 : Expr := (Expr.app e10690 e5)
private abbrev e10692 : Expr := (Expr.lam e10649 e10691)
private abbrev e13158 : Expr := (Expr.app e10716 e10709)
private abbrev e13160 : Expr := (Expr.app e10640 e13158)
private abbrev e13161 : Expr := (Expr.app e13160 e10647)
private abbrev e13162 : Expr := (Expr.app e13161 e10650)
private abbrev e13163 : Expr := (Expr.app e41 e13162)
private abbrev e13164 : Expr := (Expr.app e13163 e4522)
private abbrev e13159 : Expr := (Expr.app e10661 e13158)
private abbrev e13165 : Expr := (Expr.app e4391 e13162)
private abbrev e13166 : Expr := (Expr.app e13165 e4522)
private abbrev e13152 : Expr := (Expr.app e10671 e10709)
private abbrev e13153 : Expr := (Expr.app e10640 e13152)
private abbrev e13154 : Expr := (Expr.app e13153 e10647)
private abbrev e13155 : Expr := (Expr.app e13154 e10650)
private abbrev e13167 : Expr := (Expr.app e4391 e13155)
private abbrev e13156 : Expr := (Expr.app e41 e13155)
private abbrev e13168 : Expr := (Expr.app e13167 e4522)
private abbrev e13157 : Expr := (Expr.app e13156 e4522)
private abbrev e13169 : Expr := (Expr.app e4396 e13155)
private abbrev e13170 : Expr := (Expr.app e13169 e4522)
private abbrev e13171 : Expr := (Expr.app e4396 e13162)
private abbrev e13172 : Expr := (Expr.app e13171 e4522)
private abbrev e13173 : Expr := (Expr.app e38 e13162)
private abbrev e13174 : Expr := (Expr.app e13173 e4522)
private abbrev e13175 : Expr := (Expr.app e38 e13155)
private abbrev e13176 : Expr := (Expr.app e13175 e4522)
private abbrev e13177 : Expr := (Expr.app e1486 e8782)
private abbrev e13178 : Expr := (Expr.app e13177 e10709)
private abbrev e13179 : Expr := (Expr.lam e10649 e10717)
private abbrev e13180 : Expr := (Expr.app e13179 e10709)
private abbrev e10693 : Expr := (Expr.app e10689 e10692)
private abbrev e10694 : Expr := (Expr.letE e10653 e10693 e5)
private abbrev e13181 : Expr := (Expr.pi e8782 e10738)
private abbrev e10665 : Expr := (Expr.app e10664 e7)
private abbrev e10666 : Expr := (Expr.app e10665 e4352)
private abbrev e10667 : Expr := (Expr.app e10666 e10601)
private abbrev e10668 : Expr := (Expr.lam e8782 e10667)
private abbrev e10669 : Expr := (Expr.app e10663 e10668)
private abbrev e10679 : Expr := (Expr.app e10678 e7)
private abbrev e10680 : Expr := (Expr.app e10679 e5)
private abbrev e10681 : Expr := (Expr.lam e10649 e10680)
private abbrev e10682 : Expr := (Expr.app e10669 e10681)
private abbrev e10683 : Expr := (Expr.letE e10653 e10682 e5)
private abbrev e10684 : Expr := (Expr.lam e8782 e10683)
private abbrev e2074 : Expr := (Expr.app e1712 e335)
private abbrev e2075 : Expr := (Expr.app e2074 e5)
private abbrev e2076 : Expr := (Expr.app e1891 e5)
private abbrev e10609 : Expr := (Expr.app e2076 e4353)
private abbrev e10610 : Expr := (Expr.app e10609 e4352)
private abbrev e10611 : Expr := (Expr.app e10610 e10601)
private abbrev e10612 : Expr := (Expr.lam e335 e10611)
private abbrev e10613 : Expr := (Expr.app e2075 e10612)
private abbrev e2083 : Expr := (Expr.app e193 e335)
private abbrev e10614 : Expr := (Expr.lam e2083 e4352)
private abbrev e10615 : Expr := (Expr.app e10613 e10614)
private abbrev e10616 : Expr := (Expr.app e41 e10615)
private abbrev e10617 : Expr := (Expr.app e10616 e8)
private abbrev e10618 : Expr := (Expr.lam e334 e10617)
private abbrev e2057 : Expr := (Expr.app e2029 e7)
private abbrev e13182 : Expr := (Expr.app e10618 e2057)
private abbrev e13183 : Expr := (Expr.pi e330 e13182)
private abbrev e13184 : Expr := (Expr.pi e1 e13183)
private abbrev e2056 : Expr := (Expr.app e1712 e333)
private abbrev e2058 : Expr := (Expr.app e2056 e2057)
private abbrev e2059 : Expr := (Expr.app e1890 e8)
private abbrev e2060 : Expr := (Expr.app e2059 e5)
private abbrev e10599 : Expr := (Expr.app e2060 e4353)
private abbrev e10600 : Expr := (Expr.app e10599 e4352)
private abbrev e10602 : Expr := (Expr.app e10600 e10601)
private abbrev e10603 : Expr := (Expr.lam e333 e10602)
private abbrev e10604 : Expr := (Expr.app e2058 e10603)
private abbrev e2067 : Expr := (Expr.app e193 e333)
private abbrev e10605 : Expr := (Expr.lam e2067 e4352)
private abbrev e10606 : Expr := (Expr.app e10604 e10605)
private abbrev e10607 : Expr := (Expr.app e41 e10606)
private abbrev e10608 : Expr := (Expr.app e10607 e7)
private abbrev e2073 : Expr := (Expr.app e2072 e7)
private abbrev e10619 : Expr := (Expr.app e2073 e10618)
private abbrev e10620 : Expr := (Expr.app e10619 e2057)
private abbrev e10622 : Expr := (Expr.app e10621 e8)
private abbrev e10623 : Expr := (Expr.app e10622 e7)
private abbrev e10624 : Expr := (Expr.app e10623 e4352)
private abbrev e10625 : Expr := (Expr.app e10624 e10601)
private abbrev e10626 : Expr := (Expr.lam e333 e10625)
private abbrev e10627 : Expr := (Expr.app e10620 e10626)
private abbrev e2099 : Expr := (Expr.app e591 e335)
private abbrev e2100 : Expr := (Expr.app e2000 e335)
private abbrev e2101 : Expr := (Expr.app e2100 e5)
private abbrev e2102 : Expr := (Expr.app e2074 e2101)
private abbrev e10628 : Expr := (Expr.app e2102 e10612)
private abbrev e10629 : Expr := (Expr.app e10628 e10614)
private abbrev e10630 : Expr := (Expr.app e41 e10629)
private abbrev e10631 : Expr := (Expr.app e10630 e8)
private abbrev e10632 : Expr := (Expr.app e2099 e10631)
private abbrev e10633 : Expr := (Expr.app e10632 e7)
private abbrev e10634 : Expr := (Expr.app e10633 e5)
private abbrev e10635 : Expr := (Expr.lam e2067 e10634)
private abbrev e10636 : Expr := (Expr.app e10627 e10635)
private abbrev e10637 : Expr := (Expr.letE e10608 e10636 e5)
private abbrev e10638 : Expr := (Expr.lam e330 e10637)
private abbrev e10639 : Expr := (Expr.lam e1 e10638)
private abbrev e256 : Expr := (Expr.app e32 e132)
private abbrev e2077 : Expr := (Expr.app e2076 e256)
private abbrev e2078 : Expr := (Expr.app e2077 e132)
private abbrev e2079 : Expr := (Expr.app e2038 e132)
private abbrev e2080 : Expr := (Expr.app e2078 e2079)
private abbrev e2081 : Expr := (Expr.lam e335 e2080)
private abbrev e2082 : Expr := (Expr.app e2075 e2081)
private abbrev e2084 : Expr := (Expr.lam e2083 e132)
private abbrev e2085 : Expr := (Expr.app e2082 e2084)
private abbrev e2086 : Expr := (Expr.app e41 e2085)
private abbrev e2087 : Expr := (Expr.app e2086 e8)
private abbrev e2088 : Expr := (Expr.lam e334 e2087)
private abbrev e13185 : Expr := (Expr.app e2088 e2057)
private abbrev e13186 : Expr := (Expr.pi e330 e13185)
private abbrev e13187 : Expr := (Expr.pi e1 e13186)
private abbrev e13188 : Expr := (Expr.pi e1 e13187)
private abbrev e253 : Expr := (Expr.app e32 e127)
private abbrev e2061 : Expr := (Expr.app e2060 e253)
private abbrev e2062 : Expr := (Expr.app e2061 e127)
private abbrev e2063 : Expr := (Expr.app e2038 e127)
private abbrev e2064 : Expr := (Expr.app e2062 e2063)
private abbrev e2065 : Expr := (Expr.lam e333 e2064)
private abbrev e2066 : Expr := (Expr.app e2058 e2065)
private abbrev e2068 : Expr := (Expr.lam e2067 e127)
private abbrev e2069 : Expr := (Expr.app e2066 e2068)
private abbrev e2070 : Expr := (Expr.app e41 e2069)
private abbrev e2071 : Expr := (Expr.app e2070 e7)
private abbrev e2089 : Expr := (Expr.app e2073 e2088)
private abbrev e2090 : Expr := (Expr.app e2089 e2057)
private abbrev e2092 : Expr := (Expr.app e2091 e253)
private abbrev e2093 : Expr := (Expr.app e2092 e8)
private abbrev e2094 : Expr := (Expr.app e2093 e7)
private abbrev e2095 : Expr := (Expr.app e2094 e127)
private abbrev e2096 : Expr := (Expr.app e2095 e2063)
private abbrev e2097 : Expr := (Expr.lam e333 e2096)
private abbrev e2098 : Expr := (Expr.app e2090 e2097)
private abbrev e2103 : Expr := (Expr.app e2102 e2081)
private abbrev e2104 : Expr := (Expr.app e2103 e2084)
private abbrev e2105 : Expr := (Expr.app e41 e2104)
private abbrev e2106 : Expr := (Expr.app e2105 e8)
private abbrev e2107 : Expr := (Expr.app e2099 e2106)
private abbrev e2108 : Expr := (Expr.app e2107 e7)
private abbrev e2109 : Expr := (Expr.app e2108 e5)
private abbrev e2110 : Expr := (Expr.lam e2067 e2109)
private abbrev e2111 : Expr := (Expr.app e2098 e2110)
private abbrev e2112 : Expr := (Expr.letE e2071 e2111 e5)
private abbrev e2113 : Expr := (Expr.lam e330 e2112)
private abbrev e2114 : Expr := (Expr.lam e1 e2113)
private abbrev e2115 : Expr := (Expr.lam e1 e2114)
private abbrev e13189 : Expr := (Expr.app e4391 e10651)
private abbrev e13190 : Expr := (Expr.app e13189 e4522)
private abbrev e13191 : Expr := (Expr.app e4391 e10595)
private abbrev e13192 : Expr := (Expr.app e13191 e4522)
private abbrev e13193 : Expr := (Expr.app e4396 e10595)
private abbrev e13194 : Expr := (Expr.app e13193 e4522)
private abbrev e13195 : Expr := (Expr.app e4396 e10651)
private abbrev e13196 : Expr := (Expr.app e13195 e4522)
private abbrev e13197 : Expr := (Expr.app e38 e10651)
private abbrev e13198 : Expr := (Expr.app e13197 e4522)
private abbrev e13199 : Expr := (Expr.app e38 e10595)
private abbrev e13200 : Expr := (Expr.app e13199 e4522)
private abbrev e13201 : Expr := (Expr.app e2047 e4352)
private abbrev e13202 : Expr := (Expr.app e13201 e4522)
private abbrev e13203 : Expr := (Expr.app e2033 e4353)
private abbrev e13204 : Expr := (Expr.app e13203 e4352)
private abbrev e13205 : Expr := (Expr.app e13204 e10601)
private abbrev e13206 : Expr := (Expr.lam e330 e13205)
private abbrev e13207 : Expr := (Expr.app e2031 e13206)
private abbrev e13208 : Expr := (Expr.lam e2043 e4352)
private abbrev e13209 : Expr := (Expr.app e13207 e13208)
private abbrev e13210 : Expr := (Expr.lam e1 e13209)
private abbrev e13211 : Expr := (Expr.app e13210 e4522)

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
  c25 : G.1.constType 17 0 e122 0
  c26 : G.1.constType 157 1 e151 0
  c28 : G.1.constType 155 0 e123 0
  c30 : G.1.constType 163 0 e208 0
  c33 : G.1.constType 1134 0 e353 0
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
  c91 : G.1.constType 1110 0 e1482 0
  c92 : G.1.constType 1135 0 e1902 0
  c93 : G.1.constType 135 0 e1492 0
  c94 : G.1.constType 134 0 e1504 0
  c95 : G.1.constType 184 1 e1516 0
  c105 : G.1.constType 166 1 e1681 0
  c106 : G.1.constType 165 0 e1686 0
  c107 : G.1.constType 182 0 e1701 0
  c108 : G.1.constType 177 0 e1716 0
  c109 : G.1.constType 21 0 e1599 0
  c113 : G.1.constType 110 3 e1819 0
  c115 : G.1.constType 111 1 e1831 0
  c117 : G.1.constType 106 0 e1835 0
  c118 : G.1.constType 189 0 e1854 0
  c120 : G.1.constType 136 0 e1179 0
  c121 : G.1.constType 178 0 e2023 0
  c122 : G.1.constType 188 0 e2037 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v22 : G.1.constValue 159 e200 0
  v23 : G.1.constValue 158 e183 0
  v26 : G.1.constValue 157 e167 0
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
  v108 : G.1.constValue 177 e1807 0
  v109 : G.1.constValue 21 e1793 0
  v120 : G.1.constValue 136 e2047 0
  plain2 : G.1.natOpClass 79 = 0
  elim2 : G.1.eliminator 79 = false
  plain4 : G.1.natOpClass 80 = 0
  elim4 : G.1.eliminator 80 = false
  plain6 : G.1.natOpClass 70 = 0
  elim6 : G.1.eliminator 70 = false
  plain9 : G.1.natOpClass 31 = 0
  elim9 : G.1.eliminator 31 = false
  plain11 : G.1.natOpClass 32 = 0
  elim11 : G.1.eliminator 32 = false
  plain22 : G.1.natOpClass 159 = 0
  elim22 : G.1.eliminator 159 = false
  plain23 : G.1.natOpClass 158 = 0
  elim23 : G.1.eliminator 158 = false
  plain26 : G.1.natOpClass 157 = 0
  elim26 : G.1.eliminator 157 = false
  plain30 : G.1.natOpClass 163 = 0
  elim30 : G.1.eliminator 163 = false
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
  plain82 : G.1.natOpClass 8 = 0
  elim82 : G.1.eliminator 8 = false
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
  plain96 : G.1.natOpClass 156 = 0
  elim96 : G.1.eliminator 156 = false
  plain105 : G.1.natOpClass 166 = 0
  elim105 : G.1.eliminator 166 = false
  plain106 : G.1.natOpClass 165 = 0
  elim106 : G.1.eliminator 165 = false
  plain108 : G.1.natOpClass 177 = 0
  elim108 : G.1.eliminator 177 = false
  plain118 : G.1.natOpClass 189 = 0
  elim118 : G.1.eliminator 189 = false
  plain120 : G.1.natOpClass 136 = 0
  elim120 : G.1.eliminator 136 = false
  bool : NatReflectsReduction.BoolColumns G
  add : NatWitnessAdd.Slots G
  decidable : DecidableClass.Slots G
  hadd : NatWitnessHAdd.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class6 : G.1.natOpClass 70 = 0
  class8 : G.1.natOpClass 2 = 15
  class27 : G.1.natOpClass 18 = 0
  class53 : G.1.natOpClass 3 = 0
  class65 : G.1.natOpClass 7 = 0
  class79 : G.1.natOpClass 50 = 1
  class82 : G.1.natOpClass 8 = 0
  class105 : G.1.natOpClass 166 = 0
  class109 : G.1.natOpClass 21 = 9
  class118 : G.1.natOpClass 189 = 0
  recKind27 : G.1.kind 18 = .recursorSlot
  recPrivate27 : G.1.slotPrivate 18 = false
  recData27 : G.1.recData 18 3 0 0
  recKind53 : G.1.kind 3 = .recursorSlot
  recPrivate53 : G.1.slotPrivate 3 = false
  recData53 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  isInd21 : G.2.isInd 15 = true
  indPrivate21 : G.1.slotPrivate 15 = false
  indData21 : G.2.indData 15 0 0 2 0
  partKind3 : G.1.kind 3 = .recursorSlot
  partPriv3 : G.1.slotPrivate 3 = false
  partData3_3_0 : G.1.recData 3 3 0 0
  partKind18 : G.1.kind 18 = .recursorSlot
  partPriv18 : G.1.slotPrivate 18 = false
  partData18_3_0 : G.1.recData 18 3 0 0
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false
  notCtor22425 : G.1.kind 3 ≠ .ctorSlot
  notCtor22428 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h73 (s : Reads G) : Core.Check G.1 G.2 e4353 e1 :=
  baseFull (.check_app e32 e4352 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h137 (s : Reads G) : Core.Red G.1 G.2 e17 e4389 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e16 e13 e4389 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h138 (s : Reads G) : Core.Red G.1 G.2 e18 e4390 :=
  baseFull (.red_app e17 e4389 e1 (h137 s) ⟨by decide, by decide⟩)

private theorem h139 (s : Reads G) : Core.Red G.1 G.2 e41 e4391 :=
  baseFull (.red_app e18 e4390 e40 (h138 s) ⟨by decide, by decide⟩)

private theorem h140 (s : Reads G) : Core.Red G.1 G.2 e75 e4392 :=
  baseFull (.red_app e41 e4391 e74 (h139 s) ⟨by decide, by decide⟩)

private theorem h144 (s : Reads G) : Core.Red G.1 G.2 e4390 e4394 :=
  baseFull (.red_beta e0 e4388 e1 e4394 (by exact plugCorrect [e1] rfl e4388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h145 (s : Reads G) : Core.Red G.1 G.2 e4391 e4395 :=
  baseFull (.red_app e4390 e4394 e40 (h144 s) ⟨by decide, by decide⟩)

private theorem h149 (s : Reads G) : Core.Red G.1 G.2 e4395 e4396 :=
  baseFull (.red_beta e20 e14 e40 e4396 (by exact plugCorrect [e40] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h150 (s : Reads G) : Core.Red G.1 G.2 e4391 e4396 :=
  baseFull (.red_trans e4391 e4395 e4396 (h145 s) (h149 s) ⟨by decide, by decide⟩)

private theorem h151 (s : Reads G) : Core.Red G.1 G.2 e4392 e4397 :=
  baseFull (.red_app e4391 e4396 e74 (h150 s) ⟨by decide, by decide⟩)

private theorem h177 (s : Reads G) : Core.Red G.1 G.2 e40 e39 :=
  baseFull (.red_delta 80 0 0 [] e39 e20 e39 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h183 (s : Reads G) : Core.Red G.1 G.2 e4396 e38 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e40 e39 e38 (.inr (h177 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e38],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e38],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h184 (s : Reads G) : Core.Red G.1 G.2 e4397 e4406 :=
  baseFull (.red_app e4396 e38 e74 (h183 s) ⟨by decide, by decide⟩)

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

private theorem h315 (s : Reads G) : Core.Check G.1 G.2 e209 e208 :=
  baseFull (.check_const 163 0 0 [] e208 e208 rfl s.c30 (by lv) ⟨by decide, by decide⟩)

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

private theorem h713 (s : Reads G) : Core.Check G.1 G.2 e133 e122 :=
  baseFull (.check_const 17 0 0 [] e122 e122 rfl s.c25 (by lv) ⟨by decide, by decide⟩)

private theorem h727 (s : Reads G) : Core.Red G.1 G.2 e201 e200 :=
  baseFull (.red_delta 159 0 0 [] e200 e124 e200 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h728 (s : Reads G) : Core.Red G.1 G.2 e316 e4568 :=
  baseFull (.red_app e201 e200 e133 (h727 s) ⟨by decide, by decide⟩)

private theorem h741 (s : Reads G) : Core.Red G.1 G.2 e4568 e4574 :=
  baseFull (.red_beta e122 e199 e133 e4574 (by exact plugCorrect [e133] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h781 (s : Reads G) : Core.Red G.1 G.2 e184 e4593 :=
  baseFull (.red_delta 158 1 0 [(Level.succ Level.zero)] e183 e143 e4593 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h782 (s : Reads G) : Core.Red G.1 G.2 e187 e4594 :=
  baseFull (.red_app e184 e4593 e186 (h781 s) ⟨by decide, by decide⟩)

private theorem h783 (s : Reads G) : Core.Red G.1 G.2 e4570 e4595 :=
  baseFull (.red_app e187 e4594 e133 (h782 s) ⟨by decide, by decide⟩)

private theorem h823 (s : Reads G) : Core.Red G.1 G.2 e4594 e4615 :=
  baseFull (.red_beta e4583 e4592 e186 e4615 (by exact plugCorrect [e186] rfl e4592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h824 (s : Reads G) : Core.Red G.1 G.2 e4595 e4616 :=
  baseFull (.red_app e4594 e4615 e133 (h823 s) ⟨by decide, by decide⟩)

private theorem h837 (s : Reads G) : Core.Red G.1 G.2 e4616 e4622 :=
  baseFull (.red_beta e122 e4614 e133 e4622 (by exact plugCorrect [e133] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h838 (s : Reads G) : Core.Red G.1 G.2 e4595 e4622 :=
  baseFull (.red_trans e4595 e4616 e4622 (h824 s) (h837 s) ⟨by decide, by decide⟩)

private theorem h898 (s : Reads G) : Core.Red G.1 G.2 e4584 e4650 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e167 e151 e4650 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h2753 (s : Reads G) : Core.Red G.1 G.2 e5229 e5238 :=
  baseFull (.red_app e41 e4391 e4352 (h139 s) ⟨by decide, by decide⟩)

private theorem h2759 (s : Reads G) : Core.Red G.1 G.2 e5238 e5244 :=
  baseFull (.red_app e4391 e4396 e4352 (h150 s) ⟨by decide, by decide⟩)

private theorem h2761 (s : Reads G) : Core.Red G.1 G.2 e5244 e5246 :=
  baseFull (.red_app e4396 e38 e4352 (h183 s) ⟨by decide, by decide⟩)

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

private theorem h7144 (s : Reads G) : Core.Check G.1 G.2 e6837 e1 :=
  baseFull (.check_fvar 6 e1 ⟨by decide, by decide⟩)

private theorem h8559 (s : Reads G) : Core.Red G.1 G.2 e54 e7288 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e53 e49 e7288 rfl s.plain9 s.elim9 s.v9 s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h8560 (s : Reads G) : Core.Red G.1 G.2 e55 e7289 :=
  baseFull (.red_app e54 e7288 e1 (h8559 s) ⟨by decide, by decide⟩)

private theorem h8566 (s : Reads G) : Core.Red G.1 G.2 e7289 e7293 :=
  baseFull (.red_beta e0 e7287 e1 e7293 (by exact plugCorrect [e1] rfl e7287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8579 (s : Reads G) : Core.Red G.1 G.2 e72 e71 :=
  baseFull (.red_delta 32 0 0 [] e71 e61 e71 rfl s.plain11 s.elim11 s.v11 s.c11 (by lv) ⟨by decide, by decide⟩)

private theorem h8593 (s : Reads G) : Core.Red G.1 G.2 e56 e612 :=
  NaturalLiteral.zeroLaw s.literals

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
  baseFull (.defeq_app_ev e32 e8135 e32 e4352 e8136 e4353 true true (fun h => (h rfl).elim) (fun _ => h10724 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]), (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109])⟩ ⟨by decide,by decide,.inr rfl⟩)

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
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e7782 e4353 e4353 e4353 [e4352,e1318] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h10735 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]) (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]) ⟨by decide,by decide,.inl rfl⟩)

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

private theorem h11526 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4522 true :=
  baseFull (.stuck_fvar e4522 e1 1 [] (by decide) (Spine.spine_head e4522 (fun _ _ h => nomatch h)))

private theorem h12419 (s : Reads G) : Core.Check G.1 G.2 e8782 e9 :=
  baseFull (.check_app e75 e4522 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12461 (s : Reads G) : Core.Check G.1 G.2 e1890 e1492 :=
  baseFull (.check_const 135 0 0 [] e1492 e1492 rfl s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h12464 (s : Reads G) : Core.Check G.1 G.2 e8783 e8813 :=
  baseFull (.check_app e1890 e4522 e1492 e1 e1491 e1 e8813 (h12461 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1491 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12465 (s : Reads G) : Core.Check G.1 G.2 e8793 e8782 :=
  baseFull (.check_fvar 2 e8782 ⟨by decide, by decide⟩)

private theorem h12467 (s : Reads G) : Core.Check G.1 G.2 e8794 e1490 :=
  baseFull (.check_app e8783 e8793 e8813 e8782 e1490 e8782 e1490 (h12464 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e1490 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12773 (s : Reads G) : Core.Check G.1 G.2 e8989 e28 :=
  baseFull (.check_app e41 e6135 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13172 (s : Reads G) : Core.Check G.1 G.2 e9102 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h13175 (s : Reads G) : Core.Check G.1 G.2 e6932 e1 :=
  baseFull (.check_app e32 e6792 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h7014 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6792] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13234 (s : Reads G) : Core.Check G.1 G.2 e1711 e9186 :=
  baseFull (.check_const 166 1 0 [(Level.succ Level.zero)] e1681 e9186 rfl s.c105 (by lv) ⟨by decide, by decide⟩)

private theorem h13244 (s : Reads G) : Core.Check G.1 G.2 e1712 e9192 :=
  baseFull (.check_app e1711 e1 e9186 e0 e1680 e0 e9192 (h13234 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e1680 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h13264 (s : Reads G) : Core.Check G.1 G.2 e1808 e1716 :=
  baseFull (.check_const 177 0 0 [] e1716 e1716 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h13267 (s : Reads G) : Core.Check G.1 G.2 e8843 e9199 :=
  baseFull (.check_app e1808 e4522 e1716 e1 e1715 e1 e9199 (h13264 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1715 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h13346 (s : Reads G) : Core.Check G.1 G.2 e1855 e1854 :=
  baseFull (.check_const 189 0 0 [] e1854 e1854 rfl s.c118 (by lv) ⟨by decide, by decide⟩)

private theorem h13992 (s : Reads G) : Core.Check G.1 G.2 e1702 e1701 :=
  baseFull (.check_const 182 0 0 [] e1701 e1701 rfl s.c107 (by lv) ⟨by decide, by decide⟩)

private theorem h14161 (s : Reads G) : Core.Red G.1 G.2 e1690 e1689 :=
  baseFull (.red_delta 165 0 0 [] e1689 e1686 e1689 rfl s.plain106 s.elim106 s.v106 s.c106 (by lv) ⟨by decide, by decide⟩)

private theorem h14309 (s : Reads G) : Core.Red G.1 G.2 e1890 e1889 :=
  baseFull (.red_delta 135 0 0 [] e1889 e1492 e1889 rfl s.plain93 s.elim93 s.v93 s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h14310 (s : Reads G) : Core.Red G.1 G.2 e8783 e9635 :=
  baseFull (.red_app e1890 e1889 e4522 (h14309 s) ⟨by decide, by decide⟩)

private theorem h14311 (s : Reads G) : Core.Red G.1 G.2 e8794 e9636 :=
  baseFull (.red_app e8783 e9635 e8793 (h14310 s) ⟨by decide, by decide⟩)

private theorem h14326 (s : Reads G) : Core.Red G.1 G.2 e9635 e9648 :=
  baseFull (.red_beta e1 e1888 e4522 e9648 (by exact plugCorrect [e4522] rfl e1888 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14327 (s : Reads G) : Core.Red G.1 G.2 e9636 e9649 :=
  baseFull (.red_app e9635 e9648 e8793 (h14326 s) ⟨by decide, by decide⟩)

private theorem h14337 (s : Reads G) : Core.Red G.1 G.2 e9649 e9656 :=
  baseFull (.red_beta e8782 e9647 e8793 e9656 (by exact plugCorrect [e8793] rfl e9647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14338 (s : Reads G) : Core.Red G.1 G.2 e9636 e9656 :=
  baseFull (.red_trans e9636 e9649 e9656 (h14327 s) (h14337 s) ⟨by decide, by decide⟩)

private theorem h14362 (s : Reads G) : Core.Red G.1 G.2 e1494 e9670 :=
  baseFull (.red_app e1244 e7802 e1493 (h9855 s) ⟨by decide, by decide⟩)

private theorem h14388 (s : Reads G) : Core.Red G.1 G.2 e9670 e9683 :=
  baseFull (.red_beta e2359 e7801 e1493 e9683 (by exact plugCorrect [e1493] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14424 (s : Reads G) : Core.Red G.1 G.2 e1711 e9703 :=
  baseFull (.red_delta 166 1 0 [(Level.succ Level.zero)] e1710 e1681 e9703 rfl s.plain105 s.elim105 s.v105 s.c105 (by lv) ⟨by decide, by decide⟩)

private theorem h14425 (s : Reads G) : Core.Red G.1 G.2 e1712 e9704 :=
  baseFull (.red_app e1711 e9703 e1 (h14424 s) ⟨by decide, by decide⟩)

private theorem h14448 (s : Reads G) : Core.Red G.1 G.2 e9704 e9719 :=
  baseFull (.red_beta e0 e9702 e1 e9719 (by exact plugCorrect [e1] rfl e9702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14633 (s : Reads G) : Core.Infer G.1 G.2 e1855 e1854 :=
  baseFull (.infer_const 189 0 0 [] e1854 e1854 rfl s.c118 (by lv) ⟨by decide, by decide⟩)

private theorem h14641 (s : Reads G) : Core.Infer G.1 G.2 e17 e4357 :=
  baseFull (.infer_const 79 1 0 [Level.zero] e13 e4357 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h14642 (s : Reads G) : Core.Infer G.1 G.2 e18 e4358 :=
  baseFull (.infer_app e17 e1 e4357 e0 e4356 e4358 (h14641 s) (.inl rfl) (by exact plugCorrect [e1] rfl e4356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14643 (s : Reads G) : Core.Infer G.1 G.2 e41 e29 :=
  baseFull (.infer_app e18 e40 e4358 e20 e29 e29 (h14642 s) (.inl rfl) (by exact plugCorrect [e40] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14663 (s : Reads G) : Core.Red G.1 G.2 e9678 e9796 :=
  baseFull (.red_app e7795 e7855 e1493 (h9945 s) ⟨by decide, by decide⟩)

private theorem h14713 (s : Reads G) : Core.Red G.1 G.2 e9796 e9822 :=
  baseFull (.red_beta e2359 e7854 e1493 e9822 (by exact plugCorrect [e1493] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h14748 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6792 true :=
  baseFull (.stuck_fvar e6792 e1 3 [] (by decide) (Spine.spine_head e6792 (fun _ _ h => nomatch h)))

private theorem h14749 (s : Reads G) : Core.Infer G.1 G.2 e6792 e1 :=
  baseFull (.infer_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h14827 (s : Reads G) : Core.Check G.1 G.2 e2000 e1482 :=
  baseFull (.check_const 1110 0 0 [] e1482 e1482 rfl s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h14925 (s : Reads G) : Core.Red G.1 G.2 e2000 e1486 :=
  baseFull (.red_delta 1110 0 0 [] e1486 e1482 e1486 rfl s.plain91 s.elim91 s.v91 s.c91 (by lv) ⟨by decide, by decide⟩)

private theorem h15441 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6932 false :=
  baseFull (.stuck_succ 2 e6792 e6792 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h14748 s))

private theorem h15442 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6932 e6792 :=
  baseFull (.nat_safe_stuck e32 e6792 (h15441 s) ⟨by decide, by decide⟩)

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

private theorem h15560 (s : Reads G) : Core.Red G.1 G.2 e1879 e1878 :=
  baseFull (.red_delta 134 0 0 [] e1878 e1504 e1878 rfl s.plain94 s.elim94 s.v94 s.c94 (by lv) ⟨by decide, by decide⟩)

private theorem h15561 (s : Reads G) : Core.Red G.1 G.2 e9640 e10098 :=
  baseFull (.red_app e1879 e1878 e4522 (h15560 s) ⟨by decide, by decide⟩)

private theorem h15562 (s : Reads G) : Core.Red G.1 G.2 e9650 e10099 :=
  baseFull (.red_app e9640 e10098 e8793 (h15561 s) ⟨by decide, by decide⟩)

private theorem h15615 (s : Reads G) : Core.Red G.1 G.2 e10098 e10129 :=
  baseFull (.red_beta e1 e1877 e4522 e10129 (by exact plugCorrect [e4522] rfl e1877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15616 (s : Reads G) : Core.Red G.1 G.2 e10099 e10130 :=
  baseFull (.red_app e10098 e10129 e8793 (h15615 s) ⟨by decide, by decide⟩)

private theorem h15648 (s : Reads G) : Core.Red G.1 G.2 e10130 e10146 :=
  baseFull (.red_beta e8782 e10128 e8793 e10146 (by exact plugCorrect [e8793] rfl e10128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15649 (s : Reads G) : Core.Red G.1 G.2 e10099 e10146 :=
  baseFull (.red_trans e10099 e10130 e10146 (h15616 s) (h15648 s) ⟨by decide, by decide⟩)

private theorem h15770 (s : Reads G) : Core.Red G.1 G.2 e1664 e10203 :=
  baseFull (.red_delta 184 1 0 [(Level.succ Level.zero)] e1663 e1516 e10203 rfl s.plain95 s.elim95 s.v95 s.c95 (by lv) ⟨by decide, by decide⟩)

private theorem h15771 (s : Reads G) : Core.Red G.1 G.2 e10161 e10204 :=
  baseFull (.red_app e1664 e10203 e6135 (h15770 s) ⟨by decide, by decide⟩)

private theorem h15772 (s : Reads G) : Core.Red G.1 G.2 e10165 e10205 :=
  baseFull (.red_app e10161 e10204 e10164 (h15771 s) ⟨by decide, by decide⟩)

private theorem h15910 (s : Reads G) : Core.Red G.1 G.2 e10204 e10274 :=
  baseFull (.red_beta e1 e10202 e6135 e10274 (by exact plugCorrect [e6135] rfl e10202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15911 (s : Reads G) : Core.Red G.1 G.2 e10205 e10275 :=
  baseFull (.red_app e10204 e10274 e10164 (h15910 s) ⟨by decide, by decide⟩)

private theorem h15954 (s : Reads G) : Core.Red G.1 G.2 e10275 e10296 :=
  baseFull (.red_beta e10211 e10273 e10164 e10296 (by exact plugCorrect [e10164] rfl e10273 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h15955 (s : Reads G) : Core.Red G.1 G.2 e10205 e10296 :=
  baseFull (.red_trans e10205 e10275 e10296 (h15911 s) (h15954 s) ⟨by decide, by decide⟩)

private theorem h15997 (s : Reads G) : Core.Red G.1 G.2 e10284 e10315 :=
  baseFull (.red_app e7988 e8059 e10283 (h10384 s) ⟨by decide, by decide⟩)

private theorem h16030 (s : Reads G) : Core.Red G.1 G.2 e10315 e10333 :=
  baseFull (.red_beta e2359 e8058 e10283 e10333 (by exact plugCorrect [e10283] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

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
  baseFull (.defeq_red_ev e10513 e10507 e10507 e10507 e10507 e10507 e10507 e10507 Level.zero true true false false (h16569 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,positiveLiteral,Expr.fvb]⟩) (fun _ => h16573 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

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
  baseFull (.defeq_red_ev e10541 e10535 e10535 e10535 e10535 e10535 e10535 e10535 Level.zero true true false false (h16690 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,positiveLiteral,Expr.fvb]⟩) (fun _ => h16695 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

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

private theorem h16752 (s : Reads G) : Core.Check G.1 G.2 e9962 e31 :=
  baseFull (.check_app e1838 e6135 e1179 e1 e31 e1 e31 (h13332 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16753 (s : Reads G) : Core.Check G.1 G.2 e9963 e1 :=
  baseFull (.check_app e9962 e4522 e31 e1 e1 e1 e1 (h16752 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16771 (s : Reads G) : Core.Check G.1 G.2 e9965 e10560 :=
  baseFull (.check_app e1855 e6135 e1854 e1 e1853 e1 e10560 (h13346 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16783 (s : Reads G) : Core.Check G.1 G.2 e9966 e10565 :=
  baseFull (.check_app e9965 e4522 e10560 e1 e10559 e1 e10565 (h16771 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e10559 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16799 (s : Reads G) : Core.Red G.1 G.2 e8989 e10570 :=
  baseFull (.red_app e41 e4391 e6135 (h139 s) ⟨by decide, by decide⟩)

private theorem h16802 (s : Reads G) : Core.Red G.1 G.2 e10570 e10573 :=
  baseFull (.red_app e4391 e4396 e6135 (h150 s) ⟨by decide, by decide⟩)

private theorem h16805 (s : Reads G) : Core.Red G.1 G.2 e10573 e10576 :=
  baseFull (.red_app e4396 e38 e6135 (h183 s) ⟨by decide, by decide⟩)

private theorem h16971 (s : Reads G) : Core.Check G.1 G.2 e2048 e1179 :=
  baseFull (.check_const 136 0 0 [] e1179 e1179 rfl s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h16972 (s : Reads G) : Core.Check G.1 G.2 e10589 e31 :=
  baseFull (.check_app e2048 e4352 e1179 e1 e31 e1 e31 (h16971 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16973 (s : Reads G) : Core.Check G.1 G.2 e10595 e1 :=
  baseFull (.check_app e10589 e4522 e31 e1 e1 e1 e1 (h16972 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16975 (s : Reads G) : Core.Check G.1 G.2 e10596 e28 :=
  baseFull (.check_app e41 e10595 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h16973 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10595] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16976 (s : Reads G) : Core.Check G.1 G.2 e10597 e9 :=
  baseFull (.check_app e10596 e4522 e28 e1 e9 e1 e9 (h16975 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16977 (s : Reads G) : Core.Check G.1 G.2 e10598 e9 :=
  baseFull (.check_pi e8782 e10597 e10597 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8793] rfl e10597 0 (by decide)) (h12419 s) (.inl rfl) (h16976 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16978 (s : Reads G) : Core.Check G.1 G.2 e10594 e9 :=
  baseFull (.check_pi e1 e10593 e10598 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e10593 0 (by decide)) (h1 s) (.inl rfl) (h16977 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16979 (s : Reads G) : Core.Check G.1 G.2 e2055 e9 :=
  baseFull (.check_pi e1 e2054 e10594 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2054 0 (by decide)) (h1 s) (.inl rfl) (h16978 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17140 (s : Reads G) : Core.Check G.1 G.2 e10640 e10699 :=
  baseFull (.check_app e1712 e8782 e9192 e9 e9191 e9 e10699 (h13244 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e9191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17142 (s : Reads G) : Core.Check G.1 G.2 e2028 e2023 :=
  baseFull (.check_const 178 0 0 [] e2023 e2023 rfl s.c121 (by lv) ⟨by decide, by decide⟩)

private theorem h17149 (s : Reads G) : Core.Check G.1 G.2 e2029 e10700 :=
  baseFull (.check_app e2028 e74 e2023 e1 e2022 e1 e10700 (h17142 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e2022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17151 (s : Reads G) : Core.Check G.1 G.2 e10641 e10655 :=
  baseFull (.check_app e2029 e4522 e10700 e1 e331 e1 e10655 (h17149 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e331 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17153 (s : Reads G) : Core.Check G.1 G.2 e10642 e10698 :=
  baseFull (.check_app e10640 e10641 e10699 e10655 e10698 e10655 e10698 (h17140 s) (.inl rfl) (h17151 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10641] rfl e10698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17167 (s : Reads G) : Core.Check G.1 G.2 e10701 e10706 :=
  baseFull (.check_app e8794 e4353 e1490 e1 e1489 e1 e10706 (h12467 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17171 (s : Reads G) : Core.Check G.1 G.2 e10702 e10708 :=
  baseFull (.check_app e10701 e4352 e10706 e1 e10705 e1 e10708 (h17167 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e10705 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17173 (s : Reads G) : Core.Check G.1 G.2 e2038 e2037 :=
  baseFull (.check_const 188 0 0 [] e2037 e2037 rfl s.c122 (by lv) ⟨by decide, by decide⟩)

private theorem h17175 (s : Reads G) : Core.Check G.1 G.2 e10601 e10707 :=
  baseFull (.check_app e2038 e4352 e2037 e1 e2036 e1 e10707 (h17173 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e2036 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17177 (s : Reads G) : Core.Check G.1 G.2 e10703 e1 :=
  baseFull (.check_app e10702 e10601 e10708 e10707 e1 e10707 e1 (h17171 s) (.inl rfl) (h17175 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10601] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17178 (s : Reads G) : Core.Check G.1 G.2 e10647 e10695 :=
  baseFull (.check_lam e8782 e10646 e10703 e1 e1 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e10646 0 (by decide)) (h12419 s) (.inl rfl) (h17177 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17180 (s : Reads G) : Core.Check G.1 G.2 e10648 e10697 :=
  baseFull (.check_app e10642 e10647 e10698 e10695 e10697 e10695 e10697 (h17153 s) (.inl rfl) (h17178 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10647] rfl e10697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17182 (s : Reads G) : Core.Check G.1 G.2 e10649 e9 :=
  baseFull (.check_app e193 e8782 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17185 (s : Reads G) : Core.Check G.1 G.2 e10650 e10696 :=
  baseFull (.check_lam e10649 e4352 e4352 e1 e1 e9 2 Level.zero (by decide) (by exact plugCorrect [e10709] rfl e4352 0 (by decide)) (h17182 s) (.inl rfl) (h71 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17187 (s : Reads G) : Core.Check G.1 G.2 e10651 e1 :=
  baseFull (.check_app e10648 e10650 e10697 e10696 e1 e10696 e1 (h17180 s) (.inl rfl) (h17185 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10650] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17189 (s : Reads G) : Core.Check G.1 G.2 e10652 e28 :=
  baseFull (.check_app e41 e10651 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h17187 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10651] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17190 (s : Reads G) : Core.Check G.1 G.2 e10653 e9 :=
  baseFull (.check_app e10652 e4522 e28 e1 e9 e1 e9 (h17189 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17192 (s : Reads G) : Core.Check G.1 G.2 e2072 e353 :=
  baseFull (.check_const 1134 0 0 [] e353 e353 rfl s.c33 (by lv) ⟨by decide, by decide⟩)

private theorem h17213 (s : Reads G) : Core.Check G.1 G.2 e10654 e10723 :=
  baseFull (.check_app e2072 e4522 e353 e1 e352 e1 e10723 (h17192 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e352 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17215 (s : Reads G) : Core.Check G.1 G.2 e10655 e0 :=
  baseFull (.check_app e117 e8782 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17228 (s : Reads G) : Core.Check G.1 G.2 e10724 e10655 :=
  baseFull (.check_fvar 2 e10655 ⟨by decide, by decide⟩)

private theorem h17230 (s : Reads G) : Core.Check G.1 G.2 e10725 e10698 :=
  baseFull (.check_app e10640 e10724 e10699 e10655 e10698 e10655 e10698 (h17140 s) (.inl rfl) (h17228 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10724] rfl e10698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17231 (s : Reads G) : Core.Check G.1 G.2 e10726 e10697 :=
  baseFull (.check_app e10725 e10647 e10698 e10695 e10697 e10695 e10697 (h17230 s) (.inl rfl) (h17178 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10647] rfl e10697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17232 (s : Reads G) : Core.Check G.1 G.2 e10727 e1 :=
  baseFull (.check_app e10726 e10650 e10697 e10696 e1 e10696 e1 (h17231 s) (.inl rfl) (h17185 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10650] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17234 (s : Reads G) : Core.Check G.1 G.2 e10728 e28 :=
  baseFull (.check_app e41 e10727 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h17232 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10727] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17235 (s : Reads G) : Core.Check G.1 G.2 e10729 e9 :=
  baseFull (.check_app e10728 e4522 e28 e1 e9 e1 e9 (h17234 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17237 (s : Reads G) : Core.Check G.1 G.2 e10661 e10710 :=
  baseFull (.check_lam e10655 e10660 e10729 e9 e9 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e10724] rfl e10660 0 (by decide)) (h17215 s) (.inl rfl) (h17235 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17255 (s : Reads G) : Core.Check G.1 G.2 e10662 e10737 :=
  baseFull (.check_app e10654 e10661 e10723 e10710 e10722 e10710 e10737 (h17213 s) (.inl rfl) (h17237 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10661] rfl e10722 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17264 (s : Reads G) : Core.Check G.1 G.2 e10663 e10740 :=
  baseFull (.check_app e10662 e10641 e10737 e10655 e10736 e10655 e10740 (h17255 s) (.inl rfl) (h17151 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10641] rfl e10736 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17267 (s : Reads G) : Core.Check G.1 G.2 e2091 e1902 :=
  baseFull (.check_const 1135 0 0 [] e1902 e1902 rfl s.c92 (by lv) ⟨by decide, by decide⟩)

private theorem h17286 (s : Reads G) : Core.Check G.1 G.2 e10621 e10750 :=
  baseFull (.check_app e2091 e4353 e1902 e1 e1901 e1 e10750 (h17267 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e1901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17296 (s : Reads G) : Core.Check G.1 G.2 e10664 e10758 :=
  baseFull (.check_app e10621 e4522 e10750 e1 e10749 e1 e10758 (h17286 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e10749 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17306 (s : Reads G) : Core.Check G.1 G.2 e10685 e10764 :=
  baseFull (.check_app e10664 e8793 e10758 e8782 e10757 e8782 e10764 (h17296 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e10757 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17314 (s : Reads G) : Core.Check G.1 G.2 e10686 e10768 :=
  baseFull (.check_app e10685 e4352 e10764 e1 e10763 e1 e10768 (h17306 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e10763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17323 (s : Reads G) : Core.Check G.1 G.2 e10687 e10770 :=
  baseFull (.check_app e10686 e10601 e10768 e10707 e10767 e10707 e10770 (h17314 s) (.inl rfl) (h17175 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10601] rfl e10767 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17325 (s : Reads G) : Core.Check G.1 G.2 e10688 e10771 :=
  baseFull (.check_lam e8782 e10687 e10687 e10770 e10770 e9 3 Level.zero (by decide) (by exact plugCorrect [e10741] rfl e10687 0 (by decide)) (h12419 s) (.inl rfl) (h17323 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17345 (s : Reads G) : Core.Red G.1 G.2 e10773 e10778 :=
  baseFull (.red_beta e10655 e10660 e10772 e10778 (by exact plugCorrect [e10772] rfl e10660 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17346 (s : Reads G) : Core.Red G.1 G.2 e10777 e10779 :=
  baseFull (.red_app e41 e4391 e10776 (h139 s) ⟨by decide, by decide⟩)

private theorem h17347 (s : Reads G) : Core.Red G.1 G.2 e10778 e10780 :=
  baseFull (.red_app e10777 e10779 e4522 (h17346 s) ⟨by decide, by decide⟩)

private theorem h17348 (s : Reads G) : Core.Red G.1 G.2 e10769 e10781 :=
  baseFull (.red_app e41 e4391 e10703 (h139 s) ⟨by decide, by decide⟩)

private theorem h17349 (s : Reads G) : Core.Red G.1 G.2 e10770 e10782 :=
  baseFull (.red_app e10769 e10781 e4522 (h17348 s) ⟨by decide, by decide⟩)

private theorem h17350 (s : Reads G) : Core.Red G.1 G.2 e10781 e10783 :=
  baseFull (.red_app e4391 e4396 e10703 (h150 s) ⟨by decide, by decide⟩)

private theorem h17351 (s : Reads G) : Core.Red G.1 G.2 e10782 e10784 :=
  baseFull (.red_app e10781 e10783 e4522 (h17350 s) ⟨by decide, by decide⟩)

private theorem h17352 (s : Reads G) : Core.Red G.1 G.2 e10779 e10785 :=
  baseFull (.red_app e4391 e4396 e10776 (h150 s) ⟨by decide, by decide⟩)

private theorem h17353 (s : Reads G) : Core.Red G.1 G.2 e10780 e10786 :=
  baseFull (.red_app e10779 e10785 e4522 (h17352 s) ⟨by decide, by decide⟩)

private theorem h17354 (s : Reads G) : Core.Red G.1 G.2 e10785 e10787 :=
  baseFull (.red_app e4396 e38 e10776 (h183 s) ⟨by decide, by decide⟩)

private theorem h17355 (s : Reads G) : Core.Red G.1 G.2 e10786 e10788 :=
  baseFull (.red_app e10785 e10787 e4522 (h17354 s) ⟨by decide, by decide⟩)

private theorem h17356 (s : Reads G) : Core.Red G.1 G.2 e10783 e10789 :=
  baseFull (.red_app e4396 e38 e10703 (h183 s) ⟨by decide, by decide⟩)

private theorem h17357 (s : Reads G) : Core.Red G.1 G.2 e10784 e10790 :=
  baseFull (.red_app e10783 e10789 e4522 (h17356 s) ⟨by decide, by decide⟩)

private theorem h17358 (s : Reads G) : Core.Red G.1 G.2 e10701 e10791 :=
  baseFull (.red_app e8794 e9636 e4353 (h14311 s) ⟨by decide, by decide⟩)

private theorem h17359 (s : Reads G) : Core.Red G.1 G.2 e10702 e10792 :=
  baseFull (.red_app e10701 e10791 e4352 (h17358 s) ⟨by decide, by decide⟩)

private theorem h17360 (s : Reads G) : Core.Red G.1 G.2 e10703 e10793 :=
  baseFull (.red_app e10702 e10792 e10601 (h17359 s) ⟨by decide, by decide⟩)

private theorem h17361 (s : Reads G) : Core.Red G.1 G.2 e10791 e10794 :=
  baseFull (.red_app e9636 e9656 e4353 (h14338 s) ⟨by decide, by decide⟩)

private theorem h17372 (s : Reads G) : Core.Red G.1 G.2 e10794 e10800 :=
  baseFull (.red_beta e1 e9655 e4353 e10800 (by exact plugCorrect [e4353] rfl e9655 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17373 (s : Reads G) : Core.Red G.1 G.2 e10791 e10800 :=
  baseFull (.red_trans e10791 e10794 e10800 (h17361 s) (h17372 s) ⟨by decide, by decide⟩)

private theorem h17374 (s : Reads G) : Core.Red G.1 G.2 e10792 e10801 :=
  baseFull (.red_app e10791 e10800 e4352 (h17373 s) ⟨by decide, by decide⟩)

private theorem h17379 (s : Reads G) : Core.Red G.1 G.2 e10801 e10804 :=
  baseFull (.red_beta e1 e10799 e4352 e10804 (by exact plugCorrect [e4352] rfl e10799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17380 (s : Reads G) : Core.Red G.1 G.2 e10792 e10804 :=
  baseFull (.red_trans e10792 e10801 e10804 (h17374 s) (h17379 s) ⟨by decide, by decide⟩)

private theorem h17381 (s : Reads G) : Core.Red G.1 G.2 e10793 e10805 :=
  baseFull (.red_app e10792 e10804 e10601 (h17380 s) ⟨by decide, by decide⟩)

private theorem h17384 (s : Reads G) : Core.Red G.1 G.2 e10805 e10806 :=
  baseFull (.red_beta e10707 e10803 e10601 e10806 (by exact plugCorrect [e10601] rfl e10803 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17385 (s : Reads G) : Core.Red G.1 G.2 e10793 e10806 :=
  baseFull (.red_trans e10793 e10805 e10806 (h17381 s) (h17384 s) ⟨by decide, by decide⟩)

private theorem h17386 (s : Reads G) : Core.Red G.1 G.2 e10795 e10807 :=
  baseFull (.red_app e1494 e9670 e4353 (h14362 s) ⟨by decide, by decide⟩)

private theorem h17387 (s : Reads G) : Core.Red G.1 G.2 e10796 e10808 :=
  baseFull (.red_app e10795 e10807 e9650 (h17386 s) ⟨by decide, by decide⟩)

private theorem h17388 (s : Reads G) : Core.Red G.1 G.2 e10802 e10809 :=
  baseFull (.red_app e10796 e10808 e4352 (h17387 s) ⟨by decide, by decide⟩)

private theorem h17389 (s : Reads G) : Core.Red G.1 G.2 e10806 e10810 :=
  baseFull (.red_app e10802 e10809 e10601 (h17388 s) ⟨by decide, by decide⟩)

private theorem h17390 (s : Reads G) : Core.Red G.1 G.2 e10807 e10811 :=
  baseFull (.red_app e9670 e9683 e4353 (h14388 s) ⟨by decide, by decide⟩)

private theorem h17397 (s : Reads G) : Core.Red G.1 G.2 e10811 e10815 :=
  baseFull (.red_beta e1 e9682 e4353 e10815 (by exact plugCorrect [e4353] rfl e9682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17398 (s : Reads G) : Core.Red G.1 G.2 e10807 e10815 :=
  baseFull (.red_trans e10807 e10811 e10815 (h17390 s) (h17397 s) ⟨by decide, by decide⟩)

private theorem h17399 (s : Reads G) : Core.Red G.1 G.2 e10808 e10816 :=
  baseFull (.red_app e10807 e10815 e9650 (h17398 s) ⟨by decide, by decide⟩)

private theorem h17403 (s : Reads G) : Core.Red G.1 G.2 e10816 e10818 :=
  baseFull (.red_beta e9677 e10814 e9650 e10818 (by exact plugCorrect [e9650] rfl e10814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17404 (s : Reads G) : Core.Red G.1 G.2 e10808 e10818 :=
  baseFull (.red_trans e10808 e10816 e10818 (h17399 s) (h17403 s) ⟨by decide, by decide⟩)

private theorem h17405 (s : Reads G) : Core.Red G.1 G.2 e10809 e10819 :=
  baseFull (.red_app e10808 e10818 e4352 (h17404 s) ⟨by decide, by decide⟩)

private theorem h17406 (s : Reads G) : Core.Red G.1 G.2 e10810 e10820 :=
  baseFull (.red_app e10809 e10819 e10601 (h17405 s) ⟨by decide, by decide⟩)

private theorem h17407 (s : Reads G) : Core.Red G.1 G.2 e10812 e10821 :=
  baseFull (.red_app e9678 e9796 e4353 (h14663 s) ⟨by decide, by decide⟩)

private theorem h17408 (s : Reads G) : Core.Red G.1 G.2 e10817 e10822 :=
  baseFull (.red_app e10812 e10821 e9650 (h17407 s) ⟨by decide, by decide⟩)

private theorem h17409 (s : Reads G) : Core.Red G.1 G.2 e10821 e10823 :=
  baseFull (.red_app e9796 e9822 e4353 (h14713 s) ⟨by decide, by decide⟩)

private theorem h17413 (s : Reads G) : Core.Red G.1 G.2 e10823 e10825 :=
  baseFull (.red_beta e1 e9821 e4353 e10825 (by exact plugCorrect [e4353] rfl e9821 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17414 (s : Reads G) : Core.Red G.1 G.2 e10821 e10825 :=
  baseFull (.red_trans e10821 e10823 e10825 (h17409 s) (h17413 s) ⟨by decide, by decide⟩)

private theorem h17415 (s : Reads G) : Core.Red G.1 G.2 e10822 e10826 :=
  baseFull (.red_app e10821 e10825 e9650 (h17414 s) ⟨by decide, by decide⟩)

private theorem h17418 (s : Reads G) : Core.Red G.1 G.2 e10826 e10827 :=
  baseFull (.red_beta e9677 e10824 e9650 e10827 (by exact plugCorrect [e9650] rfl e10824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17423 (s : Reads G) : Core.Red G.1 G.2 e10827 e10828 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e9802) (z := e9830) (s := e9837) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h17424 (s : Reads G) : Core.Red G.1 G.2 e10828 e10829 :=
  baseFull (.red_app e10052 e10076 e4352 (h15501 s) ⟨by decide, by decide⟩)

private theorem h17430 (s : Reads G) : Core.Red G.1 G.2 e10829 e10832 :=
  baseFull (.red_beta e1 e10075 e4352 e10832 (by exact plugCorrect [e4352] rfl e10075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17440 (s : Reads G) : Core.Red G.1 G.2 e10830 e10839 :=
  baseFull (.red_beta e1 e9836 e4352 e10839 (by exact plugCorrect [e4352] rfl e9836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17441 (s : Reads G) : Core.Red G.1 G.2 e10832 e10840 :=
  baseFull (.red_app e10830 e10839 e10831 (h17440 s) ⟨by decide, by decide⟩)

private theorem h17449 (s : Reads G) : Core.Red G.1 G.2 e10840 e10843 :=
  baseFull (.red_beta e10429 e10838 e10831 e10843 (by exact plugCorrect [e10831] rfl e10838 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17450 (s : Reads G) : Core.Red G.1 G.2 e10832 e10843 :=
  baseFull (.red_trans e10832 e10840 e10843 (h17441 s) (h17449 s) ⟨by decide, by decide⟩)

private theorem h17451 (s : Reads G) : Core.Red G.1 G.2 e10829 e10843 :=
  baseFull (.red_trans e10829 e10832 e10843 (h17430 s) (h17450 s) ⟨by decide, by decide⟩)

private theorem h17452 (s : Reads G) : Core.Red G.1 G.2 e10828 e10843 :=
  baseFull (.red_trans e10828 e10829 e10843 (h17424 s) (h17451 s) ⟨by decide, by decide⟩)

private theorem h17453 (s : Reads G) : Core.Red G.1 G.2 e10827 e10843 :=
  baseFull (.red_trans e10827 e10828 e10843 (h17423 s) (h17452 s) ⟨by decide, by decide⟩)

private theorem h17454 (s : Reads G) : Core.Red G.1 G.2 e10826 e10843 :=
  baseFull (.red_trans e10826 e10827 e10843 (h17418 s) (h17453 s) ⟨by decide, by decide⟩)

private theorem h17455 (s : Reads G) : Core.Red G.1 G.2 e10822 e10843 :=
  baseFull (.red_trans e10822 e10826 e10843 (h17415 s) (h17454 s) ⟨by decide, by decide⟩)

private theorem h17456 (s : Reads G) : Core.Red G.1 G.2 e10817 e10843 :=
  baseFull (.red_trans e10817 e10822 e10843 (h17408 s) (h17455 s) ⟨by decide, by decide⟩)

private theorem h17463 (s : Reads G) : Core.Red G.1 G.2 e10818 e10841 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e10817 e10843 e10841 (.inr (h17456 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e10519,e10429,e10841,e10831],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10519,e10429,e10841,e10831],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h17464 (s : Reads G) : Core.Red G.1 G.2 e10819 e10844 :=
  baseFull (.red_app e10818 e10841 e4352 (h17463 s) ⟨by decide, by decide⟩)

private theorem h17465 (s : Reads G) : Core.Red G.1 G.2 e10820 e10845 :=
  baseFull (.red_app e10819 e10844 e10601 (h17464 s) ⟨by decide, by decide⟩)

private theorem h17466 (s : Reads G) : Core.Red G.1 G.2 e10835 e10846 :=
  baseFull (.red_app e9650 e10099 e4353 (h15562 s) ⟨by decide, by decide⟩)

private theorem h17467 (s : Reads G) : Core.Red G.1 G.2 e10841 e10847 :=
  baseFull (.red_app e10835 e10846 e10831 (h17466 s) ⟨by decide, by decide⟩)

private theorem h17468 (s : Reads G) : Core.Red G.1 G.2 e10844 e10848 :=
  baseFull (.red_app e10841 e10847 e4352 (h17467 s) ⟨by decide, by decide⟩)

private theorem h17469 (s : Reads G) : Core.Red G.1 G.2 e10845 e10849 :=
  baseFull (.red_app e10844 e10848 e10601 (h17468 s) ⟨by decide, by decide⟩)

private theorem h17470 (s : Reads G) : Core.Red G.1 G.2 e10846 e10850 :=
  baseFull (.red_app e10099 e10146 e4353 (h15649 s) ⟨by decide, by decide⟩)

private theorem h17484 (s : Reads G) : Core.Red G.1 G.2 e10850 e10857 :=
  baseFull (.red_beta e1 e10145 e4353 e10857 (by exact plugCorrect [e4353] rfl e10145 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17485 (s : Reads G) : Core.Red G.1 G.2 e10846 e10857 :=
  baseFull (.red_trans e10846 e10850 e10857 (h17470 s) (h17484 s) ⟨by decide, by decide⟩)

private theorem h17486 (s : Reads G) : Core.Red G.1 G.2 e10847 e10858 :=
  baseFull (.red_app e10846 e10857 e10831 (h17485 s) ⟨by decide, by decide⟩)

private theorem h17494 (s : Reads G) : Core.Red G.1 G.2 e10858 e10861 :=
  baseFull (.red_beta e10527 e10856 e10831 e10861 (by exact plugCorrect [e10831] rfl e10856 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17495 (s : Reads G) : Core.Red G.1 G.2 e10847 e10861 :=
  baseFull (.red_trans e10847 e10858 e10861 (h17486 s) (h17494 s) ⟨by decide, by decide⟩)

private theorem h17496 (s : Reads G) : Core.Red G.1 G.2 e10848 e10862 :=
  baseFull (.red_app e10847 e10861 e4352 (h17495 s) ⟨by decide, by decide⟩)

private theorem h17543 (s : Reads G) : Core.Red G.1 G.2 e10862 e10893 :=
  baseFull (.red_beta e1 e10860 e4352 e10893 (by exact plugCorrect [e4352] rfl e10860 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17544 (s : Reads G) : Core.Red G.1 G.2 e10848 e10893 :=
  baseFull (.red_trans e10848 e10862 e10893 (h17496 s) (h17543 s) ⟨by decide, by decide⟩)

private theorem h17545 (s : Reads G) : Core.Red G.1 G.2 e10849 e10894 :=
  baseFull (.red_app e10848 e10893 e10601 (h17544 s) ⟨by decide, by decide⟩)

private theorem h17552 (s : Reads G) : Core.Red G.1 G.2 e10894 e10897 :=
  baseFull (.red_beta e10707 e10892 e10601 e10897 (by exact plugCorrect [e10601] rfl e10892 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17553 (s : Reads G) : Core.Red G.1 G.2 e10849 e10897 :=
  baseFull (.red_trans e10849 e10894 e10897 (h17545 s) (h17552 s) ⟨by decide, by decide⟩)

private theorem h17554 (s : Reads G) : Core.Red G.1 G.2 e10863 e10898 :=
  baseFull (.red_app e1664 e10203 e4352 (h15770 s) ⟨by decide, by decide⟩)

private theorem h17555 (s : Reads G) : Core.Red G.1 G.2 e10866 e10899 :=
  baseFull (.red_app e10863 e10898 e10865 (h17554 s) ⟨by decide, by decide⟩)

private theorem h17556 (s : Reads G) : Core.Red G.1 G.2 e10867 e10900 :=
  baseFull (.red_app e10866 e10899 e4353 (h17555 s) ⟨by decide, by decide⟩)

private theorem h17557 (s : Reads G) : Core.Red G.1 G.2 e10895 e10901 :=
  baseFull (.red_app e10867 e10900 e10601 (h17556 s) ⟨by decide, by decide⟩)

private theorem h17558 (s : Reads G) : Core.Red G.1 G.2 e10896 e10902 :=
  baseFull (.red_app e10895 e10901 e10890 (h17557 s) ⟨by decide, by decide⟩)

private theorem h17559 (s : Reads G) : Core.Red G.1 G.2 e10897 e10903 :=
  baseFull (.red_app e10896 e10902 e10831 (h17558 s) ⟨by decide, by decide⟩)

private theorem h17667 (s : Reads G) : Core.Red G.1 G.2 e10898 e10964 :=
  baseFull (.red_beta e1 e10202 e4352 e10964 (by exact plugCorrect [e4352] rfl e10202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17668 (s : Reads G) : Core.Red G.1 G.2 e10899 e10965 :=
  baseFull (.red_app e10898 e10964 e10865 (h17667 s) ⟨by decide, by decide⟩)

private theorem h17711 (s : Reads G) : Core.Red G.1 G.2 e10965 e10986 :=
  baseFull (.red_beta e10905 e10963 e10865 e10986 (by exact plugCorrect [e10865] rfl e10963 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17712 (s : Reads G) : Core.Red G.1 G.2 e10899 e10986 :=
  baseFull (.red_trans e10899 e10965 e10986 (h17668 s) (h17711 s) ⟨by decide, by decide⟩)

private theorem h17713 (s : Reads G) : Core.Red G.1 G.2 e10900 e10987 :=
  baseFull (.red_app e10899 e10986 e4353 (h17712 s) ⟨by decide, by decide⟩)

private theorem h17726 (s : Reads G) : Core.Red G.1 G.2 e10987 e10993 :=
  baseFull (.red_beta e1 e10985 e4353 e10993 (by exact plugCorrect [e4353] rfl e10985 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17727 (s : Reads G) : Core.Red G.1 G.2 e10900 e10993 :=
  baseFull (.red_trans e10900 e10987 e10993 (h17713 s) (h17726 s) ⟨by decide, by decide⟩)

private theorem h17728 (s : Reads G) : Core.Red G.1 G.2 e10901 e10994 :=
  baseFull (.red_app e10900 e10993 e10601 (h17727 s) ⟨by decide, by decide⟩)

private theorem h17734 (s : Reads G) : Core.Red G.1 G.2 e10994 e10996 :=
  baseFull (.red_beta e10707 e10992 e10601 e10996 (by exact plugCorrect [e10601] rfl e10992 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17735 (s : Reads G) : Core.Red G.1 G.2 e10901 e10996 :=
  baseFull (.red_trans e10901 e10994 e10996 (h17728 s) (h17734 s) ⟨by decide, by decide⟩)

private theorem h17736 (s : Reads G) : Core.Red G.1 G.2 e10902 e10997 :=
  baseFull (.red_app e10901 e10996 e10890 (h17735 s) ⟨by decide, by decide⟩)

private theorem h17751 (s : Reads G) : Core.Red G.1 G.2 e10997 e11003 :=
  baseFull (.red_beta e10969 e10995 e10890 e11003 (by exact plugCorrect [e10890] rfl e10995 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17752 (s : Reads G) : Core.Red G.1 G.2 e10902 e11003 :=
  baseFull (.red_trans e10902 e10997 e11003 (h17736 s) (h17751 s) ⟨by decide, by decide⟩)

private theorem h17753 (s : Reads G) : Core.Red G.1 G.2 e10903 e11004 :=
  baseFull (.red_app e10902 e11003 e10831 (h17752 s) ⟨by decide, by decide⟩)

private theorem h17754 (s : Reads G) : Core.Red G.1 G.2 e10974 e11005 :=
  baseFull (.red_app e7988 e8059 e10973 (h10384 s) ⟨by decide, by decide⟩)

private theorem h17755 (s : Reads G) : Core.Red G.1 G.2 e10988 e11006 :=
  baseFull (.red_app e10974 e11005 e4353 (h17754 s) ⟨by decide, by decide⟩)

private theorem h17756 (s : Reads G) : Core.Red G.1 G.2 e10989 e11007 :=
  baseFull (.red_app e10988 e11006 e10980 (h17755 s) ⟨by decide, by decide⟩)

private theorem h17757 (s : Reads G) : Core.Red G.1 G.2 e11002 e11008 :=
  baseFull (.red_app e10989 e11007 e11001 (h17756 s) ⟨by decide, by decide⟩)

private theorem h17758 (s : Reads G) : Core.Red G.1 G.2 e11003 e11009 :=
  baseFull (.red_app e11002 e11008 e10601 (h17757 s) ⟨by decide, by decide⟩)

private theorem h17759 (s : Reads G) : Core.Red G.1 G.2 e11004 e11010 :=
  baseFull (.red_app e11003 e11009 e10831 (h17758 s) ⟨by decide, by decide⟩)

private theorem h17787 (s : Reads G) : Core.Red G.1 G.2 e11005 e11023 :=
  baseFull (.red_beta e2359 e8058 e10973 e11023 (by exact plugCorrect [e10973] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17788 (s : Reads G) : Core.Red G.1 G.2 e11006 e11024 :=
  baseFull (.red_app e11005 e11023 e4353 (h17787 s) ⟨by decide, by decide⟩)

private theorem h17795 (s : Reads G) : Core.Red G.1 G.2 e11024 e11027 :=
  baseFull (.red_beta e1 e11022 e4353 e11027 (by exact plugCorrect [e4353] rfl e11022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17796 (s : Reads G) : Core.Red G.1 G.2 e11006 e11027 :=
  baseFull (.red_trans e11006 e11024 e11027 (h17788 s) (h17795 s) ⟨by decide, by decide⟩)

private theorem h17797 (s : Reads G) : Core.Red G.1 G.2 e11007 e11028 :=
  baseFull (.red_app e11006 e11027 e10980 (h17796 s) ⟨by decide, by decide⟩)

private theorem h17808 (s : Reads G) : Core.Red G.1 G.2 e11028 e11032 :=
  baseFull (.red_beta e11011 e11026 e10980 e11032 (by exact plugCorrect [e10980] rfl e11026 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17809 (s : Reads G) : Core.Red G.1 G.2 e11007 e11032 :=
  baseFull (.red_trans e11007 e11028 e11032 (h17797 s) (h17808 s) ⟨by decide, by decide⟩)

private theorem h17810 (s : Reads G) : Core.Red G.1 G.2 e11008 e11033 :=
  baseFull (.red_app e11007 e11032 e11001 (h17809 s) ⟨by decide, by decide⟩)

private theorem h17823 (s : Reads G) : Core.Red G.1 G.2 e11033 e11038 :=
  baseFull (.red_beta e11013 e11031 e11001 e11038 (by exact plugCorrect [e11001] rfl e11031 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17836 (s : Reads G) : Core.Red G.1 G.2 e11038 e11042 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e10973) (z := e10980) (s := e11036) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h17857 (s : Reads G) : Core.Red G.1 G.2 e11039 e11052 :=
  baseFull (.red_beta e2359 e7918 e10973 e11052 (by exact plugCorrect [e10973] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17858 (s : Reads G) : Core.Red G.1 G.2 e11040 e11053 :=
  baseFull (.red_app e11039 e11052 e10980 (h17857 s) ⟨by decide, by decide⟩)

private theorem h17872 (s : Reads G) : Core.Red G.1 G.2 e11053 e11058 :=
  baseFull (.red_beta e11011 e11051 e10980 e11058 (by exact plugCorrect [e10980] rfl e11051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17873 (s : Reads G) : Core.Red G.1 G.2 e11040 e11058 :=
  baseFull (.red_trans e11040 e11053 e11058 (h17858 s) (h17872 s) ⟨by decide, by decide⟩)

private theorem h17874 (s : Reads G) : Core.Red G.1 G.2 e11041 e11059 :=
  baseFull (.red_app e11040 e11058 e11036 (h17873 s) ⟨by decide, by decide⟩)

private theorem h17885 (s : Reads G) : Core.Red G.1 G.2 e11059 e11063 :=
  baseFull (.red_beta e11045 e11057 e11036 e11063 (by exact plugCorrect [e11036] rfl e11057 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17886 (s : Reads G) : Core.Red G.1 G.2 e11041 e11063 :=
  baseFull (.red_trans e11041 e11059 e11063 (h17874 s) (h17885 s) ⟨by decide, by decide⟩)

private theorem h17887 (s : Reads G) : Core.Red G.1 G.2 e11042 e11064 :=
  baseFull (.red_app e11041 e11063 e4352 (h17886 s) ⟨by decide, by decide⟩)

private theorem h17893 (s : Reads G) : Core.Red G.1 G.2 e11064 e11067 :=
  baseFull (.red_beta e1 e11062 e4352 e11067 (by exact plugCorrect [e4352] rfl e11062 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17899 (s : Reads G) : Core.Red G.1 G.2 e11065 e11070 :=
  baseFull (.red_beta e1 e11035 e4352 e11070 (by exact plugCorrect [e4352] rfl e11035 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17900 (s : Reads G) : Core.Red G.1 G.2 e11067 e11071 :=
  baseFull (.red_app e11065 e11070 e11066 (h17899 s) ⟨by decide, by decide⟩)

private theorem h17902 (s : Reads G) : Core.Red G.1 G.2 e11071 e11069 :=
  baseFull (.red_beta e11068 e11069 e11066 e11069 (by exact plugCorrect [e11066] rfl e11069 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17909 (s : Reads G) : Core.Red G.1 G.2 e11069 e11074 :=
  baseFull (.red_beta e1 e11000 e4352 e11074 (by exact plugCorrect [e4352] rfl e11000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17910 (s : Reads G) : Core.Red G.1 G.2 e11071 e11074 :=
  baseFull (.red_trans e11071 e11069 e11074 (h17902 s) (h17909 s) ⟨by decide, by decide⟩)

private theorem h17911 (s : Reads G) : Core.Red G.1 G.2 e11067 e11074 :=
  baseFull (.red_trans e11067 e11071 e11074 (h17900 s) (h17910 s) ⟨by decide, by decide⟩)

private theorem h17912 (s : Reads G) : Core.Red G.1 G.2 e11064 e11074 :=
  baseFull (.red_trans e11064 e11067 e11074 (h17893 s) (h17911 s) ⟨by decide, by decide⟩)

private theorem h17913 (s : Reads G) : Core.Red G.1 G.2 e11042 e11074 :=
  baseFull (.red_trans e11042 e11064 e11074 (h17887 s) (h17912 s) ⟨by decide, by decide⟩)

private theorem h17914 (s : Reads G) : Core.Red G.1 G.2 e11038 e11074 :=
  baseFull (.red_trans e11038 e11042 e11074 (h17836 s) (h17913 s) ⟨by decide, by decide⟩)

private theorem h17915 (s : Reads G) : Core.Red G.1 G.2 e11033 e11074 :=
  baseFull (.red_trans e11033 e11038 e11074 (h17823 s) (h17914 s) ⟨by decide, by decide⟩)

private theorem h17916 (s : Reads G) : Core.Red G.1 G.2 e11008 e11074 :=
  baseFull (.red_trans e11008 e11033 e11074 (h17810 s) (h17915 s) ⟨by decide, by decide⟩)

private theorem h17917 (s : Reads G) : Core.Red G.1 G.2 e11009 e11075 :=
  baseFull (.red_app e11008 e11074 e10601 (h17916 s) ⟨by decide, by decide⟩)

private theorem h17920 (s : Reads G) : Core.Red G.1 G.2 e11075 e11076 :=
  baseFull (.red_beta e10707 e11073 e10601 e11076 (by exact plugCorrect [e10601] rfl e11073 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17938 (s : Reads G) : Core.Red G.1 G.2 e11072 e11086 :=
  baseFull (.red_beta e1 e10889 e4352 e11086 (by exact plugCorrect [e4352] rfl e10889 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17939 (s : Reads G) : Core.Red G.1 G.2 e11076 e11087 :=
  baseFull (.red_app e11072 e11086 e10601 (h17938 s) ⟨by decide, by decide⟩)

private theorem h17953 (s : Reads G) : Core.Red G.1 G.2 e11087 e11093 :=
  baseFull (.red_beta e10707 e11085 e10601 e11093 (by exact plugCorrect [e10601] rfl e11085 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17954 (s : Reads G) : Core.Red G.1 G.2 e11076 e11093 :=
  baseFull (.red_trans e11076 e11087 e11093 (h17939 s) (h17953 s) ⟨by decide, by decide⟩)

private theorem h17955 (s : Reads G) : Core.Red G.1 G.2 e11075 e11093 :=
  baseFull (.red_trans e11075 e11076 e11093 (h17920 s) (h17954 s) ⟨by decide, by decide⟩)

private theorem h17956 (s : Reads G) : Core.Red G.1 G.2 e11009 e11093 :=
  baseFull (.red_trans e11009 e11075 e11093 (h17917 s) (h17955 s) ⟨by decide, by decide⟩)

private theorem h17957 (s : Reads G) : Core.Red G.1 G.2 e11010 e11094 :=
  baseFull (.red_app e11009 e11093 e10831 (h17956 s) ⟨by decide, by decide⟩)

private theorem h17970 (s : Reads G) : Core.Red G.1 G.2 e11094 e11100 :=
  baseFull (.red_beta e10527 e11092 e10831 e11100 (by exact plugCorrect [e10831] rfl e11092 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17971 (s : Reads G) : Core.Red G.1 G.2 e11010 e11100 :=
  baseFull (.red_trans e11010 e11094 e11100 (h17957 s) (h17970 s) ⟨by decide, by decide⟩)

private theorem h17972 (s : Reads G) : Core.Red G.1 G.2 e10870 e11101 :=
  baseFull (.red_app e1712 e9704 e8566 (h14425 s) ⟨by decide, by decide⟩)

private theorem h17973 (s : Reads G) : Core.Red G.1 G.2 e10872 e11102 :=
  baseFull (.red_app e10870 e11101 e10871 (h17972 s) ⟨by decide, by decide⟩)

private theorem h17974 (s : Reads G) : Core.Red G.1 G.2 e11099 e11103 :=
  baseFull (.red_app e10872 e11102 e11098 (h17973 s) ⟨by decide, by decide⟩)

private theorem h17975 (s : Reads G) : Core.Red G.1 G.2 e11100 e11104 :=
  baseFull (.red_app e11099 e11103 e10886 (h17974 s) ⟨by decide, by decide⟩)

private theorem h17976 (s : Reads G) : Core.Red G.1 G.2 e10640 e11105 :=
  baseFull (.red_app e1712 e9704 e8782 (h14425 s) ⟨by decide, by decide⟩)

private theorem h17977 (s : Reads G) : Core.Red G.1 G.2 e10774 e11106 :=
  baseFull (.red_app e10640 e11105 e10772 (h17976 s) ⟨by decide, by decide⟩)

private theorem h17978 (s : Reads G) : Core.Red G.1 G.2 e10775 e11107 :=
  baseFull (.red_app e10774 e11106 e10647 (h17977 s) ⟨by decide, by decide⟩)

private theorem h17979 (s : Reads G) : Core.Red G.1 G.2 e10776 e11108 :=
  baseFull (.red_app e10775 e11107 e10650 (h17978 s) ⟨by decide, by decide⟩)

private theorem h17980 (s : Reads G) : Core.Red G.1 G.2 e11105 e11109 :=
  baseFull (.red_app e9704 e9719 e8782 (h14448 s) ⟨by decide, by decide⟩)

private theorem h18007 (s : Reads G) : Core.Red G.1 G.2 e11109 e11124 :=
  baseFull (.red_beta e9 e9718 e8782 e11124 (by exact plugCorrect [e8782] rfl e9718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18008 (s : Reads G) : Core.Red G.1 G.2 e11105 e11124 :=
  baseFull (.red_trans e11105 e11109 e11124 (h17980 s) (h18007 s) ⟨by decide, by decide⟩)

private theorem h18009 (s : Reads G) : Core.Red G.1 G.2 e11106 e11125 :=
  baseFull (.red_app e11105 e11124 e10772 (h18008 s) ⟨by decide, by decide⟩)

private theorem h18026 (s : Reads G) : Core.Red G.1 G.2 e11125 e11133 :=
  baseFull (.red_beta e10655 e11123 e10772 e11133 (by exact plugCorrect [e10772] rfl e11123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18027 (s : Reads G) : Core.Red G.1 G.2 e11106 e11133 :=
  baseFull (.red_trans e11106 e11125 e11133 (h18009 s) (h18026 s) ⟨by decide, by decide⟩)

private theorem h18028 (s : Reads G) : Core.Red G.1 G.2 e11107 e11134 :=
  baseFull (.red_app e11106 e11133 e10647 (h18027 s) ⟨by decide, by decide⟩)

private theorem h18037 (s : Reads G) : Core.Red G.1 G.2 e11134 e11137 :=
  baseFull (.red_beta e10695 e11132 e10647 e11137 (by exact plugCorrect [e10647] rfl e11132 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18038 (s : Reads G) : Core.Red G.1 G.2 e11107 e11137 :=
  baseFull (.red_trans e11107 e11134 e11137 (h18028 s) (h18037 s) ⟨by decide, by decide⟩)

private theorem h18039 (s : Reads G) : Core.Red G.1 G.2 e11108 e11138 :=
  baseFull (.red_app e11107 e11137 e10650 (h18038 s) ⟨by decide, by decide⟩)

private theorem h18048 (s : Reads G) : Core.Red G.1 G.2 e11138 e11141 :=
  baseFull (.red_beta e10696 e11136 e10650 e11141 (by exact plugCorrect [e10650] rfl e11136 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18049 (s : Reads G) : Core.Red G.1 G.2 e11108 e11141 :=
  baseFull (.red_trans e11108 e11138 e11141 (h18039 s) (h18048 s) ⟨by decide, by decide⟩)

private theorem h18050 (s : Reads G) : Core.Red G.1 G.2 e11101 e11142 :=
  baseFull (.red_app e9704 e9719 e8566 (h14448 s) ⟨by decide, by decide⟩)

private theorem h18089 (s : Reads G) : Core.Red G.1 G.2 e11142 e11160 :=
  baseFull (.red_beta e9 e9718 e8566 e11160 (by exact plugCorrect [e8566] rfl e9718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18090 (s : Reads G) : Core.Red G.1 G.2 e11101 e11160 :=
  baseFull (.red_trans e11101 e11142 e11160 (h18050 s) (h18089 s) ⟨by decide, by decide⟩)

private theorem h18091 (s : Reads G) : Core.Red G.1 G.2 e11102 e11161 :=
  baseFull (.red_app e11101 e11160 e10871 (h18090 s) ⟨by decide, by decide⟩)

private theorem h18109 (s : Reads G) : Core.Red G.1 G.2 e11161 e11169 :=
  baseFull (.red_beta e11143 e11159 e10871 e11169 (by exact plugCorrect [e10871] rfl e11159 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18110 (s : Reads G) : Core.Red G.1 G.2 e11102 e11169 :=
  baseFull (.red_trans e11102 e11161 e11169 (h18091 s) (h18109 s) ⟨by decide, by decide⟩)

private theorem h18111 (s : Reads G) : Core.Red G.1 G.2 e11103 e11170 :=
  baseFull (.red_app e11102 e11169 e11098 (h18110 s) ⟨by decide, by decide⟩)

private theorem h18120 (s : Reads G) : Core.Red G.1 G.2 e11170 e11173 :=
  baseFull (.red_beta e11144 e11168 e11098 e11173 (by exact plugCorrect [e11098] rfl e11168 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18121 (s : Reads G) : Core.Red G.1 G.2 e11103 e11173 :=
  baseFull (.red_trans e11103 e11170 e11173 (h18111 s) (h18120 s) ⟨by decide, by decide⟩)

private theorem h18122 (s : Reads G) : Core.Red G.1 G.2 e11104 e11174 :=
  baseFull (.red_app e11103 e11173 e10886 (h18121 s) ⟨by decide, by decide⟩)

private theorem h18131 (s : Reads G) : Core.Red G.1 G.2 e11174 e11177 :=
  baseFull (.red_beta e11145 e11172 e10886 e11177 (by exact plugCorrect [e10886] rfl e11172 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18132 (s : Reads G) : Core.Red G.1 G.2 e11104 e11177 :=
  baseFull (.red_trans e11104 e11174 e11177 (h18122 s) (h18131 s) ⟨by decide, by decide⟩)

private theorem h18133 (s : Reads G) : Core.Red G.1 G.2 e11149 e11178 :=
  baseFull (.red_app e4584 e4650 e11148 (h898 s) ⟨by decide, by decide⟩)

private theorem h18134 (s : Reads G) : Core.Red G.1 G.2 e11163 e11179 :=
  baseFull (.red_app e11149 e11178 e11162 (h18133 s) ⟨by decide, by decide⟩)

private theorem h18135 (s : Reads G) : Core.Red G.1 G.2 e11175 e11180 :=
  baseFull (.red_app e11163 e11179 e10886 (h18134 s) ⟨by decide, by decide⟩)

private theorem h18136 (s : Reads G) : Core.Red G.1 G.2 e11176 e11181 :=
  baseFull (.red_app e11175 e11180 e11098 (h18135 s) ⟨by decide, by decide⟩)

private theorem h18137 (s : Reads G) : Core.Red G.1 G.2 e11177 e11182 :=
  baseFull (.red_app e11176 e11181 e11166 (h18136 s) ⟨by decide, by decide⟩)

private theorem h18138 (s : Reads G) : Core.Red G.1 G.2 e11113 e11183 :=
  baseFull (.red_app e4584 e4650 e11112 (h898 s) ⟨by decide, by decide⟩)

private theorem h18139 (s : Reads G) : Core.Red G.1 G.2 e11127 e11184 :=
  baseFull (.red_app e11113 e11183 e11126 (h18138 s) ⟨by decide, by decide⟩)

private theorem h18140 (s : Reads G) : Core.Red G.1 G.2 e11139 e11185 :=
  baseFull (.red_app e11127 e11184 e10650 (h18139 s) ⟨by decide, by decide⟩)

private theorem h18141 (s : Reads G) : Core.Red G.1 G.2 e11140 e11186 :=
  baseFull (.red_app e11139 e11185 e10647 (h18140 s) ⟨by decide, by decide⟩)

private theorem h18142 (s : Reads G) : Core.Red G.1 G.2 e11141 e11187 :=
  baseFull (.red_app e11140 e11186 e11130 (h18141 s) ⟨by decide, by decide⟩)

private theorem h18163 (s : Reads G) : Core.Red G.1 G.2 e11183 e11196 :=
  baseFull (.red_beta e4642 e4649 e11112 e11196 (by exact plugCorrect [e11112] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18164 (s : Reads G) : Core.Red G.1 G.2 e11184 e11197 :=
  baseFull (.red_app e11183 e11196 e11126 (h18163 s) ⟨by decide, by decide⟩)

private theorem h18173 (s : Reads G) : Core.Red G.1 G.2 e11197 e11200 :=
  baseFull (.red_beta e122 e11195 e11126 e11200 (by exact plugCorrect [e11126] rfl e11195 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18174 (s : Reads G) : Core.Red G.1 G.2 e11184 e11200 :=
  baseFull (.red_trans e11184 e11197 e11200 (h18164 s) (h18173 s) ⟨by decide, by decide⟩)

private theorem h18175 (s : Reads G) : Core.Red G.1 G.2 e11185 e11201 :=
  baseFull (.red_app e11184 e11200 e10650 (h18174 s) ⟨by decide, by decide⟩)

private theorem h18185 (s : Reads G) : Core.Red G.1 G.2 e11201 e11205 :=
  baseFull (.red_beta e11188 e11199 e10650 e11205 (by exact plugCorrect [e10650] rfl e11199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18186 (s : Reads G) : Core.Red G.1 G.2 e11185 e11205 :=
  baseFull (.red_trans e11185 e11201 e11205 (h18175 s) (h18185 s) ⟨by decide, by decide⟩)

private theorem h18187 (s : Reads G) : Core.Red G.1 G.2 e11186 e11206 :=
  baseFull (.red_app e11185 e11205 e10647 (h18186 s) ⟨by decide, by decide⟩)

private theorem h18193 (s : Reads G) : Core.Red G.1 G.2 e11206 e11208 :=
  baseFull (.red_beta e11189 e11204 e10647 e11208 (by exact plugCorrect [e10647] rfl e11204 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18194 (s : Reads G) : Core.Red G.1 G.2 e11114 e11209 :=
  baseFull (.red_app e1690 e1689 e8782 (h14161 s) ⟨by decide, by decide⟩)

private theorem h18195 (s : Reads G) : Core.Red G.1 G.2 e11126 e11210 :=
  baseFull (.red_app e11114 e11209 e10772 (h18194 s) ⟨by decide, by decide⟩)

private theorem h18198 (s : Reads G) : Core.Red G.1 G.2 e11209 e11211 :=
  baseFull (.red_beta e9 e1688 e8782 e11211 (by exact plugCorrect [e8782] rfl e1688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18199 (s : Reads G) : Core.Red G.1 G.2 e11210 e11212 :=
  baseFull (.red_app e11209 e11211 e10772 (h18198 s) ⟨by decide, by decide⟩)

private theorem h18201 (s : Reads G) : Core.Red G.1 G.2 e11212 e11213 :=
  baseFull (.red_beta e10655 e1687 e10772 e11213 (by exact plugCorrect [e10772] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18207 (s : Reads G) : Core.Red G.1 G.2 e11213 e133 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e10772 e10772 e133 (.inl rfl) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e8782,e133,e10741],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e8782,e133,e10741],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h18208 (s : Reads G) : Core.Red G.1 G.2 e11212 e133 :=
  baseFull (.red_trans e11212 e11213 e133 (h18201 s) (h18207 s) ⟨by decide, by decide⟩)

private theorem h18209 (s : Reads G) : Core.Red G.1 G.2 e11210 e133 :=
  baseFull (.red_trans e11210 e11212 e133 (h18199 s) (h18208 s) ⟨by decide, by decide⟩)

private theorem h18210 (s : Reads G) : Core.Red G.1 G.2 e11126 e133 :=
  baseFull (.red_trans e11126 e11210 e133 (h18195 s) (h18209 s) ⟨by decide, by decide⟩)

private theorem h18221 (s : Reads G) : Core.Red G.1 G.2 e11208 e11216 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e11112) (l := e10650) (r := e10647) (major := e11126) (.inr (h18210 s)) rfl rfl rfl rfl

private theorem h18230 (s : Reads G) : Core.Red G.1 G.2 e11214 e11218 :=
  baseFull (.red_beta e4642 e4677 e11112 e11218 (by exact plugCorrect [e11112] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18231 (s : Reads G) : Core.Red G.1 G.2 e11215 e11219 :=
  baseFull (.red_app e11214 e11218 e10650 (h18230 s) ⟨by decide, by decide⟩)

private theorem h18233 (s : Reads G) : Core.Red G.1 G.2 e11219 e11217 :=
  baseFull (.red_beta e11188 e11217 e10650 e11217 (by exact plugCorrect [e10650] rfl e11217 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18234 (s : Reads G) : Core.Red G.1 G.2 e11215 e11217 :=
  baseFull (.red_trans e11215 e11219 e11217 (h18231 s) (h18233 s) ⟨by decide, by decide⟩)

private theorem h18235 (s : Reads G) : Core.Red G.1 G.2 e11216 e11220 :=
  baseFull (.red_app e11215 e11217 e10647 (h18234 s) ⟨by decide, by decide⟩)

private theorem h18236 (s : Reads G) : Core.Red G.1 G.2 e11220 e10647 :=
  baseFull (.red_beta e11189 e5 e10647 e10647 (by exact plugCorrect [e10647] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18237 (s : Reads G) : Core.Red G.1 G.2 e11216 e10647 :=
  baseFull (.red_trans e11216 e11220 e10647 (h18235 s) (h18236 s) ⟨by decide, by decide⟩)

private theorem h18238 (s : Reads G) : Core.Red G.1 G.2 e11208 e10647 :=
  baseFull (.red_trans e11208 e11216 e10647 (h18221 s) (h18237 s) ⟨by decide, by decide⟩)

private theorem h18239 (s : Reads G) : Core.Red G.1 G.2 e11206 e10647 :=
  baseFull (.red_trans e11206 e11208 e10647 (h18193 s) (h18238 s) ⟨by decide, by decide⟩)

private theorem h18240 (s : Reads G) : Core.Red G.1 G.2 e11186 e10647 :=
  baseFull (.red_trans e11186 e11206 e10647 (h18187 s) (h18239 s) ⟨by decide, by decide⟩)

private theorem h18241 (s : Reads G) : Core.Red G.1 G.2 e11187 e11221 :=
  baseFull (.red_app e11186 e10647 e11130 (h18240 s) ⟨by decide, by decide⟩)

private theorem h18252 (s : Reads G) : Core.Red G.1 G.2 e11221 e11225 :=
  baseFull (.red_beta e8782 e10646 e11130 e11225 (by exact plugCorrect [e11130] rfl e10646 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18253 (s : Reads G) : Core.Red G.1 G.2 e11187 e11225 :=
  baseFull (.red_trans e11187 e11221 e11225 (h18241 s) (h18252 s) ⟨by decide, by decide⟩)

private theorem h18274 (s : Reads G) : Core.Red G.1 G.2 e11178 e11234 :=
  baseFull (.red_beta e4642 e4649 e11148 e11234 (by exact plugCorrect [e11148] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18275 (s : Reads G) : Core.Red G.1 G.2 e11179 e11235 :=
  baseFull (.red_app e11178 e11234 e11162 (h18274 s) ⟨by decide, by decide⟩)

private theorem h18284 (s : Reads G) : Core.Red G.1 G.2 e11235 e11238 :=
  baseFull (.red_beta e122 e11233 e11162 e11238 (by exact plugCorrect [e11162] rfl e11233 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18285 (s : Reads G) : Core.Red G.1 G.2 e11179 e11238 :=
  baseFull (.red_trans e11179 e11235 e11238 (h18275 s) (h18284 s) ⟨by decide, by decide⟩)

private theorem h18286 (s : Reads G) : Core.Red G.1 G.2 e11180 e11239 :=
  baseFull (.red_app e11179 e11238 e10886 (h18285 s) ⟨by decide, by decide⟩)

private theorem h18296 (s : Reads G) : Core.Red G.1 G.2 e11239 e11243 :=
  baseFull (.red_beta e11226 e11237 e10886 e11243 (by exact plugCorrect [e10886] rfl e11237 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18297 (s : Reads G) : Core.Red G.1 G.2 e11180 e11243 :=
  baseFull (.red_trans e11180 e11239 e11243 (h18286 s) (h18296 s) ⟨by decide, by decide⟩)

private theorem h18298 (s : Reads G) : Core.Red G.1 G.2 e11181 e11244 :=
  baseFull (.red_app e11180 e11243 e11098 (h18297 s) ⟨by decide, by decide⟩)

private theorem h18304 (s : Reads G) : Core.Red G.1 G.2 e11244 e11246 :=
  baseFull (.red_beta e11227 e11242 e11098 e11246 (by exact plugCorrect [e11098] rfl e11242 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18305 (s : Reads G) : Core.Red G.1 G.2 e11181 e11246 :=
  baseFull (.red_trans e11181 e11244 e11246 (h18298 s) (h18304 s) ⟨by decide, by decide⟩)

private theorem h18306 (s : Reads G) : Core.Red G.1 G.2 e11182 e11247 :=
  baseFull (.red_app e11181 e11246 e11166 (h18305 s) ⟨by decide, by decide⟩)

private theorem h18307 (s : Reads G) : Core.Red G.1 G.2 e11222 e11248 :=
  baseFull (.red_app e8783 e9635 e11130 (h14310 s) ⟨by decide, by decide⟩)

private theorem h18308 (s : Reads G) : Core.Red G.1 G.2 e11223 e11249 :=
  baseFull (.red_app e11222 e11248 e4353 (h18307 s) ⟨by decide, by decide⟩)

private theorem h18309 (s : Reads G) : Core.Red G.1 G.2 e11224 e11250 :=
  baseFull (.red_app e11223 e11249 e4352 (h18308 s) ⟨by decide, by decide⟩)

private theorem h18310 (s : Reads G) : Core.Red G.1 G.2 e11225 e11251 :=
  baseFull (.red_app e11224 e11250 e10601 (h18309 s) ⟨by decide, by decide⟩)

private theorem h18311 (s : Reads G) : Core.Red G.1 G.2 e11248 e11252 :=
  baseFull (.red_app e9635 e9648 e11130 (h14326 s) ⟨by decide, by decide⟩)

private theorem h18327 (s : Reads G) : Core.Red G.1 G.2 e11252 e11259 :=
  baseFull (.red_beta e8782 e9647 e11130 e11259 (by exact plugCorrect [e11130] rfl e9647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18328 (s : Reads G) : Core.Red G.1 G.2 e11248 e11259 :=
  baseFull (.red_trans e11248 e11252 e11259 (h18311 s) (h18327 s) ⟨by decide, by decide⟩)

private theorem h18329 (s : Reads G) : Core.Red G.1 G.2 e11249 e11260 :=
  baseFull (.red_app e11248 e11259 e4353 (h18328 s) ⟨by decide, by decide⟩)

private theorem h18336 (s : Reads G) : Core.Red G.1 G.2 e11260 e11265 :=
  baseFull (.red_beta e1 e11258 e4353 e11265 (by exact plugCorrect [e4353] rfl e11258 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18337 (s : Reads G) : Core.Red G.1 G.2 e11249 e11265 :=
  baseFull (.red_trans e11249 e11260 e11265 (h18329 s) (h18336 s) ⟨by decide, by decide⟩)

private theorem h18338 (s : Reads G) : Core.Red G.1 G.2 e11250 e11266 :=
  baseFull (.red_app e11249 e11265 e4352 (h18337 s) ⟨by decide, by decide⟩)

private theorem h18343 (s : Reads G) : Core.Red G.1 G.2 e11266 e11269 :=
  baseFull (.red_beta e1 e11264 e4352 e11269 (by exact plugCorrect [e4352] rfl e11264 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18344 (s : Reads G) : Core.Red G.1 G.2 e11250 e11269 :=
  baseFull (.red_trans e11250 e11266 e11269 (h18338 s) (h18343 s) ⟨by decide, by decide⟩)

private theorem h18345 (s : Reads G) : Core.Red G.1 G.2 e11251 e11270 :=
  baseFull (.red_app e11250 e11269 e10601 (h18344 s) ⟨by decide, by decide⟩)

private theorem h18348 (s : Reads G) : Core.Red G.1 G.2 e11270 e11271 :=
  baseFull (.red_beta e10707 e11268 e10601 e11271 (by exact plugCorrect [e10601] rfl e11268 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18349 (s : Reads G) : Core.Red G.1 G.2 e11251 e11271 :=
  baseFull (.red_trans e11251 e11270 e11271 (h18345 s) (h18348 s) ⟨by decide, by decide⟩)

private theorem h18350 (s : Reads G) : Core.Red G.1 G.2 e11261 e11272 :=
  baseFull (.red_app e10795 e10807 e11253 (h17386 s) ⟨by decide, by decide⟩)

private theorem h18351 (s : Reads G) : Core.Red G.1 G.2 e11267 e11273 :=
  baseFull (.red_app e11261 e11272 e4352 (h18350 s) ⟨by decide, by decide⟩)

private theorem h18352 (s : Reads G) : Core.Red G.1 G.2 e11271 e11274 :=
  baseFull (.red_app e11267 e11273 e10601 (h18351 s) ⟨by decide, by decide⟩)

private theorem h18353 (s : Reads G) : Core.Red G.1 G.2 e11272 e11275 :=
  baseFull (.red_app e10807 e10815 e11253 (h17398 s) ⟨by decide, by decide⟩)

private theorem h18359 (s : Reads G) : Core.Red G.1 G.2 e11275 e11277 :=
  baseFull (.red_beta e9677 e10814 e11253 e11277 (by exact plugCorrect [e11253] rfl e10814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18360 (s : Reads G) : Core.Red G.1 G.2 e11272 e11277 :=
  baseFull (.red_trans e11272 e11275 e11277 (h18353 s) (h18359 s) ⟨by decide, by decide⟩)

private theorem h18361 (s : Reads G) : Core.Red G.1 G.2 e11273 e11278 :=
  baseFull (.red_app e11272 e11277 e4352 (h18360 s) ⟨by decide, by decide⟩)

private theorem h18362 (s : Reads G) : Core.Red G.1 G.2 e11274 e11279 :=
  baseFull (.red_app e11273 e11278 e10601 (h18361 s) ⟨by decide, by decide⟩)

private theorem h18363 (s : Reads G) : Core.Red G.1 G.2 e11276 e11280 :=
  baseFull (.red_app e10812 e10821 e11253 (h17407 s) ⟨by decide, by decide⟩)

private theorem h18364 (s : Reads G) : Core.Red G.1 G.2 e11280 e11281 :=
  baseFull (.red_app e10821 e10825 e11253 (h17414 s) ⟨by decide, by decide⟩)

private theorem h18389 (s : Reads G) : Core.Red G.1 G.2 e11281 e11294 :=
  baseFull (.red_beta e9677 e10824 e11253 e11294 (by exact plugCorrect [e11253] rfl e10824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18400 (s : Reads G) : Core.Red G.1 G.2 e11294 e11297 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e9802) (z := e11285) (s := e11292) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h18401 (s : Reads G) : Core.Red G.1 G.2 e11295 e11298 :=
  baseFull (.red_app e10050 e10065 e11285 (h15471 s) ⟨by decide, by decide⟩)

private theorem h18416 (s : Reads G) : Core.Red G.1 G.2 e11298 e11303 :=
  baseFull (.red_beta e10054 e10064 e11285 e11303 (by exact plugCorrect [e11285] rfl e10064 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18417 (s : Reads G) : Core.Red G.1 G.2 e11295 e11303 :=
  baseFull (.red_trans e11295 e11298 e11303 (h18401 s) (h18416 s) ⟨by decide, by decide⟩)

private theorem h18418 (s : Reads G) : Core.Red G.1 G.2 e11296 e11304 :=
  baseFull (.red_app e11295 e11303 e11292 (h18417 s) ⟨by decide, by decide⟩)

private theorem h18429 (s : Reads G) : Core.Red G.1 G.2 e11304 e11308 :=
  baseFull (.red_beta e10058 e11302 e11292 e11308 (by exact plugCorrect [e11292] rfl e11302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18430 (s : Reads G) : Core.Red G.1 G.2 e11296 e11308 :=
  baseFull (.red_trans e11296 e11304 e11308 (h18418 s) (h18429 s) ⟨by decide, by decide⟩)

private theorem h18431 (s : Reads G) : Core.Red G.1 G.2 e11297 e11309 :=
  baseFull (.red_app e11296 e11308 e4352 (h18430 s) ⟨by decide, by decide⟩)

private theorem h18437 (s : Reads G) : Core.Red G.1 G.2 e11309 e11312 :=
  baseFull (.red_beta e1 e11307 e4352 e11312 (by exact plugCorrect [e4352] rfl e11307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18444 (s : Reads G) : Core.Red G.1 G.2 e11310 e11317 :=
  baseFull (.red_beta e1 e11291 e4352 e11317 (by exact plugCorrect [e4352] rfl e11291 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18445 (s : Reads G) : Core.Red G.1 G.2 e11312 e11318 :=
  baseFull (.red_app e11310 e11317 e11311 (h18444 s) ⟨by decide, by decide⟩)

private theorem h18453 (s : Reads G) : Core.Red G.1 G.2 e11318 e11321 :=
  baseFull (.red_beta e10429 e11316 e11311 e11321 (by exact plugCorrect [e11311] rfl e11316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18454 (s : Reads G) : Core.Red G.1 G.2 e11312 e11321 :=
  baseFull (.red_trans e11312 e11318 e11321 (h18445 s) (h18453 s) ⟨by decide, by decide⟩)

private theorem h18455 (s : Reads G) : Core.Red G.1 G.2 e11309 e11321 :=
  baseFull (.red_trans e11309 e11312 e11321 (h18437 s) (h18454 s) ⟨by decide, by decide⟩)

private theorem h18456 (s : Reads G) : Core.Red G.1 G.2 e11297 e11321 :=
  baseFull (.red_trans e11297 e11309 e11321 (h18431 s) (h18455 s) ⟨by decide, by decide⟩)

private theorem h18457 (s : Reads G) : Core.Red G.1 G.2 e11294 e11321 :=
  baseFull (.red_trans e11294 e11297 e11321 (h18400 s) (h18456 s) ⟨by decide, by decide⟩)

private theorem h18458 (s : Reads G) : Core.Red G.1 G.2 e11281 e11321 :=
  baseFull (.red_trans e11281 e11294 e11321 (h18389 s) (h18457 s) ⟨by decide, by decide⟩)

private theorem h18459 (s : Reads G) : Core.Red G.1 G.2 e11280 e11321 :=
  baseFull (.red_trans e11280 e11281 e11321 (h18364 s) (h18458 s) ⟨by decide, by decide⟩)

private theorem h18460 (s : Reads G) : Core.Red G.1 G.2 e11276 e11321 :=
  baseFull (.red_trans e11276 e11280 e11321 (h18363 s) (h18459 s) ⟨by decide, by decide⟩)

private theorem h18465 (s : Reads G) : Core.Red G.1 G.2 e11277 e11319 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e11276 e11321 e11319 (.inr (h18460 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e10519,e10429,e11319,e11311],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e10519,e10429,e11319,e11311],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h18466 (s : Reads G) : Core.Red G.1 G.2 e11278 e11322 :=
  baseFull (.red_app e11277 e11319 e4352 (h18465 s) ⟨by decide, by decide⟩)

private theorem h18467 (s : Reads G) : Core.Red G.1 G.2 e11279 e11323 :=
  baseFull (.red_app e11278 e11322 e10601 (h18466 s) ⟨by decide, by decide⟩)

private theorem h18468 (s : Reads G) : Core.Red G.1 G.2 e11253 e11324 :=
  baseFull (.red_app e9640 e10098 e11130 (h15561 s) ⟨by decide, by decide⟩)

private theorem h18469 (s : Reads G) : Core.Red G.1 G.2 e11313 e11325 :=
  baseFull (.red_app e11253 e11324 e4353 (h18468 s) ⟨by decide, by decide⟩)

private theorem h18470 (s : Reads G) : Core.Red G.1 G.2 e11319 e11326 :=
  baseFull (.red_app e11313 e11325 e11311 (h18469 s) ⟨by decide, by decide⟩)

private theorem h18471 (s : Reads G) : Core.Red G.1 G.2 e11322 e11327 :=
  baseFull (.red_app e11319 e11326 e4352 (h18470 s) ⟨by decide, by decide⟩)

private theorem h18472 (s : Reads G) : Core.Red G.1 G.2 e11323 e11328 :=
  baseFull (.red_app e11322 e11327 e10601 (h18471 s) ⟨by decide, by decide⟩)

private theorem h18473 (s : Reads G) : Core.Red G.1 G.2 e11324 e11329 :=
  baseFull (.red_app e10098 e10129 e11130 (h15615 s) ⟨by decide, by decide⟩)

private theorem h18506 (s : Reads G) : Core.Red G.1 G.2 e11329 e11345 :=
  baseFull (.red_beta e8782 e10128 e11130 e11345 (by exact plugCorrect [e11130] rfl e10128 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18507 (s : Reads G) : Core.Red G.1 G.2 e11324 e11345 :=
  baseFull (.red_trans e11324 e11329 e11345 (h18473 s) (h18506 s) ⟨by decide, by decide⟩)

private theorem h18508 (s : Reads G) : Core.Red G.1 G.2 e11325 e11346 :=
  baseFull (.red_app e11324 e11345 e4353 (h18507 s) ⟨by decide, by decide⟩)

private theorem h18515 (s : Reads G) : Core.Red G.1 G.2 e11346 e11351 :=
  baseFull (.red_beta e1 e11344 e4353 e11351 (by exact plugCorrect [e4353] rfl e11344 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18516 (s : Reads G) : Core.Red G.1 G.2 e11325 e11351 :=
  baseFull (.red_trans e11325 e11346 e11351 (h18508 s) (h18515 s) ⟨by decide, by decide⟩)

private theorem h18517 (s : Reads G) : Core.Red G.1 G.2 e11326 e11352 :=
  baseFull (.red_app e11325 e11351 e11311 (h18516 s) ⟨by decide, by decide⟩)

private theorem h18525 (s : Reads G) : Core.Red G.1 G.2 e11352 e11355 :=
  baseFull (.red_beta e10527 e11350 e11311 e11355 (by exact plugCorrect [e11311] rfl e11350 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18526 (s : Reads G) : Core.Red G.1 G.2 e11326 e11355 :=
  baseFull (.red_trans e11326 e11352 e11355 (h18517 s) (h18525 s) ⟨by decide, by decide⟩)

private theorem h18527 (s : Reads G) : Core.Red G.1 G.2 e11327 e11356 :=
  baseFull (.red_app e11326 e11355 e4352 (h18526 s) ⟨by decide, by decide⟩)

private theorem h18543 (s : Reads G) : Core.Red G.1 G.2 e11356 e11369 :=
  baseFull (.red_beta e1 e11354 e4352 e11369 (by exact plugCorrect [e4352] rfl e11354 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18544 (s : Reads G) : Core.Red G.1 G.2 e11327 e11369 :=
  baseFull (.red_trans e11327 e11356 e11369 (h18527 s) (h18543 s) ⟨by decide, by decide⟩)

private theorem h18545 (s : Reads G) : Core.Red G.1 G.2 e11328 e11370 :=
  baseFull (.red_app e11327 e11369 e10601 (h18544 s) ⟨by decide, by decide⟩)

private theorem h18550 (s : Reads G) : Core.Red G.1 G.2 e11370 e11372 :=
  baseFull (.red_beta e10707 e11368 e10601 e11372 (by exact plugCorrect [e10601] rfl e11368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18551 (s : Reads G) : Core.Red G.1 G.2 e11328 e11372 :=
  baseFull (.red_trans e11328 e11370 e11372 (h18545 s) (h18550 s) ⟨by decide, by decide⟩)

private theorem h18552 (s : Reads G) : Core.Red G.1 G.2 e11371 e11373 :=
  baseFull (.red_app e10895 e10901 e11366 (h17557 s) ⟨by decide, by decide⟩)

private theorem h18553 (s : Reads G) : Core.Red G.1 G.2 e11372 e11374 :=
  baseFull (.red_app e11371 e11373 e11311 (h18552 s) ⟨by decide, by decide⟩)

private theorem h18554 (s : Reads G) : Core.Red G.1 G.2 e11373 e11375 :=
  baseFull (.red_app e10901 e10996 e11366 (h17735 s) ⟨by decide, by decide⟩)

private theorem h18569 (s : Reads G) : Core.Red G.1 G.2 e11375 e11381 :=
  baseFull (.red_beta e10969 e10995 e11366 e11381 (by exact plugCorrect [e11366] rfl e10995 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18570 (s : Reads G) : Core.Red G.1 G.2 e11373 e11381 :=
  baseFull (.red_trans e11373 e11375 e11381 (h18554 s) (h18569 s) ⟨by decide, by decide⟩)

private theorem h18571 (s : Reads G) : Core.Red G.1 G.2 e11374 e11382 :=
  baseFull (.red_app e11373 e11381 e11311 (h18570 s) ⟨by decide, by decide⟩)

private theorem h18572 (s : Reads G) : Core.Red G.1 G.2 e11380 e11383 :=
  baseFull (.red_app e10989 e11007 e11379 (h17756 s) ⟨by decide, by decide⟩)

private theorem h18573 (s : Reads G) : Core.Red G.1 G.2 e11381 e11384 :=
  baseFull (.red_app e11380 e11383 e10601 (h18572 s) ⟨by decide, by decide⟩)

private theorem h18574 (s : Reads G) : Core.Red G.1 G.2 e11382 e11385 :=
  baseFull (.red_app e11381 e11384 e11311 (h18573 s) ⟨by decide, by decide⟩)

private theorem h18575 (s : Reads G) : Core.Red G.1 G.2 e11383 e11386 :=
  baseFull (.red_app e11007 e11032 e11379 (h17809 s) ⟨by decide, by decide⟩)

private theorem h18588 (s : Reads G) : Core.Red G.1 G.2 e11386 e11391 :=
  baseFull (.red_beta e11013 e11031 e11379 e11391 (by exact plugCorrect [e11379] rfl e11031 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18597 (s : Reads G) : Core.Red G.1 G.2 e11391 e11393 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e10973) (z := e10980) (s := e11389) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h18598 (s : Reads G) : Core.Red G.1 G.2 e11392 e11394 :=
  baseFull (.red_app e11040 e11058 e11389 (h17873 s) ⟨by decide, by decide⟩)

private theorem h18609 (s : Reads G) : Core.Red G.1 G.2 e11394 e11398 :=
  baseFull (.red_beta e11045 e11057 e11389 e11398 (by exact plugCorrect [e11389] rfl e11057 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18610 (s : Reads G) : Core.Red G.1 G.2 e11392 e11398 :=
  baseFull (.red_trans e11392 e11394 e11398 (h18598 s) (h18609 s) ⟨by decide, by decide⟩)

private theorem h18611 (s : Reads G) : Core.Red G.1 G.2 e11393 e11399 :=
  baseFull (.red_app e11392 e11398 e4352 (h18610 s) ⟨by decide, by decide⟩)

private theorem h18617 (s : Reads G) : Core.Red G.1 G.2 e11399 e11402 :=
  baseFull (.red_beta e1 e11397 e4352 e11402 (by exact plugCorrect [e4352] rfl e11397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18621 (s : Reads G) : Core.Red G.1 G.2 e11400 e11404 :=
  baseFull (.red_beta e1 e11388 e4352 e11404 (by exact plugCorrect [e4352] rfl e11388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18622 (s : Reads G) : Core.Red G.1 G.2 e11402 e11405 :=
  baseFull (.red_app e11400 e11404 e11401 (h18621 s) ⟨by decide, by decide⟩)

private theorem h18624 (s : Reads G) : Core.Red G.1 G.2 e11405 e11403 :=
  baseFull (.red_beta e11068 e11403 e11401 e11403 (by exact plugCorrect [e11401] rfl e11403 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18629 (s : Reads G) : Core.Red G.1 G.2 e11403 e11408 :=
  baseFull (.red_beta e1 e11378 e4352 e11408 (by exact plugCorrect [e4352] rfl e11378 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18630 (s : Reads G) : Core.Red G.1 G.2 e11405 e11408 :=
  baseFull (.red_trans e11405 e11403 e11408 (h18624 s) (h18629 s) ⟨by decide, by decide⟩)

private theorem h18631 (s : Reads G) : Core.Red G.1 G.2 e11402 e11408 :=
  baseFull (.red_trans e11402 e11405 e11408 (h18622 s) (h18630 s) ⟨by decide, by decide⟩)

private theorem h18632 (s : Reads G) : Core.Red G.1 G.2 e11399 e11408 :=
  baseFull (.red_trans e11399 e11402 e11408 (h18617 s) (h18631 s) ⟨by decide, by decide⟩)

private theorem h18633 (s : Reads G) : Core.Red G.1 G.2 e11393 e11408 :=
  baseFull (.red_trans e11393 e11399 e11408 (h18611 s) (h18632 s) ⟨by decide, by decide⟩)

private theorem h18634 (s : Reads G) : Core.Red G.1 G.2 e11391 e11408 :=
  baseFull (.red_trans e11391 e11393 e11408 (h18597 s) (h18633 s) ⟨by decide, by decide⟩)

private theorem h18635 (s : Reads G) : Core.Red G.1 G.2 e11386 e11408 :=
  baseFull (.red_trans e11386 e11391 e11408 (h18588 s) (h18634 s) ⟨by decide, by decide⟩)

private theorem h18636 (s : Reads G) : Core.Red G.1 G.2 e11383 e11408 :=
  baseFull (.red_trans e11383 e11386 e11408 (h18575 s) (h18635 s) ⟨by decide, by decide⟩)

private theorem h18637 (s : Reads G) : Core.Red G.1 G.2 e11384 e11409 :=
  baseFull (.red_app e11383 e11408 e10601 (h18636 s) ⟨by decide, by decide⟩)

private theorem h18640 (s : Reads G) : Core.Red G.1 G.2 e11409 e11410 :=
  baseFull (.red_beta e10707 e11407 e10601 e11410 (by exact plugCorrect [e10601] rfl e11407 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18651 (s : Reads G) : Core.Red G.1 G.2 e11406 e11419 :=
  baseFull (.red_beta e1 e11365 e4352 e11419 (by exact plugCorrect [e4352] rfl e11365 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18652 (s : Reads G) : Core.Red G.1 G.2 e11410 e11420 :=
  baseFull (.red_app e11406 e11419 e10601 (h18651 s) ⟨by decide, by decide⟩)

private theorem h18660 (s : Reads G) : Core.Red G.1 G.2 e11420 e11426 :=
  baseFull (.red_beta e10707 e11418 e10601 e11426 (by exact plugCorrect [e10601] rfl e11418 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18661 (s : Reads G) : Core.Red G.1 G.2 e11410 e11426 :=
  baseFull (.red_trans e11410 e11420 e11426 (h18652 s) (h18660 s) ⟨by decide, by decide⟩)

private theorem h18662 (s : Reads G) : Core.Red G.1 G.2 e11409 e11426 :=
  baseFull (.red_trans e11409 e11410 e11426 (h18640 s) (h18661 s) ⟨by decide, by decide⟩)

private theorem h18663 (s : Reads G) : Core.Red G.1 G.2 e11384 e11426 :=
  baseFull (.red_trans e11384 e11409 e11426 (h18637 s) (h18662 s) ⟨by decide, by decide⟩)

private theorem h18664 (s : Reads G) : Core.Red G.1 G.2 e11385 e11427 :=
  baseFull (.red_app e11384 e11426 e11311 (h18663 s) ⟨by decide, by decide⟩)

private theorem h18677 (s : Reads G) : Core.Red G.1 G.2 e11427 e11433 :=
  baseFull (.red_beta e10527 e11425 e11311 e11433 (by exact plugCorrect [e11311] rfl e11425 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18678 (s : Reads G) : Core.Red G.1 G.2 e11385 e11433 :=
  baseFull (.red_trans e11385 e11427 e11433 (h18664 s) (h18677 s) ⟨by decide, by decide⟩)

private theorem h18679 (s : Reads G) : Core.Red G.1 G.2 e11432 e11434 :=
  baseFull (.red_app e10872 e11102 e11431 (h17973 s) ⟨by decide, by decide⟩)

private theorem h18680 (s : Reads G) : Core.Red G.1 G.2 e11433 e11435 :=
  baseFull (.red_app e11432 e11434 e10886 (h18679 s) ⟨by decide, by decide⟩)

private theorem h18681 (s : Reads G) : Core.Red G.1 G.2 e11434 e11436 :=
  baseFull (.red_app e11102 e11169 e11431 (h18110 s) ⟨by decide, by decide⟩)

private theorem h18690 (s : Reads G) : Core.Red G.1 G.2 e11436 e11439 :=
  baseFull (.red_beta e11144 e11168 e11431 e11439 (by exact plugCorrect [e11431] rfl e11168 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18691 (s : Reads G) : Core.Red G.1 G.2 e11434 e11439 :=
  baseFull (.red_trans e11434 e11436 e11439 (h18681 s) (h18690 s) ⟨by decide, by decide⟩)

private theorem h18692 (s : Reads G) : Core.Red G.1 G.2 e11435 e11440 :=
  baseFull (.red_app e11434 e11439 e10886 (h18691 s) ⟨by decide, by decide⟩)

private theorem h18696 (s : Reads G) : Core.Red G.1 G.2 e11440 e11442 :=
  baseFull (.red_beta e11145 e11438 e10886 e11442 (by exact plugCorrect [e10886] rfl e11438 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18697 (s : Reads G) : Core.Red G.1 G.2 e11435 e11442 :=
  baseFull (.red_trans e11435 e11440 e11442 (h18692 s) (h18696 s) ⟨by decide, by decide⟩)

private theorem h18698 (s : Reads G) : Core.Red G.1 G.2 e11441 e11443 :=
  baseFull (.red_app e11175 e11180 e11431 (h18135 s) ⟨by decide, by decide⟩)

private theorem h18699 (s : Reads G) : Core.Red G.1 G.2 e11442 e11444 :=
  baseFull (.red_app e11441 e11443 e11166 (h18698 s) ⟨by decide, by decide⟩)

private theorem h18700 (s : Reads G) : Core.Red G.1 G.2 e11443 e11445 :=
  baseFull (.red_app e11180 e11243 e11431 (h18297 s) ⟨by decide, by decide⟩)

private theorem h18706 (s : Reads G) : Core.Red G.1 G.2 e11445 e11447 :=
  baseFull (.red_beta e11227 e11242 e11431 e11447 (by exact plugCorrect [e11431] rfl e11242 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18707 (s : Reads G) : Core.Red G.1 G.2 e11443 e11447 :=
  baseFull (.red_trans e11443 e11445 e11447 (h18700 s) (h18706 s) ⟨by decide, by decide⟩)

private theorem h18708 (s : Reads G) : Core.Red G.1 G.2 e11444 e11448 :=
  baseFull (.red_app e11443 e11447 e11166 (h18707 s) ⟨by decide, by decide⟩)

private theorem h18722 (s : Reads G) : Core.Red G.1 G.2 e11282 e11456 :=
  baseFull (.red_app e11253 e11324 e612 (h18468 s) ⟨by decide, by decide⟩)

private theorem h18723 (s : Reads G) : Core.Red G.1 G.2 e11283 e11457 :=
  baseFull (.red_app e11282 e11456 e7836 (h18722 s) ⟨by decide, by decide⟩)

private theorem h18724 (s : Reads G) : Core.Red G.1 G.2 e9827 e11458 :=
  baseFull (.red_app e9650 e10099 e612 (h15562 s) ⟨by decide, by decide⟩)

private theorem h18725 (s : Reads G) : Core.Red G.1 G.2 e9828 e11459 :=
  baseFull (.red_app e9827 e11458 e7836 (h18724 s) ⟨by decide, by decide⟩)

private theorem h18726 (s : Reads G) : Core.Red G.1 G.2 e11458 e11460 :=
  baseFull (.red_app e10099 e10146 e612 (h15649 s) ⟨by decide, by decide⟩)

private theorem h18737 (s : Reads G) : Core.Red G.1 G.2 e11460 e11467 :=
  baseFull (.red_beta e1 e10145 e612 e11467 (by exact plugCorrect [e612] rfl e10145 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18738 (s : Reads G) : Core.Red G.1 G.2 e11458 e11467 :=
  baseFull (.red_trans e11458 e11460 e11467 (h18726 s) (h18737 s) ⟨by decide, by decide⟩)

private theorem h18739 (s : Reads G) : Core.Red G.1 G.2 e11459 e11468 :=
  baseFull (.red_app e11458 e11467 e7836 (h18738 s) ⟨by decide, by decide⟩)

private theorem h18746 (s : Reads G) : Core.Red G.1 G.2 e11468 e11471 :=
  baseFull (.red_beta e10451 e11466 e7836 e11471 (by exact plugCorrect [e7836] rfl e11466 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18747 (s : Reads G) : Core.Red G.1 G.2 e11459 e11471 :=
  baseFull (.red_trans e11459 e11468 e11471 (h18739 s) (h18746 s) ⟨by decide, by decide⟩)

private theorem h18748 (s : Reads G) : Core.Red G.1 G.2 e11456 e11472 :=
  baseFull (.red_app e11324 e11345 e612 (h18507 s) ⟨by decide, by decide⟩)

private theorem h18755 (s : Reads G) : Core.Red G.1 G.2 e11472 e11477 :=
  baseFull (.red_beta e1 e11344 e612 e11477 (by exact plugCorrect [e612] rfl e11344 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18756 (s : Reads G) : Core.Red G.1 G.2 e11456 e11477 :=
  baseFull (.red_trans e11456 e11472 e11477 (h18748 s) (h18755 s) ⟨by decide, by decide⟩)

private theorem h18757 (s : Reads G) : Core.Red G.1 G.2 e11457 e11478 :=
  baseFull (.red_app e11456 e11477 e7836 (h18756 s) ⟨by decide, by decide⟩)

private theorem h18762 (s : Reads G) : Core.Red G.1 G.2 e11478 e11481 :=
  baseFull (.red_beta e10451 e11476 e7836 e11481 (by exact plugCorrect [e7836] rfl e11476 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18763 (s : Reads G) : Core.Red G.1 G.2 e11457 e11481 :=
  baseFull (.red_trans e11457 e11478 e11481 (h18757 s) (h18762 s) ⟨by decide, by decide⟩)

private theorem h18798 (s : Reads G) : Core.Red G.1 G.2 e11482 e11506 :=
  baseFull (.red_app e10165 e10205 e612 (h15772 s) ⟨by decide, by decide⟩)

private theorem h18799 (s : Reads G) : Core.Red G.1 G.2 e11501 e11507 :=
  baseFull (.red_app e11482 e11506 e11500 (h18798 s) ⟨by decide, by decide⟩)

private theorem h18800 (s : Reads G) : Core.Red G.1 G.2 e11502 e11508 :=
  baseFull (.red_app e11501 e11507 e11493 (h18799 s) ⟨by decide, by decide⟩)

private theorem h18801 (s : Reads G) : Core.Red G.1 G.2 e11503 e11509 :=
  baseFull (.red_app e11502 e11508 e7836 (h18800 s) ⟨by decide, by decide⟩)

private theorem h18802 (s : Reads G) : Core.Red G.1 G.2 e11504 e11510 :=
  baseFull (.red_app e11501 e11507 e10180 (h18799 s) ⟨by decide, by decide⟩)

private theorem h18803 (s : Reads G) : Core.Red G.1 G.2 e11505 e11511 :=
  baseFull (.red_app e11504 e11510 e7836 (h18802 s) ⟨by decide, by decide⟩)

private theorem h18804 (s : Reads G) : Core.Red G.1 G.2 e11506 e11512 :=
  baseFull (.red_app e10205 e10296 e612 (h15955 s) ⟨by decide, by decide⟩)

private theorem h18817 (s : Reads G) : Core.Red G.1 G.2 e11512 e11518 :=
  baseFull (.red_beta e1 e10295 e612 e11518 (by exact plugCorrect [e612] rfl e10295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18818 (s : Reads G) : Core.Red G.1 G.2 e11506 e11518 :=
  baseFull (.red_trans e11506 e11512 e11518 (h18804 s) (h18817 s) ⟨by decide, by decide⟩)

private theorem h18819 (s : Reads G) : Core.Red G.1 G.2 e11507 e11519 :=
  baseFull (.red_app e11506 e11518 e11500 (h18818 s) ⟨by decide, by decide⟩)

private theorem h18825 (s : Reads G) : Core.Red G.1 G.2 e11519 e11521 :=
  baseFull (.red_beta e10218 e11517 e11500 e11521 (by exact plugCorrect [e11500] rfl e11517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18826 (s : Reads G) : Core.Red G.1 G.2 e11507 e11521 :=
  baseFull (.red_trans e11507 e11519 e11521 (h18819 s) (h18825 s) ⟨by decide, by decide⟩)

private theorem h18827 (s : Reads G) : Core.Red G.1 G.2 e11510 e11522 :=
  baseFull (.red_app e11507 e11521 e10180 (h18826 s) ⟨by decide, by decide⟩)

private theorem h18832 (s : Reads G) : Core.Red G.1 G.2 e11522 e11524 :=
  baseFull (.red_beta e10279 e11520 e10180 e11524 (by exact plugCorrect [e10180] rfl e11520 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18833 (s : Reads G) : Core.Red G.1 G.2 e11510 e11524 :=
  baseFull (.red_trans e11510 e11522 e11524 (h18827 s) (h18832 s) ⟨by decide, by decide⟩)

private theorem h18834 (s : Reads G) : Core.Red G.1 G.2 e11511 e11525 :=
  baseFull (.red_app e11510 e11524 e7836 (h18833 s) ⟨by decide, by decide⟩)

private theorem h18835 (s : Reads G) : Core.Red G.1 G.2 e11508 e11526 :=
  baseFull (.red_app e11507 e11521 e11493 (h18826 s) ⟨by decide, by decide⟩)

private theorem h18850 (s : Reads G) : Core.Red G.1 G.2 e11526 e11532 :=
  baseFull (.red_beta e10279 e11520 e11493 e11532 (by exact plugCorrect [e11493] rfl e11520 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18851 (s : Reads G) : Core.Red G.1 G.2 e11508 e11532 :=
  baseFull (.red_trans e11508 e11526 e11532 (h18835 s) (h18850 s) ⟨by decide, by decide⟩)

private theorem h18852 (s : Reads G) : Core.Red G.1 G.2 e11509 e11533 :=
  baseFull (.red_app e11508 e11532 e7836 (h18851 s) ⟨by decide, by decide⟩)

private theorem h18853 (s : Reads G) : Core.Red G.1 G.2 e11513 e11534 :=
  baseFull (.red_app e10284 e10315 e612 (h15997 s) ⟨by decide, by decide⟩)

private theorem h18854 (s : Reads G) : Core.Red G.1 G.2 e11514 e11535 :=
  baseFull (.red_app e11513 e11534 e10290 (h18853 s) ⟨by decide, by decide⟩)

private theorem h18855 (s : Reads G) : Core.Red G.1 G.2 e11531 e11536 :=
  baseFull (.red_app e11514 e11535 e11530 (h18854 s) ⟨by decide, by decide⟩)

private theorem h18856 (s : Reads G) : Core.Red G.1 G.2 e11532 e11537 :=
  baseFull (.red_app e11531 e11536 e11500 (h18855 s) ⟨by decide, by decide⟩)

private theorem h18857 (s : Reads G) : Core.Red G.1 G.2 e11533 e11538 :=
  baseFull (.red_app e11532 e11537 e7836 (h18856 s) ⟨by decide, by decide⟩)

private theorem h18858 (s : Reads G) : Core.Red G.1 G.2 e11523 e11539 :=
  baseFull (.red_app e11514 e11535 e10311 (h18854 s) ⟨by decide, by decide⟩)

private theorem h18859 (s : Reads G) : Core.Red G.1 G.2 e11524 e11540 :=
  baseFull (.red_app e11523 e11539 e11500 (h18858 s) ⟨by decide, by decide⟩)

private theorem h18860 (s : Reads G) : Core.Red G.1 G.2 e11525 e11541 :=
  baseFull (.red_app e11524 e11540 e7836 (h18859 s) ⟨by decide, by decide⟩)

private theorem h18861 (s : Reads G) : Core.Red G.1 G.2 e11534 e11542 :=
  baseFull (.red_app e10315 e10333 e612 (h16030 s) ⟨by decide, by decide⟩)

private theorem h18868 (s : Reads G) : Core.Red G.1 G.2 e11542 e11545 :=
  baseFull (.red_beta e1 e10332 e612 e11545 (by exact plugCorrect [e612] rfl e10332 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18869 (s : Reads G) : Core.Red G.1 G.2 e11534 e11545 :=
  baseFull (.red_trans e11534 e11542 e11545 (h18861 s) (h18868 s) ⟨by decide, by decide⟩)

private theorem h18870 (s : Reads G) : Core.Red G.1 G.2 e11535 e11546 :=
  baseFull (.red_app e11534 e11545 e10290 (h18869 s) ⟨by decide, by decide⟩)

private theorem h18874 (s : Reads G) : Core.Red G.1 G.2 e11546 e11548 :=
  baseFull (.red_beta e10321 e11544 e10290 e11548 (by exact plugCorrect [e10290] rfl e11544 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18875 (s : Reads G) : Core.Red G.1 G.2 e11535 e11548 :=
  baseFull (.red_trans e11535 e11546 e11548 (h18870 s) (h18874 s) ⟨by decide, by decide⟩)

private theorem h18876 (s : Reads G) : Core.Red G.1 G.2 e11539 e11549 :=
  baseFull (.red_app e11535 e11548 e10311 (h18875 s) ⟨by decide, by decide⟩)

private theorem h18879 (s : Reads G) : Core.Red G.1 G.2 e11549 e11550 :=
  baseFull (.red_beta e10323 e11547 e10311 e11550 (by exact plugCorrect [e10311] rfl e11547 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18886 (s : Reads G) : Core.Red G.1 G.2 e11550 e11553 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e10283) (z := e10290) (s := e10346) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h18890 (s : Reads G) : Core.Red G.1 G.2 e11551 e11555 :=
  baseFull (.red_beta e2359 e8138 e10283 e11555 (by exact plugCorrect [e10283] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18891 (s : Reads G) : Core.Red G.1 G.2 e11552 e11556 :=
  baseFull (.red_app e11551 e11555 e10290 (h18890 s) ⟨by decide, by decide⟩)

private theorem h18893 (s : Reads G) : Core.Red G.1 G.2 e11556 e11557 :=
  baseFull (.red_beta e10321 e11554 e10290 e11557 (by exact plugCorrect [e10290] rfl e11554 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18894 (s : Reads G) : Core.Red G.1 G.2 e11552 e11557 :=
  baseFull (.red_trans e11552 e11556 e11557 (h18891 s) (h18893 s) ⟨by decide, by decide⟩)

private theorem h18895 (s : Reads G) : Core.Red G.1 G.2 e11553 e11558 :=
  baseFull (.red_app e11552 e11557 e10346 (h18894 s) ⟨by decide, by decide⟩)

private theorem h18897 (s : Reads G) : Core.Red G.1 G.2 e11558 e10290 :=
  baseFull (.red_beta e10355 e10290 e10346 e10290 (by exact plugCorrect [e10346] rfl e10290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18898 (s : Reads G) : Core.Red G.1 G.2 e11553 e10290 :=
  baseFull (.red_trans e11553 e11558 e10290 (h18895 s) (h18897 s) ⟨by decide, by decide⟩)

private theorem h18899 (s : Reads G) : Core.Red G.1 G.2 e11550 e10290 :=
  baseFull (.red_trans e11550 e11553 e10290 (h18886 s) (h18898 s) ⟨by decide, by decide⟩)

private theorem h18900 (s : Reads G) : Core.Red G.1 G.2 e11549 e10290 :=
  baseFull (.red_trans e11549 e11550 e10290 (h18879 s) (h18899 s) ⟨by decide, by decide⟩)

private theorem h18901 (s : Reads G) : Core.Red G.1 G.2 e11539 e10290 :=
  baseFull (.red_trans e11539 e11549 e10290 (h18876 s) (h18900 s) ⟨by decide, by decide⟩)

private theorem h18902 (s : Reads G) : Core.Red G.1 G.2 e11540 e11559 :=
  baseFull (.red_app e11539 e10290 e11500 (h18901 s) ⟨by decide, by decide⟩)

private theorem h18962 (s : Reads G) : Core.Red G.1 G.2 e11559 e11591 :=
  baseFull (.red_beta e10218 e10289 e11500 e11591 (by exact plugCorrect [e11500] rfl e10289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18963 (s : Reads G) : Core.Red G.1 G.2 e11540 e11591 :=
  baseFull (.red_trans e11540 e11559 e11591 (h18902 s) (h18962 s) ⟨by decide, by decide⟩)

private theorem h18964 (s : Reads G) : Core.Red G.1 G.2 e11541 e11592 :=
  baseFull (.red_app e11540 e11591 e7836 (h18963 s) ⟨by decide, by decide⟩)

private theorem h18965 (s : Reads G) : Core.Red G.1 G.2 e11536 e11593 :=
  baseFull (.red_app e11535 e11548 e11530 (h18875 s) ⟨by decide, by decide⟩)

private theorem h18978 (s : Reads G) : Core.Red G.1 G.2 e11593 e11598 :=
  baseFull (.red_beta e10323 e11547 e11530 e11598 (by exact plugCorrect [e11530] rfl e11547 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18985 (s : Reads G) : Core.Red G.1 G.2 e11598 e11599 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e10283) (z := e10290) (s := e11596) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h18986 (s : Reads G) : Core.Red G.1 G.2 e11599 e11600 :=
  baseFull (.red_app e11552 e11557 e11596 (h18894 s) ⟨by decide, by decide⟩)

private theorem h18988 (s : Reads G) : Core.Red G.1 G.2 e11600 e10290 :=
  baseFull (.red_beta e10355 e10290 e11596 e10290 (by exact plugCorrect [e11596] rfl e10290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18989 (s : Reads G) : Core.Red G.1 G.2 e11599 e10290 :=
  baseFull (.red_trans e11599 e11600 e10290 (h18986 s) (h18988 s) ⟨by decide, by decide⟩)

private theorem h18990 (s : Reads G) : Core.Red G.1 G.2 e11598 e10290 :=
  baseFull (.red_trans e11598 e11599 e10290 (h18985 s) (h18989 s) ⟨by decide, by decide⟩)

private theorem h18991 (s : Reads G) : Core.Red G.1 G.2 e11593 e10290 :=
  baseFull (.red_trans e11593 e11598 e10290 (h18978 s) (h18990 s) ⟨by decide, by decide⟩)

private theorem h18992 (s : Reads G) : Core.Red G.1 G.2 e11536 e10290 :=
  baseFull (.red_trans e11536 e11593 e10290 (h18965 s) (h18991 s) ⟨by decide, by decide⟩)

private theorem h18993 (s : Reads G) : Core.Red G.1 G.2 e11537 e11559 :=
  baseFull (.red_app e11536 e10290 e11500 (h18992 s) ⟨by decide, by decide⟩)

private theorem h18994 (s : Reads G) : Core.Red G.1 G.2 e11537 e11591 :=
  baseFull (.red_trans e11537 e11559 e11591 (h18993 s) (h18962 s) ⟨by decide, by decide⟩)

private theorem h18995 (s : Reads G) : Core.Red G.1 G.2 e11538 e11592 :=
  baseFull (.red_app e11537 e11591 e7836 (h18994 s) ⟨by decide, by decide⟩)

private theorem h19001 (s : Reads G) : Core.DefEq G.1 G.2 e11538 e11592 true :=
  baseFull (.defeq_red e11538 e11592 e11592 true true false (h18995 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 156 [(Level.succ Level.zero)] [e11560,e11590,e7836]) s.elim96 s.plain96) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19002 (s : Reads G) : Core.DefEq G.1 G.2 e11592 e11538 true :=
  baseFull (.defeq_symm e11592 e11538 true true (h19001 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19003 (s : Reads G) : Core.DefEq G.1 G.2 e11541 e11538 true :=
  baseFull (.defeq_red e11541 e11592 e11538 true true true (h18964 s) (fun _ => h19002 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19004 (s : Reads G) : Core.DefEq G.1 G.2 e11525 e11538 true :=
  baseFull (.defeq_red e11525 e11541 e11538 true true true (h18860 s) (fun _ => h19003 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19005 (s : Reads G) : Core.DefEq G.1 G.2 e11538 e11525 true :=
  baseFull (.defeq_symm e11538 e11525 true true (h19004 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19006 (s : Reads G) : Core.DefEq G.1 G.2 e11533 e11525 true :=
  baseFull (.defeq_red e11533 e11538 e11525 true true true (h18857 s) (fun _ => h19005 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19007 (s : Reads G) : Core.DefEq G.1 G.2 e11509 e11525 true :=
  baseFull (.defeq_red e11509 e11533 e11525 true true true (h18852 s) (fun _ => h19006 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19008 (s : Reads G) : Core.DefEq G.1 G.2 e11525 e11509 true :=
  baseFull (.defeq_symm e11525 e11509 true true (h19007 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19009 (s : Reads G) : Core.DefEq G.1 G.2 e11511 e11509 true :=
  baseFull (.defeq_red e11511 e11525 e11509 true true true (h18834 s) (fun _ => h19008 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19010 (s : Reads G) : Core.DefEq G.1 G.2 e11505 e11509 true :=
  baseFull (.defeq_red e11505 e11511 e11509 true true true (h18803 s) (fun _ => h19009 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19011 (s : Reads G) : Core.DefEq G.1 G.2 e11509 e11505 true :=
  baseFull (.defeq_symm e11509 e11505 true true (h19010 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19012 (s : Reads G) : Core.DefEq G.1 G.2 e11503 e11505 true :=
  baseFull (.defeq_red e11503 e11509 e11505 true true true (h18801 s) (fun _ => h19011 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19016 (s : Reads G) : Core.Check G.1 G.2 e1664 e11602 :=
  baseFull (.check_const 184 1 0 [(Level.succ Level.zero)] e1516 e11602 rfl s.c95 (by lv) ⟨by decide, by decide⟩)

private theorem h19022 (s : Reads G) : Core.Check G.1 G.2 e10161 e11606 :=
  baseFull (.check_app e1664 e6135 e11602 e1 e11601 e1 e11606 (h19016 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e11601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19030 (s : Reads G) : Core.Check G.1 G.2 e11607 e9 :=
  baseFull (.check_app e8989 e9102 e28 e1 e9 e1 e9 (h12773 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19033 (s : Reads G) : Core.Check G.1 G.2 e11608 e0 :=
  baseFull (.check_app e1496 e9102 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19035 (s : Reads G) : Core.Check G.1 G.2 e11609 e0 :=
  baseFull (.check_pi e11608 e1 e1 e0 e0 6 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e11612] rfl e1 0 (by decide)) (h19033 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h19037 (s : Reads G) : Core.Check G.1 G.2 e11610 e11613 :=
  baseFull (.check_lam e11607 e11609 e11609 e0 e0 e9 6 Level.zero (by decide) (by exact plugCorrect [e11611] rfl e11609 0 (by decide)) (h19030 s) (.inl rfl) (h19035 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19042 (s : Reads G) : Core.Check G.1 G.2 e10164 e10211 :=
  baseFull (.check_lam e1 e10163 e11610 e11613 e10210 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9102] rfl e10163 0 (by decide)) (h1 s) (.inl rfl) (h19037 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19049 (s : Reads G) : Core.Check G.1 G.2 e10165 e11618 :=
  baseFull (.check_app e10161 e10164 e11606 e10211 e11605 e10211 e11618 (h19022 s) (.inl rfl) (h19042 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10164] rfl e11605 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19055 (s : Reads G) : Core.Check G.1 G.2 e11482 e11621 :=
  baseFull (.check_app e10165 e612 e11618 e1 e11617 e1 e11621 (h19049 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e11617 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19056 (s : Reads G) : Core.Check G.1 G.2 e11500 e10218 :=
  baseFull (.check_fvar 5 e10218 ⟨by decide, by decide⟩)

private theorem h19060 (s : Reads G) : Core.Check G.1 G.2 e11501 e11622 :=
  baseFull (.check_app e11482 e11500 e11621 e10218 e11620 e10218 e11622 (h19055 s) (.inl rfl) (h19056 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11500] rfl e11620 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19083 (s : Reads G) : Core.Check G.1 G.2 e11623 e1 :=
  baseFull (.check_app e32 e9102 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19085 (s : Reads G) : Core.Check G.1 G.2 e11624 e9 :=
  baseFull (.check_app e8989 e11623 e28 e1 e9 e1 e9 (h12773 s) (.inl rfl) (h19083 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11623] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19101 (s : Reads G) : Core.Check G.1 G.2 e11625 e0 :=
  baseFull (.check_app e1496 e11623 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h19083 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11623] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19116 (s : Reads G) : Core.Check G.1 G.2 e9958 e9 :=
  baseFull (.check_app e4523 e6135 e28 e1 e9 e1 e9 (h661 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19132 (s : Reads G) : Core.Check G.1 G.2 e9960 e11654 :=
  baseFull (.check_app e1712 e9958 e9192 e9 e9191 e9 e11654 (h13244 s) (.inl rfl) (h19116 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9958] rfl e9191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19137 (s : Reads G) : Core.Check G.1 G.2 e9980 e9959 :=
  baseFull (.check_app e8843 e6135 e9199 e1 e9198 e1 e9959 (h13267 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e9198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19139 (s : Reads G) : Core.Check G.1 G.2 e9996 e11653 :=
  baseFull (.check_app e9960 e9980 e11654 e9959 e11653 e9959 e11653 (h19132 s) (.inl rfl) (h19137 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9980] rfl e11653 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19148 (s : Reads G) : Core.Check G.1 G.2 e11643 e11625 :=
  baseFull (.check_fvar 7 e11625 ⟨by decide, by decide⟩)

private theorem h19149 (s : Reads G) : Core.Red G.1 G.2 e11625 e11659 :=
  baseFull (.red_app e1496 e10461 e11623 (h16398 s) ⟨by decide, by decide⟩)

private theorem h19150 (s : Reads G) : Core.Red G.1 G.2 e11659 e11660 :=
  baseFull (.red_app e10461 e10468 e11623 (h16410 s) ⟨by decide, by decide⟩)

private theorem h19155 (s : Reads G) : Core.Red G.1 G.2 e11660 e11661 :=
  baseFull (.red_beta e1 e10467 e11623 e11661 (by exact plugCorrect [e11623] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19162 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e9102 true :=
  baseFull (.stuck_fvar e9102 e1 5 [] (by decide) (Spine.spine_head e9102 (fun _ _ h => nomatch h)))

private theorem h19163 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11623 false :=
  baseFull (.stuck_succ 2 e9102 e9102 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h19162 s))

private theorem h19164 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e11623 e9102 :=
  baseFull (.nat_safe_stuck e32 e9102 (h19163 s) ⟨by decide, by decide⟩)

private theorem h19165 (s : Reads G) : Core.Red G.1 G.2 e11661 e11662 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e10465) (mj := e11623) (ts := []) (x := e9102) (safe := e9102) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h19164 s)

private theorem h19166 (s : Reads G) : Core.Red G.1 G.2 e11662 e11663 :=
  baseFull (.red_app e10499 e10504 e9102 (h16543 s) ⟨by decide, by decide⟩)

private theorem h19172 (s : Reads G) : Core.Red G.1 G.2 e11663 e11666 :=
  baseFull (.red_beta e1 e10503 e9102 e11666 (by exact plugCorrect [e9102] rfl e10503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19180 (s : Reads G) : Core.Red G.1 G.2 e11664 e11670 :=
  baseFull (.red_beta e1 e10464 e9102 e11670 (by exact plugCorrect [e9102] rfl e10464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19181 (s : Reads G) : Core.Red G.1 G.2 e11666 e11671 :=
  baseFull (.red_app e11664 e11670 e11665 (h19180 s) ⟨by decide, by decide⟩)

private theorem h19186 (s : Reads G) : Core.Red G.1 G.2 e11671 e11672 :=
  baseFull (.red_beta e0 e11669 e11665 e11672 (by exact plugCorrect [e11665] rfl e11669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19187 (s : Reads G) : Core.Red G.1 G.2 e11666 e11672 :=
  baseFull (.red_trans e11666 e11671 e11672 (h19181 s) (h19186 s) ⟨by decide, by decide⟩)

private theorem h19188 (s : Reads G) : Core.Red G.1 G.2 e11663 e11672 :=
  baseFull (.red_trans e11663 e11666 e11672 (h19172 s) (h19187 s) ⟨by decide, by decide⟩)

private theorem h19189 (s : Reads G) : Core.Red G.1 G.2 e11662 e11672 :=
  baseFull (.red_trans e11662 e11663 e11672 (h19166 s) (h19188 s) ⟨by decide, by decide⟩)

private theorem h19190 (s : Reads G) : Core.Red G.1 G.2 e11661 e11672 :=
  baseFull (.red_trans e11661 e11662 e11672 (h19165 s) (h19189 s) ⟨by decide, by decide⟩)

private theorem h19191 (s : Reads G) : Core.Red G.1 G.2 e11660 e11672 :=
  baseFull (.red_trans e11660 e11661 e11672 (h19155 s) (h19190 s) ⟨by decide, by decide⟩)

private theorem h19192 (s : Reads G) : Core.Red G.1 G.2 e11659 e11672 :=
  baseFull (.red_trans e11659 e11660 e11672 (h19150 s) (h19191 s) ⟨by decide, by decide⟩)

private theorem h19193 (s : Reads G) : Core.Red G.1 G.2 e11625 e11672 :=
  baseFull (.red_trans e11625 e11659 e11672 (h19149 s) (h19192 s) ⟨by decide, by decide⟩)

private theorem h19224 (s : Reads G) : Core.Check G.1 G.2 e11644 e11667 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e11667) (b := e11665) (h19148 s) (.inr (h19193 s)) rfl rfl rfl

private theorem h19229 (s : Reads G) : Core.Red G.1 G.2 e11667 e11681 :=
  baseFull (.red_beta e1 e1489 e9102 e11681 (by exact plugCorrect [e9102] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19233 (s : Reads G) : Core.Check G.1 G.2 e11645 e11683 :=
  baseFull (.check_app e11644 e9963 e11667 e1 e11680 e1 e11683 (h19224 s) (.inr (h19229 s)) (h16753 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9963] rfl e11680 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19247 (s : Reads G) : Core.Check G.1 G.2 e11626 e11689 :=
  baseFull (.check_app e9966 e9102 e10565 e1 e10564 e1 e11689 (h16783 s) (.inl rfl) (h13172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9102] rfl e10564 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19256 (s : Reads G) : Core.Check G.1 G.2 e11119 e11693 :=
  baseFull (.check_app e1702 e8782 e1701 e9 e1700 e9 e11693 (h13992 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e1700 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19264 (s : Reads G) : Core.Check G.1 G.2 e10711 e11695 :=
  baseFull (.check_app e209 e8782 e208 e9 e207 e9 e11695 (h315 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19269 (s : Reads G) : Core.Check G.1 G.2 e10712 e11697 :=
  baseFull (.check_app e10711 e133 e11695 e122 e11694 e122 e11697 (h19264 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e11694 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19270 (s : Reads G) : Core.Check G.1 G.2 e10741 e8782 :=
  baseFull (.check_fvar 3 e8782 ⟨by decide, by decide⟩)

private theorem h19271 (s : Reads G) : Core.Red G.1 G.2 e8782 e11698 :=
  baseFull (.red_app e75 e4392 e4522 (h140 s) ⟨by decide, by decide⟩)

private theorem h19272 (s : Reads G) : Core.Red G.1 G.2 e11696 e11699 :=
  baseFull (.red_app e316 e4568 e8782 (h728 s) ⟨by decide, by decide⟩)

private theorem h19273 (s : Reads G) : Core.Red G.1 G.2 e11699 e11700 :=
  baseFull (.red_app e4568 e4574 e8782 (h741 s) ⟨by decide, by decide⟩)

private theorem h19280 (s : Reads G) : Core.Red G.1 G.2 e11700 e11703 :=
  baseFull (.red_beta e9 e4573 e8782 e11703 (by exact plugCorrect [e8782] rfl e4573 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19281 (s : Reads G) : Core.Red G.1 G.2 e11699 e11703 :=
  baseFull (.red_trans e11699 e11700 e11703 (h19273 s) (h19280 s) ⟨by decide, by decide⟩)

private theorem h19282 (s : Reads G) : Core.Red G.1 G.2 e11698 e11704 :=
  baseFull (.red_app e4392 e4397 e4522 (h151 s) ⟨by decide, by decide⟩)

private theorem h19283 (s : Reads G) : Core.Red G.1 G.2 e11704 e11705 :=
  baseFull (.red_app e4397 e4406 e4522 (h184 s) ⟨by decide, by decide⟩)

private theorem h19284 (s : Reads G) : Core.Red G.1 G.2 e11701 e11706 :=
  baseFull (.red_app e4570 e4595 e8782 (h783 s) ⟨by decide, by decide⟩)

private theorem h19285 (s : Reads G) : Core.Red G.1 G.2 e11702 e11707 :=
  baseFull (.red_app e11701 e11706 e195 (h19284 s) ⟨by decide, by decide⟩)

private theorem h19286 (s : Reads G) : Core.Red G.1 G.2 e11703 e11708 :=
  baseFull (.red_app e11702 e11707 e197 (h19285 s) ⟨by decide, by decide⟩)

private theorem h19287 (s : Reads G) : Core.Red G.1 G.2 e11706 e11709 :=
  baseFull (.red_app e4595 e4622 e8782 (h838 s) ⟨by decide, by decide⟩)

private theorem h19306 (s : Reads G) : Core.Red G.1 G.2 e11709 e11719 :=
  baseFull (.red_beta e9 e4621 e8782 e11719 (by exact plugCorrect [e8782] rfl e4621 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19307 (s : Reads G) : Core.Red G.1 G.2 e11706 e11719 :=
  baseFull (.red_trans e11706 e11709 e11719 (h19287 s) (h19306 s) ⟨by decide, by decide⟩)

private theorem h19308 (s : Reads G) : Core.Red G.1 G.2 e11707 e11720 :=
  baseFull (.red_app e11706 e11719 e195 (h19307 s) ⟨by decide, by decide⟩)

private theorem h19316 (s : Reads G) : Core.Red G.1 G.2 e11720 e11724 :=
  baseFull (.red_beta e4601 e11718 e195 e11724 (by exact plugCorrect [e195] rfl e11718 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19317 (s : Reads G) : Core.Red G.1 G.2 e11707 e11724 :=
  baseFull (.red_trans e11707 e11720 e11724 (h19308 s) (h19316 s) ⟨by decide, by decide⟩)

private theorem h19318 (s : Reads G) : Core.Red G.1 G.2 e11708 e11725 :=
  baseFull (.red_app e11707 e11724 e197 (h19317 s) ⟨by decide, by decide⟩)

private theorem h19323 (s : Reads G) : Core.Red G.1 G.2 e11725 e11727 :=
  baseFull (.red_beta e4604 e11723 e197 e11727 (by exact plugCorrect [e197] rfl e11723 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19324 (s : Reads G) : Core.Red G.1 G.2 e11708 e11727 :=
  baseFull (.red_trans e11708 e11725 e11727 (h19318 s) (h19323 s) ⟨by decide, by decide⟩)

private theorem h19325 (s : Reads G) : Core.Red G.1 G.2 e11712 e11728 :=
  baseFull (.red_app e4584 e4650 e11711 (h898 s) ⟨by decide, by decide⟩)

private theorem h19326 (s : Reads G) : Core.Red G.1 G.2 e11713 e11729 :=
  baseFull (.red_app e11712 e11728 e133 (h19325 s) ⟨by decide, by decide⟩)

private theorem h19327 (s : Reads G) : Core.Red G.1 G.2 e11722 e11730 :=
  baseFull (.red_app e11713 e11729 e11721 (h19326 s) ⟨by decide, by decide⟩)

private theorem h19328 (s : Reads G) : Core.Red G.1 G.2 e11727 e11731 :=
  baseFull (.red_app e11722 e11730 e11726 (h19327 s) ⟨by decide, by decide⟩)

private theorem h19349 (s : Reads G) : Core.Red G.1 G.2 e11728 e11740 :=
  baseFull (.red_beta e4642 e4649 e11711 e11740 (by exact plugCorrect [e11711] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19350 (s : Reads G) : Core.Red G.1 G.2 e11729 e11741 :=
  baseFull (.red_app e11728 e11740 e133 (h19349 s) ⟨by decide, by decide⟩)

private theorem h19357 (s : Reads G) : Core.Red G.1 G.2 e11741 e11744 :=
  baseFull (.red_beta e122 e11739 e133 e11744 (by exact plugCorrect [e133] rfl e11739 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19358 (s : Reads G) : Core.Red G.1 G.2 e11729 e11744 :=
  baseFull (.red_trans e11729 e11741 e11744 (h19350 s) (h19357 s) ⟨by decide, by decide⟩)

private theorem h19359 (s : Reads G) : Core.Red G.1 G.2 e11730 e11745 :=
  baseFull (.red_app e11729 e11744 e11721 (h19358 s) ⟨by decide, by decide⟩)

private theorem h19370 (s : Reads G) : Core.Red G.1 G.2 e11745 e11749 :=
  baseFull (.red_beta e11732 e11743 e11721 e11749 (by exact plugCorrect [e11721] rfl e11743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19371 (s : Reads G) : Core.Red G.1 G.2 e11730 e11749 :=
  baseFull (.red_trans e11730 e11745 e11749 (h19359 s) (h19370 s) ⟨by decide, by decide⟩)

private theorem h19372 (s : Reads G) : Core.Red G.1 G.2 e11731 e11750 :=
  baseFull (.red_app e11730 e11749 e11726 (h19371 s) ⟨by decide, by decide⟩)

private theorem h19379 (s : Reads G) : Core.Red G.1 G.2 e11750 e11752 :=
  baseFull (.red_beta e11733 e11748 e11726 e11752 (by exact plugCorrect [e11726] rfl e11748 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19390 (s : Reads G) : Core.Red G.1 G.2 e11752 e11755 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e11711) (l := e11721) (r := e11726) (major := e133) (.inl rfl) rfl rfl rfl rfl

private theorem h19399 (s : Reads G) : Core.Red G.1 G.2 e11753 e11757 :=
  baseFull (.red_beta e4642 e4677 e11711 e11757 (by exact plugCorrect [e11711] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19400 (s : Reads G) : Core.Red G.1 G.2 e11754 e11758 :=
  baseFull (.red_app e11753 e11757 e11721 (h19399 s) ⟨by decide, by decide⟩)

private theorem h19402 (s : Reads G) : Core.Red G.1 G.2 e11758 e11756 :=
  baseFull (.red_beta e11732 e11756 e11721 e11756 (by exact plugCorrect [e11721] rfl e11756 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19403 (s : Reads G) : Core.Red G.1 G.2 e11754 e11756 :=
  baseFull (.red_trans e11754 e11758 e11756 (h19400 s) (h19402 s) ⟨by decide, by decide⟩)

private theorem h19404 (s : Reads G) : Core.Red G.1 G.2 e11755 e11759 :=
  baseFull (.red_app e11754 e11756 e11726 (h19403 s) ⟨by decide, by decide⟩)

private theorem h19405 (s : Reads G) : Core.Red G.1 G.2 e11759 e11726 :=
  baseFull (.red_beta e11733 e5 e11726 e11726 (by exact plugCorrect [e11726] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19406 (s : Reads G) : Core.Red G.1 G.2 e11726 e8782 :=
  baseFull (.red_beta e9 e5 e8782 e8782 (by exact plugCorrect [e8782] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19407 (s : Reads G) : Core.Red G.1 G.2 e11759 e8782 :=
  baseFull (.red_trans e11759 e11726 e8782 (h19405 s) (h19406 s) ⟨by decide, by decide⟩)

private theorem h19408 (s : Reads G) : Core.Red G.1 G.2 e11755 e8782 :=
  baseFull (.red_trans e11755 e11759 e8782 (h19404 s) (h19407 s) ⟨by decide, by decide⟩)

private theorem h19409 (s : Reads G) : Core.Red G.1 G.2 e11752 e8782 :=
  baseFull (.red_trans e11752 e11755 e8782 (h19390 s) (h19408 s) ⟨by decide, by decide⟩)

private theorem h19410 (s : Reads G) : Core.Red G.1 G.2 e11750 e8782 :=
  baseFull (.red_trans e11750 e11752 e8782 (h19379 s) (h19409 s) ⟨by decide, by decide⟩)

private theorem h19411 (s : Reads G) : Core.Red G.1 G.2 e11731 e8782 :=
  baseFull (.red_trans e11731 e11750 e8782 (h19372 s) (h19410 s) ⟨by decide, by decide⟩)

private theorem h19414 (s : Reads G) : Core.DefEq G.1 G.2 e11704 e11705 true :=
  baseFull (.defeq_red e11704 e11705 e11705 true true false (h19283 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e4522]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19415 (s : Reads G) : Core.DefEq G.1 G.2 e11698 e11705 true :=
  baseFull (.defeq_red e11698 e11704 e11705 true true true (h19282 s) (fun _ => h19414 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19416 (s : Reads G) : Core.DefEq G.1 G.2 e8782 e11705 true :=
  baseFull (.defeq_red e8782 e11698 e11705 true true true (h19271 s) (fun _ => h19415 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19417 (s : Reads G) : Core.DefEq G.1 G.2 e11731 e11705 true :=
  baseFull (.defeq_red e11731 e8782 e11705 true true true (h19411 s) (fun _ => h19416 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19418 (s : Reads G) : Core.DefEq G.1 G.2 e11727 e11705 true :=
  baseFull (.defeq_red e11727 e11731 e11705 true true true (h19328 s) (fun _ => h19417 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19419 (s : Reads G) : Core.DefEq G.1 G.2 e11708 e11705 true :=
  baseFull (.defeq_red e11708 e11727 e11705 true true true (h19324 s) (fun _ => h19418 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19420 (s : Reads G) : Core.DefEq G.1 G.2 e11703 e11705 true :=
  baseFull (.defeq_red e11703 e11708 e11705 true true true (h19286 s) (fun _ => h19419 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19421 (s : Reads G) : Core.DefEq G.1 G.2 e11705 e11703 true :=
  baseFull (.defeq_symm e11705 e11703 true true (h19420 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19422 (s : Reads G) : Core.DefEq G.1 G.2 e11704 e11703 true :=
  baseFull (.defeq_red e11704 e11705 e11703 true true true (h19283 s) (fun _ => h19421 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19423 (s : Reads G) : Core.DefEq G.1 G.2 e11698 e11703 true :=
  baseFull (.defeq_red e11698 e11704 e11703 true true true (h19282 s) (fun _ => h19422 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19424 (s : Reads G) : Core.DefEq G.1 G.2 e11703 e11698 true :=
  baseFull (.defeq_symm e11703 e11698 true true (h19423 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19425 (s : Reads G) : Core.DefEq G.1 G.2 e11699 e11698 true :=
  baseFull (.defeq_red e11699 e11703 e11698 true true true (h19281 s) (fun _ => h19424 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19426 (s : Reads G) : Core.DefEq G.1 G.2 e11696 e11698 true :=
  baseFull (.defeq_red e11696 e11699 e11698 true true true (h19272 s) (fun _ => h19425 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19427 (s : Reads G) : Core.DefEq G.1 G.2 e11698 e11696 true :=
  baseFull (.defeq_symm e11698 e11696 true true (h19426 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19428 (s : Reads G) : Core.DefEq G.1 G.2 e8782 e11696 true :=
  baseFull (.defeq_red e8782 e11698 e11696 true true true (h19271 s) (fun _ => h19427 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19430 (s : Reads G) : Core.Check G.1 G.2 e10772 e10655 :=
  baseFull (.check_app e10712 e10741 e11697 e11696 e10655 e8782 e10655 (h19269 s) (.inl rfl) (h19270 s) (fun _ => h19428 s) (by exact plugCorrect [e10741] rfl e10655 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19437 (s : Reads G) : Core.Check G.1 G.2 e11130 e11761 :=
  baseFull (.check_app e11119 e10772 e11693 e10655 e11692 e10655 e11761 (h19256 s) (.inl rfl) (h19430 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10772] rfl e11692 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19438 (s : Reads G) : Core.Red G.1 G.2 e11760 e11762 :=
  baseFull (.red_app e201 e200 e11126 (h727 s) ⟨by decide, by decide⟩)

private theorem h19439 (s : Reads G) : Core.Red G.1 G.2 e11761 e11763 :=
  baseFull (.red_app e11760 e11762 e8782 (h19438 s) ⟨by decide, by decide⟩)

private theorem h19451 (s : Reads G) : Core.Red G.1 G.2 e11762 e11768 :=
  baseFull (.red_beta e122 e199 e11126 e11768 (by exact plugCorrect [e11126] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19452 (s : Reads G) : Core.Red G.1 G.2 e11763 e11769 :=
  baseFull (.red_app e11762 e11768 e8782 (h19451 s) ⟨by decide, by decide⟩)

private theorem h19457 (s : Reads G) : Core.Red G.1 G.2 e11769 e11772 :=
  baseFull (.red_beta e9 e11767 e8782 e11772 (by exact plugCorrect [e8782] rfl e11767 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19458 (s : Reads G) : Core.Red G.1 G.2 e11763 e11772 :=
  baseFull (.red_trans e11763 e11769 e11772 (h19452 s) (h19457 s) ⟨by decide, by decide⟩)

private theorem h19459 (s : Reads G) : Core.Red G.1 G.2 e11764 e11773 :=
  baseFull (.red_app e187 e4594 e11126 (h782 s) ⟨by decide, by decide⟩)

private theorem h19460 (s : Reads G) : Core.Red G.1 G.2 e11770 e11774 :=
  baseFull (.red_app e11764 e11773 e8782 (h19459 s) ⟨by decide, by decide⟩)

private theorem h19461 (s : Reads G) : Core.Red G.1 G.2 e11771 e11775 :=
  baseFull (.red_app e11770 e11774 e195 (h19460 s) ⟨by decide, by decide⟩)

private theorem h19462 (s : Reads G) : Core.Red G.1 G.2 e11772 e11776 :=
  baseFull (.red_app e11771 e11775 e197 (h19461 s) ⟨by decide, by decide⟩)

private theorem h19463 (s : Reads G) : Core.Red G.1 G.2 e11773 e11777 :=
  baseFull (.red_app e4594 e4615 e11126 (h823 s) ⟨by decide, by decide⟩)

private theorem h19476 (s : Reads G) : Core.Red G.1 G.2 e11777 e11783 :=
  baseFull (.red_beta e122 e4614 e11126 e11783 (by exact plugCorrect [e11126] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19477 (s : Reads G) : Core.Red G.1 G.2 e11773 e11783 :=
  baseFull (.red_trans e11773 e11777 e11783 (h19463 s) (h19476 s) ⟨by decide, by decide⟩)

private theorem h19478 (s : Reads G) : Core.Red G.1 G.2 e11774 e11784 :=
  baseFull (.red_app e11773 e11783 e8782 (h19477 s) ⟨by decide, by decide⟩)

private theorem h19485 (s : Reads G) : Core.Red G.1 G.2 e11784 e11789 :=
  baseFull (.red_beta e9 e11782 e8782 e11789 (by exact plugCorrect [e8782] rfl e11782 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19486 (s : Reads G) : Core.Red G.1 G.2 e11774 e11789 :=
  baseFull (.red_trans e11774 e11784 e11789 (h19478 s) (h19485 s) ⟨by decide, by decide⟩)

private theorem h19487 (s : Reads G) : Core.Red G.1 G.2 e11775 e11790 :=
  baseFull (.red_app e11774 e11789 e195 (h19486 s) ⟨by decide, by decide⟩)

private theorem h19492 (s : Reads G) : Core.Red G.1 G.2 e11790 e11793 :=
  baseFull (.red_beta e4601 e11788 e195 e11793 (by exact plugCorrect [e195] rfl e11788 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19493 (s : Reads G) : Core.Red G.1 G.2 e11775 e11793 :=
  baseFull (.red_trans e11775 e11790 e11793 (h19487 s) (h19492 s) ⟨by decide, by decide⟩)

private theorem h19494 (s : Reads G) : Core.Red G.1 G.2 e11776 e11794 :=
  baseFull (.red_app e11775 e11793 e197 (h19493 s) ⟨by decide, by decide⟩)

private theorem h19497 (s : Reads G) : Core.Red G.1 G.2 e11794 e11795 :=
  baseFull (.red_beta e4604 e11792 e197 e11795 (by exact plugCorrect [e197] rfl e11792 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19498 (s : Reads G) : Core.Red G.1 G.2 e11776 e11795 :=
  baseFull (.red_trans e11776 e11794 e11795 (h19494 s) (h19497 s) ⟨by decide, by decide⟩)

private theorem h19499 (s : Reads G) : Core.Red G.1 G.2 e11785 e11796 :=
  baseFull (.red_app e11712 e11728 e11126 (h19325 s) ⟨by decide, by decide⟩)

private theorem h19500 (s : Reads G) : Core.Red G.1 G.2 e11791 e11797 :=
  baseFull (.red_app e11785 e11796 e11721 (h19499 s) ⟨by decide, by decide⟩)

private theorem h19501 (s : Reads G) : Core.Red G.1 G.2 e11795 e11798 :=
  baseFull (.red_app e11791 e11797 e11726 (h19500 s) ⟨by decide, by decide⟩)

private theorem h19502 (s : Reads G) : Core.Red G.1 G.2 e11796 e11799 :=
  baseFull (.red_app e11728 e11740 e11126 (h19349 s) ⟨by decide, by decide⟩)

private theorem h19509 (s : Reads G) : Core.Red G.1 G.2 e11799 e11802 :=
  baseFull (.red_beta e122 e11739 e11126 e11802 (by exact plugCorrect [e11126] rfl e11739 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19510 (s : Reads G) : Core.Red G.1 G.2 e11796 e11802 :=
  baseFull (.red_trans e11796 e11799 e11802 (h19502 s) (h19509 s) ⟨by decide, by decide⟩)

private theorem h19511 (s : Reads G) : Core.Red G.1 G.2 e11797 e11803 :=
  baseFull (.red_app e11796 e11802 e11721 (h19510 s) ⟨by decide, by decide⟩)

private theorem h19515 (s : Reads G) : Core.Red G.1 G.2 e11803 e11805 :=
  baseFull (.red_beta e11732 e11801 e11721 e11805 (by exact plugCorrect [e11721] rfl e11801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19516 (s : Reads G) : Core.Red G.1 G.2 e11797 e11805 :=
  baseFull (.red_trans e11797 e11803 e11805 (h19511 s) (h19515 s) ⟨by decide, by decide⟩)

private theorem h19517 (s : Reads G) : Core.Red G.1 G.2 e11798 e11806 :=
  baseFull (.red_app e11797 e11805 e11726 (h19516 s) ⟨by decide, by decide⟩)

private theorem h19520 (s : Reads G) : Core.Red G.1 G.2 e11806 e11807 :=
  baseFull (.red_beta e11733 e11804 e11726 e11807 (by exact plugCorrect [e11726] rfl e11804 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19523 (s : Reads G) : Core.Red G.1 G.2 e11807 e11755 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e11711) (l := e11721) (r := e11726) (major := e11126) (.inr (h18210 s)) rfl rfl rfl rfl

private theorem h19524 (s : Reads G) : Core.Red G.1 G.2 e11807 e8782 :=
  baseFull (.red_trans e11807 e11755 e8782 (h19523 s) (h19408 s) ⟨by decide, by decide⟩)

private theorem h19525 (s : Reads G) : Core.Red G.1 G.2 e11806 e8782 :=
  baseFull (.red_trans e11806 e11807 e8782 (h19520 s) (h19524 s) ⟨by decide, by decide⟩)

private theorem h19526 (s : Reads G) : Core.Red G.1 G.2 e11798 e8782 :=
  baseFull (.red_trans e11798 e11806 e8782 (h19517 s) (h19525 s) ⟨by decide, by decide⟩)

private theorem h19527 (s : Reads G) : Core.DefEq G.1 G.2 e11798 e11705 true :=
  baseFull (.defeq_red e11798 e8782 e11705 true true true (h19526 s) (fun _ => h19416 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19528 (s : Reads G) : Core.DefEq G.1 G.2 e11795 e11705 true :=
  baseFull (.defeq_red e11795 e11798 e11705 true true true (h19501 s) (fun _ => h19527 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19529 (s : Reads G) : Core.DefEq G.1 G.2 e11776 e11705 true :=
  baseFull (.defeq_red e11776 e11795 e11705 true true true (h19498 s) (fun _ => h19528 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19530 (s : Reads G) : Core.DefEq G.1 G.2 e11772 e11705 true :=
  baseFull (.defeq_red e11772 e11776 e11705 true true true (h19462 s) (fun _ => h19529 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19531 (s : Reads G) : Core.DefEq G.1 G.2 e11705 e11772 true :=
  baseFull (.defeq_symm e11705 e11772 true true (h19530 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19532 (s : Reads G) : Core.DefEq G.1 G.2 e11704 e11772 true :=
  baseFull (.defeq_red e11704 e11705 e11772 true true true (h19283 s) (fun _ => h19531 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19533 (s : Reads G) : Core.DefEq G.1 G.2 e11772 e11704 true :=
  baseFull (.defeq_symm e11772 e11704 true true (h19532 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19534 (s : Reads G) : Core.DefEq G.1 G.2 e11763 e11704 true :=
  baseFull (.defeq_red e11763 e11772 e11704 true true true (h19458 s) (fun _ => h19533 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19535 (s : Reads G) : Core.DefEq G.1 G.2 e11704 e11763 true :=
  baseFull (.defeq_symm e11704 e11763 true true (h19534 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19536 (s : Reads G) : Core.DefEq G.1 G.2 e11698 e11763 true :=
  baseFull (.defeq_red e11698 e11704 e11763 true true true (h19282 s) (fun _ => h19535 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19537 (s : Reads G) : Core.DefEq G.1 G.2 e8782 e11763 true :=
  baseFull (.defeq_red e8782 e11698 e11763 true true true (h19271 s) (fun _ => h19536 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19538 (s : Reads G) : Core.DefEq G.1 G.2 e11763 e8782 true :=
  baseFull (.defeq_symm e11763 e8782 true true (h19537 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19539 (s : Reads G) : Core.DefEq G.1 G.2 e11761 e8782 true :=
  baseFull (.defeq_red e11761 e11763 e8782 true true true (h19439 s) (fun _ => h19538 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19541 (s : Reads G) : Core.Check G.1 G.2 e11627 e11688 :=
  baseFull (.check_app e11626 e11130 e11689 e8782 e11688 e11761 e11688 (h19247 s) (.inl rfl) (h19437 s) (fun _ => h19539 s) (by exact plugCorrect [e11130] rfl e11688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19542 (s : Reads G) : Core.Check G.1 G.2 e11655 e9958 :=
  baseFull (.check_fvar 8 e9958 ⟨by decide, by decide⟩)

private theorem h19544 (s : Reads G) : Core.Check G.1 G.2 e11656 e11687 :=
  baseFull (.check_app e11627 e11655 e11688 e9958 e11687 e9958 e11687 (h19541 s) (.inl rfl) (h19542 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11655] rfl e11687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19545 (s : Reads G) : Core.Check G.1 G.2 e11636 e11624 :=
  baseFull (.check_fvar 6 e11624 ⟨by decide, by decide⟩)

private theorem h19546 (s : Reads G) : Core.Red G.1 G.2 e11624 e11808 :=
  baseFull (.red_app e8989 e10570 e11623 (h16799 s) ⟨by decide, by decide⟩)

private theorem h19547 (s : Reads G) : Core.Red G.1 G.2 e11686 e11809 :=
  baseFull (.red_app e8989 e10570 e11685 (h16799 s) ⟨by decide, by decide⟩)

private theorem h19548 (s : Reads G) : Core.Red G.1 G.2 e11809 e11810 :=
  baseFull (.red_app e10570 e10573 e11685 (h16802 s) ⟨by decide, by decide⟩)

private theorem h19549 (s : Reads G) : Core.Red G.1 G.2 e11808 e11811 :=
  baseFull (.red_app e10570 e10573 e11623 (h16802 s) ⟨by decide, by decide⟩)

private theorem h19550 (s : Reads G) : Core.Red G.1 G.2 e11811 e11812 :=
  baseFull (.red_app e10573 e10576 e11623 (h16805 s) ⟨by decide, by decide⟩)

private theorem h19551 (s : Reads G) : Core.Red G.1 G.2 e11810 e11813 :=
  baseFull (.red_app e10573 e10576 e11685 (h16805 s) ⟨by decide, by decide⟩)

private theorem h19552 (s : Reads G) : Core.Red G.1 G.2 e11684 e11814 :=
  baseFull (.red_app e1313 e7715 e9102 (h9689 s) ⟨by decide, by decide⟩)

private theorem h19553 (s : Reads G) : Core.Red G.1 G.2 e11685 e11815 :=
  baseFull (.red_app e11684 e11814 e1318 (h19552 s) ⟨by decide, by decide⟩)

private theorem h19554 (s : Reads G) : Core.Red G.1 G.2 e11814 e11816 :=
  baseFull (.red_app e7715 e7727 e9102 (h9713 s) ⟨by decide, by decide⟩)

private theorem h19555 (s : Reads G) : Core.Red G.1 G.2 e11815 e11817 :=
  baseFull (.red_app e11814 e11816 e1318 (h19554 s) ⟨by decide, by decide⟩)

private theorem h19556 (s : Reads G) : Core.Red G.1 G.2 e11816 e11818 :=
  baseFull (.red_app e7727 e7762 e9102 (h9776 s) ⟨by decide, by decide⟩)

private theorem h19561 (s : Reads G) : Core.Red G.1 G.2 e11818 e11821 :=
  baseFull (.red_beta e1 e7761 e9102 e11821 (by exact plugCorrect [e9102] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19562 (s : Reads G) : Core.Red G.1 G.2 e11816 e11821 :=
  baseFull (.red_trans e11816 e11818 e11821 (h19556 s) (h19561 s) ⟨by decide, by decide⟩)

private theorem h19563 (s : Reads G) : Core.Red G.1 G.2 e11817 e11822 :=
  baseFull (.red_app e11816 e11821 e1318 (h19562 s) ⟨by decide, by decide⟩)

private theorem h19566 (s : Reads G) : Core.Red G.1 G.2 e11822 e11823 :=
  baseFull (.red_beta e1 e11820 e1318 e11823 (by exact plugCorrect [e1318] rfl e11820 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19567 (s : Reads G) : Core.Red G.1 G.2 e11817 e11823 :=
  baseFull (.red_trans e11817 e11822 e11823 (h19563 s) (h19566 s) ⟨by decide, by decide⟩)

private theorem h19568 (s : Reads G) : Core.Red G.1 G.2 e11819 e11824 :=
  baseFull (.red_app e7758 e7773 e9102 (h9796 s) ⟨by decide, by decide⟩)

private theorem h19569 (s : Reads G) : Core.Red G.1 G.2 e11823 e11825 :=
  baseFull (.red_app e11819 e11824 e1318 (h19568 s) ⟨by decide, by decide⟩)

private theorem h19570 (s : Reads G) : Core.Red G.1 G.2 e11824 e11826 :=
  baseFull (.red_app e7773 e7778 e9102 (h9806 s) ⟨by decide, by decide⟩)

private theorem h19571 (s : Reads G) : Core.Red G.1 G.2 e11825 e11827 :=
  baseFull (.red_app e11824 e11826 e1318 (h19570 s) ⟨by decide, by decide⟩)

private theorem h19572 (s : Reads G) : Core.Red G.1 G.2 e11826 e11828 :=
  baseFull (.red_app e7778 e1309 e9102 (h9816 s) ⟨by decide, by decide⟩)

private theorem h19573 (s : Reads G) : Core.Red G.1 G.2 e11827 e11829 :=
  baseFull (.red_app e11826 e11828 e1318 (h19572 s) ⟨by decide, by decide⟩)

private theorem h19581 (s : Reads G) : Core.Red G.1 G.2 e11830 e11833 :=
  baseFull (.red_beta e1 e1307 e9102 e11833 (by exact plugCorrect [e9102] rfl e1307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19582 (s : Reads G) : Core.Red G.1 G.2 e11831 e11834 :=
  baseFull (.red_app e11830 e11833 e1318 (h19581 s) ⟨by decide, by decide⟩)

private theorem h19585 (s : Reads G) : Core.Red G.1 G.2 e11834 e11835 :=
  baseFull (.red_beta e1 e11832 e1318 e11835 (by exact plugCorrect [e1318] rfl e11832 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19586 (s : Reads G) : Core.Red G.1 G.2 e11831 e11835 :=
  baseFull (.red_trans e11831 e11834 e11835 (h19582 s) (h19585 s) ⟨by decide, by decide⟩)

private theorem h19587 (s : Reads G) : Core.Red G.1 G.2 e11835 e11836 :=
  baseFull (.red_app e7789 e7805 e9102 (h9858 s) ⟨by decide, by decide⟩)

private theorem h19588 (s : Reads G) : Core.Red G.1 G.2 e11836 e11837 :=
  baseFull (.red_app e7805 e7823 e9102 (h9900 s) ⟨by decide, by decide⟩)

private theorem h19589 (s : Reads G) : Core.Red G.1 G.2 e11837 e11838 :=
  baseFull (.red_app e7823 e7964 e9102 (h10206 s) ⟨by decide, by decide⟩)

private theorem h19590 (s : Reads G) : Core.Red G.1 G.2 e11838 e11839 :=
  baseFull (.red_app e7964 e7969 e9102 (h10211 s) ⟨by decide, by decide⟩)

private theorem h19591 (s : Reads G) : Core.Red G.1 G.2 e11839 e11840 :=
  baseFull (.red_app e7969 e7980 e9102 (h10237 s) ⟨by decide, by decide⟩)

private theorem h19602 (s : Reads G) : Core.Red G.1 G.2 e11840 e11845 :=
  baseFull (.red_beta e1 e7979 e9102 e11845 (by exact plugCorrect [e9102] rfl e7979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19603 (s : Reads G) : Core.Red G.1 G.2 e11839 e11845 :=
  baseFull (.red_trans e11839 e11840 e11845 (h19591 s) (h19602 s) ⟨by decide, by decide⟩)

private theorem h19604 (s : Reads G) : Core.Red G.1 G.2 e11841 e11846 :=
  baseFull (.red_app e1285 e7998 e9102 (h10268 s) ⟨by decide, by decide⟩)

private theorem h19605 (s : Reads G) : Core.Red G.1 G.2 e11842 e11847 :=
  baseFull (.red_app e11841 e11846 e7910 (h19604 s) ⟨by decide, by decide⟩)

private theorem h19606 (s : Reads G) : Core.Red G.1 G.2 e11843 e11848 :=
  baseFull (.red_app e11842 e11847 e1290 (h19605 s) ⟨by decide, by decide⟩)

private theorem h19607 (s : Reads G) : Core.Red G.1 G.2 e11844 e11849 :=
  baseFull (.red_app e11843 e11848 e1298 (h19606 s) ⟨by decide, by decide⟩)

private theorem h19608 (s : Reads G) : Core.Red G.1 G.2 e11845 e11850 :=
  baseFull (.red_app e11844 e11849 e7949 (h19607 s) ⟨by decide, by decide⟩)

private theorem h19609 (s : Reads G) : Core.Red G.1 G.2 e11846 e11851 :=
  baseFull (.red_app e7998 e8021 e9102 (h10310 s) ⟨by decide, by decide⟩)

private theorem h19631 (s : Reads G) : Core.Red G.1 G.2 e11851 e11864 :=
  baseFull (.red_beta e1 e8020 e9102 e11864 (by exact plugCorrect [e9102] rfl e8020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19632 (s : Reads G) : Core.Red G.1 G.2 e11846 e11864 :=
  baseFull (.red_trans e11846 e11851 e11864 (h19609 s) (h19631 s) ⟨by decide, by decide⟩)

private theorem h19633 (s : Reads G) : Core.Red G.1 G.2 e11847 e11865 :=
  baseFull (.red_app e11846 e11864 e7910 (h19632 s) ⟨by decide, by decide⟩)

private theorem h19642 (s : Reads G) : Core.Red G.1 G.2 e11865 e11870 :=
  baseFull (.red_beta e1 e11863 e7910 e11870 (by exact plugCorrect [e7910] rfl e11863 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19643 (s : Reads G) : Core.Red G.1 G.2 e11847 e11870 :=
  baseFull (.red_trans e11847 e11865 e11870 (h19633 s) (h19642 s) ⟨by decide, by decide⟩)

private theorem h19644 (s : Reads G) : Core.Red G.1 G.2 e11848 e11871 :=
  baseFull (.red_app e11847 e11870 e1290 (h19643 s) ⟨by decide, by decide⟩)

private theorem h19652 (s : Reads G) : Core.Red G.1 G.2 e11871 e11875 :=
  baseFull (.red_beta e8006 e11869 e1290 e11875 (by exact plugCorrect [e1290] rfl e11869 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19653 (s : Reads G) : Core.Red G.1 G.2 e11848 e11875 :=
  baseFull (.red_trans e11848 e11871 e11875 (h19644 s) (h19652 s) ⟨by decide, by decide⟩)

private theorem h19654 (s : Reads G) : Core.Red G.1 G.2 e11849 e11876 :=
  baseFull (.red_app e11848 e11875 e1298 (h19653 s) ⟨by decide, by decide⟩)

private theorem h19661 (s : Reads G) : Core.Red G.1 G.2 e11876 e11880 :=
  baseFull (.red_beta e8010 e11874 e1298 e11880 (by exact plugCorrect [e1298] rfl e11874 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19662 (s : Reads G) : Core.Red G.1 G.2 e11849 e11880 :=
  baseFull (.red_trans e11849 e11876 e11880 (h19654 s) (h19661 s) ⟨by decide, by decide⟩)

private theorem h19663 (s : Reads G) : Core.Red G.1 G.2 e11850 e11881 :=
  baseFull (.red_app e11849 e11880 e7949 (h19662 s) ⟨by decide, by decide⟩)

private theorem h19664 (s : Reads G) : Core.Red G.1 G.2 e11855 e11882 :=
  baseFull (.red_app e7988 e8059 e11854 (h10384 s) ⟨by decide, by decide⟩)

private theorem h19665 (s : Reads G) : Core.Red G.1 G.2 e11866 e11883 :=
  baseFull (.red_app e11855 e11882 e7910 (h19664 s) ⟨by decide, by decide⟩)

private theorem h19666 (s : Reads G) : Core.Red G.1 G.2 e11873 e11884 :=
  baseFull (.red_app e11866 e11883 e11872 (h19665 s) ⟨by decide, by decide⟩)

private theorem h19667 (s : Reads G) : Core.Red G.1 G.2 e11880 e11885 :=
  baseFull (.red_app e11873 e11884 e11879 (h19666 s) ⟨by decide, by decide⟩)

private theorem h19668 (s : Reads G) : Core.Red G.1 G.2 e11881 e11886 :=
  baseFull (.red_app e11880 e11885 e7949 (h19667 s) ⟨by decide, by decide⟩)

private theorem h19696 (s : Reads G) : Core.Red G.1 G.2 e11882 e11899 :=
  baseFull (.red_beta e2359 e8058 e11854 e11899 (by exact plugCorrect [e11854] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19697 (s : Reads G) : Core.Red G.1 G.2 e11883 e11900 :=
  baseFull (.red_app e11882 e11899 e7910 (h19696 s) ⟨by decide, by decide⟩)

private theorem h19704 (s : Reads G) : Core.Red G.1 G.2 e11900 e11903 :=
  baseFull (.red_beta e1 e11898 e7910 e11903 (by exact plugCorrect [e7910] rfl e11898 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19705 (s : Reads G) : Core.Red G.1 G.2 e11883 e11903 :=
  baseFull (.red_trans e11883 e11900 e11903 (h19697 s) (h19704 s) ⟨by decide, by decide⟩)

private theorem h19706 (s : Reads G) : Core.Red G.1 G.2 e11884 e11904 :=
  baseFull (.red_app e11883 e11903 e11872 (h19705 s) ⟨by decide, by decide⟩)

private theorem h19717 (s : Reads G) : Core.Red G.1 G.2 e11904 e11908 :=
  baseFull (.red_beta e11887 e11902 e11872 e11908 (by exact plugCorrect [e11872] rfl e11902 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19718 (s : Reads G) : Core.Red G.1 G.2 e11884 e11908 :=
  baseFull (.red_trans e11884 e11904 e11908 (h19706 s) (h19717 s) ⟨by decide, by decide⟩)

private theorem h19719 (s : Reads G) : Core.Red G.1 G.2 e11885 e11909 :=
  baseFull (.red_app e11884 e11908 e11879 (h19718 s) ⟨by decide, by decide⟩)

private theorem h19732 (s : Reads G) : Core.Red G.1 G.2 e11909 e11914 :=
  baseFull (.red_beta e11889 e11907 e11879 e11914 (by exact plugCorrect [e11879] rfl e11907 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19745 (s : Reads G) : Core.Red G.1 G.2 e11914 e11918 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e11854) (z := e11872) (s := e11912) (mj := e7910) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h10087 s)

private theorem h19766 (s : Reads G) : Core.Red G.1 G.2 e11915 e11928 :=
  baseFull (.red_beta e2359 e7918 e11854 e11928 (by exact plugCorrect [e11854] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19767 (s : Reads G) : Core.Red G.1 G.2 e11916 e11929 :=
  baseFull (.red_app e11915 e11928 e11872 (h19766 s) ⟨by decide, by decide⟩)

private theorem h19781 (s : Reads G) : Core.Red G.1 G.2 e11929 e11934 :=
  baseFull (.red_beta e11887 e11927 e11872 e11934 (by exact plugCorrect [e11872] rfl e11927 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19782 (s : Reads G) : Core.Red G.1 G.2 e11916 e11934 :=
  baseFull (.red_trans e11916 e11929 e11934 (h19767 s) (h19781 s) ⟨by decide, by decide⟩)

private theorem h19783 (s : Reads G) : Core.Red G.1 G.2 e11917 e11935 :=
  baseFull (.red_app e11916 e11934 e11912 (h19782 s) ⟨by decide, by decide⟩)

private theorem h19794 (s : Reads G) : Core.Red G.1 G.2 e11935 e11939 :=
  baseFull (.red_beta e11921 e11933 e11912 e11939 (by exact plugCorrect [e11912] rfl e11933 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19795 (s : Reads G) : Core.Red G.1 G.2 e11917 e11939 :=
  baseFull (.red_trans e11917 e11935 e11939 (h19783 s) (h19794 s) ⟨by decide, by decide⟩)

private theorem h19796 (s : Reads G) : Core.Red G.1 G.2 e11918 e11940 :=
  baseFull (.red_app e11917 e11939 e56 (h19795 s) ⟨by decide, by decide⟩)

private theorem h19802 (s : Reads G) : Core.Red G.1 G.2 e11940 e11943 :=
  baseFull (.red_beta e1 e11938 e56 e11943 (by exact plugCorrect [e56] rfl e11938 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19808 (s : Reads G) : Core.Red G.1 G.2 e11941 e11946 :=
  baseFull (.red_beta e1 e11911 e56 e11946 (by exact plugCorrect [e56] rfl e11911 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19809 (s : Reads G) : Core.Red G.1 G.2 e11943 e11947 :=
  baseFull (.red_app e11941 e11946 e11942 (h19808 s) ⟨by decide, by decide⟩)

private theorem h19811 (s : Reads G) : Core.Red G.1 G.2 e11947 e11945 :=
  baseFull (.red_beta e11944 e11945 e11942 e11945 (by exact plugCorrect [e11942] rfl e11945 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19814 (s : Reads G) : Core.Red G.1 G.2 e11945 e11948 :=
  baseFull (.red_beta e1 e11878 e56 e11948 (by exact plugCorrect [e56] rfl e11878 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19822 (s : Reads G) : Core.Red G.1 G.2 e11877 e11952 :=
  baseFull (.red_beta e1 e1297 e9102 e11952 (by exact plugCorrect [e9102] rfl e1297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19823 (s : Reads G) : Core.Red G.1 G.2 e11948 e11953 :=
  baseFull (.red_app e11877 e11952 e56 (h19822 s) ⟨by decide, by decide⟩)

private theorem h19826 (s : Reads G) : Core.Red G.1 G.2 e11953 e11954 :=
  baseFull (.red_beta e1 e11951 e56 e11954 (by exact plugCorrect [e56] rfl e11951 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19827 (s : Reads G) : Core.Red G.1 G.2 e11948 e11954 :=
  baseFull (.red_trans e11948 e11953 e11954 (h19823 s) (h19826 s) ⟨by decide, by decide⟩)

private theorem h19828 (s : Reads G) : Core.Red G.1 G.2 e11945 e11954 :=
  baseFull (.red_trans e11945 e11948 e11954 (h19814 s) (h19827 s) ⟨by decide, by decide⟩)

private theorem h19829 (s : Reads G) : Core.Red G.1 G.2 e11947 e11954 :=
  baseFull (.red_trans e11947 e11945 e11954 (h19811 s) (h19828 s) ⟨by decide, by decide⟩)

private theorem h19830 (s : Reads G) : Core.Red G.1 G.2 e11943 e11954 :=
  baseFull (.red_trans e11943 e11947 e11954 (h19809 s) (h19829 s) ⟨by decide, by decide⟩)

private theorem h19831 (s : Reads G) : Core.Red G.1 G.2 e11940 e11954 :=
  baseFull (.red_trans e11940 e11943 e11954 (h19802 s) (h19830 s) ⟨by decide, by decide⟩)

private theorem h19832 (s : Reads G) : Core.Red G.1 G.2 e11918 e11954 :=
  baseFull (.red_trans e11918 e11940 e11954 (h19796 s) (h19831 s) ⟨by decide, by decide⟩)

private theorem h19833 (s : Reads G) : Core.Red G.1 G.2 e11914 e11954 :=
  baseFull (.red_trans e11914 e11918 e11954 (h19745 s) (h19832 s) ⟨by decide, by decide⟩)

private theorem h19834 (s : Reads G) : Core.Red G.1 G.2 e11909 e11954 :=
  baseFull (.red_trans e11909 e11914 e11954 (h19732 s) (h19833 s) ⟨by decide, by decide⟩)

private theorem h19835 (s : Reads G) : Core.Red G.1 G.2 e11885 e11954 :=
  baseFull (.red_trans e11885 e11909 e11954 (h19719 s) (h19834 s) ⟨by decide, by decide⟩)

private theorem h19836 (s : Reads G) : Core.Red G.1 G.2 e11886 e11955 :=
  baseFull (.red_app e11885 e11954 e7949 (h19835 s) ⟨by decide, by decide⟩)

private theorem h19840 (s : Reads G) : Core.Red G.1 G.2 e11955 e11957 :=
  baseFull (.red_beta e7971 e11950 e7949 e11957 (by exact plugCorrect [e7949] rfl e11950 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19841 (s : Reads G) : Core.Red G.1 G.2 e11886 e11957 :=
  baseFull (.red_trans e11886 e11955 e11957 (h19836 s) (h19840 s) ⟨by decide, by decide⟩)

private theorem h19842 (s : Reads G) : Core.Red G.1 G.2 e11956 e11958 :=
  baseFull (.red_app e8134 e7889 e9102 (h10598 s) ⟨by decide, by decide⟩)

private theorem h19843 (s : Reads G) : Core.Red G.1 G.2 e11958 e11959 :=
  baseFull (.red_app e7889 e8151 e9102 (h10601 s) ⟨by decide, by decide⟩)

private theorem h19844 (s : Reads G) : Core.Red G.1 G.2 e11959 e11960 :=
  baseFull (.red_app e8151 e8161 e9102 (h10625 s) ⟨by decide, by decide⟩)

private theorem h19851 (s : Reads G) : Core.Red G.1 G.2 e11960 e11964 :=
  baseFull (.red_beta e1 e8160 e9102 e11964 (by exact plugCorrect [e9102] rfl e8160 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19852 (s : Reads G) : Core.Red G.1 G.2 e11959 e11964 :=
  baseFull (.red_trans e11959 e11960 e11964 (h19844 s) (h19851 s) ⟨by decide, by decide⟩)

private theorem h19853 (s : Reads G) : Core.Red G.1 G.2 e11961 e11965 :=
  baseFull (.red_app e11841 e11846 e612 (h19604 s) ⟨by decide, by decide⟩)

private theorem h19854 (s : Reads G) : Core.Red G.1 G.2 e11962 e11966 :=
  baseFull (.red_app e11961 e11965 e1290 (h19853 s) ⟨by decide, by decide⟩)

private theorem h19855 (s : Reads G) : Core.Red G.1 G.2 e11963 e11967 :=
  baseFull (.red_app e11962 e11966 e1298 (h19854 s) ⟨by decide, by decide⟩)

private theorem h19856 (s : Reads G) : Core.Red G.1 G.2 e11964 e11968 :=
  baseFull (.red_app e11963 e11967 e7836 (h19855 s) ⟨by decide, by decide⟩)

private theorem h19857 (s : Reads G) : Core.Red G.1 G.2 e11965 e11969 :=
  baseFull (.red_app e11846 e11864 e612 (h19632 s) ⟨by decide, by decide⟩)

private theorem h19866 (s : Reads G) : Core.Red G.1 G.2 e11969 e11974 :=
  baseFull (.red_beta e1 e11863 e612 e11974 (by exact plugCorrect [e612] rfl e11863 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19867 (s : Reads G) : Core.Red G.1 G.2 e11965 e11974 :=
  baseFull (.red_trans e11965 e11969 e11974 (h19857 s) (h19866 s) ⟨by decide, by decide⟩)

private theorem h19868 (s : Reads G) : Core.Red G.1 G.2 e11966 e11975 :=
  baseFull (.red_app e11965 e11974 e1290 (h19867 s) ⟨by decide, by decide⟩)

private theorem h19873 (s : Reads G) : Core.Red G.1 G.2 e11975 e11978 :=
  baseFull (.red_beta e8006 e11973 e1290 e11978 (by exact plugCorrect [e1290] rfl e11973 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19874 (s : Reads G) : Core.Red G.1 G.2 e11966 e11978 :=
  baseFull (.red_trans e11966 e11975 e11978 (h19868 s) (h19873 s) ⟨by decide, by decide⟩)

private theorem h19875 (s : Reads G) : Core.Red G.1 G.2 e11967 e11979 :=
  baseFull (.red_app e11966 e11978 e1298 (h19874 s) ⟨by decide, by decide⟩)

private theorem h19878 (s : Reads G) : Core.Red G.1 G.2 e11979 e11980 :=
  baseFull (.red_beta e8010 e11977 e1298 e11980 (by exact plugCorrect [e1298] rfl e11977 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19879 (s : Reads G) : Core.Red G.1 G.2 e11967 e11980 :=
  baseFull (.red_trans e11967 e11979 e11980 (h19875 s) (h19878 s) ⟨by decide, by decide⟩)

private theorem h19880 (s : Reads G) : Core.Red G.1 G.2 e11968 e11981 :=
  baseFull (.red_app e11967 e11980 e7836 (h19879 s) ⟨by decide, by decide⟩)

private theorem h19881 (s : Reads G) : Core.Red G.1 G.2 e11970 e11982 :=
  baseFull (.red_app e11855 e11882 e612 (h19664 s) ⟨by decide, by decide⟩)

private theorem h19882 (s : Reads G) : Core.Red G.1 G.2 e11976 e11983 :=
  baseFull (.red_app e11970 e11982 e11872 (h19881 s) ⟨by decide, by decide⟩)

private theorem h19883 (s : Reads G) : Core.Red G.1 G.2 e11980 e11984 :=
  baseFull (.red_app e11976 e11983 e11879 (h19882 s) ⟨by decide, by decide⟩)

private theorem h19884 (s : Reads G) : Core.Red G.1 G.2 e11981 e11985 :=
  baseFull (.red_app e11980 e11984 e7836 (h19883 s) ⟨by decide, by decide⟩)

private theorem h19885 (s : Reads G) : Core.Red G.1 G.2 e11982 e11986 :=
  baseFull (.red_app e11882 e11899 e612 (h19696 s) ⟨by decide, by decide⟩)

private theorem h19892 (s : Reads G) : Core.Red G.1 G.2 e11986 e11989 :=
  baseFull (.red_beta e1 e11898 e612 e11989 (by exact plugCorrect [e612] rfl e11898 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19893 (s : Reads G) : Core.Red G.1 G.2 e11982 e11989 :=
  baseFull (.red_trans e11982 e11986 e11989 (h19885 s) (h19892 s) ⟨by decide, by decide⟩)

private theorem h19894 (s : Reads G) : Core.Red G.1 G.2 e11983 e11990 :=
  baseFull (.red_app e11982 e11989 e11872 (h19893 s) ⟨by decide, by decide⟩)

private theorem h19898 (s : Reads G) : Core.Red G.1 G.2 e11990 e11992 :=
  baseFull (.red_beta e11887 e11988 e11872 e11992 (by exact plugCorrect [e11872] rfl e11988 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19899 (s : Reads G) : Core.Red G.1 G.2 e11983 e11992 :=
  baseFull (.red_trans e11983 e11990 e11992 (h19894 s) (h19898 s) ⟨by decide, by decide⟩)

private theorem h19900 (s : Reads G) : Core.Red G.1 G.2 e11984 e11993 :=
  baseFull (.red_app e11983 e11992 e11879 (h19899 s) ⟨by decide, by decide⟩)

private theorem h19903 (s : Reads G) : Core.Red G.1 G.2 e11993 e11994 :=
  baseFull (.red_beta e11889 e11991 e11879 e11994 (by exact plugCorrect [e11879] rfl e11991 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19910 (s : Reads G) : Core.Red G.1 G.2 e11994 e11997 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e11854) (z := e11872) (s := e11912) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h19914 (s : Reads G) : Core.Red G.1 G.2 e11995 e11999 :=
  baseFull (.red_beta e2359 e8138 e11854 e11999 (by exact plugCorrect [e11854] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19915 (s : Reads G) : Core.Red G.1 G.2 e11996 e12000 :=
  baseFull (.red_app e11995 e11999 e11872 (h19914 s) ⟨by decide, by decide⟩)

private theorem h19917 (s : Reads G) : Core.Red G.1 G.2 e12000 e12001 :=
  baseFull (.red_beta e11887 e11998 e11872 e12001 (by exact plugCorrect [e11872] rfl e11998 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19918 (s : Reads G) : Core.Red G.1 G.2 e11996 e12001 :=
  baseFull (.red_trans e11996 e12000 e12001 (h19915 s) (h19917 s) ⟨by decide, by decide⟩)

private theorem h19919 (s : Reads G) : Core.Red G.1 G.2 e11997 e12002 :=
  baseFull (.red_app e11996 e12001 e11912 (h19918 s) ⟨by decide, by decide⟩)

private theorem h19921 (s : Reads G) : Core.Red G.1 G.2 e12002 e11872 :=
  baseFull (.red_beta e11921 e11872 e11912 e11872 (by exact plugCorrect [e11912] rfl e11872 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19924 (s : Reads G) : Core.Red G.1 G.2 e11872 e12003 :=
  baseFull (.red_beta e1 e1289 e9102 e12003 (by exact plugCorrect [e9102] rfl e1289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19925 (s : Reads G) : Core.Red G.1 G.2 e12002 e12003 :=
  baseFull (.red_trans e12002 e11872 e12003 (h19921 s) (h19924 s) ⟨by decide, by decide⟩)

private theorem h19926 (s : Reads G) : Core.Red G.1 G.2 e11997 e12003 :=
  baseFull (.red_trans e11997 e12002 e12003 (h19919 s) (h19925 s) ⟨by decide, by decide⟩)

private theorem h19927 (s : Reads G) : Core.Red G.1 G.2 e11994 e12003 :=
  baseFull (.red_trans e11994 e11997 e12003 (h19910 s) (h19926 s) ⟨by decide, by decide⟩)

private theorem h19928 (s : Reads G) : Core.Red G.1 G.2 e11993 e12003 :=
  baseFull (.red_trans e11993 e11994 e12003 (h19903 s) (h19927 s) ⟨by decide, by decide⟩)

private theorem h19929 (s : Reads G) : Core.Red G.1 G.2 e11984 e12003 :=
  baseFull (.red_trans e11984 e11993 e12003 (h19900 s) (h19928 s) ⟨by decide, by decide⟩)

private theorem h19930 (s : Reads G) : Core.Red G.1 G.2 e11985 e12004 :=
  baseFull (.red_app e11984 e12003 e7836 (h19929 s) ⟨by decide, by decide⟩)

private theorem h19932 (s : Reads G) : Core.Red G.1 G.2 e12004 e9102 :=
  baseFull (.red_beta e1288 e9102 e7836 e9102 (by exact plugCorrect [e7836] rfl e9102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19933 (s : Reads G) : Core.Red G.1 G.2 e11985 e9102 :=
  baseFull (.red_trans e11985 e12004 e9102 (h19930 s) (h19932 s) ⟨by decide, by decide⟩)

private theorem h19934 (s : Reads G) : Core.DefEq G.1 G.2 e11985 e9102 true :=
  baseFull (.defeq_red e11985 e9102 e9102 true true false (h19933 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e9102 [] (Spine.spine_head e9102 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19935 (s : Reads G) : Core.DefEq G.1 G.2 e11981 e9102 true :=
  baseFull (.defeq_red e11981 e11985 e9102 true true true (h19884 s) (fun _ => h19934 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19936 (s : Reads G) : Core.DefEq G.1 G.2 e11968 e9102 true :=
  baseFull (.defeq_red e11968 e11981 e9102 true true true (h19880 s) (fun _ => h19935 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19937 (s : Reads G) : Core.DefEq G.1 G.2 e11964 e9102 true :=
  baseFull (.defeq_red e11964 e11968 e9102 true true true (h19856 s) (fun _ => h19936 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19938 (s : Reads G) : Core.DefEq G.1 G.2 e11959 e9102 true :=
  baseFull (.defeq_red e11959 e11964 e9102 true true true (h19852 s) (fun _ => h19937 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19939 (s : Reads G) : Core.DefEq G.1 G.2 e11958 e9102 true :=
  baseFull (.defeq_red e11958 e11959 e9102 true true true (h19843 s) (fun _ => h19938 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19940 (s : Reads G) : Core.DefEq G.1 G.2 e11956 e9102 true :=
  baseFull (.defeq_red e11956 e11958 e9102 true true true (h19842 s) (fun _ => h19939 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19941 (s : Reads G) : Core.DefEq G.1 G.2 e11957 e11623 true :=
  baseFull (.defeq_app_ev e32 e11956 e32 e9102 e11957 e11623 true true (fun h => (h rfl).elim) (fun _ => h19940 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]), (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h19942 (s : Reads G) : Core.DefEq G.1 G.2 e11886 e11623 true :=
  baseFull (.defeq_red e11886 e11957 e11623 true true true (h19841 s) (fun _ => h19941 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19943 (s : Reads G) : Core.DefEq G.1 G.2 e11881 e11623 true :=
  baseFull (.defeq_red e11881 e11886 e11623 true true true (h19668 s) (fun _ => h19942 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19944 (s : Reads G) : Core.DefEq G.1 G.2 e11850 e11623 true :=
  baseFull (.defeq_red e11850 e11881 e11623 true true true (h19663 s) (fun _ => h19943 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19945 (s : Reads G) : Core.DefEq G.1 G.2 e11845 e11623 true :=
  baseFull (.defeq_red e11845 e11850 e11623 true true true (h19608 s) (fun _ => h19944 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19946 (s : Reads G) : Core.DefEq G.1 G.2 e11839 e11623 true :=
  baseFull (.defeq_red e11839 e11845 e11623 true true true (h19603 s) (fun _ => h19945 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19947 (s : Reads G) : Core.DefEq G.1 G.2 e11838 e11623 true :=
  baseFull (.defeq_red e11838 e11839 e11623 true true true (h19590 s) (fun _ => h19946 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19948 (s : Reads G) : Core.DefEq G.1 G.2 e11837 e11623 true :=
  baseFull (.defeq_red e11837 e11838 e11623 true true true (h19589 s) (fun _ => h19947 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19949 (s : Reads G) : Core.DefEq G.1 G.2 e11836 e11623 true :=
  baseFull (.defeq_red e11836 e11837 e11623 true true true (h19588 s) (fun _ => h19948 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19950 (s : Reads G) : Core.DefEq G.1 G.2 e11835 e11623 true :=
  baseFull (.defeq_red e11835 e11836 e11623 true true true (h19587 s) (fun _ => h19949 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19951 (s : Reads G) : Core.DefEq G.1 G.2 e11831 e11623 true :=
  baseFull (.defeq_red e11831 e11835 e11623 true true true (h19586 s) (fun _ => h19950 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h19952 (s : Reads G) : Core.DefEq G.1 G.2 e11829 e11623 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e11829 e11623 e11623 e11623 [e9102,e1318] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h19951 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]) (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h19953 (s : Reads G) : Core.DefEq G.1 G.2 e11827 e11623 false :=
  baseFull (.defeq_red e11827 e11829 e11623 false false true (h19573 s) (fun _ => h19952 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19954 (s : Reads G) : Core.DefEq G.1 G.2 e11825 e11623 false :=
  baseFull (.defeq_red e11825 e11827 e11623 false false true (h19571 s) (fun _ => h19953 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19955 (s : Reads G) : Core.DefEq G.1 G.2 e11823 e11623 false :=
  baseFull (.defeq_red e11823 e11825 e11623 false false true (h19569 s) (fun _ => h19954 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19956 (s : Reads G) : Core.DefEq G.1 G.2 e11817 e11623 false :=
  baseFull (.defeq_red e11817 e11823 e11623 false false true (h19567 s) (fun _ => h19955 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19957 (s : Reads G) : Core.DefEq G.1 G.2 e11815 e11623 false :=
  baseFull (.defeq_red e11815 e11817 e11623 false false true (h19555 s) (fun _ => h19956 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19958 (s : Reads G) : Core.DefEq G.1 G.2 e11685 e11623 false :=
  baseFull (.defeq_red e11685 e11815 e11623 false false true (h19553 s) (fun _ => h19957 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19963 (s : Reads G) : Core.DefEq G.1 G.2 e11813 e11812 false :=
  baseFull (.defeq_app e10576 e11685 e10576 e11623 false false (fun h => (h rfl).elim) (fun _ => h19958 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6135,e11685]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6135,e11623]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h19964 (s : Reads G) : Core.DefEq G.1 G.2 e11810 e11812 false :=
  baseFull (.defeq_red e11810 e11813 e11812 false false true (h19551 s) (fun _ => h19963 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19965 (s : Reads G) : Core.DefEq G.1 G.2 e11812 e11810 false :=
  baseFull (.defeq_symm e11812 e11810 false false (h19964 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19966 (s : Reads G) : Core.DefEq G.1 G.2 e11811 e11810 false :=
  baseFull (.defeq_red e11811 e11812 e11810 false false true (h19550 s) (fun _ => h19965 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19967 (s : Reads G) : Core.DefEq G.1 G.2 e11808 e11810 false :=
  baseFull (.defeq_red e11808 e11811 e11810 false false true (h19549 s) (fun _ => h19966 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19968 (s : Reads G) : Core.DefEq G.1 G.2 e11810 e11808 false :=
  baseFull (.defeq_symm e11810 e11808 false false (h19967 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19969 (s : Reads G) : Core.DefEq G.1 G.2 e11809 e11808 false :=
  baseFull (.defeq_red e11809 e11810 e11808 false false true (h19548 s) (fun _ => h19968 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19970 (s : Reads G) : Core.DefEq G.1 G.2 e11686 e11808 false :=
  baseFull (.defeq_red e11686 e11809 e11808 false false true (h19547 s) (fun _ => h19969 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19971 (s : Reads G) : Core.DefEq G.1 G.2 e11808 e11686 false :=
  baseFull (.defeq_symm e11808 e11686 false false (h19970 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19972 (s : Reads G) : Core.DefEq G.1 G.2 e11624 e11686 false :=
  baseFull (.defeq_red e11624 e11808 e11686 false false true (h19546 s) (fun _ => h19971 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h19974 (s : Reads G) : Core.Check G.1 G.2 e11657 e11682 :=
  baseFull (.check_app_open e11656 e11636 e11687 e11686 e11682 e11624 e11682 (h19544 s) (.inl rfl) (h19545 s) (fun _ => h19972 s) trivial (by exact plugCorrect [e11636] rfl e11682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19976 (s : Reads G) : Core.Check G.1 G.2 e11658 e1 :=
  baseFull (.check_app e11645 e11657 e11683 e11682 e1 e11682 e1 (h19233 s) (.inl rfl) (h19974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11657] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19978 (s : Reads G) : Core.Check G.1 G.2 e11647 e11650 :=
  baseFull (.check_lam e9958 e11646 e11658 e1 e1 e9 8 Level.zero (by decide) (by exact plugCorrect [e11655] rfl e11646 0 (by decide)) (h19116 s) (.inl rfl) (h19976 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19980 (s : Reads G) : Core.Check G.1 G.2 e11648 e11652 :=
  baseFull (.check_app e9996 e11647 e11653 e11650 e11652 e11650 e11652 (h19139 s) (.inl rfl) (h19978 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11647] rfl e11652 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19982 (s : Reads G) : Core.Check G.1 G.2 e9974 e9 :=
  baseFull (.check_app e193 e9958 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h19116 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9958] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19985 (s : Reads G) : Core.Check G.1 G.2 e9975 e11651 :=
  baseFull (.check_lam e9974 e6135 e6135 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e12005] rfl e6135 0 (by decide)) (h19982 s) (.inl rfl) (h5172 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19987 (s : Reads G) : Core.Check G.1 G.2 e11649 e1 :=
  baseFull (.check_app e11648 e9975 e11652 e11651 e1 e11651 e1 (h19980 s) (.inl rfl) (h19985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9975] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19989 (s : Reads G) : Core.Check G.1 G.2 e11642 e12006 :=
  baseFull (.check_lam e11625 e11641 e11649 e1 e1 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e11643] rfl e11641 0 (by decide)) (h19101 s) (.inl rfl) (h19987 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h19991 (s : Reads G) : Core.Check G.1 G.2 e11635 e12007 :=
  baseFull (.check_lam e11624 e11634 e11642 e12006 e12006 e9 6 Level.zero (by decide) (by exact plugCorrect [e11636] rfl e11634 0 (by decide)) (h19085 s) (.inl rfl) (h19989 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20002 (s : Reads G) : Core.Check G.1 G.2 e11493 e12010 :=
  baseFull (.check_lam e1 e11492 e11635 e12007 e12009 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9102] rfl e11492 0 (by decide)) (h1 s) (.inl rfl) (h19991 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20021 (s : Reads G) : Core.Red G.1 G.2 e12011 e12015 :=
  baseFull (.red_beta e1 e10163 e11623 e12015 (by exact plugCorrect [e11623] rfl e10163 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20022 (s : Reads G) : Core.Red G.1 G.2 e12014 e12016 :=
  baseFull (.red_app e12011 e12015 e11636 (h20021 s) ⟨by decide, by decide⟩)

private theorem h20023 (s : Reads G) : Core.Red G.1 G.2 e12016 e12006 :=
  baseFull (.red_beta e11624 e12006 e11636 e12006 (by exact plugCorrect [e11636] rfl e12006 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20024 (s : Reads G) : Core.Red G.1 G.2 e12014 e12006 :=
  baseFull (.red_trans e12014 e12016 e12006 (h20022 s) (h20023 s) ⟨by decide, by decide⟩)

private theorem h20027 (s : Reads G) : Core.DefEq G.1 G.2 e12014 e12006 true :=
  baseFull (.defeq_red e12014 e12006 e12006 true true false (h20024 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12006 [] (Spine.spine_head e12006 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20028 (s : Reads G) : Core.DefEq G.1 G.2 e12006 e12014 true :=
  baseFull (.defeq_symm e12006 e12014 true true (h20027 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20029 (s : Reads G) : Core.DefEq G.1 G.2 e12007 e12013 true :=
  baseFull (.defeq_pi e11624 e11624 e12006 e12012 e12006 e12014 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e11636] rfl e12006 0 (by decide)) (by exact plugCorrect [e11636] rfl e12012 0 (by decide)) (fun _ => h20028 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20030 (s : Reads G) : Core.DefEq G.1 G.2 e12010 e10279 true :=
  baseFull (.defeq_pi e1 e1 e12009 e10278 e12007 e12013 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e9102] rfl e12009 0 (by decide)) (by exact plugCorrect [e9102] rfl e10278 0 (by decide)) (fun _ => h20029 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20032 (s : Reads G) : Core.Check G.1 G.2 e11502 e11560 :=
  baseFull (.check_app e11501 e11493 e11622 e10279 e11560 e12010 e11560 (h19060 s) (.inl rfl) (h20002 s) (fun _ => h20030 s) (by exact plugCorrect [e11493] rfl e11560 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20037 (s : Reads G) : Core.Red G.1 G.2 e10286 e12018 :=
  baseFull (.red_beta e1 e10163 e612 e12018 (by exact plugCorrect [e612] rfl e10163 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20038 (s : Reads G) : Core.Red G.1 G.2 e11560 e12019 :=
  baseFull (.red_app e10286 e12018 e11500 (h20037 s) ⟨by decide, by decide⟩)

private theorem h20040 (s : Reads G) : Core.Red G.1 G.2 e12019 e12017 :=
  baseFull (.red_beta e10218 e12017 e11500 e12017 (by exact plugCorrect [e11500] rfl e12017 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20041 (s : Reads G) : Core.Red G.1 G.2 e11560 e12017 :=
  baseFull (.red_trans e11560 e12019 e12017 (h20038 s) (h20040 s) ⟨by decide, by decide⟩)

private theorem h20042 (s : Reads G) : Core.Check G.1 G.2 e11503 e1 :=
  baseFull (.check_app e11502 e7836 e11560 e10451 e1 e7486 e1 (h20032 s) (.inr (h20041 s)) (h16382 s) (fun _ => h16446 s) (by exact plugCorrect [e7836] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20069 (s : Reads G) : Core.Check G.1 G.2 e12020 e11688 :=
  baseFull (.check_app e11626 e8793 e11689 e8782 e11688 e8782 e11688 (h19247 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e11688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20070 (s : Reads G) : Core.Check G.1 G.2 e12039 e11687 :=
  baseFull (.check_app e12020 e11655 e11688 e9958 e11687 e9958 e11687 (h20069 s) (.inl rfl) (h19542 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11655] rfl e11687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20071 (s : Reads G) : Core.Check G.1 G.2 e12040 e11682 :=
  baseFull (.check_app_open e12039 e11636 e11687 e11686 e11682 e11624 e11682 (h20070 s) (.inl rfl) (h19545 s) (fun _ => h19972 s) trivial (by exact plugCorrect [e11636] rfl e11682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20073 (s : Reads G) : Core.Check G.1 G.2 e12041 e1 :=
  baseFull (.check_app e11645 e12040 e11683 e11682 e1 e11682 e1 (h19233 s) (.inl rfl) (h20071 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12040] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20074 (s : Reads G) : Core.Check G.1 G.2 e12036 e11650 :=
  baseFull (.check_lam e9958 e12035 e12041 e1 e1 e9 8 Level.zero (by decide) (by exact plugCorrect [e11655] rfl e12035 0 (by decide)) (h19116 s) (.inl rfl) (h20073 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20076 (s : Reads G) : Core.Check G.1 G.2 e12037 e11652 :=
  baseFull (.check_app e9996 e12036 e11653 e11650 e11652 e11650 e11652 (h19139 s) (.inl rfl) (h20074 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12036] rfl e11652 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20077 (s : Reads G) : Core.Check G.1 G.2 e12038 e1 :=
  baseFull (.check_app e12037 e9975 e11652 e11651 e1 e11651 e1 (h20076 s) (.inl rfl) (h19985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9975] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20078 (s : Reads G) : Core.Check G.1 G.2 e12034 e12006 :=
  baseFull (.check_lam e11625 e12033 e12038 e1 e1 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e11643] rfl e12033 0 (by decide)) (h19101 s) (.inl rfl) (h20077 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20079 (s : Reads G) : Core.Check G.1 G.2 e12028 e12007 :=
  baseFull (.check_lam e11624 e12027 e12034 e12006 e12006 e9 6 Level.zero (by decide) (by exact plugCorrect [e11636] rfl e12027 0 (by decide)) (h19085 s) (.inl rfl) (h20078 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20080 (s : Reads G) : Core.Check G.1 G.2 e10180 e12010 :=
  baseFull (.check_lam e1 e10179 e12028 e12007 e12009 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e9102] rfl e10179 0 (by decide)) (h1 s) (.inl rfl) (h20079 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20082 (s : Reads G) : Core.Check G.1 G.2 e11504 e11560 :=
  baseFull (.check_app e11501 e10180 e11622 e10279 e11560 e12010 e11560 (h19060 s) (.inl rfl) (h20080 s) (fun _ => h20030 s) (by exact plugCorrect [e10180] rfl e11560 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20083 (s : Reads G) : Core.Check G.1 G.2 e11505 e1 :=
  baseFull (.check_app e11504 e7836 e11560 e10451 e1 e7486 e1 (h20082 s) (.inr (h20041 s)) (h16382 s) (fun _ => h16446 s) (by exact plugCorrect [e7836] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20084 (s : Reads G) : Core.DefEq G.1 G.2 e11496 e11499 true :=
  baseFull (.defeq_lam e10218 e10218 e11495 e11498 e11503 e11505 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e11500] rfl e11495 0 (by decide)) (by exact plugCorrect [e11500] rfl e11498 0 (by decide)) (fun _ => h19012 s) ⟨e1,e1,false,(fun _ => h20042 s),(fun _ => h20083 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h20085 (s : Reads G) : Core.Check G.1 G.2 e10218 e9 :=
  baseFull (.check_app e8989 e612 e28 e1 e9 e1 e9 (h12773 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20087 (s : Reads G) : Core.Check G.1 G.2 e11496 e12042 :=
  baseFull (.check_lam e10218 e11495 e11503 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e11500] rfl e11495 0 (by decide)) (h20085 s) (.inl rfl) (h20042 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20088 (s : Reads G) : Core.Check G.1 G.2 e11499 e12042 :=
  baseFull (.check_lam e10218 e11498 e11505 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e11500] rfl e11498 0 (by decide)) (h20085 s) (.inl rfl) (h20083 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h20089 (s : Reads G) : Core.DefEq G.1 G.2 e11481 e11471 true :=
  baseFull (.defeq_lam e1 e1 e11480 e11470 e11496 e11499 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6135] rfl e11480 0 (by decide)) (by exact plugCorrect [e6135] rfl e11470 0 (by decide)) (fun _ => h20084 s) ⟨e12042,e12042,false,(fun _ => h20087 s),(fun _ => h20088 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h20090 (s : Reads G) : Core.DefEq G.1 G.2 e11457 e11471 true :=
  baseFull (.defeq_red e11457 e11481 e11471 true true true (h18763 s) (fun _ => h20089 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20091 (s : Reads G) : Core.DefEq G.1 G.2 e11471 e11457 true :=
  baseFull (.defeq_symm e11471 e11457 true true (h20090 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20092 (s : Reads G) : Core.DefEq G.1 G.2 e11459 e11457 true :=
  baseFull (.defeq_red e11459 e11471 e11457 true true true (h18747 s) (fun _ => h20091 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20093 (s : Reads G) : Core.DefEq G.1 G.2 e9828 e11457 true :=
  baseFull (.defeq_red e9828 e11459 e11457 true true true (h18725 s) (fun _ => h20092 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20094 (s : Reads G) : Core.DefEq G.1 G.2 e11457 e9828 true :=
  baseFull (.defeq_symm e11457 e9828 true true (h20093 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20095 (s : Reads G) : Core.DefEq G.1 G.2 e11283 e9828 true :=
  baseFull (.defeq_red e11283 e11457 e9828 true true true (h18723 s) (fun _ => h20094 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h20102 (s : Reads G) : Core.DefEq G.1 G.2 e11284 e9829 true :=
  baseFull (.defeq_app e9806 e11283 e9806 e9828 true true (fun h => (h rfl).elim) (fun _ => h20095 s) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9804,e7486,e11283]) s.elim82 s.plain82) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9804,e7486,e9828]) s.elim82 s.plain82) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20107 (s : Reads G) : Core.DefEq G.1 G.2 e11285 e9830 true :=
  baseFull (.defeq_app e11284 e7836 e9829 e7836 true true (fun _ => h20102 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9804,e7486,e11283,e7836]) s.elim82 s.plain82) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e9804,e7486,e9828,e7836]) s.elim82 s.plain82) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20108 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11286 2 :=
  baseFull (.normal_partial_rec e11286 2 3 3 0 0 [(Level.succ Level.zero)] [e9802,e11285] (.inr rfl) (Spine.spine_app _ e11285 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))) s.partKind3 s.partPriv3 s.partData3_3_0 (by decide))

private theorem h20109 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9831 2 :=
  baseFull (.normal_partial_rec e9831 2 3 3 0 0 [(Level.succ Level.zero)] [e9802,e9830] (.inr rfl) (Spine.spine_app _ e9830 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))) s.partKind3 s.partPriv3 s.partData3_3_0 (by decide))

private theorem h20110 (s : Reads G) : Core.DefEq G.1 G.2 e11286 e9831 true :=
  baseFull (.defeq_app_ev e9803 e11285 e9803 e9830 e11286 e9831 true true (fun h => (h rfl).elim) (fun _ => h20107 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h20108 s), (fun _ => h20109 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h20154 (s : Reads G) : Core.Red G.1 G.2 e12050 e12067 :=
  baseFull (.red_app e11253 e11324 e6137 (h18468 s) ⟨by decide, by decide⟩)

private theorem h20155 (s : Reads G) : Core.Red G.1 G.2 e12061 e12068 :=
  baseFull (.red_app e12050 e12067 e12060 (h20154 s) ⟨by decide, by decide⟩)

private theorem h20156 (s : Reads G) : Core.Red G.1 G.2 e12055 e12069 :=
  baseFull (.red_app e9650 e10099 e6137 (h15562 s) ⟨by decide, by decide⟩)

private theorem h20157 (s : Reads G) : Core.Red G.1 G.2 e12064 e12070 :=
  baseFull (.red_app e12055 e12069 e12060 (h20156 s) ⟨by decide, by decide⟩)

private theorem h20158 (s : Reads G) : Core.Red G.1 G.2 e12069 e12071 :=
  baseFull (.red_app e10099 e10146 e6137 (h15649 s) ⟨by decide, by decide⟩)

private theorem h20179 (s : Reads G) : Core.Red G.1 G.2 e12071 e12080 :=
  baseFull (.red_beta e1 e10145 e6137 e12080 (by exact plugCorrect [e6137] rfl e10145 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20180 (s : Reads G) : Core.Red G.1 G.2 e12069 e12080 :=
  baseFull (.red_trans e12069 e12071 e12080 (h20158 s) (h20179 s) ⟨by decide, by decide⟩)

private theorem h20181 (s : Reads G) : Core.Red G.1 G.2 e12070 e12081 :=
  baseFull (.red_app e12069 e12080 e12060 (h20180 s) ⟨by decide, by decide⟩)

private theorem h20189 (s : Reads G) : Core.Red G.1 G.2 e12081 e12084 :=
  baseFull (.red_beta e12072 e12079 e12060 e12084 (by exact plugCorrect [e12060] rfl e12079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20190 (s : Reads G) : Core.Red G.1 G.2 e12070 e12084 :=
  baseFull (.red_trans e12070 e12081 e12084 (h20181 s) (h20189 s) ⟨by decide, by decide⟩)

private theorem h20191 (s : Reads G) : Core.Red G.1 G.2 e12067 e12085 :=
  baseFull (.red_app e11324 e11345 e6137 (h18507 s) ⟨by decide, by decide⟩)

private theorem h20198 (s : Reads G) : Core.Red G.1 G.2 e12085 e12090 :=
  baseFull (.red_beta e1 e11344 e6137 e12090 (by exact plugCorrect [e6137] rfl e11344 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20199 (s : Reads G) : Core.Red G.1 G.2 e12067 e12090 :=
  baseFull (.red_trans e12067 e12085 e12090 (h20191 s) (h20198 s) ⟨by decide, by decide⟩)

private theorem h20200 (s : Reads G) : Core.Red G.1 G.2 e12068 e12091 :=
  baseFull (.red_app e12067 e12090 e12060 (h20199 s) ⟨by decide, by decide⟩)

private theorem h20205 (s : Reads G) : Core.Red G.1 G.2 e12091 e12094 :=
  baseFull (.red_beta e12072 e12089 e12060 e12094 (by exact plugCorrect [e12060] rfl e12089 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20206 (s : Reads G) : Core.Red G.1 G.2 e12068 e12094 :=
  baseFull (.red_trans e12068 e12091 e12094 (h20200 s) (h20205 s) ⟨by decide, by decide⟩)

private theorem h20294 (s : Reads G) : Core.Red G.1 G.2 e12097 e12149 :=
  baseFull (.red_app e1664 e10203 e6837 (h15770 s) ⟨by decide, by decide⟩)

private theorem h20295 (s : Reads G) : Core.Red G.1 G.2 e12101 e12150 :=
  baseFull (.red_app e12097 e12149 e12100 (h20294 s) ⟨by decide, by decide⟩)

private theorem h20296 (s : Reads G) : Core.Red G.1 G.2 e12102 e12151 :=
  baseFull (.red_app e12101 e12150 e6137 (h20295 s) ⟨by decide, by decide⟩)

private theorem h20297 (s : Reads G) : Core.Red G.1 G.2 e12144 e12152 :=
  baseFull (.red_app e12102 e12151 e12143 (h20296 s) ⟨by decide, by decide⟩)

private theorem h20298 (s : Reads G) : Core.Red G.1 G.2 e12145 e12153 :=
  baseFull (.red_app e12144 e12152 e12126 (h20297 s) ⟨by decide, by decide⟩)

private theorem h20299 (s : Reads G) : Core.Red G.1 G.2 e12146 e12154 :=
  baseFull (.red_app e12145 e12153 e12060 (h20298 s) ⟨by decide, by decide⟩)

private theorem h20300 (s : Reads G) : Core.Red G.1 G.2 e12147 e12155 :=
  baseFull (.red_app e12144 e12152 e12139 (h20297 s) ⟨by decide, by decide⟩)

private theorem h20301 (s : Reads G) : Core.Red G.1 G.2 e12148 e12156 :=
  baseFull (.red_app e12147 e12155 e12060 (h20300 s) ⟨by decide, by decide⟩)

private theorem h20435 (s : Reads G) : Core.Red G.1 G.2 e12149 e12221 :=
  baseFull (.red_beta e1 e10202 e6837 e12221 (by exact plugCorrect [e6837] rfl e10202 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20436 (s : Reads G) : Core.Red G.1 G.2 e12150 e12222 :=
  baseFull (.red_app e12149 e12221 e12100 (h20435 s) ⟨by decide, by decide⟩)

private theorem h20479 (s : Reads G) : Core.Red G.1 G.2 e12222 e12243 :=
  baseFull (.red_beta e12158 e12220 e12100 e12243 (by exact plugCorrect [e12100] rfl e12220 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20480 (s : Reads G) : Core.Red G.1 G.2 e12150 e12243 :=
  baseFull (.red_trans e12150 e12222 e12243 (h20436 s) (h20479 s) ⟨by decide, by decide⟩)

private theorem h20481 (s : Reads G) : Core.Red G.1 G.2 e12151 e12244 :=
  baseFull (.red_app e12150 e12243 e6137 (h20480 s) ⟨by decide, by decide⟩)

private theorem h20495 (s : Reads G) : Core.Red G.1 G.2 e12244 e12250 :=
  baseFull (.red_beta e1 e12242 e6137 e12250 (by exact plugCorrect [e6137] rfl e12242 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20496 (s : Reads G) : Core.Red G.1 G.2 e12151 e12250 :=
  baseFull (.red_trans e12151 e12244 e12250 (h20481 s) (h20495 s) ⟨by decide, by decide⟩)

private theorem h20497 (s : Reads G) : Core.Red G.1 G.2 e12152 e12251 :=
  baseFull (.red_app e12151 e12250 e12143 (h20496 s) ⟨by decide, by decide⟩)

private theorem h20503 (s : Reads G) : Core.Red G.1 G.2 e12251 e12253 :=
  baseFull (.red_beta e12096 e12249 e12143 e12253 (by exact plugCorrect [e12143] rfl e12249 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20504 (s : Reads G) : Core.Red G.1 G.2 e12152 e12253 :=
  baseFull (.red_trans e12152 e12251 e12253 (h20497 s) (h20503 s) ⟨by decide, by decide⟩)

private theorem h20505 (s : Reads G) : Core.Red G.1 G.2 e12155 e12254 :=
  baseFull (.red_app e12152 e12253 e12139 (h20504 s) ⟨by decide, by decide⟩)

private theorem h20520 (s : Reads G) : Core.Red G.1 G.2 e12254 e12260 :=
  baseFull (.red_beta e12226 e12252 e12139 e12260 (by exact plugCorrect [e12139] rfl e12252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20521 (s : Reads G) : Core.Red G.1 G.2 e12155 e12260 :=
  baseFull (.red_trans e12155 e12254 e12260 (h20505 s) (h20520 s) ⟨by decide, by decide⟩)

private theorem h20522 (s : Reads G) : Core.Red G.1 G.2 e12156 e12261 :=
  baseFull (.red_app e12155 e12260 e12060 (h20521 s) ⟨by decide, by decide⟩)

private theorem h20523 (s : Reads G) : Core.Red G.1 G.2 e12153 e12262 :=
  baseFull (.red_app e12152 e12253 e12126 (h20504 s) ⟨by decide, by decide⟩)

private theorem h20538 (s : Reads G) : Core.Red G.1 G.2 e12262 e12268 :=
  baseFull (.red_beta e12226 e12252 e12126 e12268 (by exact plugCorrect [e12126] rfl e12252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20539 (s : Reads G) : Core.Red G.1 G.2 e12153 e12268 :=
  baseFull (.red_trans e12153 e12262 e12268 (h20523 s) (h20538 s) ⟨by decide, by decide⟩)

private theorem h20540 (s : Reads G) : Core.Red G.1 G.2 e12154 e12269 :=
  baseFull (.red_app e12153 e12268 e12060 (h20539 s) ⟨by decide, by decide⟩)

private theorem h20541 (s : Reads G) : Core.Red G.1 G.2 e12231 e12270 :=
  baseFull (.red_app e7988 e8059 e12230 (h10384 s) ⟨by decide, by decide⟩)

private theorem h20542 (s : Reads G) : Core.Red G.1 G.2 e12245 e12271 :=
  baseFull (.red_app e12231 e12270 e6137 (h20541 s) ⟨by decide, by decide⟩)

private theorem h20543 (s : Reads G) : Core.Red G.1 G.2 e12246 e12272 :=
  baseFull (.red_app e12245 e12271 e12237 (h20542 s) ⟨by decide, by decide⟩)

private theorem h20544 (s : Reads G) : Core.Red G.1 G.2 e12267 e12273 :=
  baseFull (.red_app e12246 e12272 e12266 (h20543 s) ⟨by decide, by decide⟩)

private theorem h20545 (s : Reads G) : Core.Red G.1 G.2 e12268 e12274 :=
  baseFull (.red_app e12267 e12273 e12143 (h20544 s) ⟨by decide, by decide⟩)

private theorem h20546 (s : Reads G) : Core.Red G.1 G.2 e12269 e12275 :=
  baseFull (.red_app e12268 e12274 e12060 (h20545 s) ⟨by decide, by decide⟩)

private theorem h20547 (s : Reads G) : Core.Red G.1 G.2 e12259 e12276 :=
  baseFull (.red_app e12246 e12272 e12258 (h20543 s) ⟨by decide, by decide⟩)

private theorem h20548 (s : Reads G) : Core.Red G.1 G.2 e12260 e12277 :=
  baseFull (.red_app e12259 e12276 e12143 (h20547 s) ⟨by decide, by decide⟩)

private theorem h20549 (s : Reads G) : Core.Red G.1 G.2 e12261 e12278 :=
  baseFull (.red_app e12260 e12277 e12060 (h20548 s) ⟨by decide, by decide⟩)

private theorem h20577 (s : Reads G) : Core.Red G.1 G.2 e12270 e12291 :=
  baseFull (.red_beta e2359 e8058 e12230 e12291 (by exact plugCorrect [e12230] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20578 (s : Reads G) : Core.Red G.1 G.2 e12271 e12292 :=
  baseFull (.red_app e12270 e12291 e6137 (h20577 s) ⟨by decide, by decide⟩)

private theorem h20585 (s : Reads G) : Core.Red G.1 G.2 e12292 e12295 :=
  baseFull (.red_beta e1 e12290 e6137 e12295 (by exact plugCorrect [e6137] rfl e12290 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20586 (s : Reads G) : Core.Red G.1 G.2 e12271 e12295 :=
  baseFull (.red_trans e12271 e12292 e12295 (h20578 s) (h20585 s) ⟨by decide, by decide⟩)

private theorem h20587 (s : Reads G) : Core.Red G.1 G.2 e12272 e12296 :=
  baseFull (.red_app e12271 e12295 e12237 (h20586 s) ⟨by decide, by decide⟩)

private theorem h20598 (s : Reads G) : Core.Red G.1 G.2 e12296 e12300 :=
  baseFull (.red_beta e12279 e12294 e12237 e12300 (by exact plugCorrect [e12237] rfl e12294 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20599 (s : Reads G) : Core.Red G.1 G.2 e12272 e12300 :=
  baseFull (.red_trans e12272 e12296 e12300 (h20587 s) (h20598 s) ⟨by decide, by decide⟩)

private theorem h20600 (s : Reads G) : Core.Red G.1 G.2 e12276 e12301 :=
  baseFull (.red_app e12272 e12300 e12258 (h20599 s) ⟨by decide, by decide⟩)

private theorem h20613 (s : Reads G) : Core.Red G.1 G.2 e12301 e12306 :=
  baseFull (.red_beta e12281 e12299 e12258 e12306 (by exact plugCorrect [e12258] rfl e12299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20629 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6135 true :=
  baseFull (.stuck_fvar e6135 e1 4 [] (by decide) (Spine.spine_head e6135 (fun _ _ h => nomatch h)))

private theorem h20630 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6137 false :=
  baseFull (.stuck_succ 2 e6135 e6135 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h20629 s))

private theorem h20631 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6137 e6135 :=
  baseFull (.nat_safe_stuck e32 e6135 (h20630 s) ⟨by decide, by decide⟩)

private theorem h20632 (s : Reads G) : Core.Red G.1 G.2 e12306 e12310 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e12230) (z := e12237) (s := e12304) (mj := e6137) (ts := []) (x := e6135) (safe := e6135) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h20631 s)

private theorem h20653 (s : Reads G) : Core.Red G.1 G.2 e12307 e12320 :=
  baseFull (.red_beta e2359 e7918 e12230 e12320 (by exact plugCorrect [e12230] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20654 (s : Reads G) : Core.Red G.1 G.2 e12308 e12321 :=
  baseFull (.red_app e12307 e12320 e12237 (h20653 s) ⟨by decide, by decide⟩)

private theorem h20668 (s : Reads G) : Core.Red G.1 G.2 e12321 e12326 :=
  baseFull (.red_beta e12279 e12319 e12237 e12326 (by exact plugCorrect [e12237] rfl e12319 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20669 (s : Reads G) : Core.Red G.1 G.2 e12308 e12326 :=
  baseFull (.red_trans e12308 e12321 e12326 (h20654 s) (h20668 s) ⟨by decide, by decide⟩)

private theorem h20670 (s : Reads G) : Core.Red G.1 G.2 e12309 e12327 :=
  baseFull (.red_app e12308 e12326 e12304 (h20669 s) ⟨by decide, by decide⟩)

private theorem h20681 (s : Reads G) : Core.Red G.1 G.2 e12327 e12331 :=
  baseFull (.red_beta e12313 e12325 e12304 e12331 (by exact plugCorrect [e12304] rfl e12325 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20682 (s : Reads G) : Core.Red G.1 G.2 e12309 e12331 :=
  baseFull (.red_trans e12309 e12327 e12331 (h20670 s) (h20681 s) ⟨by decide, by decide⟩)

private theorem h20683 (s : Reads G) : Core.Red G.1 G.2 e12310 e12332 :=
  baseFull (.red_app e12309 e12331 e6135 (h20682 s) ⟨by decide, by decide⟩)

private theorem h20689 (s : Reads G) : Core.Red G.1 G.2 e12332 e12335 :=
  baseFull (.red_beta e1 e12330 e6135 e12335 (by exact plugCorrect [e6135] rfl e12330 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20695 (s : Reads G) : Core.Red G.1 G.2 e12333 e12338 :=
  baseFull (.red_beta e1 e12303 e6135 e12338 (by exact plugCorrect [e6135] rfl e12303 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20696 (s : Reads G) : Core.Red G.1 G.2 e12335 e12339 :=
  baseFull (.red_app e12333 e12338 e12334 (h20695 s) ⟨by decide, by decide⟩)

private theorem h20698 (s : Reads G) : Core.Red G.1 G.2 e12339 e12337 :=
  baseFull (.red_beta e12336 e12337 e12334 e12337 (by exact plugCorrect [e12334] rfl e12337 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20705 (s : Reads G) : Core.Red G.1 G.2 e12337 e12342 :=
  baseFull (.red_beta e1 e12257 e6135 e12342 (by exact plugCorrect [e6135] rfl e12257 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20706 (s : Reads G) : Core.Red G.1 G.2 e12339 e12342 :=
  baseFull (.red_trans e12339 e12337 e12342 (h20698 s) (h20705 s) ⟨by decide, by decide⟩)

private theorem h20707 (s : Reads G) : Core.Red G.1 G.2 e12335 e12342 :=
  baseFull (.red_trans e12335 e12339 e12342 (h20696 s) (h20706 s) ⟨by decide, by decide⟩)

private theorem h20708 (s : Reads G) : Core.Red G.1 G.2 e12332 e12342 :=
  baseFull (.red_trans e12332 e12335 e12342 (h20689 s) (h20707 s) ⟨by decide, by decide⟩)

private theorem h20709 (s : Reads G) : Core.Red G.1 G.2 e12310 e12342 :=
  baseFull (.red_trans e12310 e12332 e12342 (h20683 s) (h20708 s) ⟨by decide, by decide⟩)

private theorem h20710 (s : Reads G) : Core.Red G.1 G.2 e12306 e12342 :=
  baseFull (.red_trans e12306 e12310 e12342 (h20632 s) (h20709 s) ⟨by decide, by decide⟩)

private theorem h20711 (s : Reads G) : Core.Red G.1 G.2 e12301 e12342 :=
  baseFull (.red_trans e12301 e12306 e12342 (h20613 s) (h20710 s) ⟨by decide, by decide⟩)

private theorem h20712 (s : Reads G) : Core.Red G.1 G.2 e12276 e12342 :=
  baseFull (.red_trans e12276 e12301 e12342 (h20600 s) (h20711 s) ⟨by decide, by decide⟩)

private theorem h20713 (s : Reads G) : Core.Red G.1 G.2 e12277 e12343 :=
  baseFull (.red_app e12276 e12342 e12143 (h20712 s) ⟨by decide, by decide⟩)

private theorem h20716 (s : Reads G) : Core.Red G.1 G.2 e12343 e12344 :=
  baseFull (.red_beta e12096 e12341 e12143 e12344 (by exact plugCorrect [e12143] rfl e12341 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20733 (s : Reads G) : Core.Red G.1 G.2 e12340 e12354 :=
  baseFull (.red_beta e1 e12138 e6135 e12354 (by exact plugCorrect [e6135] rfl e12138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20734 (s : Reads G) : Core.Red G.1 G.2 e12344 e12355 :=
  baseFull (.red_app e12340 e12354 e12143 (h20733 s) ⟨by decide, by decide⟩)

private theorem h20748 (s : Reads G) : Core.Red G.1 G.2 e12355 e12361 :=
  baseFull (.red_beta e12096 e12353 e12143 e12361 (by exact plugCorrect [e12143] rfl e12353 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20749 (s : Reads G) : Core.Red G.1 G.2 e12344 e12361 :=
  baseFull (.red_trans e12344 e12355 e12361 (h20734 s) (h20748 s) ⟨by decide, by decide⟩)

private theorem h20750 (s : Reads G) : Core.Red G.1 G.2 e12343 e12361 :=
  baseFull (.red_trans e12343 e12344 e12361 (h20716 s) (h20749 s) ⟨by decide, by decide⟩)

private theorem h20751 (s : Reads G) : Core.Red G.1 G.2 e12277 e12361 :=
  baseFull (.red_trans e12277 e12343 e12361 (h20713 s) (h20750 s) ⟨by decide, by decide⟩)

private theorem h20752 (s : Reads G) : Core.Red G.1 G.2 e12278 e12362 :=
  baseFull (.red_app e12277 e12361 e12060 (h20751 s) ⟨by decide, by decide⟩)

private theorem h20765 (s : Reads G) : Core.Red G.1 G.2 e12362 e12368 :=
  baseFull (.red_beta e12072 e12360 e12060 e12368 (by exact plugCorrect [e12060] rfl e12360 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20766 (s : Reads G) : Core.Red G.1 G.2 e12278 e12368 :=
  baseFull (.red_trans e12278 e12362 e12368 (h20752 s) (h20765 s) ⟨by decide, by decide⟩)

private theorem h20767 (s : Reads G) : Core.Red G.1 G.2 e12273 e12369 :=
  baseFull (.red_app e12272 e12300 e12266 (h20599 s) ⟨by decide, by decide⟩)

private theorem h20780 (s : Reads G) : Core.Red G.1 G.2 e12369 e12374 :=
  baseFull (.red_beta e12281 e12299 e12266 e12374 (by exact plugCorrect [e12266] rfl e12299 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20789 (s : Reads G) : Core.Red G.1 G.2 e12374 e12376 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e12230) (z := e12237) (s := e12372) (mj := e6137) (ts := []) (x := e6135) (safe := e6135) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h20631 s)

private theorem h20790 (s : Reads G) : Core.Red G.1 G.2 e12375 e12377 :=
  baseFull (.red_app e12308 e12326 e12372 (h20669 s) ⟨by decide, by decide⟩)

private theorem h20801 (s : Reads G) : Core.Red G.1 G.2 e12377 e12381 :=
  baseFull (.red_beta e12313 e12325 e12372 e12381 (by exact plugCorrect [e12372] rfl e12325 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20802 (s : Reads G) : Core.Red G.1 G.2 e12375 e12381 :=
  baseFull (.red_trans e12375 e12377 e12381 (h20790 s) (h20801 s) ⟨by decide, by decide⟩)

private theorem h20803 (s : Reads G) : Core.Red G.1 G.2 e12376 e12382 :=
  baseFull (.red_app e12375 e12381 e6135 (h20802 s) ⟨by decide, by decide⟩)

private theorem h20809 (s : Reads G) : Core.Red G.1 G.2 e12382 e12385 :=
  baseFull (.red_beta e1 e12380 e6135 e12385 (by exact plugCorrect [e6135] rfl e12380 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20813 (s : Reads G) : Core.Red G.1 G.2 e12383 e12387 :=
  baseFull (.red_beta e1 e12371 e6135 e12387 (by exact plugCorrect [e6135] rfl e12371 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20814 (s : Reads G) : Core.Red G.1 G.2 e12385 e12388 :=
  baseFull (.red_app e12383 e12387 e12384 (h20813 s) ⟨by decide, by decide⟩)

private theorem h20816 (s : Reads G) : Core.Red G.1 G.2 e12388 e12386 :=
  baseFull (.red_beta e12336 e12386 e12384 e12386 (by exact plugCorrect [e12384] rfl e12386 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20821 (s : Reads G) : Core.Red G.1 G.2 e12386 e12391 :=
  baseFull (.red_beta e1 e12265 e6135 e12391 (by exact plugCorrect [e6135] rfl e12265 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20822 (s : Reads G) : Core.Red G.1 G.2 e12388 e12391 :=
  baseFull (.red_trans e12388 e12386 e12391 (h20816 s) (h20821 s) ⟨by decide, by decide⟩)

private theorem h20823 (s : Reads G) : Core.Red G.1 G.2 e12385 e12391 :=
  baseFull (.red_trans e12385 e12388 e12391 (h20814 s) (h20822 s) ⟨by decide, by decide⟩)

private theorem h20824 (s : Reads G) : Core.Red G.1 G.2 e12382 e12391 :=
  baseFull (.red_trans e12382 e12385 e12391 (h20809 s) (h20823 s) ⟨by decide, by decide⟩)

private theorem h20825 (s : Reads G) : Core.Red G.1 G.2 e12376 e12391 :=
  baseFull (.red_trans e12376 e12382 e12391 (h20803 s) (h20824 s) ⟨by decide, by decide⟩)

private theorem h20826 (s : Reads G) : Core.Red G.1 G.2 e12374 e12391 :=
  baseFull (.red_trans e12374 e12376 e12391 (h20789 s) (h20825 s) ⟨by decide, by decide⟩)

private theorem h20827 (s : Reads G) : Core.Red G.1 G.2 e12369 e12391 :=
  baseFull (.red_trans e12369 e12374 e12391 (h20780 s) (h20826 s) ⟨by decide, by decide⟩)

private theorem h20828 (s : Reads G) : Core.Red G.1 G.2 e12273 e12391 :=
  baseFull (.red_trans e12273 e12369 e12391 (h20767 s) (h20827 s) ⟨by decide, by decide⟩)

private theorem h20829 (s : Reads G) : Core.Red G.1 G.2 e12274 e12392 :=
  baseFull (.red_app e12273 e12391 e12143 (h20828 s) ⟨by decide, by decide⟩)

private theorem h20832 (s : Reads G) : Core.Red G.1 G.2 e12392 e12393 :=
  baseFull (.red_beta e12096 e12390 e12143 e12393 (by exact plugCorrect [e12143] rfl e12390 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20843 (s : Reads G) : Core.Red G.1 G.2 e12389 e12402 :=
  baseFull (.red_beta e1 e12125 e6135 e12402 (by exact plugCorrect [e6135] rfl e12125 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20844 (s : Reads G) : Core.Red G.1 G.2 e12393 e12403 :=
  baseFull (.red_app e12389 e12402 e12143 (h20843 s) ⟨by decide, by decide⟩)

private theorem h20852 (s : Reads G) : Core.Red G.1 G.2 e12403 e12409 :=
  baseFull (.red_beta e12096 e12401 e12143 e12409 (by exact plugCorrect [e12143] rfl e12401 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20853 (s : Reads G) : Core.Red G.1 G.2 e12393 e12409 :=
  baseFull (.red_trans e12393 e12403 e12409 (h20844 s) (h20852 s) ⟨by decide, by decide⟩)

private theorem h20854 (s : Reads G) : Core.Red G.1 G.2 e12392 e12409 :=
  baseFull (.red_trans e12392 e12393 e12409 (h20832 s) (h20853 s) ⟨by decide, by decide⟩)

private theorem h20855 (s : Reads G) : Core.Red G.1 G.2 e12274 e12409 :=
  baseFull (.red_trans e12274 e12392 e12409 (h20829 s) (h20854 s) ⟨by decide, by decide⟩)

private theorem h20856 (s : Reads G) : Core.Red G.1 G.2 e12275 e12410 :=
  baseFull (.red_app e12274 e12409 e12060 (h20855 s) ⟨by decide, by decide⟩)

private theorem h20862 (s : Reads G) : Core.Red G.1 G.2 e12410 e12414 :=
  baseFull (.red_beta e12072 e12408 e12060 e12414 (by exact plugCorrect [e12060] rfl e12408 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20863 (s : Reads G) : Core.Red G.1 G.2 e12275 e12414 :=
  baseFull (.red_trans e12275 e12410 e12414 (h20856 s) (h20862 s) ⟨by decide, by decide⟩)

private theorem h20891 (s : Reads G) : Core.Infer G.1 G.2 e12112 e12431 :=
  baseFull (.infer_app e1855 e6837 e1854 e1 e1853 e12431 (h14633 s) (.inl rfl) (by exact plugCorrect [e6837] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20903 (s : Reads G) : Core.Infer G.1 G.2 e12113 e12437 :=
  baseFull (.infer_app e12112 e4522 e12431 e1 e12430 e12437 (h20891 s) (.inl rfl) (by exact plugCorrect [e4522] rfl e12430 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20917 (s : Reads G) : Core.Infer G.1 G.2 e12345 e12444 :=
  baseFull (.infer_app e12113 e6135 e12437 e1 e12436 e12444 (h20903 s) (.inl rfl) (by exact plugCorrect [e6135] rfl e12436 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20919 (s : Reads G) : Core.Infer G.1 G.2 e12394 e12443 :=
  baseFull (.infer_app e12345 e11130 e12444 e8782 e12443 e12443 (h20917 s) (.inl rfl) (by exact plugCorrect [e11130] rfl e12443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20921 (s : Reads G) : Core.Infer G.1 G.2 e12416 e12442 :=
  baseFull (.infer_app e12394 e12415 e12443 e12105 e12442 e12442 (h20919 s) (.inl rfl) (by exact plugCorrect [e12415] rfl e12442 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20923 (s : Reads G) : Core.Infer G.1 G.2 e12417 e12441 :=
  baseFull (.infer_app e12416 e12143 e12442 e12440 e12441 e12441 (h20921 s) (.inl rfl) (by exact plugCorrect [e12143] rfl e12441 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20925 (s : Reads G) : Core.Infer G.1 G.2 e12432 e28 :=
  baseFull (.infer_app e41 e12110 e29 e1 e28 e28 (h14643 s) (.inl rfl) (by exact plugCorrect [e12110] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20926 (s : Reads G) : Core.Infer G.1 G.2 e12441 e9 :=
  baseFull (.infer_app e12432 e6135 e28 e1 e9 e9 (h20925 s) (.inl rfl) (by exact plugCorrect [e6135] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20928 (s : Reads G) : Core.Infer G.1 G.2 e12346 e12443 :=
  baseFull (.infer_app e12345 e8793 e12444 e8782 e12443 e12443 (h20917 s) (.inl rfl) (by exact plugCorrect [e8793] rfl e12443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20929 (s : Reads G) : Core.Infer G.1 G.2 e12419 e12442 :=
  baseFull (.infer_app e12346 e12415 e12443 e12105 e12442 e12442 (h20928 s) (.inl rfl) (by exact plugCorrect [e12415] rfl e12442 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20930 (s : Reads G) : Core.Infer G.1 G.2 e12420 e12441 :=
  baseFull (.infer_app e12419 e12143 e12442 e12440 e12441 e12441 (h20929 s) (.inl rfl) (by exact plugCorrect [e12143] rfl e12441 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20938 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e12417 1 :=
  baseFull (.normal_shape e12417 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 189 [] [e6837,e4522,e6135,e11130,e12415,e12143]) s.elim118 s.plain118))

private theorem h20943 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e12420 1 :=
  baseFull (.normal_shape e12420 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 189 [] [e6837,e4522,e6135,e8793,e12415,e12143]) s.elim118 s.plain118))

private theorem h20944 (s : Reads G) : Core.DefEq G.1 G.2 e12417 e12420 true :=
  baseFull (.defeq_irrel e12417 e12420 e12441 e9 e12441 Level.zero true true (by decide) (by decide) (h20923 s) (h20926 s) (.inl rfl) rfl (h20930 s) (fun h => (h rfl).elim) (h20938 s) (h20943 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h20946 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12060 true :=
  baseFull (.stuck_fvar e12060 e12046 5 [] (by decide) (Spine.spine_head e12060 (fun _ _ h => nomatch h)))

private theorem h20950 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12418 true :=
  baseFull (.stuck_proj e12418 e12060 e12060 7 0 [e12110,e12417] (by decide) (Spine.spine_app _ e12417 _ [e12110] (Spine.spine_app _ e12110 _ [] (Spine.spine_head e12363 (fun _ _ h => nomatch h)))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h20946 s))

private theorem h20951 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e12418 2 :=
  baseFull (.normal_stuck e12418 2 true (.inr rfl) (h20950 s))

private theorem h20953 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12421 true :=
  baseFull (.stuck_proj e12421 e12060 e12060 7 0 [e12110,e12420] (by decide) (Spine.spine_app _ e12420 _ [e12110] (Spine.spine_app _ e12110 _ [] (Spine.spine_head e12363 (fun _ _ h => nomatch h)))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h20946 s))

private theorem h20954 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e12421 2 :=
  baseFull (.normal_stuck e12421 2 true (.inr rfl) (h20953 s))

private theorem h20955 (s : Reads G) : Core.DefEq G.1 G.2 e12418 e12421 true :=
  baseFull (.defeq_app_ev e12364 e12417 e12364 e12420 e12418 e12421 true true (fun h => (h rfl).elim) (fun _ => h20944 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h20951 s), (fun _ => h20954 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h20956 (s : Reads G) : Core.Check G.1 G.2 e12060 e12046 :=
  baseFull (.check_fvar 5 e12046 ⟨by decide, by decide⟩)

private theorem h20988 (s : Reads G) : Core.Check G.1 G.2 e12363 e12043 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e12043) (b := e12045) (h20956 s) (.inl rfl) rfl rfl rfl

private theorem h20994 (s : Reads G) : Core.Red G.1 G.2 e12043 e12453 :=
  baseFull (.red_beta e1 e1489 e6135 e12453 (by exact plugCorrect [e6135] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20996 (s : Reads G) : Core.Check G.1 G.2 e12109 e31 :=
  baseFull (.check_app e1838 e6837 e1179 e1 e31 e1 e31 (h13332 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h20997 (s : Reads G) : Core.Check G.1 G.2 e12110 e1 :=
  baseFull (.check_app e12109 e4522 e31 e1 e1 e1 e1 (h20996 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21006 (s : Reads G) : Core.Check G.1 G.2 e12364 e12454 :=
  baseFull (.check_app e12363 e12110 e12043 e1 e12452 e1 e12454 (h20988 s) (.inr (h20994 s)) (h20997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12110] rfl e12452 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21007 (s : Reads G) : Core.Check G.1 G.2 e12112 e12431 :=
  baseFull (.check_app e1855 e6837 e1854 e1 e1853 e1 e12431 (h13346 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21008 (s : Reads G) : Core.Check G.1 G.2 e12113 e12437 :=
  baseFull (.check_app e12112 e4522 e12431 e1 e12430 e1 e12437 (h21007 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e12430 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21009 (s : Reads G) : Core.Check G.1 G.2 e12345 e12444 :=
  baseFull (.check_app e12113 e6135 e12437 e1 e12436 e1 e12444 (h21008 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e12436 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21010 (s : Reads G) : Core.Check G.1 G.2 e12394 e12443 :=
  baseFull (.check_app e12345 e11130 e12444 e8782 e12443 e11761 e12443 (h21009 s) (.inl rfl) (h19437 s) (fun _ => h19539 s) (by exact plugCorrect [e11130] rfl e12443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21011 (s : Reads G) : Core.Check G.1 G.2 e12415 e12105 :=
  baseFull (.check_fvar 8 e12105 ⟨by decide, by decide⟩)

private theorem h21012 (s : Reads G) : Core.Check G.1 G.2 e12416 e12442 :=
  baseFull (.check_app e12394 e12415 e12443 e12105 e12442 e12105 e12442 (h21010 s) (.inl rfl) (h21011 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12415] rfl e12442 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21013 (s : Reads G) : Core.Check G.1 G.2 e12143 e12096 :=
  baseFull (.check_fvar 7 e12096 ⟨by decide, by decide⟩)

private theorem h21014 (s : Reads G) : Core.Red G.1 G.2 e12095 e12455 :=
  baseFull (.red_app e41 e4391 e6837 (h139 s) ⟨by decide, by decide⟩)

private theorem h21015 (s : Reads G) : Core.Red G.1 G.2 e12096 e12456 :=
  baseFull (.red_app e12095 e12455 e6137 (h21014 s) ⟨by decide, by decide⟩)

private theorem h21016 (s : Reads G) : Core.Red G.1 G.2 e12440 e12457 :=
  baseFull (.red_app e12095 e12455 e12439 (h21014 s) ⟨by decide, by decide⟩)

private theorem h21017 (s : Reads G) : Core.Red G.1 G.2 e12455 e12458 :=
  baseFull (.red_app e4391 e4396 e6837 (h150 s) ⟨by decide, by decide⟩)

private theorem h21018 (s : Reads G) : Core.Red G.1 G.2 e12457 e12459 :=
  baseFull (.red_app e12455 e12458 e12439 (h21017 s) ⟨by decide, by decide⟩)

private theorem h21019 (s : Reads G) : Core.Red G.1 G.2 e12456 e12460 :=
  baseFull (.red_app e12455 e12458 e6137 (h21017 s) ⟨by decide, by decide⟩)

private theorem h21020 (s : Reads G) : Core.Red G.1 G.2 e12458 e12461 :=
  baseFull (.red_app e4396 e38 e6837 (h183 s) ⟨by decide, by decide⟩)

private theorem h21021 (s : Reads G) : Core.Red G.1 G.2 e12460 e12462 :=
  baseFull (.red_app e12458 e12461 e6137 (h21020 s) ⟨by decide, by decide⟩)

private theorem h21022 (s : Reads G) : Core.Red G.1 G.2 e12459 e12463 :=
  baseFull (.red_app e12458 e12461 e12439 (h21020 s) ⟨by decide, by decide⟩)

private theorem h21023 (s : Reads G) : Core.Red G.1 G.2 e12438 e12464 :=
  baseFull (.red_app e1313 e7715 e6135 (h9689 s) ⟨by decide, by decide⟩)

private theorem h21024 (s : Reads G) : Core.Red G.1 G.2 e12439 e12465 :=
  baseFull (.red_app e12438 e12464 e1318 (h21023 s) ⟨by decide, by decide⟩)

private theorem h21025 (s : Reads G) : Core.Red G.1 G.2 e12464 e12466 :=
  baseFull (.red_app e7715 e7727 e6135 (h9713 s) ⟨by decide, by decide⟩)

private theorem h21026 (s : Reads G) : Core.Red G.1 G.2 e12465 e12467 :=
  baseFull (.red_app e12464 e12466 e1318 (h21025 s) ⟨by decide, by decide⟩)

private theorem h21027 (s : Reads G) : Core.Red G.1 G.2 e12466 e12468 :=
  baseFull (.red_app e7727 e7762 e6135 (h9776 s) ⟨by decide, by decide⟩)

private theorem h21032 (s : Reads G) : Core.Red G.1 G.2 e12468 e12471 :=
  baseFull (.red_beta e1 e7761 e6135 e12471 (by exact plugCorrect [e6135] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21033 (s : Reads G) : Core.Red G.1 G.2 e12466 e12471 :=
  baseFull (.red_trans e12466 e12468 e12471 (h21027 s) (h21032 s) ⟨by decide, by decide⟩)

private theorem h21034 (s : Reads G) : Core.Red G.1 G.2 e12467 e12472 :=
  baseFull (.red_app e12466 e12471 e1318 (h21033 s) ⟨by decide, by decide⟩)

private theorem h21037 (s : Reads G) : Core.Red G.1 G.2 e12472 e12473 :=
  baseFull (.red_beta e1 e12470 e1318 e12473 (by exact plugCorrect [e1318] rfl e12470 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21038 (s : Reads G) : Core.Red G.1 G.2 e12467 e12473 :=
  baseFull (.red_trans e12467 e12472 e12473 (h21034 s) (h21037 s) ⟨by decide, by decide⟩)

private theorem h21039 (s : Reads G) : Core.Red G.1 G.2 e12469 e12474 :=
  baseFull (.red_app e7758 e7773 e6135 (h9796 s) ⟨by decide, by decide⟩)

private theorem h21040 (s : Reads G) : Core.Red G.1 G.2 e12473 e12475 :=
  baseFull (.red_app e12469 e12474 e1318 (h21039 s) ⟨by decide, by decide⟩)

private theorem h21041 (s : Reads G) : Core.Red G.1 G.2 e12474 e12476 :=
  baseFull (.red_app e7773 e7778 e6135 (h9806 s) ⟨by decide, by decide⟩)

private theorem h21042 (s : Reads G) : Core.Red G.1 G.2 e12475 e12477 :=
  baseFull (.red_app e12474 e12476 e1318 (h21041 s) ⟨by decide, by decide⟩)

private theorem h21043 (s : Reads G) : Core.Red G.1 G.2 e12476 e12478 :=
  baseFull (.red_app e7778 e1309 e6135 (h9816 s) ⟨by decide, by decide⟩)

private theorem h21044 (s : Reads G) : Core.Red G.1 G.2 e12477 e12479 :=
  baseFull (.red_app e12476 e12478 e1318 (h21043 s) ⟨by decide, by decide⟩)

private theorem h21052 (s : Reads G) : Core.Red G.1 G.2 e12480 e12483 :=
  baseFull (.red_beta e1 e1307 e6135 e12483 (by exact plugCorrect [e6135] rfl e1307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21053 (s : Reads G) : Core.Red G.1 G.2 e12481 e12484 :=
  baseFull (.red_app e12480 e12483 e1318 (h21052 s) ⟨by decide, by decide⟩)

private theorem h21056 (s : Reads G) : Core.Red G.1 G.2 e12484 e12485 :=
  baseFull (.red_beta e1 e12482 e1318 e12485 (by exact plugCorrect [e1318] rfl e12482 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21057 (s : Reads G) : Core.Red G.1 G.2 e12481 e12485 :=
  baseFull (.red_trans e12481 e12484 e12485 (h21053 s) (h21056 s) ⟨by decide, by decide⟩)

private theorem h21058 (s : Reads G) : Core.Red G.1 G.2 e12485 e12486 :=
  baseFull (.red_app e7789 e7805 e6135 (h9858 s) ⟨by decide, by decide⟩)

private theorem h21059 (s : Reads G) : Core.Red G.1 G.2 e12486 e12487 :=
  baseFull (.red_app e7805 e7823 e6135 (h9900 s) ⟨by decide, by decide⟩)

private theorem h21060 (s : Reads G) : Core.Red G.1 G.2 e12487 e12488 :=
  baseFull (.red_app e7823 e7964 e6135 (h10206 s) ⟨by decide, by decide⟩)

private theorem h21061 (s : Reads G) : Core.Red G.1 G.2 e12488 e12489 :=
  baseFull (.red_app e7964 e7969 e6135 (h10211 s) ⟨by decide, by decide⟩)

private theorem h21062 (s : Reads G) : Core.Red G.1 G.2 e12489 e12490 :=
  baseFull (.red_app e7969 e7980 e6135 (h10237 s) ⟨by decide, by decide⟩)

private theorem h21073 (s : Reads G) : Core.Red G.1 G.2 e12490 e12495 :=
  baseFull (.red_beta e1 e7979 e6135 e12495 (by exact plugCorrect [e6135] rfl e7979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21074 (s : Reads G) : Core.Red G.1 G.2 e12489 e12495 :=
  baseFull (.red_trans e12489 e12490 e12495 (h21062 s) (h21073 s) ⟨by decide, by decide⟩)

private theorem h21075 (s : Reads G) : Core.Red G.1 G.2 e12491 e12496 :=
  baseFull (.red_app e1285 e7998 e6135 (h10268 s) ⟨by decide, by decide⟩)

private theorem h21076 (s : Reads G) : Core.Red G.1 G.2 e12492 e12497 :=
  baseFull (.red_app e12491 e12496 e7910 (h21075 s) ⟨by decide, by decide⟩)

private theorem h21077 (s : Reads G) : Core.Red G.1 G.2 e12493 e12498 :=
  baseFull (.red_app e12492 e12497 e1290 (h21076 s) ⟨by decide, by decide⟩)

private theorem h21078 (s : Reads G) : Core.Red G.1 G.2 e12494 e12499 :=
  baseFull (.red_app e12493 e12498 e1298 (h21077 s) ⟨by decide, by decide⟩)

private theorem h21079 (s : Reads G) : Core.Red G.1 G.2 e12495 e12500 :=
  baseFull (.red_app e12494 e12499 e7949 (h21078 s) ⟨by decide, by decide⟩)

private theorem h21080 (s : Reads G) : Core.Red G.1 G.2 e12496 e12501 :=
  baseFull (.red_app e7998 e8021 e6135 (h10310 s) ⟨by decide, by decide⟩)

private theorem h21101 (s : Reads G) : Core.Red G.1 G.2 e12501 e12514 :=
  baseFull (.red_beta e1 e8020 e6135 e12514 (by exact plugCorrect [e6135] rfl e8020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21102 (s : Reads G) : Core.Red G.1 G.2 e12496 e12514 :=
  baseFull (.red_trans e12496 e12501 e12514 (h21080 s) (h21101 s) ⟨by decide, by decide⟩)

private theorem h21103 (s : Reads G) : Core.Red G.1 G.2 e12497 e12515 :=
  baseFull (.red_app e12496 e12514 e7910 (h21102 s) ⟨by decide, by decide⟩)

private theorem h21112 (s : Reads G) : Core.Red G.1 G.2 e12515 e12520 :=
  baseFull (.red_beta e1 e12513 e7910 e12520 (by exact plugCorrect [e7910] rfl e12513 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21113 (s : Reads G) : Core.Red G.1 G.2 e12497 e12520 :=
  baseFull (.red_trans e12497 e12515 e12520 (h21103 s) (h21112 s) ⟨by decide, by decide⟩)

private theorem h21114 (s : Reads G) : Core.Red G.1 G.2 e12498 e12521 :=
  baseFull (.red_app e12497 e12520 e1290 (h21113 s) ⟨by decide, by decide⟩)

private theorem h21122 (s : Reads G) : Core.Red G.1 G.2 e12521 e12525 :=
  baseFull (.red_beta e8006 e12519 e1290 e12525 (by exact plugCorrect [e1290] rfl e12519 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21123 (s : Reads G) : Core.Red G.1 G.2 e12498 e12525 :=
  baseFull (.red_trans e12498 e12521 e12525 (h21114 s) (h21122 s) ⟨by decide, by decide⟩)

private theorem h21124 (s : Reads G) : Core.Red G.1 G.2 e12499 e12526 :=
  baseFull (.red_app e12498 e12525 e1298 (h21123 s) ⟨by decide, by decide⟩)

private theorem h21131 (s : Reads G) : Core.Red G.1 G.2 e12526 e12530 :=
  baseFull (.red_beta e8010 e12524 e1298 e12530 (by exact plugCorrect [e1298] rfl e12524 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21132 (s : Reads G) : Core.Red G.1 G.2 e12499 e12530 :=
  baseFull (.red_trans e12499 e12526 e12530 (h21124 s) (h21131 s) ⟨by decide, by decide⟩)

private theorem h21133 (s : Reads G) : Core.Red G.1 G.2 e12500 e12531 :=
  baseFull (.red_app e12499 e12530 e7949 (h21132 s) ⟨by decide, by decide⟩)

private theorem h21134 (s : Reads G) : Core.Red G.1 G.2 e12505 e12532 :=
  baseFull (.red_app e7988 e8059 e12504 (h10384 s) ⟨by decide, by decide⟩)

private theorem h21135 (s : Reads G) : Core.Red G.1 G.2 e12516 e12533 :=
  baseFull (.red_app e12505 e12532 e7910 (h21134 s) ⟨by decide, by decide⟩)

private theorem h21136 (s : Reads G) : Core.Red G.1 G.2 e12523 e12534 :=
  baseFull (.red_app e12516 e12533 e12522 (h21135 s) ⟨by decide, by decide⟩)

private theorem h21137 (s : Reads G) : Core.Red G.1 G.2 e12530 e12535 :=
  baseFull (.red_app e12523 e12534 e12529 (h21136 s) ⟨by decide, by decide⟩)

private theorem h21138 (s : Reads G) : Core.Red G.1 G.2 e12531 e12536 :=
  baseFull (.red_app e12530 e12535 e7949 (h21137 s) ⟨by decide, by decide⟩)

private theorem h21166 (s : Reads G) : Core.Red G.1 G.2 e12532 e12549 :=
  baseFull (.red_beta e2359 e8058 e12504 e12549 (by exact plugCorrect [e12504] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21167 (s : Reads G) : Core.Red G.1 G.2 e12533 e12550 :=
  baseFull (.red_app e12532 e12549 e7910 (h21166 s) ⟨by decide, by decide⟩)

private theorem h21174 (s : Reads G) : Core.Red G.1 G.2 e12550 e12553 :=
  baseFull (.red_beta e1 e12548 e7910 e12553 (by exact plugCorrect [e7910] rfl e12548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21175 (s : Reads G) : Core.Red G.1 G.2 e12533 e12553 :=
  baseFull (.red_trans e12533 e12550 e12553 (h21167 s) (h21174 s) ⟨by decide, by decide⟩)

private theorem h21176 (s : Reads G) : Core.Red G.1 G.2 e12534 e12554 :=
  baseFull (.red_app e12533 e12553 e12522 (h21175 s) ⟨by decide, by decide⟩)

private theorem h21187 (s : Reads G) : Core.Red G.1 G.2 e12554 e12558 :=
  baseFull (.red_beta e12537 e12552 e12522 e12558 (by exact plugCorrect [e12522] rfl e12552 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21188 (s : Reads G) : Core.Red G.1 G.2 e12534 e12558 :=
  baseFull (.red_trans e12534 e12554 e12558 (h21176 s) (h21187 s) ⟨by decide, by decide⟩)

private theorem h21189 (s : Reads G) : Core.Red G.1 G.2 e12535 e12559 :=
  baseFull (.red_app e12534 e12558 e12529 (h21188 s) ⟨by decide, by decide⟩)

private theorem h21202 (s : Reads G) : Core.Red G.1 G.2 e12559 e12564 :=
  baseFull (.red_beta e12539 e12557 e12529 e12564 (by exact plugCorrect [e12529] rfl e12557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21215 (s : Reads G) : Core.Red G.1 G.2 e12564 e12568 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e12504) (z := e12522) (s := e12562) (mj := e7910) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h10087 s)

private theorem h21236 (s : Reads G) : Core.Red G.1 G.2 e12565 e12578 :=
  baseFull (.red_beta e2359 e7918 e12504 e12578 (by exact plugCorrect [e12504] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21237 (s : Reads G) : Core.Red G.1 G.2 e12566 e12579 :=
  baseFull (.red_app e12565 e12578 e12522 (h21236 s) ⟨by decide, by decide⟩)

private theorem h21251 (s : Reads G) : Core.Red G.1 G.2 e12579 e12584 :=
  baseFull (.red_beta e12537 e12577 e12522 e12584 (by exact plugCorrect [e12522] rfl e12577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21252 (s : Reads G) : Core.Red G.1 G.2 e12566 e12584 :=
  baseFull (.red_trans e12566 e12579 e12584 (h21237 s) (h21251 s) ⟨by decide, by decide⟩)

private theorem h21253 (s : Reads G) : Core.Red G.1 G.2 e12567 e12585 :=
  baseFull (.red_app e12566 e12584 e12562 (h21252 s) ⟨by decide, by decide⟩)

private theorem h21264 (s : Reads G) : Core.Red G.1 G.2 e12585 e12589 :=
  baseFull (.red_beta e12571 e12583 e12562 e12589 (by exact plugCorrect [e12562] rfl e12583 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21265 (s : Reads G) : Core.Red G.1 G.2 e12567 e12589 :=
  baseFull (.red_trans e12567 e12585 e12589 (h21253 s) (h21264 s) ⟨by decide, by decide⟩)

private theorem h21266 (s : Reads G) : Core.Red G.1 G.2 e12568 e12590 :=
  baseFull (.red_app e12567 e12589 e56 (h21265 s) ⟨by decide, by decide⟩)

private theorem h21272 (s : Reads G) : Core.Red G.1 G.2 e12590 e12593 :=
  baseFull (.red_beta e1 e12588 e56 e12593 (by exact plugCorrect [e56] rfl e12588 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21278 (s : Reads G) : Core.Red G.1 G.2 e12591 e12596 :=
  baseFull (.red_beta e1 e12561 e56 e12596 (by exact plugCorrect [e56] rfl e12561 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21279 (s : Reads G) : Core.Red G.1 G.2 e12593 e12597 :=
  baseFull (.red_app e12591 e12596 e12592 (h21278 s) ⟨by decide, by decide⟩)

private theorem h21281 (s : Reads G) : Core.Red G.1 G.2 e12597 e12595 :=
  baseFull (.red_beta e12594 e12595 e12592 e12595 (by exact plugCorrect [e12592] rfl e12595 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21284 (s : Reads G) : Core.Red G.1 G.2 e12595 e12598 :=
  baseFull (.red_beta e1 e12528 e56 e12598 (by exact plugCorrect [e56] rfl e12528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21292 (s : Reads G) : Core.Red G.1 G.2 e12527 e12602 :=
  baseFull (.red_beta e1 e1297 e6135 e12602 (by exact plugCorrect [e6135] rfl e1297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21293 (s : Reads G) : Core.Red G.1 G.2 e12598 e12603 :=
  baseFull (.red_app e12527 e12602 e56 (h21292 s) ⟨by decide, by decide⟩)

private theorem h21296 (s : Reads G) : Core.Red G.1 G.2 e12603 e12604 :=
  baseFull (.red_beta e1 e12601 e56 e12604 (by exact plugCorrect [e56] rfl e12601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21297 (s : Reads G) : Core.Red G.1 G.2 e12598 e12604 :=
  baseFull (.red_trans e12598 e12603 e12604 (h21293 s) (h21296 s) ⟨by decide, by decide⟩)

private theorem h21298 (s : Reads G) : Core.Red G.1 G.2 e12595 e12604 :=
  baseFull (.red_trans e12595 e12598 e12604 (h21284 s) (h21297 s) ⟨by decide, by decide⟩)

private theorem h21299 (s : Reads G) : Core.Red G.1 G.2 e12597 e12604 :=
  baseFull (.red_trans e12597 e12595 e12604 (h21281 s) (h21298 s) ⟨by decide, by decide⟩)

private theorem h21300 (s : Reads G) : Core.Red G.1 G.2 e12593 e12604 :=
  baseFull (.red_trans e12593 e12597 e12604 (h21279 s) (h21299 s) ⟨by decide, by decide⟩)

private theorem h21301 (s : Reads G) : Core.Red G.1 G.2 e12590 e12604 :=
  baseFull (.red_trans e12590 e12593 e12604 (h21272 s) (h21300 s) ⟨by decide, by decide⟩)

private theorem h21302 (s : Reads G) : Core.Red G.1 G.2 e12568 e12604 :=
  baseFull (.red_trans e12568 e12590 e12604 (h21266 s) (h21301 s) ⟨by decide, by decide⟩)

private theorem h21303 (s : Reads G) : Core.Red G.1 G.2 e12564 e12604 :=
  baseFull (.red_trans e12564 e12568 e12604 (h21215 s) (h21302 s) ⟨by decide, by decide⟩)

private theorem h21304 (s : Reads G) : Core.Red G.1 G.2 e12559 e12604 :=
  baseFull (.red_trans e12559 e12564 e12604 (h21202 s) (h21303 s) ⟨by decide, by decide⟩)

private theorem h21305 (s : Reads G) : Core.Red G.1 G.2 e12535 e12604 :=
  baseFull (.red_trans e12535 e12559 e12604 (h21189 s) (h21304 s) ⟨by decide, by decide⟩)

private theorem h21306 (s : Reads G) : Core.Red G.1 G.2 e12536 e12605 :=
  baseFull (.red_app e12535 e12604 e7949 (h21305 s) ⟨by decide, by decide⟩)

private theorem h21310 (s : Reads G) : Core.Red G.1 G.2 e12605 e12607 :=
  baseFull (.red_beta e7971 e12600 e7949 e12607 (by exact plugCorrect [e7949] rfl e12600 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21311 (s : Reads G) : Core.Red G.1 G.2 e12536 e12607 :=
  baseFull (.red_trans e12536 e12605 e12607 (h21306 s) (h21310 s) ⟨by decide, by decide⟩)

private theorem h21312 (s : Reads G) : Core.Red G.1 G.2 e12606 e12608 :=
  baseFull (.red_app e8134 e7889 e6135 (h10598 s) ⟨by decide, by decide⟩)

private theorem h21313 (s : Reads G) : Core.Red G.1 G.2 e12608 e12609 :=
  baseFull (.red_app e7889 e8151 e6135 (h10601 s) ⟨by decide, by decide⟩)

private theorem h21314 (s : Reads G) : Core.Red G.1 G.2 e12609 e12610 :=
  baseFull (.red_app e8151 e8161 e6135 (h10625 s) ⟨by decide, by decide⟩)

private theorem h21320 (s : Reads G) : Core.Red G.1 G.2 e12610 e12614 :=
  baseFull (.red_beta e1 e8160 e6135 e12614 (by exact plugCorrect [e6135] rfl e8160 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21321 (s : Reads G) : Core.Red G.1 G.2 e12609 e12614 :=
  baseFull (.red_trans e12609 e12610 e12614 (h21314 s) (h21320 s) ⟨by decide, by decide⟩)

private theorem h21322 (s : Reads G) : Core.Red G.1 G.2 e12611 e12615 :=
  baseFull (.red_app e12491 e12496 e612 (h21075 s) ⟨by decide, by decide⟩)

private theorem h21323 (s : Reads G) : Core.Red G.1 G.2 e12612 e12616 :=
  baseFull (.red_app e12611 e12615 e1290 (h21322 s) ⟨by decide, by decide⟩)

private theorem h21324 (s : Reads G) : Core.Red G.1 G.2 e12613 e12617 :=
  baseFull (.red_app e12612 e12616 e1298 (h21323 s) ⟨by decide, by decide⟩)

private theorem h21325 (s : Reads G) : Core.Red G.1 G.2 e12614 e12618 :=
  baseFull (.red_app e12613 e12617 e7836 (h21324 s) ⟨by decide, by decide⟩)

private theorem h21326 (s : Reads G) : Core.Red G.1 G.2 e12615 e12619 :=
  baseFull (.red_app e12496 e12514 e612 (h21102 s) ⟨by decide, by decide⟩)

private theorem h21335 (s : Reads G) : Core.Red G.1 G.2 e12619 e12624 :=
  baseFull (.red_beta e1 e12513 e612 e12624 (by exact plugCorrect [e612] rfl e12513 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21336 (s : Reads G) : Core.Red G.1 G.2 e12615 e12624 :=
  baseFull (.red_trans e12615 e12619 e12624 (h21326 s) (h21335 s) ⟨by decide, by decide⟩)

private theorem h21337 (s : Reads G) : Core.Red G.1 G.2 e12616 e12625 :=
  baseFull (.red_app e12615 e12624 e1290 (h21336 s) ⟨by decide, by decide⟩)

private theorem h21342 (s : Reads G) : Core.Red G.1 G.2 e12625 e12628 :=
  baseFull (.red_beta e8006 e12623 e1290 e12628 (by exact plugCorrect [e1290] rfl e12623 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21343 (s : Reads G) : Core.Red G.1 G.2 e12616 e12628 :=
  baseFull (.red_trans e12616 e12625 e12628 (h21337 s) (h21342 s) ⟨by decide, by decide⟩)

private theorem h21344 (s : Reads G) : Core.Red G.1 G.2 e12617 e12629 :=
  baseFull (.red_app e12616 e12628 e1298 (h21343 s) ⟨by decide, by decide⟩)

private theorem h21347 (s : Reads G) : Core.Red G.1 G.2 e12629 e12630 :=
  baseFull (.red_beta e8010 e12627 e1298 e12630 (by exact plugCorrect [e1298] rfl e12627 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21348 (s : Reads G) : Core.Red G.1 G.2 e12617 e12630 :=
  baseFull (.red_trans e12617 e12629 e12630 (h21344 s) (h21347 s) ⟨by decide, by decide⟩)

private theorem h21349 (s : Reads G) : Core.Red G.1 G.2 e12618 e12631 :=
  baseFull (.red_app e12617 e12630 e7836 (h21348 s) ⟨by decide, by decide⟩)

private theorem h21350 (s : Reads G) : Core.Red G.1 G.2 e12620 e12632 :=
  baseFull (.red_app e12505 e12532 e612 (h21134 s) ⟨by decide, by decide⟩)

private theorem h21351 (s : Reads G) : Core.Red G.1 G.2 e12626 e12633 :=
  baseFull (.red_app e12620 e12632 e12522 (h21350 s) ⟨by decide, by decide⟩)

private theorem h21352 (s : Reads G) : Core.Red G.1 G.2 e12630 e12634 :=
  baseFull (.red_app e12626 e12633 e12529 (h21351 s) ⟨by decide, by decide⟩)

private theorem h21353 (s : Reads G) : Core.Red G.1 G.2 e12631 e12635 :=
  baseFull (.red_app e12630 e12634 e7836 (h21352 s) ⟨by decide, by decide⟩)

private theorem h21354 (s : Reads G) : Core.Red G.1 G.2 e12632 e12636 :=
  baseFull (.red_app e12532 e12549 e612 (h21166 s) ⟨by decide, by decide⟩)

private theorem h21361 (s : Reads G) : Core.Red G.1 G.2 e12636 e12639 :=
  baseFull (.red_beta e1 e12548 e612 e12639 (by exact plugCorrect [e612] rfl e12548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21362 (s : Reads G) : Core.Red G.1 G.2 e12632 e12639 :=
  baseFull (.red_trans e12632 e12636 e12639 (h21354 s) (h21361 s) ⟨by decide, by decide⟩)

private theorem h21363 (s : Reads G) : Core.Red G.1 G.2 e12633 e12640 :=
  baseFull (.red_app e12632 e12639 e12522 (h21362 s) ⟨by decide, by decide⟩)

private theorem h21367 (s : Reads G) : Core.Red G.1 G.2 e12640 e12642 :=
  baseFull (.red_beta e12537 e12638 e12522 e12642 (by exact plugCorrect [e12522] rfl e12638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21368 (s : Reads G) : Core.Red G.1 G.2 e12633 e12642 :=
  baseFull (.red_trans e12633 e12640 e12642 (h21363 s) (h21367 s) ⟨by decide, by decide⟩)

private theorem h21369 (s : Reads G) : Core.Red G.1 G.2 e12634 e12643 :=
  baseFull (.red_app e12633 e12642 e12529 (h21368 s) ⟨by decide, by decide⟩)

private theorem h21372 (s : Reads G) : Core.Red G.1 G.2 e12643 e12644 :=
  baseFull (.red_beta e12539 e12641 e12529 e12644 (by exact plugCorrect [e12529] rfl e12641 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21379 (s : Reads G) : Core.Red G.1 G.2 e12644 e12647 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e12504) (z := e12522) (s := e12562) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h21383 (s : Reads G) : Core.Red G.1 G.2 e12645 e12649 :=
  baseFull (.red_beta e2359 e8138 e12504 e12649 (by exact plugCorrect [e12504] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21384 (s : Reads G) : Core.Red G.1 G.2 e12646 e12650 :=
  baseFull (.red_app e12645 e12649 e12522 (h21383 s) ⟨by decide, by decide⟩)

private theorem h21386 (s : Reads G) : Core.Red G.1 G.2 e12650 e12651 :=
  baseFull (.red_beta e12537 e12648 e12522 e12651 (by exact plugCorrect [e12522] rfl e12648 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21387 (s : Reads G) : Core.Red G.1 G.2 e12646 e12651 :=
  baseFull (.red_trans e12646 e12650 e12651 (h21384 s) (h21386 s) ⟨by decide, by decide⟩)

private theorem h21388 (s : Reads G) : Core.Red G.1 G.2 e12647 e12652 :=
  baseFull (.red_app e12646 e12651 e12562 (h21387 s) ⟨by decide, by decide⟩)

private theorem h21390 (s : Reads G) : Core.Red G.1 G.2 e12652 e12522 :=
  baseFull (.red_beta e12571 e12522 e12562 e12522 (by exact plugCorrect [e12562] rfl e12522 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21393 (s : Reads G) : Core.Red G.1 G.2 e12522 e12653 :=
  baseFull (.red_beta e1 e1289 e6135 e12653 (by exact plugCorrect [e6135] rfl e1289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21394 (s : Reads G) : Core.Red G.1 G.2 e12652 e12653 :=
  baseFull (.red_trans e12652 e12522 e12653 (h21390 s) (h21393 s) ⟨by decide, by decide⟩)

private theorem h21395 (s : Reads G) : Core.Red G.1 G.2 e12647 e12653 :=
  baseFull (.red_trans e12647 e12652 e12653 (h21388 s) (h21394 s) ⟨by decide, by decide⟩)

private theorem h21396 (s : Reads G) : Core.Red G.1 G.2 e12644 e12653 :=
  baseFull (.red_trans e12644 e12647 e12653 (h21379 s) (h21395 s) ⟨by decide, by decide⟩)

private theorem h21397 (s : Reads G) : Core.Red G.1 G.2 e12643 e12653 :=
  baseFull (.red_trans e12643 e12644 e12653 (h21372 s) (h21396 s) ⟨by decide, by decide⟩)

private theorem h21398 (s : Reads G) : Core.Red G.1 G.2 e12634 e12653 :=
  baseFull (.red_trans e12634 e12643 e12653 (h21369 s) (h21397 s) ⟨by decide, by decide⟩)

private theorem h21399 (s : Reads G) : Core.Red G.1 G.2 e12635 e12654 :=
  baseFull (.red_app e12634 e12653 e7836 (h21398 s) ⟨by decide, by decide⟩)

private theorem h21401 (s : Reads G) : Core.Red G.1 G.2 e12654 e6135 :=
  baseFull (.red_beta e1288 e6135 e7836 e6135 (by exact plugCorrect [e7836] rfl e6135 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21402 (s : Reads G) : Core.Red G.1 G.2 e12635 e6135 :=
  baseFull (.red_trans e12635 e12654 e6135 (h21399 s) (h21401 s) ⟨by decide, by decide⟩)

private theorem h21404 (s : Reads G) : Core.DefEq G.1 G.2 e12635 e6135 true :=
  baseFull (.defeq_red e12635 e6135 e6135 true true false (h21402 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6135 [] (Spine.spine_head e6135 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21405 (s : Reads G) : Core.DefEq G.1 G.2 e12631 e6135 true :=
  baseFull (.defeq_red e12631 e12635 e6135 true true true (h21353 s) (fun _ => h21404 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21406 (s : Reads G) : Core.DefEq G.1 G.2 e12618 e6135 true :=
  baseFull (.defeq_red e12618 e12631 e6135 true true true (h21349 s) (fun _ => h21405 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21407 (s : Reads G) : Core.DefEq G.1 G.2 e12614 e6135 true :=
  baseFull (.defeq_red e12614 e12618 e6135 true true true (h21325 s) (fun _ => h21406 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21408 (s : Reads G) : Core.DefEq G.1 G.2 e12609 e6135 true :=
  baseFull (.defeq_red e12609 e12614 e6135 true true true (h21321 s) (fun _ => h21407 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21409 (s : Reads G) : Core.DefEq G.1 G.2 e12608 e6135 true :=
  baseFull (.defeq_red e12608 e12609 e6135 true true true (h21313 s) (fun _ => h21408 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21410 (s : Reads G) : Core.DefEq G.1 G.2 e12606 e6135 true :=
  baseFull (.defeq_red e12606 e12608 e6135 true true true (h21312 s) (fun _ => h21409 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21411 (s : Reads G) : Core.DefEq G.1 G.2 e12607 e6137 true :=
  baseFull (.defeq_app_ev e32 e12606 e32 e6135 e12607 e6137 true true (fun h => (h rfl).elim) (fun _ => h21410 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]), (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h21412 (s : Reads G) : Core.DefEq G.1 G.2 e12536 e6137 true :=
  baseFull (.defeq_red e12536 e12607 e6137 true true true (h21311 s) (fun _ => h21411 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21413 (s : Reads G) : Core.DefEq G.1 G.2 e12531 e6137 true :=
  baseFull (.defeq_red e12531 e12536 e6137 true true true (h21138 s) (fun _ => h21412 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21414 (s : Reads G) : Core.DefEq G.1 G.2 e12500 e6137 true :=
  baseFull (.defeq_red e12500 e12531 e6137 true true true (h21133 s) (fun _ => h21413 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21415 (s : Reads G) : Core.DefEq G.1 G.2 e12495 e6137 true :=
  baseFull (.defeq_red e12495 e12500 e6137 true true true (h21079 s) (fun _ => h21414 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21416 (s : Reads G) : Core.DefEq G.1 G.2 e12489 e6137 true :=
  baseFull (.defeq_red e12489 e12495 e6137 true true true (h21074 s) (fun _ => h21415 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21417 (s : Reads G) : Core.DefEq G.1 G.2 e12488 e6137 true :=
  baseFull (.defeq_red e12488 e12489 e6137 true true true (h21061 s) (fun _ => h21416 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21418 (s : Reads G) : Core.DefEq G.1 G.2 e12487 e6137 true :=
  baseFull (.defeq_red e12487 e12488 e6137 true true true (h21060 s) (fun _ => h21417 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21419 (s : Reads G) : Core.DefEq G.1 G.2 e12486 e6137 true :=
  baseFull (.defeq_red e12486 e12487 e6137 true true true (h21059 s) (fun _ => h21418 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21420 (s : Reads G) : Core.DefEq G.1 G.2 e12485 e6137 true :=
  baseFull (.defeq_red e12485 e12486 e6137 true true true (h21058 s) (fun _ => h21419 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21421 (s : Reads G) : Core.DefEq G.1 G.2 e12481 e6137 true :=
  baseFull (.defeq_red e12481 e12485 e6137 true true true (h21057 s) (fun _ => h21420 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21422 (s : Reads G) : Core.DefEq G.1 G.2 e12479 e6137 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e12479 e6137 e6137 e6137 [e6135,e1318] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h21421 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]) (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h21423 (s : Reads G) : Core.DefEq G.1 G.2 e12477 e6137 false :=
  baseFull (.defeq_red e12477 e12479 e6137 false false true (h21044 s) (fun _ => h21422 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21424 (s : Reads G) : Core.DefEq G.1 G.2 e12475 e6137 false :=
  baseFull (.defeq_red e12475 e12477 e6137 false false true (h21042 s) (fun _ => h21423 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21425 (s : Reads G) : Core.DefEq G.1 G.2 e12473 e6137 false :=
  baseFull (.defeq_red e12473 e12475 e6137 false false true (h21040 s) (fun _ => h21424 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21426 (s : Reads G) : Core.DefEq G.1 G.2 e12467 e6137 false :=
  baseFull (.defeq_red e12467 e12473 e6137 false false true (h21038 s) (fun _ => h21425 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21427 (s : Reads G) : Core.DefEq G.1 G.2 e12465 e6137 false :=
  baseFull (.defeq_red e12465 e12467 e6137 false false true (h21026 s) (fun _ => h21426 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21428 (s : Reads G) : Core.DefEq G.1 G.2 e12439 e6137 false :=
  baseFull (.defeq_red e12439 e12465 e6137 false false true (h21024 s) (fun _ => h21427 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21434 (s : Reads G) : Core.DefEq G.1 G.2 e12463 e12462 false :=
  baseFull (.defeq_app e12461 e12439 e12461 e6137 false false (fun h => (h rfl).elim) (fun _ => h21428 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6837,e12439]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6837,e6137]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h21435 (s : Reads G) : Core.DefEq G.1 G.2 e12459 e12462 false :=
  baseFull (.defeq_red e12459 e12463 e12462 false false true (h21022 s) (fun _ => h21434 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21436 (s : Reads G) : Core.DefEq G.1 G.2 e12462 e12459 false :=
  baseFull (.defeq_symm e12462 e12459 false false (h21435 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21437 (s : Reads G) : Core.DefEq G.1 G.2 e12460 e12459 false :=
  baseFull (.defeq_red e12460 e12462 e12459 false false true (h21021 s) (fun _ => h21436 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21438 (s : Reads G) : Core.DefEq G.1 G.2 e12456 e12459 false :=
  baseFull (.defeq_red e12456 e12460 e12459 false false true (h21019 s) (fun _ => h21437 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21439 (s : Reads G) : Core.DefEq G.1 G.2 e12459 e12456 false :=
  baseFull (.defeq_symm e12459 e12456 false false (h21438 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21440 (s : Reads G) : Core.DefEq G.1 G.2 e12457 e12456 false :=
  baseFull (.defeq_red e12457 e12459 e12456 false false true (h21018 s) (fun _ => h21439 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21441 (s : Reads G) : Core.DefEq G.1 G.2 e12440 e12456 false :=
  baseFull (.defeq_red e12440 e12457 e12456 false false true (h21016 s) (fun _ => h21440 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21442 (s : Reads G) : Core.DefEq G.1 G.2 e12456 e12440 false :=
  baseFull (.defeq_symm e12456 e12440 false false (h21441 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21443 (s : Reads G) : Core.DefEq G.1 G.2 e12096 e12440 false :=
  baseFull (.defeq_red e12096 e12456 e12440 false false true (h21015 s) (fun _ => h21442 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h21444 (s : Reads G) : Core.Check G.1 G.2 e12417 e12441 :=
  baseFull (.check_app_open e12416 e12143 e12442 e12440 e12441 e12096 e12441 (h21012 s) (.inl rfl) (h21013 s) (fun _ => h21443 s) trivial (by exact plugCorrect [e12143] rfl e12441 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21446 (s : Reads G) : Core.Check G.1 G.2 e12418 e1 :=
  baseFull (.check_app e12364 e12417 e12454 e12441 e1 e12441 e1 (h21006 s) (.inl rfl) (h21444 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12417] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21447 (s : Reads G) : Core.Check G.1 G.2 e12346 e12443 :=
  baseFull (.check_app e12345 e8793 e12444 e8782 e12443 e8782 e12443 (h21009 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e12443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21448 (s : Reads G) : Core.Check G.1 G.2 e12419 e12442 :=
  baseFull (.check_app e12346 e12415 e12443 e12105 e12442 e12105 e12442 (h21447 s) (.inl rfl) (h21011 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12415] rfl e12442 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21449 (s : Reads G) : Core.Check G.1 G.2 e12420 e12441 :=
  baseFull (.check_app_open e12419 e12143 e12442 e12440 e12441 e12096 e12441 (h21448 s) (.inl rfl) (h21013 s) (fun _ => h21443 s) trivial (by exact plugCorrect [e12143] rfl e12441 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21451 (s : Reads G) : Core.Check G.1 G.2 e12421 e1 :=
  baseFull (.check_app e12364 e12420 e12454 e12441 e1 e12441 e1 (h21006 s) (.inl rfl) (h21449 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12420] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21452 (s : Reads G) : Core.DefEq G.1 G.2 e12412 e12366 true :=
  baseFull (.defeq_lam e12105 e12105 e12411 e12365 e12418 e12421 8 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12415] rfl e12411 0 (by decide)) (by exact plugCorrect [e12415] rfl e12365 0 (by decide)) (fun _ => h20955 s) ⟨e1,e1,false,(fun _ => h21446 s),(fun _ => h21451 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h21459 (s : Reads G) : Core.DefEq G.1 G.2 e12413 e12367 true :=
  baseFull (.defeq_app e12108 e12412 e12108 e12366 true true (fun h => (h rfl).elim) (fun _ => h21452 s) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e12105,e12107,e12412]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e12105,e12107,e12366]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21464 (s : Reads G) : Core.DefEq G.1 G.2 e12414 e12368 true :=
  baseFull (.defeq_app e12413 e12122 e12367 e12122 true true (fun _ => h21459 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e12105,e12107,e12412,e12122]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e12105,e12107,e12366,e12122]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h21465 (s : Reads G) : Core.DefEq G.1 G.2 e12275 e12368 true :=
  baseFull (.defeq_red e12275 e12414 e12368 true true true (h20863 s) (fun _ => h21464 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21466 (s : Reads G) : Core.DefEq G.1 G.2 e12368 e12275 true :=
  baseFull (.defeq_symm e12368 e12275 true true (h21465 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21467 (s : Reads G) : Core.DefEq G.1 G.2 e12278 e12275 true :=
  baseFull (.defeq_red e12278 e12368 e12275 true true true (h20766 s) (fun _ => h21466 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21468 (s : Reads G) : Core.DefEq G.1 G.2 e12261 e12275 true :=
  baseFull (.defeq_red e12261 e12278 e12275 true true true (h20549 s) (fun _ => h21467 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21469 (s : Reads G) : Core.DefEq G.1 G.2 e12275 e12261 true :=
  baseFull (.defeq_symm e12275 e12261 true true (h21468 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21470 (s : Reads G) : Core.DefEq G.1 G.2 e12269 e12261 true :=
  baseFull (.defeq_red e12269 e12275 e12261 true true true (h20546 s) (fun _ => h21469 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21471 (s : Reads G) : Core.DefEq G.1 G.2 e12154 e12261 true :=
  baseFull (.defeq_red e12154 e12269 e12261 true true true (h20540 s) (fun _ => h21470 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21472 (s : Reads G) : Core.DefEq G.1 G.2 e12261 e12154 true :=
  baseFull (.defeq_symm e12261 e12154 true true (h21471 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21473 (s : Reads G) : Core.DefEq G.1 G.2 e12156 e12154 true :=
  baseFull (.defeq_red e12156 e12261 e12154 true true true (h20522 s) (fun _ => h21472 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21474 (s : Reads G) : Core.DefEq G.1 G.2 e12148 e12154 true :=
  baseFull (.defeq_red e12148 e12156 e12154 true true true (h20301 s) (fun _ => h21473 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21475 (s : Reads G) : Core.DefEq G.1 G.2 e12154 e12148 true :=
  baseFull (.defeq_symm e12154 e12148 true true (h21474 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21476 (s : Reads G) : Core.DefEq G.1 G.2 e12146 e12148 true :=
  baseFull (.defeq_red e12146 e12154 e12148 true true true (h20299 s) (fun _ => h21475 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h21482 (s : Reads G) : Core.Check G.1 G.2 e12097 e12658 :=
  baseFull (.check_app e1664 e6837 e11602 e1 e11601 e1 e12658 (h19016 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e11601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21494 (s : Reads G) : Core.Check G.1 G.2 e12095 e28 :=
  baseFull (.check_app e41 e6837 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21495 (s : Reads G) : Core.Check G.1 G.2 e12659 e1 :=
  baseFull (.check_fvar 7 e1 ⟨by decide, by decide⟩)

private theorem h21497 (s : Reads G) : Core.Check G.1 G.2 e12660 e9 :=
  baseFull (.check_app e12095 e12659 e28 e1 e9 e1 e9 (h21494 s) (.inl rfl) (h21495 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12659] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21500 (s : Reads G) : Core.Check G.1 G.2 e12661 e0 :=
  baseFull (.check_app e1496 e12659 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h21495 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12659] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21502 (s : Reads G) : Core.Check G.1 G.2 e12662 e0 :=
  baseFull (.check_pi e12661 e1 e1 e0 e0 8 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12665] rfl e1 0 (by decide)) (h21500 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h21504 (s : Reads G) : Core.Check G.1 G.2 e12663 e12666 :=
  baseFull (.check_lam e12660 e12662 e12662 e0 e0 e9 8 Level.zero (by decide) (by exact plugCorrect [e12664] rfl e12662 0 (by decide)) (h21497 s) (.inl rfl) (h21502 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21510 (s : Reads G) : Core.Check G.1 G.2 e12100 e12158 :=
  baseFull (.check_lam e1 e12099 e12663 e12666 e12157 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12659] rfl e12099 0 (by decide)) (h1 s) (.inl rfl) (h21504 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h21517 (s : Reads G) : Core.Check G.1 G.2 e12101 e12671 :=
  baseFull (.check_app e12097 e12100 e12658 e12158 e12657 e12158 e12671 (h21482 s) (.inl rfl) (h21510 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12100] rfl e12657 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21518 (s : Reads G) : Core.Check G.1 G.2 e6137 e1 :=
  baseFull (.check_app e32 e6135 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21524 (s : Reads G) : Core.Check G.1 G.2 e12102 e12675 :=
  baseFull (.check_app e12101 e6137 e12671 e1 e12670 e1 e12675 (h21517 s) (.inl rfl) (h21518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6137] rfl e12670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21528 (s : Reads G) : Core.Check G.1 G.2 e12144 e12677 :=
  baseFull (.check_app e12102 e12143 e12675 e12096 e12674 e12096 e12677 (h21524 s) (.inl rfl) (h21013 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12143] rfl e12674 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21555 (s : Reads G) : Core.Check G.1 G.2 e12678 e1 :=
  baseFull (.check_app e32 e12659 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h21495 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12659] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21557 (s : Reads G) : Core.Check G.1 G.2 e12679 e9 :=
  baseFull (.check_app e12095 e12678 e28 e1 e9 e1 e9 (h21494 s) (.inl rfl) (h21555 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12678] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21573 (s : Reads G) : Core.Check G.1 G.2 e12680 e0 :=
  baseFull (.check_app e1496 e12678 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h21555 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12678] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21588 (s : Reads G) : Core.Check G.1 G.2 e12105 e9 :=
  baseFull (.check_app e4523 e6837 e28 e1 e9 e1 e9 (h661 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21604 (s : Reads G) : Core.Check G.1 G.2 e12106 e12710 :=
  baseFull (.check_app e1712 e12105 e9192 e9 e9191 e9 e12710 (h13244 s) (.inl rfl) (h21588 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12105] rfl e9191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21609 (s : Reads G) : Core.Check G.1 G.2 e12107 e12705 :=
  baseFull (.check_app e8843 e6837 e9199 e1 e9198 e1 e12705 (h13267 s) (.inl rfl) (h7144 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6837] rfl e9198 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21611 (s : Reads G) : Core.Check G.1 G.2 e12108 e12709 :=
  baseFull (.check_app e12106 e12107 e12710 e12705 e12709 e12705 e12709 (h21604 s) (.inl rfl) (h21609 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12107] rfl e12709 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21620 (s : Reads G) : Core.Check G.1 G.2 e12698 e12680 :=
  baseFull (.check_fvar 9 e12680 ⟨by decide, by decide⟩)

private theorem h21621 (s : Reads G) : Core.Red G.1 G.2 e12680 e12715 :=
  baseFull (.red_app e1496 e10461 e12678 (h16398 s) ⟨by decide, by decide⟩)

private theorem h21622 (s : Reads G) : Core.Red G.1 G.2 e12715 e12716 :=
  baseFull (.red_app e10461 e10468 e12678 (h16410 s) ⟨by decide, by decide⟩)

private theorem h21627 (s : Reads G) : Core.Red G.1 G.2 e12716 e12717 :=
  baseFull (.red_beta e1 e10467 e12678 e12717 (by exact plugCorrect [e12678] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21635 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12659 true :=
  baseFull (.stuck_fvar e12659 e1 7 [] (by decide) (Spine.spine_head e12659 (fun _ _ h => nomatch h)))

private theorem h21636 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12678 false :=
  baseFull (.stuck_succ 2 e12659 e12659 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h21635 s))

private theorem h21637 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e12678 e12659 :=
  baseFull (.nat_safe_stuck e32 e12659 (h21636 s) ⟨by decide, by decide⟩)

private theorem h21638 (s : Reads G) : Core.Red G.1 G.2 e12717 e12718 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e10465) (mj := e12678) (ts := []) (x := e12659) (safe := e12659) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h21637 s)

private theorem h21639 (s : Reads G) : Core.Red G.1 G.2 e12718 e12719 :=
  baseFull (.red_app e10499 e10504 e12659 (h16543 s) ⟨by decide, by decide⟩)

private theorem h21645 (s : Reads G) : Core.Red G.1 G.2 e12719 e12722 :=
  baseFull (.red_beta e1 e10503 e12659 e12722 (by exact plugCorrect [e12659] rfl e10503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21653 (s : Reads G) : Core.Red G.1 G.2 e12720 e12726 :=
  baseFull (.red_beta e1 e10464 e12659 e12726 (by exact plugCorrect [e12659] rfl e10464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21654 (s : Reads G) : Core.Red G.1 G.2 e12722 e12727 :=
  baseFull (.red_app e12720 e12726 e12721 (h21653 s) ⟨by decide, by decide⟩)

private theorem h21659 (s : Reads G) : Core.Red G.1 G.2 e12727 e12728 :=
  baseFull (.red_beta e0 e12725 e12721 e12728 (by exact plugCorrect [e12721] rfl e12725 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21660 (s : Reads G) : Core.Red G.1 G.2 e12722 e12728 :=
  baseFull (.red_trans e12722 e12727 e12728 (h21654 s) (h21659 s) ⟨by decide, by decide⟩)

private theorem h21661 (s : Reads G) : Core.Red G.1 G.2 e12719 e12728 :=
  baseFull (.red_trans e12719 e12722 e12728 (h21645 s) (h21660 s) ⟨by decide, by decide⟩)

private theorem h21662 (s : Reads G) : Core.Red G.1 G.2 e12718 e12728 :=
  baseFull (.red_trans e12718 e12719 e12728 (h21639 s) (h21661 s) ⟨by decide, by decide⟩)

private theorem h21663 (s : Reads G) : Core.Red G.1 G.2 e12717 e12728 :=
  baseFull (.red_trans e12717 e12718 e12728 (h21638 s) (h21662 s) ⟨by decide, by decide⟩)

private theorem h21664 (s : Reads G) : Core.Red G.1 G.2 e12716 e12728 :=
  baseFull (.red_trans e12716 e12717 e12728 (h21627 s) (h21663 s) ⟨by decide, by decide⟩)

private theorem h21665 (s : Reads G) : Core.Red G.1 G.2 e12715 e12728 :=
  baseFull (.red_trans e12715 e12716 e12728 (h21622 s) (h21664 s) ⟨by decide, by decide⟩)

private theorem h21666 (s : Reads G) : Core.Red G.1 G.2 e12680 e12728 :=
  baseFull (.red_trans e12680 e12715 e12728 (h21621 s) (h21665 s) ⟨by decide, by decide⟩)

private theorem h21697 (s : Reads G) : Core.Check G.1 G.2 e12699 e12723 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e12723) (b := e12721) (h21620 s) (.inr (h21666 s)) rfl rfl rfl

private theorem h21702 (s : Reads G) : Core.Red G.1 G.2 e12723 e12737 :=
  baseFull (.red_beta e1 e1489 e12659 e12737 (by exact plugCorrect [e12659] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21706 (s : Reads G) : Core.Check G.1 G.2 e12700 e12739 :=
  baseFull (.check_app e12699 e12110 e12723 e1 e12736 e1 e12739 (h21697 s) (.inr (h21702 s)) (h20997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12110] rfl e12736 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21721 (s : Reads G) : Core.Check G.1 G.2 e12681 e12745 :=
  baseFull (.check_app e12113 e12659 e12437 e1 e12436 e1 e12745 (h21008 s) (.inl rfl) (h21495 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12659] rfl e12436 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21723 (s : Reads G) : Core.Check G.1 G.2 e12682 e12744 :=
  baseFull (.check_app e12681 e11130 e12745 e8782 e12744 e11761 e12744 (h21721 s) (.inl rfl) (h19437 s) (fun _ => h19539 s) (by exact plugCorrect [e11130] rfl e12744 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21724 (s : Reads G) : Core.Check G.1 G.2 e12711 e12105 :=
  baseFull (.check_fvar 10 e12105 ⟨by decide, by decide⟩)

private theorem h21726 (s : Reads G) : Core.Check G.1 G.2 e12712 e12743 :=
  baseFull (.check_app e12682 e12711 e12744 e12105 e12743 e12105 e12743 (h21723 s) (.inl rfl) (h21724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12711] rfl e12743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21727 (s : Reads G) : Core.Check G.1 G.2 e12691 e12679 :=
  baseFull (.check_fvar 8 e12679 ⟨by decide, by decide⟩)

private theorem h21728 (s : Reads G) : Core.Red G.1 G.2 e12679 e12746 :=
  baseFull (.red_app e12095 e12455 e12678 (h21014 s) ⟨by decide, by decide⟩)

private theorem h21729 (s : Reads G) : Core.Red G.1 G.2 e12742 e12747 :=
  baseFull (.red_app e12095 e12455 e12741 (h21014 s) ⟨by decide, by decide⟩)

private theorem h21730 (s : Reads G) : Core.Red G.1 G.2 e12747 e12748 :=
  baseFull (.red_app e12455 e12458 e12741 (h21017 s) ⟨by decide, by decide⟩)

private theorem h21731 (s : Reads G) : Core.Red G.1 G.2 e12746 e12749 :=
  baseFull (.red_app e12455 e12458 e12678 (h21017 s) ⟨by decide, by decide⟩)

private theorem h21732 (s : Reads G) : Core.Red G.1 G.2 e12749 e12750 :=
  baseFull (.red_app e12458 e12461 e12678 (h21020 s) ⟨by decide, by decide⟩)

private theorem h21733 (s : Reads G) : Core.Red G.1 G.2 e12748 e12751 :=
  baseFull (.red_app e12458 e12461 e12741 (h21020 s) ⟨by decide, by decide⟩)

private theorem h21734 (s : Reads G) : Core.Red G.1 G.2 e12740 e12752 :=
  baseFull (.red_app e1313 e7715 e12659 (h9689 s) ⟨by decide, by decide⟩)

private theorem h21735 (s : Reads G) : Core.Red G.1 G.2 e12741 e12753 :=
  baseFull (.red_app e12740 e12752 e1318 (h21734 s) ⟨by decide, by decide⟩)

private theorem h21736 (s : Reads G) : Core.Red G.1 G.2 e12752 e12754 :=
  baseFull (.red_app e7715 e7727 e12659 (h9713 s) ⟨by decide, by decide⟩)

private theorem h21737 (s : Reads G) : Core.Red G.1 G.2 e12753 e12755 :=
  baseFull (.red_app e12752 e12754 e1318 (h21736 s) ⟨by decide, by decide⟩)

private theorem h21738 (s : Reads G) : Core.Red G.1 G.2 e12754 e12756 :=
  baseFull (.red_app e7727 e7762 e12659 (h9776 s) ⟨by decide, by decide⟩)

private theorem h21743 (s : Reads G) : Core.Red G.1 G.2 e12756 e12759 :=
  baseFull (.red_beta e1 e7761 e12659 e12759 (by exact plugCorrect [e12659] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21744 (s : Reads G) : Core.Red G.1 G.2 e12754 e12759 :=
  baseFull (.red_trans e12754 e12756 e12759 (h21738 s) (h21743 s) ⟨by decide, by decide⟩)

private theorem h21745 (s : Reads G) : Core.Red G.1 G.2 e12755 e12760 :=
  baseFull (.red_app e12754 e12759 e1318 (h21744 s) ⟨by decide, by decide⟩)

private theorem h21748 (s : Reads G) : Core.Red G.1 G.2 e12760 e12761 :=
  baseFull (.red_beta e1 e12758 e1318 e12761 (by exact plugCorrect [e1318] rfl e12758 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21749 (s : Reads G) : Core.Red G.1 G.2 e12755 e12761 :=
  baseFull (.red_trans e12755 e12760 e12761 (h21745 s) (h21748 s) ⟨by decide, by decide⟩)

private theorem h21750 (s : Reads G) : Core.Red G.1 G.2 e12757 e12762 :=
  baseFull (.red_app e7758 e7773 e12659 (h9796 s) ⟨by decide, by decide⟩)

private theorem h21751 (s : Reads G) : Core.Red G.1 G.2 e12761 e12763 :=
  baseFull (.red_app e12757 e12762 e1318 (h21750 s) ⟨by decide, by decide⟩)

private theorem h21752 (s : Reads G) : Core.Red G.1 G.2 e12762 e12764 :=
  baseFull (.red_app e7773 e7778 e12659 (h9806 s) ⟨by decide, by decide⟩)

private theorem h21753 (s : Reads G) : Core.Red G.1 G.2 e12763 e12765 :=
  baseFull (.red_app e12762 e12764 e1318 (h21752 s) ⟨by decide, by decide⟩)

private theorem h21754 (s : Reads G) : Core.Red G.1 G.2 e12764 e12766 :=
  baseFull (.red_app e7778 e1309 e12659 (h9816 s) ⟨by decide, by decide⟩)

private theorem h21755 (s : Reads G) : Core.Red G.1 G.2 e12765 e12767 :=
  baseFull (.red_app e12764 e12766 e1318 (h21754 s) ⟨by decide, by decide⟩)

private theorem h21763 (s : Reads G) : Core.Red G.1 G.2 e12768 e12771 :=
  baseFull (.red_beta e1 e1307 e12659 e12771 (by exact plugCorrect [e12659] rfl e1307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21764 (s : Reads G) : Core.Red G.1 G.2 e12769 e12772 :=
  baseFull (.red_app e12768 e12771 e1318 (h21763 s) ⟨by decide, by decide⟩)

private theorem h21767 (s : Reads G) : Core.Red G.1 G.2 e12772 e12773 :=
  baseFull (.red_beta e1 e12770 e1318 e12773 (by exact plugCorrect [e1318] rfl e12770 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21768 (s : Reads G) : Core.Red G.1 G.2 e12769 e12773 :=
  baseFull (.red_trans e12769 e12772 e12773 (h21764 s) (h21767 s) ⟨by decide, by decide⟩)

private theorem h21769 (s : Reads G) : Core.Red G.1 G.2 e12773 e12774 :=
  baseFull (.red_app e7789 e7805 e12659 (h9858 s) ⟨by decide, by decide⟩)

private theorem h21770 (s : Reads G) : Core.Red G.1 G.2 e12774 e12775 :=
  baseFull (.red_app e7805 e7823 e12659 (h9900 s) ⟨by decide, by decide⟩)

private theorem h21771 (s : Reads G) : Core.Red G.1 G.2 e12775 e12776 :=
  baseFull (.red_app e7823 e7964 e12659 (h10206 s) ⟨by decide, by decide⟩)

private theorem h21772 (s : Reads G) : Core.Red G.1 G.2 e12776 e12777 :=
  baseFull (.red_app e7964 e7969 e12659 (h10211 s) ⟨by decide, by decide⟩)

private theorem h21773 (s : Reads G) : Core.Red G.1 G.2 e12777 e12778 :=
  baseFull (.red_app e7969 e7980 e12659 (h10237 s) ⟨by decide, by decide⟩)

private theorem h21784 (s : Reads G) : Core.Red G.1 G.2 e12778 e12783 :=
  baseFull (.red_beta e1 e7979 e12659 e12783 (by exact plugCorrect [e12659] rfl e7979 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21785 (s : Reads G) : Core.Red G.1 G.2 e12777 e12783 :=
  baseFull (.red_trans e12777 e12778 e12783 (h21773 s) (h21784 s) ⟨by decide, by decide⟩)

private theorem h21786 (s : Reads G) : Core.Red G.1 G.2 e12779 e12784 :=
  baseFull (.red_app e1285 e7998 e12659 (h10268 s) ⟨by decide, by decide⟩)

private theorem h21787 (s : Reads G) : Core.Red G.1 G.2 e12780 e12785 :=
  baseFull (.red_app e12779 e12784 e7910 (h21786 s) ⟨by decide, by decide⟩)

private theorem h21788 (s : Reads G) : Core.Red G.1 G.2 e12781 e12786 :=
  baseFull (.red_app e12780 e12785 e1290 (h21787 s) ⟨by decide, by decide⟩)

private theorem h21789 (s : Reads G) : Core.Red G.1 G.2 e12782 e12787 :=
  baseFull (.red_app e12781 e12786 e1298 (h21788 s) ⟨by decide, by decide⟩)

private theorem h21790 (s : Reads G) : Core.Red G.1 G.2 e12783 e12788 :=
  baseFull (.red_app e12782 e12787 e7949 (h21789 s) ⟨by decide, by decide⟩)

private theorem h21791 (s : Reads G) : Core.Red G.1 G.2 e12784 e12789 :=
  baseFull (.red_app e7998 e8021 e12659 (h10310 s) ⟨by decide, by decide⟩)

private theorem h21815 (s : Reads G) : Core.Red G.1 G.2 e12789 e12802 :=
  baseFull (.red_beta e1 e8020 e12659 e12802 (by exact plugCorrect [e12659] rfl e8020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21816 (s : Reads G) : Core.Red G.1 G.2 e12784 e12802 :=
  baseFull (.red_trans e12784 e12789 e12802 (h21791 s) (h21815 s) ⟨by decide, by decide⟩)

private theorem h21817 (s : Reads G) : Core.Red G.1 G.2 e12785 e12803 :=
  baseFull (.red_app e12784 e12802 e7910 (h21816 s) ⟨by decide, by decide⟩)

private theorem h21826 (s : Reads G) : Core.Red G.1 G.2 e12803 e12808 :=
  baseFull (.red_beta e1 e12801 e7910 e12808 (by exact plugCorrect [e7910] rfl e12801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21827 (s : Reads G) : Core.Red G.1 G.2 e12785 e12808 :=
  baseFull (.red_trans e12785 e12803 e12808 (h21817 s) (h21826 s) ⟨by decide, by decide⟩)

private theorem h21828 (s : Reads G) : Core.Red G.1 G.2 e12786 e12809 :=
  baseFull (.red_app e12785 e12808 e1290 (h21827 s) ⟨by decide, by decide⟩)

private theorem h21836 (s : Reads G) : Core.Red G.1 G.2 e12809 e12813 :=
  baseFull (.red_beta e8006 e12807 e1290 e12813 (by exact plugCorrect [e1290] rfl e12807 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21837 (s : Reads G) : Core.Red G.1 G.2 e12786 e12813 :=
  baseFull (.red_trans e12786 e12809 e12813 (h21828 s) (h21836 s) ⟨by decide, by decide⟩)

private theorem h21838 (s : Reads G) : Core.Red G.1 G.2 e12787 e12814 :=
  baseFull (.red_app e12786 e12813 e1298 (h21837 s) ⟨by decide, by decide⟩)

private theorem h21845 (s : Reads G) : Core.Red G.1 G.2 e12814 e12818 :=
  baseFull (.red_beta e8010 e12812 e1298 e12818 (by exact plugCorrect [e1298] rfl e12812 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21846 (s : Reads G) : Core.Red G.1 G.2 e12787 e12818 :=
  baseFull (.red_trans e12787 e12814 e12818 (h21838 s) (h21845 s) ⟨by decide, by decide⟩)

private theorem h21847 (s : Reads G) : Core.Red G.1 G.2 e12788 e12819 :=
  baseFull (.red_app e12787 e12818 e7949 (h21846 s) ⟨by decide, by decide⟩)

private theorem h21848 (s : Reads G) : Core.Red G.1 G.2 e12793 e12820 :=
  baseFull (.red_app e7988 e8059 e12792 (h10384 s) ⟨by decide, by decide⟩)

private theorem h21849 (s : Reads G) : Core.Red G.1 G.2 e12804 e12821 :=
  baseFull (.red_app e12793 e12820 e7910 (h21848 s) ⟨by decide, by decide⟩)

private theorem h21850 (s : Reads G) : Core.Red G.1 G.2 e12811 e12822 :=
  baseFull (.red_app e12804 e12821 e12810 (h21849 s) ⟨by decide, by decide⟩)

private theorem h21851 (s : Reads G) : Core.Red G.1 G.2 e12818 e12823 :=
  baseFull (.red_app e12811 e12822 e12817 (h21850 s) ⟨by decide, by decide⟩)

private theorem h21852 (s : Reads G) : Core.Red G.1 G.2 e12819 e12824 :=
  baseFull (.red_app e12818 e12823 e7949 (h21851 s) ⟨by decide, by decide⟩)

private theorem h21880 (s : Reads G) : Core.Red G.1 G.2 e12820 e12837 :=
  baseFull (.red_beta e2359 e8058 e12792 e12837 (by exact plugCorrect [e12792] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21881 (s : Reads G) : Core.Red G.1 G.2 e12821 e12838 :=
  baseFull (.red_app e12820 e12837 e7910 (h21880 s) ⟨by decide, by decide⟩)

private theorem h21888 (s : Reads G) : Core.Red G.1 G.2 e12838 e12841 :=
  baseFull (.red_beta e1 e12836 e7910 e12841 (by exact plugCorrect [e7910] rfl e12836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21889 (s : Reads G) : Core.Red G.1 G.2 e12821 e12841 :=
  baseFull (.red_trans e12821 e12838 e12841 (h21881 s) (h21888 s) ⟨by decide, by decide⟩)

private theorem h21890 (s : Reads G) : Core.Red G.1 G.2 e12822 e12842 :=
  baseFull (.red_app e12821 e12841 e12810 (h21889 s) ⟨by decide, by decide⟩)

private theorem h21901 (s : Reads G) : Core.Red G.1 G.2 e12842 e12846 :=
  baseFull (.red_beta e12825 e12840 e12810 e12846 (by exact plugCorrect [e12810] rfl e12840 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21902 (s : Reads G) : Core.Red G.1 G.2 e12822 e12846 :=
  baseFull (.red_trans e12822 e12842 e12846 (h21890 s) (h21901 s) ⟨by decide, by decide⟩)

private theorem h21903 (s : Reads G) : Core.Red G.1 G.2 e12823 e12847 :=
  baseFull (.red_app e12822 e12846 e12817 (h21902 s) ⟨by decide, by decide⟩)

private theorem h21916 (s : Reads G) : Core.Red G.1 G.2 e12847 e12852 :=
  baseFull (.red_beta e12827 e12845 e12817 e12852 (by exact plugCorrect [e12817] rfl e12845 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21929 (s : Reads G) : Core.Red G.1 G.2 e12852 e12856 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e12792) (z := e12810) (s := e12850) (mj := e7910) (ts := []) (x := e56) (safe := e1315) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h10087 s)

private theorem h21950 (s : Reads G) : Core.Red G.1 G.2 e12853 e12866 :=
  baseFull (.red_beta e2359 e7918 e12792 e12866 (by exact plugCorrect [e12792] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21951 (s : Reads G) : Core.Red G.1 G.2 e12854 e12867 :=
  baseFull (.red_app e12853 e12866 e12810 (h21950 s) ⟨by decide, by decide⟩)

private theorem h21965 (s : Reads G) : Core.Red G.1 G.2 e12867 e12872 :=
  baseFull (.red_beta e12825 e12865 e12810 e12872 (by exact plugCorrect [e12810] rfl e12865 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21966 (s : Reads G) : Core.Red G.1 G.2 e12854 e12872 :=
  baseFull (.red_trans e12854 e12867 e12872 (h21951 s) (h21965 s) ⟨by decide, by decide⟩)

private theorem h21967 (s : Reads G) : Core.Red G.1 G.2 e12855 e12873 :=
  baseFull (.red_app e12854 e12872 e12850 (h21966 s) ⟨by decide, by decide⟩)

private theorem h21978 (s : Reads G) : Core.Red G.1 G.2 e12873 e12877 :=
  baseFull (.red_beta e12859 e12871 e12850 e12877 (by exact plugCorrect [e12850] rfl e12871 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21979 (s : Reads G) : Core.Red G.1 G.2 e12855 e12877 :=
  baseFull (.red_trans e12855 e12873 e12877 (h21967 s) (h21978 s) ⟨by decide, by decide⟩)

private theorem h21980 (s : Reads G) : Core.Red G.1 G.2 e12856 e12878 :=
  baseFull (.red_app e12855 e12877 e56 (h21979 s) ⟨by decide, by decide⟩)

private theorem h21986 (s : Reads G) : Core.Red G.1 G.2 e12878 e12881 :=
  baseFull (.red_beta e1 e12876 e56 e12881 (by exact plugCorrect [e56] rfl e12876 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21992 (s : Reads G) : Core.Red G.1 G.2 e12879 e12884 :=
  baseFull (.red_beta e1 e12849 e56 e12884 (by exact plugCorrect [e56] rfl e12849 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21993 (s : Reads G) : Core.Red G.1 G.2 e12881 e12885 :=
  baseFull (.red_app e12879 e12884 e12880 (h21992 s) ⟨by decide, by decide⟩)

private theorem h21995 (s : Reads G) : Core.Red G.1 G.2 e12885 e12883 :=
  baseFull (.red_beta e12882 e12883 e12880 e12883 (by exact plugCorrect [e12880] rfl e12883 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h21998 (s : Reads G) : Core.Red G.1 G.2 e12883 e12886 :=
  baseFull (.red_beta e1 e12816 e56 e12886 (by exact plugCorrect [e56] rfl e12816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22006 (s : Reads G) : Core.Red G.1 G.2 e12815 e12890 :=
  baseFull (.red_beta e1 e1297 e12659 e12890 (by exact plugCorrect [e12659] rfl e1297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22007 (s : Reads G) : Core.Red G.1 G.2 e12886 e12891 :=
  baseFull (.red_app e12815 e12890 e56 (h22006 s) ⟨by decide, by decide⟩)

private theorem h22010 (s : Reads G) : Core.Red G.1 G.2 e12891 e12892 :=
  baseFull (.red_beta e1 e12889 e56 e12892 (by exact plugCorrect [e56] rfl e12889 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22011 (s : Reads G) : Core.Red G.1 G.2 e12886 e12892 :=
  baseFull (.red_trans e12886 e12891 e12892 (h22007 s) (h22010 s) ⟨by decide, by decide⟩)

private theorem h22012 (s : Reads G) : Core.Red G.1 G.2 e12883 e12892 :=
  baseFull (.red_trans e12883 e12886 e12892 (h21998 s) (h22011 s) ⟨by decide, by decide⟩)

private theorem h22013 (s : Reads G) : Core.Red G.1 G.2 e12885 e12892 :=
  baseFull (.red_trans e12885 e12883 e12892 (h21995 s) (h22012 s) ⟨by decide, by decide⟩)

private theorem h22014 (s : Reads G) : Core.Red G.1 G.2 e12881 e12892 :=
  baseFull (.red_trans e12881 e12885 e12892 (h21993 s) (h22013 s) ⟨by decide, by decide⟩)

private theorem h22015 (s : Reads G) : Core.Red G.1 G.2 e12878 e12892 :=
  baseFull (.red_trans e12878 e12881 e12892 (h21986 s) (h22014 s) ⟨by decide, by decide⟩)

private theorem h22016 (s : Reads G) : Core.Red G.1 G.2 e12856 e12892 :=
  baseFull (.red_trans e12856 e12878 e12892 (h21980 s) (h22015 s) ⟨by decide, by decide⟩)

private theorem h22017 (s : Reads G) : Core.Red G.1 G.2 e12852 e12892 :=
  baseFull (.red_trans e12852 e12856 e12892 (h21929 s) (h22016 s) ⟨by decide, by decide⟩)

private theorem h22018 (s : Reads G) : Core.Red G.1 G.2 e12847 e12892 :=
  baseFull (.red_trans e12847 e12852 e12892 (h21916 s) (h22017 s) ⟨by decide, by decide⟩)

private theorem h22019 (s : Reads G) : Core.Red G.1 G.2 e12823 e12892 :=
  baseFull (.red_trans e12823 e12847 e12892 (h21903 s) (h22018 s) ⟨by decide, by decide⟩)

private theorem h22020 (s : Reads G) : Core.Red G.1 G.2 e12824 e12893 :=
  baseFull (.red_app e12823 e12892 e7949 (h22019 s) ⟨by decide, by decide⟩)

private theorem h22024 (s : Reads G) : Core.Red G.1 G.2 e12893 e12895 :=
  baseFull (.red_beta e7971 e12888 e7949 e12895 (by exact plugCorrect [e7949] rfl e12888 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22025 (s : Reads G) : Core.Red G.1 G.2 e12824 e12895 :=
  baseFull (.red_trans e12824 e12893 e12895 (h22020 s) (h22024 s) ⟨by decide, by decide⟩)

private theorem h22026 (s : Reads G) : Core.Red G.1 G.2 e12894 e12896 :=
  baseFull (.red_app e8134 e7889 e12659 (h10598 s) ⟨by decide, by decide⟩)

private theorem h22027 (s : Reads G) : Core.Red G.1 G.2 e12896 e12897 :=
  baseFull (.red_app e7889 e8151 e12659 (h10601 s) ⟨by decide, by decide⟩)

private theorem h22028 (s : Reads G) : Core.Red G.1 G.2 e12897 e12898 :=
  baseFull (.red_app e8151 e8161 e12659 (h10625 s) ⟨by decide, by decide⟩)

private theorem h22035 (s : Reads G) : Core.Red G.1 G.2 e12898 e12902 :=
  baseFull (.red_beta e1 e8160 e12659 e12902 (by exact plugCorrect [e12659] rfl e8160 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22036 (s : Reads G) : Core.Red G.1 G.2 e12897 e12902 :=
  baseFull (.red_trans e12897 e12898 e12902 (h22028 s) (h22035 s) ⟨by decide, by decide⟩)

private theorem h22037 (s : Reads G) : Core.Red G.1 G.2 e12899 e12903 :=
  baseFull (.red_app e12779 e12784 e612 (h21786 s) ⟨by decide, by decide⟩)

private theorem h22038 (s : Reads G) : Core.Red G.1 G.2 e12900 e12904 :=
  baseFull (.red_app e12899 e12903 e1290 (h22037 s) ⟨by decide, by decide⟩)

private theorem h22039 (s : Reads G) : Core.Red G.1 G.2 e12901 e12905 :=
  baseFull (.red_app e12900 e12904 e1298 (h22038 s) ⟨by decide, by decide⟩)

private theorem h22040 (s : Reads G) : Core.Red G.1 G.2 e12902 e12906 :=
  baseFull (.red_app e12901 e12905 e7836 (h22039 s) ⟨by decide, by decide⟩)

private theorem h22041 (s : Reads G) : Core.Red G.1 G.2 e12903 e12907 :=
  baseFull (.red_app e12784 e12802 e612 (h21816 s) ⟨by decide, by decide⟩)

private theorem h22050 (s : Reads G) : Core.Red G.1 G.2 e12907 e12912 :=
  baseFull (.red_beta e1 e12801 e612 e12912 (by exact plugCorrect [e612] rfl e12801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22051 (s : Reads G) : Core.Red G.1 G.2 e12903 e12912 :=
  baseFull (.red_trans e12903 e12907 e12912 (h22041 s) (h22050 s) ⟨by decide, by decide⟩)

private theorem h22052 (s : Reads G) : Core.Red G.1 G.2 e12904 e12913 :=
  baseFull (.red_app e12903 e12912 e1290 (h22051 s) ⟨by decide, by decide⟩)

private theorem h22057 (s : Reads G) : Core.Red G.1 G.2 e12913 e12916 :=
  baseFull (.red_beta e8006 e12911 e1290 e12916 (by exact plugCorrect [e1290] rfl e12911 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22058 (s : Reads G) : Core.Red G.1 G.2 e12904 e12916 :=
  baseFull (.red_trans e12904 e12913 e12916 (h22052 s) (h22057 s) ⟨by decide, by decide⟩)

private theorem h22059 (s : Reads G) : Core.Red G.1 G.2 e12905 e12917 :=
  baseFull (.red_app e12904 e12916 e1298 (h22058 s) ⟨by decide, by decide⟩)

private theorem h22062 (s : Reads G) : Core.Red G.1 G.2 e12917 e12918 :=
  baseFull (.red_beta e8010 e12915 e1298 e12918 (by exact plugCorrect [e1298] rfl e12915 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22063 (s : Reads G) : Core.Red G.1 G.2 e12905 e12918 :=
  baseFull (.red_trans e12905 e12917 e12918 (h22059 s) (h22062 s) ⟨by decide, by decide⟩)

private theorem h22064 (s : Reads G) : Core.Red G.1 G.2 e12906 e12919 :=
  baseFull (.red_app e12905 e12918 e7836 (h22063 s) ⟨by decide, by decide⟩)

private theorem h22065 (s : Reads G) : Core.Red G.1 G.2 e12908 e12920 :=
  baseFull (.red_app e12793 e12820 e612 (h21848 s) ⟨by decide, by decide⟩)

private theorem h22066 (s : Reads G) : Core.Red G.1 G.2 e12914 e12921 :=
  baseFull (.red_app e12908 e12920 e12810 (h22065 s) ⟨by decide, by decide⟩)

private theorem h22067 (s : Reads G) : Core.Red G.1 G.2 e12918 e12922 :=
  baseFull (.red_app e12914 e12921 e12817 (h22066 s) ⟨by decide, by decide⟩)

private theorem h22068 (s : Reads G) : Core.Red G.1 G.2 e12919 e12923 :=
  baseFull (.red_app e12918 e12922 e7836 (h22067 s) ⟨by decide, by decide⟩)

private theorem h22069 (s : Reads G) : Core.Red G.1 G.2 e12920 e12924 :=
  baseFull (.red_app e12820 e12837 e612 (h21880 s) ⟨by decide, by decide⟩)

private theorem h22076 (s : Reads G) : Core.Red G.1 G.2 e12924 e12927 :=
  baseFull (.red_beta e1 e12836 e612 e12927 (by exact plugCorrect [e612] rfl e12836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22077 (s : Reads G) : Core.Red G.1 G.2 e12920 e12927 :=
  baseFull (.red_trans e12920 e12924 e12927 (h22069 s) (h22076 s) ⟨by decide, by decide⟩)

private theorem h22078 (s : Reads G) : Core.Red G.1 G.2 e12921 e12928 :=
  baseFull (.red_app e12920 e12927 e12810 (h22077 s) ⟨by decide, by decide⟩)

private theorem h22082 (s : Reads G) : Core.Red G.1 G.2 e12928 e12930 :=
  baseFull (.red_beta e12825 e12926 e12810 e12930 (by exact plugCorrect [e12810] rfl e12926 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22083 (s : Reads G) : Core.Red G.1 G.2 e12921 e12930 :=
  baseFull (.red_trans e12921 e12928 e12930 (h22078 s) (h22082 s) ⟨by decide, by decide⟩)

private theorem h22084 (s : Reads G) : Core.Red G.1 G.2 e12922 e12931 :=
  baseFull (.red_app e12921 e12930 e12817 (h22083 s) ⟨by decide, by decide⟩)

private theorem h22087 (s : Reads G) : Core.Red G.1 G.2 e12931 e12932 :=
  baseFull (.red_beta e12827 e12929 e12817 e12932 (by exact plugCorrect [e12817] rfl e12929 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22094 (s : Reads G) : Core.Red G.1 G.2 e12932 e12935 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e12792) (z := e12810) (s := e12850) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h22098 (s : Reads G) : Core.Red G.1 G.2 e12933 e12937 :=
  baseFull (.red_beta e2359 e8138 e12792 e12937 (by exact plugCorrect [e12792] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22099 (s : Reads G) : Core.Red G.1 G.2 e12934 e12938 :=
  baseFull (.red_app e12933 e12937 e12810 (h22098 s) ⟨by decide, by decide⟩)

private theorem h22101 (s : Reads G) : Core.Red G.1 G.2 e12938 e12939 :=
  baseFull (.red_beta e12825 e12936 e12810 e12939 (by exact plugCorrect [e12810] rfl e12936 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22102 (s : Reads G) : Core.Red G.1 G.2 e12934 e12939 :=
  baseFull (.red_trans e12934 e12938 e12939 (h22099 s) (h22101 s) ⟨by decide, by decide⟩)

private theorem h22103 (s : Reads G) : Core.Red G.1 G.2 e12935 e12940 :=
  baseFull (.red_app e12934 e12939 e12850 (h22102 s) ⟨by decide, by decide⟩)

private theorem h22105 (s : Reads G) : Core.Red G.1 G.2 e12940 e12810 :=
  baseFull (.red_beta e12859 e12810 e12850 e12810 (by exact plugCorrect [e12850] rfl e12810 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22108 (s : Reads G) : Core.Red G.1 G.2 e12810 e12941 :=
  baseFull (.red_beta e1 e1289 e12659 e12941 (by exact plugCorrect [e12659] rfl e1289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22109 (s : Reads G) : Core.Red G.1 G.2 e12940 e12941 :=
  baseFull (.red_trans e12940 e12810 e12941 (h22105 s) (h22108 s) ⟨by decide, by decide⟩)

private theorem h22110 (s : Reads G) : Core.Red G.1 G.2 e12935 e12941 :=
  baseFull (.red_trans e12935 e12940 e12941 (h22103 s) (h22109 s) ⟨by decide, by decide⟩)

private theorem h22111 (s : Reads G) : Core.Red G.1 G.2 e12932 e12941 :=
  baseFull (.red_trans e12932 e12935 e12941 (h22094 s) (h22110 s) ⟨by decide, by decide⟩)

private theorem h22112 (s : Reads G) : Core.Red G.1 G.2 e12931 e12941 :=
  baseFull (.red_trans e12931 e12932 e12941 (h22087 s) (h22111 s) ⟨by decide, by decide⟩)

private theorem h22113 (s : Reads G) : Core.Red G.1 G.2 e12922 e12941 :=
  baseFull (.red_trans e12922 e12931 e12941 (h22084 s) (h22112 s) ⟨by decide, by decide⟩)

private theorem h22114 (s : Reads G) : Core.Red G.1 G.2 e12923 e12942 :=
  baseFull (.red_app e12922 e12941 e7836 (h22113 s) ⟨by decide, by decide⟩)

private theorem h22116 (s : Reads G) : Core.Red G.1 G.2 e12942 e12659 :=
  baseFull (.red_beta e1288 e12659 e7836 e12659 (by exact plugCorrect [e7836] rfl e12659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22117 (s : Reads G) : Core.Red G.1 G.2 e12923 e12659 :=
  baseFull (.red_trans e12923 e12942 e12659 (h22114 s) (h22116 s) ⟨by decide, by decide⟩)

private theorem h22119 (s : Reads G) : Core.DefEq G.1 G.2 e12923 e12659 true :=
  baseFull (.defeq_red e12923 e12659 e12659 true true false (h22117 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12659 [] (Spine.spine_head e12659 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22120 (s : Reads G) : Core.DefEq G.1 G.2 e12919 e12659 true :=
  baseFull (.defeq_red e12919 e12923 e12659 true true true (h22068 s) (fun _ => h22119 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22121 (s : Reads G) : Core.DefEq G.1 G.2 e12906 e12659 true :=
  baseFull (.defeq_red e12906 e12919 e12659 true true true (h22064 s) (fun _ => h22120 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22122 (s : Reads G) : Core.DefEq G.1 G.2 e12902 e12659 true :=
  baseFull (.defeq_red e12902 e12906 e12659 true true true (h22040 s) (fun _ => h22121 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22123 (s : Reads G) : Core.DefEq G.1 G.2 e12897 e12659 true :=
  baseFull (.defeq_red e12897 e12902 e12659 true true true (h22036 s) (fun _ => h22122 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22124 (s : Reads G) : Core.DefEq G.1 G.2 e12896 e12659 true :=
  baseFull (.defeq_red e12896 e12897 e12659 true true true (h22027 s) (fun _ => h22123 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22125 (s : Reads G) : Core.DefEq G.1 G.2 e12894 e12659 true :=
  baseFull (.defeq_red e12894 e12896 e12659 true true true (h22026 s) (fun _ => h22124 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22126 (s : Reads G) : Core.DefEq G.1 G.2 e12895 e12678 true :=
  baseFull (.defeq_app_ev e32 e12894 e32 e12659 e12895 e12678 true true (fun h => (h rfl).elim) (fun _ => h22125 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]), (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22127 (s : Reads G) : Core.DefEq G.1 G.2 e12824 e12678 true :=
  baseFull (.defeq_red e12824 e12895 e12678 true true true (h22025 s) (fun _ => h22126 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22128 (s : Reads G) : Core.DefEq G.1 G.2 e12819 e12678 true :=
  baseFull (.defeq_red e12819 e12824 e12678 true true true (h21852 s) (fun _ => h22127 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22129 (s : Reads G) : Core.DefEq G.1 G.2 e12788 e12678 true :=
  baseFull (.defeq_red e12788 e12819 e12678 true true true (h21847 s) (fun _ => h22128 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22130 (s : Reads G) : Core.DefEq G.1 G.2 e12783 e12678 true :=
  baseFull (.defeq_red e12783 e12788 e12678 true true true (h21790 s) (fun _ => h22129 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22131 (s : Reads G) : Core.DefEq G.1 G.2 e12777 e12678 true :=
  baseFull (.defeq_red e12777 e12783 e12678 true true true (h21785 s) (fun _ => h22130 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22132 (s : Reads G) : Core.DefEq G.1 G.2 e12776 e12678 true :=
  baseFull (.defeq_red e12776 e12777 e12678 true true true (h21772 s) (fun _ => h22131 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22133 (s : Reads G) : Core.DefEq G.1 G.2 e12775 e12678 true :=
  baseFull (.defeq_red e12775 e12776 e12678 true true true (h21771 s) (fun _ => h22132 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22134 (s : Reads G) : Core.DefEq G.1 G.2 e12774 e12678 true :=
  baseFull (.defeq_red e12774 e12775 e12678 true true true (h21770 s) (fun _ => h22133 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22135 (s : Reads G) : Core.DefEq G.1 G.2 e12773 e12678 true :=
  baseFull (.defeq_red e12773 e12774 e12678 true true true (h21769 s) (fun _ => h22134 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22136 (s : Reads G) : Core.DefEq G.1 G.2 e12769 e12678 true :=
  baseFull (.defeq_red e12769 e12773 e12678 true true true (h21768 s) (fun _ => h22135 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22137 (s : Reads G) : Core.DefEq G.1 G.2 e12767 e12678 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e12767 e12678 e12678 e12678 [e12659,e1318] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h22136 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]) (by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h22138 (s : Reads G) : Core.DefEq G.1 G.2 e12765 e12678 false :=
  baseFull (.defeq_red e12765 e12767 e12678 false false true (h21755 s) (fun _ => h22137 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22139 (s : Reads G) : Core.DefEq G.1 G.2 e12763 e12678 false :=
  baseFull (.defeq_red e12763 e12765 e12678 false false true (h21753 s) (fun _ => h22138 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22140 (s : Reads G) : Core.DefEq G.1 G.2 e12761 e12678 false :=
  baseFull (.defeq_red e12761 e12763 e12678 false false true (h21751 s) (fun _ => h22139 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22141 (s : Reads G) : Core.DefEq G.1 G.2 e12755 e12678 false :=
  baseFull (.defeq_red e12755 e12761 e12678 false false true (h21749 s) (fun _ => h22140 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22142 (s : Reads G) : Core.DefEq G.1 G.2 e12753 e12678 false :=
  baseFull (.defeq_red e12753 e12755 e12678 false false true (h21737 s) (fun _ => h22141 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22143 (s : Reads G) : Core.DefEq G.1 G.2 e12741 e12678 false :=
  baseFull (.defeq_red e12741 e12753 e12678 false false true (h21735 s) (fun _ => h22142 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22148 (s : Reads G) : Core.DefEq G.1 G.2 e12751 e12750 false :=
  baseFull (.defeq_app e12461 e12741 e12461 e12678 false false (fun h => (h rfl).elim) (fun _ => h22143 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6837,e12741]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e6837,e12678]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h22149 (s : Reads G) : Core.DefEq G.1 G.2 e12748 e12750 false :=
  baseFull (.defeq_red e12748 e12751 e12750 false false true (h21733 s) (fun _ => h22148 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22150 (s : Reads G) : Core.DefEq G.1 G.2 e12750 e12748 false :=
  baseFull (.defeq_symm e12750 e12748 false false (h22149 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22151 (s : Reads G) : Core.DefEq G.1 G.2 e12749 e12748 false :=
  baseFull (.defeq_red e12749 e12750 e12748 false false true (h21732 s) (fun _ => h22150 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22152 (s : Reads G) : Core.DefEq G.1 G.2 e12746 e12748 false :=
  baseFull (.defeq_red e12746 e12749 e12748 false false true (h21731 s) (fun _ => h22151 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22153 (s : Reads G) : Core.DefEq G.1 G.2 e12748 e12746 false :=
  baseFull (.defeq_symm e12748 e12746 false false (h22152 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22154 (s : Reads G) : Core.DefEq G.1 G.2 e12747 e12746 false :=
  baseFull (.defeq_red e12747 e12748 e12746 false false true (h21730 s) (fun _ => h22153 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22155 (s : Reads G) : Core.DefEq G.1 G.2 e12742 e12746 false :=
  baseFull (.defeq_red e12742 e12747 e12746 false false true (h21729 s) (fun _ => h22154 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22156 (s : Reads G) : Core.DefEq G.1 G.2 e12746 e12742 false :=
  baseFull (.defeq_symm e12746 e12742 false false (h22155 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22157 (s : Reads G) : Core.DefEq G.1 G.2 e12679 e12742 false :=
  baseFull (.defeq_red e12679 e12746 e12742 false false true (h21728 s) (fun _ => h22156 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22159 (s : Reads G) : Core.Check G.1 G.2 e12713 e12738 :=
  baseFull (.check_app_open e12712 e12691 e12743 e12742 e12738 e12679 e12738 (h21726 s) (.inl rfl) (h21727 s) (fun _ => h22157 s) trivial (by exact plugCorrect [e12691] rfl e12738 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22161 (s : Reads G) : Core.Check G.1 G.2 e12714 e1 :=
  baseFull (.check_app e12700 e12713 e12739 e12738 e1 e12738 e1 (h21706 s) (.inl rfl) (h22159 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12713] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22163 (s : Reads G) : Core.Check G.1 G.2 e12702 e12706 :=
  baseFull (.check_lam e12105 e12701 e12714 e1 e1 e9 10 Level.zero (by decide) (by exact plugCorrect [e12711] rfl e12701 0 (by decide)) (h21588 s) (.inl rfl) (h22161 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22165 (s : Reads G) : Core.Check G.1 G.2 e12703 e12708 :=
  baseFull (.check_app e12108 e12702 e12709 e12706 e12708 e12706 e12708 (h21611 s) (.inl rfl) (h22163 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12702] rfl e12708 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22167 (s : Reads G) : Core.Check G.1 G.2 e12121 e9 :=
  baseFull (.check_app e193 e12105 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h21588 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12105] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22170 (s : Reads G) : Core.Check G.1 G.2 e12122 e12707 :=
  baseFull (.check_lam e12121 e6837 e6837 e1 e1 e9 7 Level.zero (by decide) (by exact plugCorrect [e12943] rfl e6837 0 (by decide)) (h22167 s) (.inl rfl) (h7144 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22172 (s : Reads G) : Core.Check G.1 G.2 e12704 e1 :=
  baseFull (.check_app e12703 e12122 e12708 e12707 e1 e12707 e1 (h22165 s) (.inl rfl) (h22170 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12122] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22174 (s : Reads G) : Core.Check G.1 G.2 e12697 e12944 :=
  baseFull (.check_lam e12680 e12696 e12704 e1 e1 e0 9 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12698] rfl e12696 0 (by decide)) (h21573 s) (.inl rfl) (h22172 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22176 (s : Reads G) : Core.Check G.1 G.2 e12690 e12945 :=
  baseFull (.check_lam e12679 e12689 e12697 e12944 e12944 e9 8 Level.zero (by decide) (by exact plugCorrect [e12691] rfl e12689 0 (by decide)) (h21557 s) (.inl rfl) (h22174 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22188 (s : Reads G) : Core.Check G.1 G.2 e12126 e12947 :=
  baseFull (.check_lam e1 e12125 e12690 e12945 e12946 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12659] rfl e12125 0 (by decide)) (h1 s) (.inl rfl) (h22176 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22207 (s : Reads G) : Core.Red G.1 G.2 e12948 e12952 :=
  baseFull (.red_beta e1 e12099 e12678 e12952 (by exact plugCorrect [e12678] rfl e12099 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22208 (s : Reads G) : Core.Red G.1 G.2 e12951 e12953 :=
  baseFull (.red_app e12948 e12952 e12691 (h22207 s) ⟨by decide, by decide⟩)

private theorem h22209 (s : Reads G) : Core.Red G.1 G.2 e12953 e12944 :=
  baseFull (.red_beta e12679 e12944 e12691 e12944 (by exact plugCorrect [e12691] rfl e12944 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22210 (s : Reads G) : Core.Red G.1 G.2 e12951 e12944 :=
  baseFull (.red_trans e12951 e12953 e12944 (h22208 s) (h22209 s) ⟨by decide, by decide⟩)

private theorem h22213 (s : Reads G) : Core.DefEq G.1 G.2 e12951 e12944 true :=
  baseFull (.defeq_red e12951 e12944 e12944 true true false (h22210 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12944 [] (Spine.spine_head e12944 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22214 (s : Reads G) : Core.DefEq G.1 G.2 e12944 e12951 true :=
  baseFull (.defeq_symm e12944 e12951 true true (h22213 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22215 (s : Reads G) : Core.DefEq G.1 G.2 e12945 e12950 true :=
  baseFull (.defeq_pi e12679 e12679 e12944 e12949 e12944 e12951 8 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12691] rfl e12944 0 (by decide)) (by exact plugCorrect [e12691] rfl e12949 0 (by decide)) (fun _ => h22214 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22216 (s : Reads G) : Core.DefEq G.1 G.2 e12947 e12226 true :=
  baseFull (.defeq_pi e1 e1 e12946 e12225 e12945 e12950 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12659] rfl e12946 0 (by decide)) (by exact plugCorrect [e12659] rfl e12225 0 (by decide)) (fun _ => h22215 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22218 (s : Reads G) : Core.Check G.1 G.2 e12145 e12676 :=
  baseFull (.check_app e12144 e12126 e12677 e12226 e12676 e12947 e12676 (h21528 s) (.inl rfl) (h22188 s) (fun _ => h22216 s) (by exact plugCorrect [e12126] rfl e12676 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22225 (s : Reads G) : Core.Red G.1 G.2 e12672 e12955 :=
  baseFull (.red_beta e1 e12099 e6137 e12955 (by exact plugCorrect [e6137] rfl e12099 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22226 (s : Reads G) : Core.Red G.1 G.2 e12676 e12956 :=
  baseFull (.red_app e12672 e12955 e12143 (h22225 s) ⟨by decide, by decide⟩)

private theorem h22228 (s : Reads G) : Core.Red G.1 G.2 e12956 e12954 :=
  baseFull (.red_beta e12096 e12954 e12143 e12954 (by exact plugCorrect [e12143] rfl e12954 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22229 (s : Reads G) : Core.Red G.1 G.2 e12676 e12954 :=
  baseFull (.red_trans e12676 e12956 e12954 (h22226 s) (h22228 s) ⟨by decide, by decide⟩)

private theorem h22230 (s : Reads G) : Core.Red G.1 G.2 e12072 e12957 :=
  baseFull (.red_app e1496 e10461 e6137 (h16398 s) ⟨by decide, by decide⟩)

private theorem h22231 (s : Reads G) : Core.Red G.1 G.2 e12957 e12958 :=
  baseFull (.red_app e10461 e10468 e6137 (h16410 s) ⟨by decide, by decide⟩)

private theorem h22234 (s : Reads G) : Core.Red G.1 G.2 e12958 e12959 :=
  baseFull (.red_beta e1 e10467 e6137 e12959 (by exact plugCorrect [e6137] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22239 (s : Reads G) : Core.Red G.1 G.2 e12959 e12960 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e10465) (mj := e6137) (ts := []) (x := e6135) (safe := e6135) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h20631 s)

private theorem h22240 (s : Reads G) : Core.Red G.1 G.2 e12960 e12961 :=
  baseFull (.red_app e10499 e10504 e6135 (h16543 s) ⟨by decide, by decide⟩)

private theorem h22246 (s : Reads G) : Core.Red G.1 G.2 e12961 e12964 :=
  baseFull (.red_beta e1 e10503 e6135 e12964 (by exact plugCorrect [e6135] rfl e10503 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22250 (s : Reads G) : Core.Red G.1 G.2 e12962 e12966 :=
  baseFull (.red_beta e1 e10464 e6135 e12966 (by exact plugCorrect [e6135] rfl e10464 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22251 (s : Reads G) : Core.Red G.1 G.2 e12964 e12967 :=
  baseFull (.red_app e12962 e12966 e12963 (h22250 s) ⟨by decide, by decide⟩)

private theorem h22256 (s : Reads G) : Core.Red G.1 G.2 e12967 e12968 :=
  baseFull (.red_beta e0 e12965 e12963 e12968 (by exact plugCorrect [e12963] rfl e12965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22257 (s : Reads G) : Core.Red G.1 G.2 e12964 e12968 :=
  baseFull (.red_trans e12964 e12967 e12968 (h22251 s) (h22256 s) ⟨by decide, by decide⟩)

private theorem h22258 (s : Reads G) : Core.Red G.1 G.2 e12961 e12968 :=
  baseFull (.red_trans e12961 e12964 e12968 (h22246 s) (h22257 s) ⟨by decide, by decide⟩)

private theorem h22259 (s : Reads G) : Core.Red G.1 G.2 e12960 e12968 :=
  baseFull (.red_trans e12960 e12961 e12968 (h22240 s) (h22258 s) ⟨by decide, by decide⟩)

private theorem h22260 (s : Reads G) : Core.Red G.1 G.2 e12959 e12968 :=
  baseFull (.red_trans e12959 e12960 e12968 (h22239 s) (h22259 s) ⟨by decide, by decide⟩)

private theorem h22261 (s : Reads G) : Core.Red G.1 G.2 e12958 e12968 :=
  baseFull (.red_trans e12958 e12959 e12968 (h22234 s) (h22260 s) ⟨by decide, by decide⟩)

private theorem h22262 (s : Reads G) : Core.Red G.1 G.2 e12957 e12968 :=
  baseFull (.red_trans e12957 e12958 e12968 (h22231 s) (h22261 s) ⟨by decide, by decide⟩)

private theorem h22263 (s : Reads G) : Core.Red G.1 G.2 e12045 e12969 :=
  baseFull (.red_app e1496 e10461 e6135 (h16398 s) ⟨by decide, by decide⟩)

private theorem h22264 (s : Reads G) : Core.Red G.1 G.2 e12969 e12970 :=
  baseFull (.red_app e10461 e10468 e6135 (h16410 s) ⟨by decide, by decide⟩)

private theorem h22265 (s : Reads G) : Core.Red G.1 G.2 e12970 e12963 :=
  baseFull (.red_beta e1 e10467 e6135 e12963 (by exact plugCorrect [e6135] rfl e10467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22266 (s : Reads G) : Core.Red G.1 G.2 e12969 e12963 :=
  baseFull (.red_trans e12969 e12970 e12963 (h22264 s) (h22265 s) ⟨by decide, by decide⟩)

private theorem h22267 (s : Reads G) : Core.Infer G.1 G.2 e6135 e1 :=
  baseFull (.infer_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h22270 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12963 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e12963 e6135 e6135 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ (Level.succ Level.zero))],[e7484,e7486,e10465,e6135],[e7484,e7486,e10465],[],[],0,(Spine.spine_app _ e6135 _ [e7484,e7486,e10465] (Spine.spine_app _ e10465 _ [e7484,e7486] (Spine.spine_app _ e7486 _ [e7484] (Spine.spine_app _ e7484 _ [] (Spine.spine_head e7483 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h20629 s) ⟨e1,[],[],(h22267 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h22271 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e12963 2 :=
  baseFull (.normal_stuck e12963 2 true (.inr rfl) (h22270 s))

private theorem h22272 (s : Reads G) : Core.DefEq G.1 G.2 e12969 e12963 true :=
  baseFull (.defeq_red_ev e12969 e12963 e12963 e12963 e12963 e12963 e12963 e12963 Level.zero true true false false (h22266 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,positiveLiteral,Expr.fvb]⟩) (fun _ => h22271 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22273 (s : Reads G) : Core.DefEq G.1 G.2 e12045 e12963 true :=
  baseFull (.defeq_red e12045 e12969 e12963 true true true (h22263 s) (fun _ => h22272 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22274 (s : Reads G) : Core.DefEq G.1 G.2 e12963 e12045 true :=
  baseFull (.defeq_symm e12963 e12045 true true (h22273 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22278 (s : Reads G) : Core.DefEq G.1 G.2 e12968 e12046 true :=
  baseFull (.defeq_app e12044 e12963 e12044 e12045 true true (fun h => (h rfl).elim) (fun _ => h22274 s) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e12043,e12963]) s.elim65 s.plain65) (NatAddGo.shapeConst (IotaWitness.spine 7 [(Level.succ Level.zero),(Level.succ Level.zero)] [e12043,e12045]) s.elim65 s.plain65) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22279 (s : Reads G) : Core.DefEq G.1 G.2 e12957 e12046 true :=
  baseFull (.defeq_red e12957 e12968 e12046 true true true (h22262 s) (fun _ => h22278 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22280 (s : Reads G) : Core.DefEq G.1 G.2 e12072 e12046 true :=
  baseFull (.defeq_red e12072 e12957 e12046 true true true (h22230 s) (fun _ => h22279 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22281 (s : Reads G) : Core.DefEq G.1 G.2 e12046 e12072 true :=
  baseFull (.defeq_symm e12046 e12072 true true (h22280 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22282 (s : Reads G) : Core.Check G.1 G.2 e12146 e1 :=
  baseFull (.check_app e12145 e12060 e12676 e12072 e1 e12046 e1 (h22218 s) (.inr (h22229 s)) (h20956 s) (fun _ => h22281 s) (by exact plugCorrect [e12060] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22310 (s : Reads G) : Core.Check G.1 G.2 e12971 e12744 :=
  baseFull (.check_app e12681 e8793 e12745 e8782 e12744 e8782 e12744 (h21721 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e12744 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22311 (s : Reads G) : Core.Check G.1 G.2 e12990 e12743 :=
  baseFull (.check_app e12971 e12711 e12744 e12105 e12743 e12105 e12743 (h22310 s) (.inl rfl) (h21724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12711] rfl e12743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22312 (s : Reads G) : Core.Check G.1 G.2 e12991 e12738 :=
  baseFull (.check_app_open e12990 e12691 e12743 e12742 e12738 e12679 e12738 (h22311 s) (.inl rfl) (h21727 s) (fun _ => h22157 s) trivial (by exact plugCorrect [e12691] rfl e12738 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22314 (s : Reads G) : Core.Check G.1 G.2 e12992 e1 :=
  baseFull (.check_app e12700 e12991 e12739 e12738 e1 e12738 e1 (h21706 s) (.inl rfl) (h22312 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12991] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22315 (s : Reads G) : Core.Check G.1 G.2 e12987 e12706 :=
  baseFull (.check_lam e12105 e12986 e12992 e1 e1 e9 10 Level.zero (by decide) (by exact plugCorrect [e12711] rfl e12986 0 (by decide)) (h21588 s) (.inl rfl) (h22314 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22317 (s : Reads G) : Core.Check G.1 G.2 e12988 e12708 :=
  baseFull (.check_app e12108 e12987 e12709 e12706 e12708 e12706 e12708 (h21611 s) (.inl rfl) (h22315 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12987] rfl e12708 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22318 (s : Reads G) : Core.Check G.1 G.2 e12989 e1 :=
  baseFull (.check_app e12988 e12122 e12708 e12707 e1 e12707 e1 (h22317 s) (.inl rfl) (h22170 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12122] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22319 (s : Reads G) : Core.Check G.1 G.2 e12985 e12944 :=
  baseFull (.check_lam e12680 e12984 e12989 e1 e1 e0 9 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12698] rfl e12984 0 (by decide)) (h21573 s) (.inl rfl) (h22318 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22320 (s : Reads G) : Core.Check G.1 G.2 e12979 e12945 :=
  baseFull (.check_lam e12679 e12978 e12985 e12944 e12944 e9 8 Level.zero (by decide) (by exact plugCorrect [e12691] rfl e12978 0 (by decide)) (h21557 s) (.inl rfl) (h22319 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22321 (s : Reads G) : Core.Check G.1 G.2 e12139 e12947 :=
  baseFull (.check_lam e1 e12138 e12979 e12945 e12946 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12659] rfl e12138 0 (by decide)) (h1 s) (.inl rfl) (h22320 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22323 (s : Reads G) : Core.Check G.1 G.2 e12147 e12676 :=
  baseFull (.check_app e12144 e12139 e12677 e12226 e12676 e12947 e12676 (h21528 s) (.inl rfl) (h22321 s) (fun _ => h22216 s) (by exact plugCorrect [e12139] rfl e12676 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22324 (s : Reads G) : Core.Check G.1 G.2 e12148 e1 :=
  baseFull (.check_app e12147 e12060 e12676 e12072 e1 e12046 e1 (h22323 s) (.inr (h22229 s)) (h20956 s) (fun _ => h22281 s) (by exact plugCorrect [e12060] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22325 (s : Reads G) : Core.DefEq G.1 G.2 e12129 e12142 true :=
  baseFull (.defeq_lam e12096 e12096 e12128 e12141 e12146 e12148 7 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12143] rfl e12128 0 (by decide)) (by exact plugCorrect [e12143] rfl e12141 0 (by decide)) (fun _ => h21476 s) ⟨e1,e1,false,(fun _ => h22282 s),(fun _ => h22324 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22327 (s : Reads G) : Core.Check G.1 G.2 e12096 e9 :=
  baseFull (.check_app e12095 e6137 e28 e1 e9 e1 e9 (h21494 s) (.inl rfl) (h21518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6137] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22329 (s : Reads G) : Core.Check G.1 G.2 e12129 e12993 :=
  baseFull (.check_lam e12096 e12128 e12146 e1 e1 e9 7 Level.zero (by decide) (by exact plugCorrect [e12143] rfl e12128 0 (by decide)) (h22327 s) (.inl rfl) (h22282 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22330 (s : Reads G) : Core.Check G.1 G.2 e12142 e12993 :=
  baseFull (.check_lam e12096 e12141 e12148 e1 e1 e9 7 Level.zero (by decide) (by exact plugCorrect [e12143] rfl e12141 0 (by decide)) (h22327 s) (.inl rfl) (h22324 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22331 (s : Reads G) : Core.DefEq G.1 G.2 e12094 e12084 true :=
  baseFull (.defeq_lam e1 e1 e12093 e12083 e12129 e12142 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6837] rfl e12093 0 (by decide)) (by exact plugCorrect [e6837] rfl e12083 0 (by decide)) (fun _ => h22325 s) ⟨e12993,e12993,false,(fun _ => h22329 s),(fun _ => h22330 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22332 (s : Reads G) : Core.DefEq G.1 G.2 e12068 e12084 true :=
  baseFull (.defeq_red e12068 e12094 e12084 true true true (h20206 s) (fun _ => h22331 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22333 (s : Reads G) : Core.DefEq G.1 G.2 e12084 e12068 true :=
  baseFull (.defeq_symm e12084 e12068 true true (h22332 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22334 (s : Reads G) : Core.DefEq G.1 G.2 e12070 e12068 true :=
  baseFull (.defeq_red e12070 e12084 e12068 true true true (h20190 s) (fun _ => h22333 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22335 (s : Reads G) : Core.DefEq G.1 G.2 e12064 e12068 true :=
  baseFull (.defeq_red e12064 e12070 e12068 true true true (h20157 s) (fun _ => h22334 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22336 (s : Reads G) : Core.DefEq G.1 G.2 e12068 e12064 true :=
  baseFull (.defeq_symm e12068 e12064 true true (h22335 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22337 (s : Reads G) : Core.DefEq G.1 G.2 e12061 e12064 true :=
  baseFull (.defeq_red e12061 e12068 e12064 true true true (h20155 s) (fun _ => h22336 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22344 (s : Reads G) : Core.DefEq G.1 G.2 e12062 e12065 true :=
  baseFull (.defeq_app e12049 e12061 e12049 e12064 true true (fun h => (h rfl).elim) (fun _ => h22337 s) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e12047,e12046,e12061]) s.elim82 s.plain82) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e12047,e12046,e12064]) s.elim82 s.plain82) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22349 (s : Reads G) : Core.DefEq G.1 G.2 e12063 e12066 true :=
  baseFull (.defeq_app e12062 e12060 e12065 e12060 true true (fun _ => h22344 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e12047,e12046,e12061,e12060]) s.elim82 s.plain82) (NatAddGo.shapeConst (IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e12047,e12046,e12064,e12060]) s.elim82 s.plain82) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22351 (s : Reads G) : Core.Check G.1 G.2 e12047 e0 :=
  baseFull (.check_app e1493 e6137 e2359 e1 e0 e1 e0 (h16310 s) (.inl rfl) (h21518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6137] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22364 (s : Reads G) : Core.Check G.1 G.2 e12048 e12998 :=
  baseFull (.check_app e7833 e12047 e10441 e0 e10440 e0 e12998 (h16342 s) (.inl rfl) (h22351 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12047] rfl e10440 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22365 (s : Reads G) : Core.Check G.1 G.2 e12043 e0 :=
  baseFull (.check_app e1493 e6135 e2359 e1 e0 e1 e0 (h16310 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22366 (s : Reads G) : Core.Check G.1 G.2 e12044 e7570 :=
  baseFull (.check_app e7826 e12043 e10430 e0 e7570 e0 e7570 (h16304 s) (.inl rfl) (h22365 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12043] rfl e7570 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22367 (s : Reads G) : Core.Check G.1 G.2 e12045 e0 :=
  baseFull (.check_app e1496 e6135 e2359 e1 e0 e1 e0 (h16319 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22368 (s : Reads G) : Core.Check G.1 G.2 e12046 e0 :=
  baseFull (.check_app e12044 e12045 e7570 e0 e0 e0 e0 (h22366 s) (.inl rfl) (h22367 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12045] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22377 (s : Reads G) : Core.Check G.1 G.2 e12049 e13001 :=
  baseFull (.check_app e12048 e12046 e12998 e0 e12997 e0 e13001 (h22364 s) (.inl rfl) (h22368 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12046] rfl e12997 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22379 (s : Reads G) : Core.Check G.1 G.2 e11253 e1502 :=
  baseFull (.check_app e9640 e11130 e10450 e8782 e1502 e11761 e1502 (h16369 s) (.inl rfl) (h19437 s) (fun _ => h19539 s) (by exact plugCorrect [e11130] rfl e1502 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22384 (s : Reads G) : Core.Check G.1 G.2 e12050 e13004 :=
  baseFull (.check_app e11253 e6137 e1502 e1 e1501 e1 e13004 (h22379 s) (.inl rfl) (h21518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6137] rfl e1501 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22386 (s : Reads G) : Core.Check G.1 G.2 e12061 e13003 :=
  baseFull (.check_app e12050 e12060 e13004 e12072 e13003 e12046 e13003 (h22384 s) (.inl rfl) (h20956 s) (fun _ => h22281 s) (by exact plugCorrect [e12060] rfl e13003 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22392 (s : Reads G) : Core.Red G.1 G.2 e12047 e13003 :=
  baseFull (.red_beta e1 e1489 e6137 e13003 (by exact plugCorrect [e6137] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22395 (s : Reads G) : Core.DefEq G.1 G.2 e12047 e13003 true :=
  baseFull (.defeq_red e12047 e13003 e13003 true true false (h22392 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e13003 [] (Spine.spine_head e13003 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22396 (s : Reads G) : Core.DefEq G.1 G.2 e13003 e12047 true :=
  baseFull (.defeq_symm e13003 e12047 true true (h22395 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22398 (s : Reads G) : Core.Check G.1 G.2 e12062 e13000 :=
  baseFull (.check_app e12049 e12061 e13001 e12047 e13000 e13003 e13000 (h22377 s) (.inl rfl) (h22386 s) (fun _ => h22396 s) (by exact plugCorrect [e12061] rfl e13000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22400 (s : Reads G) : Core.Check G.1 G.2 e12063 e12999 :=
  baseFull (.check_app e12062 e12060 e13000 e12046 e12999 e12046 e12999 (h22398 s) (.inl rfl) (h20956 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12060] rfl e12999 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22401 (s : Reads G) : Core.Check G.1 G.2 e12055 e13004 :=
  baseFull (.check_app e9650 e6137 e1502 e1 e1501 e1 e13004 (h16371 s) (.inl rfl) (h21518 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6137] rfl e1501 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22402 (s : Reads G) : Core.Check G.1 G.2 e12064 e13003 :=
  baseFull (.check_app e12055 e12060 e13004 e12072 e13003 e12046 e13003 (h22401 s) (.inl rfl) (h20956 s) (fun _ => h22281 s) (by exact plugCorrect [e12060] rfl e13003 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22404 (s : Reads G) : Core.Check G.1 G.2 e12065 e13000 :=
  baseFull (.check_app e12049 e12064 e13001 e12047 e13000 e13003 e13000 (h22377 s) (.inl rfl) (h22402 s) (fun _ => h22396 s) (by exact plugCorrect [e12064] rfl e13000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22405 (s : Reads G) : Core.Check G.1 G.2 e12066 e12999 :=
  baseFull (.check_app e12065 e12060 e13000 e12046 e12999 e12046 e12999 (h22404 s) (.inl rfl) (h20956 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12060] rfl e12999 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22406 (s : Reads G) : Core.DefEq G.1 G.2 e12054 e12059 true :=
  baseFull (.defeq_lam e12046 e12046 e12053 e12058 e12063 e12066 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12060] rfl e12053 0 (by decide)) (by exact plugCorrect [e12060] rfl e12058 0 (by decide)) (fun _ => h22349 s) ⟨e12999,e12999,false,(fun _ => h22400 s),(fun _ => h22405 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22408 (s : Reads G) : Core.Check G.1 G.2 e12054 e13000 :=
  baseFull (.check_lam e12046 e12053 e12063 e12999 e12999 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12060] rfl e12053 0 (by decide)) (h22368 s) (.inl rfl) (h22400 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22409 (s : Reads G) : Core.Check G.1 G.2 e12059 e13000 :=
  baseFull (.check_lam e12046 e12058 e12066 e12999 e12999 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12060] rfl e12058 0 (by decide)) (h22368 s) (.inl rfl) (h22405 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22410 (s : Reads G) : Core.DefEq G.1 G.2 e11292 e9837 true :=
  baseFull (.defeq_lam e1 e1 e11291 e9836 e12054 e12059 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6135] rfl e11291 0 (by decide)) (by exact plugCorrect [e6135] rfl e9836 0 (by decide)) (fun _ => h22406 s) ⟨e13000,e13000,false,(fun _ => h22408 s),(fun _ => h22409 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22411 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11293 2 :=
  baseFull (.normal_partial_rec e11293 2 3 3 0 0 [(Level.succ Level.zero)] [e9802,e11285,e11292] (.inr rfl) (Spine.spine_app _ e11292 _ [e9802,e11285] (Spine.spine_app _ e11285 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h))))) s.partKind3 s.partPriv3 s.partData3_3_0 (by decide))

private theorem h22412 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e9838 2 :=
  baseFull (.normal_partial_rec e9838 2 3 3 0 0 [(Level.succ Level.zero)] [e9802,e9830,e9837] (.inr rfl) (Spine.spine_app _ e9837 _ [e9802,e9830] (Spine.spine_app _ e9830 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h))))) s.partKind3 s.partPriv3 s.partData3_3_0 (by decide))

private theorem h22413 (s : Reads G) : Core.DefEq G.1 G.2 e11293 e9838 true :=
  baseFull (.defeq_app_ev e11286 e11292 e9831 e9837 e11293 e9838 true true (fun _ => h20110 s) (fun _ => h22410 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22411 s), (fun _ => h22412 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22416 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11311 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e11311 e4352 e4352 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e9802,e11285,e11292,e4352],[e9802,e11285,e11292],[],[],0,(Spine.spine_app _ e4352 _ [e9802,e11285,e11292] (Spine.spine_app _ e11292 _ [e9802,e11285] (Spine.spine_app _ e11285 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h9167 s) ⟨e1,[],[],(h16691 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h22417 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11311 2 :=
  baseFull (.normal_stuck e11311 2 true (.inr rfl) (h22416 s))

private theorem h22420 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e10831 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e10831 e4352 e4352 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e9802,e9830,e9837,e4352],[e9802,e9830,e9837],[],[],0,(Spine.spine_app _ e4352 _ [e9802,e9830,e9837] (Spine.spine_app _ e9837 _ [e9802,e9830] (Spine.spine_app _ e9830 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h9167 s) ⟨e1,[],[],(h16691 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h22421 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10831 2 :=
  baseFull (.normal_stuck e10831 2 true (.inr rfl) (h22420 s))

private theorem h22422 (s : Reads G) : Core.DefEq G.1 G.2 e11311 e10831 true :=
  baseFull (.defeq_app_ev e11293 e4352 e9838 e4352 e11311 e10831 true true (fun _ => h22413 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22417 s), (fun _ => h22421 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22423 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11311 1 :=
  baseFull (.normal_stuck e11311 1 true (.inl rfl) (h22416 s))

private theorem h22425 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11428 1 :=
  baseFull (.normal_proj e11428 e11311 e7825 7 0 [] [e9802,e11285,e11292,e4352] (Spine.spine_head e11428 (fun _ _ h => nomatch h)) (h22423 s) (Spine.spine_app _ e4352 _ [e9802,e11285,e11292] (Spine.spine_app _ e11292 _ [e9802,e11285] (Spine.spine_app _ e11285 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))) s.notCtor22425)

private theorem h22426 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e10831 1 :=
  baseFull (.normal_stuck e10831 1 true (.inl rfl) (h22420 s))

private theorem h22428 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11095 1 :=
  baseFull (.normal_proj e11095 e10831 e7825 7 0 [] [e9802,e9830,e9837,e4352] (Spine.spine_head e11095 (fun _ _ h => nomatch h)) (h22426 s) (Spine.spine_app _ e4352 _ [e9802,e9830,e9837] (Spine.spine_app _ e9837 _ [e9802,e9830] (Spine.spine_app _ e9830 _ [e9802] (Spine.spine_app _ e9802 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))) s.notCtor22428)

private theorem h22429 (s : Reads G) : Core.DefEq G.1 G.2 e11428 e11095 true :=
  baseFull (.defeq_proj 7 0 e11311 e10831 true true (fun _ => h22422 s) (h22425 s) (h22428 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22431 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11429 true :=
  baseFull (.stuck_proj e11429 e11311 e11311 7 0 [e10874] (by decide) (Spine.spine_app _ e10874 _ [] (Spine.spine_head e11428 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h22416 s))

private theorem h22432 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11429 2 :=
  baseFull (.normal_stuck e11429 2 true (.inr rfl) (h22431 s))

private theorem h22434 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11096 true :=
  baseFull (.stuck_proj e11096 e10831 e10831 7 0 [e10874] (by decide) (Spine.spine_app _ e10874 _ [] (Spine.spine_head e11095 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h22420 s))

private theorem h22435 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11096 2 :=
  baseFull (.normal_stuck e11096 2 true (.inr rfl) (h22434 s))

private theorem h22436 (s : Reads G) : Core.DefEq G.1 G.2 e11429 e11096 true :=
  baseFull (.defeq_app_ev e11428 e10874 e11095 e10874 e11429 e11096 true true (fun _ => h22429 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22432 s), (fun _ => h22435 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22448 (s : Reads G) : Core.Infer G.1 G.2 e10876 e13014 :=
  baseFull (.infer_app e1855 e4352 e1854 e1 e1853 e13014 (h14633 s) (.inl rfl) (by exact plugCorrect [e4352] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22459 (s : Reads G) : Core.Infer G.1 G.2 e10877 e13020 :=
  baseFull (.infer_app e10876 e4522 e13014 e1 e13013 e13020 (h22448 s) (.inl rfl) (by exact plugCorrect [e4522] rfl e13013 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22473 (s : Reads G) : Core.Infer G.1 G.2 e11077 e13025 :=
  baseFull (.infer_app e10877 e4352 e13020 e1 e13019 e13025 (h22459 s) (.inl rfl) (by exact plugCorrect [e4352] rfl e13019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22475 (s : Reads G) : Core.Infer G.1 G.2 e11411 e13024 :=
  baseFull (.infer_app e11077 e11130 e13025 e8782 e13024 e13024 (h22473 s) (.inl rfl) (by exact plugCorrect [e11130] rfl e13024 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22477 (s : Reads G) : Core.Infer G.1 G.2 e11450 e13023 :=
  baseFull (.infer_app e11411 e11449 e13024 e8566 e13023 e13023 (h22475 s) (.inl rfl) (by exact plugCorrect [e11449] rfl e13023 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22479 (s : Reads G) : Core.Infer G.1 G.2 e11451 e13022 :=
  baseFull (.infer_app e11450 e10601 e13023 e13021 e13022 e13022 (h22477 s) (.inl rfl) (by exact plugCorrect [e10601] rfl e13022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22481 (s : Reads G) : Core.Infer G.1 G.2 e13015 e28 :=
  baseFull (.infer_app e41 e10874 e29 e1 e28 e28 (h14643 s) (.inl rfl) (by exact plugCorrect [e10874] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22482 (s : Reads G) : Core.Infer G.1 G.2 e13022 e9 :=
  baseFull (.infer_app e13015 e4352 e28 e1 e9 e9 (h22481 s) (.inl rfl) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22484 (s : Reads G) : Core.Infer G.1 G.2 e11078 e13024 :=
  baseFull (.infer_app e11077 e8793 e13025 e8782 e13024 e13024 (h22473 s) (.inl rfl) (by exact plugCorrect [e8793] rfl e13024 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22485 (s : Reads G) : Core.Infer G.1 G.2 e11453 e13023 :=
  baseFull (.infer_app e11078 e11449 e13024 e8566 e13023 e13023 (h22484 s) (.inl rfl) (by exact plugCorrect [e11449] rfl e13023 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22486 (s : Reads G) : Core.Infer G.1 G.2 e11454 e13022 :=
  baseFull (.infer_app e11453 e10601 e13023 e13021 e13022 e13022 (h22485 s) (.inl rfl) (by exact plugCorrect [e10601] rfl e13022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22494 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11451 1 :=
  baseFull (.normal_shape e11451 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 189 [] [e4352,e4522,e4352,e11130,e11449,e10601]) s.elim118 s.plain118))

private theorem h22499 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11454 1 :=
  baseFull (.normal_shape e11454 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 189 [] [e4352,e4522,e4352,e8793,e11449,e10601]) s.elim118 s.plain118))

private theorem h22500 (s : Reads G) : Core.DefEq G.1 G.2 e11451 e11454 true :=
  baseFull (.defeq_irrel e11451 e11454 e13022 e9 e13022 Level.zero true true (by decide) (by decide) (h22479 s) (h22482 s) (.inl rfl) rfl (h22486 s) (fun h => (h rfl).elim) (h22494 s) (h22499 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22502 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11452 true :=
  baseFull (.stuck_proj e11452 e11311 e11311 7 0 [e10874,e11451] (by decide) (Spine.spine_app _ e11451 _ [e10874] (Spine.spine_app _ e10874 _ [] (Spine.spine_head e11428 (fun _ _ h => nomatch h)))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h22416 s))

private theorem h22503 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11452 2 :=
  baseFull (.normal_stuck e11452 2 true (.inr rfl) (h22502 s))

private theorem h22505 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11455 true :=
  baseFull (.stuck_proj e11455 e10831 e10831 7 0 [e10874,e11454] (by decide) (Spine.spine_app _ e11454 _ [e10874] (Spine.spine_app _ e10874 _ [] (Spine.spine_head e11095 (fun _ _ h => nomatch h)))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h22420 s))

private theorem h22506 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11455 2 :=
  baseFull (.normal_stuck e11455 2 true (.inr rfl) (h22505 s))

private theorem h22507 (s : Reads G) : Core.DefEq G.1 G.2 e11452 e11455 true :=
  baseFull (.defeq_app_ev e11429 e11451 e11096 e11454 e11452 e11455 true true (fun _ => h22436 s) (fun _ => h22500 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22503 s), (fun _ => h22506 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22508 (s : Reads G) : Core.Check G.1 G.2 e11282 e10452 :=
  baseFull (.check_app e11253 e612 e1502 e1 e1501 e1 e10452 (h22379 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e1501 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22509 (s : Reads G) : Core.Check G.1 G.2 e11283 e9034 :=
  baseFull (.check_app e11282 e7836 e10452 e10451 e9034 e7486 e9034 (h22508 s) (.inl rfl) (h16382 s) (fun _ => h16446 s) (by exact plugCorrect [e7836] rfl e9034 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22511 (s : Reads G) : Core.Check G.1 G.2 e11284 e10448 :=
  baseFull (.check_app e9806 e11283 e10449 e9804 e10448 e9034 e10448 (h16364 s) (.inl rfl) (h22509 s) (fun _ => h16453 s) (by exact plugCorrect [e11283] rfl e10448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22512 (s : Reads G) : Core.Check G.1 G.2 e11285 e10447 :=
  baseFull (.check_app e11284 e7836 e10448 e7486 e10447 e7486 e10447 (h22511 s) (.inl rfl) (h16382 s) (fun h => (h rfl).elim) (by exact plugCorrect [e7836] rfl e10447 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22514 (s : Reads G) : Core.Check G.1 G.2 e11286 e10434 :=
  baseFull (.check_app e9803 e11285 e10435 e10054 e10434 e10447 e10434 (h16328 s) (.inl rfl) (h22512 s) (fun _ => h16472 s) (by exact plugCorrect [e11285] rfl e10434 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22536 (s : Reads G) : Core.Check G.1 G.2 e11292 e10518 :=
  baseFull (.check_lam e1 e11291 e12054 e13000 e10517 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6135] rfl e11291 0 (by decide)) (h1 s) (.inl rfl) (h22408 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h22538 (s : Reads G) : Core.Check G.1 G.2 e11293 e10433 :=
  baseFull (.check_app e11286 e11292 e10434 e10058 e10433 e10518 e10433 (h22514 s) (.inl rfl) (h22536 s) (fun _ => h16713 s) (by exact plugCorrect [e11292] rfl e10433 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22539 (s : Reads G) : Core.Check G.1 G.2 e11311 e10523 :=
  baseFull (.check_app e11293 e4352 e10433 e1 e10055 e1 e10523 (h22538 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e10055 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22567 (s : Reads G) : Core.Check G.1 G.2 e11428 e10426 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e10426) (b := e10428) (h22539 s) (.inr (h16639 s)) rfl rfl rfl

private theorem h22568 (s : Reads G) : Core.Red G.1 G.2 e10426 e8815 :=
  baseFull (.red_beta e1 e1489 e4352 e8815 (by exact plugCorrect [e4352] rfl e1489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22569 (s : Reads G) : Core.Check G.1 G.2 e10873 e31 :=
  baseFull (.check_app e1838 e4352 e1179 e1 e31 e1 e31 (h13332 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22570 (s : Reads G) : Core.Check G.1 G.2 e10874 e1 :=
  baseFull (.check_app e10873 e4522 e31 e1 e1 e1 e1 (h22569 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22579 (s : Reads G) : Core.Check G.1 G.2 e11429 e13032 :=
  baseFull (.check_app e11428 e10874 e10426 e1 e8814 e1 e13032 (h22567 s) (.inr (h22568 s)) (h22570 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10874] rfl e8814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22580 (s : Reads G) : Core.Check G.1 G.2 e10876 e13014 :=
  baseFull (.check_app e1855 e4352 e1854 e1 e1853 e1 e13014 (h13346 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1853 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22581 (s : Reads G) : Core.Check G.1 G.2 e10877 e13020 :=
  baseFull (.check_app e10876 e4522 e13014 e1 e13013 e1 e13020 (h22580 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e13013 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22582 (s : Reads G) : Core.Check G.1 G.2 e11077 e13025 :=
  baseFull (.check_app e10877 e4352 e13020 e1 e13019 e1 e13025 (h22581 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e13019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22583 (s : Reads G) : Core.Check G.1 G.2 e11411 e13024 :=
  baseFull (.check_app e11077 e11130 e13025 e8782 e13024 e11761 e13024 (h22582 s) (.inl rfl) (h19437 s) (fun _ => h19539 s) (by exact plugCorrect [e11130] rfl e13024 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22584 (s : Reads G) : Core.Check G.1 G.2 e11449 e8566 :=
  baseFull (.check_fvar 4 e8566 ⟨by decide, by decide⟩)

private theorem h22585 (s : Reads G) : Core.Check G.1 G.2 e11450 e13023 :=
  baseFull (.check_app e11411 e11449 e13024 e8566 e13023 e8566 e13023 (h22583 s) (.inl rfl) (h22584 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11449] rfl e13023 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22586 (s : Reads G) : Core.Red G.1 G.2 e10707 e13033 :=
  baseFull (.red_app e5229 e5238 e4353 (h2753 s) ⟨by decide, by decide⟩)

private theorem h22587 (s : Reads G) : Core.Red G.1 G.2 e13021 e13034 :=
  baseFull (.red_app e5229 e5238 e7415 (h2753 s) ⟨by decide, by decide⟩)

private theorem h22588 (s : Reads G) : Core.Red G.1 G.2 e13034 e13035 :=
  baseFull (.red_app e5238 e5244 e7415 (h2759 s) ⟨by decide, by decide⟩)

private theorem h22589 (s : Reads G) : Core.Red G.1 G.2 e13033 e13036 :=
  baseFull (.red_app e5238 e5244 e4353 (h2759 s) ⟨by decide, by decide⟩)

private theorem h22590 (s : Reads G) : Core.Red G.1 G.2 e13036 e13037 :=
  baseFull (.red_app e5244 e5246 e4353 (h2761 s) ⟨by decide, by decide⟩)

private theorem h22591 (s : Reads G) : Core.Red G.1 G.2 e13035 e13038 :=
  baseFull (.red_app e5244 e5246 e7415 (h2761 s) ⟨by decide, by decide⟩)

private theorem h22597 (s : Reads G) : Core.DefEq G.1 G.2 e13038 e13037 false :=
  baseFull (.defeq_app e5246 e7415 e5246 e4353 false false (fun h => (h rfl).elim) (fun _ => h10742 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e4352,e7415]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e4352,e4353]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h22598 (s : Reads G) : Core.DefEq G.1 G.2 e13035 e13037 false :=
  baseFull (.defeq_red e13035 e13038 e13037 false false true (h22591 s) (fun _ => h22597 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22599 (s : Reads G) : Core.DefEq G.1 G.2 e13037 e13035 false :=
  baseFull (.defeq_symm e13037 e13035 false false (h22598 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22600 (s : Reads G) : Core.DefEq G.1 G.2 e13036 e13035 false :=
  baseFull (.defeq_red e13036 e13037 e13035 false false true (h22590 s) (fun _ => h22599 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22601 (s : Reads G) : Core.DefEq G.1 G.2 e13033 e13035 false :=
  baseFull (.defeq_red e13033 e13036 e13035 false false true (h22589 s) (fun _ => h22600 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22602 (s : Reads G) : Core.DefEq G.1 G.2 e13035 e13033 false :=
  baseFull (.defeq_symm e13035 e13033 false false (h22601 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22603 (s : Reads G) : Core.DefEq G.1 G.2 e13034 e13033 false :=
  baseFull (.defeq_red e13034 e13035 e13033 false false true (h22588 s) (fun _ => h22602 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22604 (s : Reads G) : Core.DefEq G.1 G.2 e13021 e13033 false :=
  baseFull (.defeq_red e13021 e13034 e13033 false false true (h22587 s) (fun _ => h22603 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22605 (s : Reads G) : Core.DefEq G.1 G.2 e13033 e13021 false :=
  baseFull (.defeq_symm e13033 e13021 false false (h22604 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22606 (s : Reads G) : Core.DefEq G.1 G.2 e10707 e13021 false :=
  baseFull (.defeq_red e10707 e13033 e13021 false false true (h22586 s) (fun _ => h22605 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h22607 (s : Reads G) : Core.Check G.1 G.2 e11451 e13022 :=
  baseFull (.check_app_open e11450 e10601 e13023 e13021 e13022 e10707 e13022 (h22585 s) (.inl rfl) (h17175 s) (fun _ => h22606 s) trivial (by exact plugCorrect [e10601] rfl e13022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22609 (s : Reads G) : Core.Check G.1 G.2 e11452 e1 :=
  baseFull (.check_app e11429 e11451 e13032 e13022 e1 e13022 e1 (h22579 s) (.inl rfl) (h22607 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11451] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22610 (s : Reads G) : Core.Check G.1 G.2 e10831 e10523 :=
  baseFull (.check_app e9838 e4352 e10433 e1 e10055 e1 e10523 (h16715 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e10055 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22615 (s : Reads G) : Core.Check G.1 G.2 e11095 e10426 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e10426) (b := e10428) (h22610 s) (.inr (h16639 s)) rfl rfl rfl

private theorem h22616 (s : Reads G) : Core.Check G.1 G.2 e11096 e13032 :=
  baseFull (.check_app e11095 e10874 e10426 e1 e8814 e1 e13032 (h22615 s) (.inr (h22568 s)) (h22570 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10874] rfl e8814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22617 (s : Reads G) : Core.Check G.1 G.2 e11078 e13024 :=
  baseFull (.check_app e11077 e8793 e13025 e8782 e13024 e8782 e13024 (h22582 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e13024 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22618 (s : Reads G) : Core.Check G.1 G.2 e11453 e13023 :=
  baseFull (.check_app e11078 e11449 e13024 e8566 e13023 e8566 e13023 (h22617 s) (.inl rfl) (h22584 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11449] rfl e13023 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22619 (s : Reads G) : Core.Check G.1 G.2 e11454 e13022 :=
  baseFull (.check_app_open e11453 e10601 e13023 e13021 e13022 e10707 e13022 (h22618 s) (.inl rfl) (h17175 s) (fun _ => h22606 s) trivial (by exact plugCorrect [e10601] rfl e13022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22621 (s : Reads G) : Core.Check G.1 G.2 e11455 e1 :=
  baseFull (.check_app e11096 e11454 e13032 e13022 e1 e13022 e1 (h22616 s) (.inl rfl) (h22619 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11454] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22622 (s : Reads G) : Core.DefEq G.1 G.2 e11431 e11098 true :=
  baseFull (.defeq_lam e8566 e8566 e11430 e11097 e11452 e11455 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e11449] rfl e11430 0 (by decide)) (by exact plugCorrect [e11449] rfl e11097 0 (by decide)) (fun _ => h22507 s) ⟨e1,e1,false,(fun _ => h22609 s),(fun _ => h22621 s),(fun _ h => (h rfl).elim)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22626 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11446 2 :=
  baseFull (.normal_partial_rec e11446 2 18 3 0 0 [(Level.succ Level.zero)] [e11148,e10886,e11431] (.inr rfl) (Spine.spine_app _ e11431 _ [e11148,e10886] (Spine.spine_app _ e10886 _ [e11148] (Spine.spine_app _ e11148 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h))))) s.partKind18 s.partPriv18 s.partData18_3_0 (by decide))

private theorem h22628 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11245 2 :=
  baseFull (.normal_partial_rec e11245 2 18 3 0 0 [(Level.succ Level.zero)] [e11148,e10886,e11098] (.inr rfl) (Spine.spine_app _ e11098 _ [e11148,e10886] (Spine.spine_app _ e10886 _ [e11148] (Spine.spine_app _ e11148 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h))))) s.partKind18 s.partPriv18 s.partData18_3_0 (by decide))

private theorem h22629 (s : Reads G) : Core.DefEq G.1 G.2 e11446 e11245 true :=
  baseFull (.defeq_app_ev e11240 e11431 e11240 e11098 e11446 e11245 true true (fun h => (h rfl).elim) (fun _ => h22622 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22626 s), (fun _ => h22628 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22630 (s : Reads G) : Core.Red G.1 G.2 e11150 e13039 :=
  baseFull (.red_app e1690 e1689 e8566 (h14161 s) ⟨by decide, by decide⟩)

private theorem h22631 (s : Reads G) : Core.Red G.1 G.2 e11162 e13040 :=
  baseFull (.red_app e11150 e13039 e10871 (h22630 s) ⟨by decide, by decide⟩)

private theorem h22634 (s : Reads G) : Core.Red G.1 G.2 e13039 e13041 :=
  baseFull (.red_beta e9 e1688 e8566 e13041 (by exact plugCorrect [e8566] rfl e1688 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22635 (s : Reads G) : Core.Red G.1 G.2 e13040 e13042 :=
  baseFull (.red_app e13039 e13041 e10871 (h22634 s) ⟨by decide, by decide⟩)

private theorem h22638 (s : Reads G) : Core.Red G.1 G.2 e13042 e13043 :=
  baseFull (.red_beta e11143 e1687 e10871 e13043 (by exact plugCorrect [e10871] rfl e1687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22640 (s : Reads G) : Core.Red G.1 G.2 e1808 e1807 :=
  baseFull (.red_delta 177 0 0 [] e1807 e1716 e1807 rfl s.plain108 s.elim108 s.v108 s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h22641 (s : Reads G) : Core.Red G.1 G.2 e8843 e13044 :=
  baseFull (.red_app e1808 e1807 e4522 (h22640 s) ⟨by decide, by decide⟩)

private theorem h22642 (s : Reads G) : Core.Red G.1 G.2 e10871 e13045 :=
  baseFull (.red_app e8843 e13044 e4352 (h22641 s) ⟨by decide, by decide⟩)

private theorem h22654 (s : Reads G) : Core.Red G.1 G.2 e13044 e13053 :=
  baseFull (.red_beta e1 e1806 e4522 e13053 (by exact plugCorrect [e4522] rfl e1806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22655 (s : Reads G) : Core.Red G.1 G.2 e13045 e13054 :=
  baseFull (.red_app e13044 e13053 e4352 (h22654 s) ⟨by decide, by decide⟩)

private theorem h22664 (s : Reads G) : Core.Red G.1 G.2 e13054 e13059 :=
  baseFull (.red_beta e1 e13052 e4352 e13059 (by exact plugCorrect [e4352] rfl e13052 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22665 (s : Reads G) : Core.Red G.1 G.2 e13045 e13059 :=
  baseFull (.red_trans e13045 e13054 e13059 (h22655 s) (h22664 s) ⟨by decide, by decide⟩)

private theorem h22666 (s : Reads G) : Core.Red G.1 G.2 e10871 e13059 :=
  baseFull (.red_trans e10871 e13045 e13059 (h22642 s) (h22665 s) ⟨by decide, by decide⟩)

private theorem h22672 (s : Reads G) : Core.Red G.1 G.2 e13043 e13056 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 162 0 e10871 e13059 e13056 (.inr (h22666 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨163,1,2,0,0,[],[e8566,e13056,e13058],s.decidable.fields,by decide,s.decidable.parent,IotaWitness.spine 163 [] [e8566,e13056,e13058],getOfLookup rfl,⟨rfl,⟨0,s.decidable.data⟩,rfl,s.decidable.universes.symm⟩⟩

private theorem h22673 (s : Reads G) : Core.Red G.1 G.2 e13042 e13056 :=
  baseFull (.red_trans e13042 e13043 e13056 (h22638 s) (h22672 s) ⟨by decide, by decide⟩)

private theorem h22674 (s : Reads G) : Core.Red G.1 G.2 e13040 e13056 :=
  baseFull (.red_trans e13040 e13042 e13056 (h22635 s) (h22673 s) ⟨by decide, by decide⟩)

private theorem h22676 (s : Reads G) : Core.Red G.1 G.2 e13056 e13061 :=
  baseFull (.red_delta_nat_left 21 0 e1793 e1599 e4522 e4352 e4522 true (by rw [s.class109]; decide) (by rw [s.class109]; decide) s.v109 s.c109 (by lv) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h11526 s) ⟨by decide, by decide⟩)

private theorem h22683 (s : Reads G) : Core.Red G.1 G.2 e13060 e13065 :=
  baseFull (.red_beta e1 e1792 e4522 e13065 (by exact plugCorrect [e4522] rfl e1792 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22684 (s : Reads G) : Core.Red G.1 G.2 e13061 e13066 :=
  baseFull (.red_app e13060 e13065 e4352 (h22683 s) ⟨by decide, by decide⟩)

private theorem h22687 (s : Reads G) : Core.Red G.1 G.2 e13066 e13067 :=
  baseFull (.red_beta e1 e13064 e4352 e13067 (by exact plugCorrect [e4352] rfl e13064 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22688 (s : Reads G) : Core.Red G.1 G.2 e13061 e13067 :=
  baseFull (.red_trans e13061 e13066 e13067 (h22684 s) (h22687 s) ⟨by decide, by decide⟩)

private theorem h22689 (s : Reads G) : Core.Red G.1 G.2 e1719 e13068 :=
  baseFull (.red_app e1244 e7802 e1718 (h9855 s) ⟨by decide, by decide⟩)

private theorem h22690 (s : Reads G) : Core.Red G.1 G.2 e13062 e13069 :=
  baseFull (.red_app e1719 e13068 e4522 (h22689 s) ⟨by decide, by decide⟩)

private theorem h22691 (s : Reads G) : Core.Red G.1 G.2 e13063 e13070 :=
  baseFull (.red_app e13062 e13069 e1789 (h22690 s) ⟨by decide, by decide⟩)

private theorem h22692 (s : Reads G) : Core.Red G.1 G.2 e13067 e13071 :=
  baseFull (.red_app e13063 e13070 e4352 (h22691 s) ⟨by decide, by decide⟩)

private theorem h22714 (s : Reads G) : Core.Red G.1 G.2 e13068 e13080 :=
  baseFull (.red_beta e2359 e7801 e1718 e13080 (by exact plugCorrect [e1718] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22715 (s : Reads G) : Core.Red G.1 G.2 e13069 e13081 :=
  baseFull (.red_app e13068 e13080 e4522 (h22714 s) ⟨by decide, by decide⟩)

private theorem h22722 (s : Reads G) : Core.Red G.1 G.2 e13081 e13085 :=
  baseFull (.red_beta e1 e13079 e4522 e13085 (by exact plugCorrect [e4522] rfl e13079 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22723 (s : Reads G) : Core.Red G.1 G.2 e13069 e13085 :=
  baseFull (.red_trans e13069 e13081 e13085 (h22715 s) (h22722 s) ⟨by decide, by decide⟩)

private theorem h22724 (s : Reads G) : Core.Red G.1 G.2 e13070 e13086 :=
  baseFull (.red_app e13069 e13085 e1789 (h22723 s) ⟨by decide, by decide⟩)

private theorem h22730 (s : Reads G) : Core.Red G.1 G.2 e13086 e13088 :=
  baseFull (.red_beta e13074 e13084 e1789 e13088 (by exact plugCorrect [e1789] rfl e13084 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22731 (s : Reads G) : Core.Red G.1 G.2 e13070 e13088 :=
  baseFull (.red_trans e13070 e13086 e13088 (h22724 s) (h22730 s) ⟨by decide, by decide⟩)

private theorem h22732 (s : Reads G) : Core.Red G.1 G.2 e13071 e13089 :=
  baseFull (.red_app e13070 e13088 e4352 (h22731 s) ⟨by decide, by decide⟩)

private theorem h22733 (s : Reads G) : Core.Red G.1 G.2 e13067 e13089 :=
  baseFull (.red_trans e13067 e13071 e13089 (h22692 s) (h22732 s) ⟨by decide, by decide⟩)

private theorem h22734 (s : Reads G) : Core.Red G.1 G.2 e13061 e13089 :=
  baseFull (.red_trans e13061 e13067 e13089 (h22688 s) (h22733 s) ⟨by decide, by decide⟩)

private theorem h22735 (s : Reads G) : Core.Red G.1 G.2 e13056 e13089 :=
  baseFull (.red_trans e13056 e13061 e13089 (h22676 s) (h22734 s) ⟨by decide, by decide⟩)

private theorem h22736 (s : Reads G) : Core.Red G.1 G.2 e13040 e13089 :=
  baseFull (.red_trans e13040 e13056 e13089 (h22674 s) (h22735 s) ⟨by decide, by decide⟩)

private theorem h22737 (s : Reads G) : Core.Red G.1 G.2 e11162 e13089 :=
  baseFull (.red_trans e11162 e13040 e13089 (h22631 s) (h22736 s) ⟨by decide, by decide⟩)

private theorem h22738 (s : Reads G) : Core.Red G.1 G.2 e13075 e13090 :=
  baseFull (.red_app e7795 e7855 e1718 (h9945 s) ⟨by decide, by decide⟩)

private theorem h22739 (s : Reads G) : Core.Red G.1 G.2 e13082 e13091 :=
  baseFull (.red_app e13075 e13090 e4522 (h22738 s) ⟨by decide, by decide⟩)

private theorem h22740 (s : Reads G) : Core.Red G.1 G.2 e13087 e13092 :=
  baseFull (.red_app e13082 e13091 e1789 (h22739 s) ⟨by decide, by decide⟩)

private theorem h22788 (s : Reads G) : Core.Red G.1 G.2 e13090 e13116 :=
  baseFull (.red_beta e2359 e7854 e1718 e13116 (by exact plugCorrect [e1718] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22789 (s : Reads G) : Core.Red G.1 G.2 e13091 e13117 :=
  baseFull (.red_app e13090 e13116 e4522 (h22788 s) ⟨by decide, by decide⟩)

private theorem h22793 (s : Reads G) : Core.Red G.1 G.2 e13117 e13119 :=
  baseFull (.red_beta e1 e13115 e4522 e13119 (by exact plugCorrect [e4522] rfl e13115 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22794 (s : Reads G) : Core.Red G.1 G.2 e13091 e13119 :=
  baseFull (.red_trans e13091 e13117 e13119 (h22789 s) (h22793 s) ⟨by decide, by decide⟩)

private theorem h22795 (s : Reads G) : Core.Red G.1 G.2 e13092 e13120 :=
  baseFull (.red_app e13091 e13119 e1789 (h22794 s) ⟨by decide, by decide⟩)

private theorem h22820 (s : Reads G) : Core.Red G.1 G.2 e13120 e13133 :=
  baseFull (.red_beta e13074 e13118 e1789 e13133 (by exact plugCorrect [e1789] rfl e13118 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22821 (s : Reads G) : Core.Red G.1 G.2 e13092 e13133 :=
  baseFull (.red_trans e13092 e13120 e13133 (h22795 s) (h22820 s) ⟨by decide, by decide⟩)

private theorem h22822 (s : Reads G) : Core.Red G.1 G.2 e13087 e13133 :=
  baseFull (.red_trans e13087 e13092 e13133 (h22740 s) (h22821 s) ⟨by decide, by decide⟩)

private theorem h22823 (s : Reads G) : Core.Infer G.1 G.2 e4522 e1 :=
  baseFull (.infer_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h22830 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e13133 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e13133 e4522 e4522 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e13096,e13124,e13131,e4522],[e13096,e13124,e13131],[],[],0,(Spine.spine_app _ e4522 _ [e13096,e13124,e13131] (Spine.spine_app _ e13131 _ [e13096,e13124] (Spine.spine_app _ e13124 _ [e13096] (Spine.spine_app _ e13096 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h11526 s) ⟨e1,[],[],(h22823 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h22833 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e13089 true :=
  baseFull (.stuck_proj e13089 e13087 e13133 7 0 [e4352] (by decide) (Spine.spine_app _ e4352 _ [] (Spine.spine_head e13088 (fun _ _ h => nomatch h))) true (fun _ => h22822 s) (by intro h; first | rfl | cases h) (h22830 s))

private theorem h22835 (s : Reads G) : Core.Infer G.1 G.2 e1690 e1686 :=
  baseFull (.infer_const 165 0 0 [] e1686 e1686 rfl s.c106 (by lv) ⟨by decide, by decide⟩)

private theorem h22838 (s : Reads G) : Core.Infer G.1 G.2 e11150 e13134 :=
  baseFull (.infer_app e1690 e8566 e1686 e9 e1685 e13134 (h22835 s) (.inl rfl) (by exact plugCorrect [e8566] rfl e1685 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22840 (s : Reads G) : Core.Infer G.1 G.2 e11162 e122 :=
  baseFull (.infer_app e11150 e10871 e13134 e11143 e122 e122 (h22838 s) (.inl rfl) (by exact plugCorrect [e10871] rfl e122 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22845 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11447 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e11447 e13089 e11162 e122 18 15 0 0 2 0 ⟨by decide,[(Level.succ Level.zero)],[e11148,e10886,e11431,e11162],[e11148,e10886,e11431],[],[],0,(Spine.spine_app _ e11162 _ [e11148,e10886,e11431] (Spine.spine_app _ e11431 _ [e11148,e10886] (Spine.spine_app _ e10886 _ [e11148] (Spine.spine_app _ e11148 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h)))))),s.recKind27,s.recPrivate27,s.recData27,rfl,(.inr (h22737 s))⟩ (h22833 s) ⟨e122,[],[],(h22840 s),(.inl rfl),(Spine.spine_head e122 (fun _ _ h => nomatch h)),s.isInd21,s.indPrivate21,s.indData21⟩ (by decide)⟩)

private theorem h22846 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11447 2 :=
  baseFull (.normal_stuck e11447 2 true (.inr rfl) (h22845 s))

private theorem h22850 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11246 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e11246 e13089 e11162 e122 18 15 0 0 2 0 ⟨by decide,[(Level.succ Level.zero)],[e11148,e10886,e11098,e11162],[e11148,e10886,e11098],[],[],0,(Spine.spine_app _ e11162 _ [e11148,e10886,e11098] (Spine.spine_app _ e11098 _ [e11148,e10886] (Spine.spine_app _ e10886 _ [e11148] (Spine.spine_app _ e11148 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h)))))),s.recKind27,s.recPrivate27,s.recData27,rfl,(.inr (h22737 s))⟩ (h22833 s) ⟨e122,[],[],(h22840 s),(.inl rfl),(Spine.spine_head e122 (fun _ _ h => nomatch h)),s.isInd21,s.indPrivate21,s.indData21⟩ (by decide)⟩)

private theorem h22851 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11246 2 :=
  baseFull (.normal_stuck e11246 2 true (.inr rfl) (h22850 s))

private theorem h22852 (s : Reads G) : Core.DefEq G.1 G.2 e11447 e11246 true :=
  baseFull (.defeq_app_ev e11446 e11162 e11245 e11162 e11447 e11246 true true (fun _ => h22629 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22846 s), (fun _ => h22851 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22855 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11448 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e11448 e13089 e11162 e122 18 15 0 0 2 0 ⟨by decide,[(Level.succ Level.zero)],[e11148,e10886,e11431,e11162,e11166],[e11148,e10886,e11431],[],[e11166],0,(Spine.spine_app _ e11166 _ [e11148,e10886,e11431,e11162] (Spine.spine_app _ e11162 _ [e11148,e10886,e11431] (Spine.spine_app _ e11431 _ [e11148,e10886] (Spine.spine_app _ e10886 _ [e11148] (Spine.spine_app _ e11148 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h))))))),s.recKind27,s.recPrivate27,s.recData27,rfl,(.inr (h22737 s))⟩ (h22833 s) ⟨e122,[],[],(h22840 s),(.inl rfl),(Spine.spine_head e122 (fun _ _ h => nomatch h)),s.isInd21,s.indPrivate21,s.indData21⟩ (by decide)⟩)

private theorem h22856 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11448 2 :=
  baseFull (.normal_stuck e11448 2 true (.inr rfl) (h22855 s))

private theorem h22859 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e11247 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e11247 e13089 e11162 e122 18 15 0 0 2 0 ⟨by decide,[(Level.succ Level.zero)],[e11148,e10886,e11098,e11162,e11166],[e11148,e10886,e11098],[],[e11166],0,(Spine.spine_app _ e11166 _ [e11148,e10886,e11098,e11162] (Spine.spine_app _ e11162 _ [e11148,e10886,e11098] (Spine.spine_app _ e11098 _ [e11148,e10886] (Spine.spine_app _ e10886 _ [e11148] (Spine.spine_app _ e11148 _ [] (Spine.spine_head e1592 (fun _ _ h => nomatch h))))))),s.recKind27,s.recPrivate27,s.recData27,rfl,(.inr (h22737 s))⟩ (h22833 s) ⟨e122,[],[],(h22840 s),(.inl rfl),(Spine.spine_head e122 (fun _ _ h => nomatch h)),s.isInd21,s.indPrivate21,s.indData21⟩ (by decide)⟩)

private theorem h22860 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e11247 2 :=
  baseFull (.normal_stuck e11247 2 true (.inr rfl) (h22859 s))

private theorem h22861 (s : Reads G) : Core.DefEq G.1 G.2 e11448 e11247 true :=
  baseFull (.defeq_app_ev e11447 e11166 e11246 e11166 e11448 e11247 true true (fun _ => h22852 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class65, s.class53, s.class8, s.class79, s.class6, s.class82, s.class118, s.class105, s.class27, s.class109,Expr.fvb]⟩, (fun _ => h22856 s), (fun _ => h22860 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h22862 (s : Reads G) : Core.DefEq G.1 G.2 e11444 e11247 true :=
  baseFull (.defeq_red e11444 e11448 e11247 true true true (h18708 s) (fun _ => h22861 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22863 (s : Reads G) : Core.DefEq G.1 G.2 e11442 e11247 true :=
  baseFull (.defeq_red e11442 e11444 e11247 true true true (h18699 s) (fun _ => h22862 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22864 (s : Reads G) : Core.DefEq G.1 G.2 e11435 e11247 true :=
  baseFull (.defeq_red e11435 e11442 e11247 true true true (h18697 s) (fun _ => h22863 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22865 (s : Reads G) : Core.DefEq G.1 G.2 e11433 e11247 true :=
  baseFull (.defeq_red e11433 e11435 e11247 true true true (h18680 s) (fun _ => h22864 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22866 (s : Reads G) : Core.DefEq G.1 G.2 e11385 e11247 true :=
  baseFull (.defeq_red e11385 e11433 e11247 true true true (h18678 s) (fun _ => h22865 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22867 (s : Reads G) : Core.DefEq G.1 G.2 e11382 e11247 true :=
  baseFull (.defeq_red e11382 e11385 e11247 true true true (h18574 s) (fun _ => h22866 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22868 (s : Reads G) : Core.DefEq G.1 G.2 e11374 e11247 true :=
  baseFull (.defeq_red e11374 e11382 e11247 true true true (h18571 s) (fun _ => h22867 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22869 (s : Reads G) : Core.DefEq G.1 G.2 e11372 e11247 true :=
  baseFull (.defeq_red e11372 e11374 e11247 true true true (h18553 s) (fun _ => h22868 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22870 (s : Reads G) : Core.DefEq G.1 G.2 e11328 e11247 true :=
  baseFull (.defeq_red e11328 e11372 e11247 true true true (h18551 s) (fun _ => h22869 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22871 (s : Reads G) : Core.DefEq G.1 G.2 e11323 e11247 true :=
  baseFull (.defeq_red e11323 e11328 e11247 true true true (h18472 s) (fun _ => h22870 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22872 (s : Reads G) : Core.DefEq G.1 G.2 e11279 e11247 true :=
  baseFull (.defeq_red e11279 e11323 e11247 true true true (h18467 s) (fun _ => h22871 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22873 (s : Reads G) : Core.DefEq G.1 G.2 e11274 e11247 true :=
  baseFull (.defeq_red e11274 e11279 e11247 true true true (h18362 s) (fun _ => h22872 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22874 (s : Reads G) : Core.DefEq G.1 G.2 e11271 e11247 true :=
  baseFull (.defeq_red e11271 e11274 e11247 true true true (h18352 s) (fun _ => h22873 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22875 (s : Reads G) : Core.DefEq G.1 G.2 e11251 e11247 true :=
  baseFull (.defeq_red e11251 e11271 e11247 true true true (h18349 s) (fun _ => h22874 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22876 (s : Reads G) : Core.DefEq G.1 G.2 e11225 e11247 true :=
  baseFull (.defeq_red e11225 e11251 e11247 true true true (h18310 s) (fun _ => h22875 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22877 (s : Reads G) : Core.DefEq G.1 G.2 e11247 e11225 true :=
  baseFull (.defeq_symm e11247 e11225 true true (h22876 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22878 (s : Reads G) : Core.DefEq G.1 G.2 e11182 e11225 true :=
  baseFull (.defeq_red e11182 e11247 e11225 true true true (h18306 s) (fun _ => h22877 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22879 (s : Reads G) : Core.DefEq G.1 G.2 e11225 e11182 true :=
  baseFull (.defeq_symm e11225 e11182 true true (h22878 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22880 (s : Reads G) : Core.DefEq G.1 G.2 e11187 e11182 true :=
  baseFull (.defeq_red e11187 e11225 e11182 true true true (h18253 s) (fun _ => h22879 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22881 (s : Reads G) : Core.DefEq G.1 G.2 e11141 e11182 true :=
  baseFull (.defeq_red e11141 e11187 e11182 true true true (h18142 s) (fun _ => h22880 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22882 (s : Reads G) : Core.DefEq G.1 G.2 e11182 e11141 true :=
  baseFull (.defeq_symm e11182 e11141 true true (h22881 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22883 (s : Reads G) : Core.DefEq G.1 G.2 e11177 e11141 true :=
  baseFull (.defeq_red e11177 e11182 e11141 true true true (h18137 s) (fun _ => h22882 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22884 (s : Reads G) : Core.DefEq G.1 G.2 e11104 e11141 true :=
  baseFull (.defeq_red e11104 e11177 e11141 true true true (h18132 s) (fun _ => h22883 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22885 (s : Reads G) : Core.DefEq G.1 G.2 e11141 e11104 true :=
  baseFull (.defeq_symm e11141 e11104 true true (h22884 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22886 (s : Reads G) : Core.DefEq G.1 G.2 e11108 e11104 true :=
  baseFull (.defeq_red e11108 e11141 e11104 true true true (h18049 s) (fun _ => h22885 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22887 (s : Reads G) : Core.DefEq G.1 G.2 e10776 e11104 true :=
  baseFull (.defeq_red e10776 e11108 e11104 true true true (h17979 s) (fun _ => h22886 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22888 (s : Reads G) : Core.DefEq G.1 G.2 e11104 e10776 true :=
  baseFull (.defeq_symm e11104 e10776 true true (h22887 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22889 (s : Reads G) : Core.DefEq G.1 G.2 e11100 e10776 true :=
  baseFull (.defeq_red e11100 e11104 e10776 true true true (h17975 s) (fun _ => h22888 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22890 (s : Reads G) : Core.DefEq G.1 G.2 e11010 e10776 true :=
  baseFull (.defeq_red e11010 e11100 e10776 true true true (h17971 s) (fun _ => h22889 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22891 (s : Reads G) : Core.DefEq G.1 G.2 e11004 e10776 true :=
  baseFull (.defeq_red e11004 e11010 e10776 true true true (h17759 s) (fun _ => h22890 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22892 (s : Reads G) : Core.DefEq G.1 G.2 e10903 e10776 true :=
  baseFull (.defeq_red e10903 e11004 e10776 true true true (h17753 s) (fun _ => h22891 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22893 (s : Reads G) : Core.DefEq G.1 G.2 e10897 e10776 true :=
  baseFull (.defeq_red e10897 e10903 e10776 true true true (h17559 s) (fun _ => h22892 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22894 (s : Reads G) : Core.DefEq G.1 G.2 e10849 e10776 true :=
  baseFull (.defeq_red e10849 e10897 e10776 true true true (h17553 s) (fun _ => h22893 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22895 (s : Reads G) : Core.DefEq G.1 G.2 e10845 e10776 true :=
  baseFull (.defeq_red e10845 e10849 e10776 true true true (h17469 s) (fun _ => h22894 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22896 (s : Reads G) : Core.DefEq G.1 G.2 e10820 e10776 true :=
  baseFull (.defeq_red e10820 e10845 e10776 true true true (h17465 s) (fun _ => h22895 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22897 (s : Reads G) : Core.DefEq G.1 G.2 e10810 e10776 true :=
  baseFull (.defeq_red e10810 e10820 e10776 true true true (h17406 s) (fun _ => h22896 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22898 (s : Reads G) : Core.DefEq G.1 G.2 e10806 e10776 true :=
  baseFull (.defeq_red e10806 e10810 e10776 true true true (h17389 s) (fun _ => h22897 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22899 (s : Reads G) : Core.DefEq G.1 G.2 e10793 e10776 true :=
  baseFull (.defeq_red e10793 e10806 e10776 true true true (h17385 s) (fun _ => h22898 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22900 (s : Reads G) : Core.DefEq G.1 G.2 e10703 e10776 true :=
  baseFull (.defeq_red e10703 e10793 e10776 true true true (h17360 s) (fun _ => h22899 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22905 (s : Reads G) : Core.DefEq G.1 G.2 e10789 e10787 true :=
  baseFull (.defeq_app e38 e10703 e38 e10776 true true (fun h => (h rfl).elim) (fun _ => h22900 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10703]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10776]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22910 (s : Reads G) : Core.DefEq G.1 G.2 e10790 e10788 true :=
  baseFull (.defeq_app e10789 e4522 e10787 e4522 true true (fun _ => h22905 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10703,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10776,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22911 (s : Reads G) : Core.DefEq G.1 G.2 e10784 e10788 true :=
  baseFull (.defeq_red e10784 e10790 e10788 true true true (h17357 s) (fun _ => h22910 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22912 (s : Reads G) : Core.DefEq G.1 G.2 e10788 e10784 true :=
  baseFull (.defeq_symm e10788 e10784 true true (h22911 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22913 (s : Reads G) : Core.DefEq G.1 G.2 e10786 e10784 true :=
  baseFull (.defeq_red e10786 e10788 e10784 true true true (h17355 s) (fun _ => h22912 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22914 (s : Reads G) : Core.DefEq G.1 G.2 e10780 e10784 true :=
  baseFull (.defeq_red e10780 e10786 e10784 true true true (h17353 s) (fun _ => h22913 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22915 (s : Reads G) : Core.DefEq G.1 G.2 e10784 e10780 true :=
  baseFull (.defeq_symm e10784 e10780 true true (h22914 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22916 (s : Reads G) : Core.DefEq G.1 G.2 e10782 e10780 true :=
  baseFull (.defeq_red e10782 e10784 e10780 true true true (h17351 s) (fun _ => h22915 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22917 (s : Reads G) : Core.DefEq G.1 G.2 e10770 e10780 true :=
  baseFull (.defeq_red e10770 e10782 e10780 true true true (h17349 s) (fun _ => h22916 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22918 (s : Reads G) : Core.DefEq G.1 G.2 e10780 e10770 true :=
  baseFull (.defeq_symm e10780 e10770 true true (h22917 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22919 (s : Reads G) : Core.DefEq G.1 G.2 e10778 e10770 true :=
  baseFull (.defeq_red e10778 e10780 e10770 true true true (h17347 s) (fun _ => h22918 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22920 (s : Reads G) : Core.DefEq G.1 G.2 e10773 e10770 true :=
  baseFull (.defeq_red e10773 e10778 e10770 true true true (h17345 s) (fun _ => h22919 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22921 (s : Reads G) : Core.DefEq G.1 G.2 e10770 e10773 true :=
  baseFull (.defeq_symm e10770 e10773 true true (h22920 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h22922 (s : Reads G) : Core.DefEq G.1 G.2 e10771 e10731 true :=
  baseFull (.defeq_pi e8782 e8782 e10770 e10730 e10770 e10773 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10741] rfl e10770 0 (by decide)) (by exact plugCorrect [e10741] rfl e10730 0 (by decide)) (fun _ => h22921 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h22924 (s : Reads G) : Core.Check G.1 G.2 e10689 e10739 :=
  baseFull (.check_app e10663 e10688 e10740 e10731 e10739 e10771 e10739 (h17264 s) (.inl rfl) (h17325 s) (fun _ => h22922 s) (by exact plugCorrect [e10688] rfl e10739 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22947 (s : Reads G) : Core.Check G.1 G.2 e10670 e13147 :=
  baseFull (.check_app e591 e8782 e6052 e9 e6051 e9 e13147 (h4887 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e6051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22953 (s : Reads G) : Core.Check G.1 G.2 e10671 e13148 :=
  baseFull (.check_app e2000 e8782 e1482 e9 e1481 e9 e13148 (h14827 s) (.inl rfl) (h12419 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8782] rfl e1481 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22954 (s : Reads G) : Core.Check G.1 G.2 e13135 e10649 :=
  baseFull (.check_fvar 3 e10649 ⟨by decide, by decide⟩)

private theorem h22956 (s : Reads G) : Core.Check G.1 G.2 e13136 e10655 :=
  baseFull (.check_app e10671 e13135 e13148 e10649 e10655 e10649 e10655 (h22953 s) (.inl rfl) (h22954 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13135] rfl e10655 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22958 (s : Reads G) : Core.Check G.1 G.2 e13137 e10698 :=
  baseFull (.check_app e10640 e13136 e10699 e10655 e10698 e10655 e10698 (h17140 s) (.inl rfl) (h22956 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13136] rfl e10698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22959 (s : Reads G) : Core.Check G.1 G.2 e13138 e10697 :=
  baseFull (.check_app e13137 e10647 e10698 e10695 e10697 e10695 e10697 (h22958 s) (.inl rfl) (h17178 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10647] rfl e10697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22960 (s : Reads G) : Core.Check G.1 G.2 e13139 e1 :=
  baseFull (.check_app e13138 e10650 e10697 e10696 e1 e10696 e1 (h22959 s) (.inl rfl) (h17185 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10650] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22962 (s : Reads G) : Core.Check G.1 G.2 e13140 e28 :=
  baseFull (.check_app e41 e13139 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h22960 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13139] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22963 (s : Reads G) : Core.Check G.1 G.2 e13141 e9 :=
  baseFull (.check_app e13140 e4522 e28 e1 e9 e1 e9 (h22962 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22970 (s : Reads G) : Core.Check G.1 G.2 e13142 e13150 :=
  baseFull (.check_app e10670 e13141 e13147 e9 e13146 e9 e13150 (h22947 s) (.inl rfl) (h22963 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13141] rfl e13146 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22972 (s : Reads G) : Core.Check G.1 G.2 e13143 e13149 :=
  baseFull (.check_app e13142 e8793 e13150 e8782 e13149 e8782 e13149 (h22970 s) (.inl rfl) (h12465 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8793] rfl e13149 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22974 (s : Reads G) : Core.Check G.1 G.2 e13144 e13141 :=
  baseFull (.check_app e13143 e13135 e13149 e10649 e13141 e10649 e13141 (h22972 s) (.inl rfl) (h22954 s) (fun h => (h rfl).elim) (by exact plugCorrect [e13135] rfl e13141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h22988 (s : Reads G) : Core.Check G.1 G.2 e10692 e13151 :=
  baseFull (.check_lam e10649 e10691 e13144 e13141 e10677 e9 3 Level.zero (by decide) (by exact plugCorrect [e13135] rfl e10691 0 (by decide)) (h17182 s) (.inl rfl) (h22974 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23019 (s : Reads G) : Core.Red G.1 G.2 e13159 e13164 :=
  baseFull (.red_beta e10655 e10660 e13158 e13164 (by exact plugCorrect [e13158] rfl e10660 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23020 (s : Reads G) : Core.Red G.1 G.2 e13163 e13165 :=
  baseFull (.red_app e41 e4391 e13162 (h139 s) ⟨by decide, by decide⟩)

private theorem h23021 (s : Reads G) : Core.Red G.1 G.2 e13164 e13166 :=
  baseFull (.red_app e13163 e13165 e4522 (h23020 s) ⟨by decide, by decide⟩)

private theorem h23022 (s : Reads G) : Core.Red G.1 G.2 e13156 e13167 :=
  baseFull (.red_app e41 e4391 e13155 (h139 s) ⟨by decide, by decide⟩)

private theorem h23023 (s : Reads G) : Core.Red G.1 G.2 e13157 e13168 :=
  baseFull (.red_app e13156 e13167 e4522 (h23022 s) ⟨by decide, by decide⟩)

private theorem h23024 (s : Reads G) : Core.Red G.1 G.2 e13167 e13169 :=
  baseFull (.red_app e4391 e4396 e13155 (h150 s) ⟨by decide, by decide⟩)

private theorem h23025 (s : Reads G) : Core.Red G.1 G.2 e13168 e13170 :=
  baseFull (.red_app e13167 e13169 e4522 (h23024 s) ⟨by decide, by decide⟩)

private theorem h23026 (s : Reads G) : Core.Red G.1 G.2 e13165 e13171 :=
  baseFull (.red_app e4391 e4396 e13162 (h150 s) ⟨by decide, by decide⟩)

private theorem h23027 (s : Reads G) : Core.Red G.1 G.2 e13166 e13172 :=
  baseFull (.red_app e13165 e13171 e4522 (h23026 s) ⟨by decide, by decide⟩)

private theorem h23028 (s : Reads G) : Core.Red G.1 G.2 e13171 e13173 :=
  baseFull (.red_app e4396 e38 e13162 (h183 s) ⟨by decide, by decide⟩)

private theorem h23029 (s : Reads G) : Core.Red G.1 G.2 e13172 e13174 :=
  baseFull (.red_app e13171 e13173 e4522 (h23028 s) ⟨by decide, by decide⟩)

private theorem h23030 (s : Reads G) : Core.Red G.1 G.2 e13169 e13175 :=
  baseFull (.red_app e4396 e38 e13155 (h183 s) ⟨by decide, by decide⟩)

private theorem h23031 (s : Reads G) : Core.Red G.1 G.2 e13170 e13176 :=
  baseFull (.red_app e13169 e13175 e4522 (h23030 s) ⟨by decide, by decide⟩)

private theorem h23032 (s : Reads G) : Core.Red G.1 G.2 e10671 e13177 :=
  baseFull (.red_app e2000 e1486 e8782 (h14925 s) ⟨by decide, by decide⟩)

private theorem h23033 (s : Reads G) : Core.Red G.1 G.2 e13152 e13178 :=
  baseFull (.red_app e10671 e13177 e10709 (h23032 s) ⟨by decide, by decide⟩)

private theorem h23040 (s : Reads G) : Core.Red G.1 G.2 e13177 e13179 :=
  baseFull (.red_beta e9 e1485 e8782 e13179 (by exact plugCorrect [e8782] rfl e1485 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23041 (s : Reads G) : Core.Red G.1 G.2 e13178 e13180 :=
  baseFull (.red_app e13177 e13179 e10709 (h23040 s) ⟨by decide, by decide⟩)

private theorem h23042 (s : Reads G) : Core.Red G.1 G.2 e13180 e13158 :=
  baseFull (.red_beta e10649 e10717 e10709 e13158 (by exact plugCorrect [e10709] rfl e10717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23043 (s : Reads G) : Core.Red G.1 G.2 e13178 e13158 :=
  baseFull (.red_trans e13178 e13180 e13158 (h23041 s) (h23042 s) ⟨by decide, by decide⟩)

private theorem h23047 (s : Reads G) : Core.DefEq G.1 G.2 e13178 e13158 true :=
  baseFull (.defeq_red e13178 e13158 e13158 true true false (h23043 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 163 [] [e8782,e128,e10709]) s.elim30 s.plain30) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23048 (s : Reads G) : Core.DefEq G.1 G.2 e13152 e13158 true :=
  baseFull (.defeq_red e13152 e13178 e13158 true true true (h23033 s) (fun _ => h23047 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23054 (s : Reads G) : Core.DefEq G.1 G.2 e13153 e13160 true :=
  baseFull (.defeq_app e10640 e13152 e10640 e13158 true true (fun h => (h rfl).elim) (fun _ => h23048 s) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e13152]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e13158]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23059 (s : Reads G) : Core.DefEq G.1 G.2 e13154 e13161 true :=
  baseFull (.defeq_app e13153 e10647 e13160 e10647 true true (fun _ => h23054 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e13152,e10647]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e13158,e10647]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23064 (s : Reads G) : Core.DefEq G.1 G.2 e13155 e13162 true :=
  baseFull (.defeq_app e13154 e10650 e13161 e10650 true true (fun _ => h23059 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e13152,e10647,e10650]) s.elim105 s.plain105) (NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e13158,e10647,e10650]) s.elim105 s.plain105) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23069 (s : Reads G) : Core.DefEq G.1 G.2 e13175 e13173 true :=
  baseFull (.defeq_app e38 e13155 e38 e13162 true true (fun h => (h rfl).elim) (fun _ => h23064 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13155]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13162]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23074 (s : Reads G) : Core.DefEq G.1 G.2 e13176 e13174 true :=
  baseFull (.defeq_app e13175 e4522 e13173 e4522 true true (fun _ => h23069 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13155,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e13162,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23075 (s : Reads G) : Core.DefEq G.1 G.2 e13170 e13174 true :=
  baseFull (.defeq_red e13170 e13176 e13174 true true true (h23031 s) (fun _ => h23074 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23076 (s : Reads G) : Core.DefEq G.1 G.2 e13174 e13170 true :=
  baseFull (.defeq_symm e13174 e13170 true true (h23075 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23077 (s : Reads G) : Core.DefEq G.1 G.2 e13172 e13170 true :=
  baseFull (.defeq_red e13172 e13174 e13170 true true true (h23029 s) (fun _ => h23076 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23078 (s : Reads G) : Core.DefEq G.1 G.2 e13166 e13170 true :=
  baseFull (.defeq_red e13166 e13172 e13170 true true true (h23027 s) (fun _ => h23077 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23079 (s : Reads G) : Core.DefEq G.1 G.2 e13170 e13166 true :=
  baseFull (.defeq_symm e13170 e13166 true true (h23078 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23080 (s : Reads G) : Core.DefEq G.1 G.2 e13168 e13166 true :=
  baseFull (.defeq_red e13168 e13170 e13166 true true true (h23025 s) (fun _ => h23079 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23081 (s : Reads G) : Core.DefEq G.1 G.2 e13157 e13166 true :=
  baseFull (.defeq_red e13157 e13168 e13166 true true true (h23023 s) (fun _ => h23080 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23082 (s : Reads G) : Core.DefEq G.1 G.2 e13166 e13157 true :=
  baseFull (.defeq_symm e13166 e13157 true true (h23081 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23083 (s : Reads G) : Core.DefEq G.1 G.2 e13164 e13157 true :=
  baseFull (.defeq_red e13164 e13166 e13157 true true true (h23021 s) (fun _ => h23082 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23084 (s : Reads G) : Core.DefEq G.1 G.2 e13159 e13157 true :=
  baseFull (.defeq_red e13159 e13164 e13157 true true true (h23019 s) (fun _ => h23083 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23085 (s : Reads G) : Core.DefEq G.1 G.2 e13157 e13159 true :=
  baseFull (.defeq_symm e13157 e13159 true true (h23084 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23086 (s : Reads G) : Core.DefEq G.1 G.2 e13151 e10733 true :=
  baseFull (.defeq_pi e10649 e10649 e10677 e10732 e13157 e13159 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10709] rfl e10677 0 (by decide)) (by exact plugCorrect [e10709] rfl e10732 0 (by decide)) (fun _ => h23085 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23088 (s : Reads G) : Core.Check G.1 G.2 e10693 e10738 :=
  baseFull (.check_app e10689 e10692 e10739 e10733 e10738 e13151 e10738 (h22924 s) (.inl rfl) (h22988 s) (fun _ => h23086 s) (by exact plugCorrect [e10692] rfl e10738 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23100 (s : Reads G) : Core.Red G.1 G.2 e10738 e10653 :=
  baseFull (.red_beta e10655 e10660 e10641 e10653 (by exact plugCorrect [e10641] rfl e10660 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23104 (s : Reads G) : Core.DefEq G.1 G.2 e10738 e10653 true :=
  baseFull (.defeq_red e10738 e10653 e10653 true true false (h23100 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e10651,e4522]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23107 (s : Reads G) : Core.Check G.1 G.2 e10694 e10738 :=
  baseFull (.check_let e10653 e10693 e5 e10693 e10738 e9 e10738 Level.zero (by exact plugCorrect [e10693] rfl e5 0 (by decide)) (h17190 s) (.inl rfl) (h23088 s) (fun _ => relax (h23104 s) (by decide) (by decide)) (h23088 s) ⟨by decide, by decide⟩)

private theorem h23109 (s : Reads G) : Core.Check G.1 G.2 e10684 e13181 :=
  baseFull (.check_lam e8782 e10683 e10694 e10738 e10738 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e10683 0 (by decide)) (h12419 s) (.inl rfl) (h23107 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23140 (s : Reads G) : Core.Check G.1 G.2 e10639 e13184 :=
  baseFull (.check_lam e1 e10638 e10684 e13181 e13183 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e10638 0 (by decide)) (h1 s) (.inl rfl) (h23109 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23162 (s : Reads G) : Core.Check G.1 G.2 e2115 e13188 :=
  baseFull (.check_lam e1 e2114 e10639 e13184 e13187 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2114 0 (by decide)) (h1 s) (.inl rfl) (h23140 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h23169 (s : Reads G) : Core.Red G.1 G.2 e10652 e13189 :=
  baseFull (.red_app e41 e4391 e10651 (h139 s) ⟨by decide, by decide⟩)

private theorem h23170 (s : Reads G) : Core.Red G.1 G.2 e10653 e13190 :=
  baseFull (.red_app e10652 e13189 e4522 (h23169 s) ⟨by decide, by decide⟩)

private theorem h23171 (s : Reads G) : Core.Red G.1 G.2 e10596 e13191 :=
  baseFull (.red_app e41 e4391 e10595 (h139 s) ⟨by decide, by decide⟩)

private theorem h23172 (s : Reads G) : Core.Red G.1 G.2 e10597 e13192 :=
  baseFull (.red_app e10596 e13191 e4522 (h23171 s) ⟨by decide, by decide⟩)

private theorem h23173 (s : Reads G) : Core.Red G.1 G.2 e13191 e13193 :=
  baseFull (.red_app e4391 e4396 e10595 (h150 s) ⟨by decide, by decide⟩)

private theorem h23174 (s : Reads G) : Core.Red G.1 G.2 e13192 e13194 :=
  baseFull (.red_app e13191 e13193 e4522 (h23173 s) ⟨by decide, by decide⟩)

private theorem h23175 (s : Reads G) : Core.Red G.1 G.2 e13189 e13195 :=
  baseFull (.red_app e4391 e4396 e10651 (h150 s) ⟨by decide, by decide⟩)

private theorem h23176 (s : Reads G) : Core.Red G.1 G.2 e13190 e13196 :=
  baseFull (.red_app e13189 e13195 e4522 (h23175 s) ⟨by decide, by decide⟩)

private theorem h23177 (s : Reads G) : Core.Red G.1 G.2 e13195 e13197 :=
  baseFull (.red_app e4396 e38 e10651 (h183 s) ⟨by decide, by decide⟩)

private theorem h23178 (s : Reads G) : Core.Red G.1 G.2 e13196 e13198 :=
  baseFull (.red_app e13195 e13197 e4522 (h23177 s) ⟨by decide, by decide⟩)

private theorem h23179 (s : Reads G) : Core.Red G.1 G.2 e13193 e13199 :=
  baseFull (.red_app e4396 e38 e10595 (h183 s) ⟨by decide, by decide⟩)

private theorem h23180 (s : Reads G) : Core.Red G.1 G.2 e13194 e13200 :=
  baseFull (.red_app e13193 e13199 e4522 (h23179 s) ⟨by decide, by decide⟩)

private theorem h23182 (s : Reads G) : Core.Red G.1 G.2 e2048 e2047 :=
  baseFull (.red_delta 136 0 0 [] e2047 e1179 e2047 rfl s.plain120 s.elim120 s.v120 s.c120 (by lv) ⟨by decide, by decide⟩)

private theorem h23183 (s : Reads G) : Core.Red G.1 G.2 e10589 e13201 :=
  baseFull (.red_app e2048 e2047 e4352 (h23182 s) ⟨by decide, by decide⟩)

private theorem h23184 (s : Reads G) : Core.Red G.1 G.2 e10595 e13202 :=
  baseFull (.red_app e10589 e13201 e4522 (h23183 s) ⟨by decide, by decide⟩)

private theorem h23198 (s : Reads G) : Core.Red G.1 G.2 e13201 e13210 :=
  baseFull (.red_beta e1 e2046 e4352 e13210 (by exact plugCorrect [e4352] rfl e2046 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23199 (s : Reads G) : Core.Red G.1 G.2 e13202 e13211 :=
  baseFull (.red_app e13201 e13210 e4522 (h23198 s) ⟨by decide, by decide⟩)

private theorem h23217 (s : Reads G) : Core.Red G.1 G.2 e13211 e10651 :=
  baseFull (.red_beta e1 e13209 e4522 e10651 (by exact plugCorrect [e4522] rfl e13209 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h23218 (s : Reads G) : Core.Red G.1 G.2 e13202 e10651 :=
  baseFull (.red_trans e13202 e13211 e10651 (h23199 s) (h23217 s) ⟨by decide, by decide⟩)

private theorem h23223 (s : Reads G) : Core.DefEq G.1 G.2 e13202 e10651 true :=
  baseFull (.defeq_red e13202 e10651 e10651 true true false (h23218 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 166 [(Level.succ Level.zero)] [e1,e8782,e10641,e10647,e10650]) s.elim105 s.plain105) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23224 (s : Reads G) : Core.DefEq G.1 G.2 e10595 e10651 true :=
  baseFull (.defeq_red e10595 e13202 e10651 true true true (h23184 s) (fun _ => h23223 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23229 (s : Reads G) : Core.DefEq G.1 G.2 e13199 e13197 true :=
  baseFull (.defeq_app e38 e10595 e38 e10651 true true (fun h => (h rfl).elim) (fun _ => h23224 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10595]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10651]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23234 (s : Reads G) : Core.DefEq G.1 G.2 e13200 e13198 true :=
  baseFull (.defeq_app e13199 e4522 e13197 e4522 true true (fun _ => h23229 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10595,e4522]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e10651,e4522]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23235 (s : Reads G) : Core.DefEq G.1 G.2 e13194 e13198 true :=
  baseFull (.defeq_red e13194 e13200 e13198 true true true (h23180 s) (fun _ => h23234 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23236 (s : Reads G) : Core.DefEq G.1 G.2 e13198 e13194 true :=
  baseFull (.defeq_symm e13198 e13194 true true (h23235 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23237 (s : Reads G) : Core.DefEq G.1 G.2 e13196 e13194 true :=
  baseFull (.defeq_red e13196 e13198 e13194 true true true (h23178 s) (fun _ => h23236 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23238 (s : Reads G) : Core.DefEq G.1 G.2 e13190 e13194 true :=
  baseFull (.defeq_red e13190 e13196 e13194 true true true (h23176 s) (fun _ => h23237 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23239 (s : Reads G) : Core.DefEq G.1 G.2 e13194 e13190 true :=
  baseFull (.defeq_symm e13194 e13190 true true (h23238 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23240 (s : Reads G) : Core.DefEq G.1 G.2 e13192 e13190 true :=
  baseFull (.defeq_red e13192 e13194 e13190 true true true (h23174 s) (fun _ => h23239 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23241 (s : Reads G) : Core.DefEq G.1 G.2 e10597 e13190 true :=
  baseFull (.defeq_red e10597 e13192 e13190 true true true (h23172 s) (fun _ => h23240 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23242 (s : Reads G) : Core.DefEq G.1 G.2 e13190 e10597 true :=
  baseFull (.defeq_symm e13190 e10597 true true (h23241 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23243 (s : Reads G) : Core.DefEq G.1 G.2 e10653 e10597 true :=
  baseFull (.defeq_red e10653 e13190 e10597 true true true (h23170 s) (fun _ => h23242 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23244 (s : Reads G) : Core.DefEq G.1 G.2 e10738 e10597 true :=
  baseFull (.defeq_red e10738 e10653 e10597 true true true (h23100 s) (fun _ => h23243 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h23245 (s : Reads G) : Core.DefEq G.1 G.2 e13181 e10598 true :=
  baseFull (.defeq_pi e8782 e8782 e10738 e10597 e10738 e10597 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8793] rfl e10738 0 (by decide)) (by exact plugCorrect [e8793] rfl e10597 0 (by decide)) (fun _ => h23244 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23246 (s : Reads G) : Core.DefEq G.1 G.2 e13184 e10594 true :=
  baseFull (.defeq_pi e1 e1 e13183 e10593 e13181 e10598 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e13183 0 (by decide)) (by exact plugCorrect [e4522] rfl e10593 0 (by decide)) (fun _ => h23245 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h23247 (s : Reads G) : Core.DefEq G.1 G.2 e13188 e2055 true :=
  baseFull (.defeq_pi e1 e1 e13187 e2054 e13184 e10594 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e13187 0 (by decide)) (by exact plugCorrect [e4352] rfl e2054 0 (by decide)) (fun _ => h23246 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2055
def declValue : Expr := e2115
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore_lt"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h16979 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h23162 s,.inr (relax (h23247 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 1110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "isFalse")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 178 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLt")
  | 188 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_succ_self")
  | 136 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore")
  | 135 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCore") "go")
  | 1135 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "modCoreGo_lt")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 1134 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "modCore_lt") "match_1_1")
  | 978 => (ConLeche.Name.str .anonymous "absurd")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1137).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1137)) := by decide

end VLean.TermAdmission.StringRealNatModCore_lt
