import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.StringCertificate.Data
import Spec.ArithmeticCertificate.Data
import Proof.TermAdmission.NatWitnessMul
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

namespace VLean.TermAdmission.StringRealNatAdd_pos_right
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


private abbrev e1 : Expr := (Expr.const 0 [])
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
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e77 : Expr := (Expr.app e75 e76)
private abbrev e78 : Expr := (Expr.pi e1 e77)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 76 [Level.zero])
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
private abbrev e392 : Expr := (Expr.app e97 e76)
private abbrev e393 : Expr := (Expr.app e392 e74)
private abbrev e190 : Expr := (Expr.const 153 [])
private abbrev e394 : Expr := (Expr.pi e393 e190)
private abbrev e395 : Expr := (Expr.pi e1 e394)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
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
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e850 : Expr := (Expr.app e169 e7)
private abbrev e1256 : Expr := (Expr.app e850 e76)
private abbrev e1257 : Expr := (Expr.pi e1 e1256)
private abbrev e1258 : Expr := (Expr.pi e1 e1257)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e1259 : Expr := (Expr.pi e1258 e138)
private abbrev e1260 : Expr := (Expr.pi e1255 e1259)
private abbrev e1261 : Expr := (Expr.pi e1 e1260)
private abbrev e1262 : Expr := (Expr.pi e1 e1261)
private abbrev e1263 : Expr := (Expr.pi e1253 e1262)
private abbrev e1522 : Expr := (Expr.pi e190 e7)
private abbrev e1523 : Expr := (Expr.pi e119 e1522)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2381 : Expr := (Expr.pi e333 e9)
private abbrev e2382 : Expr := (Expr.pi e1 e2381)
private abbrev e2588 : Expr := (Expr.pi e1 e2382)
private abbrev e2532 : Expr := (Expr.app e75 e612)
private abbrev e2589 : Expr := (Expr.app e169 e612)
private abbrev e2590 : Expr := (Expr.app e2589 e7)
private abbrev e2591 : Expr := (Expr.app e2590 e5)
private abbrev e2592 : Expr := (Expr.pi e2532 e2591)
private abbrev e2593 : Expr := (Expr.pi e1 e2592)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e2540 : Expr := (Expr.app e75 e33)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e2284 : Expr := (Expr.app e291 e100)
private abbrev e2285 : Expr := (Expr.app e2284 e7)
private abbrev e2286 : Expr := (Expr.app e2285 e5)
private abbrev e2594 : Expr := (Expr.pi e2540 e2286)
private abbrev e2595 : Expr := (Expr.pi e1 e2594)
private abbrev e2596 : Expr := (Expr.pi e1 e2595)
private abbrev e1265 : Expr := (Expr.app e169 e132)
private abbrev e1735 : Expr := (Expr.app e1265 e127)
private abbrev e2290 : Expr := (Expr.app e1735 e8)
private abbrev e2597 : Expr := (Expr.pi e2596 e2290)
private abbrev e2598 : Expr := (Expr.pi e2593 e2597)
private abbrev e2599 : Expr := (Expr.pi e333 e2598)
private abbrev e2600 : Expr := (Expr.pi e1 e2599)
private abbrev e2601 : Expr := (Expr.pi e1 e2600)
private abbrev e2602 : Expr := (Expr.pi e2588 e2601)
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
private abbrev e942 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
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
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e4354 : Expr := (Expr.app e75 e4353)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e4371 : Expr := (Expr.app e32 e74)
private abbrev e4386 : Expr := (Expr.app e4385 e4371)
private abbrev e4372 : Expr := (Expr.app e97 e4371)
private abbrev e4388 : Expr := (Expr.lam e4355 e14)
private abbrev e4389 : Expr := (Expr.lam e0 e4388)
private abbrev e4390 : Expr := (Expr.app e4389 e1)
private abbrev e4391 : Expr := (Expr.app e4390 e40)
private abbrev e4392 : Expr := (Expr.app e4391 e74)
private abbrev e4394 : Expr := (Expr.lam e20 e14)
private abbrev e4395 : Expr := (Expr.app e4394 e40)
private abbrev e4396 : Expr := (Expr.proj 76 0 e40)
private abbrev e4397 : Expr := (Expr.app e4396 e74)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e4402 : Expr := (Expr.app e4401 e4371)
private abbrev e4404 : Expr := (Expr.app e30 e4371)
private abbrev e4406 : Expr := (Expr.app e38 e74)
private abbrev e4408 : Expr := (Expr.app e37 e74)
private abbrev e4410 : Expr := (Expr.app e4404 e5)
private abbrev e4411 : Expr := (Expr.lam e1 e4410)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e4971 : Expr := (Expr.fvar 2 e4940)
private abbrev e396 : Expr := (Expr.const 990 [])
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
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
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
private abbrev e7708 : Expr := (Expr.lam e7656 e1121)
private abbrev e7709 : Expr := (Expr.lam e7652 e7708)
private abbrev e7710 : Expr := (Expr.lam e0 e7709)
private abbrev e7711 : Expr := (Expr.lam e0 e7710)
private abbrev e7712 : Expr := (Expr.app e7711 e1)
private abbrev e7713 : Expr := (Expr.app e7712 e1)
private abbrev e7714 : Expr := (Expr.app e7713 e1)
private abbrev e7715 : Expr := (Expr.app e7714 e1312)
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
private abbrev e7807 : Expr := (Expr.app e1245 e7)
private abbrev e7808 : Expr := (Expr.pi e1250 e7807)
private abbrev e7809 : Expr := (Expr.pi e1 e7808)
private abbrev e7810 : Expr := (Expr.app e7795 e1245)
private abbrev e7811 : Expr := (Expr.app e7810 e7)
private abbrev e7812 : Expr := (Expr.app e7811 e5)
private abbrev e7813 : Expr := (Expr.proj 7 0 e7812)
private abbrev e7814 : Expr := (Expr.lam e7809 e7813)
private abbrev e7815 : Expr := (Expr.lam e1 e7814)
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
private abbrev e7486 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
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
private abbrev e7924 : Expr := (Expr.app e7862 e612)
private abbrev e7925 : Expr := (Expr.app e7862 e5)
private abbrev e7926 : Expr := (Expr.app e7862 e33)
private abbrev e7927 : Expr := (Expr.pi e7925 e7926)
private abbrev e7928 : Expr := (Expr.pi e1 e7927)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e7929 : Expr := (Expr.app e7863 e8)
private abbrev e7930 : Expr := (Expr.app e7929 e7)
private abbrev e7931 : Expr := (Expr.app e7930 e5)
private abbrev e7932 : Expr := (Expr.app e521 e7931)
private abbrev e7933 : Expr := (Expr.lam e1 e7932)
private abbrev e7934 : Expr := (Expr.lam e7928 e7933)
private abbrev e7935 : Expr := (Expr.lam e7924 e7934)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e627 : Expr := (Expr.app e127 e33)
private abbrev e628 : Expr := (Expr.pi e228 e627)
private abbrev e629 : Expr := (Expr.pi e1 e628)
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
private abbrev e7888 : Expr := (Expr.app e1304 e612)
private abbrev e7889 : Expr := (Expr.app e7888 e7836)
private abbrev e7890 : Expr := (Expr.app e7866 e7889)
private abbrev e7891 : Expr := (Expr.app e7890 e7836)
private abbrev e7936 : Expr := (Expr.app e7935 e7891)
private abbrev e7921 : Expr := (Expr.app e7920 e7891)
private abbrev e7892 : Expr := (Expr.app e7863 e7891)
private abbrev e7937 : Expr := (Expr.app e7892 e7)
private abbrev e7938 : Expr := (Expr.app e7937 e5)
private abbrev e7939 : Expr := (Expr.app e521 e7938)
private abbrev e7940 : Expr := (Expr.lam e1 e7939)
private abbrev e7941 : Expr := (Expr.lam e7928 e7940)
private abbrev e7893 : Expr := (Expr.app e1304 e33)
private abbrev e7894 : Expr := (Expr.app e7893 e5)
private abbrev e7895 : Expr := (Expr.app e7875 e7894)
private abbrev e7896 : Expr := (Expr.app e7895 e5)
private abbrev e7897 : Expr := (Expr.lam e7861 e7896)
private abbrev e7898 : Expr := (Expr.lam e1 e7897)
private abbrev e7942 : Expr := (Expr.app e7941 e7898)
private abbrev e7922 : Expr := (Expr.app e7921 e7898)
private abbrev e7943 : Expr := (Expr.app e7898 e5)
private abbrev e7899 : Expr := (Expr.app e7892 e7898)
private abbrev e7944 : Expr := (Expr.app e7899 e5)
private abbrev e7945 : Expr := (Expr.app e7943 e7944)
private abbrev e7946 : Expr := (Expr.lam e1 e7945)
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
private abbrev e2305 : Expr := (Expr.const 1100 [])
private abbrev e15443 : Expr := (Expr.app e1313 e4522)
private abbrev e15444 : Expr := (Expr.app e15443 e4352)
private abbrev e15445 : Expr := (Expr.app e75 e15444)
private abbrev e15446 : Expr := (Expr.pi e4940 e15445)
private abbrev e2626 : Expr := (Expr.app e1313 e7)
private abbrev e15439 : Expr := (Expr.app e2626 e4352)
private abbrev e15440 : Expr := (Expr.app e75 e15439)
private abbrev e15441 : Expr := (Expr.pi e4940 e15440)
private abbrev e15442 : Expr := (Expr.pi e1 e15441)
private abbrev e2627 : Expr := (Expr.app e2626 e8)
private abbrev e2628 : Expr := (Expr.app e75 e2627)
private abbrev e2629 : Expr := (Expr.pi e333 e2628)
private abbrev e2630 : Expr := (Expr.pi e1 e2629)
private abbrev e2631 : Expr := (Expr.pi e1 e2630)
private abbrev e2632 : Expr := (Expr.const 1101 [])
private abbrev e14492 : Expr := (Expr.pi e4940 e9)
private abbrev e15464 : Expr := (Expr.lam e4940 e15445)
private abbrev e14493 : Expr := (Expr.pi e1 e14492)
private abbrev e15462 : Expr := (Expr.lam e4940 e15440)
private abbrev e15463 : Expr := (Expr.lam e1 e15462)
private abbrev e2633 : Expr := (Expr.lam e333 e2628)
private abbrev e2634 : Expr := (Expr.lam e1 e2633)
private abbrev e2635 : Expr := (Expr.lam e1 e2634)
private abbrev e15465 : Expr := (Expr.app e2635 e612)
private abbrev e15466 : Expr := (Expr.app e15465 e7)
private abbrev e15467 : Expr := (Expr.app e15466 e5)
private abbrev e15468 : Expr := (Expr.pi e2532 e15467)
private abbrev e15469 : Expr := (Expr.pi e1 e15468)
private abbrev e15470 : Expr := (Expr.app e2635 e100)
private abbrev e15471 : Expr := (Expr.app e15470 e7)
private abbrev e15472 : Expr := (Expr.app e15471 e5)
private abbrev e15473 : Expr := (Expr.pi e2540 e15472)
private abbrev e15474 : Expr := (Expr.pi e1 e15473)
private abbrev e15475 : Expr := (Expr.pi e1 e15474)
private abbrev e15476 : Expr := (Expr.app e2635 e132)
private abbrev e15477 : Expr := (Expr.app e15476 e127)
private abbrev e15478 : Expr := (Expr.app e15477 e8)
private abbrev e15479 : Expr := (Expr.pi e15475 e15478)
private abbrev e15480 : Expr := (Expr.pi e15469 e15479)
private abbrev e15481 : Expr := (Expr.pi e333 e15480)
private abbrev e15482 : Expr := (Expr.pi e1 e15481)
private abbrev e15483 : Expr := (Expr.pi e1 e15482)
private abbrev e2636 : Expr := (Expr.app e2632 e2635)
private abbrev e15484 : Expr := (Expr.app e2635 e4352)
private abbrev e15485 : Expr := (Expr.app e15484 e127)
private abbrev e15486 : Expr := (Expr.app e15485 e8)
private abbrev e15487 : Expr := (Expr.pi e15475 e15486)
private abbrev e15488 : Expr := (Expr.pi e15469 e15487)
private abbrev e15489 : Expr := (Expr.pi e4940 e15488)
private abbrev e15490 : Expr := (Expr.pi e1 e15489)
private abbrev e15447 : Expr := (Expr.app e2636 e4352)
private abbrev e15491 : Expr := (Expr.app e15484 e4522)
private abbrev e15492 : Expr := (Expr.app e15491 e8)
private abbrev e15493 : Expr := (Expr.pi e15475 e15492)
private abbrev e15494 : Expr := (Expr.pi e15469 e15493)
private abbrev e15495 : Expr := (Expr.pi e4940 e15494)
private abbrev e15454 : Expr := (Expr.app e15447 e4522)
private abbrev e15496 : Expr := (Expr.app e15491 e4971)
private abbrev e15497 : Expr := (Expr.pi e15475 e15496)
private abbrev e15498 : Expr := (Expr.pi e15469 e15497)
private abbrev e15459 : Expr := (Expr.app e15454 e4971)
private abbrev e15507 : Expr := (Expr.pi e9 e1522)
private abbrev e1578 : Expr := (Expr.const 156 [Level.zero])
private abbrev e15499 : Expr := (Expr.app e7414 e612)
private abbrev e15500 : Expr := (Expr.app e75 e15499)
private abbrev e15508 : Expr := (Expr.pi e190 e15500)
private abbrev e15501 : Expr := (Expr.app e1578 e15500)
private abbrev e15509 : Expr := (Expr.app e4372 e74)
private abbrev e15510 : Expr := (Expr.pi e15509 e190)
private abbrev e2643 : Expr := (Expr.app e396 e74)
private abbrev e15504 : Expr := (Expr.fvar 1 e2532)
private abbrev e15511 : Expr := (Expr.app e4392 e612)
private abbrev e15512 : Expr := (Expr.app e4386 e74)
private abbrev e15513 : Expr := (Expr.app e4402 e74)
private abbrev e15514 : Expr := (Expr.app e4397 e612)
private abbrev e15515 : Expr := (Expr.app e4406 e612)
private abbrev e15516 : Expr := (Expr.app e4404 e74)
private abbrev e15517 : Expr := (Expr.app e4408 e612)
private abbrev e15518 : Expr := (Expr.app e4411 e612)
private abbrev e15519 : Expr := (Expr.app e4404 e612)
private abbrev e15505 : Expr := (Expr.app e2643 e15504)
private abbrev e15506 : Expr := (Expr.app e15501 e15505)
private abbrev e15520 : Expr := (Expr.pi e2532 e15500)
private abbrev e2644 : Expr := (Expr.app e2643 e5)
private abbrev e15502 : Expr := (Expr.app e15501 e2644)
private abbrev e15503 : Expr := (Expr.lam e2532 e15502)
private abbrev e2640 : Expr := (Expr.app e2626 e612)
private abbrev e2641 : Expr := (Expr.app e75 e2640)
private abbrev e15521 : Expr := (Expr.pi e2532 e2641)
private abbrev e15522 : Expr := (Expr.pi e1 e15521)
private abbrev e2642 : Expr := (Expr.app e1578 e2641)
private abbrev e2645 : Expr := (Expr.app e2642 e2644)
private abbrev e2646 : Expr := (Expr.lam e2532 e2645)
private abbrev e2647 : Expr := (Expr.lam e1 e2646)
private abbrev e15527 : Expr := (Expr.lam e2532 e2641)
private abbrev e15528 : Expr := (Expr.lam e1 e15527)
private abbrev e15529 : Expr := (Expr.app e15528 e4352)
private abbrev e15523 : Expr := (Expr.app e15465 e4352)
private abbrev e15530 : Expr := (Expr.lam e2532 e15500)
private abbrev e15531 : Expr := (Expr.app e15530 e15504)
private abbrev e15526 : Expr := (Expr.app e15523 e15504)
private abbrev e15524 : Expr := (Expr.app e15523 e5)
private abbrev e15525 : Expr := (Expr.pi e2532 e15524)
private abbrev e15460 : Expr := (Expr.app e15459 e2647)
private abbrev e15536 : Expr := (Expr.app e1309 e4522)
private abbrev e15537 : Expr := (Expr.app e15536 e4352)
private abbrev e15541 : Expr := (Expr.app e32 e15537)
private abbrev e15542 : Expr := (Expr.app e75 e15541)
private abbrev e15538 : Expr := (Expr.app e2305 e15537)
private abbrev e15543 : Expr := (Expr.pi e4354 e15542)
private abbrev e15539 : Expr := (Expr.lam e4354 e15538)
private abbrev e15540 : Expr := (Expr.fvar 2 e4354)
private abbrev e2649 : Expr := (Expr.app e1309 e7)
private abbrev e15532 : Expr := (Expr.app e2649 e4352)
private abbrev e15544 : Expr := (Expr.app e32 e15532)
private abbrev e15545 : Expr := (Expr.app e75 e15544)
private abbrev e15546 : Expr := (Expr.pi e4354 e15545)
private abbrev e15547 : Expr := (Expr.pi e1 e15546)
private abbrev e15533 : Expr := (Expr.app e2305 e15532)
private abbrev e15534 : Expr := (Expr.lam e4354 e15533)
private abbrev e15535 : Expr := (Expr.lam e1 e15534)
private abbrev e2650 : Expr := (Expr.app e2649 e8)
private abbrev e15548 : Expr := (Expr.app e32 e2650)
private abbrev e15549 : Expr := (Expr.app e75 e15548)
private abbrev e15550 : Expr := (Expr.pi e2540 e15549)
private abbrev e15551 : Expr := (Expr.pi e1 e15550)
private abbrev e15552 : Expr := (Expr.pi e1 e15551)
private abbrev e2651 : Expr := (Expr.app e2305 e2650)
private abbrev e2652 : Expr := (Expr.lam e2540 e2651)
private abbrev e2653 : Expr := (Expr.lam e1 e2652)
private abbrev e2654 : Expr := (Expr.lam e1 e2653)
private abbrev e15562 : Expr := (Expr.app e2626 e4353)
private abbrev e15563 : Expr := (Expr.app e75 e15562)
private abbrev e15564 : Expr := (Expr.lam e4354 e15563)
private abbrev e15565 : Expr := (Expr.lam e1 e15564)
private abbrev e15553 : Expr := (Expr.app e2635 e4353)
private abbrev e15566 : Expr := (Expr.app e15565 e4522)
private abbrev e15558 : Expr := (Expr.app e15553 e4522)
private abbrev e15567 : Expr := (Expr.app e15443 e4353)
private abbrev e15568 : Expr := (Expr.app e75 e15567)
private abbrev e15569 : Expr := (Expr.lam e4354 e15568)
private abbrev e15570 : Expr := (Expr.app e15569 e15540)
private abbrev e15561 : Expr := (Expr.app e15558 e15540)
private abbrev e15571 : Expr := (Expr.app e4392 e15567)
private abbrev e15572 : Expr := (Expr.app e4392 e15541)
private abbrev e15573 : Expr := (Expr.app e4397 e15541)
private abbrev e15574 : Expr := (Expr.app e4397 e15567)
private abbrev e15575 : Expr := (Expr.app e4406 e15567)
private abbrev e15576 : Expr := (Expr.app e4406 e15541)
private abbrev e15577 : Expr := (Expr.app e7715 e4522)
private abbrev e15578 : Expr := (Expr.app e15577 e4353)
private abbrev e15579 : Expr := (Expr.app e7727 e4522)
private abbrev e15580 : Expr := (Expr.app e15579 e4353)
private abbrev e15581 : Expr := (Expr.app e7762 e4522)
private abbrev e15582 : Expr := (Expr.app e7758 e4522)
private abbrev e15583 : Expr := (Expr.app e15582 e5)
private abbrev e15584 : Expr := (Expr.lam e1 e15583)
private abbrev e15585 : Expr := (Expr.app e15584 e4353)
private abbrev e15586 : Expr := (Expr.app e15582 e4353)
private abbrev e15587 : Expr := (Expr.app e7773 e4522)
private abbrev e15588 : Expr := (Expr.app e15587 e4353)
private abbrev e15589 : Expr := (Expr.app e7778 e4522)
private abbrev e15590 : Expr := (Expr.app e15589 e4353)
private abbrev e15591 : Expr := (Expr.app e15536 e4353)
private abbrev e15594 : Expr := (Expr.app e1305 e4522)
private abbrev e15595 : Expr := (Expr.lam e1 e15594)
private abbrev e15592 : Expr := (Expr.app e1308 e4522)
private abbrev e15596 : Expr := (Expr.app e15595 e4353)
private abbrev e15593 : Expr := (Expr.app e15592 e4353)
private abbrev e15597 : Expr := (Expr.app e1246 e4353)
private abbrev e15598 : Expr := (Expr.app e15597 e1304)
private abbrev e15599 : Expr := (Expr.app e15598 e4522)
private abbrev e15600 : Expr := (Expr.app e7803 e4353)
private abbrev e15601 : Expr := (Expr.app e15600 e1304)
private abbrev e15602 : Expr := (Expr.app e15601 e4522)
private abbrev e15603 : Expr := (Expr.app e7815 e4353)
private abbrev e15604 : Expr := (Expr.app e7810 e4353)
private abbrev e15605 : Expr := (Expr.app e15604 e5)
private abbrev e15606 : Expr := (Expr.proj 7 0 e15605)
private abbrev e15607 : Expr := (Expr.lam e7809 e15606)
private abbrev e15608 : Expr := (Expr.app e15607 e1304)
private abbrev e15609 : Expr := (Expr.app e15604 e1304)
private abbrev e15610 : Expr := (Expr.proj 7 0 e15609)
private abbrev e15611 : Expr := (Expr.app e15610 e4522)
private abbrev e15612 : Expr := (Expr.app e7856 e4353)
private abbrev e15613 : Expr := (Expr.app e15612 e1304)
private abbrev e15614 : Expr := (Expr.app e7883 e4353)
private abbrev e15615 : Expr := (Expr.app e7880 e4353)
private abbrev e15616 : Expr := (Expr.lam e7809 e15615)
private abbrev e15617 : Expr := (Expr.app e15616 e1304)
private abbrev e15618 : Expr := (Expr.app e7899 e4353)
private abbrev e15619 : Expr := (Expr.app e7922 e4352)
private abbrev e15620 : Expr := (Expr.app e7946 e4352)
private abbrev e15621 : Expr := (Expr.app e7898 e4352)
private abbrev e15622 : Expr := (Expr.app e7899 e4352)
private abbrev e15623 : Expr := (Expr.app e15621 e15622)
private abbrev e15624 : Expr := (Expr.app e1245 e4352)
private abbrev e15625 : Expr := (Expr.app e7826 e15624)
private abbrev e15626 : Expr := (Expr.app e1249 e4352)
private abbrev e15627 : Expr := (Expr.app e15625 e15626)
private abbrev e15628 : Expr := (Expr.app e1245 e4353)
private abbrev e15629 : Expr := (Expr.app e7833 e15628)
private abbrev e15630 : Expr := (Expr.app e15629 e15627)
private abbrev e15631 : Expr := (Expr.app e1304 e4353)
private abbrev e15632 : Expr := (Expr.app e15631 e5)
private abbrev e15633 : Expr := (Expr.app e15630 e15632)
private abbrev e15634 : Expr := (Expr.app e15633 e5)
private abbrev e15635 : Expr := (Expr.lam e15627 e15634)
private abbrev e15636 : Expr := (Expr.app e15635 e15622)
private abbrev e15637 : Expr := (Expr.app e15631 e15622)
private abbrev e15638 : Expr := (Expr.app e15630 e15637)
private abbrev e15639 : Expr := (Expr.app e15638 e15622)
private abbrev e15640 : Expr := (Expr.app e15637 e4522)
private abbrev e15641 : Expr := (Expr.app e1303 e4353)
private abbrev e15642 : Expr := (Expr.app e15641 e15622)
private abbrev e15643 : Expr := (Expr.app e15642 e4522)
private abbrev e15644 : Expr := (Expr.app e1249 e4353)
private abbrev e15645 : Expr := (Expr.app e1286 e4353)
private abbrev e15646 : Expr := (Expr.app e15645 e1290)
private abbrev e15647 : Expr := (Expr.app e15646 e1298)
private abbrev e15648 : Expr := (Expr.app e15647 e7)
private abbrev e15649 : Expr := (Expr.lam e1 e15648)
private abbrev e15650 : Expr := (Expr.lam e15644 e15649)
private abbrev e15651 : Expr := (Expr.app e15650 e15622)
private abbrev e15652 : Expr := (Expr.app e15647 e15622)
private abbrev e15653 : Expr := (Expr.lam e1 e15652)
private abbrev e15654 : Expr := (Expr.app e15653 e4522)
private abbrev e15655 : Expr := (Expr.app e1285 e4522)
private abbrev e15656 : Expr := (Expr.app e15655 e4353)
private abbrev e15657 : Expr := (Expr.app e15656 e1290)
private abbrev e15658 : Expr := (Expr.app e15657 e1298)
private abbrev e15659 : Expr := (Expr.app e15658 e15622)
private abbrev e15660 : Expr := (Expr.app e7998 e4522)
private abbrev e15661 : Expr := (Expr.app e15660 e4353)
private abbrev e15662 : Expr := (Expr.app e15661 e1290)
private abbrev e15663 : Expr := (Expr.app e15662 e1298)
private abbrev e15664 : Expr := (Expr.app e15663 e15622)
private abbrev e15665 : Expr := (Expr.app e8021 e4522)
private abbrev e15666 : Expr := (Expr.app e1284 e4522)
private abbrev e15667 : Expr := (Expr.app e15666 e5)
private abbrev e15668 : Expr := (Expr.lam e1 e15667)
private abbrev e15669 : Expr := (Expr.app e7988 e15668)
private abbrev e15670 : Expr := (Expr.app e15669 e8)
private abbrev e14345 : Expr := (Expr.app e7 e4522)
private abbrev e15671 : Expr := (Expr.app e15670 e14345)
private abbrev e15672 : Expr := (Expr.app e14345 e5)
private abbrev e15673 : Expr := (Expr.lam e1 e15672)
private abbrev e15674 : Expr := (Expr.app e15671 e15673)
private abbrev e15675 : Expr := (Expr.lam e8010 e15674)
private abbrev e15676 : Expr := (Expr.lam e8006 e15675)
private abbrev e15677 : Expr := (Expr.lam e1 e15676)
private abbrev e15678 : Expr := (Expr.app e15677 e4353)
private abbrev e15679 : Expr := (Expr.app e15669 e4353)
private abbrev e15680 : Expr := (Expr.app e15679 e14345)
private abbrev e15681 : Expr := (Expr.app e15680 e15673)
private abbrev e15682 : Expr := (Expr.lam e8010 e15681)
private abbrev e15683 : Expr := (Expr.lam e8006 e15682)
private abbrev e15684 : Expr := (Expr.app e15683 e1290)
private abbrev e15685 : Expr := (Expr.app e1290 e4522)
private abbrev e15686 : Expr := (Expr.app e15679 e15685)
private abbrev e15687 : Expr := (Expr.app e15686 e15673)
private abbrev e15688 : Expr := (Expr.lam e8010 e15687)
private abbrev e15689 : Expr := (Expr.app e15688 e1298)
private abbrev e15690 : Expr := (Expr.app e1298 e4522)
private abbrev e15691 : Expr := (Expr.app e15690 e5)
private abbrev e15692 : Expr := (Expr.lam e1 e15691)
private abbrev e15693 : Expr := (Expr.app e15686 e15692)
private abbrev e15694 : Expr := (Expr.app e15693 e15622)
private abbrev e15695 : Expr := (Expr.app e8059 e15668)
private abbrev e15696 : Expr := (Expr.app e15695 e4353)
private abbrev e15697 : Expr := (Expr.app e15696 e15685)
private abbrev e15698 : Expr := (Expr.app e15697 e15692)
private abbrev e15699 : Expr := (Expr.app e15698 e15622)
private abbrev e15700 : Expr := (Expr.app e15668 e612)
private abbrev e15701 : Expr := (Expr.app e15668 e76)
private abbrev e15702 : Expr := (Expr.pi e1 e15701)
private abbrev e15703 : Expr := (Expr.app e7825 e15668)
private abbrev e15704 : Expr := (Expr.app e15703 e7)
private abbrev e15705 : Expr := (Expr.app e15668 e5)
private abbrev e15706 : Expr := (Expr.lam e15705 e216)
private abbrev e15707 : Expr := (Expr.lam e1 e15706)
private abbrev e15708 : Expr := (Expr.app e15704 e15707)
private abbrev e15709 : Expr := (Expr.app e15708 e8)
private abbrev e15710 : Expr := (Expr.lam e15702 e15709)
private abbrev e15711 : Expr := (Expr.lam e15700 e15710)
private abbrev e15712 : Expr := (Expr.lam e1 e15711)
private abbrev e15713 : Expr := (Expr.app e15712 e4353)
private abbrev e15714 : Expr := (Expr.app e15708 e4353)
private abbrev e15715 : Expr := (Expr.lam e15702 e15714)
private abbrev e15716 : Expr := (Expr.lam e15700 e15715)
private abbrev e15717 : Expr := (Expr.app e15716 e15685)
private abbrev e15718 : Expr := (Expr.app e15703 e15685)
private abbrev e15719 : Expr := (Expr.app e15718 e15707)
private abbrev e15720 : Expr := (Expr.app e15719 e4353)
private abbrev e15721 : Expr := (Expr.lam e15702 e15720)
private abbrev e15722 : Expr := (Expr.app e15721 e15692)
private abbrev e15723 : Expr := (Expr.app e15692 e7)
private abbrev e15724 : Expr := (Expr.lam e15705 e15723)
private abbrev e15725 : Expr := (Expr.lam e1 e15724)
private abbrev e15726 : Expr := (Expr.app e15718 e15725)
private abbrev e15727 : Expr := (Expr.app e15726 e4353)
private abbrev e15728 : Expr := (Expr.app e7919 e15668)
private abbrev e15729 : Expr := (Expr.app e15728 e15685)
private abbrev e15730 : Expr := (Expr.app e15729 e15725)
private abbrev e15731 : Expr := (Expr.app e15730 e4352)
private abbrev e15732 : Expr := (Expr.app e15668 e33)
private abbrev e15733 : Expr := (Expr.pi e15705 e15732)
private abbrev e15734 : Expr := (Expr.pi e1 e15733)
private abbrev e15735 : Expr := (Expr.app e15703 e8)
private abbrev e15736 : Expr := (Expr.app e15735 e7)
private abbrev e15737 : Expr := (Expr.app e15736 e5)
private abbrev e15738 : Expr := (Expr.app e521 e15737)
private abbrev e15739 : Expr := (Expr.lam e1 e15738)
private abbrev e15740 : Expr := (Expr.lam e15734 e15739)
private abbrev e15741 : Expr := (Expr.lam e15700 e15740)
private abbrev e15742 : Expr := (Expr.app e15741 e15685)
private abbrev e15743 : Expr := (Expr.app e15718 e7)
private abbrev e15744 : Expr := (Expr.app e15743 e5)
private abbrev e15745 : Expr := (Expr.app e521 e15744)
private abbrev e15746 : Expr := (Expr.lam e1 e15745)
private abbrev e15747 : Expr := (Expr.lam e15734 e15746)
private abbrev e15748 : Expr := (Expr.app e15747 e15725)
private abbrev e15749 : Expr := (Expr.app e15725 e5)
private abbrev e15750 : Expr := (Expr.app e15726 e5)
private abbrev e15751 : Expr := (Expr.app e15749 e15750)
private abbrev e15752 : Expr := (Expr.lam e1 e15751)
private abbrev e15753 : Expr := (Expr.app e15752 e4352)
private abbrev e15754 : Expr := (Expr.app e15725 e4352)
private abbrev e15755 : Expr := (Expr.app e15726 e4352)
private abbrev e15756 : Expr := (Expr.app e15754 e15755)
private abbrev e15757 : Expr := (Expr.app e15668 e4352)
private abbrev e15758 : Expr := (Expr.app e15692 e4352)
private abbrev e15759 : Expr := (Expr.lam e15757 e15758)
private abbrev e15760 : Expr := (Expr.app e15759 e15755)
private abbrev e15761 : Expr := (Expr.app e15690 e4352)
private abbrev e8230 : Expr := (Expr.app e1293 e4522)
private abbrev e15762 : Expr := (Expr.app e32 e8230)
private abbrev e15763 : Expr := (Expr.lam e1292 e15762)
private abbrev e15764 : Expr := (Expr.lam e1 e15763)
private abbrev e15765 : Expr := (Expr.app e15764 e4352)
private abbrev e15766 : Expr := (Expr.lam e15644 e15762)
private abbrev e15767 : Expr := (Expr.app e15766 e15622)
private abbrev e15768 : Expr := (Expr.proj 7 0 e15622)
private abbrev e15769 : Expr := (Expr.app e15768 e4522)
private abbrev e15770 : Expr := (Expr.app e32 e15769)
private abbrev e15772 : Expr := (Expr.app e15595 e4352)
private abbrev e15771 : Expr := (Expr.app e15592 e4352)
private abbrev e15773 : Expr := (Expr.app e1246 e4352)
private abbrev e15774 : Expr := (Expr.app e15773 e1304)
private abbrev e15775 : Expr := (Expr.app e15774 e4522)
private abbrev e15776 : Expr := (Expr.app e7803 e4352)
private abbrev e15777 : Expr := (Expr.app e15776 e1304)
private abbrev e15778 : Expr := (Expr.app e15777 e4522)
private abbrev e15779 : Expr := (Expr.app e7815 e4352)
private abbrev e15780 : Expr := (Expr.app e7810 e4352)
private abbrev e15781 : Expr := (Expr.app e15780 e5)
private abbrev e15782 : Expr := (Expr.proj 7 0 e15781)
private abbrev e15783 : Expr := (Expr.lam e7809 e15782)
private abbrev e15784 : Expr := (Expr.app e15783 e1304)
private abbrev e15785 : Expr := (Expr.app e15780 e1304)
private abbrev e15786 : Expr := (Expr.proj 7 0 e15785)
private abbrev e15787 : Expr := (Expr.app e15786 e4522)
private abbrev e15788 : Expr := (Expr.app e7856 e4352)
private abbrev e15789 : Expr := (Expr.app e15788 e1304)
private abbrev e15790 : Expr := (Expr.app e7883 e4352)
private abbrev e15791 : Expr := (Expr.app e7880 e4352)
private abbrev e15792 : Expr := (Expr.lam e7809 e15791)
private abbrev e15793 : Expr := (Expr.app e15792 e1304)
private abbrev e15559 : Expr := (Expr.app e15558 e5)
private abbrev e15560 : Expr := (Expr.pi e4354 e15559)
private abbrev e15554 : Expr := (Expr.app e15553 e7)
private abbrev e15555 : Expr := (Expr.app e15554 e5)
private abbrev e15556 : Expr := (Expr.pi e4354 e15555)
private abbrev e15557 : Expr := (Expr.pi e1 e15556)
private abbrev e15461 : Expr := (Expr.app e15460 e2654)
private abbrev e15794 : Expr := (Expr.app e15491 e5)
private abbrev e15795 : Expr := (Expr.pi e4940 e15794)
private abbrev e15455 : Expr := (Expr.app e15454 e5)
private abbrev e15456 : Expr := (Expr.app e15455 e2647)
private abbrev e15457 : Expr := (Expr.app e15456 e2654)
private abbrev e15458 : Expr := (Expr.lam e4940 e15457)
private abbrev e15796 : Expr := (Expr.app e15484 e7)
private abbrev e15797 : Expr := (Expr.app e15796 e5)
private abbrev e15798 : Expr := (Expr.pi e4940 e15797)
private abbrev e15799 : Expr := (Expr.pi e1 e15798)
private abbrev e15448 : Expr := (Expr.app e15447 e7)
private abbrev e15449 : Expr := (Expr.app e15448 e5)
private abbrev e15450 : Expr := (Expr.app e15449 e2647)
private abbrev e15451 : Expr := (Expr.app e15450 e2654)
private abbrev e15452 : Expr := (Expr.lam e4940 e15451)
private abbrev e15453 : Expr := (Expr.lam e1 e15452)
private abbrev e15800 : Expr := (Expr.app e2635 e8)
private abbrev e15801 : Expr := (Expr.app e15800 e7)
private abbrev e15802 : Expr := (Expr.app e15801 e5)
private abbrev e15803 : Expr := (Expr.pi e333 e15802)
private abbrev e15804 : Expr := (Expr.pi e1 e15803)
private abbrev e15805 : Expr := (Expr.pi e1 e15804)
private abbrev e2637 : Expr := (Expr.app e2636 e8)
private abbrev e2638 : Expr := (Expr.app e2637 e7)
private abbrev e2639 : Expr := (Expr.app e2638 e5)
private abbrev e2648 : Expr := (Expr.app e2639 e2647)
private abbrev e2655 : Expr := (Expr.app e2648 e2654)
private abbrev e2656 : Expr := (Expr.lam e333 e2655)
private abbrev e2657 : Expr := (Expr.lam e1 e2656)
private abbrev e2658 : Expr := (Expr.lam e1 e2657)
private abbrev e15806 : Expr := (Expr.app e15463 e4522)
private abbrev e15807 : Expr := (Expr.app e15464 e4971)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 1100 0 e78 0
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c6 : G.1.constType 70 0 e29 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c35 : G.1.constType 990 0 e395 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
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
  c96 : G.1.constType 156 1 e1523 0
  c155 : G.1.constType 1101 0 e2602 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v6 : G.1.constValue 70 e37 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v52 : G.1.constValue 11 e644 0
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
  plain51 : G.1.natOpClass 1 = 0
  elim51 : G.1.eliminator 1 = false
  plain52 : G.1.natOpClass 11 = 0
  elim52 : G.1.eliminator 11 = false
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
  class6 : G.1.natOpClass 70 = 0
  class7 : G.1.natOpClass 65 = 0
  class8 : G.1.natOpClass 2 = 15
  class53 : G.1.natOpClass 3 = 0
  class79 : G.1.natOpClass 50 = 1
  class81 : G.1.natOpClass 13 = 0
  recKind53 : G.1.kind 3 = .recursorSlot
  recPrivate53 : G.1.slotPrivate 3 = false
  recData53 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  elimSucc : G.1.eliminator 2 = false
  notCtor30273 : G.1.kind 13 ≠ .ctorSlot
  notCtor30276 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h75 (s : Reads G) : Core.Check G.1 G.2 e4354 e9 :=
  baseFull (.check_app e75 e4353 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h129 (s : Reads G) : Core.Red G.1 G.2 e86 e4383 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e85 e82 e4383 rfl s.plain14 s.elim14 s.v14 s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h130 (s : Reads G) : Core.Red G.1 G.2 e87 e4384 :=
  baseFull (.red_app e86 e4383 e1 (h129 s) ⟨by decide, by decide⟩)

private theorem h131 (s : Reads G) : Core.Red G.1 G.2 e97 e4385 :=
  baseFull (.red_app e87 e4384 e96 (h130 s) ⟨by decide, by decide⟩)

private theorem h132 (s : Reads G) : Core.Red G.1 G.2 e4372 e4386 :=
  baseFull (.red_app e97 e4385 e4371 (h131 s) ⟨by decide, by decide⟩)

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

private theorem h157 (s : Reads G) : Core.Red G.1 G.2 e4384 e4399 :=
  baseFull (.red_beta e0 e4382 e1 e4399 (by exact plugCorrect [e1] rfl e4382 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h158 (s : Reads G) : Core.Red G.1 G.2 e4385 e4400 :=
  baseFull (.red_app e4384 e4399 e96 (h157 s) ⟨by decide, by decide⟩)

private theorem h162 (s : Reads G) : Core.Red G.1 G.2 e4400 e4401 :=
  baseFull (.red_beta e89 e83 e96 e4401 (by exact plugCorrect [e96] rfl e83 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h163 (s : Reads G) : Core.Red G.1 G.2 e4385 e4401 :=
  baseFull (.red_trans e4385 e4400 e4401 (h158 s) (h162 s) ⟨by decide, by decide⟩)

private theorem h164 (s : Reads G) : Core.Red G.1 G.2 e4386 e4402 :=
  baseFull (.red_app e4385 e4401 e4371 (h163 s) ⟨by decide, by decide⟩)

private theorem h167 (s : Reads G) : Core.Red G.1 G.2 e96 e95 :=
  baseFull (.red_delta 75 0 0 [] e95 e89 e95 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h173 (s : Reads G) : Core.Red G.1 G.2 e4401 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e96 e95 e30 (.inr (h167 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h174 (s : Reads G) : Core.Red G.1 G.2 e4402 e4404 :=
  baseFull (.red_app e4401 e30 e4371 (h173 s) ⟨by decide, by decide⟩)

private theorem h177 (s : Reads G) : Core.Red G.1 G.2 e40 e39 :=
  baseFull (.red_delta 80 0 0 [] e39 e20 e39 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h183 (s : Reads G) : Core.Red G.1 G.2 e4396 e38 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e40 e39 e38 (.inr (h177 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e38],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e38],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h184 (s : Reads G) : Core.Red G.1 G.2 e4397 e4406 :=
  baseFull (.red_app e4396 e38 e74 (h183 s) ⟨by decide, by decide⟩)

private theorem h187 (s : Reads G) : Core.Red G.1 G.2 e38 e37 :=
  baseFull (.red_delta 70 0 0 [] e37 e29 e37 rfl s.plain6 s.elim6 s.v6 s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h188 (s : Reads G) : Core.Red G.1 G.2 e4406 e4408 :=
  baseFull (.red_app e38 e37 e74 (h187 s) ⟨by decide, by decide⟩)

private theorem h196 (s : Reads G) : Core.Red G.1 G.2 e4408 e4411 :=
  baseFull (.red_beta e1 e36 e74 e4411 (by exact plugCorrect [e74] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1953 (s : Reads G) : Core.Check G.1 G.2 e4971 e4940 :=
  baseFull (.check_fvar 2 e4940 ⟨by decide, by decide⟩)

private theorem h2731 (s : Reads G) : Core.Check G.1 G.2 e396 e395 :=
  baseFull (.check_const 990 0 0 [] e395 e395 rfl s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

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

private theorem h9881 (s : Reads G) : Core.Red G.1 G.2 e7803 e7815 :=
  baseFull (.red_beta e2359 e7801 e1245 e7815 (by exact plugCorrect [e1245] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9945 (s : Reads G) : Core.Red G.1 G.2 e7795 e7855 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e1235 e1193 e7855 rfl s.plain81 s.elim81 s.v81 s.c81 (by lv) ⟨by decide, by decide⟩)

private theorem h9946 (s : Reads G) : Core.Red G.1 G.2 e7810 e7856 :=
  baseFull (.red_app e7795 e7855 e1245 (h9945 s) ⟨by decide, by decide⟩)

private theorem h9996 (s : Reads G) : Core.Red G.1 G.2 e7856 e7883 :=
  baseFull (.red_beta e2359 e7854 e1245 e7883 (by exact plugCorrect [e1245] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h10209 (s : Reads G) : Core.Red G.1 G.2 e1304 e1303 :=
  baseFull (.red_delta 49 0 0 [] e1303 e1252 e1303 rfl s.plain84 s.elim84 s.v84 s.c84 (by lv) ⟨by decide, by decide⟩)

private theorem h10267 (s : Reads G) : Core.Red G.1 G.2 e1281 e7997 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e1280 e1263 e7997 rfl s.plain85 s.elim85 s.v85 s.c85 (by lv) ⟨by decide, by decide⟩)

private theorem h10268 (s : Reads G) : Core.Red G.1 G.2 e1285 e7998 :=
  baseFull (.red_app e1281 e7997 e1284 (h10267 s) ⟨by decide, by decide⟩)

private theorem h10310 (s : Reads G) : Core.Red G.1 G.2 e7998 e8021 :=
  baseFull (.red_beta e7987 e7996 e1284 e8021 (by exact plugCorrect [e1284] rfl e7996 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e7988 e8059 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e644 e625 e8059 rfl s.plain52 s.elim52 s.v52 s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h16691 (s : Reads G) : Core.Infer G.1 G.2 e4352 e1 :=
  baseFull (.infer_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h23427 (s : Reads G) : Core.Check G.1 G.2 e2305 e78 :=
  baseFull (.check_const 1100 0 0 [] e78 e78 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h28529 (s : Reads G) : Core.Check G.1 G.2 e2532 e9 :=
  baseFull (.check_app e75 e612 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29512 (s : Reads G) : Core.Check G.1 G.2 e15443 e31 :=
  baseFull (.check_app e1313 e4522 e1179 e1 e31 e1 e31 (h9625 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29513 (s : Reads G) : Core.Check G.1 G.2 e15444 e1 :=
  baseFull (.check_app e15443 e4352 e31 e1 e1 e1 e1 (h29512 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29515 (s : Reads G) : Core.Check G.1 G.2 e15445 e9 :=
  baseFull (.check_app e75 e15444 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h29513 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15444] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29516 (s : Reads G) : Core.Check G.1 G.2 e15446 e9 :=
  baseFull (.check_pi e4940 e15445 e15445 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15445 0 (by decide)) (h1900 s) (.inl rfl) (h29515 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29517 (s : Reads G) : Core.Check G.1 G.2 e15442 e9 :=
  baseFull (.check_pi e1 e15441 e15446 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15441 0 (by decide)) (h1 s) (.inl rfl) (h29516 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29518 (s : Reads G) : Core.Check G.1 G.2 e2631 e9 :=
  baseFull (.check_pi e1 e2630 e15442 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2630 0 (by decide)) (h1 s) (.inl rfl) (h29517 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29544 (s : Reads G) : Core.Check G.1 G.2 e2632 e2602 :=
  baseFull (.check_const 1101 0 0 [] e2602 e2602 rfl s.c155 (by lv) ⟨by decide, by decide⟩)

private theorem h29549 (s : Reads G) : Core.Check G.1 G.2 e15464 e14492 :=
  baseFull (.check_lam e4940 e15445 e15445 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15445 0 (by decide)) (h1900 s) (.inl rfl) (h29515 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29551 (s : Reads G) : Core.Check G.1 G.2 e15463 e14493 :=
  baseFull (.check_lam e1 e15462 e15464 e14492 e14492 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15462 0 (by decide)) (h1 s) (.inl rfl) (h29549 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29552 (s : Reads G) : Core.Check G.1 G.2 e2635 e2588 :=
  baseFull (.check_lam e1 e2634 e15463 e14493 e2382 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2634 0 (by decide)) (h1 s) (.inl rfl) (h29551 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29592 (s : Reads G) : Core.Check G.1 G.2 e2636 e15483 :=
  baseFull (.check_app e2632 e2635 e2602 e2588 e2601 e2588 e15483 (h29544 s) (.inl rfl) (h29552 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2635] rfl e2601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29603 (s : Reads G) : Core.Check G.1 G.2 e15447 e15490 :=
  baseFull (.check_app e2636 e4352 e15483 e1 e15482 e1 e15490 (h29592 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e15482 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29612 (s : Reads G) : Core.Check G.1 G.2 e15454 e15495 :=
  baseFull (.check_app e15447 e4522 e15490 e1 e15489 e1 e15495 (h29603 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e15489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29620 (s : Reads G) : Core.Check G.1 G.2 e15459 e15498 :=
  baseFull (.check_app e15454 e4971 e15495 e4940 e15494 e4940 e15498 (h29612 s) (.inl rfl) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e15494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29639 (s : Reads G) : Core.Check G.1 G.2 e1578 e15507 :=
  baseFull (.check_const 156 1 0 [Level.zero] e1523 e15507 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h29640 (s : Reads G) : Core.Check G.1 G.2 e15499 e1 :=
  baseFull (.check_app e7414 e612 e31 e1 e1 e1 e1 (h9627 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29642 (s : Reads G) : Core.Check G.1 G.2 e15500 e9 :=
  baseFull (.check_app e75 e15499 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h29640 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15499] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29647 (s : Reads G) : Core.Check G.1 G.2 e15501 e15508 :=
  baseFull (.check_app e1578 e15500 e15507 e9 e1522 e9 e15508 (h29639 s) (.inl rfl) (h29642 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15500] rfl e1522 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29656 (s : Reads G) : Core.Check G.1 G.2 e2643 e15510 :=
  baseFull (.check_app e396 e74 e395 e1 e394 e1 e15510 (h2731 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29657 (s : Reads G) : Core.Check G.1 G.2 e15504 e2532 :=
  baseFull (.check_fvar 1 e2532 ⟨by decide, by decide⟩)

private theorem h29658 (s : Reads G) : Core.Red G.1 G.2 e2532 e15511 :=
  baseFull (.red_app e75 e4392 e612 (h140 s) ⟨by decide, by decide⟩)

private theorem h29659 (s : Reads G) : Core.Red G.1 G.2 e15509 e15512 :=
  baseFull (.red_app e4372 e4386 e74 (h132 s) ⟨by decide, by decide⟩)

private theorem h29660 (s : Reads G) : Core.Red G.1 G.2 e15512 e15513 :=
  baseFull (.red_app e4386 e4402 e74 (h164 s) ⟨by decide, by decide⟩)

private theorem h29661 (s : Reads G) : Core.Red G.1 G.2 e15511 e15514 :=
  baseFull (.red_app e4392 e4397 e612 (h151 s) ⟨by decide, by decide⟩)

private theorem h29662 (s : Reads G) : Core.Red G.1 G.2 e15514 e15515 :=
  baseFull (.red_app e4397 e4406 e612 (h184 s) ⟨by decide, by decide⟩)

private theorem h29663 (s : Reads G) : Core.Red G.1 G.2 e15513 e15516 :=
  baseFull (.red_app e4402 e4404 e74 (h174 s) ⟨by decide, by decide⟩)

private theorem h29664 (s : Reads G) : Core.Red G.1 G.2 e15515 e15517 :=
  baseFull (.red_app e4406 e4408 e612 (h188 s) ⟨by decide, by decide⟩)

private theorem h29665 (s : Reads G) : Core.Red G.1 G.2 e15517 e15518 :=
  baseFull (.red_app e4408 e4411 e612 (h196 s) ⟨by decide, by decide⟩)

private theorem h29668 (s : Reads G) : Core.Red G.1 G.2 e15518 e15519 :=
  baseFull (.red_beta e1 e4410 e612 e15519 (by exact plugCorrect [e612] rfl e4410 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29669 (s : Reads G) : Core.Red G.1 G.2 e15517 e15519 :=
  baseFull (.red_trans e15517 e15518 e15519 (h29665 s) (h29668 s) ⟨by decide, by decide⟩)

private theorem h29674 (s : Reads G) : Core.DefEq G.1 G.2 e15519 e15516 true :=
  baseFull (.defeq_app e4404 e612 e4404 e74 true true (fun h => (h rfl).elim) (fun _ => h8600 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4371,e612]) s.elim7 s.plain7) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4371,e74]) s.elim7 s.plain7) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29675 (s : Reads G) : Core.DefEq G.1 G.2 e15517 e15516 true :=
  baseFull (.defeq_red e15517 e15519 e15516 true true true (h29669 s) (fun _ => h29674 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29676 (s : Reads G) : Core.DefEq G.1 G.2 e15515 e15516 true :=
  baseFull (.defeq_red e15515 e15517 e15516 true true true (h29664 s) (fun _ => h29675 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29677 (s : Reads G) : Core.DefEq G.1 G.2 e15516 e15515 true :=
  baseFull (.defeq_symm e15516 e15515 true true (h29676 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29678 (s : Reads G) : Core.DefEq G.1 G.2 e15513 e15515 true :=
  baseFull (.defeq_red e15513 e15516 e15515 true true true (h29663 s) (fun _ => h29677 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29679 (s : Reads G) : Core.DefEq G.1 G.2 e15515 e15513 true :=
  baseFull (.defeq_symm e15515 e15513 true true (h29678 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29680 (s : Reads G) : Core.DefEq G.1 G.2 e15514 e15513 true :=
  baseFull (.defeq_red e15514 e15515 e15513 true true true (h29662 s) (fun _ => h29679 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29681 (s : Reads G) : Core.DefEq G.1 G.2 e15511 e15513 true :=
  baseFull (.defeq_red e15511 e15514 e15513 true true true (h29661 s) (fun _ => h29680 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29682 (s : Reads G) : Core.DefEq G.1 G.2 e15513 e15511 true :=
  baseFull (.defeq_symm e15513 e15511 true true (h29681 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29683 (s : Reads G) : Core.DefEq G.1 G.2 e15512 e15511 true :=
  baseFull (.defeq_red e15512 e15513 e15511 true true true (h29660 s) (fun _ => h29682 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29684 (s : Reads G) : Core.DefEq G.1 G.2 e15509 e15511 true :=
  baseFull (.defeq_red e15509 e15512 e15511 true true true (h29659 s) (fun _ => h29683 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29685 (s : Reads G) : Core.DefEq G.1 G.2 e15511 e15509 true :=
  baseFull (.defeq_symm e15511 e15509 true true (h29684 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29686 (s : Reads G) : Core.DefEq G.1 G.2 e2532 e15509 true :=
  baseFull (.defeq_red e2532 e15511 e15509 true true true (h29658 s) (fun _ => h29685 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29688 (s : Reads G) : Core.Check G.1 G.2 e15505 e190 :=
  baseFull (.check_app e2643 e15504 e15510 e15509 e190 e2532 e190 (h29656 s) (.inl rfl) (h29657 s) (fun _ => h29686 s) (by exact plugCorrect [e15504] rfl e190 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29690 (s : Reads G) : Core.Check G.1 G.2 e15506 e15500 :=
  baseFull (.check_app e15501 e15505 e15508 e190 e15500 e190 e15500 (h29647 s) (.inl rfl) (h29688 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15505] rfl e15500 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29692 (s : Reads G) : Core.Check G.1 G.2 e15503 e15520 :=
  baseFull (.check_lam e2532 e15502 e15506 e15500 e15500 e9 1 Level.zero (by decide) (by exact plugCorrect [e15504] rfl e15502 0 (by decide)) (h28529 s) (.inl rfl) (h29690 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29700 (s : Reads G) : Core.Check G.1 G.2 e2647 e15522 :=
  baseFull (.check_lam e1 e2646 e15503 e15520 e15521 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2646 0 (by decide)) (h1 s) (.inl rfl) (h29692 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29715 (s : Reads G) : Core.Red G.1 G.2 e15465 e15528 :=
  baseFull (.red_beta e1 e2634 e612 e15528 (by exact plugCorrect [e612] rfl e2634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29716 (s : Reads G) : Core.Red G.1 G.2 e15523 e15529 :=
  baseFull (.red_app e15465 e15528 e4352 (h29715 s) ⟨by decide, by decide⟩)

private theorem h29718 (s : Reads G) : Core.Red G.1 G.2 e15529 e15530 :=
  baseFull (.red_beta e1 e15527 e4352 e15530 (by exact plugCorrect [e4352] rfl e15527 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29719 (s : Reads G) : Core.Red G.1 G.2 e15523 e15530 :=
  baseFull (.red_trans e15523 e15529 e15530 (h29716 s) (h29718 s) ⟨by decide, by decide⟩)

private theorem h29720 (s : Reads G) : Core.Red G.1 G.2 e15526 e15531 :=
  baseFull (.red_app e15523 e15530 e15504 (h29719 s) ⟨by decide, by decide⟩)

private theorem h29721 (s : Reads G) : Core.Red G.1 G.2 e15531 e15500 :=
  baseFull (.red_beta e2532 e15500 e15504 e15500 (by exact plugCorrect [e15504] rfl e15500 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29722 (s : Reads G) : Core.Red G.1 G.2 e15526 e15500 :=
  baseFull (.red_trans e15526 e15531 e15500 (h29720 s) (h29721 s) ⟨by decide, by decide⟩)

private theorem h29726 (s : Reads G) : Core.DefEq G.1 G.2 e15526 e15500 true :=
  baseFull (.defeq_red e15526 e15500 e15500 true true false (h29722 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e74,e15499]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29727 (s : Reads G) : Core.DefEq G.1 G.2 e15500 e15526 true :=
  baseFull (.defeq_symm e15500 e15526 true true (h29726 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h29728 (s : Reads G) : Core.DefEq G.1 G.2 e15520 e15525 true :=
  baseFull (.defeq_pi e2532 e2532 e15500 e15524 e15500 e15526 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15504] rfl e15500 0 (by decide)) (by exact plugCorrect [e15504] rfl e15524 0 (by decide)) (fun _ => h29727 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29729 (s : Reads G) : Core.DefEq G.1 G.2 e15522 e15469 true :=
  baseFull (.defeq_pi e1 e1 e15521 e15468 e15520 e15525 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e15521 0 (by decide)) (by exact plugCorrect [e4352] rfl e15468 0 (by decide)) (fun _ => h29728 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h29731 (s : Reads G) : Core.Check G.1 G.2 e15460 e15497 :=
  baseFull (.check_app e15459 e2647 e15498 e15469 e15497 e15522 e15497 (h29620 s) (.inl rfl) (h29700 s) (fun _ => h29729 s) (by exact plugCorrect [e2647] rfl e15497 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29746 (s : Reads G) : Core.Check G.1 G.2 e1309 e1179 :=
  baseFull (.check_const 50 0 0 [] e1179 e1179 rfl s.c79 (by lv) ⟨by decide, by decide⟩)

private theorem h29747 (s : Reads G) : Core.Check G.1 G.2 e15536 e31 :=
  baseFull (.check_app e1309 e4522 e1179 e1 e31 e1 e31 (h29746 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29748 (s : Reads G) : Core.Check G.1 G.2 e15537 e1 :=
  baseFull (.check_app e15536 e4352 e31 e1 e1 e1 e1 (h29747 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29755 (s : Reads G) : Core.Check G.1 G.2 e15538 e15542 :=
  baseFull (.check_app e2305 e15537 e78 e1 e77 e1 e15542 (h23427 s) (.inl rfl) (h29748 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15537] rfl e77 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29757 (s : Reads G) : Core.Check G.1 G.2 e15539 e15543 :=
  baseFull (.check_lam e4354 e15538 e15538 e15542 e15542 e9 2 Level.zero (by decide) (by exact plugCorrect [e15540] rfl e15538 0 (by decide)) (h75 s) (.inl rfl) (h29755 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29765 (s : Reads G) : Core.Check G.1 G.2 e15535 e15547 :=
  baseFull (.check_lam e1 e15534 e15539 e15543 e15546 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15534 0 (by decide)) (h1 s) (.inl rfl) (h29757 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29772 (s : Reads G) : Core.Check G.1 G.2 e2654 e15552 :=
  baseFull (.check_lam e1 e2653 e15535 e15547 e15551 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2653 0 (by decide)) (h1 s) (.inl rfl) (h29765 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h29803 (s : Reads G) : Core.Red G.1 G.2 e15553 e15565 :=
  baseFull (.red_beta e1 e2634 e4353 e15565 (by exact plugCorrect [e4353] rfl e2634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29804 (s : Reads G) : Core.Red G.1 G.2 e15558 e15566 :=
  baseFull (.red_app e15553 e15565 e4522 (h29803 s) ⟨by decide, by decide⟩)

private theorem h29808 (s : Reads G) : Core.Red G.1 G.2 e15566 e15569 :=
  baseFull (.red_beta e1 e15564 e4522 e15569 (by exact plugCorrect [e4522] rfl e15564 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29809 (s : Reads G) : Core.Red G.1 G.2 e15558 e15569 :=
  baseFull (.red_trans e15558 e15566 e15569 (h29804 s) (h29808 s) ⟨by decide, by decide⟩)

private theorem h29810 (s : Reads G) : Core.Red G.1 G.2 e15561 e15570 :=
  baseFull (.red_app e15558 e15569 e15540 (h29809 s) ⟨by decide, by decide⟩)

private theorem h29812 (s : Reads G) : Core.Red G.1 G.2 e15570 e15568 :=
  baseFull (.red_beta e4354 e15568 e15540 e15568 (by exact plugCorrect [e15540] rfl e15568 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29813 (s : Reads G) : Core.Red G.1 G.2 e15561 e15568 :=
  baseFull (.red_trans e15561 e15570 e15568 (h29810 s) (h29812 s) ⟨by decide, by decide⟩)

private theorem h29814 (s : Reads G) : Core.Red G.1 G.2 e15568 e15571 :=
  baseFull (.red_app e75 e4392 e15567 (h140 s) ⟨by decide, by decide⟩)

private theorem h29815 (s : Reads G) : Core.Red G.1 G.2 e15542 e15572 :=
  baseFull (.red_app e75 e4392 e15541 (h140 s) ⟨by decide, by decide⟩)

private theorem h29816 (s : Reads G) : Core.Red G.1 G.2 e15572 e15573 :=
  baseFull (.red_app e4392 e4397 e15541 (h151 s) ⟨by decide, by decide⟩)

private theorem h29817 (s : Reads G) : Core.Red G.1 G.2 e15571 e15574 :=
  baseFull (.red_app e4392 e4397 e15567 (h151 s) ⟨by decide, by decide⟩)

private theorem h29818 (s : Reads G) : Core.Red G.1 G.2 e15574 e15575 :=
  baseFull (.red_app e4397 e4406 e15567 (h184 s) ⟨by decide, by decide⟩)

private theorem h29819 (s : Reads G) : Core.Red G.1 G.2 e15573 e15576 :=
  baseFull (.red_app e4397 e4406 e15541 (h184 s) ⟨by decide, by decide⟩)

private theorem h29820 (s : Reads G) : Core.Red G.1 G.2 e15443 e15577 :=
  baseFull (.red_app e1313 e7715 e4522 (h9689 s) ⟨by decide, by decide⟩)

private theorem h29821 (s : Reads G) : Core.Red G.1 G.2 e15567 e15578 :=
  baseFull (.red_app e15443 e15577 e4353 (h29820 s) ⟨by decide, by decide⟩)

private theorem h29822 (s : Reads G) : Core.Red G.1 G.2 e15577 e15579 :=
  baseFull (.red_app e7715 e7727 e4522 (h9713 s) ⟨by decide, by decide⟩)

private theorem h29823 (s : Reads G) : Core.Red G.1 G.2 e15578 e15580 :=
  baseFull (.red_app e15577 e15579 e4353 (h29822 s) ⟨by decide, by decide⟩)

private theorem h29824 (s : Reads G) : Core.Red G.1 G.2 e15579 e15581 :=
  baseFull (.red_app e7727 e7762 e4522 (h9776 s) ⟨by decide, by decide⟩)

private theorem h29829 (s : Reads G) : Core.Red G.1 G.2 e15581 e15584 :=
  baseFull (.red_beta e1 e7761 e4522 e15584 (by exact plugCorrect [e4522] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29830 (s : Reads G) : Core.Red G.1 G.2 e15579 e15584 :=
  baseFull (.red_trans e15579 e15581 e15584 (h29824 s) (h29829 s) ⟨by decide, by decide⟩)

private theorem h29831 (s : Reads G) : Core.Red G.1 G.2 e15580 e15585 :=
  baseFull (.red_app e15579 e15584 e4353 (h29830 s) ⟨by decide, by decide⟩)

private theorem h29834 (s : Reads G) : Core.Red G.1 G.2 e15585 e15586 :=
  baseFull (.red_beta e1 e15583 e4353 e15586 (by exact plugCorrect [e4353] rfl e15583 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29835 (s : Reads G) : Core.Red G.1 G.2 e15580 e15586 :=
  baseFull (.red_trans e15580 e15585 e15586 (h29831 s) (h29834 s) ⟨by decide, by decide⟩)

private theorem h29836 (s : Reads G) : Core.Red G.1 G.2 e15582 e15587 :=
  baseFull (.red_app e7758 e7773 e4522 (h9796 s) ⟨by decide, by decide⟩)

private theorem h29837 (s : Reads G) : Core.Red G.1 G.2 e15586 e15588 :=
  baseFull (.red_app e15582 e15587 e4353 (h29836 s) ⟨by decide, by decide⟩)

private theorem h29838 (s : Reads G) : Core.Red G.1 G.2 e15587 e15589 :=
  baseFull (.red_app e7773 e7778 e4522 (h9806 s) ⟨by decide, by decide⟩)

private theorem h29839 (s : Reads G) : Core.Red G.1 G.2 e15588 e15590 :=
  baseFull (.red_app e15587 e15589 e4353 (h29838 s) ⟨by decide, by decide⟩)

private theorem h29840 (s : Reads G) : Core.Red G.1 G.2 e15589 e15536 :=
  baseFull (.red_app e7778 e1309 e4522 (h9816 s) ⟨by decide, by decide⟩)

private theorem h29841 (s : Reads G) : Core.Red G.1 G.2 e15590 e15591 :=
  baseFull (.red_app e15589 e15536 e4353 (h29840 s) ⟨by decide, by decide⟩)

private theorem h29849 (s : Reads G) : Core.Red G.1 G.2 e15592 e15595 :=
  baseFull (.red_beta e1 e1307 e4522 e15595 (by exact plugCorrect [e4522] rfl e1307 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29850 (s : Reads G) : Core.Red G.1 G.2 e15593 e15596 :=
  baseFull (.red_app e15592 e15595 e4353 (h29849 s) ⟨by decide, by decide⟩)

private theorem h29857 (s : Reads G) : Core.Red G.1 G.2 e15596 e15599 :=
  baseFull (.red_beta e1 e15594 e4353 e15599 (by exact plugCorrect [e4353] rfl e15594 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29858 (s : Reads G) : Core.Red G.1 G.2 e15593 e15599 :=
  baseFull (.red_trans e15593 e15596 e15599 (h29850 s) (h29857 s) ⟨by decide, by decide⟩)

private theorem h29859 (s : Reads G) : Core.Red G.1 G.2 e15597 e15600 :=
  baseFull (.red_app e1246 e7803 e4353 (h9856 s) ⟨by decide, by decide⟩)

private theorem h29860 (s : Reads G) : Core.Red G.1 G.2 e15598 e15601 :=
  baseFull (.red_app e15597 e15600 e1304 (h29859 s) ⟨by decide, by decide⟩)

private theorem h29861 (s : Reads G) : Core.Red G.1 G.2 e15599 e15602 :=
  baseFull (.red_app e15598 e15601 e4522 (h29860 s) ⟨by decide, by decide⟩)

private theorem h29862 (s : Reads G) : Core.Red G.1 G.2 e15600 e15603 :=
  baseFull (.red_app e7803 e7815 e4353 (h9881 s) ⟨by decide, by decide⟩)

private theorem h29869 (s : Reads G) : Core.Red G.1 G.2 e15603 e15607 :=
  baseFull (.red_beta e1 e7814 e4353 e15607 (by exact plugCorrect [e4353] rfl e7814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29870 (s : Reads G) : Core.Red G.1 G.2 e15600 e15607 :=
  baseFull (.red_trans e15600 e15603 e15607 (h29862 s) (h29869 s) ⟨by decide, by decide⟩)

private theorem h29871 (s : Reads G) : Core.Red G.1 G.2 e15601 e15608 :=
  baseFull (.red_app e15600 e15607 e1304 (h29870 s) ⟨by decide, by decide⟩)

private theorem h29875 (s : Reads G) : Core.Red G.1 G.2 e15608 e15610 :=
  baseFull (.red_beta e7809 e15606 e1304 e15610 (by exact plugCorrect [e1304] rfl e15606 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29876 (s : Reads G) : Core.Red G.1 G.2 e15601 e15610 :=
  baseFull (.red_trans e15601 e15608 e15610 (h29871 s) (h29875 s) ⟨by decide, by decide⟩)

private theorem h29877 (s : Reads G) : Core.Red G.1 G.2 e15602 e15611 :=
  baseFull (.red_app e15601 e15610 e4522 (h29876 s) ⟨by decide, by decide⟩)

private theorem h29878 (s : Reads G) : Core.Red G.1 G.2 e15604 e15612 :=
  baseFull (.red_app e7810 e7856 e4353 (h9946 s) ⟨by decide, by decide⟩)

private theorem h29879 (s : Reads G) : Core.Red G.1 G.2 e15609 e15613 :=
  baseFull (.red_app e15604 e15612 e1304 (h29878 s) ⟨by decide, by decide⟩)

private theorem h29880 (s : Reads G) : Core.Red G.1 G.2 e15612 e15614 :=
  baseFull (.red_app e7856 e7883 e4353 (h9996 s) ⟨by decide, by decide⟩)

private theorem h29884 (s : Reads G) : Core.Red G.1 G.2 e15614 e15616 :=
  baseFull (.red_beta e1 e7882 e4353 e15616 (by exact plugCorrect [e4353] rfl e7882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29885 (s : Reads G) : Core.Red G.1 G.2 e15612 e15616 :=
  baseFull (.red_trans e15612 e15614 e15616 (h29880 s) (h29884 s) ⟨by decide, by decide⟩)

private theorem h29886 (s : Reads G) : Core.Red G.1 G.2 e15613 e15617 :=
  baseFull (.red_app e15612 e15616 e1304 (h29885 s) ⟨by decide, by decide⟩)

private theorem h29889 (s : Reads G) : Core.Red G.1 G.2 e15617 e15618 :=
  baseFull (.red_beta e7809 e15615 e1304 e15618 (by exact plugCorrect [e1304] rfl e15615 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29894 (s : Reads G) : Core.Red G.1 G.2 e15618 e15619 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e7862) (z := e7891) (s := e7898) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h29895 (s : Reads G) : Core.Red G.1 G.2 e15619 e15620 :=
  baseFull (.red_app e7922 e7946 e4352 (h10146 s) ⟨by decide, by decide⟩)

private theorem h29901 (s : Reads G) : Core.Red G.1 G.2 e15620 e15623 :=
  baseFull (.red_beta e1 e7945 e4352 e15623 (by exact plugCorrect [e4352] rfl e7945 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29923 (s : Reads G) : Core.Red G.1 G.2 e15621 e15635 :=
  baseFull (.red_beta e1 e7897 e4352 e15635 (by exact plugCorrect [e4352] rfl e7897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29924 (s : Reads G) : Core.Red G.1 G.2 e15623 e15636 :=
  baseFull (.red_app e15621 e15635 e15622 (h29923 s) ⟨by decide, by decide⟩)

private theorem h29932 (s : Reads G) : Core.Red G.1 G.2 e15636 e15639 :=
  baseFull (.red_beta e15627 e15634 e15622 e15639 (by exact plugCorrect [e15622] rfl e15634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29933 (s : Reads G) : Core.Red G.1 G.2 e15623 e15639 :=
  baseFull (.red_trans e15623 e15636 e15639 (h29924 s) (h29932 s) ⟨by decide, by decide⟩)

private theorem h29934 (s : Reads G) : Core.Red G.1 G.2 e15620 e15639 :=
  baseFull (.red_trans e15620 e15623 e15639 (h29901 s) (h29933 s) ⟨by decide, by decide⟩)

private theorem h29935 (s : Reads G) : Core.Red G.1 G.2 e15619 e15639 :=
  baseFull (.red_trans e15619 e15620 e15639 (h29895 s) (h29934 s) ⟨by decide, by decide⟩)

private theorem h29936 (s : Reads G) : Core.Red G.1 G.2 e15618 e15639 :=
  baseFull (.red_trans e15618 e15619 e15639 (h29894 s) (h29935 s) ⟨by decide, by decide⟩)

private theorem h29937 (s : Reads G) : Core.Red G.1 G.2 e15617 e15639 :=
  baseFull (.red_trans e15617 e15618 e15639 (h29889 s) (h29936 s) ⟨by decide, by decide⟩)

private theorem h29938 (s : Reads G) : Core.Red G.1 G.2 e15613 e15639 :=
  baseFull (.red_trans e15613 e15617 e15639 (h29886 s) (h29937 s) ⟨by decide, by decide⟩)

private theorem h29939 (s : Reads G) : Core.Red G.1 G.2 e15609 e15639 :=
  baseFull (.red_trans e15609 e15613 e15639 (h29879 s) (h29938 s) ⟨by decide, by decide⟩)

private theorem h29946 (s : Reads G) : Core.Red G.1 G.2 e15610 e15637 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e15609 e15639 e15637 (.inr (h29939 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e15628,e15627,e15637,e15622],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e15628,e15627,e15637,e15622],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h29947 (s : Reads G) : Core.Red G.1 G.2 e15611 e15640 :=
  baseFull (.red_app e15610 e15637 e4522 (h29946 s) ⟨by decide, by decide⟩)

private theorem h29948 (s : Reads G) : Core.Red G.1 G.2 e15631 e15641 :=
  baseFull (.red_app e1304 e1303 e4353 (h10209 s) ⟨by decide, by decide⟩)

private theorem h29949 (s : Reads G) : Core.Red G.1 G.2 e15637 e15642 :=
  baseFull (.red_app e15631 e15641 e15622 (h29948 s) ⟨by decide, by decide⟩)

private theorem h29950 (s : Reads G) : Core.Red G.1 G.2 e15640 e15643 :=
  baseFull (.red_app e15637 e15642 e4522 (h29949 s) ⟨by decide, by decide⟩)

private theorem h29962 (s : Reads G) : Core.Red G.1 G.2 e15641 e15650 :=
  baseFull (.red_beta e1 e1302 e4353 e15650 (by exact plugCorrect [e4353] rfl e1302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29963 (s : Reads G) : Core.Red G.1 G.2 e15642 e15651 :=
  baseFull (.red_app e15641 e15650 e15622 (h29962 s) ⟨by decide, by decide⟩)

private theorem h29969 (s : Reads G) : Core.Red G.1 G.2 e15651 e15653 :=
  baseFull (.red_beta e15644 e15649 e15622 e15653 (by exact plugCorrect [e15622] rfl e15649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29970 (s : Reads G) : Core.Red G.1 G.2 e15642 e15653 :=
  baseFull (.red_trans e15642 e15651 e15653 (h29963 s) (h29969 s) ⟨by decide, by decide⟩)

private theorem h29971 (s : Reads G) : Core.Red G.1 G.2 e15643 e15654 :=
  baseFull (.red_app e15642 e15653 e4522 (h29970 s) ⟨by decide, by decide⟩)

private theorem h29981 (s : Reads G) : Core.Red G.1 G.2 e15654 e15659 :=
  baseFull (.red_beta e1 e15652 e4522 e15659 (by exact plugCorrect [e4522] rfl e15652 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29982 (s : Reads G) : Core.Red G.1 G.2 e15643 e15659 :=
  baseFull (.red_trans e15643 e15654 e15659 (h29971 s) (h29981 s) ⟨by decide, by decide⟩)

private theorem h29983 (s : Reads G) : Core.Red G.1 G.2 e15655 e15660 :=
  baseFull (.red_app e1285 e7998 e4522 (h10268 s) ⟨by decide, by decide⟩)

private theorem h29984 (s : Reads G) : Core.Red G.1 G.2 e15656 e15661 :=
  baseFull (.red_app e15655 e15660 e4353 (h29983 s) ⟨by decide, by decide⟩)

private theorem h29985 (s : Reads G) : Core.Red G.1 G.2 e15657 e15662 :=
  baseFull (.red_app e15656 e15661 e1290 (h29984 s) ⟨by decide, by decide⟩)

private theorem h29986 (s : Reads G) : Core.Red G.1 G.2 e15658 e15663 :=
  baseFull (.red_app e15657 e15662 e1298 (h29985 s) ⟨by decide, by decide⟩)

private theorem h29987 (s : Reads G) : Core.Red G.1 G.2 e15659 e15664 :=
  baseFull (.red_app e15658 e15663 e15622 (h29986 s) ⟨by decide, by decide⟩)

private theorem h29988 (s : Reads G) : Core.Red G.1 G.2 e15660 e15665 :=
  baseFull (.red_app e7998 e8021 e4522 (h10310 s) ⟨by decide, by decide⟩)

private theorem h30006 (s : Reads G) : Core.Red G.1 G.2 e15665 e15677 :=
  baseFull (.red_beta e1 e8020 e4522 e15677 (by exact plugCorrect [e4522] rfl e8020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30007 (s : Reads G) : Core.Red G.1 G.2 e15660 e15677 :=
  baseFull (.red_trans e15660 e15665 e15677 (h29988 s) (h30006 s) ⟨by decide, by decide⟩)

private theorem h30008 (s : Reads G) : Core.Red G.1 G.2 e15661 e15678 :=
  baseFull (.red_app e15660 e15677 e4353 (h30007 s) ⟨by decide, by decide⟩)

private theorem h30019 (s : Reads G) : Core.Red G.1 G.2 e15678 e15683 :=
  baseFull (.red_beta e1 e15676 e4353 e15683 (by exact plugCorrect [e4353] rfl e15676 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30020 (s : Reads G) : Core.Red G.1 G.2 e15661 e15683 :=
  baseFull (.red_trans e15661 e15678 e15683 (h30008 s) (h30019 s) ⟨by decide, by decide⟩)

private theorem h30021 (s : Reads G) : Core.Red G.1 G.2 e15662 e15684 :=
  baseFull (.red_app e15661 e15683 e1290 (h30020 s) ⟨by decide, by decide⟩)

private theorem h30029 (s : Reads G) : Core.Red G.1 G.2 e15684 e15688 :=
  baseFull (.red_beta e8006 e15682 e1290 e15688 (by exact plugCorrect [e1290] rfl e15682 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30030 (s : Reads G) : Core.Red G.1 G.2 e15662 e15688 :=
  baseFull (.red_trans e15662 e15684 e15688 (h30021 s) (h30029 s) ⟨by decide, by decide⟩)

private theorem h30031 (s : Reads G) : Core.Red G.1 G.2 e15663 e15689 :=
  baseFull (.red_app e15662 e15688 e1298 (h30030 s) ⟨by decide, by decide⟩)

private theorem h30038 (s : Reads G) : Core.Red G.1 G.2 e15689 e15693 :=
  baseFull (.red_beta e8010 e15687 e1298 e15693 (by exact plugCorrect [e1298] rfl e15687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30039 (s : Reads G) : Core.Red G.1 G.2 e15663 e15693 :=
  baseFull (.red_trans e15663 e15689 e15693 (h30031 s) (h30038 s) ⟨by decide, by decide⟩)

private theorem h30040 (s : Reads G) : Core.Red G.1 G.2 e15664 e15694 :=
  baseFull (.red_app e15663 e15693 e15622 (h30039 s) ⟨by decide, by decide⟩)

private theorem h30041 (s : Reads G) : Core.Red G.1 G.2 e15669 e15695 :=
  baseFull (.red_app e7988 e8059 e15668 (h10384 s) ⟨by decide, by decide⟩)

private theorem h30042 (s : Reads G) : Core.Red G.1 G.2 e15679 e15696 :=
  baseFull (.red_app e15669 e15695 e4353 (h30041 s) ⟨by decide, by decide⟩)

private theorem h30043 (s : Reads G) : Core.Red G.1 G.2 e15686 e15697 :=
  baseFull (.red_app e15679 e15696 e15685 (h30042 s) ⟨by decide, by decide⟩)

private theorem h30044 (s : Reads G) : Core.Red G.1 G.2 e15693 e15698 :=
  baseFull (.red_app e15686 e15697 e15692 (h30043 s) ⟨by decide, by decide⟩)

private theorem h30045 (s : Reads G) : Core.Red G.1 G.2 e15694 e15699 :=
  baseFull (.red_app e15693 e15698 e15622 (h30044 s) ⟨by decide, by decide⟩)

private theorem h30073 (s : Reads G) : Core.Red G.1 G.2 e15695 e15712 :=
  baseFull (.red_beta e2359 e8058 e15668 e15712 (by exact plugCorrect [e15668] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30074 (s : Reads G) : Core.Red G.1 G.2 e15696 e15713 :=
  baseFull (.red_app e15695 e15712 e4353 (h30073 s) ⟨by decide, by decide⟩)

private theorem h30081 (s : Reads G) : Core.Red G.1 G.2 e15713 e15716 :=
  baseFull (.red_beta e1 e15711 e4353 e15716 (by exact plugCorrect [e4353] rfl e15711 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30082 (s : Reads G) : Core.Red G.1 G.2 e15696 e15716 :=
  baseFull (.red_trans e15696 e15713 e15716 (h30074 s) (h30081 s) ⟨by decide, by decide⟩)

private theorem h30083 (s : Reads G) : Core.Red G.1 G.2 e15697 e15717 :=
  baseFull (.red_app e15696 e15716 e15685 (h30082 s) ⟨by decide, by decide⟩)

private theorem h30094 (s : Reads G) : Core.Red G.1 G.2 e15717 e15721 :=
  baseFull (.red_beta e15700 e15715 e15685 e15721 (by exact plugCorrect [e15685] rfl e15715 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30095 (s : Reads G) : Core.Red G.1 G.2 e15697 e15721 :=
  baseFull (.red_trans e15697 e15717 e15721 (h30083 s) (h30094 s) ⟨by decide, by decide⟩)

private theorem h30096 (s : Reads G) : Core.Red G.1 G.2 e15698 e15722 :=
  baseFull (.red_app e15697 e15721 e15692 (h30095 s) ⟨by decide, by decide⟩)

private theorem h30109 (s : Reads G) : Core.Red G.1 G.2 e15722 e15727 :=
  baseFull (.red_beta e15702 e15720 e15692 e15727 (by exact plugCorrect [e15692] rfl e15720 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30122 (s : Reads G) : Core.Red G.1 G.2 e15727 e15731 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e15668) (z := e15685) (s := e15725) (mj := e4353) (ts := []) (x := e4352) (safe := e4352) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h9169 s)

private theorem h30143 (s : Reads G) : Core.Red G.1 G.2 e15728 e15741 :=
  baseFull (.red_beta e2359 e7918 e15668 e15741 (by exact plugCorrect [e15668] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30144 (s : Reads G) : Core.Red G.1 G.2 e15729 e15742 :=
  baseFull (.red_app e15728 e15741 e15685 (h30143 s) ⟨by decide, by decide⟩)

private theorem h30158 (s : Reads G) : Core.Red G.1 G.2 e15742 e15747 :=
  baseFull (.red_beta e15700 e15740 e15685 e15747 (by exact plugCorrect [e15685] rfl e15740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30159 (s : Reads G) : Core.Red G.1 G.2 e15729 e15747 :=
  baseFull (.red_trans e15729 e15742 e15747 (h30144 s) (h30158 s) ⟨by decide, by decide⟩)

private theorem h30160 (s : Reads G) : Core.Red G.1 G.2 e15730 e15748 :=
  baseFull (.red_app e15729 e15747 e15725 (h30159 s) ⟨by decide, by decide⟩)

private theorem h30171 (s : Reads G) : Core.Red G.1 G.2 e15748 e15752 :=
  baseFull (.red_beta e15734 e15746 e15725 e15752 (by exact plugCorrect [e15725] rfl e15746 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30172 (s : Reads G) : Core.Red G.1 G.2 e15730 e15752 :=
  baseFull (.red_trans e15730 e15748 e15752 (h30160 s) (h30171 s) ⟨by decide, by decide⟩)

private theorem h30173 (s : Reads G) : Core.Red G.1 G.2 e15731 e15753 :=
  baseFull (.red_app e15730 e15752 e4352 (h30172 s) ⟨by decide, by decide⟩)

private theorem h30179 (s : Reads G) : Core.Red G.1 G.2 e15753 e15756 :=
  baseFull (.red_beta e1 e15751 e4352 e15756 (by exact plugCorrect [e4352] rfl e15751 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30185 (s : Reads G) : Core.Red G.1 G.2 e15754 e15759 :=
  baseFull (.red_beta e1 e15724 e4352 e15759 (by exact plugCorrect [e4352] rfl e15724 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30186 (s : Reads G) : Core.Red G.1 G.2 e15756 e15760 :=
  baseFull (.red_app e15754 e15759 e15755 (h30185 s) ⟨by decide, by decide⟩)

private theorem h30188 (s : Reads G) : Core.Red G.1 G.2 e15760 e15758 :=
  baseFull (.red_beta e15757 e15758 e15755 e15758 (by exact plugCorrect [e15755] rfl e15758 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30191 (s : Reads G) : Core.Red G.1 G.2 e15758 e15761 :=
  baseFull (.red_beta e1 e15691 e4352 e15761 (by exact plugCorrect [e4352] rfl e15691 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30196 (s : Reads G) : Core.Red G.1 G.2 e15690 e15764 :=
  baseFull (.red_beta e1 e1297 e4522 e15764 (by exact plugCorrect [e4522] rfl e1297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30197 (s : Reads G) : Core.Red G.1 G.2 e15761 e15765 :=
  baseFull (.red_app e15690 e15764 e4352 (h30196 s) ⟨by decide, by decide⟩)

private theorem h30201 (s : Reads G) : Core.Red G.1 G.2 e15765 e15766 :=
  baseFull (.red_beta e1 e15763 e4352 e15766 (by exact plugCorrect [e4352] rfl e15763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30202 (s : Reads G) : Core.Red G.1 G.2 e15761 e15766 :=
  baseFull (.red_trans e15761 e15765 e15766 (h30197 s) (h30201 s) ⟨by decide, by decide⟩)

private theorem h30203 (s : Reads G) : Core.Red G.1 G.2 e15758 e15766 :=
  baseFull (.red_trans e15758 e15761 e15766 (h30191 s) (h30202 s) ⟨by decide, by decide⟩)

private theorem h30204 (s : Reads G) : Core.Red G.1 G.2 e15760 e15766 :=
  baseFull (.red_trans e15760 e15758 e15766 (h30188 s) (h30203 s) ⟨by decide, by decide⟩)

private theorem h30205 (s : Reads G) : Core.Red G.1 G.2 e15756 e15766 :=
  baseFull (.red_trans e15756 e15760 e15766 (h30186 s) (h30204 s) ⟨by decide, by decide⟩)

private theorem h30206 (s : Reads G) : Core.Red G.1 G.2 e15753 e15766 :=
  baseFull (.red_trans e15753 e15756 e15766 (h30179 s) (h30205 s) ⟨by decide, by decide⟩)

private theorem h30207 (s : Reads G) : Core.Red G.1 G.2 e15731 e15766 :=
  baseFull (.red_trans e15731 e15753 e15766 (h30173 s) (h30206 s) ⟨by decide, by decide⟩)

private theorem h30208 (s : Reads G) : Core.Red G.1 G.2 e15727 e15766 :=
  baseFull (.red_trans e15727 e15731 e15766 (h30122 s) (h30207 s) ⟨by decide, by decide⟩)

private theorem h30209 (s : Reads G) : Core.Red G.1 G.2 e15722 e15766 :=
  baseFull (.red_trans e15722 e15727 e15766 (h30109 s) (h30208 s) ⟨by decide, by decide⟩)

private theorem h30210 (s : Reads G) : Core.Red G.1 G.2 e15698 e15766 :=
  baseFull (.red_trans e15698 e15722 e15766 (h30096 s) (h30209 s) ⟨by decide, by decide⟩)

private theorem h30211 (s : Reads G) : Core.Red G.1 G.2 e15699 e15767 :=
  baseFull (.red_app e15698 e15766 e15622 (h30210 s) ⟨by decide, by decide⟩)

private theorem h30217 (s : Reads G) : Core.Red G.1 G.2 e15767 e15770 :=
  baseFull (.red_beta e15644 e15762 e15622 e15770 (by exact plugCorrect [e15622] rfl e15762 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30218 (s : Reads G) : Core.Red G.1 G.2 e15699 e15770 :=
  baseFull (.red_trans e15699 e15767 e15770 (h30211 s) (h30217 s) ⟨by decide, by decide⟩)

private theorem h30221 (s : Reads G) : Core.Red G.1 G.2 e15771 e15772 :=
  baseFull (.red_app e15592 e15595 e4352 (h29849 s) ⟨by decide, by decide⟩)

private theorem h30227 (s : Reads G) : Core.Red G.1 G.2 e15772 e15775 :=
  baseFull (.red_beta e1 e15594 e4352 e15775 (by exact plugCorrect [e4352] rfl e15594 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30228 (s : Reads G) : Core.Red G.1 G.2 e15771 e15775 :=
  baseFull (.red_trans e15771 e15772 e15775 (h30221 s) (h30227 s) ⟨by decide, by decide⟩)

private theorem h30229 (s : Reads G) : Core.Red G.1 G.2 e15773 e15776 :=
  baseFull (.red_app e1246 e7803 e4352 (h9856 s) ⟨by decide, by decide⟩)

private theorem h30230 (s : Reads G) : Core.Red G.1 G.2 e15774 e15777 :=
  baseFull (.red_app e15773 e15776 e1304 (h30229 s) ⟨by decide, by decide⟩)

private theorem h30231 (s : Reads G) : Core.Red G.1 G.2 e15775 e15778 :=
  baseFull (.red_app e15774 e15777 e4522 (h30230 s) ⟨by decide, by decide⟩)

private theorem h30232 (s : Reads G) : Core.Red G.1 G.2 e15776 e15779 :=
  baseFull (.red_app e7803 e7815 e4352 (h9881 s) ⟨by decide, by decide⟩)

private theorem h30239 (s : Reads G) : Core.Red G.1 G.2 e15779 e15783 :=
  baseFull (.red_beta e1 e7814 e4352 e15783 (by exact plugCorrect [e4352] rfl e7814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30240 (s : Reads G) : Core.Red G.1 G.2 e15776 e15783 :=
  baseFull (.red_trans e15776 e15779 e15783 (h30232 s) (h30239 s) ⟨by decide, by decide⟩)

private theorem h30241 (s : Reads G) : Core.Red G.1 G.2 e15777 e15784 :=
  baseFull (.red_app e15776 e15783 e1304 (h30240 s) ⟨by decide, by decide⟩)

private theorem h30245 (s : Reads G) : Core.Red G.1 G.2 e15784 e15786 :=
  baseFull (.red_beta e7809 e15782 e1304 e15786 (by exact plugCorrect [e1304] rfl e15782 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30246 (s : Reads G) : Core.Red G.1 G.2 e15777 e15786 :=
  baseFull (.red_trans e15777 e15784 e15786 (h30241 s) (h30245 s) ⟨by decide, by decide⟩)

private theorem h30247 (s : Reads G) : Core.Red G.1 G.2 e15778 e15787 :=
  baseFull (.red_app e15777 e15786 e4522 (h30246 s) ⟨by decide, by decide⟩)

private theorem h30248 (s : Reads G) : Core.Red G.1 G.2 e15780 e15788 :=
  baseFull (.red_app e7810 e7856 e4352 (h9946 s) ⟨by decide, by decide⟩)

private theorem h30249 (s : Reads G) : Core.Red G.1 G.2 e15785 e15789 :=
  baseFull (.red_app e15780 e15788 e1304 (h30248 s) ⟨by decide, by decide⟩)

private theorem h30250 (s : Reads G) : Core.Red G.1 G.2 e15788 e15790 :=
  baseFull (.red_app e7856 e7883 e4352 (h9996 s) ⟨by decide, by decide⟩)

private theorem h30254 (s : Reads G) : Core.Red G.1 G.2 e15790 e15792 :=
  baseFull (.red_beta e1 e7882 e4352 e15792 (by exact plugCorrect [e4352] rfl e7882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30255 (s : Reads G) : Core.Red G.1 G.2 e15788 e15792 :=
  baseFull (.red_trans e15788 e15790 e15792 (h30250 s) (h30254 s) ⟨by decide, by decide⟩)

private theorem h30256 (s : Reads G) : Core.Red G.1 G.2 e15789 e15793 :=
  baseFull (.red_app e15788 e15792 e1304 (h30255 s) ⟨by decide, by decide⟩)

private theorem h30259 (s : Reads G) : Core.Red G.1 G.2 e15793 e15622 :=
  baseFull (.red_beta e7809 e15791 e1304 e15622 (by exact plugCorrect [e1304] rfl e15791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30260 (s : Reads G) : Core.Red G.1 G.2 e15789 e15622 :=
  baseFull (.red_trans e15789 e15793 e15622 (h30256 s) (h30259 s) ⟨by decide, by decide⟩)

private theorem h30263 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e15622 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e15622 e4352 e4352 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e7862,e7891,e7898,e4352],[e7862,e7891,e7898],[],[],0,(Spine.spine_app _ e4352 _ [e7862,e7891,e7898] (Spine.spine_app _ e7898 _ [e7862,e7891] (Spine.spine_app _ e7891 _ [e7862] (Spine.spine_app _ e7862 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h9167 s) ⟨e1,[],[],(h16691 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h30264 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15622 2 :=
  baseFull (.normal_stuck e15622 2 true (.inr rfl) (h30263 s))

private theorem h30265 (s : Reads G) : Core.DefEq G.1 G.2 e15789 e15622 true :=
  baseFull (.defeq_red_ev e15789 e15622 e15622 e15622 e15622 e15622 e15622 e15622 Level.zero true true false false (h30260 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,positiveLiteral,Expr.fvb]⟩) (fun _ => h30264 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30266 (s : Reads G) : Core.DefEq G.1 G.2 e15785 e15622 true :=
  baseFull (.defeq_red e15785 e15789 e15622 true true true (h30249 s) (fun _ => h30265 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30271 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15785 1 :=
  baseFull (.normal_shape e15785 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e1245,e4352,e1304]) s.elim81 s.plain81))

private theorem h30273 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15786 1 :=
  baseFull (.normal_proj e15786 e15785 e7795 7 0 [] [e1245,e4352,e1304] (Spine.spine_head e15786 (fun _ _ h => nomatch h)) (h30271 s) (Spine.spine_app _ e1304 _ [e1245,e4352] (Spine.spine_app _ e4352 _ [e1245] (Spine.spine_app _ e1245 _ [] (Spine.spine_head e7795 (fun _ _ h => nomatch h))))) s.notCtor30273)

private theorem h30274 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15622 1 :=
  baseFull (.normal_stuck e15622 1 true (.inl rfl) (h30263 s))

private theorem h30276 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15768 1 :=
  baseFull (.normal_proj e15768 e15622 e7825 7 0 [] [e7862,e7891,e7898,e4352] (Spine.spine_head e15768 (fun _ _ h => nomatch h)) (h30274 s) (Spine.spine_app _ e4352 _ [e7862,e7891,e7898] (Spine.spine_app _ e7898 _ [e7862,e7891] (Spine.spine_app _ e7891 _ [e7862] (Spine.spine_app _ e7862 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))) s.notCtor30276)

private theorem h30277 (s : Reads G) : Core.DefEq G.1 G.2 e15786 e15768 true :=
  baseFull (.defeq_proj 7 0 e15785 e15622 true true (fun _ => h30266 s) (h30273 s) (h30276 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30278 (s : Reads G) : Core.Red G.1 G.2 e15785 e15622 :=
  baseFull (.red_trans e15785 e15789 e15622 (h30249 s) (h30260 s) ⟨by decide, by decide⟩)

private theorem h30280 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e15787 true :=
  baseFull (.stuck_proj e15787 e15785 e15622 7 0 [e4522] (by decide) (Spine.spine_app _ e4522 _ [] (Spine.spine_head e15786 (fun _ _ h => nomatch h))) true (fun _ => h30278 s) (by intro h; first | rfl | cases h) (h30263 s))

private theorem h30281 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15787 2 :=
  baseFull (.normal_stuck e15787 2 true (.inr rfl) (h30280 s))

private theorem h30283 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e15769 true :=
  baseFull (.stuck_proj e15769 e15622 e15622 7 0 [e4522] (by decide) (Spine.spine_app _ e4522 _ [] (Spine.spine_head e15768 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h30263 s))

private theorem h30284 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e15769 2 :=
  baseFull (.normal_stuck e15769 2 true (.inr rfl) (h30283 s))

private theorem h30285 (s : Reads G) : Core.DefEq G.1 G.2 e15787 e15769 true :=
  baseFull (.defeq_app_ev e15786 e4522 e15768 e4522 e15787 e15769 true true (fun _ => h30277 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,Expr.fvb]⟩, (fun _ => h30281 s), (fun _ => h30284 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h30286 (s : Reads G) : Core.DefEq G.1 G.2 e15778 e15769 true :=
  baseFull (.defeq_red e15778 e15787 e15769 true true true (h30247 s) (fun _ => h30285 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30287 (s : Reads G) : Core.DefEq G.1 G.2 e15775 e15769 true :=
  baseFull (.defeq_red e15775 e15778 e15769 true true true (h30231 s) (fun _ => h30286 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30288 (s : Reads G) : Core.DefEq G.1 G.2 e15771 e15769 true :=
  baseFull (.defeq_red e15771 e15775 e15769 true true true (h30228 s) (fun _ => h30287 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30289 (s : Reads G) : Core.DefEq G.1 G.2 e15537 e15769 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e15537 e15769 e15769 e15769 [e4522,e4352] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => relax (h30288 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,Expr.fvb]) (fun _ => h30284 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h30290 (s : Reads G) : Core.DefEq G.1 G.2 e15769 e15537 false :=
  baseFull (.defeq_symm e15769 e15537 false false (h30289 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30291 (s : Reads G) : Core.DefEq G.1 G.2 e15770 e15541 false :=
  baseFull (.defeq_app_ev e32 e15769 e32 e15537 e15770 e15541 false false (fun h => (h rfl).elim) (fun _ => h30290 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,Expr.fvb]⟩, (by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6]), (by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h30292 (s : Reads G) : Core.DefEq G.1 G.2 e15699 e15541 false :=
  baseFull (.defeq_red e15699 e15770 e15541 false false true (h30218 s) (fun _ => h30291 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30293 (s : Reads G) : Core.DefEq G.1 G.2 e15694 e15541 false :=
  baseFull (.defeq_red e15694 e15699 e15541 false false true (h30045 s) (fun _ => h30292 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30294 (s : Reads G) : Core.DefEq G.1 G.2 e15664 e15541 false :=
  baseFull (.defeq_red e15664 e15694 e15541 false false true (h30040 s) (fun _ => h30293 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30295 (s : Reads G) : Core.DefEq G.1 G.2 e15659 e15541 false :=
  baseFull (.defeq_red e15659 e15664 e15541 false false true (h29987 s) (fun _ => h30294 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30296 (s : Reads G) : Core.DefEq G.1 G.2 e15643 e15541 false :=
  baseFull (.defeq_red e15643 e15659 e15541 false false true (h29982 s) (fun _ => h30295 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30297 (s : Reads G) : Core.DefEq G.1 G.2 e15640 e15541 false :=
  baseFull (.defeq_red e15640 e15643 e15541 false false true (h29950 s) (fun _ => h30296 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30298 (s : Reads G) : Core.DefEq G.1 G.2 e15611 e15541 false :=
  baseFull (.defeq_red e15611 e15640 e15541 false false true (h29947 s) (fun _ => h30297 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30299 (s : Reads G) : Core.DefEq G.1 G.2 e15602 e15541 false :=
  baseFull (.defeq_red e15602 e15611 e15541 false false true (h29877 s) (fun _ => h30298 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30300 (s : Reads G) : Core.DefEq G.1 G.2 e15599 e15541 false :=
  baseFull (.defeq_red e15599 e15602 e15541 false false true (h29861 s) (fun _ => h30299 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30301 (s : Reads G) : Core.DefEq G.1 G.2 e15593 e15541 false :=
  baseFull (.defeq_red e15593 e15599 e15541 false false true (h29858 s) (fun _ => h30300 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30302 (s : Reads G) : Core.DefEq G.1 G.2 e15591 e15541 false :=
  baseFull (.defeq_delta_nat 50 0 e1308 e1179 e15591 e15541 e15541 e15541 [e4522,e4353] false false (by rw [s.class79]; decide) (by rw [s.class79]; decide) s.v79 s.c79 (by lv) rfl (by decide) (fun _ => h30301 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6,Expr.fvb]) (by simp [primitiveClass,s.class8, s.class7, s.class53, s.class81, s.class79, s.class6]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h30303 (s : Reads G) : Core.DefEq G.1 G.2 e15590 e15541 false :=
  baseFull (.defeq_red e15590 e15591 e15541 false false true (h29841 s) (fun _ => h30302 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30304 (s : Reads G) : Core.DefEq G.1 G.2 e15588 e15541 false :=
  baseFull (.defeq_red e15588 e15590 e15541 false false true (h29839 s) (fun _ => h30303 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30305 (s : Reads G) : Core.DefEq G.1 G.2 e15586 e15541 false :=
  baseFull (.defeq_red e15586 e15588 e15541 false false true (h29837 s) (fun _ => h30304 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30306 (s : Reads G) : Core.DefEq G.1 G.2 e15580 e15541 false :=
  baseFull (.defeq_red e15580 e15586 e15541 false false true (h29835 s) (fun _ => h30305 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30307 (s : Reads G) : Core.DefEq G.1 G.2 e15578 e15541 false :=
  baseFull (.defeq_red e15578 e15580 e15541 false false true (h29823 s) (fun _ => h30306 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30308 (s : Reads G) : Core.DefEq G.1 G.2 e15567 e15541 false :=
  baseFull (.defeq_red e15567 e15578 e15541 false false true (h29821 s) (fun _ => h30307 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30309 (s : Reads G) : Core.DefEq G.1 G.2 e15541 e15567 false :=
  baseFull (.defeq_symm e15541 e15567 false false (h30308 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30314 (s : Reads G) : Core.DefEq G.1 G.2 e15576 e15575 false :=
  baseFull (.defeq_app e4406 e15541 e4406 e15567 false false (fun h => (h rfl).elim) (fun _ => h30309 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e15541]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e15567]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h30315 (s : Reads G) : Core.DefEq G.1 G.2 e15573 e15575 false :=
  baseFull (.defeq_red e15573 e15576 e15575 false false true (h29819 s) (fun _ => h30314 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30316 (s : Reads G) : Core.DefEq G.1 G.2 e15575 e15573 false :=
  baseFull (.defeq_symm e15575 e15573 false false (h30315 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30317 (s : Reads G) : Core.DefEq G.1 G.2 e15574 e15573 false :=
  baseFull (.defeq_red e15574 e15575 e15573 false false true (h29818 s) (fun _ => h30316 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30318 (s : Reads G) : Core.DefEq G.1 G.2 e15571 e15573 false :=
  baseFull (.defeq_red e15571 e15574 e15573 false false true (h29817 s) (fun _ => h30317 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30319 (s : Reads G) : Core.DefEq G.1 G.2 e15573 e15571 false :=
  baseFull (.defeq_symm e15573 e15571 false false (h30318 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30320 (s : Reads G) : Core.DefEq G.1 G.2 e15572 e15571 false :=
  baseFull (.defeq_red e15572 e15573 e15571 false false true (h29816 s) (fun _ => h30319 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30321 (s : Reads G) : Core.DefEq G.1 G.2 e15542 e15571 false :=
  baseFull (.defeq_red e15542 e15572 e15571 false false true (h29815 s) (fun _ => h30320 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30322 (s : Reads G) : Core.DefEq G.1 G.2 e15571 e15542 false :=
  baseFull (.defeq_symm e15571 e15542 false false (h30321 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30323 (s : Reads G) : Core.DefEq G.1 G.2 e15568 e15542 false :=
  baseFull (.defeq_red e15568 e15571 e15542 false false true (h29814 s) (fun _ => h30322 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30324 (s : Reads G) : Core.DefEq G.1 G.2 e15561 e15542 false :=
  baseFull (.defeq_red e15561 e15568 e15542 false false true (h29813 s) (fun _ => h30323 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30325 (s : Reads G) : Core.DefEq G.1 G.2 e15542 e15561 false :=
  baseFull (.defeq_symm e15542 e15561 false false (h30324 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h30326 (s : Reads G) : Core.DefEq G.1 G.2 e15543 e15560 false :=
  baseFull (.defeq_pi e4354 e4354 e15542 e15559 e15542 e15561 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15540] rfl e15542 0 (by decide)) (by exact plugCorrect [e15540] rfl e15559 0 (by decide)) (fun _ => h30325 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h30327 (s : Reads G) : Core.DefEq G.1 G.2 e15547 e15557 false :=
  baseFull (.defeq_pi e1 e1 e15546 e15556 e15543 e15560 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e15546 0 (by decide)) (by exact plugCorrect [e4522] rfl e15556 0 (by decide)) (fun _ => h30326 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h30328 (s : Reads G) : Core.DefEq G.1 G.2 e15552 e15475 false :=
  baseFull (.defeq_pi e1 e1 e15551 e15474 e15547 e15557 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e15551 0 (by decide)) (by exact plugCorrect [e4352] rfl e15474 0 (by decide)) (fun _ => h30327 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h30330 (s : Reads G) : Core.Check G.1 G.2 e15461 e15496 :=
  baseFull (.check_app_open e15460 e2654 e15497 e15475 e15496 e15552 e15496 (h29731 s) (.inl rfl) (h29772 s) (fun _ => h30328 s) trivial (by exact plugCorrect [e2654] rfl e15496 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30334 (s : Reads G) : Core.Check G.1 G.2 e15458 e15795 :=
  baseFull (.check_lam e4940 e15457 e15461 e15496 e15794 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15457 0 (by decide)) (h1900 s) (.inl rfl) (h30330 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30340 (s : Reads G) : Core.Check G.1 G.2 e15453 e15799 :=
  baseFull (.check_lam e1 e15452 e15458 e15795 e15798 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15452 0 (by decide)) (h1 s) (.inl rfl) (h30334 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30347 (s : Reads G) : Core.Check G.1 G.2 e2658 e15805 :=
  baseFull (.check_lam e1 e2657 e15453 e15799 e15804 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2657 0 (by decide)) (h1 s) (.inl rfl) (h30340 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30359 (s : Reads G) : Core.Red G.1 G.2 e15484 e15463 :=
  baseFull (.red_beta e1 e2634 e4352 e15463 (by exact plugCorrect [e4352] rfl e2634 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30360 (s : Reads G) : Core.Red G.1 G.2 e15491 e15806 :=
  baseFull (.red_app e15484 e15463 e4522 (h30359 s) ⟨by decide, by decide⟩)

private theorem h30361 (s : Reads G) : Core.Red G.1 G.2 e15806 e15464 :=
  baseFull (.red_beta e1 e15462 e4522 e15464 (by exact plugCorrect [e4522] rfl e15462 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30362 (s : Reads G) : Core.Red G.1 G.2 e15491 e15464 :=
  baseFull (.red_trans e15491 e15806 e15464 (h30360 s) (h30361 s) ⟨by decide, by decide⟩)

private theorem h30363 (s : Reads G) : Core.Red G.1 G.2 e15496 e15807 :=
  baseFull (.red_app e15491 e15464 e4971 (h30362 s) ⟨by decide, by decide⟩)

private theorem h30364 (s : Reads G) : Core.Red G.1 G.2 e15807 e15445 :=
  baseFull (.red_beta e4940 e15445 e4971 e15445 (by exact plugCorrect [e4971] rfl e15445 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30365 (s : Reads G) : Core.Red G.1 G.2 e15496 e15445 :=
  baseFull (.red_trans e15496 e15807 e15445 (h30363 s) (h30364 s) ⟨by decide, by decide⟩)

private theorem h30368 (s : Reads G) : Core.DefEq G.1 G.2 e15496 e15445 true :=
  baseFull (.defeq_red e15496 e15445 e15445 true true false (h30365 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e74,e15444]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30369 (s : Reads G) : Core.DefEq G.1 G.2 e15795 e15446 true :=
  baseFull (.defeq_pi e4940 e4940 e15794 e15445 e15496 e15445 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4971] rfl e15794 0 (by decide)) (by exact plugCorrect [e4971] rfl e15445 0 (by decide)) (fun _ => h30368 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30370 (s : Reads G) : Core.DefEq G.1 G.2 e15799 e15442 true :=
  baseFull (.defeq_pi e1 e1 e15798 e15441 e15795 e15446 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e15798 0 (by decide)) (by exact plugCorrect [e4522] rfl e15441 0 (by decide)) (fun _ => h30369 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30371 (s : Reads G) : Core.DefEq G.1 G.2 e15805 e2631 true :=
  baseFull (.defeq_pi e1 e1 e15804 e2630 e15799 e15442 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e15804 0 (by decide)) (by exact plugCorrect [e4352] rfl e2630 0 (by decide)) (fun _ => h30370 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2631
def declValue : Expr := e2658
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "add_pos_right"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h29518 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h30347 s,.inr (relax (h30371 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 156 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "elim")
  | 100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HAdd") "hAdd")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 50 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "add")
  | 990 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_succ_le_zero")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 1100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_lt_succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 1101 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "add_pos_right") "match_1_1")
  | 96 => (ConLeche.Name.str .anonymous "instAddNat")
  | 101 => (ConLeche.Name.str .anonymous "instHAdd")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1102).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1102)) := by decide

end VLean.TermAdmission.StringRealNatAdd_pos_right
