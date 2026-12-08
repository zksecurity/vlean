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

namespace VLean.TermAdmission.StringRealNatMul_pos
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
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e392 : Expr := (Expr.app e97 e76)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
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
private abbrev e1522 : Expr := (Expr.pi e190 e7)
private abbrev e1523 : Expr := (Expr.pi e119 e1522)
private abbrev e2405 : Expr := (Expr.const 87 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2435 : Expr := (Expr.app e2405 e8)
private abbrev e2436 : Expr := (Expr.app e2435 e7)
private abbrev e2437 : Expr := (Expr.app e2436 e5)
private abbrev e2438 : Expr := (Expr.pi e2437 e1116)
private abbrev e2439 : Expr := (Expr.pi e1107 e2438)
private abbrev e2440 : Expr := (Expr.pi e1102 e2439)
private abbrev e2441 : Expr := (Expr.pi e2 e2440)
private abbrev e2447 : Expr := (Expr.const 82 [(Level.param 0)])
private abbrev e2464 : Expr := (Expr.app e2447 e5)
private abbrev e2465 : Expr := (Expr.pi e2464 e1152)
private abbrev e2466 : Expr := (Expr.pi e2 e2465)
private abbrev e2470 : Expr := (Expr.const 87 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2471 : Expr := (Expr.app e2470 e7)
private abbrev e2472 : Expr := (Expr.app e2471 e7)
private abbrev e2473 : Expr := (Expr.app e2472 e7)
private abbrev e2474 : Expr := (Expr.pi e2464 e2473)
private abbrev e2475 : Expr := (Expr.pi e2 e2474)
private abbrev e2490 : Expr := (Expr.const 82 [Level.zero])
private abbrev e2491 : Expr := (Expr.app e2490 e1)
private abbrev e1179 : Expr := (Expr.pi e1 e31)
private abbrev e1248 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e1245 : Expr := (Expr.lam e1 e31)
private abbrev e1249 : Expr := (Expr.app e1248 e1245)
private abbrev e1250 : Expr := (Expr.app e1249 e5)
private abbrev e1251 : Expr := (Expr.pi e1250 e31)
private abbrev e1252 : Expr := (Expr.pi e1 e1251)
private abbrev e1253 : Expr := (Expr.pi e1 e621)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e2494 : Expr := (Expr.app e154 e74)
private abbrev e2495 : Expr := (Expr.pi e1 e2494)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e850 : Expr := (Expr.app e169 e7)
private abbrev e1256 : Expr := (Expr.app e850 e76)
private abbrev e1257 : Expr := (Expr.pi e1 e1256)
private abbrev e1258 : Expr := (Expr.pi e1 e1257)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e1259 : Expr := (Expr.pi e1258 e138)
private abbrev e2496 : Expr := (Expr.pi e2495 e1259)
private abbrev e2497 : Expr := (Expr.pi e1 e2496)
private abbrev e2498 : Expr := (Expr.pi e1 e2497)
private abbrev e2499 : Expr := (Expr.pi e1253 e2498)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2381 : Expr := (Expr.pi e333 e9)
private abbrev e2529 : Expr := (Expr.pi e333 e2381)
private abbrev e2530 : Expr := (Expr.pi e1 e2529)
private abbrev e2531 : Expr := (Expr.pi e1 e2530)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e2532 : Expr := (Expr.app e75 e612)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e2533 : Expr := (Expr.app e291 e8)
private abbrev e2534 : Expr := (Expr.app e2533 e612)
private abbrev e2535 : Expr := (Expr.app e2534 e7)
private abbrev e2536 : Expr := (Expr.app e2535 e5)
private abbrev e2537 : Expr := (Expr.pi e2532 e2536)
private abbrev e2538 : Expr := (Expr.pi e330 e2537)
private abbrev e2539 : Expr := (Expr.pi e1 e2538)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e2540 : Expr := (Expr.app e75 e33)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e2541 : Expr := (Expr.app e298 e127)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e2542 : Expr := (Expr.app e2541 e100)
private abbrev e2543 : Expr := (Expr.app e2542 e7)
private abbrev e2544 : Expr := (Expr.app e2543 e5)
private abbrev e2545 : Expr := (Expr.pi e2540 e2544)
private abbrev e2546 : Expr := (Expr.pi e333 e2545)
private abbrev e2547 : Expr := (Expr.pi e1 e2546)
private abbrev e2548 : Expr := (Expr.pi e1 e2547)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e2549 : Expr := (Expr.app e286 e169)
private abbrev e2550 : Expr := (Expr.app e2549 e132)
private abbrev e2551 : Expr := (Expr.app e2550 e127)
private abbrev e2552 : Expr := (Expr.app e2551 e8)
private abbrev e2553 : Expr := (Expr.pi e2548 e2552)
private abbrev e2554 : Expr := (Expr.pi e2539 e2553)
private abbrev e2555 : Expr := (Expr.pi e333 e2554)
private abbrev e2556 : Expr := (Expr.pi e333 e2555)
private abbrev e2557 : Expr := (Expr.pi e1 e2556)
private abbrev e2558 : Expr := (Expr.pi e1 e2557)
private abbrev e2559 : Expr := (Expr.pi e2531 e2558)
private abbrev e1126 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e1127 : Expr := (Expr.app e1126 e1)
private abbrev e1128 : Expr := (Expr.app e1127 e1)
private abbrev e1129 : Expr := (Expr.app e1128 e1)
private abbrev e1168 : Expr := (Expr.const 101 [Level.zero])
private abbrev e1169 : Expr := (Expr.app e1168 e1)
private abbrev e1311 : Expr := (Expr.const 96 [])
private abbrev e1312 : Expr := (Expr.app e1169 e1311)
private abbrev e1313 : Expr := (Expr.app e1129 e1312)
private abbrev e2626 : Expr := (Expr.app e1313 e7)
private abbrev e2627 : Expr := (Expr.app e2626 e8)
private abbrev e2628 : Expr := (Expr.app e75 e2627)
private abbrev e2629 : Expr := (Expr.pi e333 e2628)
private abbrev e2630 : Expr := (Expr.pi e1 e2629)
private abbrev e2631 : Expr := (Expr.pi e1 e2630)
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
private abbrev e2442 : Expr := (Expr.proj 87 0 e5)
private abbrev e2443 : Expr := (Expr.lam e2437 e2442)
private abbrev e2444 : Expr := (Expr.lam e1107 e2443)
private abbrev e2445 : Expr := (Expr.lam e1102 e2444)
private abbrev e2446 : Expr := (Expr.lam e2 e2445)
private abbrev e2467 : Expr := (Expr.proj 82 0 e5)
private abbrev e2468 : Expr := (Expr.lam e2464 e2467)
private abbrev e2469 : Expr := (Expr.lam e2 e2468)
private abbrev e2476 : Expr := (Expr.const 88 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2477 : Expr := (Expr.app e2476 e7)
private abbrev e2478 : Expr := (Expr.app e2477 e7)
private abbrev e2479 : Expr := (Expr.app e2478 e7)
private abbrev e2480 : Expr := (Expr.const 85 [(Level.param 0)])
private abbrev e2481 : Expr := (Expr.app e2480 e127)
private abbrev e2482 : Expr := (Expr.app e2481 e8)
private abbrev e2483 : Expr := (Expr.app e2482 e7)
private abbrev e2484 : Expr := (Expr.app e2483 e5)
private abbrev e2485 : Expr := (Expr.lam e8 e2484)
private abbrev e2486 : Expr := (Expr.lam e7 e2485)
private abbrev e2487 : Expr := (Expr.app e2479 e2486)
private abbrev e2488 : Expr := (Expr.lam e2464 e2487)
private abbrev e2489 : Expr := (Expr.lam e2 e2488)
private abbrev e2492 : Expr := (Expr.const 83 [Level.zero])
private abbrev e2493 : Expr := (Expr.app e2492 e1)
private abbrev e2527 : Expr := (Expr.const 35 [])
private abbrev e2528 : Expr := (Expr.app e2493 e2527)
private abbrev e1244 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e1246 : Expr := (Expr.app e1244 e1245)
private abbrev e1247 : Expr := (Expr.app e1246 e5)
private abbrev e2522 : Expr := (Expr.const 34 [])
private abbrev e2523 : Expr := (Expr.app e1247 e2522)
private abbrev e2524 : Expr := (Expr.app e2523 e7)
private abbrev e2525 : Expr := (Expr.lam e1 e2524)
private abbrev e2526 : Expr := (Expr.lam e1 e2525)
private abbrev e2504 : Expr := (Expr.const 40 [(Level.succ Level.zero)])
private abbrev e1282 : Expr := (Expr.pi e1250 e1)
private abbrev e1283 : Expr := (Expr.lam e1 e1282)
private abbrev e1284 : Expr := (Expr.lam e1 e1283)
private abbrev e2505 : Expr := (Expr.app e2504 e1284)
private abbrev e2506 : Expr := (Expr.app e2505 e5)
private abbrev e2507 : Expr := (Expr.app e2506 e8)
private abbrev e2508 : Expr := (Expr.app e1249 e74)
private abbrev e2509 : Expr := (Expr.lam e2508 e74)
private abbrev e2510 : Expr := (Expr.lam e1 e2509)
private abbrev e2511 : Expr := (Expr.app e2507 e2510)
private abbrev e1292 : Expr := (Expr.app e1249 e76)
private abbrev e1293 : Expr := (Expr.proj 7 0 e5)
private abbrev e1294 : Expr := (Expr.app e1293 e8)
private abbrev e2512 : Expr := (Expr.app e1309 e1294)
private abbrev e2513 : Expr := (Expr.app e2512 e8)
private abbrev e2514 : Expr := (Expr.lam e1292 e2513)
private abbrev e2515 : Expr := (Expr.lam e1 e2514)
private abbrev e2516 : Expr := (Expr.lam e1 e2515)
private abbrev e2517 : Expr := (Expr.app e2511 e2516)
private abbrev e2518 : Expr := (Expr.app e2517 e7)
private abbrev e2519 : Expr := (Expr.lam e1 e2518)
private abbrev e2520 : Expr := (Expr.lam e1250 e2519)
private abbrev e2521 : Expr := (Expr.lam e1 e2520)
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
private abbrev e2500 : Expr := (Expr.lam e2495 e1276)
private abbrev e2501 : Expr := (Expr.lam e1 e2500)
private abbrev e2502 : Expr := (Expr.lam e1 e2501)
private abbrev e2503 : Expr := (Expr.lam e1253 e2502)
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
private abbrev e6099 : Expr := (Expr.app e32 e4522)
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
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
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
private abbrev e8053 : Expr := (Expr.app e7911 e7)
private abbrev e8054 : Expr := (Expr.app e8053 e638)
private abbrev e8055 : Expr := (Expr.app e8054 e8)
private abbrev e8056 : Expr := (Expr.lam e616 e8055)
private abbrev e8057 : Expr := (Expr.lam e622 e8056)
private abbrev e8058 : Expr := (Expr.lam e1 e8057)
private abbrev e8059 : Expr := (Expr.lam e2359 e8058)
private abbrev e7988 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e8023 : Expr := (Expr.app e1284 e4352)
private abbrev e8024 : Expr := (Expr.app e8023 e5)
private abbrev e8025 : Expr := (Expr.lam e1 e8024)
private abbrev e8060 : Expr := (Expr.app e8059 e8025)
private abbrev e8026 : Expr := (Expr.app e7988 e8025)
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
private abbrev e8093 : Expr := (Expr.app e7919 e8025)
private abbrev e8782 : Expr := (Expr.app e75 e4522)
private abbrev e10741 : Expr := (Expr.fvar 3 e8782)
private abbrev e15310 : Expr := (Expr.app e75 e6099)
private abbrev e15507 : Expr := (Expr.pi e9 e1522)
private abbrev e1578 : Expr := (Expr.const 156 [Level.zero])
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
private abbrev e15818 : Expr := (Expr.const 87 [Level.zero,Level.zero,Level.zero])
private abbrev e15819 : Expr := (Expr.app e15818 e8)
private abbrev e15820 : Expr := (Expr.app e15819 e7)
private abbrev e15821 : Expr := (Expr.app e15820 e5)
private abbrev e15822 : Expr := (Expr.pi e15821 e1116)
private abbrev e15823 : Expr := (Expr.pi e7652 e15822)
private abbrev e15824 : Expr := (Expr.pi e0 e15823)
private abbrev e15825 : Expr := (Expr.pi e0 e15824)
private abbrev e2659 : Expr := (Expr.const 90 [Level.zero,Level.zero,Level.zero])
private abbrev e15826 : Expr := (Expr.app e15818 e1)
private abbrev e15827 : Expr := (Expr.app e15826 e7)
private abbrev e15828 : Expr := (Expr.app e15827 e5)
private abbrev e7664 : Expr := (Expr.pi e1 e548)
private abbrev e15829 : Expr := (Expr.pi e15828 e7664)
private abbrev e15830 : Expr := (Expr.pi e7652 e15829)
private abbrev e15831 : Expr := (Expr.pi e0 e15830)
private abbrev e2660 : Expr := (Expr.app e2659 e1)
private abbrev e15832 : Expr := (Expr.app e15826 e1)
private abbrev e15833 : Expr := (Expr.app e15832 e5)
private abbrev e2790 : Expr := (Expr.pi e1 e127)
private abbrev e7670 : Expr := (Expr.pi e1 e2790)
private abbrev e15834 : Expr := (Expr.pi e15833 e7670)
private abbrev e15835 : Expr := (Expr.pi e7652 e15834)
private abbrev e2661 : Expr := (Expr.app e2660 e1)
private abbrev e15836 : Expr := (Expr.app e15832 e1)
private abbrev e15837 : Expr := (Expr.pi e15836 e1179)
private abbrev e2662 : Expr := (Expr.app e2661 e1)
private abbrev e15838 : Expr := (Expr.app e2490 e5)
private abbrev e15839 : Expr := (Expr.app e15818 e7)
private abbrev e15840 : Expr := (Expr.app e15839 e7)
private abbrev e15841 : Expr := (Expr.app e15840 e7)
private abbrev e15842 : Expr := (Expr.pi e15838 e15841)
private abbrev e15843 : Expr := (Expr.pi e0 e15842)
private abbrev e2663 : Expr := (Expr.const 91 [Level.zero])
private abbrev e15844 : Expr := (Expr.pi e2491 e15836)
private abbrev e2664 : Expr := (Expr.app e2663 e1)
private abbrev e2665 : Expr := (Expr.const 86 [])
private abbrev e2666 : Expr := (Expr.app e2664 e2665)
private abbrev e2667 : Expr := (Expr.app e2662 e2666)
private abbrev e15808 : Expr := (Expr.app e2667 e4352)
private abbrev e15814 : Expr := (Expr.app e15808 e4522)
private abbrev e15815 : Expr := (Expr.app e75 e15814)
private abbrev e15816 : Expr := (Expr.pi e8782 e15815)
private abbrev e8793 : Expr := (Expr.fvar 2 e8782)
private abbrev e15817 : Expr := (Expr.pi e4940 e15816)
private abbrev e15809 : Expr := (Expr.app e15808 e8)
private abbrev e15810 : Expr := (Expr.app e75 e15809)
private abbrev e15811 : Expr := (Expr.pi e333 e15810)
private abbrev e15812 : Expr := (Expr.pi e4940 e15811)
private abbrev e15813 : Expr := (Expr.pi e1 e15812)
private abbrev e2668 : Expr := (Expr.app e2667 e127)
private abbrev e2669 : Expr := (Expr.app e2668 e8)
private abbrev e2670 : Expr := (Expr.app e75 e2669)
private abbrev e2671 : Expr := (Expr.pi e333 e2670)
private abbrev e2672 : Expr := (Expr.pi e333 e2671)
private abbrev e2673 : Expr := (Expr.pi e1 e2672)
private abbrev e2674 : Expr := (Expr.pi e1 e2673)
private abbrev e2675 : Expr := (Expr.const 1103 [])
private abbrev e13267 : Expr := (Expr.pi e8782 e9)
private abbrev e15872 : Expr := (Expr.lam e8782 e15815)
private abbrev e15037 : Expr := (Expr.pi e4940 e13267)
private abbrev e15873 : Expr := (Expr.lam e4940 e15872)
private abbrev e15035 : Expr := (Expr.pi e4940 e2381)
private abbrev e15036 : Expr := (Expr.pi e1 e15035)
private abbrev e15869 : Expr := (Expr.lam e333 e15810)
private abbrev e15870 : Expr := (Expr.lam e4940 e15869)
private abbrev e15871 : Expr := (Expr.lam e1 e15870)
private abbrev e2676 : Expr := (Expr.lam e333 e2670)
private abbrev e2677 : Expr := (Expr.lam e333 e2676)
private abbrev e2678 : Expr := (Expr.lam e1 e2677)
private abbrev e2679 : Expr := (Expr.lam e1 e2678)
private abbrev e15874 : Expr := (Expr.app e2679 e8)
private abbrev e15875 : Expr := (Expr.app e15874 e612)
private abbrev e15876 : Expr := (Expr.app e15875 e7)
private abbrev e15877 : Expr := (Expr.app e15876 e5)
private abbrev e15878 : Expr := (Expr.pi e2532 e15877)
private abbrev e15879 : Expr := (Expr.pi e330 e15878)
private abbrev e15880 : Expr := (Expr.pi e1 e15879)
private abbrev e15881 : Expr := (Expr.app e2679 e127)
private abbrev e15882 : Expr := (Expr.app e15881 e100)
private abbrev e15883 : Expr := (Expr.app e15882 e7)
private abbrev e15884 : Expr := (Expr.app e15883 e5)
private abbrev e15885 : Expr := (Expr.pi e2540 e15884)
private abbrev e15886 : Expr := (Expr.pi e333 e15885)
private abbrev e15887 : Expr := (Expr.pi e1 e15886)
private abbrev e15888 : Expr := (Expr.pi e1 e15887)
private abbrev e15889 : Expr := (Expr.app e2679 e169)
private abbrev e15890 : Expr := (Expr.app e15889 e132)
private abbrev e15891 : Expr := (Expr.app e15890 e127)
private abbrev e15892 : Expr := (Expr.app e15891 e8)
private abbrev e15893 : Expr := (Expr.pi e15888 e15892)
private abbrev e15894 : Expr := (Expr.pi e15880 e15893)
private abbrev e15895 : Expr := (Expr.pi e333 e15894)
private abbrev e15896 : Expr := (Expr.pi e333 e15895)
private abbrev e15897 : Expr := (Expr.pi e1 e15896)
private abbrev e15898 : Expr := (Expr.pi e1 e15897)
private abbrev e2680 : Expr := (Expr.app e2675 e2679)
private abbrev e15899 : Expr := (Expr.app e2679 e4352)
private abbrev e15900 : Expr := (Expr.app e15899 e132)
private abbrev e15901 : Expr := (Expr.app e15900 e127)
private abbrev e15902 : Expr := (Expr.app e15901 e8)
private abbrev e15903 : Expr := (Expr.pi e15888 e15902)
private abbrev e15904 : Expr := (Expr.pi e15880 e15903)
private abbrev e15905 : Expr := (Expr.pi e333 e15904)
private abbrev e15906 : Expr := (Expr.pi e4940 e15905)
private abbrev e15907 : Expr := (Expr.pi e1 e15906)
private abbrev e15845 : Expr := (Expr.app e2680 e4352)
private abbrev e15908 : Expr := (Expr.app e15899 e4522)
private abbrev e15909 : Expr := (Expr.app e15908 e127)
private abbrev e15910 : Expr := (Expr.app e15909 e8)
private abbrev e15911 : Expr := (Expr.pi e15888 e15910)
private abbrev e15912 : Expr := (Expr.pi e15880 e15911)
private abbrev e15913 : Expr := (Expr.pi e8782 e15912)
private abbrev e15914 : Expr := (Expr.pi e4940 e15913)
private abbrev e15854 : Expr := (Expr.app e15845 e4522)
private abbrev e15915 : Expr := (Expr.app e15908 e4971)
private abbrev e15916 : Expr := (Expr.app e15915 e8)
private abbrev e15917 : Expr := (Expr.pi e15888 e15916)
private abbrev e15918 : Expr := (Expr.pi e15880 e15917)
private abbrev e15919 : Expr := (Expr.pi e8782 e15918)
private abbrev e15861 : Expr := (Expr.app e15854 e4971)
private abbrev e15920 : Expr := (Expr.app e15915 e10741)
private abbrev e15921 : Expr := (Expr.pi e15888 e15920)
private abbrev e15922 : Expr := (Expr.pi e15880 e15921)
private abbrev e15866 : Expr := (Expr.app e15861 e10741)
private abbrev e15923 : Expr := (Expr.app e15808 e612)
private abbrev e15924 : Expr := (Expr.app e75 e15923)
private abbrev e15930 : Expr := (Expr.pi e190 e15924)
private abbrev e15925 : Expr := (Expr.app e1578 e15924)
private abbrev e15929 : Expr := (Expr.app e15925 e15505)
private abbrev e15931 : Expr := (Expr.pi e2532 e15924)
private abbrev e2644 : Expr := (Expr.app e2643 e5)
private abbrev e15926 : Expr := (Expr.app e15925 e2644)
private abbrev e15927 : Expr := (Expr.lam e2532 e15926)
private abbrev e15932 : Expr := (Expr.pi e4940 e15931)
private abbrev e15928 : Expr := (Expr.lam e4940 e15927)
private abbrev e14462 : Expr := (Expr.fvar 1 e4940)
private abbrev e2685 : Expr := (Expr.app e2667 e8)
private abbrev e2686 : Expr := (Expr.app e2685 e612)
private abbrev e2687 : Expr := (Expr.app e75 e2686)
private abbrev e15933 : Expr := (Expr.pi e2532 e2687)
private abbrev e15934 : Expr := (Expr.pi e330 e15933)
private abbrev e15935 : Expr := (Expr.pi e1 e15934)
private abbrev e2688 : Expr := (Expr.app e1578 e2687)
private abbrev e2689 : Expr := (Expr.app e2688 e2644)
private abbrev e2690 : Expr := (Expr.lam e2532 e2689)
private abbrev e2691 : Expr := (Expr.lam e330 e2690)
private abbrev e2692 : Expr := (Expr.lam e1 e2691)
private abbrev e15945 : Expr := (Expr.app e15871 e612)
private abbrev e15936 : Expr := (Expr.app e15899 e612)
private abbrev e15946 : Expr := (Expr.lam e2532 e15924)
private abbrev e15947 : Expr := (Expr.lam e4940 e15946)
private abbrev e15948 : Expr := (Expr.app e15947 e14462)
private abbrev e15941 : Expr := (Expr.app e15936 e14462)
private abbrev e15306 : Expr := (Expr.fvar 2 e2532)
private abbrev e15949 : Expr := (Expr.app e15946 e15306)
private abbrev e15944 : Expr := (Expr.app e15941 e15306)
private abbrev e15942 : Expr := (Expr.app e15941 e5)
private abbrev e15943 : Expr := (Expr.pi e2532 e15942)
private abbrev e15937 : Expr := (Expr.app e15936 e7)
private abbrev e15938 : Expr := (Expr.app e15937 e5)
private abbrev e15939 : Expr := (Expr.pi e2532 e15938)
private abbrev e15940 : Expr := (Expr.pi e4940 e15939)
private abbrev e15867 : Expr := (Expr.app e15866 e2692)
private abbrev e2694 : Expr := (Expr.const 1102 [])
private abbrev e15439 : Expr := (Expr.app e2626 e4352)
private abbrev e15440 : Expr := (Expr.app e75 e15439)
private abbrev e15441 : Expr := (Expr.pi e4940 e15440)
private abbrev e15442 : Expr := (Expr.pi e1 e15441)
private abbrev e15950 : Expr := (Expr.app e2694 e4352)
private abbrev e15951 : Expr := (Expr.app e2527 e4352)
private abbrev e15958 : Expr := (Expr.app e15951 e4522)
private abbrev e15965 : Expr := (Expr.app e1313 e15958)
private abbrev e15966 : Expr := (Expr.app e15965 e4352)
private abbrev e15967 : Expr := (Expr.app e75 e15966)
private abbrev e15968 : Expr := (Expr.pi e4940 e15967)
private abbrev e15959 : Expr := (Expr.app e15950 e15958)
private abbrev e15963 : Expr := (Expr.app e15959 e4971)
private abbrev e15969 : Expr := (Expr.pi e15310 e15967)
private abbrev e15964 : Expr := (Expr.lam e15310 e15963)
private abbrev e15319 : Expr := (Expr.fvar 3 e15310)
private abbrev e15970 : Expr := (Expr.pi e4940 e15969)
private abbrev e15960 : Expr := (Expr.app e15959 e7)
private abbrev e15961 : Expr := (Expr.lam e15310 e15960)
private abbrev e15962 : Expr := (Expr.lam e4940 e15961)
private abbrev e15952 : Expr := (Expr.app e15951 e8)
private abbrev e15971 : Expr := (Expr.app e1313 e15952)
private abbrev e15972 : Expr := (Expr.app e15971 e4352)
private abbrev e15973 : Expr := (Expr.app e75 e15972)
private abbrev e15974 : Expr := (Expr.pi e2540 e15973)
private abbrev e15975 : Expr := (Expr.pi e4940 e15974)
private abbrev e15976 : Expr := (Expr.pi e1 e15975)
private abbrev e15953 : Expr := (Expr.app e15950 e15952)
private abbrev e15954 : Expr := (Expr.app e15953 e7)
private abbrev e15955 : Expr := (Expr.lam e2540 e15954)
private abbrev e15956 : Expr := (Expr.lam e4940 e15955)
private abbrev e15957 : Expr := (Expr.lam e1 e15956)
private abbrev e2696 : Expr := (Expr.app e2527 e127)
private abbrev e2697 : Expr := (Expr.app e2696 e8)
private abbrev e15977 : Expr := (Expr.app e1313 e2697)
private abbrev e15978 : Expr := (Expr.app e15977 e127)
private abbrev e15979 : Expr := (Expr.app e75 e15978)
private abbrev e15980 : Expr := (Expr.pi e2540 e15979)
private abbrev e15981 : Expr := (Expr.pi e333 e15980)
private abbrev e15982 : Expr := (Expr.pi e1 e15981)
private abbrev e15983 : Expr := (Expr.pi e1 e15982)
private abbrev e2695 : Expr := (Expr.app e2694 e127)
private abbrev e2698 : Expr := (Expr.app e2695 e2697)
private abbrev e2699 : Expr := (Expr.app e2698 e7)
private abbrev e2700 : Expr := (Expr.lam e2540 e2699)
private abbrev e2701 : Expr := (Expr.lam e333 e2700)
private abbrev e2702 : Expr := (Expr.lam e1 e2701)
private abbrev e2703 : Expr := (Expr.lam e1 e2702)
private abbrev e15999 : Expr := (Expr.app e15871 e6099)
private abbrev e15990 : Expr := (Expr.app e15899 e6099)
private abbrev e16000 : Expr := (Expr.app e15808 e6099)
private abbrev e16001 : Expr := (Expr.app e75 e16000)
private abbrev e16002 : Expr := (Expr.lam e15310 e16001)
private abbrev e16003 : Expr := (Expr.lam e4940 e16002)
private abbrev e16004 : Expr := (Expr.app e16003 e4971)
private abbrev e15995 : Expr := (Expr.app e15990 e4971)
private abbrev e16005 : Expr := (Expr.app e16002 e15319)
private abbrev e15998 : Expr := (Expr.app e15995 e15319)
private abbrev e16006 : Expr := (Expr.app e4392 e16000)
private abbrev e16007 : Expr := (Expr.app e4392 e15966)
private abbrev e16008 : Expr := (Expr.app e4397 e15966)
private abbrev e16009 : Expr := (Expr.app e4397 e16000)
private abbrev e16010 : Expr := (Expr.app e4406 e16000)
private abbrev e16011 : Expr := (Expr.app e4406 e15966)
private abbrev e16012 : Expr := (Expr.app e7715 e15958)
private abbrev e16013 : Expr := (Expr.app e16012 e4352)
private abbrev e16014 : Expr := (Expr.lam e15821 e2442)
private abbrev e16015 : Expr := (Expr.lam e7652 e16014)
private abbrev e16016 : Expr := (Expr.lam e0 e16015)
private abbrev e16017 : Expr := (Expr.lam e0 e16016)
private abbrev e16018 : Expr := (Expr.app e16017 e1)
private abbrev e16019 : Expr := (Expr.app e16018 e1)
private abbrev e16020 : Expr := (Expr.app e16019 e1)
private abbrev e16021 : Expr := (Expr.app e16020 e2666)
private abbrev e16022 : Expr := (Expr.app e16021 e4352)
private abbrev e16023 : Expr := (Expr.app e16022 e6099)
private abbrev e16024 : Expr := (Expr.lam e15828 e2442)
private abbrev e16025 : Expr := (Expr.lam e7652 e16024)
private abbrev e16026 : Expr := (Expr.lam e0 e16025)
private abbrev e16027 : Expr := (Expr.app e16026 e1)
private abbrev e16028 : Expr := (Expr.lam e15833 e2442)
private abbrev e16029 : Expr := (Expr.lam e7652 e16028)
private abbrev e16030 : Expr := (Expr.app e16029 e1)
private abbrev e16031 : Expr := (Expr.lam e15836 e2442)
private abbrev e16032 : Expr := (Expr.app e16031 e2666)
private abbrev e16033 : Expr := (Expr.proj 87 0 e2666)
private abbrev e16034 : Expr := (Expr.app e16033 e4352)
private abbrev e16035 : Expr := (Expr.app e16034 e6099)
private abbrev e16036 : Expr := (Expr.app e7727 e15958)
private abbrev e16037 : Expr := (Expr.app e16036 e4352)
private abbrev e16038 : Expr := (Expr.app e7762 e15958)
private abbrev e16039 : Expr := (Expr.app e7758 e15958)
private abbrev e16040 : Expr := (Expr.app e16039 e5)
private abbrev e16041 : Expr := (Expr.lam e1 e16040)
private abbrev e16042 : Expr := (Expr.app e16041 e4352)
private abbrev e16043 : Expr := (Expr.app e16039 e4352)
private abbrev e16044 : Expr := (Expr.const 88 [Level.zero,Level.zero,Level.zero])
private abbrev e16045 : Expr := (Expr.app e16044 e7)
private abbrev e16046 : Expr := (Expr.app e16045 e7)
private abbrev e16047 : Expr := (Expr.app e16046 e7)
private abbrev e16048 : Expr := (Expr.const 85 [Level.zero])
private abbrev e16049 : Expr := (Expr.app e16048 e127)
private abbrev e16050 : Expr := (Expr.app e16049 e8)
private abbrev e16051 : Expr := (Expr.app e16050 e7)
private abbrev e16052 : Expr := (Expr.app e16051 e5)
private abbrev e16053 : Expr := (Expr.lam e8 e16052)
private abbrev e16054 : Expr := (Expr.lam e7 e16053)
private abbrev e16055 : Expr := (Expr.app e16047 e16054)
private abbrev e16056 : Expr := (Expr.lam e15838 e16055)
private abbrev e16057 : Expr := (Expr.lam e0 e16056)
private abbrev e16058 : Expr := (Expr.app e16057 e1)
private abbrev e16059 : Expr := (Expr.app e16058 e2665)
private abbrev e16060 : Expr := (Expr.app e16044 e1)
private abbrev e16061 : Expr := (Expr.app e16060 e1)
private abbrev e16062 : Expr := (Expr.app e16061 e1)
private abbrev e16063 : Expr := (Expr.app e16048 e1)
private abbrev e16064 : Expr := (Expr.app e16063 e8)
private abbrev e16065 : Expr := (Expr.app e16064 e7)
private abbrev e16066 : Expr := (Expr.app e16065 e5)
private abbrev e16067 : Expr := (Expr.lam e1 e16066)
private abbrev e16068 : Expr := (Expr.lam e1 e16067)
private abbrev e16069 : Expr := (Expr.app e16062 e16068)
private abbrev e16070 : Expr := (Expr.lam e2491 e16069)
private abbrev e16071 : Expr := (Expr.app e16070 e2665)
private abbrev e16072 : Expr := (Expr.app e16063 e2665)
private abbrev e16073 : Expr := (Expr.app e16072 e7)
private abbrev e16074 : Expr := (Expr.app e16073 e5)
private abbrev e16075 : Expr := (Expr.lam e1 e16074)
private abbrev e16076 : Expr := (Expr.lam e1 e16075)
private abbrev e16077 : Expr := (Expr.app e16062 e16076)
private abbrev e16078 : Expr := (Expr.app e16076 e4352)
private abbrev e16079 : Expr := (Expr.app e16072 e4352)
private abbrev e16080 : Expr := (Expr.app e16079 e5)
private abbrev e16081 : Expr := (Expr.lam e1 e16080)
private abbrev e16082 : Expr := (Expr.app e16081 e6099)
private abbrev e16083 : Expr := (Expr.app e16079 e6099)
private abbrev e16084 : Expr := (Expr.lam e15838 e2467)
private abbrev e16085 : Expr := (Expr.lam e0 e16084)
private abbrev e16086 : Expr := (Expr.app e16085 e1)
private abbrev e16087 : Expr := (Expr.app e16086 e2665)
private abbrev e16088 : Expr := (Expr.app e16087 e4352)
private abbrev e16089 : Expr := (Expr.app e16088 e6099)
private abbrev e16090 : Expr := (Expr.app e7773 e15958)
private abbrev e16091 : Expr := (Expr.app e16090 e4352)
private abbrev e16092 : Expr := (Expr.app e7778 e15958)
private abbrev e16093 : Expr := (Expr.app e16092 e4352)
private abbrev e16094 : Expr := (Expr.lam e2491 e2467)
private abbrev e16095 : Expr := (Expr.app e16094 e2665)
private abbrev e16096 : Expr := (Expr.proj 82 0 e2665)
private abbrev e16097 : Expr := (Expr.app e16096 e4352)
private abbrev e16098 : Expr := (Expr.app e16097 e6099)
private abbrev e16099 : Expr := (Expr.app e15951 e6099)
private abbrev e16100 : Expr := (Expr.app e1309 e15958)
private abbrev e16101 : Expr := (Expr.app e16100 e4352)
private abbrev e16104 : Expr := (Expr.app e2523 e4352)
private abbrev e16105 : Expr := (Expr.lam e1 e16104)
private abbrev e16102 : Expr := (Expr.app e2526 e4352)
private abbrev e16106 : Expr := (Expr.app e16105 e6099)
private abbrev e16103 : Expr := (Expr.app e16102 e6099)
private abbrev e16107 : Expr := (Expr.app e1246 e6099)
private abbrev e16108 : Expr := (Expr.app e16107 e2522)
private abbrev e16109 : Expr := (Expr.app e16108 e4352)
private abbrev e16110 : Expr := (Expr.app e7803 e6099)
private abbrev e16111 : Expr := (Expr.app e16110 e2522)
private abbrev e16112 : Expr := (Expr.app e16111 e4352)
private abbrev e16113 : Expr := (Expr.app e7815 e6099)
private abbrev e16114 : Expr := (Expr.app e7810 e6099)
private abbrev e16115 : Expr := (Expr.app e16114 e5)
private abbrev e16116 : Expr := (Expr.proj 7 0 e16115)
private abbrev e16117 : Expr := (Expr.lam e7809 e16116)
private abbrev e16118 : Expr := (Expr.app e16117 e2522)
private abbrev e16119 : Expr := (Expr.app e16114 e2522)
private abbrev e16120 : Expr := (Expr.proj 7 0 e16119)
private abbrev e16121 : Expr := (Expr.app e16120 e4352)
private abbrev e16122 : Expr := (Expr.app e7856 e6099)
private abbrev e16123 : Expr := (Expr.app e16122 e2522)
private abbrev e16124 : Expr := (Expr.app e7883 e6099)
private abbrev e16125 : Expr := (Expr.app e7880 e6099)
private abbrev e16126 : Expr := (Expr.lam e7809 e16125)
private abbrev e16127 : Expr := (Expr.app e16126 e2522)
private abbrev e16128 : Expr := (Expr.app e2522 e612)
private abbrev e16129 : Expr := (Expr.app e16128 e7836)
private abbrev e16130 : Expr := (Expr.app e7866 e16129)
private abbrev e16131 : Expr := (Expr.app e16130 e7836)
private abbrev e16132 : Expr := (Expr.app e7863 e16131)
private abbrev e16133 : Expr := (Expr.app e2522 e33)
private abbrev e16134 : Expr := (Expr.app e16133 e5)
private abbrev e16135 : Expr := (Expr.app e7875 e16134)
private abbrev e16136 : Expr := (Expr.app e16135 e5)
private abbrev e16137 : Expr := (Expr.lam e7861 e16136)
private abbrev e16138 : Expr := (Expr.lam e1 e16137)
private abbrev e16139 : Expr := (Expr.app e16132 e16138)
private abbrev e16140 : Expr := (Expr.app e16139 e6099)
private abbrev e16141 : Expr := (Expr.app e7920 e16131)
private abbrev e16142 : Expr := (Expr.app e16141 e16138)
private abbrev e16143 : Expr := (Expr.app e16142 e4522)
private abbrev e16144 : Expr := (Expr.app e7935 e16131)
private abbrev e16145 : Expr := (Expr.app e16132 e7)
private abbrev e16146 : Expr := (Expr.app e16145 e5)
private abbrev e16147 : Expr := (Expr.app e521 e16146)
private abbrev e16148 : Expr := (Expr.lam e1 e16147)
private abbrev e16149 : Expr := (Expr.lam e7928 e16148)
private abbrev e16150 : Expr := (Expr.app e16149 e16138)
private abbrev e16151 : Expr := (Expr.app e16138 e5)
private abbrev e16152 : Expr := (Expr.app e16139 e5)
private abbrev e16153 : Expr := (Expr.app e16151 e16152)
private abbrev e16154 : Expr := (Expr.lam e1 e16153)
private abbrev e16155 : Expr := (Expr.app e16154 e4522)
private abbrev e16156 : Expr := (Expr.app e16138 e4522)
private abbrev e16157 : Expr := (Expr.app e16139 e4522)
private abbrev e16158 : Expr := (Expr.app e16156 e16157)
private abbrev e16159 : Expr := (Expr.app e1245 e4522)
private abbrev e16160 : Expr := (Expr.app e7826 e16159)
private abbrev e16161 : Expr := (Expr.app e1249 e4522)
private abbrev e16162 : Expr := (Expr.app e16160 e16161)
private abbrev e16163 : Expr := (Expr.app e1245 e6099)
private abbrev e16164 : Expr := (Expr.app e7833 e16163)
private abbrev e16165 : Expr := (Expr.app e16164 e16162)
private abbrev e16166 : Expr := (Expr.app e2522 e6099)
private abbrev e16167 : Expr := (Expr.app e16166 e5)
private abbrev e16168 : Expr := (Expr.app e16165 e16167)
private abbrev e16169 : Expr := (Expr.app e16168 e5)
private abbrev e16170 : Expr := (Expr.lam e16162 e16169)
private abbrev e16171 : Expr := (Expr.app e16170 e16157)
private abbrev e16172 : Expr := (Expr.app e16166 e16157)
private abbrev e16173 : Expr := (Expr.app e16165 e16172)
private abbrev e16174 : Expr := (Expr.app e16173 e16157)
private abbrev e16175 : Expr := (Expr.app e16172 e4352)
private abbrev e16176 : Expr := (Expr.app e2521 e6099)
private abbrev e16177 : Expr := (Expr.app e16176 e16157)
private abbrev e16178 : Expr := (Expr.app e16177 e4352)
private abbrev e16179 : Expr := (Expr.app e1249 e6099)
private abbrev e16180 : Expr := (Expr.app e2506 e6099)
private abbrev e16181 : Expr := (Expr.app e16180 e2510)
private abbrev e16182 : Expr := (Expr.app e16181 e2516)
private abbrev e16183 : Expr := (Expr.app e16182 e7)
private abbrev e16184 : Expr := (Expr.lam e1 e16183)
private abbrev e16185 : Expr := (Expr.lam e16179 e16184)
private abbrev e16186 : Expr := (Expr.app e16185 e16157)
private abbrev e16187 : Expr := (Expr.app e16182 e16157)
private abbrev e16188 : Expr := (Expr.lam e1 e16187)
private abbrev e16189 : Expr := (Expr.app e16188 e4352)
private abbrev e16190 : Expr := (Expr.app e2505 e4352)
private abbrev e16191 : Expr := (Expr.app e16190 e6099)
private abbrev e16192 : Expr := (Expr.app e16191 e2510)
private abbrev e16193 : Expr := (Expr.app e16192 e2516)
private abbrev e16194 : Expr := (Expr.app e16193 e16157)
private abbrev e7987 : Expr := (Expr.pi e1 e2359)
private abbrev e7989 : Expr := (Expr.app e7988 e1267)
private abbrev e7990 : Expr := (Expr.app e7989 e8)
private abbrev e7991 : Expr := (Expr.app e7990 e1270)
private abbrev e7992 : Expr := (Expr.app e7991 e1274)
private abbrev e7993 : Expr := (Expr.lam e1258 e7992)
private abbrev e16195 : Expr := (Expr.lam e2495 e7993)
private abbrev e16196 : Expr := (Expr.lam e1 e16195)
private abbrev e16197 : Expr := (Expr.lam e1 e16196)
private abbrev e16198 : Expr := (Expr.lam e7987 e16197)
private abbrev e16199 : Expr := (Expr.app e16198 e1284)
private abbrev e16200 : Expr := (Expr.app e16199 e4352)
private abbrev e16201 : Expr := (Expr.app e16200 e6099)
private abbrev e16202 : Expr := (Expr.app e16201 e2510)
private abbrev e16203 : Expr := (Expr.app e16202 e2516)
private abbrev e16204 : Expr := (Expr.app e16203 e16157)
private abbrev e8004 : Expr := (Expr.app e1284 e5)
private abbrev e16205 : Expr := (Expr.app e8004 e74)
private abbrev e16206 : Expr := (Expr.pi e1 e16205)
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
private abbrev e16207 : Expr := (Expr.lam e16206 e8018)
private abbrev e16208 : Expr := (Expr.lam e1 e16207)
private abbrev e16209 : Expr := (Expr.lam e1 e16208)
private abbrev e16210 : Expr := (Expr.app e16209 e4352)
private abbrev e8027 : Expr := (Expr.app e8026 e8)
private abbrev e8028 : Expr := (Expr.app e7 e4352)
private abbrev e8029 : Expr := (Expr.app e8027 e8028)
private abbrev e8030 : Expr := (Expr.app e8028 e5)
private abbrev e8031 : Expr := (Expr.lam e1 e8030)
private abbrev e8032 : Expr := (Expr.app e8029 e8031)
private abbrev e8033 : Expr := (Expr.lam e8010 e8032)
private abbrev e16211 : Expr := (Expr.lam e16206 e8033)
private abbrev e16212 : Expr := (Expr.lam e1 e16211)
private abbrev e16213 : Expr := (Expr.app e16212 e6099)
private abbrev e16214 : Expr := (Expr.app e8026 e6099)
private abbrev e16215 : Expr := (Expr.app e16214 e8028)
private abbrev e16216 : Expr := (Expr.app e16215 e8031)
private abbrev e16217 : Expr := (Expr.lam e8010 e16216)
private abbrev e16218 : Expr := (Expr.lam e16206 e16217)
private abbrev e16219 : Expr := (Expr.app e16218 e2510)
private abbrev e16220 : Expr := (Expr.app e2510 e4352)
private abbrev e16221 : Expr := (Expr.app e16214 e16220)
private abbrev e16222 : Expr := (Expr.app e16221 e8031)
private abbrev e16223 : Expr := (Expr.lam e8010 e16222)
private abbrev e16224 : Expr := (Expr.app e16223 e2516)
private abbrev e16225 : Expr := (Expr.app e2516 e4352)
private abbrev e16226 : Expr := (Expr.app e16225 e5)
private abbrev e16227 : Expr := (Expr.lam e1 e16226)
private abbrev e16228 : Expr := (Expr.app e16221 e16227)
private abbrev e16229 : Expr := (Expr.app e16228 e16157)
private abbrev e16230 : Expr := (Expr.app e8060 e6099)
private abbrev e16231 : Expr := (Expr.app e16230 e16220)
private abbrev e16232 : Expr := (Expr.app e16231 e16227)
private abbrev e16233 : Expr := (Expr.app e16232 e16157)
private abbrev e16234 : Expr := (Expr.app e8077 e6099)
private abbrev e16235 : Expr := (Expr.app e8073 e6099)
private abbrev e16236 : Expr := (Expr.lam e8067 e16235)
private abbrev e16237 : Expr := (Expr.lam e8065 e16236)
private abbrev e16238 : Expr := (Expr.app e16237 e16220)
private abbrev e16239 : Expr := (Expr.app e8068 e16220)
private abbrev e16240 : Expr := (Expr.app e16239 e8072)
private abbrev e16241 : Expr := (Expr.app e16240 e6099)
private abbrev e16242 : Expr := (Expr.lam e8067 e16241)
private abbrev e16243 : Expr := (Expr.app e16242 e16227)
private abbrev e16244 : Expr := (Expr.app e16227 e7)
private abbrev e16245 : Expr := (Expr.lam e8070 e16244)
private abbrev e16246 : Expr := (Expr.lam e1 e16245)
private abbrev e16247 : Expr := (Expr.app e16239 e16246)
private abbrev e16248 : Expr := (Expr.app e16247 e6099)
private abbrev e16249 : Expr := (Expr.app e8093 e16220)
private abbrev e16250 : Expr := (Expr.app e16249 e16246)
private abbrev e16251 : Expr := (Expr.app e16250 e4522)
private abbrev e16252 : Expr := (Expr.app e8106 e16220)
private abbrev e16253 : Expr := (Expr.app e16239 e7)
private abbrev e16254 : Expr := (Expr.app e16253 e5)
private abbrev e16255 : Expr := (Expr.app e521 e16254)
private abbrev e16256 : Expr := (Expr.lam e1 e16255)
private abbrev e16257 : Expr := (Expr.lam e8099 e16256)
private abbrev e16258 : Expr := (Expr.app e16257 e16246)
private abbrev e16259 : Expr := (Expr.app e16246 e5)
private abbrev e16260 : Expr := (Expr.app e16247 e5)
private abbrev e16261 : Expr := (Expr.app e16259 e16260)
private abbrev e16262 : Expr := (Expr.lam e1 e16261)
private abbrev e16263 : Expr := (Expr.app e16262 e4522)
private abbrev e16264 : Expr := (Expr.app e16246 e4522)
private abbrev e16265 : Expr := (Expr.app e16247 e4522)
private abbrev e16266 : Expr := (Expr.app e16264 e16265)
private abbrev e16267 : Expr := (Expr.app e8025 e4522)
private abbrev e16268 : Expr := (Expr.app e16227 e4522)
private abbrev e16269 : Expr := (Expr.lam e16267 e16268)
private abbrev e16270 : Expr := (Expr.app e16269 e16265)
private abbrev e16271 : Expr := (Expr.app e16225 e4522)
private abbrev e8127 : Expr := (Expr.app e1293 e4352)
private abbrev e16272 : Expr := (Expr.app e1309 e8127)
private abbrev e16273 : Expr := (Expr.app e16272 e4352)
private abbrev e16274 : Expr := (Expr.lam e1292 e16273)
private abbrev e16275 : Expr := (Expr.lam e1 e16274)
private abbrev e16276 : Expr := (Expr.app e16275 e4522)
private abbrev e16277 : Expr := (Expr.lam e16179 e16273)
private abbrev e16278 : Expr := (Expr.app e16277 e16157)
private abbrev e16279 : Expr := (Expr.proj 7 0 e16157)
private abbrev e16280 : Expr := (Expr.app e16279 e4352)
private abbrev e16281 : Expr := (Expr.app e1309 e16280)
private abbrev e16282 : Expr := (Expr.app e16281 e4352)
private abbrev e16284 : Expr := (Expr.app e16105 e4522)
private abbrev e16283 : Expr := (Expr.app e16102 e4522)
private abbrev e16285 : Expr := (Expr.app e1246 e4522)
private abbrev e16286 : Expr := (Expr.app e16285 e2522)
private abbrev e16287 : Expr := (Expr.app e16286 e4352)
private abbrev e16288 : Expr := (Expr.app e7803 e4522)
private abbrev e16289 : Expr := (Expr.app e16288 e2522)
private abbrev e16290 : Expr := (Expr.app e16289 e4352)
private abbrev e16291 : Expr := (Expr.app e7815 e4522)
private abbrev e16292 : Expr := (Expr.app e7810 e4522)
private abbrev e16293 : Expr := (Expr.app e16292 e5)
private abbrev e16294 : Expr := (Expr.proj 7 0 e16293)
private abbrev e16295 : Expr := (Expr.lam e7809 e16294)
private abbrev e16296 : Expr := (Expr.app e16295 e2522)
private abbrev e16297 : Expr := (Expr.app e16292 e2522)
private abbrev e16298 : Expr := (Expr.proj 7 0 e16297)
private abbrev e16299 : Expr := (Expr.app e16298 e4352)
private abbrev e16300 : Expr := (Expr.app e7856 e4522)
private abbrev e16301 : Expr := (Expr.app e16300 e2522)
private abbrev e16302 : Expr := (Expr.app e7883 e4522)
private abbrev e16303 : Expr := (Expr.app e7880 e4522)
private abbrev e16304 : Expr := (Expr.lam e7809 e16303)
private abbrev e16305 : Expr := (Expr.app e16304 e2522)
private abbrev e15996 : Expr := (Expr.app e15995 e5)
private abbrev e15997 : Expr := (Expr.pi e15310 e15996)
private abbrev e15991 : Expr := (Expr.app e15990 e7)
private abbrev e15992 : Expr := (Expr.app e15991 e5)
private abbrev e15993 : Expr := (Expr.pi e15310 e15992)
private abbrev e15994 : Expr := (Expr.pi e4940 e15993)
private abbrev e15984 : Expr := (Expr.app e15899 e100)
private abbrev e15985 : Expr := (Expr.app e15984 e7)
private abbrev e15986 : Expr := (Expr.app e15985 e5)
private abbrev e15987 : Expr := (Expr.pi e2540 e15986)
private abbrev e15988 : Expr := (Expr.pi e4940 e15987)
private abbrev e15989 : Expr := (Expr.pi e1 e15988)
private abbrev e15868 : Expr := (Expr.app e15867 e2703)
private abbrev e16306 : Expr := (Expr.app e15915 e5)
private abbrev e16307 : Expr := (Expr.pi e8782 e16306)
private abbrev e15862 : Expr := (Expr.app e15861 e5)
private abbrev e15863 : Expr := (Expr.app e15862 e2692)
private abbrev e15864 : Expr := (Expr.app e15863 e2703)
private abbrev e15865 : Expr := (Expr.lam e8782 e15864)
private abbrev e16308 : Expr := (Expr.app e15908 e7)
private abbrev e16309 : Expr := (Expr.app e16308 e5)
private abbrev e16310 : Expr := (Expr.pi e8782 e16309)
private abbrev e16311 : Expr := (Expr.pi e4940 e16310)
private abbrev e15855 : Expr := (Expr.app e15854 e7)
private abbrev e15856 : Expr := (Expr.app e15855 e5)
private abbrev e15857 : Expr := (Expr.app e15856 e2692)
private abbrev e15858 : Expr := (Expr.app e15857 e2703)
private abbrev e15859 : Expr := (Expr.lam e8782 e15858)
private abbrev e15860 : Expr := (Expr.lam e4940 e15859)
private abbrev e16312 : Expr := (Expr.app e15899 e8)
private abbrev e16313 : Expr := (Expr.app e16312 e7)
private abbrev e16314 : Expr := (Expr.app e16313 e5)
private abbrev e16315 : Expr := (Expr.pi e333 e16314)
private abbrev e16316 : Expr := (Expr.pi e4940 e16315)
private abbrev e16317 : Expr := (Expr.pi e1 e16316)
private abbrev e15846 : Expr := (Expr.app e15845 e8)
private abbrev e15847 : Expr := (Expr.app e15846 e7)
private abbrev e15848 : Expr := (Expr.app e15847 e5)
private abbrev e15849 : Expr := (Expr.app e15848 e2692)
private abbrev e15850 : Expr := (Expr.app e15849 e2703)
private abbrev e15851 : Expr := (Expr.lam e333 e15850)
private abbrev e15852 : Expr := (Expr.lam e4940 e15851)
private abbrev e15853 : Expr := (Expr.lam e1 e15852)
private abbrev e16318 : Expr := (Expr.app e15881 e8)
private abbrev e16319 : Expr := (Expr.app e16318 e7)
private abbrev e16320 : Expr := (Expr.app e16319 e5)
private abbrev e16321 : Expr := (Expr.pi e333 e16320)
private abbrev e16322 : Expr := (Expr.pi e333 e16321)
private abbrev e16323 : Expr := (Expr.pi e1 e16322)
private abbrev e16324 : Expr := (Expr.pi e1 e16323)
private abbrev e2681 : Expr := (Expr.app e2680 e127)
private abbrev e2682 : Expr := (Expr.app e2681 e8)
private abbrev e2683 : Expr := (Expr.app e2682 e7)
private abbrev e2684 : Expr := (Expr.app e2683 e5)
private abbrev e2693 : Expr := (Expr.app e2684 e2692)
private abbrev e2704 : Expr := (Expr.app e2693 e2703)
private abbrev e2705 : Expr := (Expr.lam e333 e2704)
private abbrev e2706 : Expr := (Expr.lam e333 e2705)
private abbrev e2707 : Expr := (Expr.lam e1 e2706)
private abbrev e2708 : Expr := (Expr.lam e1 e2707)
private abbrev e16325 : Expr := (Expr.app e15871 e4522)
private abbrev e16326 : Expr := (Expr.app e15873 e4971)
private abbrev e16327 : Expr := (Expr.app e15872 e10741)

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
  c35 : G.1.constType 990 0 e395 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  c70 : G.1.constType 100 3 e1120 0
  c71 : G.1.constType 81 1 e1103 0
  c73 : G.1.constType 101 1 e1137 0
  c76 : G.1.constType 95 1 e1154 0
  c77 : G.1.constType 96 0 e1171 0
  c80 : G.1.constType 14 1 e1187 0
  c81 : G.1.constType 13 1 e1193 0
  c96 : G.1.constType 156 1 e1523 0
  c144 : G.1.constType 90 3 e2441 0
  c148 : G.1.constType 85 1 e2466 0
  c149 : G.1.constType 91 1 e2475 0
  c150 : G.1.constType 86 0 e2491 0
  c151 : G.1.constType 35 0 e1179 0
  c152 : G.1.constType 34 0 e1252 0
  c153 : G.1.constType 40 1 e2499 0
  c154 : G.1.constType 1103 0 e2559 0
  c156 : G.1.constType 1102 0 e2631 0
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
  v80 : G.1.constValue 14 e1243 0
  v81 : G.1.constValue 13 e1235 0
  v144 : G.1.constValue 90 e2446 0
  v148 : G.1.constValue 85 e2469 0
  v149 : G.1.constValue 91 e2489 0
  v150 : G.1.constValue 86 e2528 0
  v151 : G.1.constValue 35 e2526 0
  v152 : G.1.constValue 34 e2521 0
  v153 : G.1.constValue 40 e2503 0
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
  elim79 : G.1.eliminator 50 = false
  plain80 : G.1.natOpClass 14 = 0
  elim80 : G.1.eliminator 14 = false
  plain81 : G.1.natOpClass 13 = 0
  elim81 : G.1.eliminator 13 = false
  plain144 : G.1.natOpClass 90 = 0
  elim144 : G.1.eliminator 90 = false
  plain148 : G.1.natOpClass 85 = 0
  elim148 : G.1.eliminator 85 = false
  plain149 : G.1.natOpClass 91 = 0
  elim149 : G.1.eliminator 91 = false
  plain150 : G.1.natOpClass 86 = 0
  elim150 : G.1.eliminator 86 = false
  plain152 : G.1.natOpClass 34 = 0
  elim152 : G.1.eliminator 34 = false
  plain153 : G.1.natOpClass 40 = 0
  elim153 : G.1.eliminator 40 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  hmul : NatWitnessHMul.Slots G
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  mul : NatWitnessMul.Slots G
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
  class151 : G.1.natOpClass 35 = 3
  recKind53 : G.1.kind 3 = .recursorSlot
  recPrivate53 : G.1.slotPrivate 3 = false
  recData53 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  elimSucc : G.1.eliminator 2 = false
  notCtor31417 : G.1.kind 13 ≠ .ctorSlot
  notCtor31420 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e7988 e8059 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e644 e625 e8059 rfl s.plain52 s.elim52 s.v52 s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h10385 (s : Reads G) : Core.Red G.1 G.2 e8026 e8060 :=
  baseFull (.red_app e7988 e8059 e8025 (h10384 s) ⟨by decide, by decide⟩)

private theorem h10417 (s : Reads G) : Core.Red G.1 G.2 e8060 e8077 :=
  baseFull (.red_beta e2359 e8058 e8025 e8077 (by exact plugCorrect [e8025] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h10487 (s : Reads G) : Core.Red G.1 G.2 e8093 e8106 :=
  baseFull (.red_beta e2359 e7918 e8025 e8106 (by exact plugCorrect [e8025] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11526 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4522 true :=
  baseFull (.stuck_fvar e4522 e1 1 [] (by decide) (Spine.spine_head e4522 (fun _ _ h => nomatch h)))

private theorem h11527 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6099 false :=
  baseFull (.stuck_succ 2 e4522 e4522 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h11526 s))

private theorem h11528 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6099 e4522 :=
  baseFull (.nat_safe_stuck e32 e4522 (h11527 s) ⟨by decide, by decide⟩)

private theorem h12419 (s : Reads G) : Core.Check G.1 G.2 e8782 e9 :=
  baseFull (.check_app e75 e4522 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h19270 (s : Reads G) : Core.Check G.1 G.2 e10741 e8782 :=
  baseFull (.check_fvar 3 e8782 ⟨by decide, by decide⟩)

private theorem h22823 (s : Reads G) : Core.Infer G.1 G.2 e4522 e1 :=
  baseFull (.infer_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h28398 (s : Reads G) : Core.Check G.1 G.2 e2527 e1179 :=
  baseFull (.check_const 35 0 0 [] e1179 e1179 rfl s.c151 (by lv) ⟨by decide, by decide⟩)

private theorem h28529 (s : Reads G) : Core.Check G.1 G.2 e2532 e9 :=
  baseFull (.check_app e75 e612 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29142 (s : Reads G) : Core.Check G.1 G.2 e15310 e9 :=
  baseFull (.check_app e75 e6099 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29639 (s : Reads G) : Core.Check G.1 G.2 e1578 e15507 :=
  baseFull (.check_const 156 1 0 [Level.zero] e1523 e15507 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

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

private theorem h30395 (s : Reads G) : Core.Check G.1 G.2 e2659 e15825 :=
  baseFull (.check_const 90 3 0 [Level.zero,Level.zero,Level.zero] e2441 e15825 rfl s.c144 (by lv) ⟨by decide, by decide⟩)

private theorem h30403 (s : Reads G) : Core.Check G.1 G.2 e2660 e15831 :=
  baseFull (.check_app e2659 e1 e15825 e0 e15824 e0 e15831 (h30395 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e15824 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30409 (s : Reads G) : Core.Check G.1 G.2 e2661 e15835 :=
  baseFull (.check_app e2660 e1 e15831 e0 e15830 e0 e15835 (h30403 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e15830 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30413 (s : Reads G) : Core.Check G.1 G.2 e2662 e15837 :=
  baseFull (.check_app e2661 e1 e15835 e7652 e15834 e0 e15837 (h30409 s) (.inl rfl) (h1 s) (fun _ => h9593 s) (by exact plugCorrect [e1] rfl e15834 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30421 (s : Reads G) : Core.Check G.1 G.2 e2663 e15843 :=
  baseFull (.check_const 91 1 0 [Level.zero] e2475 e15843 rfl s.c149 (by lv) ⟨by decide, by decide⟩)

private theorem h30429 (s : Reads G) : Core.Check G.1 G.2 e2664 e15844 :=
  baseFull (.check_app e2663 e1 e15843 e0 e15842 e0 e15844 (h30421 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e15842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30431 (s : Reads G) : Core.Check G.1 G.2 e2665 e2491 :=
  baseFull (.check_const 86 0 0 [] e2491 e2491 rfl s.c150 (by lv) ⟨by decide, by decide⟩)

private theorem h30433 (s : Reads G) : Core.Check G.1 G.2 e2666 e15836 :=
  baseFull (.check_app e2664 e2665 e15844 e2491 e15836 e2491 e15836 (h30429 s) (.inl rfl) (h30431 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2665] rfl e15836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30435 (s : Reads G) : Core.Check G.1 G.2 e2667 e1179 :=
  baseFull (.check_app e2662 e2666 e15837 e15836 e1179 e15836 e1179 (h30413 s) (.inl rfl) (h30433 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2666] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30436 (s : Reads G) : Core.Check G.1 G.2 e15808 e31 :=
  baseFull (.check_app e2667 e4352 e1179 e1 e31 e1 e31 (h30435 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30437 (s : Reads G) : Core.Check G.1 G.2 e15814 e1 :=
  baseFull (.check_app e15808 e4522 e31 e1 e1 e1 e1 (h30436 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30439 (s : Reads G) : Core.Check G.1 G.2 e15815 e9 :=
  baseFull (.check_app e75 e15814 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h30437 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15814] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30440 (s : Reads G) : Core.Check G.1 G.2 e15816 e9 :=
  baseFull (.check_pi e8782 e15815 e15815 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e8793] rfl e15815 0 (by decide)) (h12419 s) (.inl rfl) (h30439 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30441 (s : Reads G) : Core.Check G.1 G.2 e15817 e9 :=
  baseFull (.check_pi e4940 e15816 e15816 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15816 0 (by decide)) (h1900 s) (.inl rfl) (h30440 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30442 (s : Reads G) : Core.Check G.1 G.2 e15813 e9 :=
  baseFull (.check_pi e1 e15812 e15817 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e15812 0 (by decide)) (h1 s) (.inl rfl) (h30441 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30443 (s : Reads G) : Core.Check G.1 G.2 e2674 e9 :=
  baseFull (.check_pi e1 e2673 e15813 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2673 0 (by decide)) (h1 s) (.inl rfl) (h30442 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h30484 (s : Reads G) : Core.Check G.1 G.2 e2675 e2559 :=
  baseFull (.check_const 1103 0 0 [] e2559 e2559 rfl s.c154 (by lv) ⟨by decide, by decide⟩)

private theorem h30491 (s : Reads G) : Core.Check G.1 G.2 e15872 e13267 :=
  baseFull (.check_lam e8782 e15815 e15815 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e8793] rfl e15815 0 (by decide)) (h12419 s) (.inl rfl) (h30439 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30493 (s : Reads G) : Core.Check G.1 G.2 e15873 e15037 :=
  baseFull (.check_lam e4940 e15872 e15872 e13267 e13267 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15872 0 (by decide)) (h1900 s) (.inl rfl) (h30491 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30497 (s : Reads G) : Core.Check G.1 G.2 e15871 e15036 :=
  baseFull (.check_lam e1 e15870 e15873 e15037 e15035 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15870 0 (by decide)) (h1 s) (.inl rfl) (h30493 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30501 (s : Reads G) : Core.Check G.1 G.2 e2679 e2531 :=
  baseFull (.check_lam e1 e2678 e15871 e15036 e2530 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2678 0 (by decide)) (h1 s) (.inl rfl) (h30497 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30554 (s : Reads G) : Core.Check G.1 G.2 e2680 e15898 :=
  baseFull (.check_app e2675 e2679 e2559 e2531 e2558 e2531 e15898 (h30484 s) (.inl rfl) (h30501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2679] rfl e2558 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30567 (s : Reads G) : Core.Check G.1 G.2 e15845 e15907 :=
  baseFull (.check_app e2680 e4352 e15898 e1 e15897 e1 e15907 (h30554 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e15897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30578 (s : Reads G) : Core.Check G.1 G.2 e15854 e15914 :=
  baseFull (.check_app e15845 e4522 e15907 e1 e15906 e1 e15914 (h30567 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e15906 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30589 (s : Reads G) : Core.Check G.1 G.2 e15861 e15919 :=
  baseFull (.check_app e15854 e4971 e15914 e4940 e15913 e4940 e15919 (h30578 s) (.inl rfl) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e15913 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30596 (s : Reads G) : Core.Check G.1 G.2 e15866 e15922 :=
  baseFull (.check_app e15861 e10741 e15919 e8782 e15918 e8782 e15922 (h30589 s) (.inl rfl) (h19270 s) (fun h => (h rfl).elim) (by exact plugCorrect [e10741] rfl e15918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30611 (s : Reads G) : Core.Check G.1 G.2 e15923 e1 :=
  baseFull (.check_app e15808 e612 e31 e1 e1 e1 e1 (h30436 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30613 (s : Reads G) : Core.Check G.1 G.2 e15924 e9 :=
  baseFull (.check_app e75 e15923 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h30611 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15923] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30618 (s : Reads G) : Core.Check G.1 G.2 e15925 e15930 :=
  baseFull (.check_app e1578 e15924 e15507 e9 e1522 e9 e15930 (h29639 s) (.inl rfl) (h30613 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15924] rfl e1522 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30620 (s : Reads G) : Core.Check G.1 G.2 e15929 e15924 :=
  baseFull (.check_app e15925 e15505 e15930 e190 e15924 e190 e15924 (h30618 s) (.inl rfl) (h29688 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15505] rfl e15924 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30622 (s : Reads G) : Core.Check G.1 G.2 e15927 e15931 :=
  baseFull (.check_lam e2532 e15926 e15929 e15924 e15924 e9 1 Level.zero (by decide) (by exact plugCorrect [e15504] rfl e15926 0 (by decide)) (h28529 s) (.inl rfl) (h30620 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30624 (s : Reads G) : Core.Check G.1 G.2 e15928 e15932 :=
  baseFull (.check_lam e4940 e15927 e15927 e15931 e15931 e9 1 Level.zero (by decide) (by exact plugCorrect [e14462] rfl e15927 0 (by decide)) (h1900 s) (.inl rfl) (h30622 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30632 (s : Reads G) : Core.Check G.1 G.2 e2692 e15935 :=
  baseFull (.check_lam e1 e2691 e15928 e15932 e15934 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2691 0 (by decide)) (h1 s) (.inl rfl) (h30624 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30652 (s : Reads G) : Core.Red G.1 G.2 e15899 e15871 :=
  baseFull (.red_beta e1 e2678 e4352 e15871 (by exact plugCorrect [e4352] rfl e2678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30653 (s : Reads G) : Core.Red G.1 G.2 e15936 e15945 :=
  baseFull (.red_app e15899 e15871 e612 (h30652 s) ⟨by decide, by decide⟩)

private theorem h30660 (s : Reads G) : Core.Red G.1 G.2 e15945 e15947 :=
  baseFull (.red_beta e1 e15870 e612 e15947 (by exact plugCorrect [e612] rfl e15870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30661 (s : Reads G) : Core.Red G.1 G.2 e15936 e15947 :=
  baseFull (.red_trans e15936 e15945 e15947 (h30653 s) (h30660 s) ⟨by decide, by decide⟩)

private theorem h30662 (s : Reads G) : Core.Red G.1 G.2 e15941 e15948 :=
  baseFull (.red_app e15936 e15947 e14462 (h30661 s) ⟨by decide, by decide⟩)

private theorem h30664 (s : Reads G) : Core.Red G.1 G.2 e15948 e15946 :=
  baseFull (.red_beta e4940 e15946 e14462 e15946 (by exact plugCorrect [e14462] rfl e15946 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30665 (s : Reads G) : Core.Red G.1 G.2 e15941 e15946 :=
  baseFull (.red_trans e15941 e15948 e15946 (h30662 s) (h30664 s) ⟨by decide, by decide⟩)

private theorem h30666 (s : Reads G) : Core.Red G.1 G.2 e15944 e15949 :=
  baseFull (.red_app e15941 e15946 e15306 (h30665 s) ⟨by decide, by decide⟩)

private theorem h30667 (s : Reads G) : Core.Red G.1 G.2 e15949 e15924 :=
  baseFull (.red_beta e2532 e15924 e15306 e15924 (by exact plugCorrect [e15306] rfl e15924 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30668 (s : Reads G) : Core.Red G.1 G.2 e15944 e15924 :=
  baseFull (.red_trans e15944 e15949 e15924 (h30666 s) (h30667 s) ⟨by decide, by decide⟩)

private theorem h30671 (s : Reads G) : Core.DefEq G.1 G.2 e15944 e15924 true :=
  baseFull (.defeq_red e15944 e15924 e15924 true true false (h30668 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e74,e15923]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30672 (s : Reads G) : Core.DefEq G.1 G.2 e15924 e15944 true :=
  baseFull (.defeq_symm e15924 e15944 true true (h30671 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h30673 (s : Reads G) : Core.DefEq G.1 G.2 e15931 e15943 true :=
  baseFull (.defeq_pi e2532 e2532 e15924 e15942 e15924 e15944 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15306] rfl e15924 0 (by decide)) (by exact plugCorrect [e15306] rfl e15942 0 (by decide)) (fun _ => h30672 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30674 (s : Reads G) : Core.DefEq G.1 G.2 e15932 e15940 true :=
  baseFull (.defeq_pi e4940 e4940 e15931 e15939 e15931 e15943 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14462] rfl e15931 0 (by decide)) (by exact plugCorrect [e14462] rfl e15939 0 (by decide)) (fun _ => h30673 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30675 (s : Reads G) : Core.DefEq G.1 G.2 e15935 e15880 true :=
  baseFull (.defeq_pi e1 e1 e15934 e15879 e15932 e15940 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e15934 0 (by decide)) (by exact plugCorrect [e4352] rfl e15879 0 (by decide)) (fun _ => h30674 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h30677 (s : Reads G) : Core.Check G.1 G.2 e15867 e15921 :=
  baseFull (.check_app e15866 e2692 e15922 e15880 e15921 e15935 e15921 (h30596 s) (.inl rfl) (h30632 s) (fun _ => h30675 s) (by exact plugCorrect [e2692] rfl e15921 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30702 (s : Reads G) : Core.Check G.1 G.2 e2694 e2631 :=
  baseFull (.check_const 1102 0 0 [] e2631 e2631 rfl s.c156 (by lv) ⟨by decide, by decide⟩)

private theorem h30703 (s : Reads G) : Core.Check G.1 G.2 e15950 e15442 :=
  baseFull (.check_app e2694 e4352 e2631 e1 e2630 e1 e15442 (h30702 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e2630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30704 (s : Reads G) : Core.Check G.1 G.2 e15951 e31 :=
  baseFull (.check_app e2527 e4352 e1179 e1 e31 e1 e31 (h28398 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30705 (s : Reads G) : Core.Check G.1 G.2 e15958 e1 :=
  baseFull (.check_app e15951 e4522 e31 e1 e1 e1 e1 (h30704 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30716 (s : Reads G) : Core.Check G.1 G.2 e15959 e15968 :=
  baseFull (.check_app e15950 e15958 e15442 e1 e15441 e1 e15968 (h30703 s) (.inl rfl) (h30705 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15958] rfl e15441 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30718 (s : Reads G) : Core.Check G.1 G.2 e15963 e15967 :=
  baseFull (.check_app e15959 e4971 e15968 e4940 e15967 e4940 e15967 (h30716 s) (.inl rfl) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e15967 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30720 (s : Reads G) : Core.Check G.1 G.2 e15964 e15969 :=
  baseFull (.check_lam e15310 e15963 e15963 e15967 e15967 e9 3 Level.zero (by decide) (by exact plugCorrect [e15319] rfl e15963 0 (by decide)) (h29142 s) (.inl rfl) (h30718 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30722 (s : Reads G) : Core.Check G.1 G.2 e15962 e15970 :=
  baseFull (.check_lam e4940 e15961 e15964 e15969 e15969 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15961 0 (by decide)) (h1900 s) (.inl rfl) (h30720 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30732 (s : Reads G) : Core.Check G.1 G.2 e15957 e15976 :=
  baseFull (.check_lam e1 e15956 e15962 e15970 e15975 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15956 0 (by decide)) (h1 s) (.inl rfl) (h30722 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30744 (s : Reads G) : Core.Check G.1 G.2 e2703 e15983 :=
  baseFull (.check_lam e1 e2702 e15957 e15976 e15982 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2702 0 (by decide)) (h1 s) (.inl rfl) (h30732 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h30781 (s : Reads G) : Core.Red G.1 G.2 e15990 e15999 :=
  baseFull (.red_app e15899 e15871 e6099 (h30652 s) ⟨by decide, by decide⟩)

private theorem h30789 (s : Reads G) : Core.Red G.1 G.2 e15999 e16003 :=
  baseFull (.red_beta e1 e15870 e6099 e16003 (by exact plugCorrect [e6099] rfl e15870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30790 (s : Reads G) : Core.Red G.1 G.2 e15990 e16003 :=
  baseFull (.red_trans e15990 e15999 e16003 (h30781 s) (h30789 s) ⟨by decide, by decide⟩)

private theorem h30791 (s : Reads G) : Core.Red G.1 G.2 e15995 e16004 :=
  baseFull (.red_app e15990 e16003 e4971 (h30790 s) ⟨by decide, by decide⟩)

private theorem h30793 (s : Reads G) : Core.Red G.1 G.2 e16004 e16002 :=
  baseFull (.red_beta e4940 e16002 e4971 e16002 (by exact plugCorrect [e4971] rfl e16002 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30794 (s : Reads G) : Core.Red G.1 G.2 e15995 e16002 :=
  baseFull (.red_trans e15995 e16004 e16002 (h30791 s) (h30793 s) ⟨by decide, by decide⟩)

private theorem h30795 (s : Reads G) : Core.Red G.1 G.2 e15998 e16005 :=
  baseFull (.red_app e15995 e16002 e15319 (h30794 s) ⟨by decide, by decide⟩)

private theorem h30797 (s : Reads G) : Core.Red G.1 G.2 e16005 e16001 :=
  baseFull (.red_beta e15310 e16001 e15319 e16001 (by exact plugCorrect [e15319] rfl e16001 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30798 (s : Reads G) : Core.Red G.1 G.2 e15998 e16001 :=
  baseFull (.red_trans e15998 e16005 e16001 (h30795 s) (h30797 s) ⟨by decide, by decide⟩)

private theorem h30799 (s : Reads G) : Core.Red G.1 G.2 e16001 e16006 :=
  baseFull (.red_app e75 e4392 e16000 (h140 s) ⟨by decide, by decide⟩)

private theorem h30800 (s : Reads G) : Core.Red G.1 G.2 e15967 e16007 :=
  baseFull (.red_app e75 e4392 e15966 (h140 s) ⟨by decide, by decide⟩)

private theorem h30801 (s : Reads G) : Core.Red G.1 G.2 e16007 e16008 :=
  baseFull (.red_app e4392 e4397 e15966 (h151 s) ⟨by decide, by decide⟩)

private theorem h30802 (s : Reads G) : Core.Red G.1 G.2 e16006 e16009 :=
  baseFull (.red_app e4392 e4397 e16000 (h151 s) ⟨by decide, by decide⟩)

private theorem h30803 (s : Reads G) : Core.Red G.1 G.2 e16009 e16010 :=
  baseFull (.red_app e4397 e4406 e16000 (h184 s) ⟨by decide, by decide⟩)

private theorem h30804 (s : Reads G) : Core.Red G.1 G.2 e16008 e16011 :=
  baseFull (.red_app e4397 e4406 e15966 (h184 s) ⟨by decide, by decide⟩)

private theorem h30805 (s : Reads G) : Core.Red G.1 G.2 e15965 e16012 :=
  baseFull (.red_app e1313 e7715 e15958 (h9689 s) ⟨by decide, by decide⟩)

private theorem h30806 (s : Reads G) : Core.Red G.1 G.2 e15966 e16013 :=
  baseFull (.red_app e15965 e16012 e4352 (h30805 s) ⟨by decide, by decide⟩)

private theorem h30812 (s : Reads G) : Core.Red G.1 G.2 e2659 e16017 :=
  baseFull (.red_delta 90 3 0 [Level.zero,Level.zero,Level.zero] e2446 e2441 e16017 rfl s.plain144 s.elim144 s.v144 s.c144 (by lv) ⟨by decide, by decide⟩)

private theorem h30813 (s : Reads G) : Core.Red G.1 G.2 e2660 e16018 :=
  baseFull (.red_app e2659 e16017 e1 (h30812 s) ⟨by decide, by decide⟩)

private theorem h30814 (s : Reads G) : Core.Red G.1 G.2 e2661 e16019 :=
  baseFull (.red_app e2660 e16018 e1 (h30813 s) ⟨by decide, by decide⟩)

private theorem h30815 (s : Reads G) : Core.Red G.1 G.2 e2662 e16020 :=
  baseFull (.red_app e2661 e16019 e1 (h30814 s) ⟨by decide, by decide⟩)

private theorem h30816 (s : Reads G) : Core.Red G.1 G.2 e2667 e16021 :=
  baseFull (.red_app e2662 e16020 e2666 (h30815 s) ⟨by decide, by decide⟩)

private theorem h30817 (s : Reads G) : Core.Red G.1 G.2 e15808 e16022 :=
  baseFull (.red_app e2667 e16021 e4352 (h30816 s) ⟨by decide, by decide⟩)

private theorem h30818 (s : Reads G) : Core.Red G.1 G.2 e16000 e16023 :=
  baseFull (.red_app e15808 e16022 e6099 (h30817 s) ⟨by decide, by decide⟩)

private theorem h30823 (s : Reads G) : Core.Red G.1 G.2 e16018 e16026 :=
  baseFull (.red_beta e0 e16016 e1 e16026 (by exact plugCorrect [e1] rfl e16016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30824 (s : Reads G) : Core.Red G.1 G.2 e16019 e16027 :=
  baseFull (.red_app e16018 e16026 e1 (h30823 s) ⟨by decide, by decide⟩)

private theorem h30828 (s : Reads G) : Core.Red G.1 G.2 e16027 e16029 :=
  baseFull (.red_beta e0 e16025 e1 e16029 (by exact plugCorrect [e1] rfl e16025 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30829 (s : Reads G) : Core.Red G.1 G.2 e16019 e16029 :=
  baseFull (.red_trans e16019 e16027 e16029 (h30824 s) (h30828 s) ⟨by decide, by decide⟩)

private theorem h30830 (s : Reads G) : Core.Red G.1 G.2 e16020 e16030 :=
  baseFull (.red_app e16019 e16029 e1 (h30829 s) ⟨by decide, by decide⟩)

private theorem h30833 (s : Reads G) : Core.Red G.1 G.2 e16030 e16031 :=
  baseFull (.red_beta e7652 e16028 e1 e16031 (by exact plugCorrect [e1] rfl e16028 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30834 (s : Reads G) : Core.Red G.1 G.2 e16020 e16031 :=
  baseFull (.red_trans e16020 e16030 e16031 (h30830 s) (h30833 s) ⟨by decide, by decide⟩)

private theorem h30835 (s : Reads G) : Core.Red G.1 G.2 e16021 e16032 :=
  baseFull (.red_app e16020 e16031 e2666 (h30834 s) ⟨by decide, by decide⟩)

private theorem h30839 (s : Reads G) : Core.Red G.1 G.2 e16032 e16033 :=
  baseFull (.red_beta e15836 e2442 e2666 e16033 (by exact plugCorrect [e2666] rfl e2442 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30840 (s : Reads G) : Core.Red G.1 G.2 e16021 e16033 :=
  baseFull (.red_trans e16021 e16032 e16033 (h30835 s) (h30839 s) ⟨by decide, by decide⟩)

private theorem h30841 (s : Reads G) : Core.Red G.1 G.2 e16022 e16034 :=
  baseFull (.red_app e16021 e16033 e4352 (h30840 s) ⟨by decide, by decide⟩)

private theorem h30842 (s : Reads G) : Core.Red G.1 G.2 e16023 e16035 :=
  baseFull (.red_app e16022 e16034 e6099 (h30841 s) ⟨by decide, by decide⟩)

private theorem h30843 (s : Reads G) : Core.Red G.1 G.2 e16012 e16036 :=
  baseFull (.red_app e7715 e7727 e15958 (h9713 s) ⟨by decide, by decide⟩)

private theorem h30844 (s : Reads G) : Core.Red G.1 G.2 e16013 e16037 :=
  baseFull (.red_app e16012 e16036 e4352 (h30843 s) ⟨by decide, by decide⟩)

private theorem h30845 (s : Reads G) : Core.Red G.1 G.2 e16036 e16038 :=
  baseFull (.red_app e7727 e7762 e15958 (h9776 s) ⟨by decide, by decide⟩)

private theorem h30852 (s : Reads G) : Core.Red G.1 G.2 e16038 e16041 :=
  baseFull (.red_beta e1 e7761 e15958 e16041 (by exact plugCorrect [e15958] rfl e7761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30853 (s : Reads G) : Core.Red G.1 G.2 e16036 e16041 :=
  baseFull (.red_trans e16036 e16038 e16041 (h30845 s) (h30852 s) ⟨by decide, by decide⟩)

private theorem h30854 (s : Reads G) : Core.Red G.1 G.2 e16037 e16042 :=
  baseFull (.red_app e16036 e16041 e4352 (h30853 s) ⟨by decide, by decide⟩)

private theorem h30857 (s : Reads G) : Core.Red G.1 G.2 e16042 e16043 :=
  baseFull (.red_beta e1 e16040 e4352 e16043 (by exact plugCorrect [e4352] rfl e16040 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30858 (s : Reads G) : Core.Red G.1 G.2 e16037 e16043 :=
  baseFull (.red_trans e16037 e16042 e16043 (h30854 s) (h30857 s) ⟨by decide, by decide⟩)

private theorem h30873 (s : Reads G) : Core.Red G.1 G.2 e2663 e16057 :=
  baseFull (.red_delta 91 1 0 [Level.zero] e2489 e2475 e16057 rfl s.plain149 s.elim149 s.v149 s.c149 (by lv) ⟨by decide, by decide⟩)

private theorem h30874 (s : Reads G) : Core.Red G.1 G.2 e2664 e16058 :=
  baseFull (.red_app e2663 e16057 e1 (h30873 s) ⟨by decide, by decide⟩)

private theorem h30875 (s : Reads G) : Core.Red G.1 G.2 e2666 e16059 :=
  baseFull (.red_app e2664 e16058 e2665 (h30874 s) ⟨by decide, by decide⟩)

private theorem h30889 (s : Reads G) : Core.Red G.1 G.2 e16058 e16070 :=
  baseFull (.red_beta e0 e16056 e1 e16070 (by exact plugCorrect [e1] rfl e16056 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30890 (s : Reads G) : Core.Red G.1 G.2 e16059 e16071 :=
  baseFull (.red_app e16058 e16070 e2665 (h30889 s) ⟨by decide, by decide⟩)

private theorem h30905 (s : Reads G) : Core.Red G.1 G.2 e16071 e16077 :=
  baseFull (.red_beta e2491 e16069 e2665 e16077 (by exact plugCorrect [e2665] rfl e16069 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30906 (s : Reads G) : Core.Red G.1 G.2 e16059 e16077 :=
  baseFull (.red_trans e16059 e16071 e16077 (h30890 s) (h30905 s) ⟨by decide, by decide⟩)

private theorem h30907 (s : Reads G) : Core.Red G.1 G.2 e2666 e16077 :=
  baseFull (.red_trans e2666 e16059 e16077 (h30875 s) (h30906 s) ⟨by decide, by decide⟩)

private theorem h30914 (s : Reads G) : Core.Red G.1 G.2 e16033 e16076 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 87 0 e2666 e16077 e16076 (.inr (h30907 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨88,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e16076],s.hmul.fields,by decide,s.hmul.parent,IotaWitness.spine 88 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e16076],getOfLookup rfl,⟨rfl,⟨0,s.hmul.data⟩,rfl,s.hmul.universes.symm⟩⟩

private theorem h30915 (s : Reads G) : Core.Red G.1 G.2 e16034 e16078 :=
  baseFull (.red_app e16033 e16076 e4352 (h30914 s) ⟨by decide, by decide⟩)

private theorem h30920 (s : Reads G) : Core.Red G.1 G.2 e16078 e16081 :=
  baseFull (.red_beta e1 e16075 e4352 e16081 (by exact plugCorrect [e4352] rfl e16075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30921 (s : Reads G) : Core.Red G.1 G.2 e16034 e16081 :=
  baseFull (.red_trans e16034 e16078 e16081 (h30915 s) (h30920 s) ⟨by decide, by decide⟩)

private theorem h30922 (s : Reads G) : Core.Red G.1 G.2 e16035 e16082 :=
  baseFull (.red_app e16034 e16081 e6099 (h30921 s) ⟨by decide, by decide⟩)

private theorem h30925 (s : Reads G) : Core.Red G.1 G.2 e16082 e16083 :=
  baseFull (.red_beta e1 e16080 e6099 e16083 (by exact plugCorrect [e6099] rfl e16080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30926 (s : Reads G) : Core.Red G.1 G.2 e16035 e16083 :=
  baseFull (.red_trans e16035 e16082 e16083 (h30922 s) (h30925 s) ⟨by decide, by decide⟩)

private theorem h30930 (s : Reads G) : Core.Red G.1 G.2 e16048 e16085 :=
  baseFull (.red_delta 85 1 0 [Level.zero] e2469 e2466 e16085 rfl s.plain148 s.elim148 s.v148 s.c148 (by lv) ⟨by decide, by decide⟩)

private theorem h30931 (s : Reads G) : Core.Red G.1 G.2 e16063 e16086 :=
  baseFull (.red_app e16048 e16085 e1 (h30930 s) ⟨by decide, by decide⟩)

private theorem h30932 (s : Reads G) : Core.Red G.1 G.2 e16072 e16087 :=
  baseFull (.red_app e16063 e16086 e2665 (h30931 s) ⟨by decide, by decide⟩)

private theorem h30933 (s : Reads G) : Core.Red G.1 G.2 e16079 e16088 :=
  baseFull (.red_app e16072 e16087 e4352 (h30932 s) ⟨by decide, by decide⟩)

private theorem h30934 (s : Reads G) : Core.Red G.1 G.2 e16083 e16089 :=
  baseFull (.red_app e16079 e16088 e6099 (h30933 s) ⟨by decide, by decide⟩)

private theorem h30935 (s : Reads G) : Core.Red G.1 G.2 e16039 e16090 :=
  baseFull (.red_app e7758 e7773 e15958 (h9796 s) ⟨by decide, by decide⟩)

private theorem h30936 (s : Reads G) : Core.Red G.1 G.2 e16043 e16091 :=
  baseFull (.red_app e16039 e16090 e4352 (h30935 s) ⟨by decide, by decide⟩)

private theorem h30937 (s : Reads G) : Core.Red G.1 G.2 e16090 e16092 :=
  baseFull (.red_app e7773 e7778 e15958 (h9806 s) ⟨by decide, by decide⟩)

private theorem h30938 (s : Reads G) : Core.Red G.1 G.2 e16091 e16093 :=
  baseFull (.red_app e16090 e16092 e4352 (h30937 s) ⟨by decide, by decide⟩)

private theorem h30941 (s : Reads G) : Core.Red G.1 G.2 e16086 e16094 :=
  baseFull (.red_beta e0 e16084 e1 e16094 (by exact plugCorrect [e1] rfl e16084 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30942 (s : Reads G) : Core.Red G.1 G.2 e16087 e16095 :=
  baseFull (.red_app e16086 e16094 e2665 (h30941 s) ⟨by decide, by decide⟩)

private theorem h30945 (s : Reads G) : Core.Red G.1 G.2 e16095 e16096 :=
  baseFull (.red_beta e2491 e2467 e2665 e16096 (by exact plugCorrect [e2665] rfl e2467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30946 (s : Reads G) : Core.Red G.1 G.2 e16087 e16096 :=
  baseFull (.red_trans e16087 e16095 e16096 (h30942 s) (h30945 s) ⟨by decide, by decide⟩)

private theorem h30947 (s : Reads G) : Core.Red G.1 G.2 e16088 e16097 :=
  baseFull (.red_app e16087 e16096 e4352 (h30946 s) ⟨by decide, by decide⟩)

private theorem h30948 (s : Reads G) : Core.Red G.1 G.2 e16089 e16098 :=
  baseFull (.red_app e16088 e16097 e6099 (h30947 s) ⟨by decide, by decide⟩)

private theorem h30950 (s : Reads G) : Core.Red G.1 G.2 e2665 e2528 :=
  baseFull (.red_delta 86 0 0 [] e2528 e2491 e2528 rfl s.plain150 s.elim150 s.v150 s.c150 (by lv) ⟨by decide, by decide⟩)

private theorem h30955 (s : Reads G) : Core.Red G.1 G.2 e16096 e2527 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 82 0 e2665 e2528 e2527 (.inr (h30950 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨83,1,1,0,0,[Level.zero],[e1,e2527],s.mul.fields,by decide,s.mul.parent,IotaWitness.spine 83 [Level.zero] [e1,e2527],getOfLookup rfl,⟨rfl,⟨0,s.mul.data⟩,rfl,s.mul.universes.symm⟩⟩

private theorem h30956 (s : Reads G) : Core.Red G.1 G.2 e16097 e15951 :=
  baseFull (.red_app e16096 e2527 e4352 (h30955 s) ⟨by decide, by decide⟩)

private theorem h30957 (s : Reads G) : Core.Red G.1 G.2 e16098 e16099 :=
  baseFull (.red_app e16097 e15951 e6099 (h30956 s) ⟨by decide, by decide⟩)

private theorem h30958 (s : Reads G) : Core.Red G.1 G.2 e16092 e16100 :=
  baseFull (.red_app e7778 e1309 e15958 (h9816 s) ⟨by decide, by decide⟩)

private theorem h30959 (s : Reads G) : Core.Red G.1 G.2 e16093 e16101 :=
  baseFull (.red_app e16092 e16100 e4352 (h30958 s) ⟨by decide, by decide⟩)

private theorem h30970 (s : Reads G) : Core.Red G.1 G.2 e16102 e16105 :=
  baseFull (.red_beta e1 e2525 e4352 e16105 (by exact plugCorrect [e4352] rfl e2525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30971 (s : Reads G) : Core.Red G.1 G.2 e16103 e16106 :=
  baseFull (.red_app e16102 e16105 e6099 (h30970 s) ⟨by decide, by decide⟩)

private theorem h30977 (s : Reads G) : Core.Red G.1 G.2 e16106 e16109 :=
  baseFull (.red_beta e1 e16104 e6099 e16109 (by exact plugCorrect [e6099] rfl e16104 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30978 (s : Reads G) : Core.Red G.1 G.2 e16103 e16109 :=
  baseFull (.red_trans e16103 e16106 e16109 (h30971 s) (h30977 s) ⟨by decide, by decide⟩)

private theorem h30979 (s : Reads G) : Core.Red G.1 G.2 e16107 e16110 :=
  baseFull (.red_app e1246 e7803 e6099 (h9856 s) ⟨by decide, by decide⟩)

private theorem h30980 (s : Reads G) : Core.Red G.1 G.2 e16108 e16111 :=
  baseFull (.red_app e16107 e16110 e2522 (h30979 s) ⟨by decide, by decide⟩)

private theorem h30981 (s : Reads G) : Core.Red G.1 G.2 e16109 e16112 :=
  baseFull (.red_app e16108 e16111 e4352 (h30980 s) ⟨by decide, by decide⟩)

private theorem h30982 (s : Reads G) : Core.Red G.1 G.2 e16110 e16113 :=
  baseFull (.red_app e7803 e7815 e6099 (h9881 s) ⟨by decide, by decide⟩)

private theorem h30989 (s : Reads G) : Core.Red G.1 G.2 e16113 e16117 :=
  baseFull (.red_beta e1 e7814 e6099 e16117 (by exact plugCorrect [e6099] rfl e7814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30990 (s : Reads G) : Core.Red G.1 G.2 e16110 e16117 :=
  baseFull (.red_trans e16110 e16113 e16117 (h30982 s) (h30989 s) ⟨by decide, by decide⟩)

private theorem h30991 (s : Reads G) : Core.Red G.1 G.2 e16111 e16118 :=
  baseFull (.red_app e16110 e16117 e2522 (h30990 s) ⟨by decide, by decide⟩)

private theorem h30997 (s : Reads G) : Core.Red G.1 G.2 e16118 e16120 :=
  baseFull (.red_beta e7809 e16116 e2522 e16120 (by exact plugCorrect [e2522] rfl e16116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30998 (s : Reads G) : Core.Red G.1 G.2 e16111 e16120 :=
  baseFull (.red_trans e16111 e16118 e16120 (h30991 s) (h30997 s) ⟨by decide, by decide⟩)

private theorem h30999 (s : Reads G) : Core.Red G.1 G.2 e16112 e16121 :=
  baseFull (.red_app e16111 e16120 e4352 (h30998 s) ⟨by decide, by decide⟩)

private theorem h31000 (s : Reads G) : Core.Red G.1 G.2 e16114 e16122 :=
  baseFull (.red_app e7810 e7856 e6099 (h9946 s) ⟨by decide, by decide⟩)

private theorem h31001 (s : Reads G) : Core.Red G.1 G.2 e16119 e16123 :=
  baseFull (.red_app e16114 e16122 e2522 (h31000 s) ⟨by decide, by decide⟩)

private theorem h31002 (s : Reads G) : Core.Red G.1 G.2 e16122 e16124 :=
  baseFull (.red_app e7856 e7883 e6099 (h9996 s) ⟨by decide, by decide⟩)

private theorem h31006 (s : Reads G) : Core.Red G.1 G.2 e16124 e16126 :=
  baseFull (.red_beta e1 e7882 e6099 e16126 (by exact plugCorrect [e6099] rfl e7882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31007 (s : Reads G) : Core.Red G.1 G.2 e16122 e16126 :=
  baseFull (.red_trans e16122 e16124 e16126 (h31002 s) (h31006 s) ⟨by decide, by decide⟩)

private theorem h31008 (s : Reads G) : Core.Red G.1 G.2 e16123 e16127 :=
  baseFull (.red_app e16122 e16126 e2522 (h31007 s) ⟨by decide, by decide⟩)

private theorem h31033 (s : Reads G) : Core.Red G.1 G.2 e16127 e16140 :=
  baseFull (.red_beta e7809 e16125 e2522 e16140 (by exact plugCorrect [e2522] rfl e16125 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31044 (s : Reads G) : Core.Red G.1 G.2 e16140 e16143 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e7862) (z := e16131) (s := e16138) (mj := e6099) (ts := []) (x := e4522) (safe := e4522) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11528 s)

private theorem h31045 (s : Reads G) : Core.Red G.1 G.2 e16141 e16144 :=
  baseFull (.red_app e7920 e7935 e16131 (h10116 s) ⟨by decide, by decide⟩)

private theorem h31060 (s : Reads G) : Core.Red G.1 G.2 e16144 e16149 :=
  baseFull (.red_beta e7924 e7934 e16131 e16149 (by exact plugCorrect [e16131] rfl e7934 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31061 (s : Reads G) : Core.Red G.1 G.2 e16141 e16149 :=
  baseFull (.red_trans e16141 e16144 e16149 (h31045 s) (h31060 s) ⟨by decide, by decide⟩)

private theorem h31062 (s : Reads G) : Core.Red G.1 G.2 e16142 e16150 :=
  baseFull (.red_app e16141 e16149 e16138 (h31061 s) ⟨by decide, by decide⟩)

private theorem h31073 (s : Reads G) : Core.Red G.1 G.2 e16150 e16154 :=
  baseFull (.red_beta e7928 e16148 e16138 e16154 (by exact plugCorrect [e16138] rfl e16148 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31074 (s : Reads G) : Core.Red G.1 G.2 e16142 e16154 :=
  baseFull (.red_trans e16142 e16150 e16154 (h31062 s) (h31073 s) ⟨by decide, by decide⟩)

private theorem h31075 (s : Reads G) : Core.Red G.1 G.2 e16143 e16155 :=
  baseFull (.red_app e16142 e16154 e4522 (h31074 s) ⟨by decide, by decide⟩)

private theorem h31081 (s : Reads G) : Core.Red G.1 G.2 e16155 e16158 :=
  baseFull (.red_beta e1 e16153 e4522 e16158 (by exact plugCorrect [e4522] rfl e16153 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31106 (s : Reads G) : Core.Red G.1 G.2 e16156 e16170 :=
  baseFull (.red_beta e1 e16137 e4522 e16170 (by exact plugCorrect [e4522] rfl e16137 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31107 (s : Reads G) : Core.Red G.1 G.2 e16158 e16171 :=
  baseFull (.red_app e16156 e16170 e16157 (h31106 s) ⟨by decide, by decide⟩)

private theorem h31115 (s : Reads G) : Core.Red G.1 G.2 e16171 e16174 :=
  baseFull (.red_beta e16162 e16169 e16157 e16174 (by exact plugCorrect [e16157] rfl e16169 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31116 (s : Reads G) : Core.Red G.1 G.2 e16158 e16174 :=
  baseFull (.red_trans e16158 e16171 e16174 (h31107 s) (h31115 s) ⟨by decide, by decide⟩)

private theorem h31117 (s : Reads G) : Core.Red G.1 G.2 e16155 e16174 :=
  baseFull (.red_trans e16155 e16158 e16174 (h31081 s) (h31116 s) ⟨by decide, by decide⟩)

private theorem h31118 (s : Reads G) : Core.Red G.1 G.2 e16143 e16174 :=
  baseFull (.red_trans e16143 e16155 e16174 (h31075 s) (h31117 s) ⟨by decide, by decide⟩)

private theorem h31119 (s : Reads G) : Core.Red G.1 G.2 e16140 e16174 :=
  baseFull (.red_trans e16140 e16143 e16174 (h31044 s) (h31118 s) ⟨by decide, by decide⟩)

private theorem h31120 (s : Reads G) : Core.Red G.1 G.2 e16127 e16174 :=
  baseFull (.red_trans e16127 e16140 e16174 (h31033 s) (h31119 s) ⟨by decide, by decide⟩)

private theorem h31121 (s : Reads G) : Core.Red G.1 G.2 e16123 e16174 :=
  baseFull (.red_trans e16123 e16127 e16174 (h31008 s) (h31120 s) ⟨by decide, by decide⟩)

private theorem h31122 (s : Reads G) : Core.Red G.1 G.2 e16119 e16174 :=
  baseFull (.red_trans e16119 e16123 e16174 (h31001 s) (h31121 s) ⟨by decide, by decide⟩)

private theorem h31129 (s : Reads G) : Core.Red G.1 G.2 e16120 e16172 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e16119 e16174 e16172 (.inr (h31122 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e16163,e16162,e16172,e16157],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e16163,e16162,e16172,e16157],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h31130 (s : Reads G) : Core.Red G.1 G.2 e16121 e16175 :=
  baseFull (.red_app e16120 e16172 e4352 (h31129 s) ⟨by decide, by decide⟩)

private theorem h31132 (s : Reads G) : Core.Red G.1 G.2 e2522 e2521 :=
  baseFull (.red_delta 34 0 0 [] e2521 e1252 e2521 rfl s.plain152 s.elim152 s.v152 s.c152 (by lv) ⟨by decide, by decide⟩)

private theorem h31133 (s : Reads G) : Core.Red G.1 G.2 e16166 e16176 :=
  baseFull (.red_app e2522 e2521 e6099 (h31132 s) ⟨by decide, by decide⟩)

private theorem h31134 (s : Reads G) : Core.Red G.1 G.2 e16172 e16177 :=
  baseFull (.red_app e16166 e16176 e16157 (h31133 s) ⟨by decide, by decide⟩)

private theorem h31135 (s : Reads G) : Core.Red G.1 G.2 e16175 e16178 :=
  baseFull (.red_app e16172 e16177 e4352 (h31134 s) ⟨by decide, by decide⟩)

private theorem h31149 (s : Reads G) : Core.Red G.1 G.2 e16176 e16185 :=
  baseFull (.red_beta e1 e2520 e6099 e16185 (by exact plugCorrect [e6099] rfl e2520 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31150 (s : Reads G) : Core.Red G.1 G.2 e16177 e16186 :=
  baseFull (.red_app e16176 e16185 e16157 (h31149 s) ⟨by decide, by decide⟩)

private theorem h31156 (s : Reads G) : Core.Red G.1 G.2 e16186 e16188 :=
  baseFull (.red_beta e16179 e16184 e16157 e16188 (by exact plugCorrect [e16157] rfl e16184 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31157 (s : Reads G) : Core.Red G.1 G.2 e16177 e16188 :=
  baseFull (.red_trans e16177 e16186 e16188 (h31150 s) (h31156 s) ⟨by decide, by decide⟩)

private theorem h31158 (s : Reads G) : Core.Red G.1 G.2 e16178 e16189 :=
  baseFull (.red_app e16177 e16188 e4352 (h31157 s) ⟨by decide, by decide⟩)

private theorem h31169 (s : Reads G) : Core.Red G.1 G.2 e16189 e16194 :=
  baseFull (.red_beta e1 e16187 e4352 e16194 (by exact plugCorrect [e4352] rfl e16187 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31170 (s : Reads G) : Core.Red G.1 G.2 e16178 e16194 :=
  baseFull (.red_trans e16178 e16189 e16194 (h31158 s) (h31169 s) ⟨by decide, by decide⟩)

private theorem h31176 (s : Reads G) : Core.Red G.1 G.2 e2504 e16198 :=
  baseFull (.red_delta 40 1 0 [(Level.succ Level.zero)] e2503 e2499 e16198 rfl s.plain153 s.elim153 s.v153 s.c153 (by lv) ⟨by decide, by decide⟩)

private theorem h31177 (s : Reads G) : Core.Red G.1 G.2 e2505 e16199 :=
  baseFull (.red_app e2504 e16198 e1284 (h31176 s) ⟨by decide, by decide⟩)

private theorem h31178 (s : Reads G) : Core.Red G.1 G.2 e16190 e16200 :=
  baseFull (.red_app e2505 e16199 e4352 (h31177 s) ⟨by decide, by decide⟩)

private theorem h31179 (s : Reads G) : Core.Red G.1 G.2 e16191 e16201 :=
  baseFull (.red_app e16190 e16200 e6099 (h31178 s) ⟨by decide, by decide⟩)

private theorem h31180 (s : Reads G) : Core.Red G.1 G.2 e16192 e16202 :=
  baseFull (.red_app e16191 e16201 e2510 (h31179 s) ⟨by decide, by decide⟩)

private theorem h31181 (s : Reads G) : Core.Red G.1 G.2 e16193 e16203 :=
  baseFull (.red_app e16192 e16202 e2516 (h31180 s) ⟨by decide, by decide⟩)

private theorem h31182 (s : Reads G) : Core.Red G.1 G.2 e16194 e16204 :=
  baseFull (.red_app e16193 e16203 e16157 (h31181 s) ⟨by decide, by decide⟩)

private theorem h31189 (s : Reads G) : Core.Red G.1 G.2 e16199 e16209 :=
  baseFull (.red_beta e7987 e16197 e1284 e16209 (by exact plugCorrect [e1284] rfl e16197 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31190 (s : Reads G) : Core.Red G.1 G.2 e16200 e16210 :=
  baseFull (.red_app e16199 e16209 e4352 (h31189 s) ⟨by decide, by decide⟩)

private theorem h31194 (s : Reads G) : Core.Red G.1 G.2 e16210 e16212 :=
  baseFull (.red_beta e1 e16208 e4352 e16212 (by exact plugCorrect [e4352] rfl e16208 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31195 (s : Reads G) : Core.Red G.1 G.2 e16200 e16212 :=
  baseFull (.red_trans e16200 e16210 e16212 (h31190 s) (h31194 s) ⟨by decide, by decide⟩)

private theorem h31196 (s : Reads G) : Core.Red G.1 G.2 e16201 e16213 :=
  baseFull (.red_app e16200 e16212 e6099 (h31195 s) ⟨by decide, by decide⟩)

private theorem h31207 (s : Reads G) : Core.Red G.1 G.2 e16213 e16218 :=
  baseFull (.red_beta e1 e16211 e6099 e16218 (by exact plugCorrect [e6099] rfl e16211 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31208 (s : Reads G) : Core.Red G.1 G.2 e16201 e16218 :=
  baseFull (.red_trans e16201 e16213 e16218 (h31196 s) (h31207 s) ⟨by decide, by decide⟩)

private theorem h31209 (s : Reads G) : Core.Red G.1 G.2 e16202 e16219 :=
  baseFull (.red_app e16201 e16218 e2510 (h31208 s) ⟨by decide, by decide⟩)

private theorem h31220 (s : Reads G) : Core.Red G.1 G.2 e16219 e16223 :=
  baseFull (.red_beta e16206 e16217 e2510 e16223 (by exact plugCorrect [e2510] rfl e16217 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31221 (s : Reads G) : Core.Red G.1 G.2 e16202 e16223 :=
  baseFull (.red_trans e16202 e16219 e16223 (h31209 s) (h31220 s) ⟨by decide, by decide⟩)

private theorem h31222 (s : Reads G) : Core.Red G.1 G.2 e16203 e16224 :=
  baseFull (.red_app e16202 e16223 e2516 (h31221 s) ⟨by decide, by decide⟩)

private theorem h31233 (s : Reads G) : Core.Red G.1 G.2 e16224 e16228 :=
  baseFull (.red_beta e8010 e16222 e2516 e16228 (by exact plugCorrect [e2516] rfl e16222 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31234 (s : Reads G) : Core.Red G.1 G.2 e16203 e16228 :=
  baseFull (.red_trans e16203 e16224 e16228 (h31222 s) (h31233 s) ⟨by decide, by decide⟩)

private theorem h31235 (s : Reads G) : Core.Red G.1 G.2 e16204 e16229 :=
  baseFull (.red_app e16203 e16228 e16157 (h31234 s) ⟨by decide, by decide⟩)

private theorem h31236 (s : Reads G) : Core.Red G.1 G.2 e16214 e16230 :=
  baseFull (.red_app e8026 e8060 e6099 (h10385 s) ⟨by decide, by decide⟩)

private theorem h31237 (s : Reads G) : Core.Red G.1 G.2 e16221 e16231 :=
  baseFull (.red_app e16214 e16230 e16220 (h31236 s) ⟨by decide, by decide⟩)

private theorem h31238 (s : Reads G) : Core.Red G.1 G.2 e16228 e16232 :=
  baseFull (.red_app e16221 e16231 e16227 (h31237 s) ⟨by decide, by decide⟩)

private theorem h31239 (s : Reads G) : Core.Red G.1 G.2 e16229 e16233 :=
  baseFull (.red_app e16228 e16232 e16157 (h31238 s) ⟨by decide, by decide⟩)

private theorem h31240 (s : Reads G) : Core.Red G.1 G.2 e16230 e16234 :=
  baseFull (.red_app e8060 e8077 e6099 (h10417 s) ⟨by decide, by decide⟩)

private theorem h31247 (s : Reads G) : Core.Red G.1 G.2 e16234 e16237 :=
  baseFull (.red_beta e1 e8076 e6099 e16237 (by exact plugCorrect [e6099] rfl e8076 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31248 (s : Reads G) : Core.Red G.1 G.2 e16230 e16237 :=
  baseFull (.red_trans e16230 e16234 e16237 (h31240 s) (h31247 s) ⟨by decide, by decide⟩)

private theorem h31249 (s : Reads G) : Core.Red G.1 G.2 e16231 e16238 :=
  baseFull (.red_app e16230 e16237 e16220 (h31248 s) ⟨by decide, by decide⟩)

private theorem h31260 (s : Reads G) : Core.Red G.1 G.2 e16238 e16242 :=
  baseFull (.red_beta e8065 e16236 e16220 e16242 (by exact plugCorrect [e16220] rfl e16236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31261 (s : Reads G) : Core.Red G.1 G.2 e16231 e16242 :=
  baseFull (.red_trans e16231 e16238 e16242 (h31249 s) (h31260 s) ⟨by decide, by decide⟩)

private theorem h31262 (s : Reads G) : Core.Red G.1 G.2 e16232 e16243 :=
  baseFull (.red_app e16231 e16242 e16227 (h31261 s) ⟨by decide, by decide⟩)

private theorem h31275 (s : Reads G) : Core.Red G.1 G.2 e16243 e16248 :=
  baseFull (.red_beta e8067 e16241 e16227 e16248 (by exact plugCorrect [e16227] rfl e16241 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31286 (s : Reads G) : Core.Red G.1 G.2 e16248 e16251 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e8025) (z := e16220) (s := e16246) (mj := e6099) (ts := []) (x := e4522) (safe := e4522) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11528 s)

private theorem h31287 (s : Reads G) : Core.Red G.1 G.2 e16249 e16252 :=
  baseFull (.red_app e8093 e8106 e16220 (h10487 s) ⟨by decide, by decide⟩)

private theorem h31301 (s : Reads G) : Core.Red G.1 G.2 e16252 e16257 :=
  baseFull (.red_beta e8065 e8105 e16220 e16257 (by exact plugCorrect [e16220] rfl e8105 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31302 (s : Reads G) : Core.Red G.1 G.2 e16249 e16257 :=
  baseFull (.red_trans e16249 e16252 e16257 (h31287 s) (h31301 s) ⟨by decide, by decide⟩)

private theorem h31303 (s : Reads G) : Core.Red G.1 G.2 e16250 e16258 :=
  baseFull (.red_app e16249 e16257 e16246 (h31302 s) ⟨by decide, by decide⟩)

private theorem h31314 (s : Reads G) : Core.Red G.1 G.2 e16258 e16262 :=
  baseFull (.red_beta e8099 e16256 e16246 e16262 (by exact plugCorrect [e16246] rfl e16256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31315 (s : Reads G) : Core.Red G.1 G.2 e16250 e16262 :=
  baseFull (.red_trans e16250 e16258 e16262 (h31303 s) (h31314 s) ⟨by decide, by decide⟩)

private theorem h31316 (s : Reads G) : Core.Red G.1 G.2 e16251 e16263 :=
  baseFull (.red_app e16250 e16262 e4522 (h31315 s) ⟨by decide, by decide⟩)

private theorem h31322 (s : Reads G) : Core.Red G.1 G.2 e16263 e16266 :=
  baseFull (.red_beta e1 e16261 e4522 e16266 (by exact plugCorrect [e4522] rfl e16261 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31328 (s : Reads G) : Core.Red G.1 G.2 e16264 e16269 :=
  baseFull (.red_beta e1 e16245 e4522 e16269 (by exact plugCorrect [e4522] rfl e16245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31329 (s : Reads G) : Core.Red G.1 G.2 e16266 e16270 :=
  baseFull (.red_app e16264 e16269 e16265 (h31328 s) ⟨by decide, by decide⟩)

private theorem h31331 (s : Reads G) : Core.Red G.1 G.2 e16270 e16268 :=
  baseFull (.red_beta e16267 e16268 e16265 e16268 (by exact plugCorrect [e16265] rfl e16268 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31334 (s : Reads G) : Core.Red G.1 G.2 e16268 e16271 :=
  baseFull (.red_beta e1 e16226 e4522 e16271 (by exact plugCorrect [e4522] rfl e16226 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31340 (s : Reads G) : Core.Red G.1 G.2 e16225 e16275 :=
  baseFull (.red_beta e1 e2515 e4352 e16275 (by exact plugCorrect [e4352] rfl e2515 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31341 (s : Reads G) : Core.Red G.1 G.2 e16271 e16276 :=
  baseFull (.red_app e16225 e16275 e4522 (h31340 s) ⟨by decide, by decide⟩)

private theorem h31345 (s : Reads G) : Core.Red G.1 G.2 e16276 e16277 :=
  baseFull (.red_beta e1 e16274 e4522 e16277 (by exact plugCorrect [e4522] rfl e16274 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31346 (s : Reads G) : Core.Red G.1 G.2 e16271 e16277 :=
  baseFull (.red_trans e16271 e16276 e16277 (h31341 s) (h31345 s) ⟨by decide, by decide⟩)

private theorem h31347 (s : Reads G) : Core.Red G.1 G.2 e16268 e16277 :=
  baseFull (.red_trans e16268 e16271 e16277 (h31334 s) (h31346 s) ⟨by decide, by decide⟩)

private theorem h31348 (s : Reads G) : Core.Red G.1 G.2 e16270 e16277 :=
  baseFull (.red_trans e16270 e16268 e16277 (h31331 s) (h31347 s) ⟨by decide, by decide⟩)

private theorem h31349 (s : Reads G) : Core.Red G.1 G.2 e16266 e16277 :=
  baseFull (.red_trans e16266 e16270 e16277 (h31329 s) (h31348 s) ⟨by decide, by decide⟩)

private theorem h31350 (s : Reads G) : Core.Red G.1 G.2 e16263 e16277 :=
  baseFull (.red_trans e16263 e16266 e16277 (h31322 s) (h31349 s) ⟨by decide, by decide⟩)

private theorem h31351 (s : Reads G) : Core.Red G.1 G.2 e16251 e16277 :=
  baseFull (.red_trans e16251 e16263 e16277 (h31316 s) (h31350 s) ⟨by decide, by decide⟩)

private theorem h31352 (s : Reads G) : Core.Red G.1 G.2 e16248 e16277 :=
  baseFull (.red_trans e16248 e16251 e16277 (h31286 s) (h31351 s) ⟨by decide, by decide⟩)

private theorem h31353 (s : Reads G) : Core.Red G.1 G.2 e16243 e16277 :=
  baseFull (.red_trans e16243 e16248 e16277 (h31275 s) (h31352 s) ⟨by decide, by decide⟩)

private theorem h31354 (s : Reads G) : Core.Red G.1 G.2 e16232 e16277 :=
  baseFull (.red_trans e16232 e16243 e16277 (h31262 s) (h31353 s) ⟨by decide, by decide⟩)

private theorem h31355 (s : Reads G) : Core.Red G.1 G.2 e16233 e16278 :=
  baseFull (.red_app e16232 e16277 e16157 (h31354 s) ⟨by decide, by decide⟩)

private theorem h31362 (s : Reads G) : Core.Red G.1 G.2 e16278 e16282 :=
  baseFull (.red_beta e16179 e16273 e16157 e16282 (by exact plugCorrect [e16157] rfl e16273 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31363 (s : Reads G) : Core.Red G.1 G.2 e16233 e16282 :=
  baseFull (.red_trans e16233 e16278 e16282 (h31355 s) (h31362 s) ⟨by decide, by decide⟩)

private theorem h31366 (s : Reads G) : Core.Red G.1 G.2 e16283 e16284 :=
  baseFull (.red_app e16102 e16105 e4522 (h30970 s) ⟨by decide, by decide⟩)

private theorem h31372 (s : Reads G) : Core.Red G.1 G.2 e16284 e16287 :=
  baseFull (.red_beta e1 e16104 e4522 e16287 (by exact plugCorrect [e4522] rfl e16104 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31373 (s : Reads G) : Core.Red G.1 G.2 e16283 e16287 :=
  baseFull (.red_trans e16283 e16284 e16287 (h31366 s) (h31372 s) ⟨by decide, by decide⟩)

private theorem h31374 (s : Reads G) : Core.Red G.1 G.2 e16285 e16288 :=
  baseFull (.red_app e1246 e7803 e4522 (h9856 s) ⟨by decide, by decide⟩)

private theorem h31375 (s : Reads G) : Core.Red G.1 G.2 e16286 e16289 :=
  baseFull (.red_app e16285 e16288 e2522 (h31374 s) ⟨by decide, by decide⟩)

private theorem h31376 (s : Reads G) : Core.Red G.1 G.2 e16287 e16290 :=
  baseFull (.red_app e16286 e16289 e4352 (h31375 s) ⟨by decide, by decide⟩)

private theorem h31377 (s : Reads G) : Core.Red G.1 G.2 e16288 e16291 :=
  baseFull (.red_app e7803 e7815 e4522 (h9881 s) ⟨by decide, by decide⟩)

private theorem h31384 (s : Reads G) : Core.Red G.1 G.2 e16291 e16295 :=
  baseFull (.red_beta e1 e7814 e4522 e16295 (by exact plugCorrect [e4522] rfl e7814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31385 (s : Reads G) : Core.Red G.1 G.2 e16288 e16295 :=
  baseFull (.red_trans e16288 e16291 e16295 (h31377 s) (h31384 s) ⟨by decide, by decide⟩)

private theorem h31386 (s : Reads G) : Core.Red G.1 G.2 e16289 e16296 :=
  baseFull (.red_app e16288 e16295 e2522 (h31385 s) ⟨by decide, by decide⟩)

private theorem h31390 (s : Reads G) : Core.Red G.1 G.2 e16296 e16298 :=
  baseFull (.red_beta e7809 e16294 e2522 e16298 (by exact plugCorrect [e2522] rfl e16294 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31391 (s : Reads G) : Core.Red G.1 G.2 e16289 e16298 :=
  baseFull (.red_trans e16289 e16296 e16298 (h31386 s) (h31390 s) ⟨by decide, by decide⟩)

private theorem h31392 (s : Reads G) : Core.Red G.1 G.2 e16290 e16299 :=
  baseFull (.red_app e16289 e16298 e4352 (h31391 s) ⟨by decide, by decide⟩)

private theorem h31393 (s : Reads G) : Core.Red G.1 G.2 e16292 e16300 :=
  baseFull (.red_app e7810 e7856 e4522 (h9946 s) ⟨by decide, by decide⟩)

private theorem h31394 (s : Reads G) : Core.Red G.1 G.2 e16297 e16301 :=
  baseFull (.red_app e16292 e16300 e2522 (h31393 s) ⟨by decide, by decide⟩)

private theorem h31395 (s : Reads G) : Core.Red G.1 G.2 e16300 e16302 :=
  baseFull (.red_app e7856 e7883 e4522 (h9996 s) ⟨by decide, by decide⟩)

private theorem h31399 (s : Reads G) : Core.Red G.1 G.2 e16302 e16304 :=
  baseFull (.red_beta e1 e7882 e4522 e16304 (by exact plugCorrect [e4522] rfl e7882 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31400 (s : Reads G) : Core.Red G.1 G.2 e16300 e16304 :=
  baseFull (.red_trans e16300 e16302 e16304 (h31395 s) (h31399 s) ⟨by decide, by decide⟩)

private theorem h31401 (s : Reads G) : Core.Red G.1 G.2 e16301 e16305 :=
  baseFull (.red_app e16300 e16304 e2522 (h31400 s) ⟨by decide, by decide⟩)

private theorem h31404 (s : Reads G) : Core.Red G.1 G.2 e16305 e16157 :=
  baseFull (.red_beta e7809 e16303 e2522 e16157 (by exact plugCorrect [e2522] rfl e16303 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31405 (s : Reads G) : Core.Red G.1 G.2 e16301 e16157 :=
  baseFull (.red_trans e16301 e16305 e16157 (h31401 s) (h31404 s) ⟨by decide, by decide⟩)

private theorem h31408 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e16157 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e16157 e4522 e4522 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e7862,e16131,e16138,e4522],[e7862,e16131,e16138],[],[],0,(Spine.spine_app _ e4522 _ [e7862,e16131,e16138] (Spine.spine_app _ e16138 _ [e7862,e16131] (Spine.spine_app _ e16131 _ [e7862] (Spine.spine_app _ e7862 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h11526 s) ⟨e1,[],[],(h22823 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h31409 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16157 2 :=
  baseFull (.normal_stuck e16157 2 true (.inr rfl) (h31408 s))

private theorem h31410 (s : Reads G) : Core.DefEq G.1 G.2 e16301 e16157 true :=
  baseFull (.defeq_red_ev e16301 e16157 e16157 e16157 e16157 e16157 e16157 e16157 Level.zero true true false false (h31405 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,positiveLiteral,Expr.fvb]⟩) (fun _ => h31409 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31411 (s : Reads G) : Core.DefEq G.1 G.2 e16297 e16157 true :=
  baseFull (.defeq_red e16297 e16301 e16157 true true true (h31394 s) (fun _ => h31410 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31415 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16297 1 :=
  baseFull (.normal_shape e16297 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e1245,e4522,e2522]) s.elim81 s.plain81))

private theorem h31417 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16298 1 :=
  baseFull (.normal_proj e16298 e16297 e7795 7 0 [] [e1245,e4522,e2522] (Spine.spine_head e16298 (fun _ _ h => nomatch h)) (h31415 s) (Spine.spine_app _ e2522 _ [e1245,e4522] (Spine.spine_app _ e4522 _ [e1245] (Spine.spine_app _ e1245 _ [] (Spine.spine_head e7795 (fun _ _ h => nomatch h))))) s.notCtor31417)

private theorem h31418 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16157 1 :=
  baseFull (.normal_stuck e16157 1 true (.inl rfl) (h31408 s))

private theorem h31420 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16279 1 :=
  baseFull (.normal_proj e16279 e16157 e7825 7 0 [] [e7862,e16131,e16138,e4522] (Spine.spine_head e16279 (fun _ _ h => nomatch h)) (h31418 s) (Spine.spine_app _ e4522 _ [e7862,e16131,e16138] (Spine.spine_app _ e16138 _ [e7862,e16131] (Spine.spine_app _ e16131 _ [e7862] (Spine.spine_app _ e7862 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))) s.notCtor31420)

private theorem h31421 (s : Reads G) : Core.DefEq G.1 G.2 e16298 e16279 true :=
  baseFull (.defeq_proj 7 0 e16297 e16157 true true (fun _ => h31411 s) (h31417 s) (h31420 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31422 (s : Reads G) : Core.Red G.1 G.2 e16297 e16157 :=
  baseFull (.red_trans e16297 e16301 e16157 (h31394 s) (h31405 s) ⟨by decide, by decide⟩)

private theorem h31424 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e16299 true :=
  baseFull (.stuck_proj e16299 e16297 e16157 7 0 [e4352] (by decide) (Spine.spine_app _ e4352 _ [] (Spine.spine_head e16298 (fun _ _ h => nomatch h))) true (fun _ => h31422 s) (by intro h; first | rfl | cases h) (h31408 s))

private theorem h31425 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16299 2 :=
  baseFull (.normal_stuck e16299 2 true (.inr rfl) (h31424 s))

private theorem h31427 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e16280 true :=
  baseFull (.stuck_proj e16280 e16157 e16157 7 0 [e4352] (by decide) (Spine.spine_app _ e4352 _ [] (Spine.spine_head e16279 (fun _ _ h => nomatch h))) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h31408 s))

private theorem h31428 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16280 2 :=
  baseFull (.normal_stuck e16280 2 true (.inr rfl) (h31427 s))

private theorem h31429 (s : Reads G) : Core.DefEq G.1 G.2 e16299 e16280 true :=
  baseFull (.defeq_app_ev e16298 e4352 e16279 e4352 e16299 e16280 true true (fun _ => h31421 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,Expr.fvb]⟩, (fun _ => h31425 s), (fun _ => h31428 s)⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h31430 (s : Reads G) : Core.DefEq G.1 G.2 e16290 e16280 true :=
  baseFull (.defeq_red e16290 e16299 e16280 true true true (h31392 s) (fun _ => h31429 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31431 (s : Reads G) : Core.DefEq G.1 G.2 e16287 e16280 true :=
  baseFull (.defeq_red e16287 e16290 e16280 true true true (h31376 s) (fun _ => h31430 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31432 (s : Reads G) : Core.DefEq G.1 G.2 e16283 e16280 true :=
  baseFull (.defeq_red e16283 e16287 e16280 true true true (h31373 s) (fun _ => h31431 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31433 (s : Reads G) : Core.DefEq G.1 G.2 e15958 e16280 false :=
  baseFull (.defeq_delta_nat 35 0 e2526 e1179 e15958 e16280 e16280 e16280 [e4352,e4522] false false (by rw [s.class151]; decide) (by rw [s.class151]; decide) s.v151 s.c151 (by lv) rfl (by decide) (fun _ => relax (h31432 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,Expr.fvb]) (fun _ => h31428 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31434 (s : Reads G) : Core.DefEq G.1 G.2 e16280 e15958 false :=
  baseFull (.defeq_symm e16280 e15958 false false (h31433 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31440 (s : Reads G) : Core.DefEq G.1 G.2 e16281 e16100 false :=
  baseFull (.defeq_app e1309 e16280 e1309 e15958 false false (fun h => (h rfl).elim) (fun _ => h31434 s) (.shape_const e16281 50 [] [e16280] (Spine.spine_app _ e16280 _ [] (Spine.spine_head e1309 (fun _ _ h => nomatch h))) s.elim79 (by rw [s.class79]; decide) (by rw [s.class79]; decide)) (.shape_const e16100 50 [] [e15958] (Spine.spine_app _ e15958 _ [] (Spine.spine_head e1309 (fun _ _ h => nomatch h))) s.elim79 (by rw [s.class79]; decide) (by rw [s.class79]; decide)) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31441 (s : Reads G) : Core.DefEq G.1 G.2 e16282 e16101 false :=
  baseFull (.defeq_app_ev e16281 e4352 e16100 e4352 e16282 e16101 false false (fun _ => h31440 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,Expr.fvb]⟩, (by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8]), (by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h31442 (s : Reads G) : Core.DefEq G.1 G.2 e16233 e16101 false :=
  baseFull (.defeq_red e16233 e16282 e16101 false false true (h31363 s) (fun _ => h31441 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31443 (s : Reads G) : Core.DefEq G.1 G.2 e16229 e16101 false :=
  baseFull (.defeq_red e16229 e16233 e16101 false false true (h31239 s) (fun _ => h31442 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31444 (s : Reads G) : Core.DefEq G.1 G.2 e16204 e16101 false :=
  baseFull (.defeq_red e16204 e16229 e16101 false false true (h31235 s) (fun _ => h31443 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31445 (s : Reads G) : Core.DefEq G.1 G.2 e16194 e16101 false :=
  baseFull (.defeq_red e16194 e16204 e16101 false false true (h31182 s) (fun _ => h31444 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31446 (s : Reads G) : Core.DefEq G.1 G.2 e16178 e16101 false :=
  baseFull (.defeq_red e16178 e16194 e16101 false false true (h31170 s) (fun _ => h31445 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31447 (s : Reads G) : Core.DefEq G.1 G.2 e16175 e16101 false :=
  baseFull (.defeq_red e16175 e16178 e16101 false false true (h31135 s) (fun _ => h31446 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31448 (s : Reads G) : Core.DefEq G.1 G.2 e16121 e16101 false :=
  baseFull (.defeq_red e16121 e16175 e16101 false false true (h31130 s) (fun _ => h31447 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31449 (s : Reads G) : Core.DefEq G.1 G.2 e16112 e16101 false :=
  baseFull (.defeq_red e16112 e16121 e16101 false false true (h30999 s) (fun _ => h31448 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31450 (s : Reads G) : Core.DefEq G.1 G.2 e16109 e16101 false :=
  baseFull (.defeq_red e16109 e16112 e16101 false false true (h30981 s) (fun _ => h31449 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31451 (s : Reads G) : Core.DefEq G.1 G.2 e16103 e16101 false :=
  baseFull (.defeq_red e16103 e16109 e16101 false false true (h30978 s) (fun _ => h31450 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31452 (s : Reads G) : Core.DefEq G.1 G.2 e16099 e16101 false :=
  baseFull (.defeq_delta_nat 35 0 e2526 e1179 e16099 e16101 e16101 e16101 [e4352,e6099] false false (by rw [s.class151]; decide) (by rw [s.class151]; decide) s.v151 s.c151 (by lv) rfl (by decide) (fun _ => h31451 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8,Expr.fvb]) (by simp [primitiveClass,s.class53, s.class81, s.class151, s.class79, s.class6, s.class7, s.class8]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31453 (s : Reads G) : Core.DefEq G.1 G.2 e16101 e16099 false :=
  baseFull (.defeq_symm e16101 e16099 false false (h31452 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31454 (s : Reads G) : Core.DefEq G.1 G.2 e16093 e16099 false :=
  baseFull (.defeq_red e16093 e16101 e16099 false false true (h30959 s) (fun _ => h31453 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31455 (s : Reads G) : Core.DefEq G.1 G.2 e16099 e16093 false :=
  baseFull (.defeq_symm e16099 e16093 false false (h31454 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31456 (s : Reads G) : Core.DefEq G.1 G.2 e16098 e16093 false :=
  baseFull (.defeq_red e16098 e16099 e16093 false false true (h30957 s) (fun _ => h31455 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31457 (s : Reads G) : Core.DefEq G.1 G.2 e16089 e16093 false :=
  baseFull (.defeq_red e16089 e16098 e16093 false false true (h30948 s) (fun _ => h31456 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31458 (s : Reads G) : Core.DefEq G.1 G.2 e16093 e16089 false :=
  baseFull (.defeq_symm e16093 e16089 false false (h31457 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31459 (s : Reads G) : Core.DefEq G.1 G.2 e16091 e16089 false :=
  baseFull (.defeq_red e16091 e16093 e16089 false false true (h30938 s) (fun _ => h31458 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31460 (s : Reads G) : Core.DefEq G.1 G.2 e16043 e16089 false :=
  baseFull (.defeq_red e16043 e16091 e16089 false false true (h30936 s) (fun _ => h31459 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31461 (s : Reads G) : Core.DefEq G.1 G.2 e16089 e16043 false :=
  baseFull (.defeq_symm e16089 e16043 false false (h31460 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31462 (s : Reads G) : Core.DefEq G.1 G.2 e16083 e16043 false :=
  baseFull (.defeq_red e16083 e16089 e16043 false false true (h30934 s) (fun _ => h31461 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31463 (s : Reads G) : Core.DefEq G.1 G.2 e16035 e16043 false :=
  baseFull (.defeq_red e16035 e16083 e16043 false false true (h30926 s) (fun _ => h31462 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31464 (s : Reads G) : Core.DefEq G.1 G.2 e16043 e16035 false :=
  baseFull (.defeq_symm e16043 e16035 false false (h31463 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31465 (s : Reads G) : Core.DefEq G.1 G.2 e16037 e16035 false :=
  baseFull (.defeq_red e16037 e16043 e16035 false false true (h30858 s) (fun _ => h31464 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31466 (s : Reads G) : Core.DefEq G.1 G.2 e16013 e16035 false :=
  baseFull (.defeq_red e16013 e16037 e16035 false false true (h30844 s) (fun _ => h31465 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31467 (s : Reads G) : Core.DefEq G.1 G.2 e16035 e16013 false :=
  baseFull (.defeq_symm e16035 e16013 false false (h31466 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31468 (s : Reads G) : Core.DefEq G.1 G.2 e16023 e16013 false :=
  baseFull (.defeq_red e16023 e16035 e16013 false false true (h30842 s) (fun _ => h31467 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31469 (s : Reads G) : Core.DefEq G.1 G.2 e16000 e16013 false :=
  baseFull (.defeq_red e16000 e16023 e16013 false false true (h30818 s) (fun _ => h31468 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31470 (s : Reads G) : Core.DefEq G.1 G.2 e16013 e16000 false :=
  baseFull (.defeq_symm e16013 e16000 false false (h31469 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31471 (s : Reads G) : Core.DefEq G.1 G.2 e15966 e16000 false :=
  baseFull (.defeq_red e15966 e16013 e16000 false false true (h30806 s) (fun _ => h31470 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31476 (s : Reads G) : Core.DefEq G.1 G.2 e16011 e16010 false :=
  baseFull (.defeq_app e4406 e15966 e4406 e16000 false false (fun h => (h rfl).elim) (fun _ => h31471 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e15966]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e16000]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31477 (s : Reads G) : Core.DefEq G.1 G.2 e16008 e16010 false :=
  baseFull (.defeq_red e16008 e16011 e16010 false false true (h30804 s) (fun _ => h31476 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31478 (s : Reads G) : Core.DefEq G.1 G.2 e16010 e16008 false :=
  baseFull (.defeq_symm e16010 e16008 false false (h31477 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31479 (s : Reads G) : Core.DefEq G.1 G.2 e16009 e16008 false :=
  baseFull (.defeq_red e16009 e16010 e16008 false false true (h30803 s) (fun _ => h31478 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31480 (s : Reads G) : Core.DefEq G.1 G.2 e16006 e16008 false :=
  baseFull (.defeq_red e16006 e16009 e16008 false false true (h30802 s) (fun _ => h31479 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31481 (s : Reads G) : Core.DefEq G.1 G.2 e16008 e16006 false :=
  baseFull (.defeq_symm e16008 e16006 false false (h31480 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31482 (s : Reads G) : Core.DefEq G.1 G.2 e16007 e16006 false :=
  baseFull (.defeq_red e16007 e16008 e16006 false false true (h30801 s) (fun _ => h31481 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31483 (s : Reads G) : Core.DefEq G.1 G.2 e15967 e16006 false :=
  baseFull (.defeq_red e15967 e16007 e16006 false false true (h30800 s) (fun _ => h31482 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31484 (s : Reads G) : Core.DefEq G.1 G.2 e16006 e15967 false :=
  baseFull (.defeq_symm e16006 e15967 false false (h31483 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31485 (s : Reads G) : Core.DefEq G.1 G.2 e16001 e15967 false :=
  baseFull (.defeq_red e16001 e16006 e15967 false false true (h30799 s) (fun _ => h31484 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31486 (s : Reads G) : Core.DefEq G.1 G.2 e15998 e15967 false :=
  baseFull (.defeq_red e15998 e16001 e15967 false false true (h30798 s) (fun _ => h31485 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31487 (s : Reads G) : Core.DefEq G.1 G.2 e15967 e15998 false :=
  baseFull (.defeq_symm e15967 e15998 false false (h31486 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h31488 (s : Reads G) : Core.DefEq G.1 G.2 e15969 e15997 false :=
  baseFull (.defeq_pi e15310 e15310 e15967 e15996 e15967 e15998 3 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e15319] rfl e15967 0 (by decide)) (by exact plugCorrect [e15319] rfl e15996 0 (by decide)) (fun _ => h31487 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31489 (s : Reads G) : Core.DefEq G.1 G.2 e15970 e15994 false :=
  baseFull (.defeq_pi e4940 e4940 e15969 e15993 e15969 e15997 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4971] rfl e15969 0 (by decide)) (by exact plugCorrect [e4971] rfl e15993 0 (by decide)) (fun _ => h31488 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31490 (s : Reads G) : Core.DefEq G.1 G.2 e15976 e15989 false :=
  baseFull (.defeq_pi e1 e1 e15975 e15988 e15970 e15994 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e15975 0 (by decide)) (by exact plugCorrect [e4522] rfl e15988 0 (by decide)) (fun _ => h31489 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31491 (s : Reads G) : Core.DefEq G.1 G.2 e15983 e15888 false :=
  baseFull (.defeq_pi e1 e1 e15982 e15887 e15976 e15989 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e15982 0 (by decide)) (by exact plugCorrect [e4352] rfl e15887 0 (by decide)) (fun _ => h31490 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h31493 (s : Reads G) : Core.Check G.1 G.2 e15868 e15920 :=
  baseFull (.check_app_open e15867 e2703 e15921 e15888 e15920 e15983 e15920 (h30677 s) (.inl rfl) (h30744 s) (fun _ => h31491 s) trivial (by exact plugCorrect [e2703] rfl e15920 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31497 (s : Reads G) : Core.Check G.1 G.2 e15865 e16307 :=
  baseFull (.check_lam e8782 e15864 e15868 e15920 e16306 e9 3 Level.zero (by decide) (by exact plugCorrect [e10741] rfl e15864 0 (by decide)) (h12419 s) (.inl rfl) (h31493 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31505 (s : Reads G) : Core.Check G.1 G.2 e15860 e16311 :=
  baseFull (.check_lam e4940 e15859 e15865 e16307 e16310 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e15859 0 (by decide)) (h1900 s) (.inl rfl) (h31497 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31512 (s : Reads G) : Core.Check G.1 G.2 e15853 e16317 :=
  baseFull (.check_lam e1 e15852 e15860 e16311 e16316 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e15852 0 (by decide)) (h1 s) (.inl rfl) (h31505 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31522 (s : Reads G) : Core.Check G.1 G.2 e2708 e16324 :=
  baseFull (.check_lam e1 e2707 e15853 e16317 e16323 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2707 0 (by decide)) (h1 s) (.inl rfl) (h31512 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31541 (s : Reads G) : Core.Red G.1 G.2 e15908 e16325 :=
  baseFull (.red_app e15899 e15871 e4522 (h30652 s) ⟨by decide, by decide⟩)

private theorem h31542 (s : Reads G) : Core.Red G.1 G.2 e16325 e15873 :=
  baseFull (.red_beta e1 e15870 e4522 e15873 (by exact plugCorrect [e4522] rfl e15870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31543 (s : Reads G) : Core.Red G.1 G.2 e15908 e15873 :=
  baseFull (.red_trans e15908 e16325 e15873 (h31541 s) (h31542 s) ⟨by decide, by decide⟩)

private theorem h31544 (s : Reads G) : Core.Red G.1 G.2 e15915 e16326 :=
  baseFull (.red_app e15908 e15873 e4971 (h31543 s) ⟨by decide, by decide⟩)

private theorem h31545 (s : Reads G) : Core.Red G.1 G.2 e16326 e15872 :=
  baseFull (.red_beta e4940 e15872 e4971 e15872 (by exact plugCorrect [e4971] rfl e15872 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31546 (s : Reads G) : Core.Red G.1 G.2 e15915 e15872 :=
  baseFull (.red_trans e15915 e16326 e15872 (h31544 s) (h31545 s) ⟨by decide, by decide⟩)

private theorem h31547 (s : Reads G) : Core.Red G.1 G.2 e15920 e16327 :=
  baseFull (.red_app e15915 e15872 e10741 (h31546 s) ⟨by decide, by decide⟩)

private theorem h31548 (s : Reads G) : Core.Red G.1 G.2 e16327 e15815 :=
  baseFull (.red_beta e8782 e15815 e10741 e15815 (by exact plugCorrect [e10741] rfl e15815 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31549 (s : Reads G) : Core.Red G.1 G.2 e15920 e15815 :=
  baseFull (.red_trans e15920 e16327 e15815 (h31547 s) (h31548 s) ⟨by decide, by decide⟩)

private theorem h31552 (s : Reads G) : Core.DefEq G.1 G.2 e15920 e15815 true :=
  baseFull (.defeq_red e15920 e15815 e15815 true true false (h31549 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 79 [Level.zero] [e1,e40,e74,e15814]) s.elim2 s.plain2) ⟨by decide, by decide,.inr rfl⟩)

private theorem h31553 (s : Reads G) : Core.DefEq G.1 G.2 e16307 e15816 true :=
  baseFull (.defeq_pi e8782 e8782 e16306 e15815 e15920 e15815 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e10741] rfl e16306 0 (by decide)) (by exact plugCorrect [e10741] rfl e15815 0 (by decide)) (fun _ => h31552 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31554 (s : Reads G) : Core.DefEq G.1 G.2 e16311 e15817 true :=
  baseFull (.defeq_pi e4940 e4940 e16310 e15816 e16307 e15816 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4971] rfl e16310 0 (by decide)) (by exact plugCorrect [e4971] rfl e15816 0 (by decide)) (fun _ => h31553 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31555 (s : Reads G) : Core.DefEq G.1 G.2 e16317 e15813 true :=
  baseFull (.defeq_pi e1 e1 e16316 e15812 e16311 e15817 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e16316 0 (by decide)) (by exact plugCorrect [e4522] rfl e15812 0 (by decide)) (fun _ => h31554 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h31556 (s : Reads G) : Core.DefEq G.1 G.2 e16324 e2674 true :=
  baseFull (.defeq_pi e1 e1 e16323 e2673 e16317 e15813 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e16323 0 (by decide)) (by exact plugCorrect [e4352] rfl e2673 0 (by decide)) (fun _ => h31555 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e2674
def declValue : Expr := e2708
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mul_pos"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h30443 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h31522 s,.inr (relax (h31556 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 156 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "elim")
  | 90 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HMul") "hMul")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 1102 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "add_pos_right")
  | 35 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mul")
  | 990 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_succ_le_zero")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 1103 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "mul_pos") "match_1_1")
  | 91 => (ConLeche.Name.str .anonymous "instHMul")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 86 => (ConLeche.Name.str .anonymous "instMulNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1104).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1104)) := by decide

end VLean.TermAdmission.StringRealNatMul_pos
