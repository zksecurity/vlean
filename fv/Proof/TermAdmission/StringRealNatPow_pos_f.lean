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

namespace VLean.TermAdmission.StringRealNatPow_pos_f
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
private abbrev e936 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.param 0)))
private abbrev e937 : Expr := (Expr.pi e1 e936)
private abbrev e938 : Expr := (Expr.pi e621 e937)
private abbrev e1103 : Expr := (Expr.pi e119 e119)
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
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2381 : Expr := (Expr.pi e333 e9)
private abbrev e2382 : Expr := (Expr.pi e1 e2381)
private abbrev e335 : Expr := (Expr.app e75 e8)
private abbrev e336 : Expr := (Expr.app e75 e127)
private abbrev e1725 : Expr := (Expr.app e127 e612)
private abbrev e1726 : Expr := (Expr.app e1725 e5)
private abbrev e2383 : Expr := (Expr.pi e336 e1726)
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e359 : Expr := (Expr.app e75 e169)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e1539 : Expr := (Expr.app e169 e33)
private abbrev e2384 : Expr := (Expr.app e1539 e5)
private abbrev e2385 : Expr := (Expr.pi e359 e2384)
private abbrev e2386 : Expr := (Expr.pi e1 e2385)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e2387 : Expr := (Expr.pi e2386 e138)
private abbrev e2388 : Expr := (Expr.pi e2383 e2387)
private abbrev e2389 : Expr := (Expr.pi e335 e2388)
private abbrev e2390 : Expr := (Expr.pi e1 e2389)
private abbrev e2391 : Expr := (Expr.pi e2382 e2390)
private abbrev e2392 : Expr := (Expr.pi e1 e2391)
private abbrev e1102 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e1105 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e1106 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e1107 : Expr := (Expr.app e1105 e1106)
private abbrev e2405 : Expr := (Expr.const 87 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2435 : Expr := (Expr.app e2405 e8)
private abbrev e2436 : Expr := (Expr.app e2435 e7)
private abbrev e2437 : Expr := (Expr.app e2436 e5)
private abbrev e548 : Expr := (Expr.pi e127 e127)
private abbrev e1116 : Expr := (Expr.pi e127 e548)
private abbrev e2438 : Expr := (Expr.pi e2437 e1116)
private abbrev e2439 : Expr := (Expr.pi e1107 e2438)
private abbrev e2440 : Expr := (Expr.pi e1102 e2439)
private abbrev e2441 : Expr := (Expr.pi e2 e2440)
private abbrev e2447 : Expr := (Expr.const 82 [(Level.param 0)])
private abbrev e2464 : Expr := (Expr.app e2447 e5)
private abbrev e1151 : Expr := (Expr.pi e8 e127)
private abbrev e1152 : Expr := (Expr.pi e7 e1151)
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
private abbrev e2659 : Expr := (Expr.const 90 [Level.zero,Level.zero,Level.zero])
private abbrev e2660 : Expr := (Expr.app e2659 e1)
private abbrev e2661 : Expr := (Expr.app e2660 e1)
private abbrev e2662 : Expr := (Expr.app e2661 e1)
private abbrev e2663 : Expr := (Expr.const 91 [Level.zero])
private abbrev e2664 : Expr := (Expr.app e2663 e1)
private abbrev e2665 : Expr := (Expr.const 86 [])
private abbrev e2666 : Expr := (Expr.app e2664 e2665)
private abbrev e2667 : Expr := (Expr.app e2662 e2666)
private abbrev e2668 : Expr := (Expr.app e2667 e127)
private abbrev e2669 : Expr := (Expr.app e2668 e8)
private abbrev e2670 : Expr := (Expr.app e75 e2669)
private abbrev e2671 : Expr := (Expr.pi e333 e2670)
private abbrev e2672 : Expr := (Expr.pi e333 e2671)
private abbrev e2673 : Expr := (Expr.pi e1 e2672)
private abbrev e2674 : Expr := (Expr.pi e1 e2673)
private abbrev e2709 : Expr := (Expr.const 318 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2710 : Expr := (Expr.app e2709 e8)
private abbrev e2711 : Expr := (Expr.app e2710 e7)
private abbrev e2712 : Expr := (Expr.app e2711 e5)
private abbrev e2713 : Expr := (Expr.pi e2712 e1116)
private abbrev e2714 : Expr := (Expr.pi e1107 e2713)
private abbrev e2715 : Expr := (Expr.pi e1102 e2714)
private abbrev e2716 : Expr := (Expr.pi e2 e2715)
private abbrev e2729 : Expr := (Expr.const 314 [(Level.param 0),(Level.param 1)])
private abbrev e2730 : Expr := (Expr.app e2729 e7)
private abbrev e2731 : Expr := (Expr.app e2730 e5)
private abbrev e2732 : Expr := (Expr.const 318 [(Level.param 0),(Level.param 1),(Level.param 0)])
private abbrev e2733 : Expr := (Expr.app e2732 e8)
private abbrev e2734 : Expr := (Expr.app e2733 e7)
private abbrev e2735 : Expr := (Expr.app e2734 e8)
private abbrev e2736 : Expr := (Expr.pi e2731 e2735)
private abbrev e2737 : Expr := (Expr.pi e1102 e2736)
private abbrev e2738 : Expr := (Expr.pi e2 e2737)
private abbrev e2750 : Expr := (Expr.pi e8 e132)
private abbrev e2751 : Expr := (Expr.pi e8 e2750)
private abbrev e2752 : Expr := (Expr.pi e2731 e2751)
private abbrev e2753 : Expr := (Expr.pi e1102 e2752)
private abbrev e2754 : Expr := (Expr.pi e2 e2753)
private abbrev e2774 : Expr := (Expr.const 310 [(Level.param 0)])
private abbrev e2775 : Expr := (Expr.app e2774 e5)
private abbrev e2776 : Expr := (Expr.const 314 [(Level.param 0),Level.zero])
private abbrev e2777 : Expr := (Expr.app e2776 e7)
private abbrev e2778 : Expr := (Expr.app e2777 e1)
private abbrev e2779 : Expr := (Expr.pi e2775 e2778)
private abbrev e2780 : Expr := (Expr.pi e2 e2779)
private abbrev e2790 : Expr := (Expr.pi e1 e127)
private abbrev e2791 : Expr := (Expr.pi e7 e2790)
private abbrev e2792 : Expr := (Expr.pi e2775 e2791)
private abbrev e2793 : Expr := (Expr.pi e2 e2792)
private abbrev e2809 : Expr := (Expr.const 310 [Level.zero])
private abbrev e2810 : Expr := (Expr.app e2809 e1)
private abbrev e1179 : Expr := (Expr.pi e1 e31)
private abbrev e1248 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e2220 : Expr := (Expr.lam e1 e1)
private abbrev e2820 : Expr := (Expr.app e1248 e2220)
private abbrev e2821 : Expr := (Expr.app e2820 e5)
private abbrev e2822 : Expr := (Expr.pi e2821 e1)
private abbrev e2823 : Expr := (Expr.pi e1 e2822)
private abbrev e2824 : Expr := (Expr.pi e1 e2823)
private abbrev e611 : Expr := (Expr.const 22 [])
private abbrev e2825 : Expr := (Expr.app e8 e74)
private abbrev e2826 : Expr := (Expr.pi e611 e2825)
private abbrev e2827 : Expr := (Expr.pi e2826 e617)
private abbrev e2828 : Expr := (Expr.pi e1 e2827)
private abbrev e2829 : Expr := (Expr.pi e621 e2828)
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
private abbrev e1104 : Expr := (Expr.lam e119 e5)
private abbrev e1236 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e1237 : Expr := (Expr.app e1236 e8)
private abbrev e1238 : Expr := (Expr.app e1237 e7)
private abbrev e1239 : Expr := (Expr.app e1238 e5)
private abbrev e1240 : Expr := (Expr.proj 7 0 e1239)
private abbrev e1241 : Expr := (Expr.lam e1184 e1240)
private abbrev e1242 : Expr := (Expr.lam e1 e1241)
private abbrev e1243 : Expr := (Expr.lam e621 e1242)
private abbrev e1194 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e154 : Expr := (Expr.app e127 e5)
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
private abbrev e2717 : Expr := (Expr.proj 318 0 e5)
private abbrev e2718 : Expr := (Expr.lam e2712 e2717)
private abbrev e2719 : Expr := (Expr.lam e1107 e2718)
private abbrev e2720 : Expr := (Expr.lam e1102 e2719)
private abbrev e2721 : Expr := (Expr.lam e2 e2720)
private abbrev e2746 : Expr := (Expr.const 319 [(Level.param 0),(Level.param 1),(Level.param 0)])
private abbrev e2747 : Expr := (Expr.app e2746 e8)
private abbrev e2748 : Expr := (Expr.app e2747 e7)
private abbrev e2749 : Expr := (Expr.app e2748 e8)
private abbrev e2759 : Expr := (Expr.const 324 [(Level.param 0),(Level.param 1)])
private abbrev e2760 : Expr := (Expr.app e2759 e132)
private abbrev e2761 : Expr := (Expr.app e2760 e127)
private abbrev e2762 : Expr := (Expr.app e2761 e8)
private abbrev e2763 : Expr := (Expr.app e2762 e7)
private abbrev e2764 : Expr := (Expr.app e2763 e5)
private abbrev e2765 : Expr := (Expr.lam e8 e2764)
private abbrev e2766 : Expr := (Expr.lam e8 e2765)
private abbrev e2767 : Expr := (Expr.app e2749 e2766)
private abbrev e2768 : Expr := (Expr.lam e2731 e2767)
private abbrev e2769 : Expr := (Expr.lam e1102 e2768)
private abbrev e2770 : Expr := (Expr.lam e2 e2769)
private abbrev e2755 : Expr := (Expr.proj 314 0 e5)
private abbrev e2756 : Expr := (Expr.lam e2731 e2755)
private abbrev e2757 : Expr := (Expr.lam e1102 e2756)
private abbrev e2758 : Expr := (Expr.lam e2 e2757)
private abbrev e2787 : Expr := (Expr.const 315 [(Level.param 0),Level.zero])
private abbrev e2788 : Expr := (Expr.app e2787 e7)
private abbrev e2789 : Expr := (Expr.app e2788 e1)
private abbrev e2797 : Expr := (Expr.const 323 [(Level.param 0)])
private abbrev e2798 : Expr := (Expr.app e2797 e127)
private abbrev e2799 : Expr := (Expr.app e2798 e8)
private abbrev e2800 : Expr := (Expr.app e2799 e7)
private abbrev e2801 : Expr := (Expr.app e2800 e5)
private abbrev e2802 : Expr := (Expr.lam e1 e2801)
private abbrev e2803 : Expr := (Expr.lam e7 e2802)
private abbrev e2804 : Expr := (Expr.app e2789 e2803)
private abbrev e2805 : Expr := (Expr.lam e2775 e2804)
private abbrev e2806 : Expr := (Expr.lam e2 e2805)
private abbrev e2794 : Expr := (Expr.proj 310 0 e5)
private abbrev e2795 : Expr := (Expr.lam e2775 e2794)
private abbrev e2796 : Expr := (Expr.lam e2 e2795)
private abbrev e2816 : Expr := (Expr.const 311 [Level.zero])
private abbrev e2817 : Expr := (Expr.app e2816 e1)
private abbrev e2861 : Expr := (Expr.const 44 [])
private abbrev e2862 : Expr := (Expr.app e2817 e2861)
private abbrev e1244 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e2818 : Expr := (Expr.app e1244 e2220)
private abbrev e2819 : Expr := (Expr.app e2818 e5)
private abbrev e2856 : Expr := (Expr.const 43 [])
private abbrev e2857 : Expr := (Expr.app e2856 e7)
private abbrev e2858 : Expr := (Expr.app e2819 e2857)
private abbrev e2859 : Expr := (Expr.lam e1 e2858)
private abbrev e2860 : Expr := (Expr.lam e1 e2859)
private abbrev e2838 : Expr := (Expr.const 36 [(Level.succ Level.zero)])
private abbrev e2839 : Expr := (Expr.lam e1 e2822)
private abbrev e2840 : Expr := (Expr.app e2838 e2839)
private abbrev e2841 : Expr := (Expr.app e2840 e7)
private abbrev e2842 : Expr := (Expr.app e2820 e74)
private abbrev e1315 : Expr := (Expr.natLit 1)
private abbrev e1316 : Expr := (Expr.app e55 e1315)
private abbrev e1317 : Expr := (Expr.app e72 e1315)
private abbrev e1318 : Expr := (Expr.app e1316 e1317)
private abbrev e2843 : Expr := (Expr.lam e2842 e1318)
private abbrev e2844 : Expr := (Expr.lam e611 e2843)
private abbrev e2845 : Expr := (Expr.app e2841 e2844)
private abbrev e2846 : Expr := (Expr.app e2820 e76)
private abbrev e1293 : Expr := (Expr.proj 7 0 e5)
private abbrev e2847 : Expr := (Expr.app e2527 e1293)
private abbrev e2848 : Expr := (Expr.app e2847 e132)
private abbrev e2849 : Expr := (Expr.lam e2846 e2848)
private abbrev e2850 : Expr := (Expr.lam e1 e2849)
private abbrev e2851 : Expr := (Expr.app e2845 e2850)
private abbrev e2852 : Expr := (Expr.app e2851 e5)
private abbrev e2853 : Expr := (Expr.lam e2821 e2852)
private abbrev e2854 : Expr := (Expr.lam e1 e2853)
private abbrev e2855 : Expr := (Expr.lam e1 e2854)
private abbrev e1264 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e646 : Expr := (Expr.lam e1 e281)
private abbrev e2830 : Expr := (Expr.app e1264 e646)
private abbrev e2831 : Expr := (Expr.app e2830 e8)
private abbrev e649 : Expr := (Expr.const 23 [])
private abbrev e650 : Expr := (Expr.app e7 e649)
private abbrev e2832 : Expr := (Expr.app e2831 e650)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e652 : Expr := (Expr.lam e1 e521)
private abbrev e2833 : Expr := (Expr.app e2832 e652)
private abbrev e2834 : Expr := (Expr.lam e616 e2833)
private abbrev e2835 : Expr := (Expr.lam e2826 e2834)
private abbrev e2836 : Expr := (Expr.lam e1 e2835)
private abbrev e2837 : Expr := (Expr.lam e621 e2836)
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
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e4971 : Expr := (Expr.fvar 2 e4940)
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e2359 : Expr := (Expr.pi e1 e0)
private abbrev e7129 : Expr := (Expr.pi e28 e2359)
private abbrev e958 : Expr := (Expr.const 10 [Level.zero])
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
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7510 : Expr := (Expr.pi e1 e7509)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e627 : Expr := (Expr.app e127 e33)
private abbrev e628 : Expr := (Expr.pi e228 e627)
private abbrev e629 : Expr := (Expr.pi e1 e628)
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
private abbrev e7544 : Expr := (Expr.app e7543 e7486)
private abbrev e7529 : Expr := (Expr.app e7528 e7486)
private abbrev e7545 : Expr := (Expr.app e7487 e7)
private abbrev e7546 : Expr := (Expr.app e7545 e5)
private abbrev e7547 : Expr := (Expr.app e521 e7546)
private abbrev e7548 : Expr := (Expr.lam e1 e7547)
private abbrev e7549 : Expr := (Expr.lam e7536 e7548)
private abbrev e7673 : Expr := (Expr.lam e7509 e5)
private abbrev e7651 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e7674 : Expr := (Expr.app e7673 e0)
private abbrev e7652 : Expr := (Expr.app e7651 e0)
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
private abbrev e7911 : Expr := (Expr.app e7825 e127)
private abbrev e8053 : Expr := (Expr.app e7911 e7)
private abbrev e8054 : Expr := (Expr.app e8053 e638)
private abbrev e8055 : Expr := (Expr.app e8054 e8)
private abbrev e8056 : Expr := (Expr.lam e616 e8055)
private abbrev e8057 : Expr := (Expr.lam e622 e8056)
private abbrev e8058 : Expr := (Expr.lam e1 e8057)
private abbrev e8059 : Expr := (Expr.lam e2359 e8058)
private abbrev e7988 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e2305 : Expr := (Expr.const 1100 [])
private abbrev e4371 : Expr := (Expr.app e32 e74)
private abbrev e14521 : Expr := (Expr.fvar 3 e4940)
private abbrev e15818 : Expr := (Expr.const 87 [Level.zero,Level.zero,Level.zero])
private abbrev e15819 : Expr := (Expr.app e15818 e8)
private abbrev e15820 : Expr := (Expr.app e15819 e7)
private abbrev e15821 : Expr := (Expr.app e15820 e5)
private abbrev e16014 : Expr := (Expr.lam e15821 e2442)
private abbrev e16015 : Expr := (Expr.lam e7652 e16014)
private abbrev e16016 : Expr := (Expr.lam e0 e16015)
private abbrev e16017 : Expr := (Expr.lam e0 e16016)
private abbrev e16018 : Expr := (Expr.app e16017 e1)
private abbrev e16019 : Expr := (Expr.app e16018 e1)
private abbrev e16020 : Expr := (Expr.app e16019 e1)
private abbrev e16021 : Expr := (Expr.app e16020 e2666)
private abbrev e15826 : Expr := (Expr.app e15818 e1)
private abbrev e15827 : Expr := (Expr.app e15826 e7)
private abbrev e15828 : Expr := (Expr.app e15827 e5)
private abbrev e16024 : Expr := (Expr.lam e15828 e2442)
private abbrev e16025 : Expr := (Expr.lam e7652 e16024)
private abbrev e16026 : Expr := (Expr.lam e0 e16025)
private abbrev e16027 : Expr := (Expr.app e16026 e1)
private abbrev e15832 : Expr := (Expr.app e15826 e1)
private abbrev e15833 : Expr := (Expr.app e15832 e5)
private abbrev e16028 : Expr := (Expr.lam e15833 e2442)
private abbrev e16029 : Expr := (Expr.lam e7652 e16028)
private abbrev e16030 : Expr := (Expr.app e16029 e1)
private abbrev e15836 : Expr := (Expr.app e15832 e1)
private abbrev e16031 : Expr := (Expr.lam e15836 e2442)
private abbrev e16032 : Expr := (Expr.app e16031 e2666)
private abbrev e16033 : Expr := (Expr.proj 87 0 e2666)
private abbrev e15838 : Expr := (Expr.app e2490 e5)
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
private abbrev e16084 : Expr := (Expr.lam e15838 e2467)
private abbrev e16085 : Expr := (Expr.lam e0 e16084)
private abbrev e16086 : Expr := (Expr.app e16085 e1)
private abbrev e16087 : Expr := (Expr.app e16086 e2665)
private abbrev e16094 : Expr := (Expr.lam e2491 e2467)
private abbrev e16095 : Expr := (Expr.app e16094 e2665)
private abbrev e16096 : Expr := (Expr.proj 82 0 e2665)
private abbrev e16345 : Expr := (Expr.const 318 [Level.zero,Level.zero,Level.zero])
private abbrev e16346 : Expr := (Expr.app e16345 e8)
private abbrev e16347 : Expr := (Expr.app e16346 e7)
private abbrev e16348 : Expr := (Expr.app e16347 e5)
private abbrev e16349 : Expr := (Expr.pi e16348 e1116)
private abbrev e16350 : Expr := (Expr.pi e7652 e16349)
private abbrev e16351 : Expr := (Expr.pi e0 e16350)
private abbrev e16352 : Expr := (Expr.pi e0 e16351)
private abbrev e2722 : Expr := (Expr.const 321 [Level.zero,Level.zero,Level.zero])
private abbrev e16353 : Expr := (Expr.app e16345 e1)
private abbrev e16354 : Expr := (Expr.app e16353 e7)
private abbrev e16355 : Expr := (Expr.app e16354 e5)
private abbrev e7664 : Expr := (Expr.pi e1 e548)
private abbrev e16356 : Expr := (Expr.pi e16355 e7664)
private abbrev e16357 : Expr := (Expr.pi e7652 e16356)
private abbrev e16358 : Expr := (Expr.pi e0 e16357)
private abbrev e2723 : Expr := (Expr.app e2722 e1)
private abbrev e16359 : Expr := (Expr.app e16353 e1)
private abbrev e16360 : Expr := (Expr.app e16359 e5)
private abbrev e7670 : Expr := (Expr.pi e1 e2790)
private abbrev e16361 : Expr := (Expr.pi e16360 e7670)
private abbrev e16362 : Expr := (Expr.pi e7652 e16361)
private abbrev e2724 : Expr := (Expr.app e2723 e1)
private abbrev e16363 : Expr := (Expr.app e16359 e1)
private abbrev e16364 : Expr := (Expr.pi e16363 e1179)
private abbrev e2725 : Expr := (Expr.app e2724 e1)
private abbrev e16365 : Expr := (Expr.const 314 [Level.zero,Level.zero])
private abbrev e16366 : Expr := (Expr.app e16365 e7)
private abbrev e16367 : Expr := (Expr.app e16366 e5)
private abbrev e16368 : Expr := (Expr.app e16347 e8)
private abbrev e16369 : Expr := (Expr.pi e16367 e16368)
private abbrev e16370 : Expr := (Expr.pi e0 e16369)
private abbrev e16371 : Expr := (Expr.pi e0 e16370)
private abbrev e2771 : Expr := (Expr.const 322 [Level.zero,Level.zero])
private abbrev e16372 : Expr := (Expr.app e16365 e1)
private abbrev e16373 : Expr := (Expr.app e16372 e5)
private abbrev e16374 : Expr := (Expr.app e16354 e1)
private abbrev e16375 : Expr := (Expr.pi e16373 e16374)
private abbrev e16376 : Expr := (Expr.pi e0 e16375)
private abbrev e2772 : Expr := (Expr.app e2771 e1)
private abbrev e16377 : Expr := (Expr.app e16372 e1)
private abbrev e16378 : Expr := (Expr.pi e16377 e16363)
private abbrev e2773 : Expr := (Expr.app e2772 e1)
private abbrev e16379 : Expr := (Expr.app e2809 e5)
private abbrev e16380 : Expr := (Expr.app e16366 e1)
private abbrev e16381 : Expr := (Expr.pi e16379 e16380)
private abbrev e16382 : Expr := (Expr.pi e0 e16381)
private abbrev e2807 : Expr := (Expr.const 317 [Level.zero])
private abbrev e16383 : Expr := (Expr.pi e2810 e16377)
private abbrev e2808 : Expr := (Expr.app e2807 e1)
private abbrev e2863 : Expr := (Expr.const 313 [])
private abbrev e2864 : Expr := (Expr.app e2808 e2863)
private abbrev e2865 : Expr := (Expr.app e2773 e2864)
private abbrev e2866 : Expr := (Expr.app e2725 e2865)
private abbrev e16328 : Expr := (Expr.app e2866 e4352)
private abbrev e16341 : Expr := (Expr.app e16328 e4522)
private abbrev e16342 : Expr := (Expr.app e75 e16341)
private abbrev e16343 : Expr := (Expr.pi e4940 e16342)
private abbrev e16329 : Expr := (Expr.app e16328 e7)
private abbrev e16330 : Expr := (Expr.app e75 e16329)
private abbrev e16331 : Expr := (Expr.pi e4940 e16330)
private abbrev e16332 : Expr := (Expr.lam e1 e16331)
private abbrev e16333 : Expr := (Expr.app e958 e16332)
private abbrev e16340 : Expr := (Expr.app e16333 e4522)
private abbrev e16344 : Expr := (Expr.pi e16340 e16343)
private abbrev e16384 : Expr := (Expr.fvar 2 e16340)
private abbrev e16334 : Expr := (Expr.app e16333 e5)
private abbrev e16335 : Expr := (Expr.app e16328 e8)
private abbrev e16336 : Expr := (Expr.app e75 e16335)
private abbrev e16337 : Expr := (Expr.pi e4940 e16336)
private abbrev e16338 : Expr := (Expr.pi e16334 e16337)
private abbrev e16339 : Expr := (Expr.pi e1 e16338)
private abbrev e2867 : Expr := (Expr.app e2866 e127)
private abbrev e2868 : Expr := (Expr.app e2867 e7)
private abbrev e2869 : Expr := (Expr.app e75 e2868)
private abbrev e2870 : Expr := (Expr.pi e335 e2869)
private abbrev e2871 : Expr := (Expr.lam e1 e2870)
private abbrev e2872 : Expr := (Expr.app e958 e2871)
private abbrev e2873 : Expr := (Expr.app e2872 e5)
private abbrev e2874 : Expr := (Expr.app e2867 e8)
private abbrev e2875 : Expr := (Expr.app e75 e2874)
private abbrev e2876 : Expr := (Expr.pi e335 e2875)
private abbrev e2877 : Expr := (Expr.pi e2873 e2876)
private abbrev e2878 : Expr := (Expr.pi e1 e2877)
private abbrev e2879 : Expr := (Expr.pi e1 e2878)
private abbrev e2880 : Expr := (Expr.const 1105 [])
private abbrev e14492 : Expr := (Expr.pi e4940 e9)
private abbrev e14493 : Expr := (Expr.pi e1 e14492)
private abbrev e14494 : Expr := (Expr.pi e4940 e1726)
private abbrev e14495 : Expr := (Expr.pi e4940 e2384)
private abbrev e14496 : Expr := (Expr.pi e1 e14495)
private abbrev e14497 : Expr := (Expr.pi e14496 e138)
private abbrev e14498 : Expr := (Expr.pi e14494 e14497)
private abbrev e14499 : Expr := (Expr.pi e4940 e14498)
private abbrev e14500 : Expr := (Expr.pi e1 e14499)
private abbrev e14501 : Expr := (Expr.pi e14493 e14500)
private abbrev e16385 : Expr := (Expr.app e2880 e4352)
private abbrev e16425 : Expr := (Expr.pi e16340 e16342)
private abbrev e16426 : Expr := (Expr.lam e4940 e16425)
private abbrev e16386 : Expr := (Expr.app e16333 e7)
private abbrev e16387 : Expr := (Expr.pi e16386 e16336)
private abbrev e16388 : Expr := (Expr.lam e4940 e16387)
private abbrev e16389 : Expr := (Expr.lam e1 e16388)
private abbrev e16427 : Expr := (Expr.app e16389 e612)
private abbrev e16428 : Expr := (Expr.app e16427 e5)
private abbrev e16429 : Expr := (Expr.pi e4940 e16428)
private abbrev e16430 : Expr := (Expr.app e16389 e33)
private abbrev e16431 : Expr := (Expr.app e16430 e5)
private abbrev e16432 : Expr := (Expr.pi e4940 e16431)
private abbrev e16433 : Expr := (Expr.pi e1 e16432)
private abbrev e16434 : Expr := (Expr.app e16389 e127)
private abbrev e16435 : Expr := (Expr.app e16434 e8)
private abbrev e16436 : Expr := (Expr.pi e16433 e16435)
private abbrev e16437 : Expr := (Expr.pi e16429 e16436)
private abbrev e16438 : Expr := (Expr.pi e4940 e16437)
private abbrev e16439 : Expr := (Expr.pi e1 e16438)
private abbrev e16390 : Expr := (Expr.app e16385 e16389)
private abbrev e16440 : Expr := (Expr.app e16389 e4522)
private abbrev e16441 : Expr := (Expr.app e16440 e8)
private abbrev e16442 : Expr := (Expr.pi e16433 e16441)
private abbrev e16443 : Expr := (Expr.pi e16429 e16442)
private abbrev e16444 : Expr := (Expr.pi e4940 e16443)
private abbrev e16412 : Expr := (Expr.app e16390 e4522)
private abbrev e16445 : Expr := (Expr.app e16440 e14521)
private abbrev e16446 : Expr := (Expr.pi e16433 e16445)
private abbrev e16447 : Expr := (Expr.pi e16429 e16446)
private abbrev e16421 : Expr := (Expr.app e16412 e14521)
private abbrev e16393 : Expr := (Expr.app e16333 e612)
private abbrev e16449 : Expr := (Expr.app e75 e4371)
private abbrev e2904 : Expr := (Expr.app e2305 e74)
private abbrev e16450 : Expr := (Expr.pi e16393 e16449)
private abbrev e16394 : Expr := (Expr.lam e16393 e2904)
private abbrev e16448 : Expr := (Expr.fvar 1 e16393)
private abbrev e16451 : Expr := (Expr.pi e4940 e16450)
private abbrev e16395 : Expr := (Expr.lam e4940 e16394)
private abbrev e14462 : Expr := (Expr.fvar 1 e4940)
private abbrev e16453 : Expr := (Expr.app e16328 e612)
private abbrev e16454 : Expr := (Expr.app e75 e16453)
private abbrev e16455 : Expr := (Expr.pi e16393 e16454)
private abbrev e16456 : Expr := (Expr.lam e4940 e16455)
private abbrev e16457 : Expr := (Expr.app e16456 e14462)
private abbrev e16452 : Expr := (Expr.app e16427 e14462)
private abbrev e16458 : Expr := (Expr.app e4392 e16453)
private abbrev e16459 : Expr := (Expr.app e4392 e4371)
private abbrev e16460 : Expr := (Expr.app e4397 e4371)
private abbrev e16461 : Expr := (Expr.app e4397 e16453)
private abbrev e16462 : Expr := (Expr.app e4406 e16453)
private abbrev e16463 : Expr := (Expr.app e4406 e4371)
private abbrev e16464 : Expr := (Expr.lam e16348 e2717)
private abbrev e16465 : Expr := (Expr.lam e7652 e16464)
private abbrev e16466 : Expr := (Expr.lam e0 e16465)
private abbrev e16467 : Expr := (Expr.lam e0 e16466)
private abbrev e16468 : Expr := (Expr.app e16467 e1)
private abbrev e16469 : Expr := (Expr.app e16468 e1)
private abbrev e16470 : Expr := (Expr.app e16469 e1)
private abbrev e16471 : Expr := (Expr.app e16470 e2865)
private abbrev e16472 : Expr := (Expr.app e16471 e4352)
private abbrev e16473 : Expr := (Expr.app e16472 e612)
private abbrev e16474 : Expr := (Expr.lam e16355 e2717)
private abbrev e16475 : Expr := (Expr.lam e7652 e16474)
private abbrev e16476 : Expr := (Expr.lam e0 e16475)
private abbrev e16477 : Expr := (Expr.app e16476 e1)
private abbrev e16478 : Expr := (Expr.lam e16360 e2717)
private abbrev e16479 : Expr := (Expr.lam e7652 e16478)
private abbrev e16480 : Expr := (Expr.app e16479 e1)
private abbrev e16481 : Expr := (Expr.lam e16363 e2717)
private abbrev e16482 : Expr := (Expr.app e16481 e2865)
private abbrev e16483 : Expr := (Expr.proj 318 0 e2865)
private abbrev e16484 : Expr := (Expr.app e16483 e4352)
private abbrev e16485 : Expr := (Expr.app e16484 e612)
private abbrev e16486 : Expr := (Expr.const 319 [Level.zero,Level.zero,Level.zero])
private abbrev e16487 : Expr := (Expr.app e16486 e8)
private abbrev e16488 : Expr := (Expr.app e16487 e7)
private abbrev e16489 : Expr := (Expr.app e16488 e8)
private abbrev e16490 : Expr := (Expr.const 324 [Level.zero,Level.zero])
private abbrev e16491 : Expr := (Expr.app e16490 e132)
private abbrev e16492 : Expr := (Expr.app e16491 e127)
private abbrev e16493 : Expr := (Expr.app e16492 e8)
private abbrev e16494 : Expr := (Expr.app e16493 e7)
private abbrev e16495 : Expr := (Expr.app e16494 e5)
private abbrev e16496 : Expr := (Expr.lam e8 e16495)
private abbrev e16497 : Expr := (Expr.lam e8 e16496)
private abbrev e16498 : Expr := (Expr.app e16489 e16497)
private abbrev e16499 : Expr := (Expr.lam e16367 e16498)
private abbrev e16500 : Expr := (Expr.lam e0 e16499)
private abbrev e16501 : Expr := (Expr.lam e0 e16500)
private abbrev e16502 : Expr := (Expr.app e16501 e1)
private abbrev e16503 : Expr := (Expr.app e16502 e1)
private abbrev e16504 : Expr := (Expr.app e16503 e2864)
private abbrev e16505 : Expr := (Expr.app e16486 e1)
private abbrev e16506 : Expr := (Expr.app e16505 e7)
private abbrev e16507 : Expr := (Expr.app e16506 e1)
private abbrev e16508 : Expr := (Expr.app e16490 e1)
private abbrev e16509 : Expr := (Expr.app e16508 e127)
private abbrev e16510 : Expr := (Expr.app e16509 e8)
private abbrev e16511 : Expr := (Expr.app e16510 e7)
private abbrev e16512 : Expr := (Expr.app e16511 e5)
private abbrev e16513 : Expr := (Expr.lam e8 e16512)
private abbrev e16514 : Expr := (Expr.lam e1 e16513)
private abbrev e16515 : Expr := (Expr.app e16507 e16514)
private abbrev e16516 : Expr := (Expr.lam e16373 e16515)
private abbrev e16517 : Expr := (Expr.lam e0 e16516)
private abbrev e16518 : Expr := (Expr.app e16517 e1)
private abbrev e16519 : Expr := (Expr.app e16505 e1)
private abbrev e16520 : Expr := (Expr.app e16519 e1)
private abbrev e16521 : Expr := (Expr.app e16508 e1)
private abbrev e16522 : Expr := (Expr.app e16521 e8)
private abbrev e16523 : Expr := (Expr.app e16522 e7)
private abbrev e16524 : Expr := (Expr.app e16523 e5)
private abbrev e16525 : Expr := (Expr.lam e1 e16524)
private abbrev e16526 : Expr := (Expr.lam e1 e16525)
private abbrev e16527 : Expr := (Expr.app e16520 e16526)
private abbrev e16528 : Expr := (Expr.lam e16377 e16527)
private abbrev e16529 : Expr := (Expr.app e16528 e2864)
private abbrev e16530 : Expr := (Expr.app e16521 e2864)
private abbrev e16531 : Expr := (Expr.app e16530 e7)
private abbrev e16532 : Expr := (Expr.app e16531 e5)
private abbrev e16533 : Expr := (Expr.lam e1 e16532)
private abbrev e16534 : Expr := (Expr.lam e1 e16533)
private abbrev e16535 : Expr := (Expr.app e16520 e16534)
private abbrev e16536 : Expr := (Expr.app e16534 e4352)
private abbrev e16537 : Expr := (Expr.app e16530 e4352)
private abbrev e16538 : Expr := (Expr.app e16537 e5)
private abbrev e16539 : Expr := (Expr.lam e1 e16538)
private abbrev e16540 : Expr := (Expr.app e16539 e612)
private abbrev e16541 : Expr := (Expr.app e16537 e612)
private abbrev e16542 : Expr := (Expr.lam e16367 e2755)
private abbrev e16543 : Expr := (Expr.lam e0 e16542)
private abbrev e16544 : Expr := (Expr.lam e0 e16543)
private abbrev e16545 : Expr := (Expr.app e16544 e1)
private abbrev e16546 : Expr := (Expr.app e16545 e1)
private abbrev e16547 : Expr := (Expr.app e16546 e2864)
private abbrev e16548 : Expr := (Expr.app e16547 e4352)
private abbrev e16549 : Expr := (Expr.app e16548 e612)
private abbrev e16550 : Expr := (Expr.lam e16373 e2755)
private abbrev e16551 : Expr := (Expr.lam e0 e16550)
private abbrev e16552 : Expr := (Expr.app e16551 e1)
private abbrev e16553 : Expr := (Expr.lam e16377 e2755)
private abbrev e16554 : Expr := (Expr.app e16553 e2864)
private abbrev e16555 : Expr := (Expr.proj 314 0 e2864)
private abbrev e16556 : Expr := (Expr.app e16555 e4352)
private abbrev e16557 : Expr := (Expr.app e16556 e612)
private abbrev e16558 : Expr := (Expr.const 315 [Level.zero,Level.zero])
private abbrev e16559 : Expr := (Expr.app e16558 e7)
private abbrev e16560 : Expr := (Expr.app e16559 e1)
private abbrev e16561 : Expr := (Expr.const 323 [Level.zero])
private abbrev e16562 : Expr := (Expr.app e16561 e127)
private abbrev e16563 : Expr := (Expr.app e16562 e8)
private abbrev e16564 : Expr := (Expr.app e16563 e7)
private abbrev e16565 : Expr := (Expr.app e16564 e5)
private abbrev e16566 : Expr := (Expr.lam e1 e16565)
private abbrev e16567 : Expr := (Expr.lam e7 e16566)
private abbrev e16568 : Expr := (Expr.app e16560 e16567)
private abbrev e16569 : Expr := (Expr.lam e16379 e16568)
private abbrev e16570 : Expr := (Expr.lam e0 e16569)
private abbrev e16571 : Expr := (Expr.app e16570 e1)
private abbrev e16572 : Expr := (Expr.app e16571 e2863)
private abbrev e16573 : Expr := (Expr.app e16558 e1)
private abbrev e16574 : Expr := (Expr.app e16573 e1)
private abbrev e16575 : Expr := (Expr.app e16561 e1)
private abbrev e16576 : Expr := (Expr.app e16575 e8)
private abbrev e16577 : Expr := (Expr.app e16576 e7)
private abbrev e16578 : Expr := (Expr.app e16577 e5)
private abbrev e16579 : Expr := (Expr.lam e1 e16578)
private abbrev e16580 : Expr := (Expr.lam e1 e16579)
private abbrev e16581 : Expr := (Expr.app e16574 e16580)
private abbrev e16582 : Expr := (Expr.lam e2810 e16581)
private abbrev e16583 : Expr := (Expr.app e16582 e2863)
private abbrev e16584 : Expr := (Expr.app e16575 e2863)
private abbrev e16585 : Expr := (Expr.app e16584 e7)
private abbrev e16586 : Expr := (Expr.app e16585 e5)
private abbrev e16587 : Expr := (Expr.lam e1 e16586)
private abbrev e16588 : Expr := (Expr.lam e1 e16587)
private abbrev e16589 : Expr := (Expr.app e16574 e16588)
private abbrev e16590 : Expr := (Expr.app e16588 e4352)
private abbrev e16591 : Expr := (Expr.app e16584 e4352)
private abbrev e16592 : Expr := (Expr.app e16591 e5)
private abbrev e16593 : Expr := (Expr.lam e1 e16592)
private abbrev e16594 : Expr := (Expr.app e16593 e612)
private abbrev e16595 : Expr := (Expr.app e16591 e612)
private abbrev e16596 : Expr := (Expr.lam e16379 e2794)
private abbrev e16597 : Expr := (Expr.lam e0 e16596)
private abbrev e16598 : Expr := (Expr.app e16597 e1)
private abbrev e16599 : Expr := (Expr.app e16598 e2863)
private abbrev e16600 : Expr := (Expr.app e16599 e4352)
private abbrev e16601 : Expr := (Expr.app e16600 e612)
private abbrev e16602 : Expr := (Expr.lam e2810 e2794)
private abbrev e16603 : Expr := (Expr.app e16602 e2863)
private abbrev e16604 : Expr := (Expr.proj 310 0 e2863)
private abbrev e16605 : Expr := (Expr.app e16604 e4352)
private abbrev e16606 : Expr := (Expr.app e16605 e612)
private abbrev e16398 : Expr := (Expr.app e2861 e4352)
private abbrev e16607 : Expr := (Expr.app e16398 e612)
private abbrev e16610 : Expr := (Expr.app e2856 e4352)
private abbrev e16611 : Expr := (Expr.app e2819 e16610)
private abbrev e16612 : Expr := (Expr.lam e1 e16611)
private abbrev e16608 : Expr := (Expr.app e2860 e4352)
private abbrev e16613 : Expr := (Expr.app e16612 e612)
private abbrev e16609 : Expr := (Expr.app e16608 e612)
private abbrev e16614 : Expr := (Expr.app e2818 e612)
private abbrev e16615 : Expr := (Expr.app e16614 e16610)
private abbrev e16616 : Expr := (Expr.app e7802 e2220)
private abbrev e16617 : Expr := (Expr.app e16616 e612)
private abbrev e16618 : Expr := (Expr.app e16617 e16610)
private abbrev e16619 : Expr := (Expr.app e2220 e7)
private abbrev e16620 : Expr := (Expr.pi e2821 e16619)
private abbrev e16621 : Expr := (Expr.pi e1 e16620)
private abbrev e16622 : Expr := (Expr.app e7795 e2220)
private abbrev e16623 : Expr := (Expr.app e16622 e7)
private abbrev e16624 : Expr := (Expr.app e16623 e5)
private abbrev e16625 : Expr := (Expr.proj 7 0 e16624)
private abbrev e16626 : Expr := (Expr.lam e16621 e16625)
private abbrev e16627 : Expr := (Expr.lam e1 e16626)
private abbrev e16628 : Expr := (Expr.app e16627 e612)
private abbrev e16629 : Expr := (Expr.app e16622 e612)
private abbrev e16630 : Expr := (Expr.app e16629 e5)
private abbrev e16631 : Expr := (Expr.proj 7 0 e16630)
private abbrev e16632 : Expr := (Expr.lam e16621 e16631)
private abbrev e16633 : Expr := (Expr.app e16632 e16610)
private abbrev e16634 : Expr := (Expr.app e16629 e16610)
private abbrev e16635 : Expr := (Expr.proj 7 0 e16634)
private abbrev e16636 : Expr := (Expr.app e7855 e2220)
private abbrev e16637 : Expr := (Expr.app e16636 e612)
private abbrev e16638 : Expr := (Expr.app e16637 e16610)
private abbrev e16639 : Expr := (Expr.app e2220 e5)
private abbrev e16640 : Expr := (Expr.app e7826 e16639)
private abbrev e16641 : Expr := (Expr.app e16640 e2821)
private abbrev e16642 : Expr := (Expr.lam e1 e16641)
private abbrev e16643 : Expr := (Expr.app e7825 e16642)
private abbrev e16644 : Expr := (Expr.app e2220 e612)
private abbrev e16645 : Expr := (Expr.app e7833 e16644)
private abbrev e16646 : Expr := (Expr.app e16645 e7486)
private abbrev e16647 : Expr := (Expr.app e16646 e7837)
private abbrev e16648 : Expr := (Expr.app e16647 e7836)
private abbrev e16649 : Expr := (Expr.app e16643 e16648)
private abbrev e16650 : Expr := (Expr.app e2220 e33)
private abbrev e16651 : Expr := (Expr.app e7833 e16650)
private abbrev e16652 : Expr := (Expr.app e7826 e16619)
private abbrev e16653 : Expr := (Expr.app e2820 e7)
private abbrev e16654 : Expr := (Expr.app e16652 e16653)
private abbrev e16655 : Expr := (Expr.app e16651 e16654)
private abbrev e16656 : Expr := (Expr.app e16655 e1226)
private abbrev e16657 : Expr := (Expr.app e16656 e5)
private abbrev e16658 : Expr := (Expr.lam e16641 e16657)
private abbrev e16659 : Expr := (Expr.lam e1 e16658)
private abbrev e16660 : Expr := (Expr.app e16649 e16659)
private abbrev e16661 : Expr := (Expr.app e16660 e7)
private abbrev e16662 : Expr := (Expr.lam e16621 e16661)
private abbrev e16663 : Expr := (Expr.lam e1 e16662)
private abbrev e16664 : Expr := (Expr.app e16663 e612)
private abbrev e16665 : Expr := (Expr.app e16660 e612)
private abbrev e16666 : Expr := (Expr.lam e16621 e16665)
private abbrev e16667 : Expr := (Expr.app e16666 e16610)
private abbrev e16668 : Expr := (Expr.app e16610 e612)
private abbrev e16669 : Expr := (Expr.app e16668 e7836)
private abbrev e16670 : Expr := (Expr.app e16646 e16669)
private abbrev e16671 : Expr := (Expr.app e16670 e7836)
private abbrev e16672 : Expr := (Expr.app e16643 e16671)
private abbrev e16673 : Expr := (Expr.app e16610 e33)
private abbrev e16674 : Expr := (Expr.app e16673 e5)
private abbrev e16675 : Expr := (Expr.app e16655 e16674)
private abbrev e16676 : Expr := (Expr.app e16675 e5)
private abbrev e16677 : Expr := (Expr.lam e16641 e16676)
private abbrev e16678 : Expr := (Expr.lam e1 e16677)
private abbrev e16679 : Expr := (Expr.app e16672 e16678)
private abbrev e16680 : Expr := (Expr.app e16679 e612)
private abbrev e8137 : Expr := (Expr.lam e629 e7)
private abbrev e8138 : Expr := (Expr.lam e626 e8137)
private abbrev e8140 : Expr := (Expr.lam e2359 e8138)
private abbrev e16681 : Expr := (Expr.app e8140 e16642)
private abbrev e16682 : Expr := (Expr.app e16681 e16671)
private abbrev e16683 : Expr := (Expr.app e16682 e16678)
private abbrev e16684 : Expr := (Expr.app e16642 e612)
private abbrev e16685 : Expr := (Expr.app e16642 e5)
private abbrev e16686 : Expr := (Expr.app e16642 e33)
private abbrev e16687 : Expr := (Expr.pi e16685 e16686)
private abbrev e16688 : Expr := (Expr.pi e1 e16687)
private abbrev e16689 : Expr := (Expr.lam e16688 e7)
private abbrev e16690 : Expr := (Expr.lam e16684 e16689)
private abbrev e16691 : Expr := (Expr.app e16690 e16671)
private abbrev e16692 : Expr := (Expr.lam e16688 e16671)
private abbrev e16693 : Expr := (Expr.app e16692 e16678)
private abbrev e16694 : Expr := (Expr.app e2855 e4352)
private abbrev e16695 : Expr := (Expr.app e16694 e612)
private abbrev e16696 : Expr := (Expr.app e16695 e7836)
private abbrev e16697 : Expr := (Expr.app e2847 e4352)
private abbrev e16698 : Expr := (Expr.lam e2846 e16697)
private abbrev e16699 : Expr := (Expr.lam e1 e16698)
private abbrev e16700 : Expr := (Expr.app e2845 e16699)
private abbrev e16701 : Expr := (Expr.app e16700 e5)
private abbrev e16702 : Expr := (Expr.lam e2821 e16701)
private abbrev e16703 : Expr := (Expr.lam e1 e16702)
private abbrev e16704 : Expr := (Expr.app e16703 e612)
private abbrev e16705 : Expr := (Expr.app e2820 e612)
private abbrev e16706 : Expr := (Expr.app e2840 e612)
private abbrev e16707 : Expr := (Expr.app e16706 e2844)
private abbrev e16708 : Expr := (Expr.app e16707 e16699)
private abbrev e16709 : Expr := (Expr.app e16708 e5)
private abbrev e16710 : Expr := (Expr.lam e16705 e16709)
private abbrev e16711 : Expr := (Expr.app e16710 e7836)
private abbrev e16712 : Expr := (Expr.app e16708 e7836)
private abbrev e16713 : Expr := (Expr.app e7988 e646)
private abbrev e16714 : Expr := (Expr.app e16713 e8)
private abbrev e16715 : Expr := (Expr.app e16714 e650)
private abbrev e16716 : Expr := (Expr.app e16715 e652)
private abbrev e16717 : Expr := (Expr.lam e616 e16716)
private abbrev e16718 : Expr := (Expr.lam e2826 e16717)
private abbrev e16719 : Expr := (Expr.lam e1 e16718)
private abbrev e16720 : Expr := (Expr.lam e2359 e16719)
private abbrev e16721 : Expr := (Expr.app e16720 e2839)
private abbrev e16722 : Expr := (Expr.app e16721 e612)
private abbrev e16723 : Expr := (Expr.app e16722 e2844)
private abbrev e16724 : Expr := (Expr.app e16723 e16699)
private abbrev e16725 : Expr := (Expr.app e16724 e7836)
private abbrev e16726 : Expr := (Expr.app e2839 e74)
private abbrev e16727 : Expr := (Expr.pi e611 e16726)
private abbrev e16728 : Expr := (Expr.app e2839 e76)
private abbrev e16729 : Expr := (Expr.pi e1 e16728)
private abbrev e16730 : Expr := (Expr.app e2839 e5)
private abbrev e16731 : Expr := (Expr.lam e1 e16730)
private abbrev e16732 : Expr := (Expr.app e7988 e16731)
private abbrev e16733 : Expr := (Expr.app e16732 e8)
private abbrev e16734 : Expr := (Expr.app e16733 e650)
private abbrev e16735 : Expr := (Expr.app e16734 e652)
private abbrev e16736 : Expr := (Expr.lam e16729 e16735)
private abbrev e16737 : Expr := (Expr.lam e16727 e16736)
private abbrev e16738 : Expr := (Expr.lam e1 e16737)
private abbrev e16739 : Expr := (Expr.app e16738 e612)
private abbrev e16740 : Expr := (Expr.app e16732 e612)
private abbrev e16741 : Expr := (Expr.app e16740 e650)
private abbrev e16742 : Expr := (Expr.app e16741 e652)
private abbrev e16743 : Expr := (Expr.lam e16729 e16742)
private abbrev e16744 : Expr := (Expr.lam e16727 e16743)
private abbrev e16745 : Expr := (Expr.app e16744 e2844)
private abbrev e16746 : Expr := (Expr.app e2844 e649)
private abbrev e16747 : Expr := (Expr.app e16740 e16746)
private abbrev e16748 : Expr := (Expr.app e16747 e652)
private abbrev e16749 : Expr := (Expr.lam e16729 e16748)
private abbrev e16750 : Expr := (Expr.app e16749 e16699)
private abbrev e16751 : Expr := (Expr.app e16699 e5)
private abbrev e16752 : Expr := (Expr.lam e1 e16751)
private abbrev e16753 : Expr := (Expr.app e16747 e16752)
private abbrev e16754 : Expr := (Expr.app e16753 e7836)
private abbrev e16755 : Expr := (Expr.app e8059 e16731)
private abbrev e16756 : Expr := (Expr.app e16755 e612)
private abbrev e16757 : Expr := (Expr.app e16756 e16746)
private abbrev e16758 : Expr := (Expr.app e16757 e16752)
private abbrev e16759 : Expr := (Expr.app e16758 e7836)
private abbrev e16760 : Expr := (Expr.app e16731 e612)
private abbrev e16761 : Expr := (Expr.app e16731 e76)
private abbrev e16762 : Expr := (Expr.pi e1 e16761)
private abbrev e16763 : Expr := (Expr.app e7825 e16731)
private abbrev e16764 : Expr := (Expr.app e16763 e7)
private abbrev e16765 : Expr := (Expr.app e16731 e5)
private abbrev e16766 : Expr := (Expr.lam e16765 e216)
private abbrev e16767 : Expr := (Expr.lam e1 e16766)
private abbrev e16768 : Expr := (Expr.app e16764 e16767)
private abbrev e16769 : Expr := (Expr.app e16768 e8)
private abbrev e16770 : Expr := (Expr.lam e16762 e16769)
private abbrev e16771 : Expr := (Expr.lam e16760 e16770)
private abbrev e16772 : Expr := (Expr.lam e1 e16771)
private abbrev e16773 : Expr := (Expr.app e16772 e612)
private abbrev e16774 : Expr := (Expr.app e16768 e612)
private abbrev e16775 : Expr := (Expr.lam e16762 e16774)
private abbrev e16776 : Expr := (Expr.lam e16760 e16775)
private abbrev e16777 : Expr := (Expr.app e16776 e16746)
private abbrev e16778 : Expr := (Expr.app e16763 e16746)
private abbrev e16779 : Expr := (Expr.app e16778 e16767)
private abbrev e16780 : Expr := (Expr.app e16779 e612)
private abbrev e16781 : Expr := (Expr.lam e16762 e16780)
private abbrev e16782 : Expr := (Expr.app e16781 e16752)
private abbrev e16783 : Expr := (Expr.app e16752 e7)
private abbrev e16784 : Expr := (Expr.lam e16765 e16783)
private abbrev e16785 : Expr := (Expr.lam e1 e16784)
private abbrev e16786 : Expr := (Expr.app e16778 e16785)
private abbrev e16787 : Expr := (Expr.app e16786 e612)
private abbrev e16788 : Expr := (Expr.app e8140 e16731)
private abbrev e16789 : Expr := (Expr.app e16788 e16746)
private abbrev e16790 : Expr := (Expr.app e16789 e16785)
private abbrev e16791 : Expr := (Expr.app e16731 e33)
private abbrev e16792 : Expr := (Expr.pi e16765 e16791)
private abbrev e16793 : Expr := (Expr.pi e1 e16792)
private abbrev e16794 : Expr := (Expr.lam e16793 e7)
private abbrev e16795 : Expr := (Expr.lam e16760 e16794)
private abbrev e16796 : Expr := (Expr.app e16795 e16746)
private abbrev e16797 : Expr := (Expr.lam e16793 e16746)
private abbrev e16798 : Expr := (Expr.app e16797 e16785)
private abbrev e16799 : Expr := (Expr.app e2843 e7836)
private abbrev e16422 : Expr := (Expr.app e16421 e16395)
private abbrev e16800 : Expr := (Expr.app e16333 e6099)
private abbrev e2909 : Expr := (Expr.const 1104 [])
private abbrev e16801 : Expr := (Expr.app e16398 e4522)
private abbrev e16817 : Expr := (Expr.app e75 e16801)
private abbrev e16818 : Expr := (Expr.app e2667 e16801)
private abbrev e16819 : Expr := (Expr.app e16818 e8)
private abbrev e16820 : Expr := (Expr.app e75 e16819)
private abbrev e16821 : Expr := (Expr.pi e333 e16820)
private abbrev e16822 : Expr := (Expr.pi e16817 e16821)
private abbrev e16823 : Expr := (Expr.pi e1 e16822)
private abbrev e16802 : Expr := (Expr.app e2909 e16801)
private abbrev e16824 : Expr := (Expr.app e16818 e4352)
private abbrev e16825 : Expr := (Expr.app e75 e16824)
private abbrev e16826 : Expr := (Expr.pi e4940 e16825)
private abbrev e16827 : Expr := (Expr.pi e16817 e16826)
private abbrev e16803 : Expr := (Expr.app e16802 e4352)
private abbrev e16812 : Expr := (Expr.fvar 3 e16800)
private abbrev e16828 : Expr := (Expr.app e7496 e16332)
private abbrev e16829 : Expr := (Expr.app e16828 e6099)
private abbrev e16830 : Expr := (Expr.app e16332 e7)
private abbrev e16831 : Expr := (Expr.app e7488 e16830)
private abbrev e16832 : Expr := (Expr.app e16831 e5)
private abbrev e16833 : Expr := (Expr.lam e0 e16832)
private abbrev e16834 : Expr := (Expr.lam e1 e16833)
private abbrev e16835 : Expr := (Expr.app e7487 e16834)
private abbrev e16836 : Expr := (Expr.app e16835 e5)
private abbrev e16837 : Expr := (Expr.lam e1 e16836)
private abbrev e16838 : Expr := (Expr.app e16837 e6099)
private abbrev e16839 : Expr := (Expr.app e16835 e6099)
private abbrev e16840 : Expr := (Expr.app e7529 e16834)
private abbrev e16841 : Expr := (Expr.app e16840 e4522)
private abbrev e16842 : Expr := (Expr.app e7549 e16834)
private abbrev e16843 : Expr := (Expr.app e16834 e5)
private abbrev e16844 : Expr := (Expr.app e16843 e16836)
private abbrev e16845 : Expr := (Expr.lam e1 e16844)
private abbrev e16846 : Expr := (Expr.app e16845 e4522)
private abbrev e16847 : Expr := (Expr.app e16834 e4522)
private abbrev e16848 : Expr := (Expr.app e16835 e4522)
private abbrev e16849 : Expr := (Expr.app e16847 e16848)
private abbrev e16850 : Expr := (Expr.app e16332 e4522)
private abbrev e16851 : Expr := (Expr.app e7488 e16850)
private abbrev e16852 : Expr := (Expr.app e16851 e5)
private abbrev e16853 : Expr := (Expr.lam e0 e16852)
private abbrev e16854 : Expr := (Expr.app e16853 e16848)
private abbrev e16855 : Expr := (Expr.app e16851 e16848)
private abbrev e16813 : Expr := (Expr.proj 7 0 e16812)
private abbrev e16814 : Expr := (Expr.app e16813 e4971)
private abbrev e16862 : Expr := (Expr.app e4392 e16341)
private abbrev e16863 : Expr := (Expr.app e4392 e16801)
private abbrev e16864 : Expr := (Expr.app e4397 e16801)
private abbrev e16865 : Expr := (Expr.app e4397 e16341)
private abbrev e16866 : Expr := (Expr.app e4406 e16341)
private abbrev e16867 : Expr := (Expr.app e4406 e16801)
private abbrev e16868 : Expr := (Expr.app e16472 e4522)
private abbrev e16869 : Expr := (Expr.app e16484 e4522)
private abbrev e16870 : Expr := (Expr.app e16539 e4522)
private abbrev e16871 : Expr := (Expr.app e16537 e4522)
private abbrev e16872 : Expr := (Expr.app e16548 e4522)
private abbrev e16873 : Expr := (Expr.app e16556 e4522)
private abbrev e16874 : Expr := (Expr.app e16593 e4522)
private abbrev e16875 : Expr := (Expr.app e16591 e4522)
private abbrev e16876 : Expr := (Expr.app e16600 e4522)
private abbrev e16877 : Expr := (Expr.app e16605 e4522)
private abbrev e16815 : Expr := (Expr.app e16803 e16814)
private abbrev e16816 : Expr := (Expr.app e16815 e4971)
private abbrev e16878 : Expr := (Expr.pi e16800 e16825)
private abbrev e16808 : Expr := (Expr.app e1293 e4971)
private abbrev e16809 : Expr := (Expr.app e16803 e16808)
private abbrev e16810 : Expr := (Expr.app e16809 e4971)
private abbrev e16811 : Expr := (Expr.lam e16800 e16810)
private abbrev e16879 : Expr := (Expr.pi e4940 e16878)
private abbrev e1780 : Expr := (Expr.app e1293 e7)
private abbrev e16804 : Expr := (Expr.app e16803 e1780)
private abbrev e16805 : Expr := (Expr.app e16804 e7)
private abbrev e16806 : Expr := (Expr.lam e16800 e16805)
private abbrev e16807 : Expr := (Expr.lam e4940 e16806)
private abbrev e16397 : Expr := (Expr.app e16333 e33)
private abbrev e16399 : Expr := (Expr.app e16398 e8)
private abbrev e16880 : Expr := (Expr.app e2667 e16399)
private abbrev e16881 : Expr := (Expr.app e16880 e4352)
private abbrev e16882 : Expr := (Expr.app e75 e16881)
private abbrev e16883 : Expr := (Expr.pi e16397 e16882)
private abbrev e16884 : Expr := (Expr.pi e4940 e16883)
private abbrev e16885 : Expr := (Expr.pi e1 e16884)
private abbrev e16400 : Expr := (Expr.app e2909 e16399)
private abbrev e16401 : Expr := (Expr.app e16400 e4352)
private abbrev e16402 : Expr := (Expr.app e16401 e1780)
private abbrev e16403 : Expr := (Expr.app e16402 e7)
private abbrev e16404 : Expr := (Expr.lam e16397 e16403)
private abbrev e16405 : Expr := (Expr.lam e4940 e16404)
private abbrev e16406 : Expr := (Expr.lam e1 e16405)
private abbrev e16890 : Expr := (Expr.app e16328 e6099)
private abbrev e16891 : Expr := (Expr.app e75 e16890)
private abbrev e16892 : Expr := (Expr.pi e16800 e16891)
private abbrev e16893 : Expr := (Expr.lam e4940 e16892)
private abbrev e16886 : Expr := (Expr.app e16389 e6099)
private abbrev e16894 : Expr := (Expr.app e16893 e4971)
private abbrev e16889 : Expr := (Expr.app e16886 e4971)
private abbrev e16896 : Expr := (Expr.app e4392 e16890)
private abbrev e16897 : Expr := (Expr.app e4392 e16824)
private abbrev e16898 : Expr := (Expr.app e4397 e16824)
private abbrev e16899 : Expr := (Expr.app e4397 e16890)
private abbrev e16900 : Expr := (Expr.app e4406 e16890)
private abbrev e16901 : Expr := (Expr.app e4406 e16824)
private abbrev e16902 : Expr := (Expr.app e16021 e16801)
private abbrev e16903 : Expr := (Expr.app e16902 e4352)
private abbrev e16904 : Expr := (Expr.app e16472 e6099)
private abbrev e16905 : Expr := (Expr.app e16484 e6099)
private abbrev e16906 : Expr := (Expr.app e16033 e16801)
private abbrev e16907 : Expr := (Expr.app e16906 e4352)
private abbrev e16908 : Expr := (Expr.app e16076 e16801)
private abbrev e16909 : Expr := (Expr.app e16072 e16801)
private abbrev e16910 : Expr := (Expr.app e16909 e5)
private abbrev e16911 : Expr := (Expr.lam e1 e16910)
private abbrev e16912 : Expr := (Expr.app e16911 e4352)
private abbrev e16913 : Expr := (Expr.app e16909 e4352)
private abbrev e16914 : Expr := (Expr.app e16539 e6099)
private abbrev e16915 : Expr := (Expr.app e16537 e6099)
private abbrev e16916 : Expr := (Expr.app e16548 e6099)
private abbrev e16917 : Expr := (Expr.app e16087 e16801)
private abbrev e16918 : Expr := (Expr.app e16917 e4352)
private abbrev e16919 : Expr := (Expr.app e16096 e16801)
private abbrev e16920 : Expr := (Expr.app e16919 e4352)
private abbrev e16921 : Expr := (Expr.app e16556 e6099)
private abbrev e16922 : Expr := (Expr.app e16593 e6099)
private abbrev e16923 : Expr := (Expr.app e16591 e6099)
private abbrev e16924 : Expr := (Expr.app e2527 e16801)
private abbrev e16925 : Expr := (Expr.app e16924 e4352)
private abbrev e16926 : Expr := (Expr.app e16600 e6099)
private abbrev e16927 : Expr := (Expr.app e16605 e6099)
private abbrev e16928 : Expr := (Expr.app e16398 e6099)
private abbrev e16930 : Expr := (Expr.app e16612 e6099)
private abbrev e16929 : Expr := (Expr.app e16608 e6099)
private abbrev e16931 : Expr := (Expr.app e2818 e6099)
private abbrev e16932 : Expr := (Expr.app e16931 e16610)
private abbrev e16933 : Expr := (Expr.app e16616 e6099)
private abbrev e16934 : Expr := (Expr.app e16933 e16610)
private abbrev e16935 : Expr := (Expr.app e16627 e6099)
private abbrev e16936 : Expr := (Expr.app e16622 e6099)
private abbrev e16937 : Expr := (Expr.app e16936 e5)
private abbrev e16938 : Expr := (Expr.proj 7 0 e16937)
private abbrev e16939 : Expr := (Expr.lam e16621 e16938)
private abbrev e16940 : Expr := (Expr.app e16939 e16610)
private abbrev e16941 : Expr := (Expr.app e16936 e16610)
private abbrev e16942 : Expr := (Expr.proj 7 0 e16941)
private abbrev e16943 : Expr := (Expr.app e16636 e6099)
private abbrev e16944 : Expr := (Expr.app e16943 e16610)
private abbrev e16945 : Expr := (Expr.app e16663 e6099)
private abbrev e16946 : Expr := (Expr.app e16660 e6099)
private abbrev e16947 : Expr := (Expr.lam e16621 e16946)
private abbrev e16948 : Expr := (Expr.app e16947 e16610)
private abbrev e16949 : Expr := (Expr.app e16679 e6099)
private abbrev e7912 : Expr := (Expr.app e7911 e8)
private abbrev e7913 : Expr := (Expr.app e7912 e7)
private abbrev e7914 : Expr := (Expr.app e7913 e5)
private abbrev e7915 : Expr := (Expr.app e521 e7914)
private abbrev e7916 : Expr := (Expr.lam e1 e7915)
private abbrev e7917 : Expr := (Expr.lam e629 e7916)
private abbrev e7918 : Expr := (Expr.lam e626 e7917)
private abbrev e7919 : Expr := (Expr.lam e2359 e7918)
private abbrev e16950 : Expr := (Expr.app e7919 e16642)
private abbrev e16951 : Expr := (Expr.app e16950 e16671)
private abbrev e16952 : Expr := (Expr.app e16951 e16678)
private abbrev e16953 : Expr := (Expr.app e16952 e4522)
private abbrev e16954 : Expr := (Expr.app e16643 e8)
private abbrev e16955 : Expr := (Expr.app e16954 e7)
private abbrev e16956 : Expr := (Expr.app e16955 e5)
private abbrev e16957 : Expr := (Expr.app e521 e16956)
private abbrev e16958 : Expr := (Expr.lam e1 e16957)
private abbrev e16959 : Expr := (Expr.lam e16688 e16958)
private abbrev e16960 : Expr := (Expr.lam e16684 e16959)
private abbrev e16961 : Expr := (Expr.app e16960 e16671)
private abbrev e16962 : Expr := (Expr.app e16672 e7)
private abbrev e16963 : Expr := (Expr.app e16962 e5)
private abbrev e16964 : Expr := (Expr.app e521 e16963)
private abbrev e16965 : Expr := (Expr.lam e1 e16964)
private abbrev e16966 : Expr := (Expr.lam e16688 e16965)
private abbrev e16967 : Expr := (Expr.app e16966 e16678)
private abbrev e16968 : Expr := (Expr.app e16678 e5)
private abbrev e16969 : Expr := (Expr.app e16679 e5)
private abbrev e16970 : Expr := (Expr.app e16968 e16969)
private abbrev e16971 : Expr := (Expr.lam e1 e16970)
private abbrev e16972 : Expr := (Expr.app e16971 e4522)
private abbrev e16973 : Expr := (Expr.app e16678 e4522)
private abbrev e16974 : Expr := (Expr.app e16679 e4522)
private abbrev e16975 : Expr := (Expr.app e16973 e16974)
private abbrev e16976 : Expr := (Expr.app e2220 e4522)
private abbrev e16977 : Expr := (Expr.app e7826 e16976)
private abbrev e16978 : Expr := (Expr.app e2820 e4522)
private abbrev e16979 : Expr := (Expr.app e16977 e16978)
private abbrev e16980 : Expr := (Expr.app e2220 e6099)
private abbrev e16981 : Expr := (Expr.app e7833 e16980)
private abbrev e16982 : Expr := (Expr.app e16981 e16979)
private abbrev e16983 : Expr := (Expr.app e16610 e6099)
private abbrev e16984 : Expr := (Expr.app e16983 e5)
private abbrev e16985 : Expr := (Expr.app e16982 e16984)
private abbrev e16986 : Expr := (Expr.app e16985 e5)
private abbrev e16987 : Expr := (Expr.lam e16979 e16986)
private abbrev e16988 : Expr := (Expr.app e16987 e16974)
private abbrev e16989 : Expr := (Expr.app e16983 e16974)
private abbrev e16990 : Expr := (Expr.app e16982 e16989)
private abbrev e16991 : Expr := (Expr.app e16990 e16974)
private abbrev e16992 : Expr := (Expr.app e16694 e6099)
private abbrev e16993 : Expr := (Expr.app e16992 e16974)
private abbrev e16994 : Expr := (Expr.app e16703 e6099)
private abbrev e16995 : Expr := (Expr.app e2820 e6099)
private abbrev e16996 : Expr := (Expr.app e2840 e6099)
private abbrev e16997 : Expr := (Expr.app e16996 e2844)
private abbrev e16998 : Expr := (Expr.app e16997 e16699)
private abbrev e16999 : Expr := (Expr.app e16998 e5)
private abbrev e17000 : Expr := (Expr.lam e16995 e16999)
private abbrev e17001 : Expr := (Expr.app e17000 e16974)
private abbrev e17002 : Expr := (Expr.app e16998 e16974)
private abbrev e17003 : Expr := (Expr.app e16721 e6099)
private abbrev e17004 : Expr := (Expr.app e17003 e2844)
private abbrev e17005 : Expr := (Expr.app e17004 e16699)
private abbrev e17006 : Expr := (Expr.app e17005 e16974)
private abbrev e17007 : Expr := (Expr.app e16738 e6099)
private abbrev e17008 : Expr := (Expr.app e16732 e6099)
private abbrev e17009 : Expr := (Expr.app e17008 e650)
private abbrev e17010 : Expr := (Expr.app e17009 e652)
private abbrev e17011 : Expr := (Expr.lam e16729 e17010)
private abbrev e17012 : Expr := (Expr.lam e16727 e17011)
private abbrev e17013 : Expr := (Expr.app e17012 e2844)
private abbrev e17014 : Expr := (Expr.app e17008 e16746)
private abbrev e17015 : Expr := (Expr.app e17014 e652)
private abbrev e17016 : Expr := (Expr.lam e16729 e17015)
private abbrev e17017 : Expr := (Expr.app e17016 e16699)
private abbrev e17018 : Expr := (Expr.app e17014 e16752)
private abbrev e17019 : Expr := (Expr.app e17018 e16974)
private abbrev e17020 : Expr := (Expr.app e16755 e6099)
private abbrev e17021 : Expr := (Expr.app e17020 e16746)
private abbrev e17022 : Expr := (Expr.app e17021 e16752)
private abbrev e17023 : Expr := (Expr.app e17022 e16974)
private abbrev e17024 : Expr := (Expr.app e16772 e6099)
private abbrev e17025 : Expr := (Expr.app e16768 e6099)
private abbrev e17026 : Expr := (Expr.lam e16762 e17025)
private abbrev e17027 : Expr := (Expr.lam e16760 e17026)
private abbrev e17028 : Expr := (Expr.app e17027 e16746)
private abbrev e17029 : Expr := (Expr.app e16779 e6099)
private abbrev e17030 : Expr := (Expr.lam e16762 e17029)
private abbrev e17031 : Expr := (Expr.app e17030 e16752)
private abbrev e17032 : Expr := (Expr.app e16786 e6099)
private abbrev e17033 : Expr := (Expr.app e7919 e16731)
private abbrev e17034 : Expr := (Expr.app e17033 e16746)
private abbrev e17035 : Expr := (Expr.app e17034 e16785)
private abbrev e17036 : Expr := (Expr.app e17035 e4522)
private abbrev e17037 : Expr := (Expr.app e16763 e8)
private abbrev e17038 : Expr := (Expr.app e17037 e7)
private abbrev e17039 : Expr := (Expr.app e17038 e5)
private abbrev e17040 : Expr := (Expr.app e521 e17039)
private abbrev e17041 : Expr := (Expr.lam e1 e17040)
private abbrev e17042 : Expr := (Expr.lam e16793 e17041)
private abbrev e17043 : Expr := (Expr.lam e16760 e17042)
private abbrev e17044 : Expr := (Expr.app e17043 e16746)
private abbrev e17045 : Expr := (Expr.app e16778 e7)
private abbrev e17046 : Expr := (Expr.app e17045 e5)
private abbrev e17047 : Expr := (Expr.app e521 e17046)
private abbrev e17048 : Expr := (Expr.lam e1 e17047)
private abbrev e17049 : Expr := (Expr.lam e16793 e17048)
private abbrev e17050 : Expr := (Expr.app e17049 e16785)
private abbrev e17051 : Expr := (Expr.app e16785 e5)
private abbrev e17052 : Expr := (Expr.app e16786 e5)
private abbrev e17053 : Expr := (Expr.app e17051 e17052)
private abbrev e17054 : Expr := (Expr.lam e1 e17053)
private abbrev e17055 : Expr := (Expr.app e17054 e4522)
private abbrev e17056 : Expr := (Expr.app e16785 e4522)
private abbrev e17057 : Expr := (Expr.app e16786 e4522)
private abbrev e17058 : Expr := (Expr.app e17056 e17057)
private abbrev e17059 : Expr := (Expr.app e16731 e4522)
private abbrev e17060 : Expr := (Expr.app e16752 e4522)
private abbrev e17061 : Expr := (Expr.lam e17059 e17060)
private abbrev e17062 : Expr := (Expr.app e17061 e17057)
private abbrev e17063 : Expr := (Expr.app e16699 e4522)
private abbrev e17064 : Expr := (Expr.lam e16995 e16697)
private abbrev e17065 : Expr := (Expr.app e17064 e16974)
private abbrev e17066 : Expr := (Expr.proj 7 0 e16974)
private abbrev e17067 : Expr := (Expr.app e2527 e17066)
private abbrev e17068 : Expr := (Expr.app e17067 e4352)
private abbrev e17070 : Expr := (Expr.app e16612 e4522)
private abbrev e17069 : Expr := (Expr.app e16608 e4522)
private abbrev e17071 : Expr := (Expr.app e2818 e4522)
private abbrev e17072 : Expr := (Expr.app e17071 e16610)
private abbrev e17073 : Expr := (Expr.app e16616 e4522)
private abbrev e17074 : Expr := (Expr.app e17073 e16610)
private abbrev e17075 : Expr := (Expr.app e16627 e4522)
private abbrev e17076 : Expr := (Expr.app e16622 e4522)
private abbrev e17077 : Expr := (Expr.app e17076 e5)
private abbrev e17078 : Expr := (Expr.proj 7 0 e17077)
private abbrev e17079 : Expr := (Expr.lam e16621 e17078)
private abbrev e17080 : Expr := (Expr.app e17079 e16610)
private abbrev e17081 : Expr := (Expr.app e17076 e16610)
private abbrev e17082 : Expr := (Expr.proj 7 0 e17081)
private abbrev e17083 : Expr := (Expr.app e16636 e4522)
private abbrev e17084 : Expr := (Expr.app e17083 e16610)
private abbrev e17085 : Expr := (Expr.app e16663 e4522)
private abbrev e17086 : Expr := (Expr.app e16660 e4522)
private abbrev e17087 : Expr := (Expr.lam e16621 e17086)
private abbrev e17088 : Expr := (Expr.app e17087 e16610)
private abbrev e16895 : Expr := (Expr.fvar 2 e16800)
private abbrev e16887 : Expr := (Expr.app e16886 e5)
private abbrev e16888 : Expr := (Expr.pi e4940 e16887)
private abbrev e16423 : Expr := (Expr.app e16422 e16406)
private abbrev e17089 : Expr := (Expr.app e16426 e14521)
private abbrev e16424 : Expr := (Expr.app e16423 e16384)
private abbrev e16413 : Expr := (Expr.app e16412 e5)
private abbrev e16414 : Expr := (Expr.app e16413 e16395)
private abbrev e16415 : Expr := (Expr.app e16414 e16406)
private abbrev e16419 : Expr := (Expr.app e16415 e16384)
private abbrev e16420 : Expr := (Expr.lam e4940 e16419)
private abbrev e16416 : Expr := (Expr.app e16415 e7)
private abbrev e16417 : Expr := (Expr.lam e4940 e16416)
private abbrev e16418 : Expr := (Expr.lam e16340 e16417)
private abbrev e16391 : Expr := (Expr.app e16390 e8)
private abbrev e16392 : Expr := (Expr.app e16391 e5)
private abbrev e16396 : Expr := (Expr.app e16392 e16395)
private abbrev e16407 : Expr := (Expr.app e16396 e16406)
private abbrev e16408 : Expr := (Expr.app e16407 e7)
private abbrev e16409 : Expr := (Expr.lam e4940 e16408)
private abbrev e16410 : Expr := (Expr.lam e16334 e16409)
private abbrev e16411 : Expr := (Expr.lam e1 e16410)
private abbrev e2881 : Expr := (Expr.app e2880 e127)
private abbrev e343 : Expr := (Expr.app e75 e132)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e372 : Expr := (Expr.app e75 e286)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e2882 : Expr := (Expr.app e2866 e291)
private abbrev e2883 : Expr := (Expr.app e2882 e7)
private abbrev e2884 : Expr := (Expr.app e75 e2883)
private abbrev e2885 : Expr := (Expr.pi e372 e2884)
private abbrev e2886 : Expr := (Expr.lam e1 e2885)
private abbrev e2887 : Expr := (Expr.app e958 e2886)
private abbrev e2888 : Expr := (Expr.app e2887 e7)
private abbrev e2889 : Expr := (Expr.app e2866 e286)
private abbrev e2890 : Expr := (Expr.app e2889 e8)
private abbrev e2891 : Expr := (Expr.app e75 e2890)
private abbrev e2892 : Expr := (Expr.pi e2888 e2891)
private abbrev e2893 : Expr := (Expr.lam e343 e2892)
private abbrev e2894 : Expr := (Expr.lam e1 e2893)
private abbrev e2895 : Expr := (Expr.app e2881 e2894)
private abbrev e2896 : Expr := (Expr.app e2895 e8)
private abbrev e2897 : Expr := (Expr.app e2896 e5)
private abbrev e2898 : Expr := (Expr.app e2889 e7)
private abbrev e2899 : Expr := (Expr.app e75 e2898)
private abbrev e2900 : Expr := (Expr.pi e359 e2899)
private abbrev e2901 : Expr := (Expr.lam e1 e2900)
private abbrev e2902 : Expr := (Expr.app e958 e2901)
private abbrev e2903 : Expr := (Expr.app e2902 e612)
private abbrev e2905 : Expr := (Expr.lam e2903 e2904)
private abbrev e2906 : Expr := (Expr.lam e336 e2905)
private abbrev e2907 : Expr := (Expr.app e2897 e2906)
private abbrev e2908 : Expr := (Expr.app e2887 e33)
private abbrev e2910 : Expr := (Expr.app e2861 e286)
private abbrev e2911 : Expr := (Expr.app e2910 e8)
private abbrev e2912 : Expr := (Expr.app e2909 e2911)
private abbrev e2913 : Expr := (Expr.app e2912 e286)
private abbrev e2914 : Expr := (Expr.app e2913 e1780)
private abbrev e2915 : Expr := (Expr.app e2914 e7)
private abbrev e2916 : Expr := (Expr.lam e2908 e2915)
private abbrev e2917 : Expr := (Expr.lam e343 e2916)
private abbrev e2918 : Expr := (Expr.lam e1 e2917)
private abbrev e2919 : Expr := (Expr.app e2907 e2918)
private abbrev e2920 : Expr := (Expr.app e2919 e7)
private abbrev e2921 : Expr := (Expr.lam e335 e2920)
private abbrev e2922 : Expr := (Expr.lam e2873 e2921)
private abbrev e2923 : Expr := (Expr.lam e1 e2922)
private abbrev e2924 : Expr := (Expr.lam e1 e2923)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 1100 0 e78 0
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  c63 : G.1.constType 10 1 e938 0
  c71 : G.1.constType 81 1 e1103 0
  c80 : G.1.constType 14 1 e1187 0
  c81 : G.1.constType 13 1 e1193 0
  c140 : G.1.constType 1105 0 e2392 0
  c144 : G.1.constType 90 3 e2441 0
  c148 : G.1.constType 85 1 e2466 0
  c149 : G.1.constType 91 1 e2475 0
  c150 : G.1.constType 86 0 e2491 0
  c157 : G.1.constType 1104 0 e2674 0
  c159 : G.1.constType 321 3 e2716 0
  c161 : G.1.constType 322 2 e2738 0
  c164 : G.1.constType 324 2 e2754 0
  c165 : G.1.constType 317 1 e2780 0
  c168 : G.1.constType 323 1 e2793 0
  c169 : G.1.constType 313 0 e2810 0
  c171 : G.1.constType 44 0 e1179 0
  c172 : G.1.constType 43 0 e2824 0
  c173 : G.1.constType 36 1 e2829 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v52 : G.1.constValue 11 e644 0
  v63 : G.1.constValue 10 e957 0
  v71 : G.1.constValue 81 e1104 0
  v80 : G.1.constValue 14 e1243 0
  v81 : G.1.constValue 13 e1235 0
  v144 : G.1.constValue 90 e2446 0
  v148 : G.1.constValue 85 e2469 0
  v149 : G.1.constValue 91 e2489 0
  v150 : G.1.constValue 86 e2528 0
  v159 : G.1.constValue 321 e2721 0
  v161 : G.1.constValue 322 e2770 0
  v164 : G.1.constValue 324 e2758 0
  v165 : G.1.constValue 317 e2806 0
  v168 : G.1.constValue 323 e2796 0
  v169 : G.1.constValue 313 e2862 0
  v171 : G.1.constValue 44 e2860 0
  v172 : G.1.constValue 43 e2855 0
  v173 : G.1.constValue 36 e2837 0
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
  plain52 : G.1.natOpClass 11 = 0
  elim52 : G.1.eliminator 11 = false
  plain63 : G.1.natOpClass 10 = 0
  elim63 : G.1.eliminator 10 = false
  plain71 : G.1.natOpClass 81 = 0
  elim71 : G.1.eliminator 81 = false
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
  elim151 : G.1.eliminator 35 = false
  plain159 : G.1.natOpClass 321 = 0
  elim159 : G.1.eliminator 321 = false
  plain161 : G.1.natOpClass 322 = 0
  elim161 : G.1.eliminator 322 = false
  plain164 : G.1.natOpClass 324 = 0
  elim164 : G.1.eliminator 324 = false
  plain165 : G.1.natOpClass 317 = 0
  elim165 : G.1.eliminator 317 = false
  plain168 : G.1.natOpClass 323 = 0
  elim168 : G.1.eliminator 323 = false
  plain169 : G.1.natOpClass 313 = 0
  elim169 : G.1.eliminator 313 = false
  plain172 : G.1.natOpClass 43 = 0
  elim172 : G.1.eliminator 43 = false
  plain173 : G.1.natOpClass 36 = 0
  elim173 : G.1.eliminator 36 = false
  hmul : NatWitnessHMul.Slots G
  hpow : NatWitnessHPow.Slots G
  lt : NatWitnessLT.Slots G
  mul : NatWitnessMul.Slots G
  natpow : NatWitnessNatPow.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  pow : NatWitnessPow.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class6 : G.1.natOpClass 70 = 0
  class8 : G.1.natOpClass 2 = 15
  class53 : G.1.natOpClass 3 = 0
  class81 : G.1.natOpClass 13 = 0
  class151 : G.1.natOpClass 35 = 3
  class171 : G.1.natOpClass 44 = 7
  recKind53 : G.1.kind 3 = .recursorSlot
  recPrivate53 : G.1.slotPrivate 3 = false
  recData53 : G.1.recData 3 3 0 0
  isInd1 : G.2.isInd 0 = true
  indPrivate1 : G.1.slotPrivate 0 = false
  indData1 : G.2.indData 0 0 0 2 1
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false
  notCtor33231 : G.1.kind 13 ≠ .ctorSlot
  notCtor33234 : G.1.kind 3 ≠ .ctorSlot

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

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1953 (s : Reads G) : Core.Check G.1 G.2 e4971 e4940 :=
  baseFull (.check_fvar 2 e4940 ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8194 (s : Reads G) : Core.Check G.1 G.2 e958 e7129 :=
  baseFull (.check_const 10 1 0 [Level.zero] e938 e7129 rfl s.c63 (by lv) ⟨by decide, by decide⟩)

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

private theorem h9099 (s : Reads G) : Core.Red G.1 G.2 e958 e7496 :=
  baseFull (.red_delta 10 1 0 [Level.zero] e957 e938 e7496 rfl s.plain63 s.elim63 s.v63 s.c63 (by lv) ⟨by decide, by decide⟩)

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

private theorem h9855 (s : Reads G) : Core.Red G.1 G.2 e1244 e7802 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e1243 e1187 e7802 rfl s.plain80 s.elim80 s.v80 s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h9945 (s : Reads G) : Core.Red G.1 G.2 e7795 e7855 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e1235 e1193 e7855 rfl s.plain81 s.elim81 s.v81 s.c81 (by lv) ⟨by decide, by decide⟩)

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

private theorem h10384 (s : Reads G) : Core.Red G.1 G.2 e7988 e8059 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e644 e625 e8059 rfl s.plain52 s.elim52 s.v52 s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h11526 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4522 true :=
  baseFull (.stuck_fvar e4522 e1 1 [] (by decide) (Spine.spine_head e4522 (fun _ _ h => nomatch h)))

private theorem h11527 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6099 false :=
  baseFull (.stuck_succ 2 e4522 e4522 true (by decide) s.class8 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h11526 s))

private theorem h11528 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6099 e4522 :=
  baseFull (.nat_safe_stuck e32 e4522 (h11527 s) ⟨by decide, by decide⟩)

private theorem h22823 (s : Reads G) : Core.Infer G.1 G.2 e4522 e1 :=
  baseFull (.infer_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h23427 (s : Reads G) : Core.Check G.1 G.2 e2305 e78 :=
  baseFull (.check_const 1100 0 0 [] e78 e78 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

private theorem h23830 (s : Reads G) : Core.Red G.1 G.2 e7296 e56 :=
  baseFull (.red_trans e7296 e7297 e56 (h8576 s) (h8592 s) ⟨by decide, by decide⟩)

private theorem h23831 (s : Reads G) : Core.Red G.1 G.2 e7291 e56 :=
  baseFull (.red_trans e7291 e7296 e56 (h8572 s) (h23830 s) ⟨by decide, by decide⟩)

private theorem h23832 (s : Reads G) : Core.Red G.1 G.2 e74 e56 :=
  baseFull (.red_trans e74 e7291 e56 (h8562 s) (h23831 s) ⟨by decide, by decide⟩)

private theorem h24599 (s : Reads G) : Core.Red G.1 G.2 e4371 e1315 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e31 e74 e56 NaturalLiteral.boundedOne true (fun _ => h23832 s) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h26290 (s : Reads G) : Core.Check G.1 G.2 e14521 e4940 :=
  baseFull (.check_fvar 3 e4940 ⟨by decide, by decide⟩)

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

private theorem h30930 (s : Reads G) : Core.Red G.1 G.2 e16048 e16085 :=
  baseFull (.red_delta 85 1 0 [Level.zero] e2469 e2466 e16085 rfl s.plain148 s.elim148 s.v148 s.c148 (by lv) ⟨by decide, by decide⟩)

private theorem h30931 (s : Reads G) : Core.Red G.1 G.2 e16063 e16086 :=
  baseFull (.red_app e16048 e16085 e1 (h30930 s) ⟨by decide, by decide⟩)

private theorem h30932 (s : Reads G) : Core.Red G.1 G.2 e16072 e16087 :=
  baseFull (.red_app e16063 e16086 e2665 (h30931 s) ⟨by decide, by decide⟩)

private theorem h30941 (s : Reads G) : Core.Red G.1 G.2 e16086 e16094 :=
  baseFull (.red_beta e0 e16084 e1 e16094 (by exact plugCorrect [e1] rfl e16084 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30942 (s : Reads G) : Core.Red G.1 G.2 e16087 e16095 :=
  baseFull (.red_app e16086 e16094 e2665 (h30941 s) ⟨by decide, by decide⟩)

private theorem h30945 (s : Reads G) : Core.Red G.1 G.2 e16095 e16096 :=
  baseFull (.red_beta e2491 e2467 e2665 e16096 (by exact plugCorrect [e2665] rfl e2467 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h30946 (s : Reads G) : Core.Red G.1 G.2 e16087 e16096 :=
  baseFull (.red_trans e16087 e16095 e16096 (h30942 s) (h30945 s) ⟨by decide, by decide⟩)

private theorem h30950 (s : Reads G) : Core.Red G.1 G.2 e2665 e2528 :=
  baseFull (.red_delta 86 0 0 [] e2528 e2491 e2528 rfl s.plain150 s.elim150 s.v150 s.c150 (by lv) ⟨by decide, by decide⟩)

private theorem h30955 (s : Reads G) : Core.Red G.1 G.2 e16096 e2527 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 82 0 e2665 e2528 e2527 (.inr (h30950 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨83,1,1,0,0,[Level.zero],[e1,e2527],s.mul.fields,by decide,s.mul.parent,IotaWitness.spine 83 [Level.zero] [e1,e2527],getOfLookup rfl,⟨rfl,⟨0,s.mul.data⟩,rfl,s.mul.universes.symm⟩⟩

private theorem h31592 (s : Reads G) : Core.Check G.1 G.2 e2722 e16352 :=
  baseFull (.check_const 321 3 0 [Level.zero,Level.zero,Level.zero] e2716 e16352 rfl s.c159 (by lv) ⟨by decide, by decide⟩)

private theorem h31600 (s : Reads G) : Core.Check G.1 G.2 e2723 e16358 :=
  baseFull (.check_app e2722 e1 e16352 e0 e16351 e0 e16358 (h31592 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e16351 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31606 (s : Reads G) : Core.Check G.1 G.2 e2724 e16362 :=
  baseFull (.check_app e2723 e1 e16358 e0 e16357 e0 e16362 (h31600 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e16357 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31610 (s : Reads G) : Core.Check G.1 G.2 e2725 e16364 :=
  baseFull (.check_app e2724 e1 e16362 e7652 e16361 e0 e16364 (h31606 s) (.inl rfl) (h1 s) (fun _ => h9593 s) (by exact plugCorrect [e1] rfl e16361 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31634 (s : Reads G) : Core.Check G.1 G.2 e2771 e16371 :=
  baseFull (.check_const 322 2 0 [Level.zero,Level.zero] e2738 e16371 rfl s.c161 (by lv) ⟨by decide, by decide⟩)

private theorem h31641 (s : Reads G) : Core.Check G.1 G.2 e2772 e16376 :=
  baseFull (.check_app e2771 e1 e16371 e0 e16370 e0 e16376 (h31634 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e16370 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31646 (s : Reads G) : Core.Check G.1 G.2 e2773 e16378 :=
  baseFull (.check_app e2772 e1 e16376 e0 e16375 e0 e16378 (h31641 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e16375 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31656 (s : Reads G) : Core.Check G.1 G.2 e2807 e16382 :=
  baseFull (.check_const 317 1 0 [Level.zero] e2780 e16382 rfl s.c165 (by lv) ⟨by decide, by decide⟩)

private theorem h31661 (s : Reads G) : Core.Check G.1 G.2 e2808 e16383 :=
  baseFull (.check_app e2807 e1 e16382 e0 e16381 e0 e16383 (h31656 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e16381 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31663 (s : Reads G) : Core.Check G.1 G.2 e2863 e2810 :=
  baseFull (.check_const 313 0 0 [] e2810 e2810 rfl s.c169 (by lv) ⟨by decide, by decide⟩)

private theorem h31665 (s : Reads G) : Core.Check G.1 G.2 e2864 e16377 :=
  baseFull (.check_app e2808 e2863 e16383 e2810 e16377 e2810 e16377 (h31661 s) (.inl rfl) (h31663 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2863] rfl e16377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31667 (s : Reads G) : Core.Check G.1 G.2 e2865 e16363 :=
  baseFull (.check_app e2773 e2864 e16378 e16377 e16363 e16377 e16363 (h31646 s) (.inl rfl) (h31665 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2864] rfl e16363 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31669 (s : Reads G) : Core.Check G.1 G.2 e2866 e1179 :=
  baseFull (.check_app e2725 e2865 e16364 e16363 e1179 e16363 e1179 (h31610 s) (.inl rfl) (h31667 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2865] rfl e1179 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31670 (s : Reads G) : Core.Check G.1 G.2 e16328 e31 :=
  baseFull (.check_app e2866 e4352 e1179 e1 e31 e1 e31 (h31669 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31671 (s : Reads G) : Core.Check G.1 G.2 e16341 e1 :=
  baseFull (.check_app e16328 e4522 e31 e1 e1 e1 e1 (h31670 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31673 (s : Reads G) : Core.Check G.1 G.2 e16342 e9 :=
  baseFull (.check_app e75 e16341 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h31671 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16341] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31674 (s : Reads G) : Core.Check G.1 G.2 e16343 e9 :=
  baseFull (.check_pi e4940 e16342 e16342 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4971] rfl e16342 0 (by decide)) (h1900 s) (.inl rfl) (h31673 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31675 (s : Reads G) : Core.Check G.1 G.2 e16332 e28 :=
  baseFull (.check_lam e1 e16331 e16343 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e16331 0 (by decide)) (h1 s) (.inl rfl) (h31674 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31677 (s : Reads G) : Core.Check G.1 G.2 e16333 e2359 :=
  baseFull (.check_app e958 e16332 e7129 e28 e2359 e28 e2359 (h8194 s) (.inl rfl) (h31675 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16332] rfl e2359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31678 (s : Reads G) : Core.Check G.1 G.2 e16340 e0 :=
  baseFull (.check_app e16333 e4522 e2359 e1 e0 e1 e0 (h31677 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31680 (s : Reads G) : Core.Check G.1 G.2 e16344 e9 :=
  baseFull (.check_pi e16340 e16343 e16343 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e16384] rfl e16343 0 (by decide)) (h31678 s) (.inl rfl) (h31674 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31681 (s : Reads G) : Core.Check G.1 G.2 e16339 e9 :=
  baseFull (.check_pi e1 e16338 e16344 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e16338 0 (by decide)) (h1 s) (.inl rfl) (h31680 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31682 (s : Reads G) : Core.Check G.1 G.2 e2879 e9 :=
  baseFull (.check_pi e1 e2878 e16339 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2878 0 (by decide)) (h1 s) (.inl rfl) (h31681 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31761 (s : Reads G) : Core.Check G.1 G.2 e2880 e2392 :=
  baseFull (.check_const 1105 0 0 [] e2392 e2392 rfl s.c140 (by lv) ⟨by decide, by decide⟩)

private theorem h31762 (s : Reads G) : Core.Check G.1 G.2 e16385 e14501 :=
  baseFull (.check_app e2880 e4352 e2392 e1 e2391 e1 e14501 (h31761 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e2391 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31769 (s : Reads G) : Core.Check G.1 G.2 e16425 e9 :=
  baseFull (.check_pi e16340 e16342 e16342 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e16384] rfl e16342 0 (by decide)) (h31678 s) (.inl rfl) (h31673 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h31770 (s : Reads G) : Core.Check G.1 G.2 e16426 e14492 :=
  baseFull (.check_lam e4940 e16425 e16425 e9 e9 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e16425 0 (by decide)) (h1900 s) (.inl rfl) (h31769 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31771 (s : Reads G) : Core.Check G.1 G.2 e16389 e14493 :=
  baseFull (.check_lam e1 e16388 e16426 e14492 e14492 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e16388 0 (by decide)) (h1 s) (.inl rfl) (h31770 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31800 (s : Reads G) : Core.Check G.1 G.2 e16390 e16439 :=
  baseFull (.check_app e16385 e16389 e14501 e14493 e14500 e14493 e16439 (h31762 s) (.inl rfl) (h31771 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16389] rfl e14500 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31809 (s : Reads G) : Core.Check G.1 G.2 e16412 e16444 :=
  baseFull (.check_app e16390 e4522 e16439 e1 e16438 e1 e16444 (h31800 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e16438 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31816 (s : Reads G) : Core.Check G.1 G.2 e16421 e16447 :=
  baseFull (.check_app e16412 e14521 e16444 e4940 e16443 e4940 e16447 (h31809 s) (.inl rfl) (h26290 s) (fun h => (h rfl).elim) (by exact plugCorrect [e14521] rfl e16443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31818 (s : Reads G) : Core.Check G.1 G.2 e16393 e0 :=
  baseFull (.check_app e16333 e612 e2359 e1 e0 e1 e0 (h31677 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31822 (s : Reads G) : Core.Check G.1 G.2 e2904 e16449 :=
  baseFull (.check_app e2305 e74 e78 e1 e77 e1 e16449 (h23427 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e77 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31824 (s : Reads G) : Core.Check G.1 G.2 e16394 e16450 :=
  baseFull (.check_lam e16393 e2904 e2904 e16449 e16449 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e16448] rfl e2904 0 (by decide)) (h31818 s) (.inl rfl) (h31822 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31826 (s : Reads G) : Core.Check G.1 G.2 e16395 e16451 :=
  baseFull (.check_lam e4940 e16394 e16394 e16450 e16450 e9 1 Level.zero (by decide) (by exact plugCorrect [e14462] rfl e16394 0 (by decide)) (h1900 s) (.inl rfl) (h31824 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h31838 (s : Reads G) : Core.Red G.1 G.2 e16427 e16456 :=
  baseFull (.red_beta e1 e16388 e612 e16456 (by exact plugCorrect [e612] rfl e16388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31839 (s : Reads G) : Core.Red G.1 G.2 e16452 e16457 :=
  baseFull (.red_app e16427 e16456 e14462 (h31838 s) ⟨by decide, by decide⟩)

private theorem h31841 (s : Reads G) : Core.Red G.1 G.2 e16457 e16455 :=
  baseFull (.red_beta e4940 e16455 e14462 e16455 (by exact plugCorrect [e14462] rfl e16455 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31842 (s : Reads G) : Core.Red G.1 G.2 e16452 e16455 :=
  baseFull (.red_trans e16452 e16457 e16455 (h31839 s) (h31841 s) ⟨by decide, by decide⟩)

private theorem h31845 (s : Reads G) : Core.Red G.1 G.2 e16454 e16458 :=
  baseFull (.red_app e75 e4392 e16453 (h140 s) ⟨by decide, by decide⟩)

private theorem h31846 (s : Reads G) : Core.Red G.1 G.2 e16449 e16459 :=
  baseFull (.red_app e75 e4392 e4371 (h140 s) ⟨by decide, by decide⟩)

private theorem h31847 (s : Reads G) : Core.Red G.1 G.2 e16459 e16460 :=
  baseFull (.red_app e4392 e4397 e4371 (h151 s) ⟨by decide, by decide⟩)

private theorem h31848 (s : Reads G) : Core.Red G.1 G.2 e16458 e16461 :=
  baseFull (.red_app e4392 e4397 e16453 (h151 s) ⟨by decide, by decide⟩)

private theorem h31849 (s : Reads G) : Core.Red G.1 G.2 e16461 e16462 :=
  baseFull (.red_app e4397 e4406 e16453 (h184 s) ⟨by decide, by decide⟩)

private theorem h31850 (s : Reads G) : Core.Red G.1 G.2 e16460 e16463 :=
  baseFull (.red_app e4397 e4406 e4371 (h184 s) ⟨by decide, by decide⟩)

private theorem h31856 (s : Reads G) : Core.Red G.1 G.2 e2722 e16467 :=
  baseFull (.red_delta 321 3 0 [Level.zero,Level.zero,Level.zero] e2721 e2716 e16467 rfl s.plain159 s.elim159 s.v159 s.c159 (by lv) ⟨by decide, by decide⟩)

private theorem h31857 (s : Reads G) : Core.Red G.1 G.2 e2723 e16468 :=
  baseFull (.red_app e2722 e16467 e1 (h31856 s) ⟨by decide, by decide⟩)

private theorem h31858 (s : Reads G) : Core.Red G.1 G.2 e2724 e16469 :=
  baseFull (.red_app e2723 e16468 e1 (h31857 s) ⟨by decide, by decide⟩)

private theorem h31859 (s : Reads G) : Core.Red G.1 G.2 e2725 e16470 :=
  baseFull (.red_app e2724 e16469 e1 (h31858 s) ⟨by decide, by decide⟩)

private theorem h31860 (s : Reads G) : Core.Red G.1 G.2 e2866 e16471 :=
  baseFull (.red_app e2725 e16470 e2865 (h31859 s) ⟨by decide, by decide⟩)

private theorem h31861 (s : Reads G) : Core.Red G.1 G.2 e16328 e16472 :=
  baseFull (.red_app e2866 e16471 e4352 (h31860 s) ⟨by decide, by decide⟩)

private theorem h31862 (s : Reads G) : Core.Red G.1 G.2 e16453 e16473 :=
  baseFull (.red_app e16328 e16472 e612 (h31861 s) ⟨by decide, by decide⟩)

private theorem h31867 (s : Reads G) : Core.Red G.1 G.2 e16468 e16476 :=
  baseFull (.red_beta e0 e16466 e1 e16476 (by exact plugCorrect [e1] rfl e16466 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31868 (s : Reads G) : Core.Red G.1 G.2 e16469 e16477 :=
  baseFull (.red_app e16468 e16476 e1 (h31867 s) ⟨by decide, by decide⟩)

private theorem h31872 (s : Reads G) : Core.Red G.1 G.2 e16477 e16479 :=
  baseFull (.red_beta e0 e16475 e1 e16479 (by exact plugCorrect [e1] rfl e16475 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31873 (s : Reads G) : Core.Red G.1 G.2 e16469 e16479 :=
  baseFull (.red_trans e16469 e16477 e16479 (h31868 s) (h31872 s) ⟨by decide, by decide⟩)

private theorem h31874 (s : Reads G) : Core.Red G.1 G.2 e16470 e16480 :=
  baseFull (.red_app e16469 e16479 e1 (h31873 s) ⟨by decide, by decide⟩)

private theorem h31877 (s : Reads G) : Core.Red G.1 G.2 e16480 e16481 :=
  baseFull (.red_beta e7652 e16478 e1 e16481 (by exact plugCorrect [e1] rfl e16478 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31878 (s : Reads G) : Core.Red G.1 G.2 e16470 e16481 :=
  baseFull (.red_trans e16470 e16480 e16481 (h31874 s) (h31877 s) ⟨by decide, by decide⟩)

private theorem h31879 (s : Reads G) : Core.Red G.1 G.2 e16471 e16482 :=
  baseFull (.red_app e16470 e16481 e2865 (h31878 s) ⟨by decide, by decide⟩)

private theorem h31883 (s : Reads G) : Core.Red G.1 G.2 e16482 e16483 :=
  baseFull (.red_beta e16363 e2717 e2865 e16483 (by exact plugCorrect [e2865] rfl e2717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31884 (s : Reads G) : Core.Red G.1 G.2 e16471 e16483 :=
  baseFull (.red_trans e16471 e16482 e16483 (h31879 s) (h31883 s) ⟨by decide, by decide⟩)

private theorem h31885 (s : Reads G) : Core.Red G.1 G.2 e16472 e16484 :=
  baseFull (.red_app e16471 e16483 e4352 (h31884 s) ⟨by decide, by decide⟩)

private theorem h31886 (s : Reads G) : Core.Red G.1 G.2 e16473 e16485 :=
  baseFull (.red_app e16472 e16484 e612 (h31885 s) ⟨by decide, by decide⟩)

private theorem h31905 (s : Reads G) : Core.Red G.1 G.2 e2771 e16501 :=
  baseFull (.red_delta 322 2 0 [Level.zero,Level.zero] e2770 e2738 e16501 rfl s.plain161 s.elim161 s.v161 s.c161 (by lv) ⟨by decide, by decide⟩)

private theorem h31906 (s : Reads G) : Core.Red G.1 G.2 e2772 e16502 :=
  baseFull (.red_app e2771 e16501 e1 (h31905 s) ⟨by decide, by decide⟩)

private theorem h31907 (s : Reads G) : Core.Red G.1 G.2 e2773 e16503 :=
  baseFull (.red_app e2772 e16502 e1 (h31906 s) ⟨by decide, by decide⟩)

private theorem h31908 (s : Reads G) : Core.Red G.1 G.2 e2865 e16504 :=
  baseFull (.red_app e2773 e16503 e2864 (h31907 s) ⟨by decide, by decide⟩)

private theorem h31924 (s : Reads G) : Core.Red G.1 G.2 e16502 e16517 :=
  baseFull (.red_beta e0 e16500 e1 e16517 (by exact plugCorrect [e1] rfl e16500 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31925 (s : Reads G) : Core.Red G.1 G.2 e16503 e16518 :=
  baseFull (.red_app e16502 e16517 e1 (h31924 s) ⟨by decide, by decide⟩)

private theorem h31938 (s : Reads G) : Core.Red G.1 G.2 e16518 e16528 :=
  baseFull (.red_beta e0 e16516 e1 e16528 (by exact plugCorrect [e1] rfl e16516 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31939 (s : Reads G) : Core.Red G.1 G.2 e16503 e16528 :=
  baseFull (.red_trans e16503 e16518 e16528 (h31925 s) (h31938 s) ⟨by decide, by decide⟩)

private theorem h31940 (s : Reads G) : Core.Red G.1 G.2 e16504 e16529 :=
  baseFull (.red_app e16503 e16528 e2864 (h31939 s) ⟨by decide, by decide⟩)

private theorem h31955 (s : Reads G) : Core.Red G.1 G.2 e16529 e16535 :=
  baseFull (.red_beta e16377 e16527 e2864 e16535 (by exact plugCorrect [e2864] rfl e16527 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31956 (s : Reads G) : Core.Red G.1 G.2 e16504 e16535 :=
  baseFull (.red_trans e16504 e16529 e16535 (h31940 s) (h31955 s) ⟨by decide, by decide⟩)

private theorem h31957 (s : Reads G) : Core.Red G.1 G.2 e2865 e16535 :=
  baseFull (.red_trans e2865 e16504 e16535 (h31908 s) (h31956 s) ⟨by decide, by decide⟩)

private theorem h31965 (s : Reads G) : Core.Red G.1 G.2 e16483 e16534 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 318 0 e2865 e16535 e16534 (.inr (h31957 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨319,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e16534],s.hpow.fields,by decide,s.hpow.parent,IotaWitness.spine 319 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e16534],getOfLookup rfl,⟨rfl,⟨0,s.hpow.data⟩,rfl,s.hpow.universes.symm⟩⟩

private theorem h31966 (s : Reads G) : Core.Red G.1 G.2 e16484 e16536 :=
  baseFull (.red_app e16483 e16534 e4352 (h31965 s) ⟨by decide, by decide⟩)

private theorem h31971 (s : Reads G) : Core.Red G.1 G.2 e16536 e16539 :=
  baseFull (.red_beta e1 e16533 e4352 e16539 (by exact plugCorrect [e4352] rfl e16533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31972 (s : Reads G) : Core.Red G.1 G.2 e16484 e16539 :=
  baseFull (.red_trans e16484 e16536 e16539 (h31966 s) (h31971 s) ⟨by decide, by decide⟩)

private theorem h31973 (s : Reads G) : Core.Red G.1 G.2 e16485 e16540 :=
  baseFull (.red_app e16484 e16539 e612 (h31972 s) ⟨by decide, by decide⟩)

private theorem h31976 (s : Reads G) : Core.Red G.1 G.2 e16540 e16541 :=
  baseFull (.red_beta e1 e16538 e612 e16541 (by exact plugCorrect [e612] rfl e16538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31977 (s : Reads G) : Core.Red G.1 G.2 e16485 e16541 :=
  baseFull (.red_trans e16485 e16540 e16541 (h31973 s) (h31976 s) ⟨by decide, by decide⟩)

private theorem h31982 (s : Reads G) : Core.Red G.1 G.2 e16490 e16544 :=
  baseFull (.red_delta 324 2 0 [Level.zero,Level.zero] e2758 e2754 e16544 rfl s.plain164 s.elim164 s.v164 s.c164 (by lv) ⟨by decide, by decide⟩)

private theorem h31983 (s : Reads G) : Core.Red G.1 G.2 e16508 e16545 :=
  baseFull (.red_app e16490 e16544 e1 (h31982 s) ⟨by decide, by decide⟩)

private theorem h31984 (s : Reads G) : Core.Red G.1 G.2 e16521 e16546 :=
  baseFull (.red_app e16508 e16545 e1 (h31983 s) ⟨by decide, by decide⟩)

private theorem h31985 (s : Reads G) : Core.Red G.1 G.2 e16530 e16547 :=
  baseFull (.red_app e16521 e16546 e2864 (h31984 s) ⟨by decide, by decide⟩)

private theorem h31986 (s : Reads G) : Core.Red G.1 G.2 e16537 e16548 :=
  baseFull (.red_app e16530 e16547 e4352 (h31985 s) ⟨by decide, by decide⟩)

private theorem h31987 (s : Reads G) : Core.Red G.1 G.2 e16541 e16549 :=
  baseFull (.red_app e16537 e16548 e612 (h31986 s) ⟨by decide, by decide⟩)

private theorem h31991 (s : Reads G) : Core.Red G.1 G.2 e16545 e16551 :=
  baseFull (.red_beta e0 e16543 e1 e16551 (by exact plugCorrect [e1] rfl e16543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31992 (s : Reads G) : Core.Red G.1 G.2 e16546 e16552 :=
  baseFull (.red_app e16545 e16551 e1 (h31991 s) ⟨by decide, by decide⟩)

private theorem h31995 (s : Reads G) : Core.Red G.1 G.2 e16552 e16553 :=
  baseFull (.red_beta e0 e16550 e1 e16553 (by exact plugCorrect [e1] rfl e16550 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h31996 (s : Reads G) : Core.Red G.1 G.2 e16546 e16553 :=
  baseFull (.red_trans e16546 e16552 e16553 (h31992 s) (h31995 s) ⟨by decide, by decide⟩)

private theorem h31997 (s : Reads G) : Core.Red G.1 G.2 e16547 e16554 :=
  baseFull (.red_app e16546 e16553 e2864 (h31996 s) ⟨by decide, by decide⟩)

private theorem h32000 (s : Reads G) : Core.Red G.1 G.2 e16554 e16555 :=
  baseFull (.red_beta e16377 e2755 e2864 e16555 (by exact plugCorrect [e2864] rfl e2755 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32001 (s : Reads G) : Core.Red G.1 G.2 e16547 e16555 :=
  baseFull (.red_trans e16547 e16554 e16555 (h31997 s) (h32000 s) ⟨by decide, by decide⟩)

private theorem h32002 (s : Reads G) : Core.Red G.1 G.2 e16548 e16556 :=
  baseFull (.red_app e16547 e16555 e4352 (h32001 s) ⟨by decide, by decide⟩)

private theorem h32003 (s : Reads G) : Core.Red G.1 G.2 e16549 e16557 :=
  baseFull (.red_app e16548 e16556 e612 (h32002 s) ⟨by decide, by decide⟩)

private theorem h32017 (s : Reads G) : Core.Red G.1 G.2 e2807 e16570 :=
  baseFull (.red_delta 317 1 0 [Level.zero] e2806 e2780 e16570 rfl s.plain165 s.elim165 s.v165 s.c165 (by lv) ⟨by decide, by decide⟩)

private theorem h32018 (s : Reads G) : Core.Red G.1 G.2 e2808 e16571 :=
  baseFull (.red_app e2807 e16570 e1 (h32017 s) ⟨by decide, by decide⟩)

private theorem h32019 (s : Reads G) : Core.Red G.1 G.2 e2864 e16572 :=
  baseFull (.red_app e2808 e16571 e2863 (h32018 s) ⟨by decide, by decide⟩)

private theorem h32032 (s : Reads G) : Core.Red G.1 G.2 e16571 e16582 :=
  baseFull (.red_beta e0 e16569 e1 e16582 (by exact plugCorrect [e1] rfl e16569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32033 (s : Reads G) : Core.Red G.1 G.2 e16572 e16583 :=
  baseFull (.red_app e16571 e16582 e2863 (h32032 s) ⟨by decide, by decide⟩)

private theorem h32048 (s : Reads G) : Core.Red G.1 G.2 e16583 e16589 :=
  baseFull (.red_beta e2810 e16581 e2863 e16589 (by exact plugCorrect [e2863] rfl e16581 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32049 (s : Reads G) : Core.Red G.1 G.2 e16572 e16589 :=
  baseFull (.red_trans e16572 e16583 e16589 (h32033 s) (h32048 s) ⟨by decide, by decide⟩)

private theorem h32050 (s : Reads G) : Core.Red G.1 G.2 e2864 e16589 :=
  baseFull (.red_trans e2864 e16572 e16589 (h32019 s) (h32049 s) ⟨by decide, by decide⟩)

private theorem h32057 (s : Reads G) : Core.Red G.1 G.2 e16555 e16588 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 314 0 e2864 e16589 e16588 (.inr (h32050 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨315,2,1,0,0,[Level.zero,Level.zero],[e1,e1,e16588],s.pow.fields,by decide,s.pow.parent,IotaWitness.spine 315 [Level.zero,Level.zero] [e1,e1,e16588],getOfLookup rfl,⟨rfl,⟨0,s.pow.data⟩,rfl,s.pow.universes.symm⟩⟩

private theorem h32058 (s : Reads G) : Core.Red G.1 G.2 e16556 e16590 :=
  baseFull (.red_app e16555 e16588 e4352 (h32057 s) ⟨by decide, by decide⟩)

private theorem h32063 (s : Reads G) : Core.Red G.1 G.2 e16590 e16593 :=
  baseFull (.red_beta e1 e16587 e4352 e16593 (by exact plugCorrect [e4352] rfl e16587 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32064 (s : Reads G) : Core.Red G.1 G.2 e16556 e16593 :=
  baseFull (.red_trans e16556 e16590 e16593 (h32058 s) (h32063 s) ⟨by decide, by decide⟩)

private theorem h32065 (s : Reads G) : Core.Red G.1 G.2 e16557 e16594 :=
  baseFull (.red_app e16556 e16593 e612 (h32064 s) ⟨by decide, by decide⟩)

private theorem h32068 (s : Reads G) : Core.Red G.1 G.2 e16594 e16595 :=
  baseFull (.red_beta e1 e16592 e612 e16595 (by exact plugCorrect [e612] rfl e16592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32069 (s : Reads G) : Core.Red G.1 G.2 e16557 e16595 :=
  baseFull (.red_trans e16557 e16594 e16595 (h32065 s) (h32068 s) ⟨by decide, by decide⟩)

private theorem h32073 (s : Reads G) : Core.Red G.1 G.2 e16561 e16597 :=
  baseFull (.red_delta 323 1 0 [Level.zero] e2796 e2793 e16597 rfl s.plain168 s.elim168 s.v168 s.c168 (by lv) ⟨by decide, by decide⟩)

private theorem h32074 (s : Reads G) : Core.Red G.1 G.2 e16575 e16598 :=
  baseFull (.red_app e16561 e16597 e1 (h32073 s) ⟨by decide, by decide⟩)

private theorem h32075 (s : Reads G) : Core.Red G.1 G.2 e16584 e16599 :=
  baseFull (.red_app e16575 e16598 e2863 (h32074 s) ⟨by decide, by decide⟩)

private theorem h32076 (s : Reads G) : Core.Red G.1 G.2 e16591 e16600 :=
  baseFull (.red_app e16584 e16599 e4352 (h32075 s) ⟨by decide, by decide⟩)

private theorem h32077 (s : Reads G) : Core.Red G.1 G.2 e16595 e16601 :=
  baseFull (.red_app e16591 e16600 e612 (h32076 s) ⟨by decide, by decide⟩)

private theorem h32080 (s : Reads G) : Core.Red G.1 G.2 e16598 e16602 :=
  baseFull (.red_beta e0 e16596 e1 e16602 (by exact plugCorrect [e1] rfl e16596 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32081 (s : Reads G) : Core.Red G.1 G.2 e16599 e16603 :=
  baseFull (.red_app e16598 e16602 e2863 (h32080 s) ⟨by decide, by decide⟩)

private theorem h32084 (s : Reads G) : Core.Red G.1 G.2 e16603 e16604 :=
  baseFull (.red_beta e2810 e2794 e2863 e16604 (by exact plugCorrect [e2863] rfl e2794 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32085 (s : Reads G) : Core.Red G.1 G.2 e16599 e16604 :=
  baseFull (.red_trans e16599 e16603 e16604 (h32081 s) (h32084 s) ⟨by decide, by decide⟩)

private theorem h32086 (s : Reads G) : Core.Red G.1 G.2 e16600 e16605 :=
  baseFull (.red_app e16599 e16604 e4352 (h32085 s) ⟨by decide, by decide⟩)

private theorem h32087 (s : Reads G) : Core.Red G.1 G.2 e16601 e16606 :=
  baseFull (.red_app e16600 e16605 e612 (h32086 s) ⟨by decide, by decide⟩)

private theorem h32089 (s : Reads G) : Core.Red G.1 G.2 e2863 e2862 :=
  baseFull (.red_delta 313 0 0 [] e2862 e2810 e2862 rfl s.plain169 s.elim169 s.v169 s.c169 (by lv) ⟨by decide, by decide⟩)

private theorem h32095 (s : Reads G) : Core.Red G.1 G.2 e16604 e2861 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 310 0 e2863 e2862 e2861 (.inr (h32089 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨311,1,1,0,0,[Level.zero],[e1,e2861],s.natpow.fields,by decide,s.natpow.parent,IotaWitness.spine 311 [Level.zero] [e1,e2861],getOfLookup rfl,⟨rfl,⟨0,s.natpow.data⟩,rfl,s.natpow.universes.symm⟩⟩

private theorem h32096 (s : Reads G) : Core.Red G.1 G.2 e16605 e16398 :=
  baseFull (.red_app e16604 e2861 e4352 (h32095 s) ⟨by decide, by decide⟩)

private theorem h32097 (s : Reads G) : Core.Red G.1 G.2 e16606 e16607 :=
  baseFull (.red_app e16605 e16398 e612 (h32096 s) ⟨by decide, by decide⟩)

private theorem h32110 (s : Reads G) : Core.Red G.1 G.2 e16608 e16612 :=
  baseFull (.red_beta e1 e2859 e4352 e16612 (by exact plugCorrect [e4352] rfl e2859 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32111 (s : Reads G) : Core.Red G.1 G.2 e16609 e16613 :=
  baseFull (.red_app e16608 e16612 e612 (h32110 s) ⟨by decide, by decide⟩)

private theorem h32116 (s : Reads G) : Core.Red G.1 G.2 e16613 e16615 :=
  baseFull (.red_beta e1 e16611 e612 e16615 (by exact plugCorrect [e612] rfl e16611 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32117 (s : Reads G) : Core.Red G.1 G.2 e16609 e16615 :=
  baseFull (.red_trans e16609 e16613 e16615 (h32111 s) (h32116 s) ⟨by decide, by decide⟩)

private theorem h32118 (s : Reads G) : Core.Red G.1 G.2 e2818 e16616 :=
  baseFull (.red_app e1244 e7802 e2220 (h9855 s) ⟨by decide, by decide⟩)

private theorem h32119 (s : Reads G) : Core.Red G.1 G.2 e16614 e16617 :=
  baseFull (.red_app e2818 e16616 e612 (h32118 s) ⟨by decide, by decide⟩)

private theorem h32120 (s : Reads G) : Core.Red G.1 G.2 e16615 e16618 :=
  baseFull (.red_app e16614 e16617 e16610 (h32119 s) ⟨by decide, by decide⟩)

private theorem h32142 (s : Reads G) : Core.Red G.1 G.2 e16616 e16627 :=
  baseFull (.red_beta e2359 e7801 e2220 e16627 (by exact plugCorrect [e2220] rfl e7801 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32143 (s : Reads G) : Core.Red G.1 G.2 e16617 e16628 :=
  baseFull (.red_app e16616 e16627 e612 (h32142 s) ⟨by decide, by decide⟩)

private theorem h32150 (s : Reads G) : Core.Red G.1 G.2 e16628 e16632 :=
  baseFull (.red_beta e1 e16626 e612 e16632 (by exact plugCorrect [e612] rfl e16626 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32151 (s : Reads G) : Core.Red G.1 G.2 e16617 e16632 :=
  baseFull (.red_trans e16617 e16628 e16632 (h32143 s) (h32150 s) ⟨by decide, by decide⟩)

private theorem h32152 (s : Reads G) : Core.Red G.1 G.2 e16618 e16633 :=
  baseFull (.red_app e16617 e16632 e16610 (h32151 s) ⟨by decide, by decide⟩)

private theorem h32158 (s : Reads G) : Core.Red G.1 G.2 e16633 e16635 :=
  baseFull (.red_beta e16621 e16631 e16610 e16635 (by exact plugCorrect [e16610] rfl e16631 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32159 (s : Reads G) : Core.Red G.1 G.2 e16618 e16635 :=
  baseFull (.red_trans e16618 e16633 e16635 (h32152 s) (h32158 s) ⟨by decide, by decide⟩)

private theorem h32160 (s : Reads G) : Core.Red G.1 G.2 e16622 e16636 :=
  baseFull (.red_app e7795 e7855 e2220 (h9945 s) ⟨by decide, by decide⟩)

private theorem h32161 (s : Reads G) : Core.Red G.1 G.2 e16629 e16637 :=
  baseFull (.red_app e16622 e16636 e612 (h32160 s) ⟨by decide, by decide⟩)

private theorem h32162 (s : Reads G) : Core.Red G.1 G.2 e16634 e16638 :=
  baseFull (.red_app e16629 e16637 e16610 (h32161 s) ⟨by decide, by decide⟩)

private theorem h32210 (s : Reads G) : Core.Red G.1 G.2 e16636 e16663 :=
  baseFull (.red_beta e2359 e7854 e2220 e16663 (by exact plugCorrect [e2220] rfl e7854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32211 (s : Reads G) : Core.Red G.1 G.2 e16637 e16664 :=
  baseFull (.red_app e16636 e16663 e612 (h32210 s) ⟨by decide, by decide⟩)

private theorem h32215 (s : Reads G) : Core.Red G.1 G.2 e16664 e16666 :=
  baseFull (.red_beta e1 e16662 e612 e16666 (by exact plugCorrect [e612] rfl e16662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32216 (s : Reads G) : Core.Red G.1 G.2 e16637 e16666 :=
  baseFull (.red_trans e16637 e16664 e16666 (h32211 s) (h32215 s) ⟨by decide, by decide⟩)

private theorem h32217 (s : Reads G) : Core.Red G.1 G.2 e16638 e16667 :=
  baseFull (.red_app e16637 e16666 e16610 (h32216 s) ⟨by decide, by decide⟩)

private theorem h32241 (s : Reads G) : Core.Red G.1 G.2 e16667 e16680 :=
  baseFull (.red_beta e16621 e16665 e16610 e16680 (by exact plugCorrect [e16610] rfl e16665 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32252 (s : Reads G) : Core.Red G.1 G.2 e16680 e16683 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e16642) (z := e16671) (s := e16678) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h32269 (s : Reads G) : Core.Red G.1 G.2 e16681 e16690 :=
  baseFull (.red_beta e2359 e8138 e16642 e16690 (by exact plugCorrect [e16642] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32270 (s : Reads G) : Core.Red G.1 G.2 e16682 e16691 :=
  baseFull (.red_app e16681 e16690 e16671 (h32269 s) ⟨by decide, by decide⟩)

private theorem h32275 (s : Reads G) : Core.Red G.1 G.2 e16691 e16692 :=
  baseFull (.red_beta e16684 e16689 e16671 e16692 (by exact plugCorrect [e16671] rfl e16689 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32276 (s : Reads G) : Core.Red G.1 G.2 e16682 e16692 :=
  baseFull (.red_trans e16682 e16691 e16692 (h32270 s) (h32275 s) ⟨by decide, by decide⟩)

private theorem h32277 (s : Reads G) : Core.Red G.1 G.2 e16683 e16693 :=
  baseFull (.red_app e16682 e16692 e16678 (h32276 s) ⟨by decide, by decide⟩)

private theorem h32279 (s : Reads G) : Core.Red G.1 G.2 e16693 e16671 :=
  baseFull (.red_beta e16688 e16671 e16678 e16671 (by exact plugCorrect [e16678] rfl e16671 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32280 (s : Reads G) : Core.Red G.1 G.2 e16683 e16671 :=
  baseFull (.red_trans e16683 e16693 e16671 (h32277 s) (h32279 s) ⟨by decide, by decide⟩)

private theorem h32281 (s : Reads G) : Core.Red G.1 G.2 e16680 e16671 :=
  baseFull (.red_trans e16680 e16683 e16671 (h32252 s) (h32280 s) ⟨by decide, by decide⟩)

private theorem h32282 (s : Reads G) : Core.Red G.1 G.2 e16667 e16671 :=
  baseFull (.red_trans e16667 e16680 e16671 (h32241 s) (h32281 s) ⟨by decide, by decide⟩)

private theorem h32283 (s : Reads G) : Core.Red G.1 G.2 e16638 e16671 :=
  baseFull (.red_trans e16638 e16667 e16671 (h32217 s) (h32282 s) ⟨by decide, by decide⟩)

private theorem h32284 (s : Reads G) : Core.Red G.1 G.2 e16634 e16671 :=
  baseFull (.red_trans e16634 e16638 e16671 (h32162 s) (h32283 s) ⟨by decide, by decide⟩)

private theorem h32291 (s : Reads G) : Core.Red G.1 G.2 e16635 e16669 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e16634 e16671 e16669 (.inr (h32284 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e16644,e7486,e16669,e7836],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e16644,e7486,e16669,e7836],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h32293 (s : Reads G) : Core.Red G.1 G.2 e2856 e2855 :=
  baseFull (.red_delta 43 0 0 [] e2855 e2824 e2855 rfl s.plain172 s.elim172 s.v172 s.c172 (by lv) ⟨by decide, by decide⟩)

private theorem h32294 (s : Reads G) : Core.Red G.1 G.2 e16610 e16694 :=
  baseFull (.red_app e2856 e2855 e4352 (h32293 s) ⟨by decide, by decide⟩)

private theorem h32295 (s : Reads G) : Core.Red G.1 G.2 e16668 e16695 :=
  baseFull (.red_app e16610 e16694 e612 (h32294 s) ⟨by decide, by decide⟩)

private theorem h32296 (s : Reads G) : Core.Red G.1 G.2 e16669 e16696 :=
  baseFull (.red_app e16668 e16695 e7836 (h32295 s) ⟨by decide, by decide⟩)

private theorem h32308 (s : Reads G) : Core.Red G.1 G.2 e16694 e16703 :=
  baseFull (.red_beta e1 e2854 e4352 e16703 (by exact plugCorrect [e4352] rfl e2854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32309 (s : Reads G) : Core.Red G.1 G.2 e16695 e16704 :=
  baseFull (.red_app e16694 e16703 e612 (h32308 s) ⟨by decide, by decide⟩)

private theorem h32320 (s : Reads G) : Core.Red G.1 G.2 e16704 e16710 :=
  baseFull (.red_beta e1 e16702 e612 e16710 (by exact plugCorrect [e612] rfl e16702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32321 (s : Reads G) : Core.Red G.1 G.2 e16695 e16710 :=
  baseFull (.red_trans e16695 e16704 e16710 (h32309 s) (h32320 s) ⟨by decide, by decide⟩)

private theorem h32322 (s : Reads G) : Core.Red G.1 G.2 e16696 e16711 :=
  baseFull (.red_app e16695 e16710 e7836 (h32321 s) ⟨by decide, by decide⟩)

private theorem h32326 (s : Reads G) : Core.Red G.1 G.2 e16711 e16712 :=
  baseFull (.red_beta e16705 e16709 e7836 e16712 (by exact plugCorrect [e7836] rfl e16709 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32327 (s : Reads G) : Core.Red G.1 G.2 e16696 e16712 :=
  baseFull (.red_trans e16696 e16711 e16712 (h32322 s) (h32326 s) ⟨by decide, by decide⟩)

private theorem h32340 (s : Reads G) : Core.Red G.1 G.2 e2838 e16720 :=
  baseFull (.red_delta 36 1 0 [(Level.succ Level.zero)] e2837 e2829 e16720 rfl s.plain173 s.elim173 s.v173 s.c173 (by lv) ⟨by decide, by decide⟩)

private theorem h32341 (s : Reads G) : Core.Red G.1 G.2 e2840 e16721 :=
  baseFull (.red_app e2838 e16720 e2839 (h32340 s) ⟨by decide, by decide⟩)

private theorem h32342 (s : Reads G) : Core.Red G.1 G.2 e16706 e16722 :=
  baseFull (.red_app e2840 e16721 e612 (h32341 s) ⟨by decide, by decide⟩)

private theorem h32343 (s : Reads G) : Core.Red G.1 G.2 e16707 e16723 :=
  baseFull (.red_app e16706 e16722 e2844 (h32342 s) ⟨by decide, by decide⟩)

private theorem h32344 (s : Reads G) : Core.Red G.1 G.2 e16708 e16724 :=
  baseFull (.red_app e16707 e16723 e16699 (h32343 s) ⟨by decide, by decide⟩)

private theorem h32345 (s : Reads G) : Core.Red G.1 G.2 e16712 e16725 :=
  baseFull (.red_app e16708 e16724 e7836 (h32344 s) ⟨by decide, by decide⟩)

private theorem h32374 (s : Reads G) : Core.Red G.1 G.2 e16721 e16738 :=
  baseFull (.red_beta e2359 e16719 e2839 e16738 (by exact plugCorrect [e2839] rfl e16719 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32375 (s : Reads G) : Core.Red G.1 G.2 e16722 e16739 :=
  baseFull (.red_app e16721 e16738 e612 (h32374 s) ⟨by decide, by decide⟩)

private theorem h32386 (s : Reads G) : Core.Red G.1 G.2 e16739 e16744 :=
  baseFull (.red_beta e1 e16737 e612 e16744 (by exact plugCorrect [e612] rfl e16737 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32387 (s : Reads G) : Core.Red G.1 G.2 e16722 e16744 :=
  baseFull (.red_trans e16722 e16739 e16744 (h32375 s) (h32386 s) ⟨by decide, by decide⟩)

private theorem h32388 (s : Reads G) : Core.Red G.1 G.2 e16723 e16745 :=
  baseFull (.red_app e16722 e16744 e2844 (h32387 s) ⟨by decide, by decide⟩)

private theorem h32399 (s : Reads G) : Core.Red G.1 G.2 e16745 e16749 :=
  baseFull (.red_beta e16727 e16743 e2844 e16749 (by exact plugCorrect [e2844] rfl e16743 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32400 (s : Reads G) : Core.Red G.1 G.2 e16723 e16749 :=
  baseFull (.red_trans e16723 e16745 e16749 (h32388 s) (h32399 s) ⟨by decide, by decide⟩)

private theorem h32401 (s : Reads G) : Core.Red G.1 G.2 e16724 e16750 :=
  baseFull (.red_app e16723 e16749 e16699 (h32400 s) ⟨by decide, by decide⟩)

private theorem h32410 (s : Reads G) : Core.Red G.1 G.2 e16750 e16753 :=
  baseFull (.red_beta e16729 e16748 e16699 e16753 (by exact plugCorrect [e16699] rfl e16748 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32411 (s : Reads G) : Core.Red G.1 G.2 e16724 e16753 :=
  baseFull (.red_trans e16724 e16750 e16753 (h32401 s) (h32410 s) ⟨by decide, by decide⟩)

private theorem h32412 (s : Reads G) : Core.Red G.1 G.2 e16725 e16754 :=
  baseFull (.red_app e16724 e16753 e7836 (h32411 s) ⟨by decide, by decide⟩)

private theorem h32413 (s : Reads G) : Core.Red G.1 G.2 e16732 e16755 :=
  baseFull (.red_app e7988 e8059 e16731 (h10384 s) ⟨by decide, by decide⟩)

private theorem h32414 (s : Reads G) : Core.Red G.1 G.2 e16740 e16756 :=
  baseFull (.red_app e16732 e16755 e612 (h32413 s) ⟨by decide, by decide⟩)

private theorem h32415 (s : Reads G) : Core.Red G.1 G.2 e16747 e16757 :=
  baseFull (.red_app e16740 e16756 e16746 (h32414 s) ⟨by decide, by decide⟩)

private theorem h32416 (s : Reads G) : Core.Red G.1 G.2 e16753 e16758 :=
  baseFull (.red_app e16747 e16757 e16752 (h32415 s) ⟨by decide, by decide⟩)

private theorem h32417 (s : Reads G) : Core.Red G.1 G.2 e16754 e16759 :=
  baseFull (.red_app e16753 e16758 e7836 (h32416 s) ⟨by decide, by decide⟩)

private theorem h32445 (s : Reads G) : Core.Red G.1 G.2 e16755 e16772 :=
  baseFull (.red_beta e2359 e8058 e16731 e16772 (by exact plugCorrect [e16731] rfl e8058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32446 (s : Reads G) : Core.Red G.1 G.2 e16756 e16773 :=
  baseFull (.red_app e16755 e16772 e612 (h32445 s) ⟨by decide, by decide⟩)

private theorem h32453 (s : Reads G) : Core.Red G.1 G.2 e16773 e16776 :=
  baseFull (.red_beta e1 e16771 e612 e16776 (by exact plugCorrect [e612] rfl e16771 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32454 (s : Reads G) : Core.Red G.1 G.2 e16756 e16776 :=
  baseFull (.red_trans e16756 e16773 e16776 (h32446 s) (h32453 s) ⟨by decide, by decide⟩)

private theorem h32455 (s : Reads G) : Core.Red G.1 G.2 e16757 e16777 :=
  baseFull (.red_app e16756 e16776 e16746 (h32454 s) ⟨by decide, by decide⟩)

private theorem h32466 (s : Reads G) : Core.Red G.1 G.2 e16777 e16781 :=
  baseFull (.red_beta e16760 e16775 e16746 e16781 (by exact plugCorrect [e16746] rfl e16775 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32467 (s : Reads G) : Core.Red G.1 G.2 e16757 e16781 :=
  baseFull (.red_trans e16757 e16777 e16781 (h32455 s) (h32466 s) ⟨by decide, by decide⟩)

private theorem h32468 (s : Reads G) : Core.Red G.1 G.2 e16758 e16782 :=
  baseFull (.red_app e16757 e16781 e16752 (h32467 s) ⟨by decide, by decide⟩)

private theorem h32481 (s : Reads G) : Core.Red G.1 G.2 e16782 e16787 :=
  baseFull (.red_beta e16762 e16780 e16752 e16787 (by exact plugCorrect [e16752] rfl e16780 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32492 (s : Reads G) : Core.Red G.1 G.2 e16787 e16790 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e16731) (z := e16746) (s := e16785) (mj := e612) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h32507 (s : Reads G) : Core.Red G.1 G.2 e16788 e16795 :=
  baseFull (.red_beta e2359 e8138 e16731 e16795 (by exact plugCorrect [e16731] rfl e8138 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32508 (s : Reads G) : Core.Red G.1 G.2 e16789 e16796 :=
  baseFull (.red_app e16788 e16795 e16746 (h32507 s) ⟨by decide, by decide⟩)

private theorem h32511 (s : Reads G) : Core.Red G.1 G.2 e16796 e16797 :=
  baseFull (.red_beta e16760 e16794 e16746 e16797 (by exact plugCorrect [e16746] rfl e16794 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32512 (s : Reads G) : Core.Red G.1 G.2 e16789 e16797 :=
  baseFull (.red_trans e16789 e16796 e16797 (h32508 s) (h32511 s) ⟨by decide, by decide⟩)

private theorem h32513 (s : Reads G) : Core.Red G.1 G.2 e16790 e16798 :=
  baseFull (.red_app e16789 e16797 e16785 (h32512 s) ⟨by decide, by decide⟩)

private theorem h32515 (s : Reads G) : Core.Red G.1 G.2 e16798 e16746 :=
  baseFull (.red_beta e16793 e16746 e16785 e16746 (by exact plugCorrect [e16785] rfl e16746 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32517 (s : Reads G) : Core.Red G.1 G.2 e16746 e2843 :=
  baseFull (.red_beta e611 e2843 e649 e2843 (by exact plugCorrect [e649] rfl e2843 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32518 (s : Reads G) : Core.Red G.1 G.2 e16798 e2843 :=
  baseFull (.red_trans e16798 e16746 e2843 (h32515 s) (h32517 s) ⟨by decide, by decide⟩)

private theorem h32519 (s : Reads G) : Core.Red G.1 G.2 e16790 e2843 :=
  baseFull (.red_trans e16790 e16798 e2843 (h32513 s) (h32518 s) ⟨by decide, by decide⟩)

private theorem h32520 (s : Reads G) : Core.Red G.1 G.2 e16787 e2843 :=
  baseFull (.red_trans e16787 e16790 e2843 (h32492 s) (h32519 s) ⟨by decide, by decide⟩)

private theorem h32521 (s : Reads G) : Core.Red G.1 G.2 e16782 e2843 :=
  baseFull (.red_trans e16782 e16787 e2843 (h32481 s) (h32520 s) ⟨by decide, by decide⟩)

private theorem h32522 (s : Reads G) : Core.Red G.1 G.2 e16758 e2843 :=
  baseFull (.red_trans e16758 e16782 e2843 (h32468 s) (h32521 s) ⟨by decide, by decide⟩)

private theorem h32523 (s : Reads G) : Core.Red G.1 G.2 e16759 e16799 :=
  baseFull (.red_app e16758 e2843 e7836 (h32522 s) ⟨by decide, by decide⟩)

private theorem h32525 (s : Reads G) : Core.Red G.1 G.2 e16799 e1318 :=
  baseFull (.red_beta e2842 e1318 e7836 e1318 (by exact plugCorrect [e7836] rfl e1318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32526 (s : Reads G) : Core.Red G.1 G.2 e16759 e1318 :=
  baseFull (.red_trans e16759 e16799 e1318 (h32523 s) (h32525 s) ⟨by decide, by decide⟩)

private theorem h32527 (s : Reads G) : Core.Red G.1 G.2 e7902 e7906 :=
  baseFull (.red_trans e7902 e7905 e7906 (h10036 s) (h10040 s) ⟨by decide, by decide⟩)

private theorem h32530 (s : Reads G) : Core.DefEq G.1 G.2 e7906 e1315 true :=
  baseFull (.defeq_red e7906 e1315 e1315 true true false (h10050 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e1315 [] (Spine.spine_head e1315 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32531 (s : Reads G) : Core.DefEq G.1 G.2 e7902 e1315 true :=
  baseFull (.defeq_red e7902 e7906 e1315 true true true (h32527 s) (fun _ => h32530 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32532 (s : Reads G) : Core.DefEq G.1 G.2 e1318 e1315 true :=
  baseFull (.defeq_red e1318 e7902 e1315 true true true (h10030 s) (fun _ => h32531 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32533 (s : Reads G) : Core.DefEq G.1 G.2 e1315 e1318 true :=
  baseFull (.defeq_symm e1315 e1318 true true (h32532 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32534 (s : Reads G) : Core.DefEq G.1 G.2 e4371 e1318 true :=
  baseFull (.defeq_red e4371 e1315 e1318 true true true (h24599 s) (fun _ => h32533 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32535 (s : Reads G) : Core.DefEq G.1 G.2 e1318 e4371 true :=
  baseFull (.defeq_symm e1318 e4371 true true (h32534 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32536 (s : Reads G) : Core.DefEq G.1 G.2 e16759 e4371 true :=
  baseFull (.defeq_red e16759 e1318 e4371 true true true (h32526 s) (fun _ => h32535 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32537 (s : Reads G) : Core.DefEq G.1 G.2 e16754 e4371 true :=
  baseFull (.defeq_red e16754 e16759 e4371 true true true (h32417 s) (fun _ => h32536 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32538 (s : Reads G) : Core.DefEq G.1 G.2 e16725 e4371 true :=
  baseFull (.defeq_red e16725 e16754 e4371 true true true (h32412 s) (fun _ => h32537 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32539 (s : Reads G) : Core.DefEq G.1 G.2 e16712 e4371 true :=
  baseFull (.defeq_red e16712 e16725 e4371 true true true (h32345 s) (fun _ => h32538 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32540 (s : Reads G) : Core.DefEq G.1 G.2 e16696 e4371 true :=
  baseFull (.defeq_red e16696 e16712 e4371 true true true (h32327 s) (fun _ => h32539 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32541 (s : Reads G) : Core.DefEq G.1 G.2 e16669 e4371 true :=
  baseFull (.defeq_red e16669 e16696 e4371 true true true (h32296 s) (fun _ => h32540 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32542 (s : Reads G) : Core.DefEq G.1 G.2 e16635 e4371 true :=
  baseFull (.defeq_red e16635 e16669 e4371 true true true (h32291 s) (fun _ => h32541 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32543 (s : Reads G) : Core.DefEq G.1 G.2 e16618 e4371 true :=
  baseFull (.defeq_red e16618 e16635 e4371 true true true (h32159 s) (fun _ => h32542 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32544 (s : Reads G) : Core.DefEq G.1 G.2 e16615 e4371 true :=
  baseFull (.defeq_red e16615 e16618 e4371 true true true (h32120 s) (fun _ => h32543 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32545 (s : Reads G) : Core.DefEq G.1 G.2 e16609 e4371 true :=
  baseFull (.defeq_red e16609 e16615 e4371 true true true (h32117 s) (fun _ => h32544 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h32546 (s : Reads G) : Core.DefEq G.1 G.2 e16607 e4371 false :=
  baseFull (.defeq_delta_nat 44 0 e2860 e1179 e16607 e4371 e4371 e4371 [e4352,e612] false false (by rw [s.class171]; decide) (by rw [s.class171]; decide) s.v171 s.c171 (by lv) rfl (by decide) (fun _ => relax (h32545 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,Expr.fvb]) (by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h32547 (s : Reads G) : Core.DefEq G.1 G.2 e16606 e4371 false :=
  baseFull (.defeq_red e16606 e16607 e4371 false false true (h32097 s) (fun _ => h32546 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32548 (s : Reads G) : Core.DefEq G.1 G.2 e16601 e4371 false :=
  baseFull (.defeq_red e16601 e16606 e4371 false false true (h32087 s) (fun _ => h32547 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32549 (s : Reads G) : Core.DefEq G.1 G.2 e16595 e4371 false :=
  baseFull (.defeq_red e16595 e16601 e4371 false false true (h32077 s) (fun _ => h32548 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32550 (s : Reads G) : Core.DefEq G.1 G.2 e16557 e4371 false :=
  baseFull (.defeq_red e16557 e16595 e4371 false false true (h32069 s) (fun _ => h32549 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32551 (s : Reads G) : Core.DefEq G.1 G.2 e16549 e4371 false :=
  baseFull (.defeq_red e16549 e16557 e4371 false false true (h32003 s) (fun _ => h32550 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32552 (s : Reads G) : Core.DefEq G.1 G.2 e16541 e4371 false :=
  baseFull (.defeq_red e16541 e16549 e4371 false false true (h31987 s) (fun _ => h32551 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32553 (s : Reads G) : Core.DefEq G.1 G.2 e16485 e4371 false :=
  baseFull (.defeq_red e16485 e16541 e4371 false false true (h31977 s) (fun _ => h32552 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32554 (s : Reads G) : Core.DefEq G.1 G.2 e16473 e4371 false :=
  baseFull (.defeq_red e16473 e16485 e4371 false false true (h31886 s) (fun _ => h32553 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32555 (s : Reads G) : Core.DefEq G.1 G.2 e16453 e4371 false :=
  baseFull (.defeq_red e16453 e16473 e4371 false false true (h31862 s) (fun _ => h32554 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32556 (s : Reads G) : Core.DefEq G.1 G.2 e4371 e16453 false :=
  baseFull (.defeq_symm e4371 e16453 false false (h32555 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32561 (s : Reads G) : Core.DefEq G.1 G.2 e16463 e16462 false :=
  baseFull (.defeq_app e4406 e4371 e4406 e16453 false false (fun h => (h rfl).elim) (fun _ => h32556 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e4371]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e16453]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h32562 (s : Reads G) : Core.DefEq G.1 G.2 e16460 e16462 false :=
  baseFull (.defeq_red e16460 e16463 e16462 false false true (h31850 s) (fun _ => h32561 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32563 (s : Reads G) : Core.DefEq G.1 G.2 e16462 e16460 false :=
  baseFull (.defeq_symm e16462 e16460 false false (h32562 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32564 (s : Reads G) : Core.DefEq G.1 G.2 e16461 e16460 false :=
  baseFull (.defeq_red e16461 e16462 e16460 false false true (h31849 s) (fun _ => h32563 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32565 (s : Reads G) : Core.DefEq G.1 G.2 e16458 e16460 false :=
  baseFull (.defeq_red e16458 e16461 e16460 false false true (h31848 s) (fun _ => h32564 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32566 (s : Reads G) : Core.DefEq G.1 G.2 e16460 e16458 false :=
  baseFull (.defeq_symm e16460 e16458 false false (h32565 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32567 (s : Reads G) : Core.DefEq G.1 G.2 e16459 e16458 false :=
  baseFull (.defeq_red e16459 e16460 e16458 false false true (h31847 s) (fun _ => h32566 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32568 (s : Reads G) : Core.DefEq G.1 G.2 e16449 e16458 false :=
  baseFull (.defeq_red e16449 e16459 e16458 false false true (h31846 s) (fun _ => h32567 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32569 (s : Reads G) : Core.DefEq G.1 G.2 e16458 e16449 false :=
  baseFull (.defeq_symm e16458 e16449 false false (h32568 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32570 (s : Reads G) : Core.DefEq G.1 G.2 e16454 e16449 false :=
  baseFull (.defeq_red e16454 e16458 e16449 false false true (h31845 s) (fun _ => h32569 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32571 (s : Reads G) : Core.DefEq G.1 G.2 e16455 e16450 false :=
  baseFull (.defeq_pi e16393 e16393 e16454 e16449 e16454 e16449 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16448] rfl e16454 0 (by decide)) (by exact plugCorrect [e16448] rfl e16449 0 (by decide)) (fun _ => h32570 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h32572 (s : Reads G) : Core.DefEq G.1 G.2 e16452 e16450 false :=
  baseFull (.defeq_red e16452 e16455 e16450 false false true (h31842 s) (fun _ => h32571 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32573 (s : Reads G) : Core.DefEq G.1 G.2 e16450 e16452 false :=
  baseFull (.defeq_symm e16450 e16452 false false (h32572 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32574 (s : Reads G) : Core.DefEq G.1 G.2 e16451 e16429 false :=
  baseFull (.defeq_pi e4940 e4940 e16450 e16428 e16450 e16452 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e14462] rfl e16450 0 (by decide)) (by exact plugCorrect [e14462] rfl e16428 0 (by decide)) (fun _ => h32573 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h32576 (s : Reads G) : Core.Check G.1 G.2 e16422 e16446 :=
  baseFull (.check_app_open e16421 e16395 e16447 e16429 e16446 e16451 e16446 (h31816 s) (.inl rfl) (h31826 s) (fun _ => h32574 s) trivial (by exact plugCorrect [e16395] rfl e16446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32595 (s : Reads G) : Core.Check G.1 G.2 e16800 e0 :=
  baseFull (.check_app e16333 e6099 e2359 e1 e0 e1 e0 (h31677 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32605 (s : Reads G) : Core.Check G.1 G.2 e2909 e2674 :=
  baseFull (.check_const 1104 0 0 [] e2674 e2674 rfl s.c157 (by lv) ⟨by decide, by decide⟩)

private theorem h32606 (s : Reads G) : Core.Check G.1 G.2 e2861 e1179 :=
  baseFull (.check_const 44 0 0 [] e1179 e1179 rfl s.c171 (by lv) ⟨by decide, by decide⟩)

private theorem h32607 (s : Reads G) : Core.Check G.1 G.2 e16398 e31 :=
  baseFull (.check_app e2861 e4352 e1179 e1 e31 e1 e31 (h32606 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32608 (s : Reads G) : Core.Check G.1 G.2 e16801 e1 :=
  baseFull (.check_app e16398 e4522 e31 e1 e1 e1 e1 (h32607 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32625 (s : Reads G) : Core.Check G.1 G.2 e16802 e16823 :=
  baseFull (.check_app e2909 e16801 e2674 e1 e2673 e1 e16823 (h32605 s) (.inl rfl) (h32608 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16801] rfl e2673 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32632 (s : Reads G) : Core.Check G.1 G.2 e16803 e16827 :=
  baseFull (.check_app e16802 e4352 e16823 e1 e16822 e1 e16827 (h32625 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e16822 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32633 (s : Reads G) : Core.Check G.1 G.2 e16812 e16800 :=
  baseFull (.check_fvar 3 e16800 ⟨by decide, by decide⟩)

private theorem h32634 (s : Reads G) : Core.Red G.1 G.2 e16333 e16828 :=
  baseFull (.red_app e958 e7496 e16332 (h9099 s) ⟨by decide, by decide⟩)

private theorem h32635 (s : Reads G) : Core.Red G.1 G.2 e16800 e16829 :=
  baseFull (.red_app e16333 e16828 e6099 (h32634 s) ⟨by decide, by decide⟩)

private theorem h32654 (s : Reads G) : Core.Red G.1 G.2 e16828 e16837 :=
  baseFull (.red_beta e28 e7495 e16332 e16837 (by exact plugCorrect [e16332] rfl e7495 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32655 (s : Reads G) : Core.Red G.1 G.2 e16829 e16838 :=
  baseFull (.red_app e16828 e16837 e6099 (h32654 s) ⟨by decide, by decide⟩)

private theorem h32658 (s : Reads G) : Core.Red G.1 G.2 e16838 e16839 :=
  baseFull (.red_beta e1 e16836 e6099 e16839 (by exact plugCorrect [e6099] rfl e16836 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32667 (s : Reads G) : Core.Red G.1 G.2 e16839 e16841 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e7484) (z := e7486) (s := e16834) (mj := e6099) (ts := []) (x := e4522) (safe := e4522) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11528 s)

private theorem h32668 (s : Reads G) : Core.Red G.1 G.2 e16840 e16842 :=
  baseFull (.red_app e7529 e7549 e16834 (h9221 s) ⟨by decide, by decide⟩)

private theorem h32679 (s : Reads G) : Core.Red G.1 G.2 e16842 e16845 :=
  baseFull (.red_beta e7536 e7548 e16834 e16845 (by exact plugCorrect [e16834] rfl e7548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32680 (s : Reads G) : Core.Red G.1 G.2 e16840 e16845 :=
  baseFull (.red_trans e16840 e16842 e16845 (h32668 s) (h32679 s) ⟨by decide, by decide⟩)

private theorem h32681 (s : Reads G) : Core.Red G.1 G.2 e16841 e16846 :=
  baseFull (.red_app e16840 e16845 e4522 (h32680 s) ⟨by decide, by decide⟩)

private theorem h32687 (s : Reads G) : Core.Red G.1 G.2 e16846 e16849 :=
  baseFull (.red_beta e1 e16844 e4522 e16849 (by exact plugCorrect [e4522] rfl e16844 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32693 (s : Reads G) : Core.Red G.1 G.2 e16847 e16853 :=
  baseFull (.red_beta e1 e16833 e4522 e16853 (by exact plugCorrect [e4522] rfl e16833 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32694 (s : Reads G) : Core.Red G.1 G.2 e16849 e16854 :=
  baseFull (.red_app e16847 e16853 e16848 (h32693 s) ⟨by decide, by decide⟩)

private theorem h32699 (s : Reads G) : Core.Red G.1 G.2 e16854 e16855 :=
  baseFull (.red_beta e0 e16852 e16848 e16855 (by exact plugCorrect [e16848] rfl e16852 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32700 (s : Reads G) : Core.Red G.1 G.2 e16849 e16855 :=
  baseFull (.red_trans e16849 e16854 e16855 (h32694 s) (h32699 s) ⟨by decide, by decide⟩)

private theorem h32701 (s : Reads G) : Core.Red G.1 G.2 e16846 e16855 :=
  baseFull (.red_trans e16846 e16849 e16855 (h32687 s) (h32700 s) ⟨by decide, by decide⟩)

private theorem h32702 (s : Reads G) : Core.Red G.1 G.2 e16841 e16855 :=
  baseFull (.red_trans e16841 e16846 e16855 (h32681 s) (h32701 s) ⟨by decide, by decide⟩)

private theorem h32703 (s : Reads G) : Core.Red G.1 G.2 e16839 e16855 :=
  baseFull (.red_trans e16839 e16841 e16855 (h32667 s) (h32702 s) ⟨by decide, by decide⟩)

private theorem h32704 (s : Reads G) : Core.Red G.1 G.2 e16838 e16855 :=
  baseFull (.red_trans e16838 e16839 e16855 (h32658 s) (h32703 s) ⟨by decide, by decide⟩)

private theorem h32705 (s : Reads G) : Core.Red G.1 G.2 e16829 e16855 :=
  baseFull (.red_trans e16829 e16838 e16855 (h32655 s) (h32704 s) ⟨by decide, by decide⟩)

private theorem h32706 (s : Reads G) : Core.Red G.1 G.2 e16800 e16855 :=
  baseFull (.red_trans e16800 e16829 e16855 (h32635 s) (h32705 s) ⟨by decide, by decide⟩)

private theorem h32737 (s : Reads G) : Core.Check G.1 G.2 e16813 e16850 :=
  StringListBelowAt.firstField s.proj Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_zero_r _) (.lmax_same _) rfl (a := e16850) (b := e16848) (h32633 s) (.inr (h32706 s)) rfl rfl rfl

private theorem h32738 (s : Reads G) : Core.Red G.1 G.2 e16850 e16343 :=
  baseFull (.red_beta e1 e16331 e4522 e16343 (by exact plugCorrect [e4522] rfl e16331 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32739 (s : Reads G) : Core.Check G.1 G.2 e16814 e16342 :=
  baseFull (.check_app e16813 e4971 e16850 e4940 e16342 e4940 e16342 (h32737 s) (.inr (h32738 s)) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e16342 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32740 (s : Reads G) : Core.Red G.1 G.2 e16342 e16862 :=
  baseFull (.red_app e75 e4392 e16341 (h140 s) ⟨by decide, by decide⟩)

private theorem h32741 (s : Reads G) : Core.Red G.1 G.2 e16817 e16863 :=
  baseFull (.red_app e75 e4392 e16801 (h140 s) ⟨by decide, by decide⟩)

private theorem h32742 (s : Reads G) : Core.Red G.1 G.2 e16863 e16864 :=
  baseFull (.red_app e4392 e4397 e16801 (h151 s) ⟨by decide, by decide⟩)

private theorem h32743 (s : Reads G) : Core.Red G.1 G.2 e16862 e16865 :=
  baseFull (.red_app e4392 e4397 e16341 (h151 s) ⟨by decide, by decide⟩)

private theorem h32744 (s : Reads G) : Core.Red G.1 G.2 e16865 e16866 :=
  baseFull (.red_app e4397 e4406 e16341 (h184 s) ⟨by decide, by decide⟩)

private theorem h32745 (s : Reads G) : Core.Red G.1 G.2 e16864 e16867 :=
  baseFull (.red_app e4397 e4406 e16801 (h184 s) ⟨by decide, by decide⟩)

private theorem h32746 (s : Reads G) : Core.Red G.1 G.2 e16341 e16868 :=
  baseFull (.red_app e16328 e16472 e4522 (h31861 s) ⟨by decide, by decide⟩)

private theorem h32747 (s : Reads G) : Core.Red G.1 G.2 e16868 e16869 :=
  baseFull (.red_app e16472 e16484 e4522 (h31885 s) ⟨by decide, by decide⟩)

private theorem h32748 (s : Reads G) : Core.Red G.1 G.2 e16869 e16870 :=
  baseFull (.red_app e16484 e16539 e4522 (h31972 s) ⟨by decide, by decide⟩)

private theorem h32751 (s : Reads G) : Core.Red G.1 G.2 e16870 e16871 :=
  baseFull (.red_beta e1 e16538 e4522 e16871 (by exact plugCorrect [e4522] rfl e16538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32752 (s : Reads G) : Core.Red G.1 G.2 e16869 e16871 :=
  baseFull (.red_trans e16869 e16870 e16871 (h32748 s) (h32751 s) ⟨by decide, by decide⟩)

private theorem h32753 (s : Reads G) : Core.Red G.1 G.2 e16871 e16872 :=
  baseFull (.red_app e16537 e16548 e4522 (h31986 s) ⟨by decide, by decide⟩)

private theorem h32754 (s : Reads G) : Core.Red G.1 G.2 e16872 e16873 :=
  baseFull (.red_app e16548 e16556 e4522 (h32002 s) ⟨by decide, by decide⟩)

private theorem h32755 (s : Reads G) : Core.Red G.1 G.2 e16873 e16874 :=
  baseFull (.red_app e16556 e16593 e4522 (h32064 s) ⟨by decide, by decide⟩)

private theorem h32758 (s : Reads G) : Core.Red G.1 G.2 e16874 e16875 :=
  baseFull (.red_beta e1 e16592 e4522 e16875 (by exact plugCorrect [e4522] rfl e16592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32759 (s : Reads G) : Core.Red G.1 G.2 e16873 e16875 :=
  baseFull (.red_trans e16873 e16874 e16875 (h32755 s) (h32758 s) ⟨by decide, by decide⟩)

private theorem h32760 (s : Reads G) : Core.Red G.1 G.2 e16875 e16876 :=
  baseFull (.red_app e16591 e16600 e4522 (h32076 s) ⟨by decide, by decide⟩)

private theorem h32761 (s : Reads G) : Core.Red G.1 G.2 e16876 e16877 :=
  baseFull (.red_app e16600 e16605 e4522 (h32086 s) ⟨by decide, by decide⟩)

private theorem h32762 (s : Reads G) : Core.Red G.1 G.2 e16877 e16801 :=
  baseFull (.red_app e16605 e16398 e4522 (h32096 s) ⟨by decide, by decide⟩)

private theorem h32763 (s : Reads G) : Core.DefEq G.1 G.2 e16877 e16801 false :=
  baseFull (.defeq_red_ev e16877 e16801 e16801 e16801 e16801 e16801 e16801 e16801 Level.zero false false false false (h32762 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,positiveLiteral,Expr.fvb]⟩) (by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8]) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inl rfl⟩)

private theorem h32764 (s : Reads G) : Core.DefEq G.1 G.2 e16876 e16801 false :=
  baseFull (.defeq_red e16876 e16877 e16801 false false true (h32761 s) (fun _ => h32763 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32765 (s : Reads G) : Core.DefEq G.1 G.2 e16875 e16801 false :=
  baseFull (.defeq_red e16875 e16876 e16801 false false true (h32760 s) (fun _ => h32764 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32766 (s : Reads G) : Core.DefEq G.1 G.2 e16873 e16801 false :=
  baseFull (.defeq_red e16873 e16875 e16801 false false true (h32759 s) (fun _ => h32765 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32767 (s : Reads G) : Core.DefEq G.1 G.2 e16872 e16801 false :=
  baseFull (.defeq_red e16872 e16873 e16801 false false true (h32754 s) (fun _ => h32766 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32768 (s : Reads G) : Core.DefEq G.1 G.2 e16871 e16801 false :=
  baseFull (.defeq_red e16871 e16872 e16801 false false true (h32753 s) (fun _ => h32767 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32769 (s : Reads G) : Core.DefEq G.1 G.2 e16869 e16801 false :=
  baseFull (.defeq_red e16869 e16871 e16801 false false true (h32752 s) (fun _ => h32768 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32770 (s : Reads G) : Core.DefEq G.1 G.2 e16868 e16801 false :=
  baseFull (.defeq_red e16868 e16869 e16801 false false true (h32747 s) (fun _ => h32769 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32771 (s : Reads G) : Core.DefEq G.1 G.2 e16341 e16801 false :=
  baseFull (.defeq_red e16341 e16868 e16801 false false true (h32746 s) (fun _ => h32770 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32772 (s : Reads G) : Core.DefEq G.1 G.2 e16801 e16341 false :=
  baseFull (.defeq_symm e16801 e16341 false false (h32771 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32777 (s : Reads G) : Core.DefEq G.1 G.2 e16867 e16866 false :=
  baseFull (.defeq_app e4406 e16801 e4406 e16341 false false (fun h => (h rfl).elim) (fun _ => h32772 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e16801]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e16341]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h32778 (s : Reads G) : Core.DefEq G.1 G.2 e16864 e16866 false :=
  baseFull (.defeq_red e16864 e16867 e16866 false false true (h32745 s) (fun _ => h32777 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32779 (s : Reads G) : Core.DefEq G.1 G.2 e16866 e16864 false :=
  baseFull (.defeq_symm e16866 e16864 false false (h32778 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32780 (s : Reads G) : Core.DefEq G.1 G.2 e16865 e16864 false :=
  baseFull (.defeq_red e16865 e16866 e16864 false false true (h32744 s) (fun _ => h32779 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32781 (s : Reads G) : Core.DefEq G.1 G.2 e16862 e16864 false :=
  baseFull (.defeq_red e16862 e16865 e16864 false false true (h32743 s) (fun _ => h32780 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32782 (s : Reads G) : Core.DefEq G.1 G.2 e16864 e16862 false :=
  baseFull (.defeq_symm e16864 e16862 false false (h32781 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32783 (s : Reads G) : Core.DefEq G.1 G.2 e16863 e16862 false :=
  baseFull (.defeq_red e16863 e16864 e16862 false false true (h32742 s) (fun _ => h32782 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32784 (s : Reads G) : Core.DefEq G.1 G.2 e16817 e16862 false :=
  baseFull (.defeq_red e16817 e16863 e16862 false false true (h32741 s) (fun _ => h32783 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32785 (s : Reads G) : Core.DefEq G.1 G.2 e16862 e16817 false :=
  baseFull (.defeq_symm e16862 e16817 false false (h32784 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32786 (s : Reads G) : Core.DefEq G.1 G.2 e16342 e16817 false :=
  baseFull (.defeq_red e16342 e16862 e16817 false false true (h32740 s) (fun _ => h32785 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h32788 (s : Reads G) : Core.Check G.1 G.2 e16815 e16826 :=
  baseFull (.check_app_open e16803 e16814 e16827 e16817 e16826 e16342 e16826 (h32632 s) (.inl rfl) (h32739 s) (fun _ => h32786 s) trivial (by exact plugCorrect [e16814] rfl e16826 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32790 (s : Reads G) : Core.Check G.1 G.2 e16816 e16825 :=
  baseFull (.check_app e16815 e4971 e16826 e4940 e16825 e4940 e16825 (h32788 s) (.inl rfl) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e16825 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32792 (s : Reads G) : Core.Check G.1 G.2 e16811 e16878 :=
  baseFull (.check_lam e16800 e16810 e16816 e16825 e16825 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e16812] rfl e16810 0 (by decide)) (h32595 s) (.inl rfl) (h32790 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h32794 (s : Reads G) : Core.Check G.1 G.2 e16807 e16879 :=
  baseFull (.check_lam e4940 e16806 e16811 e16878 e16878 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e16806 0 (by decide)) (h1900 s) (.inl rfl) (h32792 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h32805 (s : Reads G) : Core.Check G.1 G.2 e16406 e16885 :=
  baseFull (.check_lam e1 e16405 e16807 e16879 e16884 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e16405 0 (by decide)) (h1 s) (.inl rfl) (h32794 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h32826 (s : Reads G) : Core.Red G.1 G.2 e16886 e16893 :=
  baseFull (.red_beta e1 e16388 e6099 e16893 (by exact plugCorrect [e6099] rfl e16388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32827 (s : Reads G) : Core.Red G.1 G.2 e16889 e16894 :=
  baseFull (.red_app e16886 e16893 e4971 (h32826 s) ⟨by decide, by decide⟩)

private theorem h32829 (s : Reads G) : Core.Red G.1 G.2 e16894 e16892 :=
  baseFull (.red_beta e4940 e16892 e4971 e16892 (by exact plugCorrect [e4971] rfl e16892 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32830 (s : Reads G) : Core.Red G.1 G.2 e16889 e16892 :=
  baseFull (.red_trans e16889 e16894 e16892 (h32827 s) (h32829 s) ⟨by decide, by decide⟩)

private theorem h32833 (s : Reads G) : Core.Red G.1 G.2 e16891 e16896 :=
  baseFull (.red_app e75 e4392 e16890 (h140 s) ⟨by decide, by decide⟩)

private theorem h32834 (s : Reads G) : Core.Red G.1 G.2 e16825 e16897 :=
  baseFull (.red_app e75 e4392 e16824 (h140 s) ⟨by decide, by decide⟩)

private theorem h32835 (s : Reads G) : Core.Red G.1 G.2 e16897 e16898 :=
  baseFull (.red_app e4392 e4397 e16824 (h151 s) ⟨by decide, by decide⟩)

private theorem h32836 (s : Reads G) : Core.Red G.1 G.2 e16896 e16899 :=
  baseFull (.red_app e4392 e4397 e16890 (h151 s) ⟨by decide, by decide⟩)

private theorem h32837 (s : Reads G) : Core.Red G.1 G.2 e16899 e16900 :=
  baseFull (.red_app e4397 e4406 e16890 (h184 s) ⟨by decide, by decide⟩)

private theorem h32838 (s : Reads G) : Core.Red G.1 G.2 e16898 e16901 :=
  baseFull (.red_app e4397 e4406 e16824 (h184 s) ⟨by decide, by decide⟩)

private theorem h32839 (s : Reads G) : Core.Red G.1 G.2 e16818 e16902 :=
  baseFull (.red_app e2667 e16021 e16801 (h30816 s) ⟨by decide, by decide⟩)

private theorem h32840 (s : Reads G) : Core.Red G.1 G.2 e16824 e16903 :=
  baseFull (.red_app e16818 e16902 e4352 (h32839 s) ⟨by decide, by decide⟩)

private theorem h32841 (s : Reads G) : Core.Red G.1 G.2 e16890 e16904 :=
  baseFull (.red_app e16328 e16472 e6099 (h31861 s) ⟨by decide, by decide⟩)

private theorem h32842 (s : Reads G) : Core.Red G.1 G.2 e16904 e16905 :=
  baseFull (.red_app e16472 e16484 e6099 (h31885 s) ⟨by decide, by decide⟩)

private theorem h32843 (s : Reads G) : Core.Red G.1 G.2 e16902 e16906 :=
  baseFull (.red_app e16021 e16033 e16801 (h30840 s) ⟨by decide, by decide⟩)

private theorem h32844 (s : Reads G) : Core.Red G.1 G.2 e16903 e16907 :=
  baseFull (.red_app e16902 e16906 e4352 (h32843 s) ⟨by decide, by decide⟩)

private theorem h32845 (s : Reads G) : Core.Red G.1 G.2 e16906 e16908 :=
  baseFull (.red_app e16033 e16076 e16801 (h30914 s) ⟨by decide, by decide⟩)

private theorem h32851 (s : Reads G) : Core.Red G.1 G.2 e16908 e16911 :=
  baseFull (.red_beta e1 e16075 e16801 e16911 (by exact plugCorrect [e16801] rfl e16075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32852 (s : Reads G) : Core.Red G.1 G.2 e16906 e16911 :=
  baseFull (.red_trans e16906 e16908 e16911 (h32845 s) (h32851 s) ⟨by decide, by decide⟩)

private theorem h32853 (s : Reads G) : Core.Red G.1 G.2 e16907 e16912 :=
  baseFull (.red_app e16906 e16911 e4352 (h32852 s) ⟨by decide, by decide⟩)

private theorem h32856 (s : Reads G) : Core.Red G.1 G.2 e16912 e16913 :=
  baseFull (.red_beta e1 e16910 e4352 e16913 (by exact plugCorrect [e4352] rfl e16910 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32857 (s : Reads G) : Core.Red G.1 G.2 e16907 e16913 :=
  baseFull (.red_trans e16907 e16912 e16913 (h32853 s) (h32856 s) ⟨by decide, by decide⟩)

private theorem h32858 (s : Reads G) : Core.Red G.1 G.2 e16905 e16914 :=
  baseFull (.red_app e16484 e16539 e6099 (h31972 s) ⟨by decide, by decide⟩)

private theorem h32861 (s : Reads G) : Core.Red G.1 G.2 e16914 e16915 :=
  baseFull (.red_beta e1 e16538 e6099 e16915 (by exact plugCorrect [e6099] rfl e16538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32862 (s : Reads G) : Core.Red G.1 G.2 e16905 e16915 :=
  baseFull (.red_trans e16905 e16914 e16915 (h32858 s) (h32861 s) ⟨by decide, by decide⟩)

private theorem h32863 (s : Reads G) : Core.Red G.1 G.2 e16915 e16916 :=
  baseFull (.red_app e16537 e16548 e6099 (h31986 s) ⟨by decide, by decide⟩)

private theorem h32864 (s : Reads G) : Core.Red G.1 G.2 e16909 e16917 :=
  baseFull (.red_app e16072 e16087 e16801 (h30932 s) ⟨by decide, by decide⟩)

private theorem h32865 (s : Reads G) : Core.Red G.1 G.2 e16913 e16918 :=
  baseFull (.red_app e16909 e16917 e4352 (h32864 s) ⟨by decide, by decide⟩)

private theorem h32866 (s : Reads G) : Core.Red G.1 G.2 e16917 e16919 :=
  baseFull (.red_app e16087 e16096 e16801 (h30946 s) ⟨by decide, by decide⟩)

private theorem h32867 (s : Reads G) : Core.Red G.1 G.2 e16918 e16920 :=
  baseFull (.red_app e16917 e16919 e4352 (h32866 s) ⟨by decide, by decide⟩)

private theorem h32868 (s : Reads G) : Core.Red G.1 G.2 e16916 e16921 :=
  baseFull (.red_app e16548 e16556 e6099 (h32002 s) ⟨by decide, by decide⟩)

private theorem h32869 (s : Reads G) : Core.Red G.1 G.2 e16921 e16922 :=
  baseFull (.red_app e16556 e16593 e6099 (h32064 s) ⟨by decide, by decide⟩)

private theorem h32872 (s : Reads G) : Core.Red G.1 G.2 e16922 e16923 :=
  baseFull (.red_beta e1 e16592 e6099 e16923 (by exact plugCorrect [e6099] rfl e16592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32873 (s : Reads G) : Core.Red G.1 G.2 e16921 e16923 :=
  baseFull (.red_trans e16921 e16922 e16923 (h32869 s) (h32872 s) ⟨by decide, by decide⟩)

private theorem h32874 (s : Reads G) : Core.Red G.1 G.2 e16919 e16924 :=
  baseFull (.red_app e16096 e2527 e16801 (h30955 s) ⟨by decide, by decide⟩)

private theorem h32875 (s : Reads G) : Core.Red G.1 G.2 e16920 e16925 :=
  baseFull (.red_app e16919 e16924 e4352 (h32874 s) ⟨by decide, by decide⟩)

private theorem h32876 (s : Reads G) : Core.Red G.1 G.2 e16923 e16926 :=
  baseFull (.red_app e16591 e16600 e6099 (h32076 s) ⟨by decide, by decide⟩)

private theorem h32877 (s : Reads G) : Core.Red G.1 G.2 e16926 e16927 :=
  baseFull (.red_app e16600 e16605 e6099 (h32086 s) ⟨by decide, by decide⟩)

private theorem h32878 (s : Reads G) : Core.Red G.1 G.2 e16927 e16928 :=
  baseFull (.red_app e16605 e16398 e6099 (h32096 s) ⟨by decide, by decide⟩)

private theorem h32881 (s : Reads G) : Core.Red G.1 G.2 e16929 e16930 :=
  baseFull (.red_app e16608 e16612 e6099 (h32110 s) ⟨by decide, by decide⟩)

private theorem h32886 (s : Reads G) : Core.Red G.1 G.2 e16930 e16932 :=
  baseFull (.red_beta e1 e16611 e6099 e16932 (by exact plugCorrect [e6099] rfl e16611 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32887 (s : Reads G) : Core.Red G.1 G.2 e16929 e16932 :=
  baseFull (.red_trans e16929 e16930 e16932 (h32881 s) (h32886 s) ⟨by decide, by decide⟩)

private theorem h32888 (s : Reads G) : Core.Red G.1 G.2 e16931 e16933 :=
  baseFull (.red_app e2818 e16616 e6099 (h32118 s) ⟨by decide, by decide⟩)

private theorem h32889 (s : Reads G) : Core.Red G.1 G.2 e16932 e16934 :=
  baseFull (.red_app e16931 e16933 e16610 (h32888 s) ⟨by decide, by decide⟩)

private theorem h32890 (s : Reads G) : Core.Red G.1 G.2 e16933 e16935 :=
  baseFull (.red_app e16616 e16627 e6099 (h32142 s) ⟨by decide, by decide⟩)

private theorem h32897 (s : Reads G) : Core.Red G.1 G.2 e16935 e16939 :=
  baseFull (.red_beta e1 e16626 e6099 e16939 (by exact plugCorrect [e6099] rfl e16626 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32898 (s : Reads G) : Core.Red G.1 G.2 e16933 e16939 :=
  baseFull (.red_trans e16933 e16935 e16939 (h32890 s) (h32897 s) ⟨by decide, by decide⟩)

private theorem h32899 (s : Reads G) : Core.Red G.1 G.2 e16934 e16940 :=
  baseFull (.red_app e16933 e16939 e16610 (h32898 s) ⟨by decide, by decide⟩)

private theorem h32903 (s : Reads G) : Core.Red G.1 G.2 e16940 e16942 :=
  baseFull (.red_beta e16621 e16938 e16610 e16942 (by exact plugCorrect [e16610] rfl e16938 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32904 (s : Reads G) : Core.Red G.1 G.2 e16934 e16942 :=
  baseFull (.red_trans e16934 e16940 e16942 (h32899 s) (h32903 s) ⟨by decide, by decide⟩)

private theorem h32905 (s : Reads G) : Core.Red G.1 G.2 e16936 e16943 :=
  baseFull (.red_app e16622 e16636 e6099 (h32160 s) ⟨by decide, by decide⟩)

private theorem h32906 (s : Reads G) : Core.Red G.1 G.2 e16941 e16944 :=
  baseFull (.red_app e16936 e16943 e16610 (h32905 s) ⟨by decide, by decide⟩)

private theorem h32907 (s : Reads G) : Core.Red G.1 G.2 e16943 e16945 :=
  baseFull (.red_app e16636 e16663 e6099 (h32210 s) ⟨by decide, by decide⟩)

private theorem h32911 (s : Reads G) : Core.Red G.1 G.2 e16945 e16947 :=
  baseFull (.red_beta e1 e16662 e6099 e16947 (by exact plugCorrect [e6099] rfl e16662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32912 (s : Reads G) : Core.Red G.1 G.2 e16943 e16947 :=
  baseFull (.red_trans e16943 e16945 e16947 (h32907 s) (h32911 s) ⟨by decide, by decide⟩)

private theorem h32913 (s : Reads G) : Core.Red G.1 G.2 e16944 e16948 :=
  baseFull (.red_app e16943 e16947 e16610 (h32912 s) ⟨by decide, by decide⟩)

private theorem h32916 (s : Reads G) : Core.Red G.1 G.2 e16948 e16949 :=
  baseFull (.red_beta e16621 e16946 e16610 e16949 (by exact plugCorrect [e16610] rfl e16946 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32925 (s : Reads G) : Core.Red G.1 G.2 e16949 e16953 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e16642) (z := e16671) (s := e16678) (mj := e6099) (ts := []) (x := e4522) (safe := e4522) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11528 s)

private theorem h32940 (s : Reads G) : Core.Red G.1 G.2 e16950 e16960 :=
  baseFull (.red_beta e2359 e7918 e16642 e16960 (by exact plugCorrect [e16642] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32941 (s : Reads G) : Core.Red G.1 G.2 e16951 e16961 :=
  baseFull (.red_app e16950 e16960 e16671 (h32940 s) ⟨by decide, by decide⟩)

private theorem h32954 (s : Reads G) : Core.Red G.1 G.2 e16961 e16966 :=
  baseFull (.red_beta e16684 e16959 e16671 e16966 (by exact plugCorrect [e16671] rfl e16959 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32955 (s : Reads G) : Core.Red G.1 G.2 e16951 e16966 :=
  baseFull (.red_trans e16951 e16961 e16966 (h32941 s) (h32954 s) ⟨by decide, by decide⟩)

private theorem h32956 (s : Reads G) : Core.Red G.1 G.2 e16952 e16967 :=
  baseFull (.red_app e16951 e16966 e16678 (h32955 s) ⟨by decide, by decide⟩)

private theorem h32967 (s : Reads G) : Core.Red G.1 G.2 e16967 e16971 :=
  baseFull (.red_beta e16688 e16965 e16678 e16971 (by exact plugCorrect [e16678] rfl e16965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32968 (s : Reads G) : Core.Red G.1 G.2 e16952 e16971 :=
  baseFull (.red_trans e16952 e16967 e16971 (h32956 s) (h32967 s) ⟨by decide, by decide⟩)

private theorem h32969 (s : Reads G) : Core.Red G.1 G.2 e16953 e16972 :=
  baseFull (.red_app e16952 e16971 e4522 (h32968 s) ⟨by decide, by decide⟩)

private theorem h32975 (s : Reads G) : Core.Red G.1 G.2 e16972 e16975 :=
  baseFull (.red_beta e1 e16970 e4522 e16975 (by exact plugCorrect [e4522] rfl e16970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32997 (s : Reads G) : Core.Red G.1 G.2 e16973 e16987 :=
  baseFull (.red_beta e1 e16677 e4522 e16987 (by exact plugCorrect [e4522] rfl e16677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h32998 (s : Reads G) : Core.Red G.1 G.2 e16975 e16988 :=
  baseFull (.red_app e16973 e16987 e16974 (h32997 s) ⟨by decide, by decide⟩)

private theorem h33006 (s : Reads G) : Core.Red G.1 G.2 e16988 e16991 :=
  baseFull (.red_beta e16979 e16986 e16974 e16991 (by exact plugCorrect [e16974] rfl e16986 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33007 (s : Reads G) : Core.Red G.1 G.2 e16975 e16991 :=
  baseFull (.red_trans e16975 e16988 e16991 (h32998 s) (h33006 s) ⟨by decide, by decide⟩)

private theorem h33008 (s : Reads G) : Core.Red G.1 G.2 e16972 e16991 :=
  baseFull (.red_trans e16972 e16975 e16991 (h32975 s) (h33007 s) ⟨by decide, by decide⟩)

private theorem h33009 (s : Reads G) : Core.Red G.1 G.2 e16953 e16991 :=
  baseFull (.red_trans e16953 e16972 e16991 (h32969 s) (h33008 s) ⟨by decide, by decide⟩)

private theorem h33010 (s : Reads G) : Core.Red G.1 G.2 e16949 e16991 :=
  baseFull (.red_trans e16949 e16953 e16991 (h32925 s) (h33009 s) ⟨by decide, by decide⟩)

private theorem h33011 (s : Reads G) : Core.Red G.1 G.2 e16948 e16991 :=
  baseFull (.red_trans e16948 e16949 e16991 (h32916 s) (h33010 s) ⟨by decide, by decide⟩)

private theorem h33012 (s : Reads G) : Core.Red G.1 G.2 e16944 e16991 :=
  baseFull (.red_trans e16944 e16948 e16991 (h32913 s) (h33011 s) ⟨by decide, by decide⟩)

private theorem h33013 (s : Reads G) : Core.Red G.1 G.2 e16941 e16991 :=
  baseFull (.red_trans e16941 e16944 e16991 (h32906 s) (h33012 s) ⟨by decide, by decide⟩)

private theorem h33020 (s : Reads G) : Core.Red G.1 G.2 e16942 e16989 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e16941 e16991 e16989 (.inr (h33013 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e16980,e16979,e16989,e16974],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e16980,e16979,e16989,e16974],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h33021 (s : Reads G) : Core.Red G.1 G.2 e16983 e16992 :=
  baseFull (.red_app e16610 e16694 e6099 (h32294 s) ⟨by decide, by decide⟩)

private theorem h33022 (s : Reads G) : Core.Red G.1 G.2 e16989 e16993 :=
  baseFull (.red_app e16983 e16992 e16974 (h33021 s) ⟨by decide, by decide⟩)

private theorem h33023 (s : Reads G) : Core.Red G.1 G.2 e16992 e16994 :=
  baseFull (.red_app e16694 e16703 e6099 (h32308 s) ⟨by decide, by decide⟩)

private theorem h33034 (s : Reads G) : Core.Red G.1 G.2 e16994 e17000 :=
  baseFull (.red_beta e1 e16702 e6099 e17000 (by exact plugCorrect [e6099] rfl e16702 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33035 (s : Reads G) : Core.Red G.1 G.2 e16992 e17000 :=
  baseFull (.red_trans e16992 e16994 e17000 (h33023 s) (h33034 s) ⟨by decide, by decide⟩)

private theorem h33036 (s : Reads G) : Core.Red G.1 G.2 e16993 e17001 :=
  baseFull (.red_app e16992 e17000 e16974 (h33035 s) ⟨by decide, by decide⟩)

private theorem h33039 (s : Reads G) : Core.Red G.1 G.2 e17001 e17002 :=
  baseFull (.red_beta e16995 e16999 e16974 e17002 (by exact plugCorrect [e16974] rfl e16999 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33040 (s : Reads G) : Core.Red G.1 G.2 e16993 e17002 :=
  baseFull (.red_trans e16993 e17001 e17002 (h33036 s) (h33039 s) ⟨by decide, by decide⟩)

private theorem h33041 (s : Reads G) : Core.Red G.1 G.2 e16996 e17003 :=
  baseFull (.red_app e2840 e16721 e6099 (h32341 s) ⟨by decide, by decide⟩)

private theorem h33042 (s : Reads G) : Core.Red G.1 G.2 e16997 e17004 :=
  baseFull (.red_app e16996 e17003 e2844 (h33041 s) ⟨by decide, by decide⟩)

private theorem h33043 (s : Reads G) : Core.Red G.1 G.2 e16998 e17005 :=
  baseFull (.red_app e16997 e17004 e16699 (h33042 s) ⟨by decide, by decide⟩)

private theorem h33044 (s : Reads G) : Core.Red G.1 G.2 e17002 e17006 :=
  baseFull (.red_app e16998 e17005 e16974 (h33043 s) ⟨by decide, by decide⟩)

private theorem h33045 (s : Reads G) : Core.Red G.1 G.2 e17003 e17007 :=
  baseFull (.red_app e16721 e16738 e6099 (h32374 s) ⟨by decide, by decide⟩)

private theorem h33056 (s : Reads G) : Core.Red G.1 G.2 e17007 e17012 :=
  baseFull (.red_beta e1 e16737 e6099 e17012 (by exact plugCorrect [e6099] rfl e16737 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33057 (s : Reads G) : Core.Red G.1 G.2 e17003 e17012 :=
  baseFull (.red_trans e17003 e17007 e17012 (h33045 s) (h33056 s) ⟨by decide, by decide⟩)

private theorem h33058 (s : Reads G) : Core.Red G.1 G.2 e17004 e17013 :=
  baseFull (.red_app e17003 e17012 e2844 (h33057 s) ⟨by decide, by decide⟩)

private theorem h33063 (s : Reads G) : Core.Red G.1 G.2 e17013 e17016 :=
  baseFull (.red_beta e16727 e17011 e2844 e17016 (by exact plugCorrect [e2844] rfl e17011 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33064 (s : Reads G) : Core.Red G.1 G.2 e17004 e17016 :=
  baseFull (.red_trans e17004 e17013 e17016 (h33058 s) (h33063 s) ⟨by decide, by decide⟩)

private theorem h33065 (s : Reads G) : Core.Red G.1 G.2 e17005 e17017 :=
  baseFull (.red_app e17004 e17016 e16699 (h33064 s) ⟨by decide, by decide⟩)

private theorem h33068 (s : Reads G) : Core.Red G.1 G.2 e17017 e17018 :=
  baseFull (.red_beta e16729 e17015 e16699 e17018 (by exact plugCorrect [e16699] rfl e17015 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33069 (s : Reads G) : Core.Red G.1 G.2 e17005 e17018 :=
  baseFull (.red_trans e17005 e17017 e17018 (h33065 s) (h33068 s) ⟨by decide, by decide⟩)

private theorem h33070 (s : Reads G) : Core.Red G.1 G.2 e17006 e17019 :=
  baseFull (.red_app e17005 e17018 e16974 (h33069 s) ⟨by decide, by decide⟩)

private theorem h33071 (s : Reads G) : Core.Red G.1 G.2 e17008 e17020 :=
  baseFull (.red_app e16732 e16755 e6099 (h32413 s) ⟨by decide, by decide⟩)

private theorem h33072 (s : Reads G) : Core.Red G.1 G.2 e17014 e17021 :=
  baseFull (.red_app e17008 e17020 e16746 (h33071 s) ⟨by decide, by decide⟩)

private theorem h33073 (s : Reads G) : Core.Red G.1 G.2 e17018 e17022 :=
  baseFull (.red_app e17014 e17021 e16752 (h33072 s) ⟨by decide, by decide⟩)

private theorem h33074 (s : Reads G) : Core.Red G.1 G.2 e17019 e17023 :=
  baseFull (.red_app e17018 e17022 e16974 (h33073 s) ⟨by decide, by decide⟩)

private theorem h33075 (s : Reads G) : Core.Red G.1 G.2 e17020 e17024 :=
  baseFull (.red_app e16755 e16772 e6099 (h32445 s) ⟨by decide, by decide⟩)

private theorem h33082 (s : Reads G) : Core.Red G.1 G.2 e17024 e17027 :=
  baseFull (.red_beta e1 e16771 e6099 e17027 (by exact plugCorrect [e6099] rfl e16771 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33083 (s : Reads G) : Core.Red G.1 G.2 e17020 e17027 :=
  baseFull (.red_trans e17020 e17024 e17027 (h33075 s) (h33082 s) ⟨by decide, by decide⟩)

private theorem h33084 (s : Reads G) : Core.Red G.1 G.2 e17021 e17028 :=
  baseFull (.red_app e17020 e17027 e16746 (h33083 s) ⟨by decide, by decide⟩)

private theorem h33088 (s : Reads G) : Core.Red G.1 G.2 e17028 e17030 :=
  baseFull (.red_beta e16760 e17026 e16746 e17030 (by exact plugCorrect [e16746] rfl e17026 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33089 (s : Reads G) : Core.Red G.1 G.2 e17021 e17030 :=
  baseFull (.red_trans e17021 e17028 e17030 (h33084 s) (h33088 s) ⟨by decide, by decide⟩)

private theorem h33090 (s : Reads G) : Core.Red G.1 G.2 e17022 e17031 :=
  baseFull (.red_app e17021 e17030 e16752 (h33089 s) ⟨by decide, by decide⟩)

private theorem h33093 (s : Reads G) : Core.Red G.1 G.2 e17031 e17032 :=
  baseFull (.red_beta e16762 e17029 e16752 e17032 (by exact plugCorrect [e16752] rfl e17029 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33102 (s : Reads G) : Core.Red G.1 G.2 e17032 e17036 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e16731) (z := e16746) (s := e16785) (mj := e6099) (ts := []) (x := e4522) (safe := e4522) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h11528 s)

private theorem h33112 (s : Reads G) : Core.Red G.1 G.2 e17033 e17043 :=
  baseFull (.red_beta e2359 e7918 e16731 e17043 (by exact plugCorrect [e16731] rfl e7918 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33113 (s : Reads G) : Core.Red G.1 G.2 e17034 e17044 :=
  baseFull (.red_app e17033 e17043 e16746 (h33112 s) ⟨by decide, by decide⟩)

private theorem h33126 (s : Reads G) : Core.Red G.1 G.2 e17044 e17049 :=
  baseFull (.red_beta e16760 e17042 e16746 e17049 (by exact plugCorrect [e16746] rfl e17042 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33127 (s : Reads G) : Core.Red G.1 G.2 e17034 e17049 :=
  baseFull (.red_trans e17034 e17044 e17049 (h33113 s) (h33126 s) ⟨by decide, by decide⟩)

private theorem h33128 (s : Reads G) : Core.Red G.1 G.2 e17035 e17050 :=
  baseFull (.red_app e17034 e17049 e16785 (h33127 s) ⟨by decide, by decide⟩)

private theorem h33139 (s : Reads G) : Core.Red G.1 G.2 e17050 e17054 :=
  baseFull (.red_beta e16793 e17048 e16785 e17054 (by exact plugCorrect [e16785] rfl e17048 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33140 (s : Reads G) : Core.Red G.1 G.2 e17035 e17054 :=
  baseFull (.red_trans e17035 e17050 e17054 (h33128 s) (h33139 s) ⟨by decide, by decide⟩)

private theorem h33141 (s : Reads G) : Core.Red G.1 G.2 e17036 e17055 :=
  baseFull (.red_app e17035 e17054 e4522 (h33140 s) ⟨by decide, by decide⟩)

private theorem h33147 (s : Reads G) : Core.Red G.1 G.2 e17055 e17058 :=
  baseFull (.red_beta e1 e17053 e4522 e17058 (by exact plugCorrect [e4522] rfl e17053 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33153 (s : Reads G) : Core.Red G.1 G.2 e17056 e17061 :=
  baseFull (.red_beta e1 e16784 e4522 e17061 (by exact plugCorrect [e4522] rfl e16784 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33154 (s : Reads G) : Core.Red G.1 G.2 e17058 e17062 :=
  baseFull (.red_app e17056 e17061 e17057 (h33153 s) ⟨by decide, by decide⟩)

private theorem h33156 (s : Reads G) : Core.Red G.1 G.2 e17062 e17060 :=
  baseFull (.red_beta e17059 e17060 e17057 e17060 (by exact plugCorrect [e17057] rfl e17060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33159 (s : Reads G) : Core.Red G.1 G.2 e17060 e17063 :=
  baseFull (.red_beta e1 e16751 e4522 e17063 (by exact plugCorrect [e4522] rfl e16751 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33163 (s : Reads G) : Core.Red G.1 G.2 e17063 e17064 :=
  baseFull (.red_beta e1 e16698 e4522 e17064 (by exact plugCorrect [e4522] rfl e16698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33164 (s : Reads G) : Core.Red G.1 G.2 e17060 e17064 :=
  baseFull (.red_trans e17060 e17063 e17064 (h33159 s) (h33163 s) ⟨by decide, by decide⟩)

private theorem h33165 (s : Reads G) : Core.Red G.1 G.2 e17062 e17064 :=
  baseFull (.red_trans e17062 e17060 e17064 (h33156 s) (h33164 s) ⟨by decide, by decide⟩)

private theorem h33166 (s : Reads G) : Core.Red G.1 G.2 e17058 e17064 :=
  baseFull (.red_trans e17058 e17062 e17064 (h33154 s) (h33165 s) ⟨by decide, by decide⟩)

private theorem h33167 (s : Reads G) : Core.Red G.1 G.2 e17055 e17064 :=
  baseFull (.red_trans e17055 e17058 e17064 (h33147 s) (h33166 s) ⟨by decide, by decide⟩)

private theorem h33168 (s : Reads G) : Core.Red G.1 G.2 e17036 e17064 :=
  baseFull (.red_trans e17036 e17055 e17064 (h33141 s) (h33167 s) ⟨by decide, by decide⟩)

private theorem h33169 (s : Reads G) : Core.Red G.1 G.2 e17032 e17064 :=
  baseFull (.red_trans e17032 e17036 e17064 (h33102 s) (h33168 s) ⟨by decide, by decide⟩)

private theorem h33170 (s : Reads G) : Core.Red G.1 G.2 e17031 e17064 :=
  baseFull (.red_trans e17031 e17032 e17064 (h33093 s) (h33169 s) ⟨by decide, by decide⟩)

private theorem h33171 (s : Reads G) : Core.Red G.1 G.2 e17022 e17064 :=
  baseFull (.red_trans e17022 e17031 e17064 (h33090 s) (h33170 s) ⟨by decide, by decide⟩)

private theorem h33172 (s : Reads G) : Core.Red G.1 G.2 e17023 e17065 :=
  baseFull (.red_app e17022 e17064 e16974 (h33171 s) ⟨by decide, by decide⟩)

private theorem h33178 (s : Reads G) : Core.Red G.1 G.2 e17065 e17068 :=
  baseFull (.red_beta e16995 e16697 e16974 e17068 (by exact plugCorrect [e16974] rfl e16697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33179 (s : Reads G) : Core.Red G.1 G.2 e17023 e17068 :=
  baseFull (.red_trans e17023 e17065 e17068 (h33172 s) (h33178 s) ⟨by decide, by decide⟩)

private theorem h33182 (s : Reads G) : Core.Red G.1 G.2 e17069 e17070 :=
  baseFull (.red_app e16608 e16612 e4522 (h32110 s) ⟨by decide, by decide⟩)

private theorem h33187 (s : Reads G) : Core.Red G.1 G.2 e17070 e17072 :=
  baseFull (.red_beta e1 e16611 e4522 e17072 (by exact plugCorrect [e4522] rfl e16611 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33188 (s : Reads G) : Core.Red G.1 G.2 e17069 e17072 :=
  baseFull (.red_trans e17069 e17070 e17072 (h33182 s) (h33187 s) ⟨by decide, by decide⟩)

private theorem h33189 (s : Reads G) : Core.Red G.1 G.2 e17071 e17073 :=
  baseFull (.red_app e2818 e16616 e4522 (h32118 s) ⟨by decide, by decide⟩)

private theorem h33190 (s : Reads G) : Core.Red G.1 G.2 e17072 e17074 :=
  baseFull (.red_app e17071 e17073 e16610 (h33189 s) ⟨by decide, by decide⟩)

private theorem h33191 (s : Reads G) : Core.Red G.1 G.2 e17073 e17075 :=
  baseFull (.red_app e16616 e16627 e4522 (h32142 s) ⟨by decide, by decide⟩)

private theorem h33198 (s : Reads G) : Core.Red G.1 G.2 e17075 e17079 :=
  baseFull (.red_beta e1 e16626 e4522 e17079 (by exact plugCorrect [e4522] rfl e16626 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33199 (s : Reads G) : Core.Red G.1 G.2 e17073 e17079 :=
  baseFull (.red_trans e17073 e17075 e17079 (h33191 s) (h33198 s) ⟨by decide, by decide⟩)

private theorem h33200 (s : Reads G) : Core.Red G.1 G.2 e17074 e17080 :=
  baseFull (.red_app e17073 e17079 e16610 (h33199 s) ⟨by decide, by decide⟩)

private theorem h33204 (s : Reads G) : Core.Red G.1 G.2 e17080 e17082 :=
  baseFull (.red_beta e16621 e17078 e16610 e17082 (by exact plugCorrect [e16610] rfl e17078 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33205 (s : Reads G) : Core.Red G.1 G.2 e17074 e17082 :=
  baseFull (.red_trans e17074 e17080 e17082 (h33200 s) (h33204 s) ⟨by decide, by decide⟩)

private theorem h33206 (s : Reads G) : Core.Red G.1 G.2 e17076 e17083 :=
  baseFull (.red_app e16622 e16636 e4522 (h32160 s) ⟨by decide, by decide⟩)

private theorem h33207 (s : Reads G) : Core.Red G.1 G.2 e17081 e17084 :=
  baseFull (.red_app e17076 e17083 e16610 (h33206 s) ⟨by decide, by decide⟩)

private theorem h33208 (s : Reads G) : Core.Red G.1 G.2 e17083 e17085 :=
  baseFull (.red_app e16636 e16663 e4522 (h32210 s) ⟨by decide, by decide⟩)

private theorem h33212 (s : Reads G) : Core.Red G.1 G.2 e17085 e17087 :=
  baseFull (.red_beta e1 e16662 e4522 e17087 (by exact plugCorrect [e4522] rfl e16662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33213 (s : Reads G) : Core.Red G.1 G.2 e17083 e17087 :=
  baseFull (.red_trans e17083 e17085 e17087 (h33208 s) (h33212 s) ⟨by decide, by decide⟩)

private theorem h33214 (s : Reads G) : Core.Red G.1 G.2 e17084 e17088 :=
  baseFull (.red_app e17083 e17087 e16610 (h33213 s) ⟨by decide, by decide⟩)

private theorem h33217 (s : Reads G) : Core.Red G.1 G.2 e17088 e16974 :=
  baseFull (.red_beta e16621 e17086 e16610 e16974 (by exact plugCorrect [e16610] rfl e17086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33218 (s : Reads G) : Core.Red G.1 G.2 e17084 e16974 :=
  baseFull (.red_trans e17084 e17088 e16974 (h33214 s) (h33217 s) ⟨by decide, by decide⟩)

private theorem h33221 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e16974 true :=
  Recursive.deriveFull (.guard ⟨.many,.stuck_rec e16974 e4522 e4522 e1 3 0 0 0 2 1 ⟨by decide,[(Level.succ Level.zero)],[e16642,e16671,e16678,e4522],[e16642,e16671,e16678],[],[],0,(Spine.spine_app _ e4522 _ [e16642,e16671,e16678] (Spine.spine_app _ e16678 _ [e16642,e16671] (Spine.spine_app _ e16671 _ [e16642] (Spine.spine_app _ e16642 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))),s.recKind53,s.recPrivate53,s.recData53,rfl,(.inl rfl)⟩ (h11526 s) ⟨e1,[],[],(h22823 s),(.inl rfl),(Spine.spine_head e1 (fun _ _ h => nomatch h)),s.isInd1,s.indPrivate1,s.indData1⟩ (by decide)⟩)

private theorem h33222 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16974 2 :=
  baseFull (.normal_stuck e16974 2 true (.inr rfl) (h33221 s))

private theorem h33223 (s : Reads G) : Core.DefEq G.1 G.2 e17084 e16974 true :=
  baseFull (.defeq_red_ev e17084 e16974 e16974 e16974 e16974 e16974 e16974 e16974 Level.zero true true false false (h33218 s) (fun h => nomatch h) (by intro h; first | rfl | cases h) (by decide) (by intro h; first | rfl | contradiction) (.inl rfl) (.inr ⟨rfl,by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,positiveLiteral,Expr.fvb]⟩) (fun _ => h33222 s) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (by intro h; first | rfl | cases h) (.inl rfl) (by intro h; first | rfl | cases h) (by intro h; first | rfl | cases h) ⟨by decide,by decide,.inr rfl⟩)

private theorem h33224 (s : Reads G) : Core.DefEq G.1 G.2 e17081 e16974 true :=
  baseFull (.defeq_red e17081 e17084 e16974 true true true (h33207 s) (fun _ => h33223 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33229 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e17081 1 :=
  baseFull (.normal_shape e17081 1 (.inl rfl) (NatAddGo.shapeConst (IotaWitness.spine 13 [(Level.succ Level.zero)] [e2220,e4522,e16610]) s.elim81 s.plain81))

private theorem h33231 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e17082 1 :=
  baseFull (.normal_proj e17082 e17081 e7795 7 0 [] [e2220,e4522,e16610] (Spine.spine_head e17082 (fun _ _ h => nomatch h)) (h33229 s) (Spine.spine_app _ e16610 _ [e2220,e4522] (Spine.spine_app _ e4522 _ [e2220] (Spine.spine_app _ e2220 _ [] (Spine.spine_head e7795 (fun _ _ h => nomatch h))))) s.notCtor33231)

private theorem h33232 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e16974 1 :=
  baseFull (.normal_stuck e16974 1 true (.inl rfl) (h33221 s))

private theorem h33234 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e17066 1 :=
  baseFull (.normal_proj e17066 e16974 e7825 7 0 [] [e16642,e16671,e16678,e4522] (Spine.spine_head e17066 (fun _ _ h => nomatch h)) (h33232 s) (Spine.spine_app _ e4522 _ [e16642,e16671,e16678] (Spine.spine_app _ e16678 _ [e16642,e16671] (Spine.spine_app _ e16671 _ [e16642] (Spine.spine_app _ e16642 _ [] (Spine.spine_head e7825 (fun _ _ h => nomatch h)))))) s.notCtor33234)

private theorem h33235 (s : Reads G) : Core.DefEq G.1 G.2 e17082 e17066 true :=
  baseFull (.defeq_proj 7 0 e17081 e16974 true true (fun _ => h33224 s) (h33231 s) (h33234 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h33236 (s : Reads G) : Core.DefEq G.1 G.2 e17074 e17066 true :=
  baseFull (.defeq_red e17074 e17082 e17066 true true true (h33205 s) (fun _ => h33235 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33237 (s : Reads G) : Core.DefEq G.1 G.2 e17072 e17066 true :=
  baseFull (.defeq_red e17072 e17074 e17066 true true true (h33190 s) (fun _ => h33236 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33238 (s : Reads G) : Core.DefEq G.1 G.2 e17069 e17066 true :=
  baseFull (.defeq_red e17069 e17072 e17066 true true true (h33188 s) (fun _ => h33237 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33239 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e17066 true :=
  baseFull (.stuck_proj e17066 e16974 e16974 7 0 [] (by decide) (Spine.spine_head e17066 (fun _ _ h => nomatch h)) false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h33221 s))

private theorem h33240 (s : Reads G) : Core.Recursive.Normal (Core.Recursive.Full G.1 G.2) e17066 2 :=
  baseFull (.normal_stuck e17066 2 true (.inr rfl) (h33239 s))

private theorem h33241 (s : Reads G) : Core.DefEq G.1 G.2 e16801 e17066 false :=
  baseFull (.defeq_delta_nat 44 0 e2860 e1179 e16801 e17066 e17066 e17066 [e4352,e4522] false false (by rw [s.class171]; decide) (by rw [s.class171]; decide) s.v171 s.c171 (by lv) rfl (by decide) (fun _ => relax (h33238 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,Expr.fvb]) (fun _ => h33240 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33242 (s : Reads G) : Core.DefEq G.1 G.2 e17066 e16801 false :=
  baseFull (.defeq_symm e17066 e16801 false false (h33241 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33248 (s : Reads G) : Core.DefEq G.1 G.2 e17067 e16924 false :=
  baseFull (.defeq_app e2527 e17066 e2527 e16801 false false (fun h => (h rfl).elim) (fun _ => h33242 s) (.shape_const e17067 35 [] [e17066] (Spine.spine_app _ e17066 _ [] (Spine.spine_head e2527 (fun _ _ h => nomatch h))) s.elim151 (by rw [s.class151]; decide) (by rw [s.class151]; decide)) (.shape_const e16924 35 [] [e16801] (Spine.spine_app _ e16801 _ [] (Spine.spine_head e2527 (fun _ _ h => nomatch h))) s.elim151 (by rw [s.class151]; decide) (by rw [s.class151]; decide)) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33249 (s : Reads G) : Core.DefEq G.1 G.2 e17068 e16925 false :=
  baseFull (.defeq_app_ev e17067 e4352 e16924 e4352 e17068 e16925 false false (fun _ => h33248 s) (fun h => (h rfl).elim) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,Expr.fvb]⟩, (by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8]), (by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8])⟩ ⟨by decide,by decide,.inl rfl⟩)

private theorem h33250 (s : Reads G) : Core.DefEq G.1 G.2 e17023 e16925 false :=
  baseFull (.defeq_red e17023 e17068 e16925 false false true (h33179 s) (fun _ => h33249 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33251 (s : Reads G) : Core.DefEq G.1 G.2 e17019 e16925 false :=
  baseFull (.defeq_red e17019 e17023 e16925 false false true (h33074 s) (fun _ => h33250 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33252 (s : Reads G) : Core.DefEq G.1 G.2 e17006 e16925 false :=
  baseFull (.defeq_red e17006 e17019 e16925 false false true (h33070 s) (fun _ => h33251 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33253 (s : Reads G) : Core.DefEq G.1 G.2 e17002 e16925 false :=
  baseFull (.defeq_red e17002 e17006 e16925 false false true (h33044 s) (fun _ => h33252 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33254 (s : Reads G) : Core.DefEq G.1 G.2 e16993 e16925 false :=
  baseFull (.defeq_red e16993 e17002 e16925 false false true (h33040 s) (fun _ => h33253 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33255 (s : Reads G) : Core.DefEq G.1 G.2 e16989 e16925 false :=
  baseFull (.defeq_red e16989 e16993 e16925 false false true (h33022 s) (fun _ => h33254 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33256 (s : Reads G) : Core.DefEq G.1 G.2 e16942 e16925 false :=
  baseFull (.defeq_red e16942 e16989 e16925 false false true (h33020 s) (fun _ => h33255 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33257 (s : Reads G) : Core.DefEq G.1 G.2 e16934 e16925 false :=
  baseFull (.defeq_red e16934 e16942 e16925 false false true (h32904 s) (fun _ => h33256 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33258 (s : Reads G) : Core.DefEq G.1 G.2 e16932 e16925 false :=
  baseFull (.defeq_red e16932 e16934 e16925 false false true (h32889 s) (fun _ => h33257 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33259 (s : Reads G) : Core.DefEq G.1 G.2 e16929 e16925 false :=
  baseFull (.defeq_red e16929 e16932 e16925 false false true (h32887 s) (fun _ => h33258 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33260 (s : Reads G) : Core.DefEq G.1 G.2 e16928 e16925 false :=
  baseFull (.defeq_delta_nat 44 0 e2860 e1179 e16928 e16925 e16925 e16925 [e4352,e6099] false false (by rw [s.class171]; decide) (by rw [s.class171]; decide) s.v171 s.c171 (by lv) rfl (by decide) (fun _ => h33259 s) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8,Expr.fvb]) (by simp [primitiveClass,s.class6, s.class53, s.class81, s.class171, s.class151, s.class8]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33261 (s : Reads G) : Core.DefEq G.1 G.2 e16927 e16925 false :=
  baseFull (.defeq_red e16927 e16928 e16925 false false true (h32878 s) (fun _ => h33260 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33262 (s : Reads G) : Core.DefEq G.1 G.2 e16926 e16925 false :=
  baseFull (.defeq_red e16926 e16927 e16925 false false true (h32877 s) (fun _ => h33261 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33263 (s : Reads G) : Core.DefEq G.1 G.2 e16923 e16925 false :=
  baseFull (.defeq_red e16923 e16926 e16925 false false true (h32876 s) (fun _ => h33262 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33264 (s : Reads G) : Core.DefEq G.1 G.2 e16925 e16923 false :=
  baseFull (.defeq_symm e16925 e16923 false false (h33263 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33265 (s : Reads G) : Core.DefEq G.1 G.2 e16920 e16923 false :=
  baseFull (.defeq_red e16920 e16925 e16923 false false true (h32875 s) (fun _ => h33264 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33266 (s : Reads G) : Core.DefEq G.1 G.2 e16923 e16920 false :=
  baseFull (.defeq_symm e16923 e16920 false false (h33265 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33267 (s : Reads G) : Core.DefEq G.1 G.2 e16921 e16920 false :=
  baseFull (.defeq_red e16921 e16923 e16920 false false true (h32873 s) (fun _ => h33266 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33268 (s : Reads G) : Core.DefEq G.1 G.2 e16916 e16920 false :=
  baseFull (.defeq_red e16916 e16921 e16920 false false true (h32868 s) (fun _ => h33267 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33269 (s : Reads G) : Core.DefEq G.1 G.2 e16920 e16916 false :=
  baseFull (.defeq_symm e16920 e16916 false false (h33268 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33270 (s : Reads G) : Core.DefEq G.1 G.2 e16918 e16916 false :=
  baseFull (.defeq_red e16918 e16920 e16916 false false true (h32867 s) (fun _ => h33269 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33271 (s : Reads G) : Core.DefEq G.1 G.2 e16913 e16916 false :=
  baseFull (.defeq_red e16913 e16918 e16916 false false true (h32865 s) (fun _ => h33270 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33272 (s : Reads G) : Core.DefEq G.1 G.2 e16916 e16913 false :=
  baseFull (.defeq_symm e16916 e16913 false false (h33271 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33273 (s : Reads G) : Core.DefEq G.1 G.2 e16915 e16913 false :=
  baseFull (.defeq_red e16915 e16916 e16913 false false true (h32863 s) (fun _ => h33272 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33274 (s : Reads G) : Core.DefEq G.1 G.2 e16905 e16913 false :=
  baseFull (.defeq_red e16905 e16915 e16913 false false true (h32862 s) (fun _ => h33273 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33275 (s : Reads G) : Core.DefEq G.1 G.2 e16913 e16905 false :=
  baseFull (.defeq_symm e16913 e16905 false false (h33274 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33276 (s : Reads G) : Core.DefEq G.1 G.2 e16907 e16905 false :=
  baseFull (.defeq_red e16907 e16913 e16905 false false true (h32857 s) (fun _ => h33275 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33277 (s : Reads G) : Core.DefEq G.1 G.2 e16903 e16905 false :=
  baseFull (.defeq_red e16903 e16907 e16905 false false true (h32844 s) (fun _ => h33276 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33278 (s : Reads G) : Core.DefEq G.1 G.2 e16905 e16903 false :=
  baseFull (.defeq_symm e16905 e16903 false false (h33277 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33279 (s : Reads G) : Core.DefEq G.1 G.2 e16904 e16903 false :=
  baseFull (.defeq_red e16904 e16905 e16903 false false true (h32842 s) (fun _ => h33278 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33280 (s : Reads G) : Core.DefEq G.1 G.2 e16890 e16903 false :=
  baseFull (.defeq_red e16890 e16904 e16903 false false true (h32841 s) (fun _ => h33279 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33281 (s : Reads G) : Core.DefEq G.1 G.2 e16903 e16890 false :=
  baseFull (.defeq_symm e16903 e16890 false false (h33280 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33282 (s : Reads G) : Core.DefEq G.1 G.2 e16824 e16890 false :=
  baseFull (.defeq_red e16824 e16903 e16890 false false true (h32840 s) (fun _ => h33281 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33287 (s : Reads G) : Core.DefEq G.1 G.2 e16901 e16900 false :=
  baseFull (.defeq_app e4406 e16824 e4406 e16890 false false (fun h => (h rfl).elim) (fun _ => h33282 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e16824]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e16890]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33288 (s : Reads G) : Core.DefEq G.1 G.2 e16898 e16900 false :=
  baseFull (.defeq_red e16898 e16901 e16900 false false true (h32838 s) (fun _ => h33287 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33289 (s : Reads G) : Core.DefEq G.1 G.2 e16900 e16898 false :=
  baseFull (.defeq_symm e16900 e16898 false false (h33288 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33290 (s : Reads G) : Core.DefEq G.1 G.2 e16899 e16898 false :=
  baseFull (.defeq_red e16899 e16900 e16898 false false true (h32837 s) (fun _ => h33289 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33291 (s : Reads G) : Core.DefEq G.1 G.2 e16896 e16898 false :=
  baseFull (.defeq_red e16896 e16899 e16898 false false true (h32836 s) (fun _ => h33290 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33292 (s : Reads G) : Core.DefEq G.1 G.2 e16898 e16896 false :=
  baseFull (.defeq_symm e16898 e16896 false false (h33291 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33293 (s : Reads G) : Core.DefEq G.1 G.2 e16897 e16896 false :=
  baseFull (.defeq_red e16897 e16898 e16896 false false true (h32835 s) (fun _ => h33292 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33294 (s : Reads G) : Core.DefEq G.1 G.2 e16825 e16896 false :=
  baseFull (.defeq_red e16825 e16897 e16896 false false true (h32834 s) (fun _ => h33293 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33295 (s : Reads G) : Core.DefEq G.1 G.2 e16896 e16825 false :=
  baseFull (.defeq_symm e16896 e16825 false false (h33294 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33296 (s : Reads G) : Core.DefEq G.1 G.2 e16891 e16825 false :=
  baseFull (.defeq_red e16891 e16896 e16825 false false true (h32833 s) (fun _ => h33295 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33297 (s : Reads G) : Core.DefEq G.1 G.2 e16892 e16878 false :=
  baseFull (.defeq_pi e16800 e16800 e16891 e16825 e16891 e16825 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16895] rfl e16891 0 (by decide)) (by exact plugCorrect [e16895] rfl e16825 0 (by decide)) (fun _ => h33296 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33298 (s : Reads G) : Core.DefEq G.1 G.2 e16889 e16878 false :=
  baseFull (.defeq_red e16889 e16892 e16878 false false true (h32830 s) (fun _ => h33297 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33299 (s : Reads G) : Core.DefEq G.1 G.2 e16878 e16889 false :=
  baseFull (.defeq_symm e16878 e16889 false false (h33298 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h33300 (s : Reads G) : Core.DefEq G.1 G.2 e16879 e16888 false :=
  baseFull (.defeq_pi e4940 e4940 e16878 e16887 e16878 e16889 2 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4971] rfl e16878 0 (by decide)) (by exact plugCorrect [e4971] rfl e16887 0 (by decide)) (fun _ => h33299 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33301 (s : Reads G) : Core.DefEq G.1 G.2 e16885 e16433 false :=
  baseFull (.defeq_pi e1 e1 e16884 e16432 e16879 e16888 1 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e16884 0 (by decide)) (by exact plugCorrect [e4522] rfl e16432 0 (by decide)) (fun _ => h33300 s) ⟨by decide,by decide,.inl rfl⟩)

private theorem h33303 (s : Reads G) : Core.Check G.1 G.2 e16423 e16445 :=
  baseFull (.check_app_open e16422 e16406 e16446 e16433 e16445 e16885 e16445 (h32576 s) (.inl rfl) (h32805 s) (fun _ => h33301 s) trivial (by exact plugCorrect [e16406] rfl e16445 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33304 (s : Reads G) : Core.Red G.1 G.2 e16440 e16426 :=
  baseFull (.red_beta e1 e16388 e4522 e16426 (by exact plugCorrect [e4522] rfl e16388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33305 (s : Reads G) : Core.Red G.1 G.2 e16445 e17089 :=
  baseFull (.red_app e16440 e16426 e14521 (h33304 s) ⟨by decide, by decide⟩)

private theorem h33307 (s : Reads G) : Core.Red G.1 G.2 e17089 e16425 :=
  baseFull (.red_beta e4940 e16425 e14521 e16425 (by exact plugCorrect [e14521] rfl e16425 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33308 (s : Reads G) : Core.Red G.1 G.2 e16445 e16425 :=
  baseFull (.red_trans e16445 e17089 e16425 (h33305 s) (h33307 s) ⟨by decide, by decide⟩)

private theorem h33309 (s : Reads G) : Core.Check G.1 G.2 e16384 e16340 :=
  baseFull (.check_fvar 2 e16340 ⟨by decide, by decide⟩)

private theorem h33310 (s : Reads G) : Core.Check G.1 G.2 e16424 e16342 :=
  baseFull (.check_app e16423 e16384 e16445 e16340 e16342 e16340 e16342 (h33303 s) (.inr (h33308 s)) (h33309 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16384] rfl e16342 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33312 (s : Reads G) : Core.Check G.1 G.2 e16420 e16343 :=
  baseFull (.check_lam e4940 e16419 e16424 e16342 e16342 e9 3 Level.zero (by decide) (by exact plugCorrect [e14521] rfl e16419 0 (by decide)) (h1900 s) (.inl rfl) (h33310 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h33314 (s : Reads G) : Core.Check G.1 G.2 e16418 e16344 :=
  baseFull (.check_lam e16340 e16417 e16420 e16343 e16343 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e16384] rfl e16417 0 (by decide)) (h31678 s) (.inl rfl) (h33312 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h33323 (s : Reads G) : Core.Check G.1 G.2 e16411 e16339 :=
  baseFull (.check_lam e1 e16410 e16418 e16344 e16338 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e16410 0 (by decide)) (h1 s) (.inl rfl) (h33314 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h33337 (s : Reads G) : Core.Check G.1 G.2 e2924 e2879 :=
  baseFull (.check_lam e1 e2923 e16411 e16339 e2878 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2923 0 (by decide)) (h1 s) (.inl rfl) (h33323 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2879
def declValue : Expr := e2924
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pow_pos") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h31682 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h33337 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 321 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HPow") "hPow")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 1104 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "mul_pos")
  | 44 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pow")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 1100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_lt_succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 1105 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "pow_pos") "match_1_1")
  | 322 => (ConLeche.Name.str .anonymous "instHPow")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 313 => (ConLeche.Name.str .anonymous "instNatPowNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 317 => (ConLeche.Name.str .anonymous "instPowNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1106).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1106)) := by decide

end VLean.TermAdmission.StringRealNatPow_pos_f
