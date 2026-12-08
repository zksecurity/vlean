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

namespace VLean.TermAdmission.StringRealNatPow_pos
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
private abbrev e1103 : Expr := (Expr.pi e119 e119)
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e1180 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e1181 : Expr := (Expr.app e1180 e8)
private abbrev e1182 : Expr := (Expr.app e1181 e5)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e949 : Expr := (Expr.app e127 e7)
private abbrev e1183 : Expr := (Expr.pi e1182 e949)
private abbrev e1184 : Expr := (Expr.pi e1 e1183)
private abbrev e216 : Expr := (Expr.app e8 e7)
private abbrev e1185 : Expr := (Expr.pi e1184 e216)
private abbrev e1186 : Expr := (Expr.pi e1 e1185)
private abbrev e1187 : Expr := (Expr.pi e621 e1186)
private abbrev e958 : Expr := (Expr.const 10 [Level.zero])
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
private abbrev e335 : Expr := (Expr.app e75 e8)
private abbrev e2722 : Expr := (Expr.const 321 [Level.zero,Level.zero,Level.zero])
private abbrev e2723 : Expr := (Expr.app e2722 e1)
private abbrev e2724 : Expr := (Expr.app e2723 e1)
private abbrev e2725 : Expr := (Expr.app e2724 e1)
private abbrev e2771 : Expr := (Expr.const 322 [Level.zero,Level.zero])
private abbrev e2772 : Expr := (Expr.app e2771 e1)
private abbrev e2773 : Expr := (Expr.app e2772 e1)
private abbrev e2807 : Expr := (Expr.const 317 [Level.zero])
private abbrev e2808 : Expr := (Expr.app e2807 e1)
private abbrev e2863 : Expr := (Expr.const 313 [])
private abbrev e2864 : Expr := (Expr.app e2808 e2863)
private abbrev e2865 : Expr := (Expr.app e2773 e2864)
private abbrev e2866 : Expr := (Expr.app e2725 e2865)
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
private abbrev e1102 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e1105 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e1106 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e1107 : Expr := (Expr.app e1105 e1106)
private abbrev e2709 : Expr := (Expr.const 318 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2710 : Expr := (Expr.app e2709 e8)
private abbrev e2711 : Expr := (Expr.app e2710 e7)
private abbrev e2712 : Expr := (Expr.app e2711 e5)
private abbrev e548 : Expr := (Expr.pi e127 e127)
private abbrev e1116 : Expr := (Expr.pi e127 e548)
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
private abbrev e2774 : Expr := (Expr.const 310 [(Level.param 0)])
private abbrev e2775 : Expr := (Expr.app e2774 e5)
private abbrev e2776 : Expr := (Expr.const 314 [(Level.param 0),Level.zero])
private abbrev e2777 : Expr := (Expr.app e2776 e7)
private abbrev e2778 : Expr := (Expr.app e2777 e1)
private abbrev e2779 : Expr := (Expr.pi e2775 e2778)
private abbrev e2780 : Expr := (Expr.pi e2 e2779)
private abbrev e2809 : Expr := (Expr.const 310 [Level.zero])
private abbrev e2810 : Expr := (Expr.app e2809 e1)
private abbrev e1104 : Expr := (Expr.lam e119 e5)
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
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e4971 : Expr := (Expr.fvar 2 e4940)
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7673 : Expr := (Expr.lam e7509 e5)
private abbrev e7651 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e7674 : Expr := (Expr.app e7673 e0)
private abbrev e7652 : Expr := (Expr.app e7651 e0)
private abbrev e8292 : Expr := (Expr.app e958 e8)
private abbrev e8293 : Expr := (Expr.app e8292 e5)
private abbrev e8294 : Expr := (Expr.pi e8293 e949)
private abbrev e8295 : Expr := (Expr.pi e1 e8294)
private abbrev e8296 : Expr := (Expr.pi e8295 e216)
private abbrev e8297 : Expr := (Expr.pi e1 e8296)
private abbrev e8298 : Expr := (Expr.pi e28 e8297)
private abbrev e1338 : Expr := (Expr.const 14 [Level.zero])
private abbrev e16345 : Expr := (Expr.const 318 [Level.zero,Level.zero,Level.zero])
private abbrev e16346 : Expr := (Expr.app e16345 e8)
private abbrev e16347 : Expr := (Expr.app e16346 e7)
private abbrev e16348 : Expr := (Expr.app e16347 e5)
private abbrev e16349 : Expr := (Expr.pi e16348 e1116)
private abbrev e16350 : Expr := (Expr.pi e7652 e16349)
private abbrev e16351 : Expr := (Expr.pi e0 e16350)
private abbrev e16352 : Expr := (Expr.pi e0 e16351)
private abbrev e16353 : Expr := (Expr.app e16345 e1)
private abbrev e16354 : Expr := (Expr.app e16353 e7)
private abbrev e16355 : Expr := (Expr.app e16354 e5)
private abbrev e7664 : Expr := (Expr.pi e1 e548)
private abbrev e16356 : Expr := (Expr.pi e16355 e7664)
private abbrev e16357 : Expr := (Expr.pi e7652 e16356)
private abbrev e16358 : Expr := (Expr.pi e0 e16357)
private abbrev e16359 : Expr := (Expr.app e16353 e1)
private abbrev e16360 : Expr := (Expr.app e16359 e5)
private abbrev e2790 : Expr := (Expr.pi e1 e127)
private abbrev e7670 : Expr := (Expr.pi e1 e2790)
private abbrev e16361 : Expr := (Expr.pi e16360 e7670)
private abbrev e16362 : Expr := (Expr.pi e7652 e16361)
private abbrev e16363 : Expr := (Expr.app e16359 e1)
private abbrev e31 : Expr := (Expr.pi e1 e1)
private abbrev e1179 : Expr := (Expr.pi e1 e31)
private abbrev e16364 : Expr := (Expr.pi e16363 e1179)
private abbrev e16365 : Expr := (Expr.const 314 [Level.zero,Level.zero])
private abbrev e16366 : Expr := (Expr.app e16365 e7)
private abbrev e16367 : Expr := (Expr.app e16366 e5)
private abbrev e16368 : Expr := (Expr.app e16347 e8)
private abbrev e16369 : Expr := (Expr.pi e16367 e16368)
private abbrev e16370 : Expr := (Expr.pi e0 e16369)
private abbrev e16371 : Expr := (Expr.pi e0 e16370)
private abbrev e16372 : Expr := (Expr.app e16365 e1)
private abbrev e16373 : Expr := (Expr.app e16372 e5)
private abbrev e16374 : Expr := (Expr.app e16354 e1)
private abbrev e16375 : Expr := (Expr.pi e16373 e16374)
private abbrev e16376 : Expr := (Expr.pi e0 e16375)
private abbrev e16377 : Expr := (Expr.app e16372 e1)
private abbrev e16378 : Expr := (Expr.pi e16377 e16363)
private abbrev e16379 : Expr := (Expr.app e2809 e5)
private abbrev e16380 : Expr := (Expr.app e16366 e1)
private abbrev e16381 : Expr := (Expr.pi e16379 e16380)
private abbrev e16382 : Expr := (Expr.pi e0 e16381)
private abbrev e16383 : Expr := (Expr.pi e2810 e16377)
private abbrev e16328 : Expr := (Expr.app e2866 e4352)
private abbrev e16341 : Expr := (Expr.app e16328 e4522)
private abbrev e16342 : Expr := (Expr.app e75 e16341)
private abbrev e16343 : Expr := (Expr.pi e4940 e16342)
private abbrev e16329 : Expr := (Expr.app e16328 e7)
private abbrev e16330 : Expr := (Expr.app e75 e16329)
private abbrev e16331 : Expr := (Expr.pi e4940 e16330)
private abbrev e16332 : Expr := (Expr.lam e1 e16331)
private abbrev e16850 : Expr := (Expr.app e16332 e4522)
private abbrev e17090 : Expr := (Expr.pi e1 e16331)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e2925 : Expr := (Expr.app e2866 e8)
private abbrev e2926 : Expr := (Expr.app e2925 e7)
private abbrev e2927 : Expr := (Expr.app e75 e2926)
private abbrev e2928 : Expr := (Expr.pi e333 e2927)
private abbrev e2929 : Expr := (Expr.pi e1 e2928)
private abbrev e2930 : Expr := (Expr.pi e1 e2929)
private abbrev e16333 : Expr := (Expr.app e958 e16332)
private abbrev e16334 : Expr := (Expr.app e16333 e5)
private abbrev e16830 : Expr := (Expr.app e16332 e7)
private abbrev e17103 : Expr := (Expr.pi e16334 e16830)
private abbrev e17104 : Expr := (Expr.pi e1 e17103)
private abbrev e17105 : Expr := (Expr.pi e17104 e16830)
private abbrev e17106 : Expr := (Expr.pi e1 e17105)
private abbrev e17091 : Expr := (Expr.app e1338 e16332)
private abbrev e17107 : Expr := (Expr.pi e17104 e16850)
private abbrev e17098 : Expr := (Expr.app e17091 e4522)
private abbrev e2938 : Expr := (Expr.const 1106 [])
private abbrev e16335 : Expr := (Expr.app e16328 e8)
private abbrev e16336 : Expr := (Expr.app e75 e16335)
private abbrev e16337 : Expr := (Expr.pi e4940 e16336)
private abbrev e16338 : Expr := (Expr.pi e16334 e16337)
private abbrev e16339 : Expr := (Expr.pi e1 e16338)
private abbrev e17093 : Expr := (Expr.app e2938 e4352)
private abbrev e16340 : Expr := (Expr.app e16333 e4522)
private abbrev e17108 : Expr := (Expr.pi e16340 e16850)
private abbrev e16344 : Expr := (Expr.pi e16340 e16343)
private abbrev e16384 : Expr := (Expr.fvar 2 e16340)
private abbrev e17099 : Expr := (Expr.app e17098 e17093)
private abbrev e17102 : Expr := (Expr.app e17099 e4971)
private abbrev e17100 : Expr := (Expr.app e17099 e5)
private abbrev e17101 : Expr := (Expr.lam e4940 e17100)
private abbrev e17092 : Expr := (Expr.app e17091 e7)
private abbrev e17094 : Expr := (Expr.app e17092 e17093)
private abbrev e17095 : Expr := (Expr.app e17094 e5)
private abbrev e17096 : Expr := (Expr.lam e4940 e17095)
private abbrev e17097 : Expr := (Expr.lam e1 e17096)
private abbrev e336 : Expr := (Expr.app e75 e127)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e2931 : Expr := (Expr.app e2866 e132)
private abbrev e2932 : Expr := (Expr.app e2931 e7)
private abbrev e2933 : Expr := (Expr.app e75 e2932)
private abbrev e2934 : Expr := (Expr.pi e336 e2933)
private abbrev e2935 : Expr := (Expr.lam e1 e2934)
private abbrev e2936 : Expr := (Expr.app e1338 e2935)
private abbrev e2937 : Expr := (Expr.app e2936 e7)
private abbrev e2939 : Expr := (Expr.app e2938 e8)
private abbrev e2940 : Expr := (Expr.app e2937 e2939)
private abbrev e2941 : Expr := (Expr.app e2940 e5)
private abbrev e2942 : Expr := (Expr.lam e333 e2941)
private abbrev e2943 : Expr := (Expr.lam e1 e2942)
private abbrev e2944 : Expr := (Expr.lam e1 e2943)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c71 : G.1.constType 81 1 e1103 0
  c80 : G.1.constType 14 1 e1187 0
  c158 : G.1.constType 1106 0 e2879 0
  c159 : G.1.constType 321 3 e2716 0
  c161 : G.1.constType 322 2 e2738 0
  c165 : G.1.constType 317 1 e2780 0
  c169 : G.1.constType 313 0 e2810 0
  v71 : G.1.constValue 81 e1104 0
  plain71 : G.1.natOpClass 81 = 0
  elim71 : G.1.eliminator 81 = false
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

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

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1953 (s : Reads G) : Core.Check G.1 G.2 e4971 e4940 :=
  baseFull (.check_fvar 2 e4940 ⟨by decide, by decide⟩)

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

private theorem h11071 (s : Reads G) : Core.Check G.1 G.2 e1338 e8298 :=
  baseFull (.check_const 14 1 0 [Level.zero] e1187 e8298 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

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

private theorem h32738 (s : Reads G) : Core.Red G.1 G.2 e16850 e16343 :=
  baseFull (.red_beta e1 e16331 e4522 e16343 (by exact plugCorrect [e4522] rfl e16331 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33345 (s : Reads G) : Core.Check G.1 G.2 e17090 e9 :=
  baseFull (.check_pi e1 e16331 e16343 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e16331 0 (by decide)) (h1 s) (.inl rfl) (h31674 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h33346 (s : Reads G) : Core.Check G.1 G.2 e2930 e9 :=
  baseFull (.check_pi e1 e2929 e17090 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2929 0 (by decide)) (h1 s) (.inl rfl) (h33345 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h33381 (s : Reads G) : Core.Check G.1 G.2 e17091 e17106 :=
  baseFull (.check_app e1338 e16332 e8298 e28 e8297 e28 e17106 (h11071 s) (.inl rfl) (h31675 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16332] rfl e8297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33384 (s : Reads G) : Core.Check G.1 G.2 e17098 e17107 :=
  baseFull (.check_app e17091 e4522 e17106 e1 e17105 e1 e17107 (h33381 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e17105 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33386 (s : Reads G) : Core.Check G.1 G.2 e2938 e2879 :=
  baseFull (.check_const 1106 0 0 [] e2879 e2879 rfl s.c158 (by lv) ⟨by decide, by decide⟩)

private theorem h33387 (s : Reads G) : Core.Check G.1 G.2 e17093 e16339 :=
  baseFull (.check_app e2938 e4352 e2879 e1 e2878 e1 e16339 (h33386 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e2878 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33392 (s : Reads G) : Core.DefEq G.1 G.2 e16850 e16343 true :=
  baseFull (.defeq_red e16850 e16343 e16343 true true false (h32738 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e16343 [] (Spine.spine_head e16343 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33393 (s : Reads G) : Core.DefEq G.1 G.2 e16343 e16850 true :=
  baseFull (.defeq_symm e16343 e16850 true true (h33392 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33394 (s : Reads G) : Core.DefEq G.1 G.2 e16344 e17108 true :=
  baseFull (.defeq_pi e16340 e16340 e16343 e16850 e16343 e16850 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e16384] rfl e16343 0 (by decide)) (by exact plugCorrect [e16384] rfl e16850 0 (by decide)) (fun _ => h33393 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h33395 (s : Reads G) : Core.DefEq G.1 G.2 e16339 e17104 true :=
  baseFull (.defeq_pi e1 e1 e16338 e17103 e16344 e17108 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e16338 0 (by decide)) (by exact plugCorrect [e4522] rfl e17103 0 (by decide)) (fun _ => h33394 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h33397 (s : Reads G) : Core.Check G.1 G.2 e17099 e16850 :=
  baseFull (.check_app e17098 e17093 e17107 e17104 e16850 e16339 e16850 (h33384 s) (.inl rfl) (h33387 s) (fun _ => h33395 s) (by exact plugCorrect [e17093] rfl e16850 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33398 (s : Reads G) : Core.Check G.1 G.2 e17102 e16342 :=
  baseFull (.check_app e17099 e4971 e16850 e4940 e16342 e4940 e16342 (h33397 s) (.inr (h32738 s)) (h1953 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4971] rfl e16342 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33400 (s : Reads G) : Core.Check G.1 G.2 e17101 e16343 :=
  baseFull (.check_lam e4940 e17100 e17102 e16342 e16342 e9 2 Level.zero (by decide) (by exact plugCorrect [e4971] rfl e17100 0 (by decide)) (h1900 s) (.inl rfl) (h33398 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h33405 (s : Reads G) : Core.Check G.1 G.2 e17097 e17090 :=
  baseFull (.check_lam e1 e17096 e17101 e16343 e16331 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e17096 0 (by decide)) (h1 s) (.inl rfl) (h33400 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h33412 (s : Reads G) : Core.Check G.1 G.2 e2944 e2930 :=
  baseFull (.check_lam e1 e2943 e17097 e17090 e2929 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2943 0 (by decide)) (h1 s) (.inl rfl) (h33405 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2930
def declValue : Expr := e2944
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pow_pos"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h33346 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h33412 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 321 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HPow") "hPow")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 1106 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pow_pos") "_f")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 322 => (ConLeche.Name.str .anonymous "instHPow")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 313 => (ConLeche.Name.str .anonymous "instNatPowNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 317 => (ConLeche.Name.str .anonymous "instPowNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1107).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1107)) := by decide

end VLean.TermAdmission.StringRealNatPow_pos
