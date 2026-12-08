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

namespace VLean.TermAdmission.StringRealBitVecOfNat_proof_1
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
private abbrev e1102 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e1105 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e1106 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e1107 : Expr := (Expr.app e1105 e1106)
private abbrev e2709 : Expr := (Expr.const 318 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2710 : Expr := (Expr.app e2709 e8)
private abbrev e2711 : Expr := (Expr.app e2710 e7)
private abbrev e2712 : Expr := (Expr.app e2711 e5)
private abbrev e127 : Expr := (Expr.bvar 3)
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
private abbrev e333 : Expr := (Expr.app e75 e7)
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
private abbrev e2925 : Expr := (Expr.app e2866 e8)
private abbrev e2926 : Expr := (Expr.app e2925 e7)
private abbrev e2927 : Expr := (Expr.app e75 e2926)
private abbrev e2928 : Expr := (Expr.pi e333 e2927)
private abbrev e2929 : Expr := (Expr.pi e1 e2928)
private abbrev e2930 : Expr := (Expr.pi e1 e2929)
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
private abbrev e7286 : Expr := (Expr.lam e4360 e50)
private abbrev e7287 : Expr := (Expr.lam e1 e7286)
private abbrev e7288 : Expr := (Expr.lam e0 e7287)
private abbrev e7289 : Expr := (Expr.app e7288 e1)
private abbrev e7292 : Expr := (Expr.lam e60 e50)
private abbrev e7293 : Expr := (Expr.lam e1 e7292)
private abbrev e7509 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e7673 : Expr := (Expr.lam e7509 e5)
private abbrev e7651 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e7674 : Expr := (Expr.app e7673 e0)
private abbrev e7652 : Expr := (Expr.app e7651 e0)
private abbrev e1315 : Expr := (Expr.natLit 1)
private abbrev e7684 : Expr := (Expr.app e59 e1315)
private abbrev e7685 : Expr := (Expr.pi e7684 e1)
private abbrev e1316 : Expr := (Expr.app e55 e1315)
private abbrev e1317 : Expr := (Expr.app e72 e1315)
private abbrev e1318 : Expr := (Expr.app e1316 e1317)
private abbrev e7901 : Expr := (Expr.app e7289 e1315)
private abbrev e7902 : Expr := (Expr.app e7901 e1317)
private abbrev e7903 : Expr := (Expr.app e7293 e1315)
private abbrev e7904 : Expr := (Expr.lam e7684 e50)
private abbrev e7905 : Expr := (Expr.app e7904 e1317)
private abbrev e7906 : Expr := (Expr.proj 28 0 e1317)
private abbrev e7907 : Expr := (Expr.app e71 e1315)
private abbrev e7908 : Expr := (Expr.app e68 e1315)
private abbrev e7909 : Expr := (Expr.app e7908 e1315)
private abbrev e2305 : Expr := (Expr.const 1100 [])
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
private abbrev e2945 : Expr := (Expr.natLit 2)
private abbrev e17111 : Expr := (Expr.app e59 e2945)
private abbrev e17112 : Expr := (Expr.pi e17111 e1)
private abbrev e2946 : Expr := (Expr.app e55 e2945)
private abbrev e2947 : Expr := (Expr.app e72 e2945)
private abbrev e2948 : Expr := (Expr.app e2946 e2947)
private abbrev e2949 : Expr := (Expr.app e2866 e2948)
private abbrev e17109 : Expr := (Expr.app e2949 e4352)
private abbrev e17110 : Expr := (Expr.app e75 e17109)
private abbrev e2950 : Expr := (Expr.app e2949 e5)
private abbrev e2951 : Expr := (Expr.app e75 e2950)
private abbrev e2952 : Expr := (Expr.pi e1 e2951)
private abbrev e2953 : Expr := (Expr.const 1107 [])
private abbrev e17115 : Expr := (Expr.app e75 e2948)
private abbrev e2969 : Expr := (Expr.app e2949 e7)
private abbrev e17116 : Expr := (Expr.app e75 e2969)
private abbrev e17117 : Expr := (Expr.pi e17115 e17116)
private abbrev e17118 : Expr := (Expr.pi e1 e17117)
private abbrev e2954 : Expr := (Expr.app e2953 e2948)
private abbrev e17119 : Expr := (Expr.pi e17115 e17110)
private abbrev e17113 : Expr := (Expr.app e2954 e4352)
private abbrev e17120 : Expr := (Expr.app e32 e1318)
private abbrev e17121 : Expr := (Expr.app e75 e17120)
private abbrev e2956 : Expr := (Expr.app e2305 e1318)
private abbrev e17122 : Expr := (Expr.app e4392 e17120)
private abbrev e17123 : Expr := (Expr.app e4392 e2948)
private abbrev e17124 : Expr := (Expr.app e4397 e2948)
private abbrev e17125 : Expr := (Expr.app e4397 e17120)
private abbrev e17126 : Expr := (Expr.app e4406 e17120)
private abbrev e17127 : Expr := (Expr.app e4406 e2948)
private abbrev e17128 : Expr := (Expr.app e7289 e2945)
private abbrev e17129 : Expr := (Expr.app e17128 e2947)
private abbrev e17130 : Expr := (Expr.app e7293 e2945)
private abbrev e17131 : Expr := (Expr.lam e17111 e50)
private abbrev e17132 : Expr := (Expr.app e17131 e2947)
private abbrev e17133 : Expr := (Expr.proj 28 0 e2947)
private abbrev e17134 : Expr := (Expr.app e71 e2945)
private abbrev e17135 : Expr := (Expr.app e68 e2945)
private abbrev e17136 : Expr := (Expr.app e17135 e2945)
private abbrev e17114 : Expr := (Expr.app e17113 e2956)
private abbrev e2955 : Expr := (Expr.app e2954 e5)
private abbrev e2957 : Expr := (Expr.app e2955 e2956)
private abbrev e2958 : Expr := (Expr.lam e1 e2957)

structure Reads (G : Context) : Prop where
  c0 : G.1.constType 1100 0 e78 0
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c71 : G.1.constType 81 1 e1103 0
  c159 : G.1.constType 321 3 e2716 0
  c161 : G.1.constType 322 2 e2738 0
  c165 : G.1.constType 317 1 e2780 0
  c169 : G.1.constType 313 0 e2810 0
  c174 : G.1.constType 1107 0 e2930 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v9 : G.1.constValue 31 e53 0
  v11 : G.1.constValue 32 e71 0
  v71 : G.1.constValue 81 e1104 0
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
  plain71 : G.1.natOpClass 81 = 0
  elim71 : G.1.eliminator 81 = false
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  class6 : G.1.natOpClass 70 = 0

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

private theorem h8559 (s : Reads G) : Core.Red G.1 G.2 e54 e7288 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e53 e49 e7288 rfl s.plain9 s.elim9 s.v9 s.c9 (by lv) ⟨by decide, by decide⟩)

private theorem h8560 (s : Reads G) : Core.Red G.1 G.2 e55 e7289 :=
  baseFull (.red_app e54 e7288 e1 (h8559 s) ⟨by decide, by decide⟩)

private theorem h8566 (s : Reads G) : Core.Red G.1 G.2 e7289 e7293 :=
  baseFull (.red_beta e0 e7287 e1 e7293 (by exact plugCorrect [e1] rfl e7287 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8579 (s : Reads G) : Core.Red G.1 G.2 e72 e71 :=
  baseFull (.red_delta 32 0 0 [] e71 e61 e71 rfl s.plain11 s.elim11 s.v11 s.c11 (by lv) ⟨by decide, by decide⟩)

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

private theorem h9628 (s : Reads G) : Core.Check G.1 G.2 e1315 e1 :=
  baseFull (.check_nat 1 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h9635 (s : Reads G) : Core.Check G.1 G.2 e1316 e7685 :=
  baseFull (.check_app e55 e1315 e4365 e1 e4364 e1 e7685 (h53 s) (.inl rfl) (h9628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1315] rfl e4364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9636 (s : Reads G) : Core.Check G.1 G.2 e1317 e7684 :=
  baseFull (.check_app e72 e1315 e61 e1 e60 e1 e7684 (h63 s) (.inl rfl) (h9628 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1315] rfl e60 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9638 (s : Reads G) : Core.Check G.1 G.2 e1318 e1 :=
  baseFull (.check_app e1316 e1317 e7685 e7684 e1 e7684 e1 (h9635 s) (.inl rfl) (h9636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1317] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h23427 (s : Reads G) : Core.Check G.1 G.2 e2305 e78 :=
  baseFull (.check_const 1100 0 0 [] e78 e78 rfl s.c0 (by lv) ⟨by decide, by decide⟩)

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

private theorem h33417 (s : Reads G) : Core.Check G.1 G.2 e2945 e1 :=
  baseFull (.check_nat 2 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h33424 (s : Reads G) : Core.Check G.1 G.2 e2946 e17112 :=
  baseFull (.check_app e55 e2945 e4365 e1 e4364 e1 e17112 (h53 s) (.inl rfl) (h33417 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2945] rfl e4364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33425 (s : Reads G) : Core.Check G.1 G.2 e2947 e17111 :=
  baseFull (.check_app e72 e2945 e61 e1 e60 e1 e17111 (h63 s) (.inl rfl) (h33417 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2945] rfl e60 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33427 (s : Reads G) : Core.Check G.1 G.2 e2948 e1 :=
  baseFull (.check_app e2946 e2947 e17112 e17111 e1 e17111 e1 (h33424 s) (.inl rfl) (h33425 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2947] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33429 (s : Reads G) : Core.Check G.1 G.2 e2949 e31 :=
  baseFull (.check_app e2866 e2948 e1179 e1 e31 e1 e31 (h31669 s) (.inl rfl) (h33427 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2948] rfl e31 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33430 (s : Reads G) : Core.Check G.1 G.2 e17109 e1 :=
  baseFull (.check_app e2949 e4352 e31 e1 e1 e1 e1 (h33429 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33432 (s : Reads G) : Core.Check G.1 G.2 e17110 e9 :=
  baseFull (.check_app e75 e17109 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h33430 s) (fun h => (h rfl).elim) (by exact plugCorrect [e17109] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33433 (s : Reads G) : Core.Check G.1 G.2 e2952 e9 :=
  baseFull (.check_pi e1 e2951 e17110 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e2951 0 (by decide)) (h1 s) (.inl rfl) (h33432 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h33439 (s : Reads G) : Core.Check G.1 G.2 e2953 e2930 :=
  baseFull (.check_const 1107 0 0 [] e2930 e2930 rfl s.c174 (by lv) ⟨by decide, by decide⟩)

private theorem h33454 (s : Reads G) : Core.Check G.1 G.2 e2954 e17118 :=
  baseFull (.check_app e2953 e2948 e2930 e1 e2929 e1 e17118 (h33439 s) (.inl rfl) (h33427 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2948] rfl e2929 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33460 (s : Reads G) : Core.Check G.1 G.2 e17113 e17119 :=
  baseFull (.check_app e2954 e4352 e17118 e1 e17117 e1 e17119 (h33454 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e17117 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33465 (s : Reads G) : Core.Check G.1 G.2 e2956 e17121 :=
  baseFull (.check_app e2305 e1318 e78 e1 e77 e1 e17121 (h23427 s) (.inl rfl) (h9638 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1318] rfl e77 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33466 (s : Reads G) : Core.Red G.1 G.2 e17121 e17122 :=
  baseFull (.red_app e75 e4392 e17120 (h140 s) ⟨by decide, by decide⟩)

private theorem h33467 (s : Reads G) : Core.Red G.1 G.2 e17115 e17123 :=
  baseFull (.red_app e75 e4392 e2948 (h140 s) ⟨by decide, by decide⟩)

private theorem h33468 (s : Reads G) : Core.Red G.1 G.2 e17123 e17124 :=
  baseFull (.red_app e4392 e4397 e2948 (h151 s) ⟨by decide, by decide⟩)

private theorem h33469 (s : Reads G) : Core.Red G.1 G.2 e17122 e17125 :=
  baseFull (.red_app e4392 e4397 e17120 (h151 s) ⟨by decide, by decide⟩)

private theorem h33470 (s : Reads G) : Core.Red G.1 G.2 e17125 e17126 :=
  baseFull (.red_app e4397 e4406 e17120 (h184 s) ⟨by decide, by decide⟩)

private theorem h33471 (s : Reads G) : Core.Red G.1 G.2 e17124 e17127 :=
  baseFull (.red_app e4397 e4406 e2948 (h184 s) ⟨by decide, by decide⟩)

private theorem h33474 (s : Reads G) : Core.Red G.1 G.2 e17120 e2945 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.twoLiteral NaturalLiteral.oneLiteral NaturalLiteral.oneLiteral 2 0 e31 e1318 e1315 NaturalLiteral.boundedTwo true (fun _ => h10053 s) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h33475 (s : Reads G) : Core.Red G.1 G.2 e2946 e17128 :=
  baseFull (.red_app e55 e7289 e2945 (h8560 s) ⟨by decide, by decide⟩)

private theorem h33476 (s : Reads G) : Core.Red G.1 G.2 e2948 e17129 :=
  baseFull (.red_app e2946 e17128 e2947 (h33475 s) ⟨by decide, by decide⟩)

private theorem h33477 (s : Reads G) : Core.Red G.1 G.2 e17128 e17130 :=
  baseFull (.red_app e7289 e7293 e2945 (h8566 s) ⟨by decide, by decide⟩)

private theorem h33480 (s : Reads G) : Core.Red G.1 G.2 e17130 e17131 :=
  baseFull (.red_beta e1 e7292 e2945 e17131 (by exact plugCorrect [e2945] rfl e7292 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33481 (s : Reads G) : Core.Red G.1 G.2 e17128 e17131 :=
  baseFull (.red_trans e17128 e17130 e17131 (h33477 s) (h33480 s) ⟨by decide, by decide⟩)

private theorem h33482 (s : Reads G) : Core.Red G.1 G.2 e17129 e17132 :=
  baseFull (.red_app e17128 e17131 e2947 (h33481 s) ⟨by decide, by decide⟩)

private theorem h33486 (s : Reads G) : Core.Red G.1 G.2 e17132 e17133 :=
  baseFull (.red_beta e17111 e50 e2947 e17133 (by exact plugCorrect [e2947] rfl e50 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33487 (s : Reads G) : Core.Red G.1 G.2 e17129 e17133 :=
  baseFull (.red_trans e17129 e17132 e17133 (h33482 s) (h33486 s) ⟨by decide, by decide⟩)

private theorem h33488 (s : Reads G) : Core.Red G.1 G.2 e2947 e17134 :=
  baseFull (.red_app e72 e71 e2945 (h8579 s) ⟨by decide, by decide⟩)

private theorem h33492 (s : Reads G) : Core.Red G.1 G.2 e17134 e17136 :=
  baseFull (.red_beta e1 e70 e2945 e17136 (by exact plugCorrect [e2945] rfl e70 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33493 (s : Reads G) : Core.Red G.1 G.2 e2947 e17136 :=
  baseFull (.red_trans e2947 e17134 e17136 (h33488 s) (h33492 s) ⟨by decide, by decide⟩)

private theorem h33497 (s : Reads G) : Core.Red G.1 G.2 e17133 e2945 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e2947 e17136 e2945 (.inr (h33493 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e2945,e2945],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e2945,e2945],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h33500 (s : Reads G) : Core.DefEq G.1 G.2 e17133 e2945 true :=
  baseFull (.defeq_red e17133 e2945 e2945 true true false (h33497 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e2945 [] (Spine.spine_head e2945 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33501 (s : Reads G) : Core.DefEq G.1 G.2 e17129 e2945 true :=
  baseFull (.defeq_red e17129 e17133 e2945 true true true (h33487 s) (fun _ => h33500 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33502 (s : Reads G) : Core.DefEq G.1 G.2 e2948 e2945 true :=
  baseFull (.defeq_red e2948 e17129 e2945 true true true (h33476 s) (fun _ => h33501 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33503 (s : Reads G) : Core.DefEq G.1 G.2 e2945 e2948 true :=
  baseFull (.defeq_symm e2945 e2948 true true (h33502 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33504 (s : Reads G) : Core.DefEq G.1 G.2 e17120 e2948 true :=
  baseFull (.defeq_red e17120 e2945 e2948 true true true (h33474 s) (fun _ => h33503 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33505 (s : Reads G) : Core.DefEq G.1 G.2 e2948 e17120 true :=
  baseFull (.defeq_symm e2948 e17120 true true (h33504 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33510 (s : Reads G) : Core.DefEq G.1 G.2 e17127 e17126 true :=
  baseFull (.defeq_app e4406 e2948 e4406 e17120 true true (fun h => (h rfl).elim) (fun _ => h33505 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e2948]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e17120]) s.elim6 s.plain6) ⟨by decide,by decide,.inr rfl⟩)

private theorem h33511 (s : Reads G) : Core.DefEq G.1 G.2 e17124 e17126 true :=
  baseFull (.defeq_red e17124 e17127 e17126 true true true (h33471 s) (fun _ => h33510 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33512 (s : Reads G) : Core.DefEq G.1 G.2 e17126 e17124 true :=
  baseFull (.defeq_symm e17126 e17124 true true (h33511 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33513 (s : Reads G) : Core.DefEq G.1 G.2 e17125 e17124 true :=
  baseFull (.defeq_red e17125 e17126 e17124 true true true (h33470 s) (fun _ => h33512 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33514 (s : Reads G) : Core.DefEq G.1 G.2 e17122 e17124 true :=
  baseFull (.defeq_red e17122 e17125 e17124 true true true (h33469 s) (fun _ => h33513 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33515 (s : Reads G) : Core.DefEq G.1 G.2 e17124 e17122 true :=
  baseFull (.defeq_symm e17124 e17122 true true (h33514 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33516 (s : Reads G) : Core.DefEq G.1 G.2 e17123 e17122 true :=
  baseFull (.defeq_red e17123 e17124 e17122 true true true (h33468 s) (fun _ => h33515 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33517 (s : Reads G) : Core.DefEq G.1 G.2 e17115 e17122 true :=
  baseFull (.defeq_red e17115 e17123 e17122 true true true (h33467 s) (fun _ => h33516 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33518 (s : Reads G) : Core.DefEq G.1 G.2 e17122 e17115 true :=
  baseFull (.defeq_symm e17122 e17115 true true (h33517 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33519 (s : Reads G) : Core.DefEq G.1 G.2 e17121 e17115 true :=
  baseFull (.defeq_red e17121 e17122 e17115 true true true (h33466 s) (fun _ => h33518 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h33521 (s : Reads G) : Core.Check G.1 G.2 e17114 e17110 :=
  baseFull (.check_app e17113 e2956 e17119 e17115 e17110 e17121 e17110 (h33460 s) (.inl rfl) (h33465 s) (fun _ => h33519 s) (by exact plugCorrect [e2956] rfl e17110 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h33525 (s : Reads G) : Core.Check G.1 G.2 e2958 e2952 :=
  baseFull (.check_lam e1 e2957 e17114 e17110 e2951 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e2957 0 (by decide)) (h1 s) (.inl rfl) (h33521 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e2952
def declValue : Expr := e2958
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "BitVec") "ofNat") "_proof_1"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h33433 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h33525 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 321 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HPow") "hPow")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 1107 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "pow_pos")
  | 1100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_lt_succ")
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
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 377).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 377)) := by decide

end VLean.TermAdmission.StringRealBitVecOfNat_proof_1
