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

namespace VLean.TermAdmission.StringRealNatLt_or_ge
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
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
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
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e1348 : Expr := (Expr.app e668 e5)
private abbrev e1349 : Expr := (Expr.app e467 e1348)
private abbrev e661 : Expr := (Expr.const 1117 [Level.zero])
private abbrev e662 : Expr := (Expr.app e661 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e663 : Expr := (Expr.app e662 e96)
private abbrev e671 : Expr := (Expr.app e663 e8)
private abbrev e1350 : Expr := (Expr.app e671 e5)
private abbrev e1351 : Expr := (Expr.app e1349 e1350)
private abbrev e1352 : Expr := (Expr.lam e1 e1351)
private abbrev e1353 : Expr := (Expr.app e958 e1352)
private abbrev e1354 : Expr := (Expr.app e1353 e5)
private abbrev e669 : Expr := (Expr.app e668 e7)
private abbrev e670 : Expr := (Expr.app e467 e669)
private abbrev e672 : Expr := (Expr.app e671 e7)
private abbrev e673 : Expr := (Expr.app e670 e672)
private abbrev e1355 : Expr := (Expr.pi e1354 e673)
private abbrev e1356 : Expr := (Expr.pi e1 e1355)
private abbrev e1357 : Expr := (Expr.pi e1 e1356)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e6180 : Expr := (Expr.app e5229 e4522)
private abbrev e6181 : Expr := (Expr.app e467 e6180)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e6152 : Expr := (Expr.app e663 e4352)
private abbrev e6182 : Expr := (Expr.app e6152 e4522)
private abbrev e6183 : Expr := (Expr.app e6181 e6182)
private abbrev e8292 : Expr := (Expr.app e958 e8)
private abbrev e8293 : Expr := (Expr.app e8292 e5)
private abbrev e8294 : Expr := (Expr.pi e8293 e949)
private abbrev e8295 : Expr := (Expr.pi e1 e8294)
private abbrev e8296 : Expr := (Expr.pi e8295 e216)
private abbrev e8297 : Expr := (Expr.pi e1 e8296)
private abbrev e8298 : Expr := (Expr.pi e28 e8297)
private abbrev e1338 : Expr := (Expr.const 14 [Level.zero])
private abbrev e6150 : Expr := (Expr.app e5229 e5)
private abbrev e6151 : Expr := (Expr.app e467 e6150)
private abbrev e6153 : Expr := (Expr.app e6152 e5)
private abbrev e6154 : Expr := (Expr.app e6151 e6153)
private abbrev e8305 : Expr := (Expr.lam e1 e6154)
private abbrev e8508 : Expr := (Expr.app e8305 e4522)
private abbrev e8662 : Expr := (Expr.pi e1 e6154)
private abbrev e658 : Expr := (Expr.app e41 e7)
private abbrev e659 : Expr := (Expr.app e658 e5)
private abbrev e660 : Expr := (Expr.app e467 e659)
private abbrev e664 : Expr := (Expr.app e663 e7)
private abbrev e665 : Expr := (Expr.app e664 e5)
private abbrev e666 : Expr := (Expr.app e660 e665)
private abbrev e1456 : Expr := (Expr.pi e1 e666)
private abbrev e1457 : Expr := (Expr.pi e1 e1456)
private abbrev e8306 : Expr := (Expr.app e958 e8305)
private abbrev e8307 : Expr := (Expr.app e8306 e5)
private abbrev e8488 : Expr := (Expr.app e8305 e7)
private abbrev e8670 : Expr := (Expr.pi e8307 e8488)
private abbrev e8671 : Expr := (Expr.pi e1 e8670)
private abbrev e8672 : Expr := (Expr.pi e8671 e8488)
private abbrev e8673 : Expr := (Expr.pi e1 e8672)
private abbrev e8663 : Expr := (Expr.app e1338 e8305)
private abbrev e8674 : Expr := (Expr.pi e8671 e8508)
private abbrev e8668 : Expr := (Expr.app e8663 e4522)
private abbrev e1460 : Expr := (Expr.const 1130 [])
private abbrev e6156 : Expr := (Expr.app e5229 e7)
private abbrev e6157 : Expr := (Expr.app e467 e6156)
private abbrev e6158 : Expr := (Expr.app e6152 e7)
private abbrev e6159 : Expr := (Expr.app e6157 e6158)
private abbrev e8308 : Expr := (Expr.pi e8307 e6159)
private abbrev e8309 : Expr := (Expr.pi e1 e8308)
private abbrev e8665 : Expr := (Expr.app e1460 e4352)
private abbrev e8310 : Expr := (Expr.app e8306 e4522)
private abbrev e8675 : Expr := (Expr.pi e8310 e8508)
private abbrev e8311 : Expr := (Expr.pi e8310 e6183)
private abbrev e8312 : Expr := (Expr.fvar 2 e8310)
private abbrev e8669 : Expr := (Expr.app e8668 e8665)
private abbrev e8676 : Expr := (Expr.app e8305 e5)
private abbrev e8677 : Expr := (Expr.pi e1 e8676)
private abbrev e8664 : Expr := (Expr.app e8663 e5)
private abbrev e8666 : Expr := (Expr.app e8664 e8665)
private abbrev e8667 : Expr := (Expr.lam e1 e8666)
private abbrev e8678 : Expr := (Expr.app e1352 e5)
private abbrev e8679 : Expr := (Expr.pi e1 e8678)
private abbrev e8680 : Expr := (Expr.pi e1 e8679)
private abbrev e1458 : Expr := (Expr.app e1338 e1352)
private abbrev e1459 : Expr := (Expr.app e1458 e5)
private abbrev e1461 : Expr := (Expr.app e1460 e7)
private abbrev e1462 : Expr := (Expr.app e1459 e1461)
private abbrev e1463 : Expr := (Expr.lam e1 e1462)
private abbrev e1464 : Expr := (Expr.lam e1 e1463)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c16 : G.1.constType 75 0 e89 0
  c39 : G.1.constType 337 0 e466 0
  c48 : G.1.constType 1117 1 e82 0
  c80 : G.1.constType 14 1 e1187 0
  c87 : G.1.constType 1130 0 e1357 0
  plain39 : G.1.natOpClass 337 = 0
  elim39 : G.1.eliminator 337 = false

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

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h656 (s : Reads G) : Core.Check G.1 G.2 e96 e89 :=
  baseFull (.check_const 75 0 0 [] e89 e89 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h2722 (s : Reads G) : Core.Check G.1 G.2 e5229 e28 :=
  baseFull (.check_app e41 e4352 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h5340 (s : Reads G) : Core.Check G.1 G.2 e6180 e9 :=
  baseFull (.check_app e5229 e4522 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5342 (s : Reads G) : Core.Check G.1 G.2 e6181 e123 :=
  baseFull (.check_app e467 e6180 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5343 (s : Reads G) : Core.Check G.1 G.2 e661 e4542 :=
  baseFull (.check_const 1117 1 0 [Level.zero] e82 e4542 rfl s.c48 (by lv) ⟨by decide, by decide⟩)

private theorem h5344 (s : Reads G) : Core.Check G.1 G.2 e662 e4543 :=
  baseFull (.check_app e661 e1 e4542 e0 e4541 e0 e4543 (h5343 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4541 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5345 (s : Reads G) : Core.Check G.1 G.2 e663 e29 :=
  baseFull (.check_app e662 e96 e4543 e89 e29 e89 e29 (h5344 s) (.inl rfl) (h656 s) (fun h => (h rfl).elim) (by exact plugCorrect [e96] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5346 (s : Reads G) : Core.Check G.1 G.2 e6152 e28 :=
  baseFull (.check_app e663 e4352 e29 e1 e28 e1 e28 (h5345 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5347 (s : Reads G) : Core.Check G.1 G.2 e6182 e9 :=
  baseFull (.check_app e6152 e4522 e28 e1 e9 e1 e9 (h5346 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5349 (s : Reads G) : Core.Check G.1 G.2 e6183 e9 :=
  baseFull (.check_app e6181 e6182 e123 e9 e9 e9 e9 (h5342 s) (.inl rfl) (h5347 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6182] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11071 (s : Reads G) : Core.Check G.1 G.2 e1338 e8298 :=
  baseFull (.check_const 14 1 0 [Level.zero] e1187 e8298 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h11122 (s : Reads G) : Core.Check G.1 G.2 e8305 e28 :=
  baseFull (.check_lam e1 e6154 e6183 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6154 0 (by decide)) (h1 s) (.inl rfl) (h5349 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11601 (s : Reads G) : Core.Red G.1 G.2 e8508 e6183 :=
  baseFull (.red_beta e1 e6154 e4522 e6183 (by exact plugCorrect [e4522] rfl e6154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11605 (s : Reads G) : Core.DefEq G.1 G.2 e8508 e6183 true :=
  baseFull (.defeq_red e8508 e6183 e6183 true true false (h11601 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 337 [] [e6180,e6182]) s.elim39 s.plain39) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12106 (s : Reads G) : Core.Check G.1 G.2 e8662 e9 :=
  baseFull (.check_pi e1 e6154 e6183 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6154 0 (by decide)) (h1 s) (.inl rfl) (h5349 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12107 (s : Reads G) : Core.Check G.1 G.2 e1457 e9 :=
  baseFull (.check_pi e1 e1456 e8662 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e1456 0 (by decide)) (h1 s) (.inl rfl) (h12106 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12130 (s : Reads G) : Core.Check G.1 G.2 e8663 e8673 :=
  baseFull (.check_app e1338 e8305 e8298 e28 e8297 e28 e8673 (h11071 s) (.inl rfl) (h11122 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8305] rfl e8297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12133 (s : Reads G) : Core.Check G.1 G.2 e8668 e8674 :=
  baseFull (.check_app e8663 e4522 e8673 e1 e8672 e1 e8674 (h12130 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e8672 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12135 (s : Reads G) : Core.Check G.1 G.2 e1460 e1357 :=
  baseFull (.check_const 1130 0 0 [] e1357 e1357 rfl s.c87 (by lv) ⟨by decide, by decide⟩)

private theorem h12136 (s : Reads G) : Core.Check G.1 G.2 e8665 e8309 :=
  baseFull (.check_app e1460 e4352 e1357 e1 e1356 e1 e8309 (h12135 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12139 (s : Reads G) : Core.DefEq G.1 G.2 e6183 e8508 true :=
  baseFull (.defeq_symm e6183 e8508 true true (h11605 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12140 (s : Reads G) : Core.DefEq G.1 G.2 e8311 e8675 true :=
  baseFull (.defeq_pi e8310 e8310 e6183 e8508 e6183 e8508 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e8312] rfl e6183 0 (by decide)) (by exact plugCorrect [e8312] rfl e8508 0 (by decide)) (fun _ => h12139 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12141 (s : Reads G) : Core.DefEq G.1 G.2 e8309 e8671 true :=
  baseFull (.defeq_pi e1 e1 e8308 e8670 e8311 e8675 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e8308 0 (by decide)) (by exact plugCorrect [e4522] rfl e8670 0 (by decide)) (fun _ => h12140 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12143 (s : Reads G) : Core.Check G.1 G.2 e8669 e8508 :=
  baseFull (.check_app e8668 e8665 e8674 e8671 e8508 e8309 e8508 (h12133 s) (.inl rfl) (h12136 s) (fun _ => h12141 s) (by exact plugCorrect [e8665] rfl e8508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12146 (s : Reads G) : Core.Check G.1 G.2 e8667 e8677 :=
  baseFull (.check_lam e1 e8666 e8669 e8508 e8676 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8666 0 (by decide)) (h1 s) (.inl rfl) (h12143 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12149 (s : Reads G) : Core.Check G.1 G.2 e1464 e8680 :=
  baseFull (.check_lam e1 e1463 e8667 e8677 e8679 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1463 0 (by decide)) (h1 s) (.inl rfl) (h12146 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12154 (s : Reads G) : Core.DefEq G.1 G.2 e8677 e8662 true :=
  baseFull (.defeq_pi e1 e1 e8676 e6154 e8508 e6183 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e8676 0 (by decide)) (by exact plugCorrect [e4522] rfl e6154 0 (by decide)) (fun _ => h11605 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h12155 (s : Reads G) : Core.DefEq G.1 G.2 e8680 e1457 true :=
  baseFull (.defeq_pi e1 e1 e8679 e1456 e8677 e8662 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e8679 0 (by decide)) (by exact plugCorrect [e4352] rfl e1456 0 (by decide)) (fun _ => h12154 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1457
def declValue : Expr := e1464
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_or_ge"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h12107 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h12149 s,.inr (relax (h12155 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 1117 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "GE") "ge")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 1130 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_or_ge") "_f")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1131).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1131)) := by decide

end VLean.TermAdmission.StringRealNatLt_or_ge
