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

namespace VLean.TermAdmission.StringRealNatLe_succ_of_le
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
private abbrev e31 : Expr := (Expr.pi e1 e1)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e721 : Expr := (Expr.app e30 e7)
private abbrev e722 : Expr := (Expr.app e721 e5)
private abbrev e723 : Expr := (Expr.app e30 e8)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e724 : Expr := (Expr.app e723 e33)
private abbrev e725 : Expr := (Expr.pi e722 e724)
private abbrev e726 : Expr := (Expr.pi e1 e725)
private abbrev e727 : Expr := (Expr.pi e1 e726)
private abbrev e83 : Expr := (Expr.proj 71 0 e5)
private abbrev e84 : Expr := (Expr.lam e80 e83)
private abbrev e85 : Expr := (Expr.lam e2 e84)
private abbrev e93 : Expr := (Expr.const 72 [Level.zero])
private abbrev e94 : Expr := (Expr.app e93 e1)
private abbrev e95 : Expr := (Expr.app e94 e30)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5256 : Expr := (Expr.app e97 e4352)
private abbrev e5281 : Expr := (Expr.app e5256 e4522)
private abbrev e5320 : Expr := (Expr.app e4385 e4352)
private abbrev e5321 : Expr := (Expr.app e5320 e4522)
private abbrev e5327 : Expr := (Expr.app e4401 e4352)
private abbrev e5328 : Expr := (Expr.app e5327 e4522)
private abbrev e5329 : Expr := (Expr.app e30 e4352)
private abbrev e5330 : Expr := (Expr.app e5329 e4522)
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e6342 : Expr := (Expr.app e5256 e6099)
private abbrev e6343 : Expr := (Expr.pi e5281 e6342)
private abbrev e6344 : Expr := (Expr.fvar 2 e5281)
private abbrev e5257 : Expr := (Expr.app e5256 e5)
private abbrev e6339 : Expr := (Expr.app e5256 e33)
private abbrev e6340 : Expr := (Expr.pi e5257 e6339)
private abbrev e6341 : Expr := (Expr.pi e1 e6340)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e717 : Expr := (Expr.app e252 e33)
private abbrev e718 : Expr := (Expr.pi e99 e717)
private abbrev e719 : Expr := (Expr.pi e1 e718)
private abbrev e720 : Expr := (Expr.pi e1 e719)
private abbrev e728 : Expr := (Expr.const 67 [])
private abbrev e6354 : Expr := (Expr.app e5329 e5)
private abbrev e6355 : Expr := (Expr.app e5329 e33)
private abbrev e6356 : Expr := (Expr.pi e6354 e6355)
private abbrev e6357 : Expr := (Expr.pi e1 e6356)
private abbrev e6345 : Expr := (Expr.app e728 e4352)
private abbrev e6358 : Expr := (Expr.app e5329 e6099)
private abbrev e6359 : Expr := (Expr.pi e5330 e6358)
private abbrev e6350 : Expr := (Expr.app e6345 e4522)
private abbrev e6353 : Expr := (Expr.app e6350 e6344)
private abbrev e6360 : Expr := (Expr.pi e5281 e6358)
private abbrev e6351 : Expr := (Expr.app e6350 e5)
private abbrev e6352 : Expr := (Expr.lam e5281 e6351)
private abbrev e6361 : Expr := (Expr.pi e5257 e6355)
private abbrev e6362 : Expr := (Expr.pi e1 e6361)
private abbrev e6346 : Expr := (Expr.app e6345 e7)
private abbrev e6347 : Expr := (Expr.app e6346 e5)
private abbrev e6348 : Expr := (Expr.lam e5257 e6347)
private abbrev e6349 : Expr := (Expr.lam e1 e6348)
private abbrev e6363 : Expr := (Expr.pi e99 e724)
private abbrev e6364 : Expr := (Expr.pi e1 e6363)
private abbrev e6365 : Expr := (Expr.pi e1 e6364)
private abbrev e729 : Expr := (Expr.app e728 e8)
private abbrev e730 : Expr := (Expr.app e729 e7)
private abbrev e731 : Expr := (Expr.app e730 e5)
private abbrev e732 : Expr := (Expr.lam e99 e731)
private abbrev e733 : Expr := (Expr.lam e1 e732)
private abbrev e734 : Expr := (Expr.lam e1 e733)
private abbrev e6366 : Expr := (Expr.app e5320 e6099)
private abbrev e6367 : Expr := (Expr.app e5327 e6099)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c8 : G.1.constType 2 0 e31 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c57 : G.1.constType 67 0 e727 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  plain7 : G.1.natOpClass 65 = 0
  elim7 : G.1.eliminator 65 = false
  plain14 : G.1.natOpClass 74 = 0
  elim14 : G.1.eliminator 74 = false
  plain16 : G.1.natOpClass 75 = 0
  elim16 : G.1.eliminator 75 = false
  le : NatWitnessLE.Slots G

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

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

private theorem h2865 (s : Reads G) : Core.Check G.1 G.2 e5256 e28 :=
  baseFull (.check_app e97 e4352 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2867 (s : Reads G) : Core.Check G.1 G.2 e5281 e9 :=
  baseFull (.check_app e5256 e4522 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2921 (s : Reads G) : Core.Red G.1 G.2 e5256 e5320 :=
  baseFull (.red_app e97 e4385 e4352 (h131 s) ⟨by decide, by decide⟩)

private theorem h2922 (s : Reads G) : Core.Red G.1 G.2 e5281 e5321 :=
  baseFull (.red_app e5256 e5320 e4522 (h2921 s) ⟨by decide, by decide⟩)

private theorem h2934 (s : Reads G) : Core.Red G.1 G.2 e5320 e5327 :=
  baseFull (.red_app e4385 e4401 e4352 (h163 s) ⟨by decide, by decide⟩)

private theorem h2935 (s : Reads G) : Core.Red G.1 G.2 e5321 e5328 :=
  baseFull (.red_app e5320 e5327 e4522 (h2934 s) ⟨by decide, by decide⟩)

private theorem h2936 (s : Reads G) : Core.Red G.1 G.2 e5327 e5329 :=
  baseFull (.red_app e4401 e30 e4352 (h173 s) ⟨by decide, by decide⟩)

private theorem h2937 (s : Reads G) : Core.Red G.1 G.2 e5328 e5330 :=
  baseFull (.red_app e5327 e5329 e4522 (h2936 s) ⟨by decide, by decide⟩)

private theorem h3070 (s : Reads G) : Core.DefEq G.1 G.2 e5328 e5330 true :=
  baseFull (.defeq_red e5328 e5330 e5330 true true false (h2937 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4352,e4522]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3071 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e5330 true :=
  baseFull (.defeq_red e5321 e5328 e5330 true true true (h2935 s) (fun _ => h3070 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3072 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e5330 true :=
  baseFull (.defeq_red e5281 e5321 e5330 true true true (h2922 s) (fun _ => h3071 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5850 (s : Reads G) : Core.Check G.1 G.2 e6342 e9 :=
  baseFull (.check_app e5256 e6099 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5851 (s : Reads G) : Core.Check G.1 G.2 e6343 e9 :=
  baseFull (.check_pi e5281 e6342 e6342 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6344] rfl e6342 0 (by decide)) (h2867 s) (.inl rfl) (h5850 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5852 (s : Reads G) : Core.Check G.1 G.2 e6341 e9 :=
  baseFull (.check_pi e1 e6340 e6343 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6340 0 (by decide)) (h1 s) (.inl rfl) (h5851 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5853 (s : Reads G) : Core.Check G.1 G.2 e720 e9 :=
  baseFull (.check_pi e1 e719 e6341 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e719 0 (by decide)) (h1 s) (.inl rfl) (h5852 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5871 (s : Reads G) : Core.Check G.1 G.2 e728 e727 :=
  baseFull (.check_const 67 0 0 [] e727 e727 rfl s.c57 (by lv) ⟨by decide, by decide⟩)

private theorem h5879 (s : Reads G) : Core.Check G.1 G.2 e6345 e6357 :=
  baseFull (.check_app e728 e4352 e727 e1 e726 e1 e6357 (h5871 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e726 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5885 (s : Reads G) : Core.Check G.1 G.2 e6350 e6359 :=
  baseFull (.check_app e6345 e4522 e6357 e1 e6356 e1 e6359 (h5879 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6356 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5886 (s : Reads G) : Core.Check G.1 G.2 e6344 e5281 :=
  baseFull (.check_fvar 2 e5281 ⟨by decide, by decide⟩)

private theorem h5888 (s : Reads G) : Core.Check G.1 G.2 e6353 e6358 :=
  baseFull (.check_app e6350 e6344 e6359 e5330 e6358 e5281 e6358 (h5885 s) (.inl rfl) (h5886 s) (fun _ => h3072 s) (by exact plugCorrect [e6344] rfl e6358 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5890 (s : Reads G) : Core.Check G.1 G.2 e6352 e6360 :=
  baseFull (.check_lam e5281 e6351 e6353 e6358 e6358 e9 2 Level.zero (by decide) (by exact plugCorrect [e6344] rfl e6351 0 (by decide)) (h2867 s) (.inl rfl) (h5888 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5896 (s : Reads G) : Core.Check G.1 G.2 e6349 e6362 :=
  baseFull (.check_lam e1 e6348 e6352 e6360 e6361 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6348 0 (by decide)) (h1 s) (.inl rfl) (h5890 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5903 (s : Reads G) : Core.Check G.1 G.2 e734 e6365 :=
  baseFull (.check_lam e1 e733 e6349 e6362 e6364 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e733 0 (by decide)) (h1 s) (.inl rfl) (h5896 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5907 (s : Reads G) : Core.Red G.1 G.2 e6342 e6366 :=
  baseFull (.red_app e5256 e5320 e6099 (h2921 s) ⟨by decide, by decide⟩)

private theorem h5908 (s : Reads G) : Core.Red G.1 G.2 e6366 e6367 :=
  baseFull (.red_app e5320 e5327 e6099 (h2934 s) ⟨by decide, by decide⟩)

private theorem h5909 (s : Reads G) : Core.Red G.1 G.2 e6367 e6358 :=
  baseFull (.red_app e5327 e5329 e6099 (h2936 s) ⟨by decide, by decide⟩)

private theorem h5912 (s : Reads G) : Core.DefEq G.1 G.2 e6367 e6358 true :=
  baseFull (.defeq_red e6367 e6358 e6358 true true false (h5909 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4352,e6099]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5913 (s : Reads G) : Core.DefEq G.1 G.2 e6366 e6358 true :=
  baseFull (.defeq_red e6366 e6367 e6358 true true true (h5908 s) (fun _ => h5912 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5914 (s : Reads G) : Core.DefEq G.1 G.2 e6342 e6358 true :=
  baseFull (.defeq_red e6342 e6366 e6358 true true true (h5907 s) (fun _ => h5913 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5915 (s : Reads G) : Core.DefEq G.1 G.2 e6358 e6342 true :=
  baseFull (.defeq_symm e6358 e6342 true true (h5914 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5916 (s : Reads G) : Core.DefEq G.1 G.2 e6360 e6343 true :=
  baseFull (.defeq_pi e5281 e5281 e6358 e6342 e6358 e6342 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6344] rfl e6358 0 (by decide)) (by exact plugCorrect [e6344] rfl e6342 0 (by decide)) (fun _ => h5915 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5917 (s : Reads G) : Core.DefEq G.1 G.2 e6362 e6341 true :=
  baseFull (.defeq_pi e1 e1 e6361 e6340 e6360 e6343 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e6361 0 (by decide)) (by exact plugCorrect [e4522] rfl e6340 0 (by decide)) (fun _ => h5916 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5918 (s : Reads G) : Core.DefEq G.1 G.2 e6365 e720 true :=
  baseFull (.defeq_pi e1 e1 e6364 e719 e6362 e6341 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e6364 0 (by decide)) (by exact plugCorrect [e4352] rfl e719 0 (by decide)) (fun _ => h5917 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e720
def declValue : Expr := e734
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_succ_of_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h5853 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h5903 s,.inr (relax (h5918 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 67 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "step")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1129).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1129)) := by decide

end VLean.TermAdmission.StringRealNatLe_succ_of_le
