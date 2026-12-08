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

namespace VLean.TermAdmission.StringRealNatEq_or_lt_of_le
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
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e735 : Expr := (Expr.pi e119 e22)
private abbrev e958 : Expr := (Expr.const 10 [Level.zero])
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e736 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e737 : Expr := (Expr.app e736 e1)
private abbrev e749 : Expr := (Expr.app e737 e8)
private abbrev e896 : Expr := (Expr.app e749 e7)
private abbrev e897 : Expr := (Expr.app e467 e896)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e668 : Expr := (Expr.app e41 e8)
private abbrev e669 : Expr := (Expr.app e668 e7)
private abbrev e898 : Expr := (Expr.app e897 e669)
private abbrev e959 : Expr := (Expr.pi e99 e898)
private abbrev e960 : Expr := (Expr.pi e1 e959)
private abbrev e961 : Expr := (Expr.lam e1 e960)
private abbrev e962 : Expr := (Expr.app e958 e961)
private abbrev e963 : Expr := (Expr.app e962 e5)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e964 : Expr := (Expr.app e252 e5)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e751 : Expr := (Expr.app e737 e127)
private abbrev e965 : Expr := (Expr.app e751 e7)
private abbrev e966 : Expr := (Expr.app e467 e965)
private abbrev e674 : Expr := (Expr.app e41 e127)
private abbrev e967 : Expr := (Expr.app e674 e7)
private abbrev e968 : Expr := (Expr.app e966 e967)
private abbrev e969 : Expr := (Expr.pi e964 e968)
private abbrev e970 : Expr := (Expr.pi e1 e969)
private abbrev e971 : Expr := (Expr.pi e963 e970)
private abbrev e972 : Expr := (Expr.pi e1 e971)
private abbrev e621 : Expr := (Expr.pi e1 e119)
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
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4541 : Expr := (Expr.pi e4381 e11)
private abbrev e4542 : Expr := (Expr.pi e0 e4541)
private abbrev e4543 : Expr := (Expr.pi e89 e29)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e5256 : Expr := (Expr.app e97 e4352)
private abbrev e5281 : Expr := (Expr.app e5256 e4522)
private abbrev e6180 : Expr := (Expr.app e5229 e4522)
private abbrev e6344 : Expr := (Expr.fvar 2 e5281)
private abbrev e6418 : Expr := (Expr.pi e0 e22)
private abbrev e6942 : Expr := (Expr.app e737 e4352)
private abbrev e6968 : Expr := (Expr.app e6942 e4522)
private abbrev e6969 : Expr := (Expr.app e467 e6968)
private abbrev e6970 : Expr := (Expr.app e6969 e6180)
private abbrev e7130 : Expr := (Expr.pi e5281 e6970)
private abbrev e5257 : Expr := (Expr.app e5256 e5)
private abbrev e6947 : Expr := (Expr.app e6942 e7)
private abbrev e6948 : Expr := (Expr.app e467 e6947)
private abbrev e6156 : Expr := (Expr.app e5229 e7)
private abbrev e6949 : Expr := (Expr.app e6948 e6156)
private abbrev e7126 : Expr := (Expr.pi e5257 e6949)
private abbrev e7127 : Expr := (Expr.pi e1 e7126)
private abbrev e7558 : Expr := (Expr.app e961 e4352)
private abbrev e1337 : Expr := (Expr.pi e1 e960)
private abbrev e8292 : Expr := (Expr.app e958 e8)
private abbrev e8293 : Expr := (Expr.app e8292 e5)
private abbrev e8294 : Expr := (Expr.pi e8293 e949)
private abbrev e8295 : Expr := (Expr.pi e1 e8294)
private abbrev e8296 : Expr := (Expr.pi e8295 e216)
private abbrev e8297 : Expr := (Expr.pi e1 e8296)
private abbrev e8298 : Expr := (Expr.pi e28 e8297)
private abbrev e1338 : Expr := (Expr.const 14 [Level.zero])
private abbrev e7499 : Expr := (Expr.app e961 e7)
private abbrev e8299 : Expr := (Expr.pi e963 e7499)
private abbrev e8300 : Expr := (Expr.pi e1 e8299)
private abbrev e8301 : Expr := (Expr.pi e8300 e7499)
private abbrev e8302 : Expr := (Expr.pi e1 e8301)
private abbrev e1339 : Expr := (Expr.app e1338 e961)
private abbrev e8303 : Expr := (Expr.pi e8300 e7558)
private abbrev e8282 : Expr := (Expr.app e1339 e4352)
private abbrev e1341 : Expr := (Expr.const 1127 [])
private abbrev e7125 : Expr := (Expr.app e962 e4352)
private abbrev e8304 : Expr := (Expr.pi e7125 e7558)
private abbrev e7128 : Expr := (Expr.pi e7125 e7127)
private abbrev e7131 : Expr := (Expr.fvar 1 e7125)
private abbrev e8283 : Expr := (Expr.app e8282 e1341)
private abbrev e8288 : Expr := (Expr.app e8283 e4522)
private abbrev e8291 : Expr := (Expr.app e8288 e6344)
private abbrev e8289 : Expr := (Expr.app e8288 e5)
private abbrev e8290 : Expr := (Expr.lam e5281 e8289)
private abbrev e8284 : Expr := (Expr.app e8283 e7)
private abbrev e8285 : Expr := (Expr.app e8284 e5)
private abbrev e8286 : Expr := (Expr.lam e5257 e8285)
private abbrev e8287 : Expr := (Expr.lam e1 e8286)
private abbrev e1340 : Expr := (Expr.app e1339 e8)
private abbrev e1342 : Expr := (Expr.app e1340 e1341)
private abbrev e1343 : Expr := (Expr.app e1342 e7)
private abbrev e1344 : Expr := (Expr.app e1343 e5)
private abbrev e1345 : Expr := (Expr.lam e99 e1344)
private abbrev e1346 : Expr := (Expr.lam e1 e1345)
private abbrev e1347 : Expr := (Expr.lam e1 e1346)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c39 : G.1.constType 337 0 e466 0
  c59 : G.1.constType 170 1 e735 0
  c62 : G.1.constType 1127 0 e972 0
  c80 : G.1.constType 14 1 e1187 0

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

private theorem h2865 (s : Reads G) : Core.Check G.1 G.2 e5256 e28 :=
  baseFull (.check_app e97 e4352 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2867 (s : Reads G) : Core.Check G.1 G.2 e5281 e9 :=
  baseFull (.check_app e5256 e4522 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h5340 (s : Reads G) : Core.Check G.1 G.2 e6180 e9 :=
  baseFull (.check_app e5229 e4522 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5886 (s : Reads G) : Core.Check G.1 G.2 e6344 e5281 :=
  baseFull (.check_fvar 2 e5281 ⟨by decide, by decide⟩)

private theorem h6011 (s : Reads G) : Core.Check G.1 G.2 e736 e6418 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e735 e6418 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h6015 (s : Reads G) : Core.Check G.1 G.2 e737 e29 :=
  baseFull (.check_app e736 e1 e6418 e0 e22 e0 e29 (h6011 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7726 (s : Reads G) : Core.Check G.1 G.2 e6942 e28 :=
  baseFull (.check_app e737 e4352 e29 e1 e28 e1 e28 (h6015 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7727 (s : Reads G) : Core.Check G.1 G.2 e6968 e9 :=
  baseFull (.check_app e6942 e4522 e28 e1 e9 e1 e9 (h7726 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7729 (s : Reads G) : Core.Check G.1 G.2 e6969 e123 :=
  baseFull (.check_app e467 e6968 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h7727 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6968] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h7730 (s : Reads G) : Core.Check G.1 G.2 e6970 e9 :=
  baseFull (.check_app e6969 e6180 e123 e9 e9 e9 e9 (h7729 s) (.inl rfl) (h5340 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6180] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h8199 (s : Reads G) : Core.Check G.1 G.2 e7130 e9 :=
  baseFull (.check_pi e5281 e6970 e6970 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6344] rfl e6970 0 (by decide)) (h2867 s) (.inl rfl) (h7730 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8200 (s : Reads G) : Core.Check G.1 G.2 e7127 e9 :=
  baseFull (.check_pi e1 e7126 e7130 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e7126 0 (by decide)) (h1 s) (.inl rfl) (h8199 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h8202 (s : Reads G) : Core.Check G.1 G.2 e961 e28 :=
  baseFull (.check_lam e1 e960 e7127 e9 e9 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e960 0 (by decide)) (h1 s) (.inl rfl) (h8200 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h9325 (s : Reads G) : Core.Red G.1 G.2 e7558 e7127 :=
  baseFull (.red_beta e1 e960 e4352 e7127 (by exact plugCorrect [e4352] rfl e960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11047 (s : Reads G) : Core.Check G.1 G.2 e1337 e9 :=
  baseFull (.check_pi e1 e960 e7127 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e960 0 (by decide)) (h1 s) (.inl rfl) (h8200 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h11071 (s : Reads G) : Core.Check G.1 G.2 e1338 e8298 :=
  baseFull (.check_const 14 1 0 [Level.zero] e1187 e8298 rfl s.c80 (by lv) ⟨by decide, by decide⟩)

private theorem h11083 (s : Reads G) : Core.Check G.1 G.2 e1339 e8302 :=
  baseFull (.check_app e1338 e961 e8298 e28 e8297 e28 e8302 (h11071 s) (.inl rfl) (h8202 s) (fun h => (h rfl).elim) (by exact plugCorrect [e961] rfl e8297 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11086 (s : Reads G) : Core.Check G.1 G.2 e8282 e8303 :=
  baseFull (.check_app e1339 e4352 e8302 e1 e8301 e1 e8303 (h11083 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e8301 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11088 (s : Reads G) : Core.Check G.1 G.2 e1341 e972 :=
  baseFull (.check_const 1127 0 0 [] e972 e972 rfl s.c62 (by lv) ⟨by decide, by decide⟩)

private theorem h11093 (s : Reads G) : Core.DefEq G.1 G.2 e7558 e7127 true :=
  baseFull (.defeq_red e7558 e7127 e7127 true true false (h9325 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e7127 [] (Spine.spine_head e7127 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11094 (s : Reads G) : Core.DefEq G.1 G.2 e7127 e7558 true :=
  baseFull (.defeq_symm e7127 e7558 true true (h11093 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h11095 (s : Reads G) : Core.DefEq G.1 G.2 e7128 e8304 true :=
  baseFull (.defeq_pi e7125 e7125 e7127 e7558 e7127 e7558 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e7131] rfl e7127 0 (by decide)) (by exact plugCorrect [e7131] rfl e7558 0 (by decide)) (fun _ => h11094 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11096 (s : Reads G) : Core.DefEq G.1 G.2 e972 e8300 true :=
  baseFull (.defeq_pi e1 e1 e971 e8299 e7128 e8304 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e971 0 (by decide)) (by exact plugCorrect [e4352] rfl e8299 0 (by decide)) (fun _ => h11095 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h11098 (s : Reads G) : Core.Check G.1 G.2 e8283 e7558 :=
  baseFull (.check_app e8282 e1341 e8303 e8300 e7558 e972 e7558 (h11086 s) (.inl rfl) (h11088 s) (fun _ => h11096 s) (by exact plugCorrect [e1341] rfl e7558 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11099 (s : Reads G) : Core.Check G.1 G.2 e8288 e7130 :=
  baseFull (.check_app e8283 e4522 e7558 e1 e7126 e1 e7130 (h11098 s) (.inr (h9325 s)) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e7126 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11100 (s : Reads G) : Core.Check G.1 G.2 e8291 e6970 :=
  baseFull (.check_app e8288 e6344 e7130 e5281 e6970 e5281 e6970 (h11099 s) (.inl rfl) (h5886 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6344] rfl e6970 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11102 (s : Reads G) : Core.Check G.1 G.2 e8290 e7130 :=
  baseFull (.check_lam e5281 e8289 e8291 e6970 e6970 e9 2 Level.zero (by decide) (by exact plugCorrect [e6344] rfl e8289 0 (by decide)) (h2867 s) (.inl rfl) (h11100 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11104 (s : Reads G) : Core.Check G.1 G.2 e8287 e7127 :=
  baseFull (.check_lam e1 e8286 e8290 e7130 e7126 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e8286 0 (by decide)) (h1 s) (.inl rfl) (h11102 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h11107 (s : Reads G) : Core.Check G.1 G.2 e1347 e1337 :=
  baseFull (.check_lam e1 e1346 e8287 e7127 e960 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e1346 0 (by decide)) (h1 s) (.inl rfl) (h11104 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1337
def declValue : Expr := e1347
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "eq_or_lt_of_le"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h11047 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h11107 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 1127 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "eq_or_lt_of_le") "_f")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1128).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1128)) := by decide

end VLean.TermAdmission.StringRealNatEq_or_lt_of_le
