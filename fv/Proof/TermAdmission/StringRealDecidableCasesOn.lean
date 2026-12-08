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

namespace VLean.TermAdmission.StringRealDecidableCasesOn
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


private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e116 : Expr := (Expr.pi e9 e0)
private abbrev e122 : Expr := (Expr.const 15 [])
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e124 : Expr := (Expr.pi e122 e123)
private abbrev e201 : Expr := (Expr.const 159 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e202 : Expr := (Expr.app e201 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e204 : Expr := (Expr.app e202 e7)
private abbrev e117 : Expr := (Expr.const 162 [])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e205 : Expr := (Expr.app e117 e8)
private abbrev e206 : Expr := (Expr.pi e204 e205)
private abbrev e207 : Expr := (Expr.pi e122 e206)
private abbrev e208 : Expr := (Expr.pi e9 e207)
private abbrev e118 : Expr := (Expr.app e117 e5)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e120 : Expr := (Expr.pi e118 e119)
private abbrev e221 : Expr := (Expr.app e202 e8)
private abbrev e209 : Expr := (Expr.const 163 [])
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e222 : Expr := (Expr.app e209 e127)
private abbrev e223 : Expr := (Expr.app e222 e7)
private abbrev e224 : Expr := (Expr.app e223 e5)
private abbrev e225 : Expr := (Expr.app e8 e224)
private abbrev e226 : Expr := (Expr.pi e221 e225)
private abbrev e227 : Expr := (Expr.pi e122 e226)
private abbrev e228 : Expr := (Expr.app e8 e5)
private abbrev e229 : Expr := (Expr.pi e205 e228)
private abbrev e230 : Expr := (Expr.pi e227 e229)
private abbrev e231 : Expr := (Expr.pi e120 e230)
private abbrev e232 : Expr := (Expr.pi e9 e231)
private abbrev e4413 : Expr := (Expr.fvar 0 e9)
private abbrev e4414 : Expr := (Expr.app e117 e4413)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e4427 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))))
private abbrev e4415 : Expr := (Expr.pi e4414 e119)
private abbrev e4426 : Expr := (Expr.fvar 1 e4414)
private abbrev e4438 : Expr := (Expr.fvar 2 e122)
private abbrev e4439 : Expr := (Expr.app e201 e4438)
private abbrev e4440 : Expr := (Expr.app e4439 e4413)
private abbrev e4428 : Expr := (Expr.fvar 1 e4415)
private abbrev e4416 : Expr := (Expr.app e202 e4413)
private abbrev e4448 : Expr := (Expr.pi e4416 e4414)
private abbrev e4449 : Expr := (Expr.pi e122 e4448)
private abbrev e4417 : Expr := (Expr.app e209 e4413)
private abbrev e4450 : Expr := (Expr.pi e4440 e4414)
private abbrev e4441 : Expr := (Expr.app e4417 e4438)
private abbrev e4445 : Expr := (Expr.fvar 3 e4440)
private abbrev e4446 : Expr := (Expr.app e4441 e4445)
private abbrev e4447 : Expr := (Expr.app e4428 e4446)
private abbrev e4442 : Expr := (Expr.app e4441 e5)
private abbrev e4443 : Expr := (Expr.app e4428 e4442)
private abbrev e4444 : Expr := (Expr.pi e4440 e4443)
private abbrev e4418 : Expr := (Expr.app e4417 e7)
private abbrev e4419 : Expr := (Expr.app e4418 e5)
private abbrev e4429 : Expr := (Expr.app e4428 e4419)
private abbrev e4430 : Expr := (Expr.pi e4416 e4429)
private abbrev e4431 : Expr := (Expr.pi e122 e4430)
private abbrev e4435 : Expr := (Expr.fvar 2 e4414)
private abbrev e4436 : Expr := (Expr.app e4428 e4435)
private abbrev e4437 : Expr := (Expr.pi e4431 e4436)
private abbrev e4451 : Expr := (Expr.fvar 3 e4431)
private abbrev e4432 : Expr := (Expr.app e4428 e7)
private abbrev e4433 : Expr := (Expr.pi e4431 e4432)
private abbrev e4434 : Expr := (Expr.pi e4414 e4433)
private abbrev e4452 : Expr := (Expr.sort (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)))
private abbrev e4420 : Expr := (Expr.app e127 e4419)
private abbrev e4421 : Expr := (Expr.pi e4416 e4420)
private abbrev e4422 : Expr := (Expr.pi e122 e4421)
private abbrev e216 : Expr := (Expr.app e8 e7)
private abbrev e4423 : Expr := (Expr.pi e4422 e216)
private abbrev e4424 : Expr := (Expr.pi e4414 e4423)
private abbrev e4425 : Expr := (Expr.pi e4415 e4424)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e203 : Expr := (Expr.app e202 e127)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e210 : Expr := (Expr.app e209 e132)
private abbrev e211 : Expr := (Expr.app e210 e7)
private abbrev e212 : Expr := (Expr.app e211 e5)
private abbrev e213 : Expr := (Expr.app e127 e212)
private abbrev e214 : Expr := (Expr.pi e203 e213)
private abbrev e215 : Expr := (Expr.pi e122 e214)
private abbrev e217 : Expr := (Expr.pi e215 e216)
private abbrev e218 : Expr := (Expr.pi e121 e217)
private abbrev e219 : Expr := (Expr.pi e120 e218)
private abbrev e220 : Expr := (Expr.pi e9 e219)
private abbrev e233 : Expr := (Expr.const 164 [(Level.param 0)])
private abbrev e4475 : Expr := (Expr.app e8 e4419)
private abbrev e4476 : Expr := (Expr.pi e4416 e4475)
private abbrev e4477 : Expr := (Expr.pi e122 e4476)
private abbrev e4478 : Expr := (Expr.pi e4414 e228)
private abbrev e4479 : Expr := (Expr.pi e4477 e4478)
private abbrev e4480 : Expr := (Expr.pi e4415 e4479)
private abbrev e4453 : Expr := (Expr.app e233 e4413)
private abbrev e4481 : Expr := (Expr.app e4428 e5)
private abbrev e4482 : Expr := (Expr.pi e4414 e4481)
private abbrev e4483 : Expr := (Expr.pi e4431 e4482)
private abbrev e4462 : Expr := (Expr.app e4453 e4428)
private abbrev e4484 : Expr := (Expr.fvar 4 e122)
private abbrev e4485 : Expr := (Expr.app e201 e4484)
private abbrev e4486 : Expr := (Expr.app e4485 e4413)
private abbrev e4492 : Expr := (Expr.app e4417 e4484)
private abbrev e4493 : Expr := (Expr.app e4492 e5)
private abbrev e4494 : Expr := (Expr.app e4428 e4493)
private abbrev e4495 : Expr := (Expr.pi e4486 e4494)
private abbrev e4487 : Expr := (Expr.app e4451 e4484)
private abbrev e4490 : Expr := (Expr.fvar 5 e4486)
private abbrev e4496 : Expr := (Expr.app e4492 e4490)
private abbrev e4497 : Expr := (Expr.app e4428 e4496)
private abbrev e4491 : Expr := (Expr.app e4487 e4490)
private abbrev e4488 : Expr := (Expr.app e4487 e5)
private abbrev e4489 : Expr := (Expr.lam e4486 e4488)
private abbrev e4469 : Expr := (Expr.app e4451 e7)
private abbrev e4470 : Expr := (Expr.app e4469 e5)
private abbrev e4471 : Expr := (Expr.lam e4416 e4470)
private abbrev e4472 : Expr := (Expr.lam e122 e4471)
private abbrev e4473 : Expr := (Expr.app e4462 e4472)
private abbrev e4474 : Expr := (Expr.app e4473 e4435)
private abbrev e237 : Expr := (Expr.app e216 e5)
private abbrev e4455 : Expr := (Expr.lam e4416 e237)
private abbrev e4456 : Expr := (Expr.lam e122 e4455)
private abbrev e4463 : Expr := (Expr.app e4462 e4456)
private abbrev e4467 : Expr := (Expr.app e4463 e4435)
private abbrev e4468 : Expr := (Expr.lam e4431 e4467)
private abbrev e4464 : Expr := (Expr.app e4463 e7)
private abbrev e4465 : Expr := (Expr.lam e4431 e4464)
private abbrev e4466 : Expr := (Expr.lam e4414 e4465)
private abbrev e4454 : Expr := (Expr.app e4453 e8)
private abbrev e4457 : Expr := (Expr.app e4454 e4456)
private abbrev e4458 : Expr := (Expr.app e4457 e7)
private abbrev e4459 : Expr := (Expr.lam e4422 e4458)
private abbrev e4460 : Expr := (Expr.lam e4414 e4459)
private abbrev e4461 : Expr := (Expr.lam e4415 e4460)
private abbrev e234 : Expr := (Expr.app e233 e127)
private abbrev e235 : Expr := (Expr.app e234 e8)
private abbrev e236 : Expr := (Expr.app e202 e132)
private abbrev e238 : Expr := (Expr.lam e236 e237)
private abbrev e239 : Expr := (Expr.lam e122 e238)
private abbrev e240 : Expr := (Expr.app e235 e239)
private abbrev e241 : Expr := (Expr.app e240 e7)
private abbrev e242 : Expr := (Expr.lam e215 e241)
private abbrev e243 : Expr := (Expr.lam e121 e242)
private abbrev e244 : Expr := (Expr.lam e120 e243)
private abbrev e245 : Expr := (Expr.lam e9 e244)

structure Reads (G : Context) : Prop where
  c20 : G.1.constType 162 0 e116 0
  c21 : G.1.constType 15 0 e0 0
  c22 : G.1.constType 159 0 e124 0
  c30 : G.1.constType 163 0 e208 0
  c31 : G.1.constType 164 1 e232 0

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

private theorem h252 (s : Reads G) : Core.Check G.1 G.2 e4413 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h254 (s : Reads G) : Core.Check G.1 G.2 e4414 e0 :=
  baseFull (.check_app e117 e4413 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h256 (s : Reads G) : Core.Check G.1 G.2 e119 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h264 (s : Reads G) : Core.Check G.1 G.2 e4415 e4427 :=
  baseFull (.check_pi e4414 e119 e119 e0 e2 1 (Level.succ Level.zero) (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4426] rfl e119 0 (by decide)) (h254 s) (.inl rfl) (h256 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h285 (s : Reads G) : Core.Check G.1 G.2 e122 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c21 (by lv) ⟨by decide, by decide⟩)

private theorem h301 (s : Reads G) : Core.Check G.1 G.2 e201 e124 :=
  baseFull (.check_const 159 0 0 [] e124 e124 rfl s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h302 (s : Reads G) : Core.Check G.1 G.2 e4438 e122 :=
  baseFull (.check_fvar 2 e122 ⟨by decide, by decide⟩)

private theorem h304 (s : Reads G) : Core.Check G.1 G.2 e4439 e123 :=
  baseFull (.check_app e201 e4438 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h302 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4438] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h306 (s : Reads G) : Core.Check G.1 G.2 e4440 e9 :=
  baseFull (.check_app e4439 e4413 e123 e9 e9 e9 e9 (h304 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h313 (s : Reads G) : Core.Check G.1 G.2 e4428 e4415 :=
  baseFull (.check_fvar 1 e4415 ⟨by decide, by decide⟩)

private theorem h315 (s : Reads G) : Core.Check G.1 G.2 e209 e208 :=
  baseFull (.check_const 163 0 0 [] e208 e208 rfl s.c30 (by lv) ⟨by decide, by decide⟩)

private theorem h324 (s : Reads G) : Core.Check G.1 G.2 e4417 e4449 :=
  baseFull (.check_app e209 e4413 e208 e9 e207 e9 e4449 (h315 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h327 (s : Reads G) : Core.Check G.1 G.2 e4441 e4450 :=
  baseFull (.check_app e4417 e4438 e4449 e122 e4448 e122 e4450 (h324 s) (.inl rfl) (h302 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4438] rfl e4448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h328 (s : Reads G) : Core.Check G.1 G.2 e4445 e4440 :=
  baseFull (.check_fvar 3 e4440 ⟨by decide, by decide⟩)

private theorem h330 (s : Reads G) : Core.Check G.1 G.2 e4446 e4414 :=
  baseFull (.check_app e4441 e4445 e4450 e4440 e4414 e4440 e4414 (h327 s) (.inl rfl) (h328 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4445] rfl e4414 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h332 (s : Reads G) : Core.Check G.1 G.2 e4447 e119 :=
  baseFull (.check_app e4428 e4446 e4415 e4414 e119 e4414 e119 (h313 s) (.inl rfl) (h330 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4446] rfl e119 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h334 (s : Reads G) : Core.Check G.1 G.2 e4444 e119 :=
  baseFull (.check_pi e4440 e4443 e4447 e9 e119 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4445] rfl e4443 0 (by decide)) (h306 s) (.inl rfl) (h332 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h336 (s : Reads G) : Core.Check G.1 G.2 e4431 e119 :=
  baseFull (.check_pi e122 e4430 e4444 e0 e119 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4438] rfl e4430 0 (by decide)) (h285 s) (.inl rfl) (h334 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h338 (s : Reads G) : Core.Check G.1 G.2 e4435 e4414 :=
  baseFull (.check_fvar 2 e4414 ⟨by decide, by decide⟩)

private theorem h340 (s : Reads G) : Core.Check G.1 G.2 e4436 e119 :=
  baseFull (.check_app e4428 e4435 e4415 e4414 e119 e4414 e119 (h313 s) (.inl rfl) (h338 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4435] rfl e119 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h342 (s : Reads G) : Core.Check G.1 G.2 e4437 e119 :=
  baseFull (.check_pi e4431 e4436 e4436 e119 e119 3 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4451] rfl e4436 0 (by decide)) (h336 s) (.inl rfl) (h340 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h343 (s : Reads G) : Core.Check G.1 G.2 e4434 e119 :=
  baseFull (.check_pi e4414 e4433 e4437 e0 e119 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e4435] rfl e4433 0 (by decide)) (h254 s) (.inl rfl) (h342 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h347 (s : Reads G) : Core.Check G.1 G.2 e4425 e4452 :=
  baseFull (.check_pi e4415 e4424 e4434 e4427 e119 1 (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (by decide) (by exact plugCorrect [e4428] rfl e4424 0 (by decide)) (h264 s) (.inl rfl) (h343 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h349 (s : Reads G) : Core.Check G.1 G.2 e220 e4452 :=
  baseFull (.check_pi e9 e219 e4425 e0 e4452 0 (Level.succ Level.zero) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (by decide) (by exact plugCorrect [e4413] rfl e219 0 (by decide)) (h221 s) (.inl rfl) (h347 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h399 (s : Reads G) : Core.Check G.1 G.2 e233 e232 :=
  baseFull (.check_const 164 1 0 [(Level.param 0)] e232 e232 rfl s.c31 (by lv) ⟨by decide, by decide⟩)

private theorem h415 (s : Reads G) : Core.Check G.1 G.2 e4453 e4480 :=
  baseFull (.check_app e233 e4413 e232 e9 e231 e9 e4480 (h399 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e231 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h427 (s : Reads G) : Core.Check G.1 G.2 e4462 e4483 :=
  baseFull (.check_app e4453 e4428 e4480 e4415 e4479 e4415 e4483 (h415 s) (.inl rfl) (h313 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4428] rfl e4479 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h440 (s : Reads G) : Core.Check G.1 G.2 e4484 e122 :=
  baseFull (.check_fvar 4 e122 ⟨by decide, by decide⟩)

private theorem h442 (s : Reads G) : Core.Check G.1 G.2 e4485 e123 :=
  baseFull (.check_app e201 e4484 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h440 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4484] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h443 (s : Reads G) : Core.Check G.1 G.2 e4486 e9 :=
  baseFull (.check_app e4485 e4413 e123 e9 e9 e9 e9 (h442 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h448 (s : Reads G) : Core.Check G.1 G.2 e4451 e4431 :=
  baseFull (.check_fvar 3 e4431 ⟨by decide, by decide⟩)

private theorem h455 (s : Reads G) : Core.Check G.1 G.2 e4487 e4495 :=
  baseFull (.check_app e4451 e4484 e4431 e122 e4430 e122 e4495 (h448 s) (.inl rfl) (h440 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4484] rfl e4430 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h456 (s : Reads G) : Core.Check G.1 G.2 e4490 e4486 :=
  baseFull (.check_fvar 5 e4486 ⟨by decide, by decide⟩)

private theorem h461 (s : Reads G) : Core.Check G.1 G.2 e4491 e4497 :=
  baseFull (.check_app e4487 e4490 e4495 e4486 e4494 e4486 e4497 (h455 s) (.inl rfl) (h456 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4490] rfl e4494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h467 (s : Reads G) : Core.Check G.1 G.2 e4489 e4495 :=
  baseFull (.check_lam e4486 e4488 e4491 e4497 e4494 e9 5 Level.zero (by decide) (by exact plugCorrect [e4490] rfl e4488 0 (by decide)) (h443 s) (.inl rfl) (h461 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h481 (s : Reads G) : Core.Check G.1 G.2 e4472 e4431 :=
  baseFull (.check_lam e122 e4471 e4489 e4495 e4430 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4484] rfl e4471 0 (by decide)) (h285 s) (.inl rfl) (h467 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h483 (s : Reads G) : Core.Check G.1 G.2 e4473 e4482 :=
  baseFull (.check_app e4462 e4472 e4483 e4431 e4482 e4431 e4482 (h427 s) (.inl rfl) (h481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4472] rfl e4482 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h487 (s : Reads G) : Core.Check G.1 G.2 e4474 e4436 :=
  baseFull (.check_app e4473 e4435 e4482 e4414 e4481 e4414 e4436 (h483 s) (.inl rfl) (h338 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4435] rfl e4481 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h489 (s : Reads G) : Core.Check G.1 G.2 e4468 e4437 :=
  baseFull (.check_lam e4431 e4467 e4474 e4436 e4436 e119 3 (Level.param 0) (by decide) (by exact plugCorrect [e4451] rfl e4467 0 (by decide)) (h336 s) (.inl rfl) (h487 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h495 (s : Reads G) : Core.Check G.1 G.2 e4466 e4434 :=
  baseFull (.check_lam e4414 e4465 e4468 e4437 e4433 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4435] rfl e4465 0 (by decide)) (h254 s) (.inl rfl) (h489 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h509 (s : Reads G) : Core.Check G.1 G.2 e4461 e4425 :=
  baseFull (.check_lam e4415 e4460 e4466 e4434 e4424 e4427 1 (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4428] rfl e4460 0 (by decide)) (h264 s) (.inl rfl) (h495 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h537 (s : Reads G) : Core.Check G.1 G.2 e245 e220 :=
  baseFull (.check_lam e9 e244 e4461 e4425 e219 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e244 0 (by decide)) (h221 s) (.inl rfl) (h509 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e220
def declValue : Expr := e245
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "casesOn"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0))
    ⟨_,h349 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h537 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 159 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "Reflects")
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 163 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "intro")
  | 164 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "rec")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1108).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1108)) := by decide

end VLean.TermAdmission.StringRealDecidableCasesOn
