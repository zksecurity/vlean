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

namespace VLean.TermAdmission.StringRealNatZero_lt_succ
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
private abbrev e86 : Expr := (Expr.const 74 [Level.zero])
private abbrev e87 : Expr := (Expr.app e86 e1)
private abbrev e96 : Expr := (Expr.const 75 [])
private abbrev e97 : Expr := (Expr.app e87 e96)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e101 : Expr := (Expr.app e97 e100)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e102 : Expr := (Expr.app e101 e33)
private abbrev e103 : Expr := (Expr.pi e99 e102)
private abbrev e104 : Expr := (Expr.pi e1 e103)
private abbrev e105 : Expr := (Expr.pi e1 e104)
private abbrev e79 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e80 : Expr := (Expr.app e79 e5)
private abbrev e81 : Expr := (Expr.pi e80 e11)
private abbrev e82 : Expr := (Expr.pi e2 e81)
private abbrev e88 : Expr := (Expr.const 71 [Level.zero])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e109 : Expr := (Expr.app e97 e74)
private abbrev e110 : Expr := (Expr.app e109 e5)
private abbrev e111 : Expr := (Expr.pi e1 e110)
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
private abbrev e83 : Expr := (Expr.proj 71 0 e5)
private abbrev e84 : Expr := (Expr.lam e80 e83)
private abbrev e85 : Expr := (Expr.lam e2 e84)
private abbrev e93 : Expr := (Expr.const 72 [Level.zero])
private abbrev e94 : Expr := (Expr.app e93 e1)
private abbrev e95 : Expr := (Expr.app e94 e30)
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e75 : Expr := (Expr.app e41 e74)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e4354 : Expr := (Expr.app e75 e4353)
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e77 : Expr := (Expr.app e75 e76)
private abbrev e78 : Expr := (Expr.pi e1 e77)
private abbrev e106 : Expr := (Expr.const 958 [])
private abbrev e4371 : Expr := (Expr.app e32 e74)
private abbrev e4372 : Expr := (Expr.app e97 e4371)
private abbrev e4373 : Expr := (Expr.app e4372 e33)
private abbrev e4374 : Expr := (Expr.pi e110 e4373)
private abbrev e4375 : Expr := (Expr.pi e1 e4374)
private abbrev e107 : Expr := (Expr.app e106 e74)
private abbrev e4376 : Expr := (Expr.app e109 e4352)
private abbrev e4377 : Expr := (Expr.app e4372 e4353)
private abbrev e4378 : Expr := (Expr.pi e4376 e4377)
private abbrev e4368 : Expr := (Expr.app e107 e4352)
private abbrev e112 : Expr := (Expr.const 945 [])
private abbrev e4369 : Expr := (Expr.app e112 e4352)
private abbrev e4370 : Expr := (Expr.app e4368 e4369)
private abbrev e4379 : Expr := (Expr.app e4372 e76)
private abbrev e4380 : Expr := (Expr.pi e1 e4379)
private abbrev e108 : Expr := (Expr.app e107 e5)
private abbrev e113 : Expr := (Expr.app e112 e5)
private abbrev e114 : Expr := (Expr.app e108 e113)
private abbrev e115 : Expr := (Expr.lam e1 e114)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e4386 : Expr := (Expr.app e4385 e4371)
private abbrev e4387 : Expr := (Expr.app e4386 e4353)
private abbrev e4388 : Expr := (Expr.lam e4355 e14)
private abbrev e4389 : Expr := (Expr.lam e0 e4388)
private abbrev e4390 : Expr := (Expr.app e4389 e1)
private abbrev e4391 : Expr := (Expr.app e4390 e40)
private abbrev e4392 : Expr := (Expr.app e4391 e74)
private abbrev e4393 : Expr := (Expr.app e4392 e4353)
private abbrev e4394 : Expr := (Expr.lam e20 e14)
private abbrev e4395 : Expr := (Expr.app e4394 e40)
private abbrev e4396 : Expr := (Expr.proj 76 0 e40)
private abbrev e4397 : Expr := (Expr.app e4396 e74)
private abbrev e4398 : Expr := (Expr.app e4397 e4353)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e4402 : Expr := (Expr.app e4401 e4371)
private abbrev e4403 : Expr := (Expr.app e4402 e4353)
private abbrev e4404 : Expr := (Expr.app e30 e4371)
private abbrev e4405 : Expr := (Expr.app e4404 e4353)
private abbrev e4406 : Expr := (Expr.app e38 e74)
private abbrev e4407 : Expr := (Expr.app e4406 e4353)
private abbrev e4408 : Expr := (Expr.app e37 e74)
private abbrev e4409 : Expr := (Expr.app e4408 e4353)
private abbrev e4410 : Expr := (Expr.app e4404 e5)
private abbrev e4411 : Expr := (Expr.lam e1 e4410)
private abbrev e4412 : Expr := (Expr.app e4411 e4353)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c6 : G.1.constType 70 0 e29 0
  c8 : G.1.constType 2 0 e31 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c13 : G.1.constType 958 0 e105 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c18 : G.1.constType 945 0 e111 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v6 : G.1.constValue 70 e37 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  plain2 : G.1.natOpClass 79 = 0
  elim2 : G.1.eliminator 79 = false
  plain4 : G.1.natOpClass 80 = 0
  elim4 : G.1.eliminator 80 = false
  plain6 : G.1.natOpClass 70 = 0
  elim6 : G.1.eliminator 70 = false
  plain7 : G.1.natOpClass 65 = 0
  elim7 : G.1.eliminator 65 = false
  plain14 : G.1.natOpClass 74 = 0
  elim14 : G.1.eliminator 74 = false
  plain16 : G.1.natOpClass 75 = 0
  elim16 : G.1.eliminator 75 = false
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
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

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h73 (s : Reads G) : Core.Check G.1 G.2 e4353 e1 :=
  baseFull (.check_app e32 e4352 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h75 (s : Reads G) : Core.Check G.1 G.2 e4354 e9 :=
  baseFull (.check_app e75 e4353 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h77 (s : Reads G) : Core.Check G.1 G.2 e78 e9 :=
  baseFull (.check_pi e1 e77 e4354 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e77 0 (by decide)) (h1 s) (.inl rfl) (h75 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h84 (s : Reads G) : Core.Check G.1 G.2 e106 e105 :=
  baseFull (.check_const 958 0 0 [] e105 e105 rfl s.c13 (by lv) ⟨by decide, by decide⟩)

private theorem h101 (s : Reads G) : Core.Check G.1 G.2 e107 e4375 :=
  baseFull (.check_app e106 e74 e105 e1 e104 e1 e4375 (h84 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e104 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h110 (s : Reads G) : Core.Check G.1 G.2 e4368 e4378 :=
  baseFull (.check_app e107 e4352 e4375 e1 e4374 e1 e4378 (h101 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e4374 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h112 (s : Reads G) : Core.Check G.1 G.2 e112 e111 :=
  baseFull (.check_const 945 0 0 [] e111 e111 rfl s.c18 (by lv) ⟨by decide, by decide⟩)

private theorem h113 (s : Reads G) : Core.Check G.1 G.2 e4369 e4376 :=
  baseFull (.check_app e112 e4352 e111 e1 e110 e1 e4376 (h112 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e110 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h115 (s : Reads G) : Core.Check G.1 G.2 e4370 e4377 :=
  baseFull (.check_app e4368 e4369 e4378 e4376 e4377 e4376 e4377 (h110 s) (.inl rfl) (h113 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4369] rfl e4377 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h121 (s : Reads G) : Core.Check G.1 G.2 e115 e4380 :=
  baseFull (.check_lam e1 e114 e4370 e4377 e4379 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e114 0 (by decide)) (h1 s) (.inl rfl) (h115 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h129 (s : Reads G) : Core.Red G.1 G.2 e86 e4383 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e85 e82 e4383 rfl s.plain14 s.elim14 s.v14 s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h130 (s : Reads G) : Core.Red G.1 G.2 e87 e4384 :=
  baseFull (.red_app e86 e4383 e1 (h129 s) ⟨by decide, by decide⟩)

private theorem h131 (s : Reads G) : Core.Red G.1 G.2 e97 e4385 :=
  baseFull (.red_app e87 e4384 e96 (h130 s) ⟨by decide, by decide⟩)

private theorem h132 (s : Reads G) : Core.Red G.1 G.2 e4372 e4386 :=
  baseFull (.red_app e97 e4385 e4371 (h131 s) ⟨by decide, by decide⟩)

private theorem h133 (s : Reads G) : Core.Red G.1 G.2 e4377 e4387 :=
  baseFull (.red_app e4372 e4386 e4353 (h132 s) ⟨by decide, by decide⟩)

private theorem h137 (s : Reads G) : Core.Red G.1 G.2 e17 e4389 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e16 e13 e4389 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h138 (s : Reads G) : Core.Red G.1 G.2 e18 e4390 :=
  baseFull (.red_app e17 e4389 e1 (h137 s) ⟨by decide, by decide⟩)

private theorem h139 (s : Reads G) : Core.Red G.1 G.2 e41 e4391 :=
  baseFull (.red_app e18 e4390 e40 (h138 s) ⟨by decide, by decide⟩)

private theorem h140 (s : Reads G) : Core.Red G.1 G.2 e75 e4392 :=
  baseFull (.red_app e41 e4391 e74 (h139 s) ⟨by decide, by decide⟩)

private theorem h141 (s : Reads G) : Core.Red G.1 G.2 e4354 e4393 :=
  baseFull (.red_app e75 e4392 e4353 (h140 s) ⟨by decide, by decide⟩)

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

private theorem h152 (s : Reads G) : Core.Red G.1 G.2 e4393 e4398 :=
  baseFull (.red_app e4392 e4397 e4353 (h151 s) ⟨by decide, by decide⟩)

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

private theorem h165 (s : Reads G) : Core.Red G.1 G.2 e4387 e4403 :=
  baseFull (.red_app e4386 e4402 e4353 (h164 s) ⟨by decide, by decide⟩)

private theorem h167 (s : Reads G) : Core.Red G.1 G.2 e96 e95 :=
  baseFull (.red_delta 75 0 0 [] e95 e89 e95 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h173 (s : Reads G) : Core.Red G.1 G.2 e4401 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e96 e95 e30 (.inr (h167 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h174 (s : Reads G) : Core.Red G.1 G.2 e4402 e4404 :=
  baseFull (.red_app e4401 e30 e4371 (h173 s) ⟨by decide, by decide⟩)

private theorem h175 (s : Reads G) : Core.Red G.1 G.2 e4403 e4405 :=
  baseFull (.red_app e4402 e4404 e4353 (h174 s) ⟨by decide, by decide⟩)

private theorem h177 (s : Reads G) : Core.Red G.1 G.2 e40 e39 :=
  baseFull (.red_delta 80 0 0 [] e39 e20 e39 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h183 (s : Reads G) : Core.Red G.1 G.2 e4396 e38 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e40 e39 e38 (.inr (h177 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e38],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e38],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h184 (s : Reads G) : Core.Red G.1 G.2 e4397 e4406 :=
  baseFull (.red_app e4396 e38 e74 (h183 s) ⟨by decide, by decide⟩)

private theorem h185 (s : Reads G) : Core.Red G.1 G.2 e4398 e4407 :=
  baseFull (.red_app e4397 e4406 e4353 (h184 s) ⟨by decide, by decide⟩)

private theorem h187 (s : Reads G) : Core.Red G.1 G.2 e38 e37 :=
  baseFull (.red_delta 70 0 0 [] e37 e29 e37 rfl s.plain6 s.elim6 s.v6 s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h188 (s : Reads G) : Core.Red G.1 G.2 e4406 e4408 :=
  baseFull (.red_app e38 e37 e74 (h187 s) ⟨by decide, by decide⟩)

private theorem h189 (s : Reads G) : Core.Red G.1 G.2 e4407 e4409 :=
  baseFull (.red_app e4406 e4408 e4353 (h188 s) ⟨by decide, by decide⟩)

private theorem h196 (s : Reads G) : Core.Red G.1 G.2 e4408 e4411 :=
  baseFull (.red_beta e1 e36 e74 e4411 (by exact plugCorrect [e74] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h197 (s : Reads G) : Core.Red G.1 G.2 e4409 e4412 :=
  baseFull (.red_app e4408 e4411 e4353 (h196 s) ⟨by decide, by decide⟩)

private theorem h202 (s : Reads G) : Core.Red G.1 G.2 e4412 e4405 :=
  baseFull (.red_beta e1 e4410 e4353 e4405 (by exact plugCorrect [e4353] rfl e4410 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h203 (s : Reads G) : Core.Red G.1 G.2 e4409 e4405 :=
  baseFull (.red_trans e4409 e4412 e4405 (h197 s) (h202 s) ⟨by decide, by decide⟩)

private theorem h208 (s : Reads G) : Core.DefEq G.1 G.2 e4409 e4405 true :=
  baseFull (.defeq_red e4409 e4405 e4405 true true false (h203 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4371,e4353]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h209 (s : Reads G) : Core.DefEq G.1 G.2 e4407 e4405 true :=
  baseFull (.defeq_red e4407 e4409 e4405 true true true (h189 s) (fun _ => h208 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h210 (s : Reads G) : Core.DefEq G.1 G.2 e4398 e4405 true :=
  baseFull (.defeq_red e4398 e4407 e4405 true true true (h185 s) (fun _ => h209 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h211 (s : Reads G) : Core.DefEq G.1 G.2 e4405 e4398 true :=
  baseFull (.defeq_symm e4405 e4398 true true (h210 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h212 (s : Reads G) : Core.DefEq G.1 G.2 e4403 e4398 true :=
  baseFull (.defeq_red e4403 e4405 e4398 true true true (h175 s) (fun _ => h211 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h213 (s : Reads G) : Core.DefEq G.1 G.2 e4387 e4398 true :=
  baseFull (.defeq_red e4387 e4403 e4398 true true true (h165 s) (fun _ => h212 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h214 (s : Reads G) : Core.DefEq G.1 G.2 e4398 e4387 true :=
  baseFull (.defeq_symm e4398 e4387 true true (h213 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h215 (s : Reads G) : Core.DefEq G.1 G.2 e4393 e4387 true :=
  baseFull (.defeq_red e4393 e4398 e4387 true true true (h152 s) (fun _ => h214 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h216 (s : Reads G) : Core.DefEq G.1 G.2 e4354 e4387 true :=
  baseFull (.defeq_red e4354 e4393 e4387 true true true (h141 s) (fun _ => h215 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h217 (s : Reads G) : Core.DefEq G.1 G.2 e4387 e4354 true :=
  baseFull (.defeq_symm e4387 e4354 true true (h216 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h218 (s : Reads G) : Core.DefEq G.1 G.2 e4377 e4354 true :=
  baseFull (.defeq_red e4377 e4387 e4354 true true true (h133 s) (fun _ => h217 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h219 (s : Reads G) : Core.DefEq G.1 G.2 e4380 e78 true :=
  baseFull (.defeq_pi e1 e1 e4379 e77 e4377 e4354 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e4379 0 (by decide)) (by exact plugCorrect [e4352] rfl e77 0 (by decide)) (fun _ => h218 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e78
def declValue : Expr := e115
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_lt_succ"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h77 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h121 s,.inr (relax (h219 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 958 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ_le_succ")
  | 945 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero_le")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1100).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1100)) := by decide

end VLean.TermAdmission.StringRealNatZero_lt_succ
