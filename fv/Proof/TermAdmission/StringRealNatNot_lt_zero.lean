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

namespace VLean.TermAdmission.StringRealNatNot_lt_zero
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
private abbrev e123 : Expr := (Expr.pi e9 e9)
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
private abbrev e14 : Expr := (Expr.proj 76 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 77 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e38 : Expr := (Expr.const 70 [])
private abbrev e39 : Expr := (Expr.app e27 e38)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e33 : Expr := (Expr.app e32 e7)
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
private abbrev e191 : Expr := (Expr.pi e5 e190)
private abbrev e192 : Expr := (Expr.lam e9 e191)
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
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4381 : Expr := (Expr.app e88 e5)
private abbrev e4382 : Expr := (Expr.lam e4381 e83)
private abbrev e4383 : Expr := (Expr.lam e0 e4382)
private abbrev e4384 : Expr := (Expr.app e4383 e1)
private abbrev e4385 : Expr := (Expr.app e4384 e96)
private abbrev e4388 : Expr := (Expr.lam e4355 e14)
private abbrev e4389 : Expr := (Expr.lam e0 e4388)
private abbrev e4390 : Expr := (Expr.app e4389 e1)
private abbrev e4391 : Expr := (Expr.app e4390 e40)
private abbrev e4394 : Expr := (Expr.lam e20 e14)
private abbrev e4395 : Expr := (Expr.app e4394 e40)
private abbrev e4396 : Expr := (Expr.proj 76 0 e40)
private abbrev e4399 : Expr := (Expr.lam e89 e83)
private abbrev e4400 : Expr := (Expr.app e4399 e96)
private abbrev e4401 : Expr := (Expr.proj 71 0 e96)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e5229 : Expr := (Expr.app e41 e4352)
private abbrev e5230 : Expr := (Expr.app e5229 e74)
private abbrev e5231 : Expr := (Expr.app e193 e5230)
private abbrev e388 : Expr := (Expr.app e41 e5)
private abbrev e389 : Expr := (Expr.app e388 e74)
private abbrev e390 : Expr := (Expr.app e193 e389)
private abbrev e391 : Expr := (Expr.pi e1 e390)
private abbrev e396 : Expr := (Expr.const 990 [])
private abbrev e4353 : Expr := (Expr.app e32 e4352)
private abbrev e5233 : Expr := (Expr.app e97 e4353)
private abbrev e5234 : Expr := (Expr.app e5233 e74)
private abbrev e5235 : Expr := (Expr.pi e5234 e190)
private abbrev e5232 : Expr := (Expr.app e396 e4352)
private abbrev e397 : Expr := (Expr.app e396 e5)
private abbrev e398 : Expr := (Expr.lam e1 e397)
private abbrev e5236 : Expr := (Expr.app e192 e5230)
private abbrev e5237 : Expr := (Expr.pi e5230 e190)
private abbrev e5238 : Expr := (Expr.app e4391 e4352)
private abbrev e5239 : Expr := (Expr.app e5238 e74)
private abbrev e5240 : Expr := (Expr.app e4385 e4353)
private abbrev e5241 : Expr := (Expr.app e5240 e74)
private abbrev e5242 : Expr := (Expr.app e4401 e4353)
private abbrev e5243 : Expr := (Expr.app e5242 e74)
private abbrev e5244 : Expr := (Expr.app e4396 e4352)
private abbrev e5245 : Expr := (Expr.app e5244 e74)
private abbrev e5246 : Expr := (Expr.app e38 e4352)
private abbrev e5247 : Expr := (Expr.app e5246 e74)
private abbrev e5248 : Expr := (Expr.app e30 e4353)
private abbrev e5249 : Expr := (Expr.app e5248 e74)
private abbrev e5250 : Expr := (Expr.app e37 e4352)
private abbrev e5251 : Expr := (Expr.app e5250 e74)
private abbrev e5252 : Expr := (Expr.app e5248 e5)
private abbrev e5253 : Expr := (Expr.lam e1 e5252)
private abbrev e5254 : Expr := (Expr.app e5253 e74)
private abbrev e5255 : Expr := (Expr.fvar 1 e5230)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c6 : G.1.constType 70 0 e29 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c28 : G.1.constType 155 0 e123 0
  c35 : G.1.constType 990 0 e395 0
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v6 : G.1.constValue 70 e37 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v28 : G.1.constValue 155 e192 0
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
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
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

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h129 (s : Reads G) : Core.Red G.1 G.2 e86 e4383 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e85 e82 e4383 rfl s.plain14 s.elim14 s.v14 s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h130 (s : Reads G) : Core.Red G.1 G.2 e87 e4384 :=
  baseFull (.red_app e86 e4383 e1 (h129 s) ⟨by decide, by decide⟩)

private theorem h131 (s : Reads G) : Core.Red G.1 G.2 e97 e4385 :=
  baseFull (.red_app e87 e4384 e96 (h130 s) ⟨by decide, by decide⟩)

private theorem h137 (s : Reads G) : Core.Red G.1 G.2 e17 e4389 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e16 e13 e4389 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h138 (s : Reads G) : Core.Red G.1 G.2 e18 e4390 :=
  baseFull (.red_app e17 e4389 e1 (h137 s) ⟨by decide, by decide⟩)

private theorem h139 (s : Reads G) : Core.Red G.1 G.2 e41 e4391 :=
  baseFull (.red_app e18 e4390 e40 (h138 s) ⟨by decide, by decide⟩)

private theorem h144 (s : Reads G) : Core.Red G.1 G.2 e4390 e4394 :=
  baseFull (.red_beta e0 e4388 e1 e4394 (by exact plugCorrect [e1] rfl e4388 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h145 (s : Reads G) : Core.Red G.1 G.2 e4391 e4395 :=
  baseFull (.red_app e4390 e4394 e40 (h144 s) ⟨by decide, by decide⟩)

private theorem h149 (s : Reads G) : Core.Red G.1 G.2 e4395 e4396 :=
  baseFull (.red_beta e20 e14 e40 e4396 (by exact plugCorrect [e40] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h150 (s : Reads G) : Core.Red G.1 G.2 e4391 e4396 :=
  baseFull (.red_trans e4391 e4395 e4396 (h145 s) (h149 s) ⟨by decide, by decide⟩)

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

private theorem h177 (s : Reads G) : Core.Red G.1 G.2 e40 e39 :=
  baseFull (.red_delta 80 0 0 [] e39 e20 e39 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h183 (s : Reads G) : Core.Red G.1 G.2 e4396 e38 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e40 e39 e38 (.inr (h177 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e38],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e38],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h187 (s : Reads G) : Core.Red G.1 G.2 e38 e37 :=
  baseFull (.red_delta 70 0 0 [] e37 e29 e37 rfl s.plain6 s.elim6 s.v6 s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h2722 (s : Reads G) : Core.Check G.1 G.2 e5229 e28 :=
  baseFull (.check_app e41 e4352 e29 e1 e28 e1 e28 (h35 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2724 (s : Reads G) : Core.Check G.1 G.2 e5230 e9 :=
  baseFull (.check_app e5229 e74 e28 e1 e9 e1 e9 (h2722 s) (.inl rfl) (h66 s) (fun h => (h rfl).elim) (by exact plugCorrect [e74] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2726 (s : Reads G) : Core.Check G.1 G.2 e5231 e9 :=
  baseFull (.check_app e193 e5230 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h2724 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5230] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2727 (s : Reads G) : Core.Check G.1 G.2 e391 e9 :=
  baseFull (.check_pi e1 e390 e5231 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e390 0 (by decide)) (h1 s) (.inl rfl) (h2726 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2731 (s : Reads G) : Core.Check G.1 G.2 e396 e395 :=
  baseFull (.check_const 990 0 0 [] e395 e395 rfl s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h2737 (s : Reads G) : Core.Check G.1 G.2 e5232 e5235 :=
  baseFull (.check_app e396 e4352 e395 e1 e394 e1 e5235 (h2731 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2744 (s : Reads G) : Core.Check G.1 G.2 e398 e395 :=
  baseFull (.check_lam e1 e397 e5232 e5235 e394 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e397 0 (by decide)) (h1 s) (.inl rfl) (h2737 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2746 (s : Reads G) : Core.Red G.1 G.2 e193 e192 :=
  baseFull (.red_delta 155 0 0 [] e192 e123 e192 rfl s.plain28 s.elim28 s.v28 s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h2747 (s : Reads G) : Core.Red G.1 G.2 e5231 e5236 :=
  baseFull (.red_app e193 e192 e5230 (h2746 s) ⟨by decide, by decide⟩)

private theorem h2752 (s : Reads G) : Core.Red G.1 G.2 e5236 e5237 :=
  baseFull (.red_beta e9 e191 e5230 e5237 (by exact plugCorrect [e5230] rfl e191 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2753 (s : Reads G) : Core.Red G.1 G.2 e5229 e5238 :=
  baseFull (.red_app e41 e4391 e4352 (h139 s) ⟨by decide, by decide⟩)

private theorem h2754 (s : Reads G) : Core.Red G.1 G.2 e5230 e5239 :=
  baseFull (.red_app e5229 e5238 e74 (h2753 s) ⟨by decide, by decide⟩)

private theorem h2755 (s : Reads G) : Core.Red G.1 G.2 e5233 e5240 :=
  baseFull (.red_app e97 e4385 e4353 (h131 s) ⟨by decide, by decide⟩)

private theorem h2756 (s : Reads G) : Core.Red G.1 G.2 e5234 e5241 :=
  baseFull (.red_app e5233 e5240 e74 (h2755 s) ⟨by decide, by decide⟩)

private theorem h2757 (s : Reads G) : Core.Red G.1 G.2 e5240 e5242 :=
  baseFull (.red_app e4385 e4401 e4353 (h163 s) ⟨by decide, by decide⟩)

private theorem h2758 (s : Reads G) : Core.Red G.1 G.2 e5241 e5243 :=
  baseFull (.red_app e5240 e5242 e74 (h2757 s) ⟨by decide, by decide⟩)

private theorem h2759 (s : Reads G) : Core.Red G.1 G.2 e5238 e5244 :=
  baseFull (.red_app e4391 e4396 e4352 (h150 s) ⟨by decide, by decide⟩)

private theorem h2760 (s : Reads G) : Core.Red G.1 G.2 e5239 e5245 :=
  baseFull (.red_app e5238 e5244 e74 (h2759 s) ⟨by decide, by decide⟩)

private theorem h2761 (s : Reads G) : Core.Red G.1 G.2 e5244 e5246 :=
  baseFull (.red_app e4396 e38 e4352 (h183 s) ⟨by decide, by decide⟩)

private theorem h2762 (s : Reads G) : Core.Red G.1 G.2 e5245 e5247 :=
  baseFull (.red_app e5244 e5246 e74 (h2761 s) ⟨by decide, by decide⟩)

private theorem h2763 (s : Reads G) : Core.Red G.1 G.2 e5242 e5248 :=
  baseFull (.red_app e4401 e30 e4353 (h173 s) ⟨by decide, by decide⟩)

private theorem h2764 (s : Reads G) : Core.Red G.1 G.2 e5243 e5249 :=
  baseFull (.red_app e5242 e5248 e74 (h2763 s) ⟨by decide, by decide⟩)

private theorem h2765 (s : Reads G) : Core.Red G.1 G.2 e5246 e5250 :=
  baseFull (.red_app e38 e37 e4352 (h187 s) ⟨by decide, by decide⟩)

private theorem h2766 (s : Reads G) : Core.Red G.1 G.2 e5247 e5251 :=
  baseFull (.red_app e5246 e5250 e74 (h2765 s) ⟨by decide, by decide⟩)

private theorem h2772 (s : Reads G) : Core.Red G.1 G.2 e5250 e5253 :=
  baseFull (.red_beta e1 e36 e4352 e5253 (by exact plugCorrect [e4352] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2773 (s : Reads G) : Core.Red G.1 G.2 e5251 e5254 :=
  baseFull (.red_app e5250 e5253 e74 (h2772 s) ⟨by decide, by decide⟩)

private theorem h2777 (s : Reads G) : Core.Red G.1 G.2 e5254 e5249 :=
  baseFull (.red_beta e1 e5252 e74 e5249 (by exact plugCorrect [e74] rfl e5252 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2778 (s : Reads G) : Core.Red G.1 G.2 e5251 e5249 :=
  baseFull (.red_trans e5251 e5254 e5249 (h2773 s) (h2777 s) ⟨by decide, by decide⟩)

private theorem h2782 (s : Reads G) : Core.DefEq G.1 G.2 e5251 e5249 true :=
  baseFull (.defeq_red e5251 e5249 e5249 true true false (h2778 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4353,e74]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2783 (s : Reads G) : Core.DefEq G.1 G.2 e5247 e5249 true :=
  baseFull (.defeq_red e5247 e5251 e5249 true true true (h2766 s) (fun _ => h2782 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2784 (s : Reads G) : Core.DefEq G.1 G.2 e5249 e5247 true :=
  baseFull (.defeq_symm e5249 e5247 true true (h2783 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2785 (s : Reads G) : Core.DefEq G.1 G.2 e5243 e5247 true :=
  baseFull (.defeq_red e5243 e5249 e5247 true true true (h2764 s) (fun _ => h2784 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2786 (s : Reads G) : Core.DefEq G.1 G.2 e5247 e5243 true :=
  baseFull (.defeq_symm e5247 e5243 true true (h2785 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2787 (s : Reads G) : Core.DefEq G.1 G.2 e5245 e5243 true :=
  baseFull (.defeq_red e5245 e5247 e5243 true true true (h2762 s) (fun _ => h2786 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2788 (s : Reads G) : Core.DefEq G.1 G.2 e5239 e5243 true :=
  baseFull (.defeq_red e5239 e5245 e5243 true true true (h2760 s) (fun _ => h2787 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2789 (s : Reads G) : Core.DefEq G.1 G.2 e5243 e5239 true :=
  baseFull (.defeq_symm e5243 e5239 true true (h2788 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2790 (s : Reads G) : Core.DefEq G.1 G.2 e5241 e5239 true :=
  baseFull (.defeq_red e5241 e5243 e5239 true true true (h2758 s) (fun _ => h2789 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2791 (s : Reads G) : Core.DefEq G.1 G.2 e5234 e5239 true :=
  baseFull (.defeq_red e5234 e5241 e5239 true true true (h2756 s) (fun _ => h2790 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2792 (s : Reads G) : Core.DefEq G.1 G.2 e5239 e5234 true :=
  baseFull (.defeq_symm e5239 e5234 true true (h2791 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2793 (s : Reads G) : Core.DefEq G.1 G.2 e5230 e5234 true :=
  baseFull (.defeq_red e5230 e5239 e5234 true true true (h2754 s) (fun _ => h2792 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2795 (s : Reads G) : Core.DefEq G.1 G.2 e5237 e5235 true :=
  baseFull (.defeq_pi e5230 e5234 e190 e190 e190 e190 1 true true (fun _ => h2793 s) (by decide) (by decide) (by exact plugCorrect [e5255] rfl e190 0 (by decide)) (by exact plugCorrect [e5255] rfl e190 0 (by decide)) (fun h => (h rfl).elim) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2796 (s : Reads G) : Core.DefEq G.1 G.2 e5236 e5235 true :=
  baseFull (.defeq_red e5236 e5237 e5235 true true true (h2752 s) (fun _ => h2795 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2797 (s : Reads G) : Core.DefEq G.1 G.2 e5231 e5235 true :=
  baseFull (.defeq_red e5231 e5236 e5235 true true true (h2747 s) (fun _ => h2796 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2798 (s : Reads G) : Core.DefEq G.1 G.2 e5235 e5231 true :=
  baseFull (.defeq_symm e5235 e5231 true true (h2797 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2799 (s : Reads G) : Core.DefEq G.1 G.2 e395 e391 true :=
  baseFull (.defeq_pi e1 e1 e394 e390 e5235 e5231 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e394 0 (by decide)) (by exact plugCorrect [e4352] rfl e390 0 (by decide)) (fun _ => h2798 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e391
def declValue : Expr := e398
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_lt_zero"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h2727 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h2744 s,.inr (relax (h2799 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 990 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "not_succ_le_zero")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1121).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1121)) := by decide

end VLean.TermAdmission.StringRealNatNot_lt_zero
