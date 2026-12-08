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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatModCoreGo_ltMatch_1_1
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
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e89 : Expr := (Expr.app e88 e1)
private abbrev e117 : Expr := (Expr.const 162 [])
private abbrev e118 : Expr := (Expr.app e117 e5)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e120 : Expr := (Expr.pi e118 e119)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e122 : Expr := (Expr.const 15 [])
private abbrev e201 : Expr := (Expr.const 159 [])
private abbrev e202 : Expr := (Expr.app e201 e5)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e203 : Expr := (Expr.app e202 e127)
private abbrev e209 : Expr := (Expr.const 163 [])
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e210 : Expr := (Expr.app e209 e132)
private abbrev e211 : Expr := (Expr.app e210 e7)
private abbrev e212 : Expr := (Expr.app e211 e5)
private abbrev e213 : Expr := (Expr.app e127 e212)
private abbrev e214 : Expr := (Expr.pi e203 e213)
private abbrev e215 : Expr := (Expr.pi e122 e214)
private abbrev e216 : Expr := (Expr.app e8 e7)
private abbrev e217 : Expr := (Expr.pi e215 e216)
private abbrev e218 : Expr := (Expr.pi e121 e217)
private abbrev e219 : Expr := (Expr.pi e120 e218)
private abbrev e220 : Expr := (Expr.pi e9 e219)
private abbrev e116 : Expr := (Expr.pi e9 e0)
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e124 : Expr := (Expr.pi e122 e123)
private abbrev e125 : Expr := (Expr.pi e9 e119)
private abbrev e126 : Expr := (Expr.pi e122 e125)
private abbrev e128 : Expr := (Expr.const 16 [])
private abbrev e129 : Expr := (Expr.app e127 e128)
private abbrev e130 : Expr := (Expr.app e129 e5)
private abbrev e131 : Expr := (Expr.pi e9 e130)
private abbrev e133 : Expr := (Expr.const 17 [])
private abbrev e134 : Expr := (Expr.app e132 e133)
private abbrev e135 : Expr := (Expr.app e134 e5)
private abbrev e136 : Expr := (Expr.pi e9 e135)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e139 : Expr := (Expr.pi e136 e138)
private abbrev e140 : Expr := (Expr.pi e131 e139)
private abbrev e141 : Expr := (Expr.pi e9 e140)
private abbrev e142 : Expr := (Expr.pi e122 e141)
private abbrev e143 : Expr := (Expr.pi e126 e142)
private abbrev e144 : Expr := (Expr.pi e122 e119)
private abbrev e145 : Expr := (Expr.app e7 e128)
private abbrev e146 : Expr := (Expr.app e8 e133)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e148 : Expr := (Expr.pi e146 e147)
private abbrev e149 : Expr := (Expr.pi e145 e148)
private abbrev e150 : Expr := (Expr.pi e122 e149)
private abbrev e151 : Expr := (Expr.pi e144 e150)
private abbrev e204 : Expr := (Expr.app e202 e7)
private abbrev e205 : Expr := (Expr.app e117 e8)
private abbrev e206 : Expr := (Expr.pi e204 e205)
private abbrev e207 : Expr := (Expr.pi e122 e206)
private abbrev e208 : Expr := (Expr.pi e9 e207)
private abbrev e83 : Expr := (Expr.proj 71 0 e5)
private abbrev e84 : Expr := (Expr.lam e80 e83)
private abbrev e85 : Expr := (Expr.lam e2 e84)
private abbrev e93 : Expr := (Expr.const 72 [Level.zero])
private abbrev e94 : Expr := (Expr.app e93 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e95 : Expr := (Expr.app e94 e30)
private abbrev e184 : Expr := (Expr.const 158 [(Level.succ Level.zero)])
private abbrev e185 : Expr := (Expr.lam e9 e9)
private abbrev e186 : Expr := (Expr.lam e122 e185)
private abbrev e187 : Expr := (Expr.app e184 e186)
private abbrev e188 : Expr := (Expr.app e187 e7)
private abbrev e189 : Expr := (Expr.app e188 e5)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e194 : Expr := (Expr.app e193 e5)
private abbrev e195 : Expr := (Expr.lam e9 e194)
private abbrev e196 : Expr := (Expr.app e189 e195)
private abbrev e197 : Expr := (Expr.lam e9 e5)
private abbrev e198 : Expr := (Expr.app e196 e197)
private abbrev e199 : Expr := (Expr.lam e9 e198)
private abbrev e200 : Expr := (Expr.lam e122 e199)
private abbrev e168 : Expr := (Expr.const 157 [(Level.param 0)])
private abbrev e169 : Expr := (Expr.bvar 5)
private abbrev e170 : Expr := (Expr.app e169 e5)
private abbrev e171 : Expr := (Expr.app e170 e127)
private abbrev e172 : Expr := (Expr.lam e122 e171)
private abbrev e173 : Expr := (Expr.app e168 e172)
private abbrev e174 : Expr := (Expr.app e173 e127)
private abbrev e175 : Expr := (Expr.app e7 e8)
private abbrev e176 : Expr := (Expr.app e174 e175)
private abbrev e177 : Expr := (Expr.app e5 e8)
private abbrev e178 : Expr := (Expr.app e176 e177)
private abbrev e179 : Expr := (Expr.lam e136 e178)
private abbrev e180 : Expr := (Expr.lam e131 e179)
private abbrev e181 : Expr := (Expr.lam e9 e180)
private abbrev e182 : Expr := (Expr.lam e122 e181)
private abbrev e183 : Expr := (Expr.lam e126 e182)
private abbrev e159 : Expr := (Expr.const 18 [(Level.param 0)])
private abbrev e160 : Expr := (Expr.app e159 e127)
private abbrev e161 : Expr := (Expr.app e160 e7)
private abbrev e162 : Expr := (Expr.app e161 e5)
private abbrev e163 : Expr := (Expr.app e162 e8)
private abbrev e164 : Expr := (Expr.lam e146 e163)
private abbrev e165 : Expr := (Expr.lam e145 e164)
private abbrev e166 : Expr := (Expr.lam e122 e165)
private abbrev e167 : Expr := (Expr.lam e144 e166)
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
private abbrev e4568 : Expr := (Expr.app e200 e133)
private abbrev e316 : Expr := (Expr.app e201 e133)
private abbrev e4570 : Expr := (Expr.app e187 e133)
private abbrev e4571 : Expr := (Expr.app e4570 e5)
private abbrev e4572 : Expr := (Expr.app e4571 e195)
private abbrev e4573 : Expr := (Expr.app e4572 e197)
private abbrev e4574 : Expr := (Expr.lam e9 e4573)
private abbrev e4583 : Expr := (Expr.pi e122 e116)
private abbrev e4584 : Expr := (Expr.const 157 [(Level.succ Level.zero)])
private abbrev e4585 : Expr := (Expr.app e4584 e172)
private abbrev e4586 : Expr := (Expr.app e4585 e127)
private abbrev e4587 : Expr := (Expr.app e4586 e175)
private abbrev e4588 : Expr := (Expr.app e4587 e177)
private abbrev e4589 : Expr := (Expr.lam e136 e4588)
private abbrev e4590 : Expr := (Expr.lam e131 e4589)
private abbrev e4591 : Expr := (Expr.lam e9 e4590)
private abbrev e4592 : Expr := (Expr.lam e122 e4591)
private abbrev e4593 : Expr := (Expr.lam e4583 e4592)
private abbrev e4594 : Expr := (Expr.app e4593 e186)
private abbrev e4595 : Expr := (Expr.app e4594 e133)
private abbrev e4599 : Expr := (Expr.app e186 e128)
private abbrev e4600 : Expr := (Expr.app e4599 e5)
private abbrev e4601 : Expr := (Expr.pi e9 e4600)
private abbrev e4602 : Expr := (Expr.app e186 e133)
private abbrev e4603 : Expr := (Expr.app e4602 e5)
private abbrev e4604 : Expr := (Expr.pi e9 e4603)
private abbrev e4605 : Expr := (Expr.app e186 e5)
private abbrev e4606 : Expr := (Expr.app e4605 e127)
private abbrev e4607 : Expr := (Expr.lam e122 e4606)
private abbrev e4608 : Expr := (Expr.app e4584 e4607)
private abbrev e4609 : Expr := (Expr.app e4608 e127)
private abbrev e4610 : Expr := (Expr.app e4609 e175)
private abbrev e4611 : Expr := (Expr.app e4610 e177)
private abbrev e4612 : Expr := (Expr.lam e4604 e4611)
private abbrev e4613 : Expr := (Expr.lam e4601 e4612)
private abbrev e4614 : Expr := (Expr.lam e9 e4613)
private abbrev e4615 : Expr := (Expr.lam e122 e4614)
private abbrev e4616 : Expr := (Expr.app e4615 e133)
private abbrev e4617 : Expr := (Expr.app e4608 e133)
private abbrev e4618 : Expr := (Expr.app e4617 e175)
private abbrev e4619 : Expr := (Expr.app e4618 e177)
private abbrev e4620 : Expr := (Expr.lam e4604 e4619)
private abbrev e4621 : Expr := (Expr.lam e4601 e4620)
private abbrev e4622 : Expr := (Expr.lam e9 e4621)
private abbrev e4642 : Expr := (Expr.pi e122 e0)
private abbrev e1592 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e4643 : Expr := (Expr.app e1592 e127)
private abbrev e4644 : Expr := (Expr.app e4643 e7)
private abbrev e4645 : Expr := (Expr.app e4644 e5)
private abbrev e4646 : Expr := (Expr.app e4645 e8)
private abbrev e4647 : Expr := (Expr.lam e146 e4646)
private abbrev e4648 : Expr := (Expr.lam e145 e4647)
private abbrev e4649 : Expr := (Expr.lam e122 e4648)
private abbrev e4650 : Expr := (Expr.lam e4642 e4649)
private abbrev e4693 : Expr := (Expr.app e200 e128)
private abbrev e309 : Expr := (Expr.app e201 e128)
private abbrev e4695 : Expr := (Expr.app e187 e128)
private abbrev e4696 : Expr := (Expr.app e4695 e5)
private abbrev e4697 : Expr := (Expr.app e4696 e195)
private abbrev e4698 : Expr := (Expr.app e4697 e197)
private abbrev e4699 : Expr := (Expr.lam e9 e4698)
private abbrev e4704 : Expr := (Expr.app e4594 e128)
private abbrev e4708 : Expr := (Expr.app e4615 e128)
private abbrev e4709 : Expr := (Expr.app e4608 e128)
private abbrev e4710 : Expr := (Expr.app e4709 e175)
private abbrev e4711 : Expr := (Expr.app e4710 e177)
private abbrev e4712 : Expr := (Expr.lam e4604 e4711)
private abbrev e4713 : Expr := (Expr.lam e4601 e4712)
private abbrev e4714 : Expr := (Expr.lam e9 e4713)
private abbrev e3871 : Expr := (Expr.pi e118 e9)
private abbrev e4848 : Expr := (Expr.pi e3871 e218)
private abbrev e4849 : Expr := (Expr.pi e9 e4848)
private abbrev e278 : Expr := (Expr.const 1108 [Level.zero])
private abbrev e4864 : Expr := (Expr.fvar 6 e122)
private abbrev e4865 : Expr := (Expr.app e201 e4864)
private abbrev e4874 : Expr := (Expr.pi e122 e9)
private abbrev e4875 : Expr := (Expr.pi e4874 e150)
private abbrev e290 : Expr := (Expr.const 157 [Level.zero])
private abbrev e4876 : Expr := (Expr.fvar 3 e122)
private abbrev e4877 : Expr := (Expr.app e201 e4876)
private abbrev e5256 : Expr := (Expr.app e97 e4352)
private abbrev e5281 : Expr := (Expr.app e5256 e4522)
private abbrev e5282 : Expr := (Expr.app e117 e5281)
private abbrev e5283 : Expr := (Expr.pi e5282 e9)
private abbrev e5298 : Expr := (Expr.fvar 2 e5282)
private abbrev e5299 : Expr := (Expr.fvar 2 e5283)
private abbrev e5315 : Expr := (Expr.app e202 e5281)
private abbrev e5316 : Expr := (Expr.pi e5315 e5282)
private abbrev e5317 : Expr := (Expr.pi e122 e5316)
private abbrev e5284 : Expr := (Expr.app e209 e5281)
private abbrev e5318 : Expr := (Expr.app e316 e5281)
private abbrev e5319 : Expr := (Expr.pi e5318 e5282)
private abbrev e5285 : Expr := (Expr.app e5284 e133)
private abbrev e5312 : Expr := (Expr.fvar 3 e5281)
private abbrev e5320 : Expr := (Expr.app e4385 e4352)
private abbrev e5321 : Expr := (Expr.app e5320 e4522)
private abbrev e5322 : Expr := (Expr.app e4568 e5281)
private abbrev e5323 : Expr := (Expr.app e4574 e5281)
private abbrev e5324 : Expr := (Expr.app e4570 e5281)
private abbrev e5325 : Expr := (Expr.app e5324 e195)
private abbrev e5326 : Expr := (Expr.app e5325 e197)
private abbrev e5327 : Expr := (Expr.app e4401 e4352)
private abbrev e5328 : Expr := (Expr.app e5327 e4522)
private abbrev e5329 : Expr := (Expr.app e30 e4352)
private abbrev e5330 : Expr := (Expr.app e5329 e4522)
private abbrev e5331 : Expr := (Expr.app e4595 e5281)
private abbrev e5332 : Expr := (Expr.app e5331 e195)
private abbrev e5333 : Expr := (Expr.app e5332 e197)
private abbrev e5334 : Expr := (Expr.app e4622 e5281)
private abbrev e5335 : Expr := (Expr.app e4605 e5281)
private abbrev e5336 : Expr := (Expr.lam e122 e5335)
private abbrev e5337 : Expr := (Expr.app e4584 e5336)
private abbrev e5338 : Expr := (Expr.app e5337 e133)
private abbrev e5339 : Expr := (Expr.app e7 e5281)
private abbrev e5340 : Expr := (Expr.app e5338 e5339)
private abbrev e5341 : Expr := (Expr.app e5 e5281)
private abbrev e5342 : Expr := (Expr.app e5340 e5341)
private abbrev e5343 : Expr := (Expr.lam e4604 e5342)
private abbrev e5344 : Expr := (Expr.lam e4601 e5343)
private abbrev e5345 : Expr := (Expr.app e5344 e195)
private abbrev e5346 : Expr := (Expr.app e195 e5281)
private abbrev e5347 : Expr := (Expr.app e5338 e5346)
private abbrev e5348 : Expr := (Expr.app e5347 e5341)
private abbrev e5349 : Expr := (Expr.lam e4604 e5348)
private abbrev e5350 : Expr := (Expr.app e5349 e197)
private abbrev e5351 : Expr := (Expr.app e197 e5281)
private abbrev e5352 : Expr := (Expr.app e5347 e5351)
private abbrev e5353 : Expr := (Expr.app e4650 e5336)
private abbrev e5354 : Expr := (Expr.app e5353 e133)
private abbrev e5355 : Expr := (Expr.app e5354 e5346)
private abbrev e5356 : Expr := (Expr.app e5355 e5351)
private abbrev e5357 : Expr := (Expr.app e5336 e128)
private abbrev e5358 : Expr := (Expr.app e5336 e133)
private abbrev e5359 : Expr := (Expr.app e1592 e5336)
private abbrev e5360 : Expr := (Expr.app e5359 e7)
private abbrev e5361 : Expr := (Expr.app e5360 e5)
private abbrev e5362 : Expr := (Expr.app e5361 e8)
private abbrev e5363 : Expr := (Expr.lam e5358 e5362)
private abbrev e5364 : Expr := (Expr.lam e5357 e5363)
private abbrev e5365 : Expr := (Expr.lam e122 e5364)
private abbrev e5366 : Expr := (Expr.app e5365 e133)
private abbrev e5367 : Expr := (Expr.app e5361 e133)
private abbrev e5368 : Expr := (Expr.lam e5358 e5367)
private abbrev e5369 : Expr := (Expr.lam e5357 e5368)
private abbrev e5370 : Expr := (Expr.app e5369 e5346)
private abbrev e5371 : Expr := (Expr.app e5359 e5346)
private abbrev e5372 : Expr := (Expr.app e5371 e5)
private abbrev e5373 : Expr := (Expr.app e5372 e133)
private abbrev e5374 : Expr := (Expr.lam e5358 e5373)
private abbrev e5375 : Expr := (Expr.app e5374 e5351)
private abbrev e5376 : Expr := (Expr.app e5371 e5351)
private abbrev e5377 : Expr := (Expr.app e5376 e133)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e5378 : Expr := (Expr.app e4679 e5336)
private abbrev e5379 : Expr := (Expr.app e5378 e5346)
private abbrev e5380 : Expr := (Expr.app e5379 e5351)
private abbrev e5381 : Expr := (Expr.lam e5358 e5)
private abbrev e5382 : Expr := (Expr.lam e5357 e5381)
private abbrev e5383 : Expr := (Expr.app e5382 e5346)
private abbrev e5384 : Expr := (Expr.app e5381 e5351)
private abbrev e5313 : Expr := (Expr.app e5285 e5312)
private abbrev e5314 : Expr := (Expr.app e5299 e5313)
private abbrev e5286 : Expr := (Expr.app e5285 e5)
private abbrev e5300 : Expr := (Expr.app e5299 e5286)
private abbrev e5301 : Expr := (Expr.pi e5281 e5300)
private abbrev e5289 : Expr := (Expr.app e193 e5281)
private abbrev e5389 : Expr := (Expr.app e309 e5281)
private abbrev e5390 : Expr := (Expr.pi e5389 e5282)
private abbrev e5290 : Expr := (Expr.app e5284 e128)
private abbrev e5386 : Expr := (Expr.fvar 3 e5289)
private abbrev e5391 : Expr := (Expr.app e4693 e5281)
private abbrev e5392 : Expr := (Expr.app e4699 e5281)
private abbrev e5393 : Expr := (Expr.app e4695 e5281)
private abbrev e5394 : Expr := (Expr.app e5393 e195)
private abbrev e5395 : Expr := (Expr.app e5394 e197)
private abbrev e5396 : Expr := (Expr.app e4704 e5281)
private abbrev e5397 : Expr := (Expr.app e5396 e195)
private abbrev e5398 : Expr := (Expr.app e5397 e197)
private abbrev e5399 : Expr := (Expr.app e4714 e5281)
private abbrev e5400 : Expr := (Expr.app e5337 e128)
private abbrev e5401 : Expr := (Expr.app e5400 e5339)
private abbrev e5402 : Expr := (Expr.app e5401 e5341)
private abbrev e5403 : Expr := (Expr.lam e4604 e5402)
private abbrev e5404 : Expr := (Expr.lam e4601 e5403)
private abbrev e5405 : Expr := (Expr.app e5404 e195)
private abbrev e5406 : Expr := (Expr.app e5400 e5346)
private abbrev e5407 : Expr := (Expr.app e5406 e5341)
private abbrev e5408 : Expr := (Expr.lam e4604 e5407)
private abbrev e5409 : Expr := (Expr.app e5408 e197)
private abbrev e5410 : Expr := (Expr.app e5406 e5351)
private abbrev e5411 : Expr := (Expr.app e5353 e128)
private abbrev e5412 : Expr := (Expr.app e5411 e5346)
private abbrev e5413 : Expr := (Expr.app e5412 e5351)
private abbrev e5414 : Expr := (Expr.app e5365 e128)
private abbrev e5415 : Expr := (Expr.app e5361 e128)
private abbrev e5416 : Expr := (Expr.lam e5358 e5415)
private abbrev e5417 : Expr := (Expr.lam e5357 e5416)
private abbrev e5418 : Expr := (Expr.app e5417 e5346)
private abbrev e5419 : Expr := (Expr.app e5372 e128)
private abbrev e5420 : Expr := (Expr.lam e5358 e5419)
private abbrev e5421 : Expr := (Expr.app e5420 e5351)
private abbrev e5422 : Expr := (Expr.app e5376 e128)
private abbrev e4739 : Expr := (Expr.lam e153 e7)
private abbrev e4740 : Expr := (Expr.lam e152 e4739)
private abbrev e4742 : Expr := (Expr.lam e4642 e4740)
private abbrev e5423 : Expr := (Expr.app e4742 e5336)
private abbrev e5424 : Expr := (Expr.app e5423 e5346)
private abbrev e5425 : Expr := (Expr.app e5424 e5351)
private abbrev e5426 : Expr := (Expr.lam e5358 e7)
private abbrev e5427 : Expr := (Expr.lam e5357 e5426)
private abbrev e5428 : Expr := (Expr.app e5427 e5346)
private abbrev e5429 : Expr := (Expr.lam e5358 e5346)
private abbrev e5430 : Expr := (Expr.app e5429 e5351)
private abbrev e5387 : Expr := (Expr.app e5290 e5386)
private abbrev e5388 : Expr := (Expr.app e5299 e5387)
private abbrev e5291 : Expr := (Expr.app e5290 e5)
private abbrev e5302 : Expr := (Expr.app e5299 e5291)
private abbrev e5303 : Expr := (Expr.pi e5289 e5302)
private abbrev e5308 : Expr := (Expr.fvar 3 e5282)
private abbrev e5309 : Expr := (Expr.app e5299 e5308)
private abbrev e5310 : Expr := (Expr.pi e5303 e5309)
private abbrev e5431 : Expr := (Expr.fvar 4 e5303)
private abbrev e5311 : Expr := (Expr.pi e5301 e5310)
private abbrev e5385 : Expr := (Expr.fvar 4 e5301)
private abbrev e5304 : Expr := (Expr.app e5299 e8)
private abbrev e5305 : Expr := (Expr.pi e5303 e5304)
private abbrev e5306 : Expr := (Expr.pi e5301 e5305)
private abbrev e5307 : Expr := (Expr.pi e5282 e5306)
private abbrev e5287 : Expr := (Expr.app e8 e5286)
private abbrev e5288 : Expr := (Expr.pi e5281 e5287)
private abbrev e5292 : Expr := (Expr.app e127 e5291)
private abbrev e5293 : Expr := (Expr.pi e5289 e5292)
private abbrev e5294 : Expr := (Expr.pi e5293 e147)
private abbrev e5295 : Expr := (Expr.pi e5288 e5294)
private abbrev e5296 : Expr := (Expr.pi e5282 e5295)
private abbrev e5297 : Expr := (Expr.pi e5283 e5296)
private abbrev e5257 : Expr := (Expr.app e5256 e5)
private abbrev e5258 : Expr := (Expr.app e117 e5257)
private abbrev e5259 : Expr := (Expr.pi e5258 e9)
private abbrev e5260 : Expr := (Expr.app e5256 e7)
private abbrev e5261 : Expr := (Expr.app e117 e5260)
private abbrev e5262 : Expr := (Expr.app e5256 e8)
private abbrev e5263 : Expr := (Expr.app e5256 e127)
private abbrev e5264 : Expr := (Expr.app e209 e5263)
private abbrev e5265 : Expr := (Expr.app e5264 e133)
private abbrev e5266 : Expr := (Expr.app e5265 e5)
private abbrev e5267 : Expr := (Expr.app e8 e5266)
private abbrev e5268 : Expr := (Expr.pi e5262 e5267)
private abbrev e5269 : Expr := (Expr.app e193 e5263)
private abbrev e5270 : Expr := (Expr.app e5256 e132)
private abbrev e5271 : Expr := (Expr.app e209 e5270)
private abbrev e5272 : Expr := (Expr.app e5271 e128)
private abbrev e5273 : Expr := (Expr.app e5272 e5)
private abbrev e5274 : Expr := (Expr.app e127 e5273)
private abbrev e5275 : Expr := (Expr.pi e5269 e5274)
private abbrev e5276 : Expr := (Expr.pi e5275 e147)
private abbrev e5277 : Expr := (Expr.pi e5268 e5276)
private abbrev e5278 : Expr := (Expr.pi e5261 e5277)
private abbrev e5279 : Expr := (Expr.pi e5259 e5278)
private abbrev e5280 : Expr := (Expr.pi e1 e5279)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e99 : Expr := (Expr.app e98 e5)
private abbrev e399 : Expr := (Expr.app e117 e99)
private abbrev e400 : Expr := (Expr.pi e399 e9)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e401 : Expr := (Expr.app e252 e7)
private abbrev e402 : Expr := (Expr.app e117 e401)
private abbrev e255 : Expr := (Expr.app e97 e127)
private abbrev e403 : Expr := (Expr.app e255 e8)
private abbrev e264 : Expr := (Expr.app e97 e132)
private abbrev e404 : Expr := (Expr.app e264 e127)
private abbrev e405 : Expr := (Expr.app e209 e404)
private abbrev e406 : Expr := (Expr.app e405 e133)
private abbrev e407 : Expr := (Expr.app e406 e5)
private abbrev e408 : Expr := (Expr.app e8 e407)
private abbrev e409 : Expr := (Expr.pi e403 e408)
private abbrev e410 : Expr := (Expr.app e193 e404)
private abbrev e285 : Expr := (Expr.app e97 e169)
private abbrev e411 : Expr := (Expr.app e285 e132)
private abbrev e412 : Expr := (Expr.app e209 e411)
private abbrev e413 : Expr := (Expr.app e412 e128)
private abbrev e414 : Expr := (Expr.app e413 e5)
private abbrev e415 : Expr := (Expr.app e127 e414)
private abbrev e416 : Expr := (Expr.pi e410 e415)
private abbrev e417 : Expr := (Expr.pi e416 e147)
private abbrev e418 : Expr := (Expr.pi e409 e417)
private abbrev e419 : Expr := (Expr.pi e402 e418)
private abbrev e420 : Expr := (Expr.pi e400 e419)
private abbrev e421 : Expr := (Expr.pi e1 e420)
private abbrev e422 : Expr := (Expr.pi e1 e421)
private abbrev e5470 : Expr := (Expr.app e5284 e7)
private abbrev e5471 : Expr := (Expr.app e5470 e5)
private abbrev e5528 : Expr := (Expr.app e127 e5471)
private abbrev e5529 : Expr := (Expr.pi e5315 e5528)
private abbrev e5530 : Expr := (Expr.pi e122 e5529)
private abbrev e5531 : Expr := (Expr.pi e5530 e216)
private abbrev e5532 : Expr := (Expr.pi e5282 e5531)
private abbrev e5533 : Expr := (Expr.pi e5283 e5532)
private abbrev e5466 : Expr := (Expr.app e278 e5281)
private abbrev e5489 : Expr := (Expr.app e5299 e5)
private abbrev e5490 : Expr := (Expr.lam e5282 e5489)
private abbrev e5534 : Expr := (Expr.app e5490 e5471)
private abbrev e5535 : Expr := (Expr.pi e5315 e5534)
private abbrev e5536 : Expr := (Expr.pi e122 e5535)
private abbrev e5537 : Expr := (Expr.app e5490 e7)
private abbrev e5538 : Expr := (Expr.pi e5536 e5537)
private abbrev e5539 : Expr := (Expr.pi e5282 e5538)
private abbrev e5491 : Expr := (Expr.app e5466 e5490)
private abbrev e5540 : Expr := (Expr.app e5490 e5308)
private abbrev e5541 : Expr := (Expr.pi e5536 e5540)
private abbrev e5507 : Expr := (Expr.app e5491 e5308)
private abbrev e5542 : Expr := (Expr.app e4865 e5281)
private abbrev e5550 : Expr := (Expr.app e4877 e5281)
private abbrev e5558 : Expr := (Expr.pi e5550 e5282)
private abbrev e5551 : Expr := (Expr.app e5284 e4876)
private abbrev e5555 : Expr := (Expr.fvar 4 e5550)
private abbrev e5556 : Expr := (Expr.app e5551 e5555)
private abbrev e5557 : Expr := (Expr.app e5299 e5556)
private abbrev e5552 : Expr := (Expr.app e5551 e5)
private abbrev e5553 : Expr := (Expr.app e5299 e5552)
private abbrev e5554 : Expr := (Expr.pi e5550 e5553)
private abbrev e5493 : Expr := (Expr.app e5299 e5471)
private abbrev e5494 : Expr := (Expr.pi e5315 e5493)
private abbrev e5495 : Expr := (Expr.lam e122 e5494)
private abbrev e5559 : Expr := (Expr.app e5495 e128)
private abbrev e5560 : Expr := (Expr.app e5495 e133)
private abbrev e5561 : Expr := (Expr.app e5495 e8)
private abbrev e5562 : Expr := (Expr.pi e5560 e5561)
private abbrev e5563 : Expr := (Expr.pi e5559 e5562)
private abbrev e5564 : Expr := (Expr.pi e122 e5563)
private abbrev e5496 : Expr := (Expr.app e290 e5495)
private abbrev e5565 : Expr := (Expr.app e5495 e4864)
private abbrev e5566 : Expr := (Expr.pi e5560 e5565)
private abbrev e5567 : Expr := (Expr.pi e5559 e5566)
private abbrev e5543 : Expr := (Expr.app e5496 e4864)
private abbrev e5519 : Expr := (Expr.fvar 5 e5303)
private abbrev e5568 : Expr := (Expr.fvar 6 e5389)
private abbrev e5570 : Expr := (Expr.app e5290 e5568)
private abbrev e5571 : Expr := (Expr.app e5299 e5570)
private abbrev e5569 : Expr := (Expr.app e5519 e5568)
private abbrev e5572 : Expr := (Expr.pi e5389 e5302)
private abbrev e5520 : Expr := (Expr.app e5519 e5)
private abbrev e5521 : Expr := (Expr.lam e5389 e5520)
private abbrev e5544 : Expr := (Expr.app e5543 e5521)
private abbrev e5573 : Expr := (Expr.fvar 5 e5318)
private abbrev e5575 : Expr := (Expr.app e5285 e5573)
private abbrev e5576 : Expr := (Expr.app e5299 e5575)
private abbrev e5574 : Expr := (Expr.app e5385 e5573)
private abbrev e5577 : Expr := (Expr.pi e5318 e5300)
private abbrev e5511 : Expr := (Expr.app e5385 e5)
private abbrev e5512 : Expr := (Expr.lam e5318 e5511)
private abbrev e5545 : Expr := (Expr.app e5544 e5512)
private abbrev e5578 : Expr := (Expr.app e5284 e4864)
private abbrev e5579 : Expr := (Expr.app e5578 e5)
private abbrev e5580 : Expr := (Expr.app e5299 e5579)
private abbrev e5581 : Expr := (Expr.pi e5542 e5580)
private abbrev e5548 : Expr := (Expr.fvar 7 e5542)
private abbrev e5582 : Expr := (Expr.app e5578 e5548)
private abbrev e5583 : Expr := (Expr.app e5299 e5582)
private abbrev e5549 : Expr := (Expr.app e5545 e5548)
private abbrev e5546 : Expr := (Expr.app e5545 e5)
private abbrev e5547 : Expr := (Expr.lam e5542 e5546)
private abbrev e5584 : Expr := (Expr.pi e122 e5494)
private abbrev e5497 : Expr := (Expr.app e5496 e7)
private abbrev e5522 : Expr := (Expr.app e5497 e5521)
private abbrev e5523 : Expr := (Expr.app e5522 e5512)
private abbrev e5524 : Expr := (Expr.app e5523 e5)
private abbrev e5525 : Expr := (Expr.lam e5315 e5524)
private abbrev e5526 : Expr := (Expr.lam e122 e5525)
private abbrev e5587 : Expr := (Expr.app e5490 e5556)
private abbrev e5585 : Expr := (Expr.app e5490 e5552)
private abbrev e5586 : Expr := (Expr.pi e5550 e5585)
private abbrev e5527 : Expr := (Expr.app e5507 e5526)
private abbrev e5588 : Expr := (Expr.pi e5303 e5540)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e5477 : Expr := (Expr.lam e5389 e154)
private abbrev e5498 : Expr := (Expr.app e5497 e5477)
private abbrev e5513 : Expr := (Expr.app e5498 e5512)
private abbrev e5514 : Expr := (Expr.app e5513 e5)
private abbrev e5515 : Expr := (Expr.lam e5315 e5514)
private abbrev e5516 : Expr := (Expr.lam e122 e5515)
private abbrev e5517 : Expr := (Expr.app e5507 e5516)
private abbrev e5518 : Expr := (Expr.lam e5303 e5517)
private abbrev e5589 : Expr := (Expr.pi e5301 e5588)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e5479 : Expr := (Expr.lam e5318 e281)
private abbrev e5499 : Expr := (Expr.app e5498 e5479)
private abbrev e5500 : Expr := (Expr.app e5499 e5)
private abbrev e5501 : Expr := (Expr.lam e5315 e5500)
private abbrev e5502 : Expr := (Expr.lam e122 e5501)
private abbrev e5508 : Expr := (Expr.app e5507 e5502)
private abbrev e5509 : Expr := (Expr.lam e5303 e5508)
private abbrev e5510 : Expr := (Expr.lam e5301 e5509)
private abbrev e5590 : Expr := (Expr.app e5490 e8)
private abbrev e5591 : Expr := (Expr.pi e5303 e5590)
private abbrev e5592 : Expr := (Expr.pi e5301 e5591)
private abbrev e5593 : Expr := (Expr.pi e5282 e5592)
private abbrev e5492 : Expr := (Expr.app e5491 e8)
private abbrev e5503 : Expr := (Expr.app e5492 e5502)
private abbrev e5504 : Expr := (Expr.lam e5303 e5503)
private abbrev e5505 : Expr := (Expr.lam e5301 e5504)
private abbrev e5506 : Expr := (Expr.lam e5282 e5505)
private abbrev e5467 : Expr := (Expr.lam e5282 e281)
private abbrev e5594 : Expr := (Expr.app e5467 e8)
private abbrev e5595 : Expr := (Expr.pi e5293 e5594)
private abbrev e5596 : Expr := (Expr.pi e5288 e5595)
private abbrev e5597 : Expr := (Expr.pi e5282 e5596)
private abbrev e5598 : Expr := (Expr.pi e5283 e5597)
private abbrev e5468 : Expr := (Expr.app e5466 e5467)
private abbrev e5469 : Expr := (Expr.app e5468 e8)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e5472 : Expr := (Expr.app e291 e5471)
private abbrev e5473 : Expr := (Expr.pi e5315 e5472)
private abbrev e5474 : Expr := (Expr.lam e122 e5473)
private abbrev e5475 : Expr := (Expr.app e290 e5474)
private abbrev e5476 : Expr := (Expr.app e5475 e7)
private abbrev e5478 : Expr := (Expr.app e5476 e5477)
private abbrev e5480 : Expr := (Expr.app e5478 e5479)
private abbrev e5481 : Expr := (Expr.app e5480 e5)
private abbrev e5482 : Expr := (Expr.lam e5315 e5481)
private abbrev e5483 : Expr := (Expr.lam e122 e5482)
private abbrev e5484 : Expr := (Expr.app e5469 e5483)
private abbrev e5485 : Expr := (Expr.lam e5293 e5484)
private abbrev e5486 : Expr := (Expr.lam e5288 e5485)
private abbrev e5487 : Expr := (Expr.lam e5282 e5486)
private abbrev e5488 : Expr := (Expr.lam e5283 e5487)
private abbrev e5433 : Expr := (Expr.app e117 e5270)
private abbrev e5434 : Expr := (Expr.lam e5433 e281)
private abbrev e5599 : Expr := (Expr.app e5434 e8)
private abbrev e5600 : Expr := (Expr.pi e5275 e5599)
private abbrev e5601 : Expr := (Expr.pi e5268 e5600)
private abbrev e5602 : Expr := (Expr.pi e5261 e5601)
private abbrev e5603 : Expr := (Expr.pi e5259 e5602)
private abbrev e5604 : Expr := (Expr.pi e1 e5603)
private abbrev e5432 : Expr := (Expr.app e278 e5270)
private abbrev e5435 : Expr := (Expr.app e5432 e5434)
private abbrev e5436 : Expr := (Expr.app e5435 e8)
private abbrev e5437 : Expr := (Expr.app e5256 e169)
private abbrev e5438 : Expr := (Expr.app e202 e5437)
private abbrev e5439 : Expr := (Expr.app e5256 e291)
private abbrev e5440 : Expr := (Expr.app e202 e5439)
private abbrev e293 : Expr := (Expr.bvar 8)
private abbrev e5441 : Expr := (Expr.app e5256 e293)
private abbrev e5442 : Expr := (Expr.app e209 e5441)
private abbrev e5443 : Expr := (Expr.app e5442 e7)
private abbrev e5444 : Expr := (Expr.app e5443 e5)
private abbrev e5445 : Expr := (Expr.app e291 e5444)
private abbrev e5446 : Expr := (Expr.pi e5440 e5445)
private abbrev e5447 : Expr := (Expr.lam e122 e5446)
private abbrev e5448 : Expr := (Expr.app e290 e5447)
private abbrev e5449 : Expr := (Expr.app e5448 e7)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e5450 : Expr := (Expr.app e5256 e286)
private abbrev e5451 : Expr := (Expr.app e309 e5450)
private abbrev e5452 : Expr := (Expr.lam e5451 e154)
private abbrev e5453 : Expr := (Expr.app e5449 e5452)
private abbrev e5454 : Expr := (Expr.app e316 e5450)
private abbrev e5455 : Expr := (Expr.lam e5454 e281)
private abbrev e5456 : Expr := (Expr.app e5453 e5455)
private abbrev e5457 : Expr := (Expr.app e5456 e5)
private abbrev e5458 : Expr := (Expr.lam e5438 e5457)
private abbrev e5459 : Expr := (Expr.lam e122 e5458)
private abbrev e5460 : Expr := (Expr.app e5436 e5459)
private abbrev e5461 : Expr := (Expr.lam e5275 e5460)
private abbrev e5462 : Expr := (Expr.lam e5268 e5461)
private abbrev e5463 : Expr := (Expr.lam e5261 e5462)
private abbrev e5464 : Expr := (Expr.lam e5259 e5463)
private abbrev e5465 : Expr := (Expr.lam e1 e5464)
private abbrev e424 : Expr := (Expr.app e117 e411)
private abbrev e425 : Expr := (Expr.lam e424 e281)
private abbrev e5605 : Expr := (Expr.app e425 e8)
private abbrev e5606 : Expr := (Expr.pi e416 e5605)
private abbrev e5607 : Expr := (Expr.pi e409 e5606)
private abbrev e5608 : Expr := (Expr.pi e402 e5607)
private abbrev e5609 : Expr := (Expr.pi e400 e5608)
private abbrev e5610 : Expr := (Expr.pi e1 e5609)
private abbrev e5611 : Expr := (Expr.pi e1 e5610)
private abbrev e423 : Expr := (Expr.app e278 e411)
private abbrev e426 : Expr := (Expr.app e423 e425)
private abbrev e427 : Expr := (Expr.app e426 e8)
private abbrev e310 : Expr := (Expr.app e97 e286)
private abbrev e428 : Expr := (Expr.app e310 e169)
private abbrev e429 : Expr := (Expr.app e202 e428)
private abbrev e297 : Expr := (Expr.app e97 e293)
private abbrev e430 : Expr := (Expr.app e297 e291)
private abbrev e431 : Expr := (Expr.app e202 e430)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e432 : Expr := (Expr.app e97 e298)
private abbrev e433 : Expr := (Expr.app e432 e293)
private abbrev e434 : Expr := (Expr.app e209 e433)
private abbrev e435 : Expr := (Expr.app e434 e7)
private abbrev e436 : Expr := (Expr.app e435 e5)
private abbrev e437 : Expr := (Expr.app e291 e436)
private abbrev e438 : Expr := (Expr.pi e431 e437)
private abbrev e439 : Expr := (Expr.lam e122 e438)
private abbrev e440 : Expr := (Expr.app e290 e439)
private abbrev e441 : Expr := (Expr.app e440 e7)
private abbrev e292 : Expr := (Expr.app e97 e291)
private abbrev e442 : Expr := (Expr.app e292 e286)
private abbrev e443 : Expr := (Expr.app e309 e442)
private abbrev e444 : Expr := (Expr.lam e443 e154)
private abbrev e445 : Expr := (Expr.app e441 e444)
private abbrev e446 : Expr := (Expr.app e316 e442)
private abbrev e447 : Expr := (Expr.lam e446 e281)
private abbrev e448 : Expr := (Expr.app e445 e447)
private abbrev e449 : Expr := (Expr.app e448 e5)
private abbrev e450 : Expr := (Expr.lam e429 e449)
private abbrev e451 : Expr := (Expr.lam e122 e450)
private abbrev e452 : Expr := (Expr.app e427 e451)
private abbrev e453 : Expr := (Expr.lam e416 e452)
private abbrev e454 : Expr := (Expr.lam e409 e453)
private abbrev e455 : Expr := (Expr.lam e402 e454)
private abbrev e456 : Expr := (Expr.lam e400 e455)
private abbrev e457 : Expr := (Expr.lam e1 e456)
private abbrev e458 : Expr := (Expr.lam e1 e457)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c14 : G.1.constType 74 1 e82 0
  c16 : G.1.constType 75 0 e89 0
  c19 : G.1.constType 1108 1 e220 0
  c20 : G.1.constType 162 0 e116 0
  c21 : G.1.constType 15 0 e0 0
  c22 : G.1.constType 159 0 e124 0
  c23 : G.1.constType 158 1 e143 0
  c24 : G.1.constType 16 0 e122 0
  c25 : G.1.constType 17 0 e122 0
  c26 : G.1.constType 157 1 e151 0
  c28 : G.1.constType 155 0 e123 0
  c30 : G.1.constType 163 0 e208 0
  v14 : G.1.constValue 74 e85 0
  v16 : G.1.constValue 75 e95 0
  v22 : G.1.constValue 159 e200 0
  v23 : G.1.constValue 158 e183 0
  v26 : G.1.constValue 157 e167 0
  plain7 : G.1.natOpClass 65 = 0
  elim7 : G.1.eliminator 65 = false
  plain14 : G.1.natOpClass 74 = 0
  elim14 : G.1.eliminator 74 = false
  plain16 : G.1.natOpClass 75 = 0
  elim16 : G.1.eliminator 75 = false
  plain22 : G.1.natOpClass 159 = 0
  elim22 : G.1.eliminator 159 = false
  plain23 : G.1.natOpClass 158 = 0
  elim23 : G.1.eliminator 158 = false
  plain26 : G.1.natOpClass 157 = 0
  elim26 : G.1.eliminator 157 = false
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
  bool : NatReflectsReduction.BoolColumns G
  le : NatWitnessLE.Slots G

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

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

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

private theorem h285 (s : Reads G) : Core.Check G.1 G.2 e122 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c21 (by lv) ⟨by decide, by decide⟩)

private theorem h301 (s : Reads G) : Core.Check G.1 G.2 e201 e124 :=
  baseFull (.check_const 159 0 0 [] e124 e124 rfl s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h315 (s : Reads G) : Core.Check G.1 G.2 e209 e208 :=
  baseFull (.check_const 163 0 0 [] e208 e208 rfl s.c30 (by lv) ⟨by decide, by decide⟩)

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

private theorem h713 (s : Reads G) : Core.Check G.1 G.2 e133 e122 :=
  baseFull (.check_const 17 0 0 [] e122 e122 rfl s.c25 (by lv) ⟨by decide, by decide⟩)

private theorem h727 (s : Reads G) : Core.Red G.1 G.2 e201 e200 :=
  baseFull (.red_delta 159 0 0 [] e200 e124 e200 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h728 (s : Reads G) : Core.Red G.1 G.2 e316 e4568 :=
  baseFull (.red_app e201 e200 e133 (h727 s) ⟨by decide, by decide⟩)

private theorem h741 (s : Reads G) : Core.Red G.1 G.2 e4568 e4574 :=
  baseFull (.red_beta e122 e199 e133 e4574 (by exact plugCorrect [e133] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h781 (s : Reads G) : Core.Red G.1 G.2 e184 e4593 :=
  baseFull (.red_delta 158 1 0 [(Level.succ Level.zero)] e183 e143 e4593 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h782 (s : Reads G) : Core.Red G.1 G.2 e187 e4594 :=
  baseFull (.red_app e184 e4593 e186 (h781 s) ⟨by decide, by decide⟩)

private theorem h783 (s : Reads G) : Core.Red G.1 G.2 e4570 e4595 :=
  baseFull (.red_app e187 e4594 e133 (h782 s) ⟨by decide, by decide⟩)

private theorem h823 (s : Reads G) : Core.Red G.1 G.2 e4594 e4615 :=
  baseFull (.red_beta e4583 e4592 e186 e4615 (by exact plugCorrect [e186] rfl e4592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h824 (s : Reads G) : Core.Red G.1 G.2 e4595 e4616 :=
  baseFull (.red_app e4594 e4615 e133 (h823 s) ⟨by decide, by decide⟩)

private theorem h837 (s : Reads G) : Core.Red G.1 G.2 e4616 e4622 :=
  baseFull (.red_beta e122 e4614 e133 e4622 (by exact plugCorrect [e133] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h838 (s : Reads G) : Core.Red G.1 G.2 e4595 e4622 :=
  baseFull (.red_trans e4595 e4616 e4622 (h824 s) (h837 s) ⟨by decide, by decide⟩)

private theorem h898 (s : Reads G) : Core.Red G.1 G.2 e4584 e4650 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e167 e151 e4650 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h1037 (s : Reads G) : Core.Check G.1 G.2 e128 e122 :=
  baseFull (.check_const 16 0 0 [] e122 e122 rfl s.c24 (by lv) ⟨by decide, by decide⟩)

private theorem h1048 (s : Reads G) : Core.Red G.1 G.2 e309 e4693 :=
  baseFull (.red_app e201 e200 e128 (h727 s) ⟨by decide, by decide⟩)

private theorem h1061 (s : Reads G) : Core.Red G.1 G.2 e4693 e4699 :=
  baseFull (.red_beta e122 e199 e128 e4699 (by exact plugCorrect [e128] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1069 (s : Reads G) : Core.Red G.1 G.2 e4695 e4704 :=
  baseFull (.red_app e187 e4594 e128 (h782 s) ⟨by decide, by decide⟩)

private theorem h1073 (s : Reads G) : Core.Red G.1 G.2 e4704 e4708 :=
  baseFull (.red_app e4594 e4615 e128 (h823 s) ⟨by decide, by decide⟩)

private theorem h1086 (s : Reads G) : Core.Red G.1 G.2 e4708 e4714 :=
  baseFull (.red_beta e122 e4614 e128 e4714 (by exact plugCorrect [e128] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1087 (s : Reads G) : Core.Red G.1 G.2 e4704 e4714 :=
  baseFull (.red_trans e4704 e4708 e4714 (h1073 s) (h1086 s) ⟨by decide, by decide⟩)

private theorem h1407 (s : Reads G) : Core.Check G.1 G.2 e278 e4849 :=
  baseFull (.check_const 1108 1 0 [Level.zero] e220 e4849 rfl s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h1474 (s : Reads G) : Core.Check G.1 G.2 e4864 e122 :=
  baseFull (.check_fvar 6 e122 ⟨by decide, by decide⟩)

private theorem h1476 (s : Reads G) : Core.Check G.1 G.2 e4865 e123 :=
  baseFull (.check_app e201 e4864 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1474 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4864] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1486 (s : Reads G) : Core.Check G.1 G.2 e290 e4875 :=
  baseFull (.check_const 157 1 0 [Level.zero] e151 e4875 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1501 (s : Reads G) : Core.Check G.1 G.2 e4876 e122 :=
  baseFull (.check_fvar 3 e122 ⟨by decide, by decide⟩)

private theorem h1503 (s : Reads G) : Core.Check G.1 G.2 e4877 e123 :=
  baseFull (.check_app e201 e4876 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4876] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1546 (s : Reads G) : Core.Check G.1 G.2 e309 e123 :=
  baseFull (.check_app e201 e128 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1579 (s : Reads G) : Core.Check G.1 G.2 e316 e123 :=
  baseFull (.check_app e201 e133 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2865 (s : Reads G) : Core.Check G.1 G.2 e5256 e28 :=
  baseFull (.check_app e97 e4352 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2867 (s : Reads G) : Core.Check G.1 G.2 e5281 e9 :=
  baseFull (.check_app e5256 e4522 e28 e1 e9 e1 e9 (h2865 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2869 (s : Reads G) : Core.Check G.1 G.2 e5282 e0 :=
  baseFull (.check_app e117 e5281 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2871 (s : Reads G) : Core.Check G.1 G.2 e5283 e0 :=
  baseFull (.check_pi e5282 e9 e9 e0 e0 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5298] rfl e9 0 (by decide)) (h2869 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2903 (s : Reads G) : Core.Check G.1 G.2 e5299 e5283 :=
  baseFull (.check_fvar 2 e5283 ⟨by decide, by decide⟩)

private theorem h2914 (s : Reads G) : Core.Check G.1 G.2 e5284 e5317 :=
  baseFull (.check_app e209 e5281 e208 e9 e207 e9 e5317 (h315 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2919 (s : Reads G) : Core.Check G.1 G.2 e5285 e5319 :=
  baseFull (.check_app e5284 e133 e5317 e122 e5316 e122 e5319 (h2914 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e5316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2920 (s : Reads G) : Core.Check G.1 G.2 e5312 e5281 :=
  baseFull (.check_fvar 3 e5281 ⟨by decide, by decide⟩)

private theorem h2921 (s : Reads G) : Core.Red G.1 G.2 e5256 e5320 :=
  baseFull (.red_app e97 e4385 e4352 (h131 s) ⟨by decide, by decide⟩)

private theorem h2922 (s : Reads G) : Core.Red G.1 G.2 e5281 e5321 :=
  baseFull (.red_app e5256 e5320 e4522 (h2921 s) ⟨by decide, by decide⟩)

private theorem h2923 (s : Reads G) : Core.Red G.1 G.2 e5318 e5322 :=
  baseFull (.red_app e316 e4568 e5281 (h728 s) ⟨by decide, by decide⟩)

private theorem h2924 (s : Reads G) : Core.Red G.1 G.2 e5322 e5323 :=
  baseFull (.red_app e4568 e4574 e5281 (h741 s) ⟨by decide, by decide⟩)

private theorem h2932 (s : Reads G) : Core.Red G.1 G.2 e5323 e5326 :=
  baseFull (.red_beta e9 e4573 e5281 e5326 (by exact plugCorrect [e5281] rfl e4573 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2933 (s : Reads G) : Core.Red G.1 G.2 e5322 e5326 :=
  baseFull (.red_trans e5322 e5323 e5326 (h2924 s) (h2932 s) ⟨by decide, by decide⟩)

private theorem h2934 (s : Reads G) : Core.Red G.1 G.2 e5320 e5327 :=
  baseFull (.red_app e4385 e4401 e4352 (h163 s) ⟨by decide, by decide⟩)

private theorem h2935 (s : Reads G) : Core.Red G.1 G.2 e5321 e5328 :=
  baseFull (.red_app e5320 e5327 e4522 (h2934 s) ⟨by decide, by decide⟩)

private theorem h2936 (s : Reads G) : Core.Red G.1 G.2 e5327 e5329 :=
  baseFull (.red_app e4401 e30 e4352 (h173 s) ⟨by decide, by decide⟩)

private theorem h2937 (s : Reads G) : Core.Red G.1 G.2 e5328 e5330 :=
  baseFull (.red_app e5327 e5329 e4522 (h2936 s) ⟨by decide, by decide⟩)

private theorem h2938 (s : Reads G) : Core.Red G.1 G.2 e5324 e5331 :=
  baseFull (.red_app e4570 e4595 e5281 (h783 s) ⟨by decide, by decide⟩)

private theorem h2939 (s : Reads G) : Core.Red G.1 G.2 e5325 e5332 :=
  baseFull (.red_app e5324 e5331 e195 (h2938 s) ⟨by decide, by decide⟩)

private theorem h2940 (s : Reads G) : Core.Red G.1 G.2 e5326 e5333 :=
  baseFull (.red_app e5325 e5332 e197 (h2939 s) ⟨by decide, by decide⟩)

private theorem h2941 (s : Reads G) : Core.Red G.1 G.2 e5331 e5334 :=
  baseFull (.red_app e4595 e4622 e5281 (h838 s) ⟨by decide, by decide⟩)

private theorem h2961 (s : Reads G) : Core.Red G.1 G.2 e5334 e5344 :=
  baseFull (.red_beta e9 e4621 e5281 e5344 (by exact plugCorrect [e5281] rfl e4621 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2962 (s : Reads G) : Core.Red G.1 G.2 e5331 e5344 :=
  baseFull (.red_trans e5331 e5334 e5344 (h2941 s) (h2961 s) ⟨by decide, by decide⟩)

private theorem h2963 (s : Reads G) : Core.Red G.1 G.2 e5332 e5345 :=
  baseFull (.red_app e5331 e5344 e195 (h2962 s) ⟨by decide, by decide⟩)

private theorem h2971 (s : Reads G) : Core.Red G.1 G.2 e5345 e5349 :=
  baseFull (.red_beta e4601 e5343 e195 e5349 (by exact plugCorrect [e195] rfl e5343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2972 (s : Reads G) : Core.Red G.1 G.2 e5332 e5349 :=
  baseFull (.red_trans e5332 e5345 e5349 (h2963 s) (h2971 s) ⟨by decide, by decide⟩)

private theorem h2973 (s : Reads G) : Core.Red G.1 G.2 e5333 e5350 :=
  baseFull (.red_app e5332 e5349 e197 (h2972 s) ⟨by decide, by decide⟩)

private theorem h2978 (s : Reads G) : Core.Red G.1 G.2 e5350 e5352 :=
  baseFull (.red_beta e4604 e5348 e197 e5352 (by exact plugCorrect [e197] rfl e5348 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2979 (s : Reads G) : Core.Red G.1 G.2 e5333 e5352 :=
  baseFull (.red_trans e5333 e5350 e5352 (h2973 s) (h2978 s) ⟨by decide, by decide⟩)

private theorem h2980 (s : Reads G) : Core.Red G.1 G.2 e5337 e5353 :=
  baseFull (.red_app e4584 e4650 e5336 (h898 s) ⟨by decide, by decide⟩)

private theorem h2981 (s : Reads G) : Core.Red G.1 G.2 e5338 e5354 :=
  baseFull (.red_app e5337 e5353 e133 (h2980 s) ⟨by decide, by decide⟩)

private theorem h2982 (s : Reads G) : Core.Red G.1 G.2 e5347 e5355 :=
  baseFull (.red_app e5338 e5354 e5346 (h2981 s) ⟨by decide, by decide⟩)

private theorem h2983 (s : Reads G) : Core.Red G.1 G.2 e5352 e5356 :=
  baseFull (.red_app e5347 e5355 e5351 (h2982 s) ⟨by decide, by decide⟩)

private theorem h3004 (s : Reads G) : Core.Red G.1 G.2 e5353 e5365 :=
  baseFull (.red_beta e4642 e4649 e5336 e5365 (by exact plugCorrect [e5336] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3005 (s : Reads G) : Core.Red G.1 G.2 e5354 e5366 :=
  baseFull (.red_app e5353 e5365 e133 (h3004 s) ⟨by decide, by decide⟩)

private theorem h3012 (s : Reads G) : Core.Red G.1 G.2 e5366 e5369 :=
  baseFull (.red_beta e122 e5364 e133 e5369 (by exact plugCorrect [e133] rfl e5364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3013 (s : Reads G) : Core.Red G.1 G.2 e5354 e5369 :=
  baseFull (.red_trans e5354 e5366 e5369 (h3005 s) (h3012 s) ⟨by decide, by decide⟩)

private theorem h3014 (s : Reads G) : Core.Red G.1 G.2 e5355 e5370 :=
  baseFull (.red_app e5354 e5369 e5346 (h3013 s) ⟨by decide, by decide⟩)

private theorem h3025 (s : Reads G) : Core.Red G.1 G.2 e5370 e5374 :=
  baseFull (.red_beta e5357 e5368 e5346 e5374 (by exact plugCorrect [e5346] rfl e5368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3026 (s : Reads G) : Core.Red G.1 G.2 e5355 e5374 :=
  baseFull (.red_trans e5355 e5370 e5374 (h3014 s) (h3025 s) ⟨by decide, by decide⟩)

private theorem h3027 (s : Reads G) : Core.Red G.1 G.2 e5356 e5375 :=
  baseFull (.red_app e5355 e5374 e5351 (h3026 s) ⟨by decide, by decide⟩)

private theorem h3034 (s : Reads G) : Core.Red G.1 G.2 e5375 e5377 :=
  baseFull (.red_beta e5358 e5373 e5351 e5377 (by exact plugCorrect [e5351] rfl e5373 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3045 (s : Reads G) : Core.Red G.1 G.2 e5377 e5380 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e5336) (l := e5346) (r := e5351) (major := e133) (.inl rfl) rfl rfl rfl rfl

private theorem h3054 (s : Reads G) : Core.Red G.1 G.2 e5378 e5382 :=
  baseFull (.red_beta e4642 e4677 e5336 e5382 (by exact plugCorrect [e5336] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3055 (s : Reads G) : Core.Red G.1 G.2 e5379 e5383 :=
  baseFull (.red_app e5378 e5382 e5346 (h3054 s) ⟨by decide, by decide⟩)

private theorem h3057 (s : Reads G) : Core.Red G.1 G.2 e5383 e5381 :=
  baseFull (.red_beta e5357 e5381 e5346 e5381 (by exact plugCorrect [e5346] rfl e5381 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3058 (s : Reads G) : Core.Red G.1 G.2 e5379 e5381 :=
  baseFull (.red_trans e5379 e5383 e5381 (h3055 s) (h3057 s) ⟨by decide, by decide⟩)

private theorem h3059 (s : Reads G) : Core.Red G.1 G.2 e5380 e5384 :=
  baseFull (.red_app e5379 e5381 e5351 (h3058 s) ⟨by decide, by decide⟩)

private theorem h3060 (s : Reads G) : Core.Red G.1 G.2 e5384 e5351 :=
  baseFull (.red_beta e5358 e5 e5351 e5351 (by exact plugCorrect [e5351] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3061 (s : Reads G) : Core.Red G.1 G.2 e5351 e5281 :=
  baseFull (.red_beta e9 e5 e5281 e5281 (by exact plugCorrect [e5281] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3062 (s : Reads G) : Core.Red G.1 G.2 e5384 e5281 :=
  baseFull (.red_trans e5384 e5351 e5281 (h3060 s) (h3061 s) ⟨by decide, by decide⟩)

private theorem h3063 (s : Reads G) : Core.Red G.1 G.2 e5380 e5281 :=
  baseFull (.red_trans e5380 e5384 e5281 (h3059 s) (h3062 s) ⟨by decide, by decide⟩)

private theorem h3064 (s : Reads G) : Core.Red G.1 G.2 e5377 e5281 :=
  baseFull (.red_trans e5377 e5380 e5281 (h3045 s) (h3063 s) ⟨by decide, by decide⟩)

private theorem h3065 (s : Reads G) : Core.Red G.1 G.2 e5375 e5281 :=
  baseFull (.red_trans e5375 e5377 e5281 (h3034 s) (h3064 s) ⟨by decide, by decide⟩)

private theorem h3066 (s : Reads G) : Core.Red G.1 G.2 e5356 e5281 :=
  baseFull (.red_trans e5356 e5375 e5281 (h3027 s) (h3065 s) ⟨by decide, by decide⟩)

private theorem h3070 (s : Reads G) : Core.DefEq G.1 G.2 e5328 e5330 true :=
  baseFull (.defeq_red e5328 e5330 e5330 true true false (h2937 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4352,e4522]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3071 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e5330 true :=
  baseFull (.defeq_red e5321 e5328 e5330 true true true (h2935 s) (fun _ => h3070 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3072 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e5330 true :=
  baseFull (.defeq_red e5281 e5321 e5330 true true true (h2922 s) (fun _ => h3071 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3073 (s : Reads G) : Core.DefEq G.1 G.2 e5356 e5330 true :=
  baseFull (.defeq_red e5356 e5281 e5330 true true true (h3066 s) (fun _ => h3072 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3074 (s : Reads G) : Core.DefEq G.1 G.2 e5352 e5330 true :=
  baseFull (.defeq_red e5352 e5356 e5330 true true true (h2983 s) (fun _ => h3073 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3075 (s : Reads G) : Core.DefEq G.1 G.2 e5333 e5330 true :=
  baseFull (.defeq_red e5333 e5352 e5330 true true true (h2979 s) (fun _ => h3074 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3076 (s : Reads G) : Core.DefEq G.1 G.2 e5326 e5330 true :=
  baseFull (.defeq_red e5326 e5333 e5330 true true true (h2940 s) (fun _ => h3075 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3077 (s : Reads G) : Core.DefEq G.1 G.2 e5330 e5326 true :=
  baseFull (.defeq_symm e5330 e5326 true true (h3076 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3078 (s : Reads G) : Core.DefEq G.1 G.2 e5328 e5326 true :=
  baseFull (.defeq_red e5328 e5330 e5326 true true true (h2937 s) (fun _ => h3077 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3079 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e5326 true :=
  baseFull (.defeq_red e5321 e5328 e5326 true true true (h2935 s) (fun _ => h3078 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3080 (s : Reads G) : Core.DefEq G.1 G.2 e5326 e5321 true :=
  baseFull (.defeq_symm e5326 e5321 true true (h3079 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3081 (s : Reads G) : Core.DefEq G.1 G.2 e5322 e5321 true :=
  baseFull (.defeq_red e5322 e5326 e5321 true true true (h2933 s) (fun _ => h3080 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3082 (s : Reads G) : Core.DefEq G.1 G.2 e5318 e5321 true :=
  baseFull (.defeq_red e5318 e5322 e5321 true true true (h2923 s) (fun _ => h3081 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3083 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e5318 true :=
  baseFull (.defeq_symm e5321 e5318 true true (h3082 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3084 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e5318 true :=
  baseFull (.defeq_red e5281 e5321 e5318 true true true (h2922 s) (fun _ => h3083 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3086 (s : Reads G) : Core.Check G.1 G.2 e5313 e5282 :=
  baseFull (.check_app e5285 e5312 e5319 e5318 e5282 e5281 e5282 (h2919 s) (.inl rfl) (h2920 s) (fun _ => h3084 s) (by exact plugCorrect [e5312] rfl e5282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3088 (s : Reads G) : Core.Check G.1 G.2 e5314 e9 :=
  baseFull (.check_app e5299 e5313 e5283 e5282 e9 e5282 e9 (h2903 s) (.inl rfl) (h3086 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5313] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3089 (s : Reads G) : Core.Check G.1 G.2 e5301 e9 :=
  baseFull (.check_pi e5281 e5300 e5314 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5312] rfl e5300 0 (by decide)) (h2867 s) (.inl rfl) (h3088 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3092 (s : Reads G) : Core.Check G.1 G.2 e5289 e9 :=
  baseFull (.check_app e193 e5281 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3103 (s : Reads G) : Core.Check G.1 G.2 e5290 e5390 :=
  baseFull (.check_app e5284 e128 e5317 e122 e5316 e122 e5390 (h2914 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e5316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3104 (s : Reads G) : Core.Check G.1 G.2 e5386 e5289 :=
  baseFull (.check_fvar 3 e5289 ⟨by decide, by decide⟩)

private theorem h3105 (s : Reads G) : Core.Red G.1 G.2 e5389 e5391 :=
  baseFull (.red_app e309 e4693 e5281 (h1048 s) ⟨by decide, by decide⟩)

private theorem h3106 (s : Reads G) : Core.Red G.1 G.2 e5391 e5392 :=
  baseFull (.red_app e4693 e4699 e5281 (h1061 s) ⟨by decide, by decide⟩)

private theorem h3111 (s : Reads G) : Core.Red G.1 G.2 e5392 e5395 :=
  baseFull (.red_beta e9 e4698 e5281 e5395 (by exact plugCorrect [e5281] rfl e4698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3112 (s : Reads G) : Core.Red G.1 G.2 e5391 e5395 :=
  baseFull (.red_trans e5391 e5392 e5395 (h3106 s) (h3111 s) ⟨by decide, by decide⟩)

private theorem h3113 (s : Reads G) : Core.Red G.1 G.2 e5393 e5396 :=
  baseFull (.red_app e4695 e4704 e5281 (h1069 s) ⟨by decide, by decide⟩)

private theorem h3114 (s : Reads G) : Core.Red G.1 G.2 e5394 e5397 :=
  baseFull (.red_app e5393 e5396 e195 (h3113 s) ⟨by decide, by decide⟩)

private theorem h3115 (s : Reads G) : Core.Red G.1 G.2 e5395 e5398 :=
  baseFull (.red_app e5394 e5397 e197 (h3114 s) ⟨by decide, by decide⟩)

private theorem h3116 (s : Reads G) : Core.Red G.1 G.2 e5396 e5399 :=
  baseFull (.red_app e4704 e4714 e5281 (h1087 s) ⟨by decide, by decide⟩)

private theorem h3123 (s : Reads G) : Core.Red G.1 G.2 e5399 e5404 :=
  baseFull (.red_beta e9 e4713 e5281 e5404 (by exact plugCorrect [e5281] rfl e4713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3124 (s : Reads G) : Core.Red G.1 G.2 e5396 e5404 :=
  baseFull (.red_trans e5396 e5399 e5404 (h3116 s) (h3123 s) ⟨by decide, by decide⟩)

private theorem h3125 (s : Reads G) : Core.Red G.1 G.2 e5397 e5405 :=
  baseFull (.red_app e5396 e5404 e195 (h3124 s) ⟨by decide, by decide⟩)

private theorem h3130 (s : Reads G) : Core.Red G.1 G.2 e5405 e5408 :=
  baseFull (.red_beta e4601 e5403 e195 e5408 (by exact plugCorrect [e195] rfl e5403 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3131 (s : Reads G) : Core.Red G.1 G.2 e5397 e5408 :=
  baseFull (.red_trans e5397 e5405 e5408 (h3125 s) (h3130 s) ⟨by decide, by decide⟩)

private theorem h3132 (s : Reads G) : Core.Red G.1 G.2 e5398 e5409 :=
  baseFull (.red_app e5397 e5408 e197 (h3131 s) ⟨by decide, by decide⟩)

private theorem h3135 (s : Reads G) : Core.Red G.1 G.2 e5409 e5410 :=
  baseFull (.red_beta e4604 e5407 e197 e5410 (by exact plugCorrect [e197] rfl e5407 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3136 (s : Reads G) : Core.Red G.1 G.2 e5398 e5410 :=
  baseFull (.red_trans e5398 e5409 e5410 (h3132 s) (h3135 s) ⟨by decide, by decide⟩)

private theorem h3137 (s : Reads G) : Core.Red G.1 G.2 e5400 e5411 :=
  baseFull (.red_app e5337 e5353 e128 (h2980 s) ⟨by decide, by decide⟩)

private theorem h3138 (s : Reads G) : Core.Red G.1 G.2 e5406 e5412 :=
  baseFull (.red_app e5400 e5411 e5346 (h3137 s) ⟨by decide, by decide⟩)

private theorem h3139 (s : Reads G) : Core.Red G.1 G.2 e5410 e5413 :=
  baseFull (.red_app e5406 e5412 e5351 (h3138 s) ⟨by decide, by decide⟩)

private theorem h3140 (s : Reads G) : Core.Red G.1 G.2 e5411 e5414 :=
  baseFull (.red_app e5353 e5365 e128 (h3004 s) ⟨by decide, by decide⟩)

private theorem h3147 (s : Reads G) : Core.Red G.1 G.2 e5414 e5417 :=
  baseFull (.red_beta e122 e5364 e128 e5417 (by exact plugCorrect [e128] rfl e5364 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3148 (s : Reads G) : Core.Red G.1 G.2 e5411 e5417 :=
  baseFull (.red_trans e5411 e5414 e5417 (h3140 s) (h3147 s) ⟨by decide, by decide⟩)

private theorem h3149 (s : Reads G) : Core.Red G.1 G.2 e5412 e5418 :=
  baseFull (.red_app e5411 e5417 e5346 (h3148 s) ⟨by decide, by decide⟩)

private theorem h3153 (s : Reads G) : Core.Red G.1 G.2 e5418 e5420 :=
  baseFull (.red_beta e5357 e5416 e5346 e5420 (by exact plugCorrect [e5346] rfl e5416 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3154 (s : Reads G) : Core.Red G.1 G.2 e5412 e5420 :=
  baseFull (.red_trans e5412 e5418 e5420 (h3149 s) (h3153 s) ⟨by decide, by decide⟩)

private theorem h3155 (s : Reads G) : Core.Red G.1 G.2 e5413 e5421 :=
  baseFull (.red_app e5412 e5420 e5351 (h3154 s) ⟨by decide, by decide⟩)

private theorem h3158 (s : Reads G) : Core.Red G.1 G.2 e5421 e5422 :=
  baseFull (.red_beta e5358 e5419 e5351 e5422 (by exact plugCorrect [e5351] rfl e5419 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3165 (s : Reads G) : Core.Red G.1 G.2 e5422 e5425 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e5336) (l := e5346) (r := e5351) (major := e128) (.inl rfl) rfl rfl rfl rfl

private theorem h3169 (s : Reads G) : Core.Red G.1 G.2 e5423 e5427 :=
  baseFull (.red_beta e4642 e4740 e5336 e5427 (by exact plugCorrect [e5336] rfl e4740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3170 (s : Reads G) : Core.Red G.1 G.2 e5424 e5428 :=
  baseFull (.red_app e5423 e5427 e5346 (h3169 s) ⟨by decide, by decide⟩)

private theorem h3172 (s : Reads G) : Core.Red G.1 G.2 e5428 e5429 :=
  baseFull (.red_beta e5357 e5426 e5346 e5429 (by exact plugCorrect [e5346] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3173 (s : Reads G) : Core.Red G.1 G.2 e5424 e5429 :=
  baseFull (.red_trans e5424 e5428 e5429 (h3170 s) (h3172 s) ⟨by decide, by decide⟩)

private theorem h3174 (s : Reads G) : Core.Red G.1 G.2 e5425 e5430 :=
  baseFull (.red_app e5424 e5429 e5351 (h3173 s) ⟨by decide, by decide⟩)

private theorem h3176 (s : Reads G) : Core.Red G.1 G.2 e5430 e5346 :=
  baseFull (.red_beta e5358 e5346 e5351 e5346 (by exact plugCorrect [e5351] rfl e5346 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3179 (s : Reads G) : Core.Red G.1 G.2 e5346 e5289 :=
  baseFull (.red_beta e9 e194 e5281 e5289 (by exact plugCorrect [e5281] rfl e194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3180 (s : Reads G) : Core.Red G.1 G.2 e5430 e5289 :=
  baseFull (.red_trans e5430 e5346 e5289 (h3176 s) (h3179 s) ⟨by decide, by decide⟩)

private theorem h3181 (s : Reads G) : Core.Red G.1 G.2 e5425 e5289 :=
  baseFull (.red_trans e5425 e5430 e5289 (h3174 s) (h3180 s) ⟨by decide, by decide⟩)

private theorem h3182 (s : Reads G) : Core.Red G.1 G.2 e5422 e5289 :=
  baseFull (.red_trans e5422 e5425 e5289 (h3165 s) (h3181 s) ⟨by decide, by decide⟩)

private theorem h3183 (s : Reads G) : Core.Red G.1 G.2 e5421 e5289 :=
  baseFull (.red_trans e5421 e5422 e5289 (h3158 s) (h3182 s) ⟨by decide, by decide⟩)

private theorem h3184 (s : Reads G) : Core.Red G.1 G.2 e5413 e5289 :=
  baseFull (.red_trans e5413 e5421 e5289 (h3155 s) (h3183 s) ⟨by decide, by decide⟩)

private theorem h3187 (s : Reads G) : Core.DefEq G.1 G.2 e5413 e5289 true :=
  baseFull (.defeq_red e5413 e5289 e5289 true true false (h3184 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 155 [] [e5281]) s.elim28 s.plain28) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3188 (s : Reads G) : Core.DefEq G.1 G.2 e5410 e5289 true :=
  baseFull (.defeq_red e5410 e5413 e5289 true true true (h3139 s) (fun _ => h3187 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3189 (s : Reads G) : Core.DefEq G.1 G.2 e5398 e5289 true :=
  baseFull (.defeq_red e5398 e5410 e5289 true true true (h3136 s) (fun _ => h3188 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3190 (s : Reads G) : Core.DefEq G.1 G.2 e5395 e5289 true :=
  baseFull (.defeq_red e5395 e5398 e5289 true true true (h3115 s) (fun _ => h3189 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3191 (s : Reads G) : Core.DefEq G.1 G.2 e5391 e5289 true :=
  baseFull (.defeq_red e5391 e5395 e5289 true true true (h3112 s) (fun _ => h3190 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3192 (s : Reads G) : Core.DefEq G.1 G.2 e5389 e5289 true :=
  baseFull (.defeq_red e5389 e5391 e5289 true true true (h3105 s) (fun _ => h3191 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3193 (s : Reads G) : Core.DefEq G.1 G.2 e5289 e5389 true :=
  baseFull (.defeq_symm e5289 e5389 true true (h3192 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3195 (s : Reads G) : Core.Check G.1 G.2 e5387 e5282 :=
  baseFull (.check_app e5290 e5386 e5390 e5389 e5282 e5289 e5282 (h3103 s) (.inl rfl) (h3104 s) (fun _ => h3193 s) (by exact plugCorrect [e5386] rfl e5282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3197 (s : Reads G) : Core.Check G.1 G.2 e5388 e9 :=
  baseFull (.check_app e5299 e5387 e5283 e5282 e9 e5282 e9 (h2903 s) (.inl rfl) (h3195 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5387] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3198 (s : Reads G) : Core.Check G.1 G.2 e5303 e9 :=
  baseFull (.check_pi e5289 e5302 e5388 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5386] rfl e5302 0 (by decide)) (h3092 s) (.inl rfl) (h3197 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3200 (s : Reads G) : Core.Check G.1 G.2 e5308 e5282 :=
  baseFull (.check_fvar 3 e5282 ⟨by decide, by decide⟩)

private theorem h3202 (s : Reads G) : Core.Check G.1 G.2 e5309 e9 :=
  baseFull (.check_app e5299 e5308 e5283 e5282 e9 e5282 e9 (h2903 s) (.inl rfl) (h3200 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5308] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3203 (s : Reads G) : Core.Check G.1 G.2 e5310 e9 :=
  baseFull (.check_pi e5303 e5309 e5309 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5431] rfl e5309 0 (by decide)) (h3198 s) (.inl rfl) (h3202 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3204 (s : Reads G) : Core.Check G.1 G.2 e5311 e9 :=
  baseFull (.check_pi e5301 e5310 e5310 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5385] rfl e5310 0 (by decide)) (h3089 s) (.inl rfl) (h3203 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3205 (s : Reads G) : Core.Check G.1 G.2 e5307 e9 :=
  baseFull (.check_pi e5282 e5306 e5311 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5308] rfl e5306 0 (by decide)) (h2869 s) (.inl rfl) (h3204 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3206 (s : Reads G) : Core.Check G.1 G.2 e5297 e9 :=
  baseFull (.check_pi e5283 e5296 e5307 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5299] rfl e5296 0 (by decide)) (h2871 s) (.inl rfl) (h3205 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3207 (s : Reads G) : Core.Check G.1 G.2 e5280 e9 :=
  baseFull (.check_pi e1 e5279 e5297 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e5279 0 (by decide)) (h1 s) (.inl rfl) (h3206 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3208 (s : Reads G) : Core.Check G.1 G.2 e422 e9 :=
  baseFull (.check_pi e1 e421 e5280 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e421 0 (by decide)) (h1 s) (.inl rfl) (h3207 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3389 (s : Reads G) : Core.Check G.1 G.2 e5466 e5533 :=
  baseFull (.check_app e278 e5281 e4849 e9 e4848 e9 e5533 (h1407 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e4848 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3394 (s : Reads G) : Core.Check G.1 G.2 e5490 e5283 :=
  baseFull (.check_lam e5282 e5489 e5309 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5308] rfl e5489 0 (by decide)) (h2869 s) (.inl rfl) (h3202 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3409 (s : Reads G) : Core.Check G.1 G.2 e5491 e5539 :=
  baseFull (.check_app e5466 e5490 e5533 e5283 e5532 e5283 e5539 (h3389 s) (.inl rfl) (h3394 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5490] rfl e5532 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3415 (s : Reads G) : Core.Check G.1 G.2 e5507 e5541 :=
  baseFull (.check_app e5491 e5308 e5539 e5282 e5538 e5282 e5541 (h3409 s) (.inl rfl) (h3200 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5308] rfl e5538 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3426 (s : Reads G) : Core.Check G.1 G.2 e5542 e9 :=
  baseFull (.check_app e4865 e5281 e123 e9 e9 e9 e9 (h1476 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3439 (s : Reads G) : Core.Check G.1 G.2 e5550 e9 :=
  baseFull (.check_app e4877 e5281 e123 e9 e9 e9 e9 (h1503 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3448 (s : Reads G) : Core.Check G.1 G.2 e5551 e5558 :=
  baseFull (.check_app e5284 e4876 e5317 e122 e5316 e122 e5558 (h2914 s) (.inl rfl) (h1501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4876] rfl e5316 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3449 (s : Reads G) : Core.Check G.1 G.2 e5555 e5550 :=
  baseFull (.check_fvar 4 e5550 ⟨by decide, by decide⟩)

private theorem h3451 (s : Reads G) : Core.Check G.1 G.2 e5556 e5282 :=
  baseFull (.check_app e5551 e5555 e5558 e5550 e5282 e5550 e5282 (h3448 s) (.inl rfl) (h3449 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5555] rfl e5282 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3453 (s : Reads G) : Core.Check G.1 G.2 e5557 e9 :=
  baseFull (.check_app e5299 e5556 e5283 e5282 e9 e5282 e9 (h2903 s) (.inl rfl) (h3451 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5556] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3454 (s : Reads G) : Core.Check G.1 G.2 e5554 e9 :=
  baseFull (.check_pi e5550 e5553 e5557 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5555] rfl e5553 0 (by decide)) (h3439 s) (.inl rfl) (h3453 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3455 (s : Reads G) : Core.Check G.1 G.2 e5495 e4874 :=
  baseFull (.check_lam e122 e5494 e5554 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4876] rfl e5494 0 (by decide)) (h285 s) (.inl rfl) (h3454 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3470 (s : Reads G) : Core.Check G.1 G.2 e5496 e5564 :=
  baseFull (.check_app e290 e5495 e4875 e4874 e150 e4874 e5564 (h1486 s) (.inl rfl) (h3455 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5495] rfl e150 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3477 (s : Reads G) : Core.Check G.1 G.2 e5543 e5567 :=
  baseFull (.check_app e5496 e4864 e5564 e122 e5563 e122 e5567 (h3470 s) (.inl rfl) (h1474 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4864] rfl e5563 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3478 (s : Reads G) : Core.Check G.1 G.2 e5389 e9 :=
  baseFull (.check_app e309 e5281 e123 e9 e9 e9 e9 (h1546 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3483 (s : Reads G) : Core.Check G.1 G.2 e5519 e5303 :=
  baseFull (.check_fvar 5 e5303 ⟨by decide, by decide⟩)

private theorem h3484 (s : Reads G) : Core.Check G.1 G.2 e5568 e5389 :=
  baseFull (.check_fvar 6 e5389 ⟨by decide, by decide⟩)

private theorem h3489 (s : Reads G) : Core.Check G.1 G.2 e5569 e5571 :=
  baseFull (.check_app e5519 e5568 e5303 e5289 e5302 e5389 e5571 (h3483 s) (.inl rfl) (h3484 s) (fun _ => h3192 s) (by exact plugCorrect [e5568] rfl e5302 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3495 (s : Reads G) : Core.Check G.1 G.2 e5521 e5572 :=
  baseFull (.check_lam e5389 e5520 e5569 e5571 e5302 e9 6 Level.zero (by decide) (by exact plugCorrect [e5568] rfl e5520 0 (by decide)) (h3478 s) (.inl rfl) (h3489 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3502 (s : Reads G) : Core.Red G.1 G.2 e5559 e5572 :=
  baseFull (.red_beta e122 e5494 e128 e5572 (by exact plugCorrect [e128] rfl e5494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3505 (s : Reads G) : Core.DefEq G.1 G.2 e5559 e5572 true :=
  baseFull (.defeq_red e5559 e5572 e5572 true true false (h3502 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5572 [] (Spine.spine_head e5572 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3506 (s : Reads G) : Core.DefEq G.1 G.2 e5572 e5559 true :=
  baseFull (.defeq_symm e5572 e5559 true true (h3505 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3508 (s : Reads G) : Core.Check G.1 G.2 e5544 e5566 :=
  baseFull (.check_app e5543 e5521 e5567 e5559 e5566 e5572 e5566 (h3477 s) (.inl rfl) (h3495 s) (fun _ => h3506 s) (by exact plugCorrect [e5521] rfl e5566 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3509 (s : Reads G) : Core.Check G.1 G.2 e5318 e9 :=
  baseFull (.check_app e316 e5281 e123 e9 e9 e9 e9 (h1579 s) (.inl rfl) (h2867 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5281] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3514 (s : Reads G) : Core.Check G.1 G.2 e5385 e5301 :=
  baseFull (.check_fvar 4 e5301 ⟨by decide, by decide⟩)

private theorem h3515 (s : Reads G) : Core.Check G.1 G.2 e5573 e5318 :=
  baseFull (.check_fvar 5 e5318 ⟨by decide, by decide⟩)

private theorem h3516 (s : Reads G) : Core.DefEq G.1 G.2 e5326 e5328 true :=
  baseFull (.defeq_symm e5326 e5328 true true (h3078 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3517 (s : Reads G) : Core.DefEq G.1 G.2 e5322 e5328 true :=
  baseFull (.defeq_red e5322 e5326 e5328 true true true (h2933 s) (fun _ => h3516 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3518 (s : Reads G) : Core.DefEq G.1 G.2 e5328 e5322 true :=
  baseFull (.defeq_symm e5328 e5322 true true (h3517 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3519 (s : Reads G) : Core.DefEq G.1 G.2 e5321 e5322 true :=
  baseFull (.defeq_red e5321 e5328 e5322 true true true (h2935 s) (fun _ => h3518 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3520 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e5322 true :=
  baseFull (.defeq_red e5281 e5321 e5322 true true true (h2922 s) (fun _ => h3519 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3521 (s : Reads G) : Core.DefEq G.1 G.2 e5322 e5281 true :=
  baseFull (.defeq_symm e5322 e5281 true true (h3520 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3522 (s : Reads G) : Core.DefEq G.1 G.2 e5318 e5281 true :=
  baseFull (.defeq_red e5318 e5322 e5281 true true true (h2923 s) (fun _ => h3521 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3527 (s : Reads G) : Core.Check G.1 G.2 e5574 e5576 :=
  baseFull (.check_app e5385 e5573 e5301 e5281 e5300 e5318 e5576 (h3514 s) (.inl rfl) (h3515 s) (fun _ => h3522 s) (by exact plugCorrect [e5573] rfl e5300 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3533 (s : Reads G) : Core.Check G.1 G.2 e5512 e5577 :=
  baseFull (.check_lam e5318 e5511 e5574 e5576 e5300 e9 5 Level.zero (by decide) (by exact plugCorrect [e5573] rfl e5511 0 (by decide)) (h3509 s) (.inl rfl) (h3527 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3540 (s : Reads G) : Core.Red G.1 G.2 e5560 e5577 :=
  baseFull (.red_beta e122 e5494 e133 e5577 (by exact plugCorrect [e133] rfl e5494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3543 (s : Reads G) : Core.DefEq G.1 G.2 e5560 e5577 true :=
  baseFull (.defeq_red e5560 e5577 e5577 true true false (h3540 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5577 [] (Spine.spine_head e5577 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3544 (s : Reads G) : Core.DefEq G.1 G.2 e5577 e5560 true :=
  baseFull (.defeq_symm e5577 e5560 true true (h3543 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3546 (s : Reads G) : Core.Check G.1 G.2 e5545 e5565 :=
  baseFull (.check_app e5544 e5512 e5566 e5560 e5565 e5577 e5565 (h3508 s) (.inl rfl) (h3533 s) (fun _ => h3544 s) (by exact plugCorrect [e5512] rfl e5565 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3553 (s : Reads G) : Core.Red G.1 G.2 e5565 e5581 :=
  baseFull (.red_beta e122 e5494 e4864 e5581 (by exact plugCorrect [e4864] rfl e5494 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3554 (s : Reads G) : Core.Check G.1 G.2 e5548 e5542 :=
  baseFull (.check_fvar 7 e5542 ⟨by decide, by decide⟩)

private theorem h3559 (s : Reads G) : Core.Check G.1 G.2 e5549 e5583 :=
  baseFull (.check_app e5545 e5548 e5565 e5542 e5580 e5542 e5583 (h3546 s) (.inr (h3553 s)) (h3554 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5548] rfl e5580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3565 (s : Reads G) : Core.Check G.1 G.2 e5547 e5581 :=
  baseFull (.check_lam e5542 e5546 e5549 e5583 e5580 e9 7 Level.zero (by decide) (by exact plugCorrect [e5548] rfl e5546 0 (by decide)) (h3426 s) (.inl rfl) (h3559 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3574 (s : Reads G) : Core.Check G.1 G.2 e5526 e5584 :=
  baseFull (.check_lam e122 e5525 e5547 e5581 e5494 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4864] rfl e5525 0 (by decide)) (h285 s) (.inl rfl) (h3565 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3584 (s : Reads G) : Core.Red G.1 G.2 e5587 e5557 :=
  baseFull (.red_beta e5282 e5489 e5556 e5557 (by exact plugCorrect [e5556] rfl e5489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3588 (s : Reads G) : Core.DefEq G.1 G.2 e5587 e5557 true :=
  baseFull (.defeq_red e5587 e5557 e5557 true true false (h3584 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5299 [e5556] (Spine.spine_app _ e5556 _ [] (Spine.spine_head e5299 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3589 (s : Reads G) : Core.DefEq G.1 G.2 e5557 e5587 true :=
  baseFull (.defeq_symm e5557 e5587 true true (h3588 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3590 (s : Reads G) : Core.DefEq G.1 G.2 e5554 e5586 true :=
  baseFull (.defeq_pi e5550 e5550 e5553 e5585 e5557 e5587 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5555] rfl e5553 0 (by decide)) (by exact plugCorrect [e5555] rfl e5585 0 (by decide)) (fun _ => h3589 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3591 (s : Reads G) : Core.DefEq G.1 G.2 e5584 e5536 true :=
  baseFull (.defeq_pi e122 e122 e5494 e5535 e5554 e5586 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4876] rfl e5494 0 (by decide)) (by exact plugCorrect [e4876] rfl e5535 0 (by decide)) (fun _ => h3590 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3593 (s : Reads G) : Core.Check G.1 G.2 e5527 e5540 :=
  baseFull (.check_app e5507 e5526 e5541 e5536 e5540 e5584 e5540 (h3415 s) (.inl rfl) (h3574 s) (fun _ => h3591 s) (by exact plugCorrect [e5526] rfl e5540 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3595 (s : Reads G) : Core.Check G.1 G.2 e5518 e5588 :=
  baseFull (.check_lam e5303 e5517 e5527 e5540 e5540 e9 5 Level.zero (by decide) (by exact plugCorrect [e5519] rfl e5517 0 (by decide)) (h3198 s) (.inl rfl) (h3593 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3597 (s : Reads G) : Core.Check G.1 G.2 e5510 e5589 :=
  baseFull (.check_lam e5301 e5509 e5518 e5588 e5588 e9 4 Level.zero (by decide) (by exact plugCorrect [e5385] rfl e5509 0 (by decide)) (h3089 s) (.inl rfl) (h3595 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3605 (s : Reads G) : Core.Check G.1 G.2 e5506 e5593 :=
  baseFull (.check_lam e5282 e5505 e5510 e5589 e5592 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5308] rfl e5505 0 (by decide)) (h2869 s) (.inl rfl) (h3597 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3627 (s : Reads G) : Core.Check G.1 G.2 e5488 e5598 :=
  baseFull (.check_lam e5283 e5487 e5506 e5593 e5597 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5299] rfl e5487 0 (by decide)) (h2871 s) (.inl rfl) (h3605 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3659 (s : Reads G) : Core.Check G.1 G.2 e5465 e5604 :=
  baseFull (.check_lam e1 e5464 e5488 e5598 e5603 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e5464 0 (by decide)) (h1 s) (.inl rfl) (h3627 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3700 (s : Reads G) : Core.Check G.1 G.2 e458 e5611 :=
  baseFull (.check_lam e1 e457 e5465 e5604 e5610 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e457 0 (by decide)) (h1 s) (.inl rfl) (h3659 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3722 (s : Reads G) : Core.Red G.1 G.2 e5540 e5309 :=
  baseFull (.red_beta e5282 e5489 e5308 e5309 (by exact plugCorrect [e5308] rfl e5489 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3725 (s : Reads G) : Core.DefEq G.1 G.2 e5540 e5309 true :=
  baseFull (.defeq_red e5540 e5309 e5309 true true false (h3722 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5299 [e5308] (Spine.spine_app _ e5308 _ [] (Spine.spine_head e5299 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3726 (s : Reads G) : Core.DefEq G.1 G.2 e5588 e5310 true :=
  baseFull (.defeq_pi e5303 e5303 e5540 e5309 e5540 e5309 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5431] rfl e5540 0 (by decide)) (by exact plugCorrect [e5431] rfl e5309 0 (by decide)) (fun _ => h3725 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3727 (s : Reads G) : Core.DefEq G.1 G.2 e5589 e5311 true :=
  baseFull (.defeq_pi e5301 e5301 e5588 e5310 e5588 e5310 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5385] rfl e5588 0 (by decide)) (by exact plugCorrect [e5385] rfl e5310 0 (by decide)) (fun _ => h3726 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3728 (s : Reads G) : Core.DefEq G.1 G.2 e5593 e5307 true :=
  baseFull (.defeq_pi e5282 e5282 e5592 e5306 e5589 e5311 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5308] rfl e5592 0 (by decide)) (by exact plugCorrect [e5308] rfl e5306 0 (by decide)) (fun _ => h3727 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3729 (s : Reads G) : Core.DefEq G.1 G.2 e5598 e5297 true :=
  baseFull (.defeq_pi e5283 e5283 e5597 e5296 e5593 e5307 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5299] rfl e5597 0 (by decide)) (by exact plugCorrect [e5299] rfl e5296 0 (by decide)) (fun _ => h3728 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3730 (s : Reads G) : Core.DefEq G.1 G.2 e5604 e5280 true :=
  baseFull (.defeq_pi e1 e1 e5603 e5279 e5598 e5297 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e5603 0 (by decide)) (by exact plugCorrect [e4522] rfl e5279 0 (by decide)) (fun _ => h3729 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h3731 (s : Reads G) : Core.DefEq G.1 G.2 e5611 e422 true :=
  baseFull (.defeq_pi e1 e1 e5610 e421 e5604 e5280 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e5610 0 (by decide)) (by exact plugCorrect [e4352] rfl e421 0 (by decide)) (fun _ => h3730 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e422
def declValue : Expr := e458
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "modCoreGo_lt") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h3208 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h3700 s,.inr (relax (h3731 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 159 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "Reflects")
  | 157 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "casesOn")
  | 16 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "false")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 1108 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "casesOn")
  | 163 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "intro")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1133).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1133)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatModCoreGo_ltMatch_1_1
