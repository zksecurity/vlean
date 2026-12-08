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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatModCore_ltMatch_1_1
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
private abbrev e14 : Expr := (Expr.proj 76 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 77 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e38 : Expr := (Expr.const 70 [])
private abbrev e39 : Expr := (Expr.app e27 e38)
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
private abbrev e4355 : Expr := (Expr.app e19 e5)
private abbrev e4356 : Expr := (Expr.pi e4355 e11)
private abbrev e4357 : Expr := (Expr.pi e0 e4356)
private abbrev e17 : Expr := (Expr.const 79 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4358 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e40 : Expr := (Expr.const 80 [])
private abbrev e41 : Expr := (Expr.app e18 e40)
private abbrev e4359 : Expr := (Expr.app e58 e7)
private abbrev e4360 : Expr := (Expr.app e4359 e5)
private abbrev e4361 : Expr := (Expr.pi e4360 e8)
private abbrev e4362 : Expr := (Expr.pi e1 e4361)
private abbrev e4363 : Expr := (Expr.pi e0 e4362)
private abbrev e54 : Expr := (Expr.const 31 [Level.zero])
private abbrev e4364 : Expr := (Expr.pi e60 e1)
private abbrev e4365 : Expr := (Expr.pi e1 e4364)
private abbrev e55 : Expr := (Expr.app e54 e1)
private abbrev e56 : Expr := (Expr.natLit 0)
private abbrev e4366 : Expr := (Expr.app e59 e56)
private abbrev e4367 : Expr := (Expr.pi e4366 e1)
private abbrev e57 : Expr := (Expr.app e55 e56)
private abbrev e72 : Expr := (Expr.const 32 [])
private abbrev e73 : Expr := (Expr.app e72 e56)
private abbrev e74 : Expr := (Expr.app e57 e73)
private abbrev e75 : Expr := (Expr.app e41 e74)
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
private abbrev e4438 : Expr := (Expr.fvar 2 e122)
private abbrev e4439 : Expr := (Expr.app e201 e4438)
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
private abbrev e4874 : Expr := (Expr.pi e122 e9)
private abbrev e4875 : Expr := (Expr.pi e4874 e150)
private abbrev e290 : Expr := (Expr.const 157 [Level.zero])
private abbrev e4940 : Expr := (Expr.app e75 e4352)
private abbrev e4941 : Expr := (Expr.app e117 e4940)
private abbrev e4942 : Expr := (Expr.pi e4941 e9)
private abbrev e4957 : Expr := (Expr.fvar 1 e4941)
private abbrev e4958 : Expr := (Expr.fvar 1 e4942)
private abbrev e4974 : Expr := (Expr.app e202 e4940)
private abbrev e4975 : Expr := (Expr.pi e4974 e4941)
private abbrev e4976 : Expr := (Expr.pi e122 e4975)
private abbrev e4943 : Expr := (Expr.app e209 e4940)
private abbrev e4977 : Expr := (Expr.app e316 e4940)
private abbrev e4978 : Expr := (Expr.pi e4977 e4941)
private abbrev e4944 : Expr := (Expr.app e4943 e133)
private abbrev e4971 : Expr := (Expr.fvar 2 e4940)
private abbrev e4979 : Expr := (Expr.app e4392 e4352)
private abbrev e4980 : Expr := (Expr.app e4568 e4940)
private abbrev e4981 : Expr := (Expr.app e4574 e4940)
private abbrev e4982 : Expr := (Expr.app e4570 e4940)
private abbrev e4983 : Expr := (Expr.app e4982 e195)
private abbrev e4984 : Expr := (Expr.app e4983 e197)
private abbrev e4985 : Expr := (Expr.app e4397 e4352)
private abbrev e4986 : Expr := (Expr.app e4406 e4352)
private abbrev e4987 : Expr := (Expr.app e4595 e4940)
private abbrev e4988 : Expr := (Expr.app e4987 e195)
private abbrev e4989 : Expr := (Expr.app e4988 e197)
private abbrev e4990 : Expr := (Expr.app e4622 e4940)
private abbrev e4991 : Expr := (Expr.app e4605 e4940)
private abbrev e4992 : Expr := (Expr.lam e122 e4991)
private abbrev e4993 : Expr := (Expr.app e4584 e4992)
private abbrev e4994 : Expr := (Expr.app e4993 e133)
private abbrev e4995 : Expr := (Expr.app e7 e4940)
private abbrev e4996 : Expr := (Expr.app e4994 e4995)
private abbrev e4997 : Expr := (Expr.app e5 e4940)
private abbrev e4998 : Expr := (Expr.app e4996 e4997)
private abbrev e4999 : Expr := (Expr.lam e4604 e4998)
private abbrev e5000 : Expr := (Expr.lam e4601 e4999)
private abbrev e5001 : Expr := (Expr.app e5000 e195)
private abbrev e5002 : Expr := (Expr.app e195 e4940)
private abbrev e5003 : Expr := (Expr.app e4994 e5002)
private abbrev e5004 : Expr := (Expr.app e5003 e4997)
private abbrev e5005 : Expr := (Expr.lam e4604 e5004)
private abbrev e5006 : Expr := (Expr.app e5005 e197)
private abbrev e5007 : Expr := (Expr.app e197 e4940)
private abbrev e5008 : Expr := (Expr.app e5003 e5007)
private abbrev e5009 : Expr := (Expr.app e4650 e4992)
private abbrev e5010 : Expr := (Expr.app e5009 e133)
private abbrev e5011 : Expr := (Expr.app e5010 e5002)
private abbrev e5012 : Expr := (Expr.app e5011 e5007)
private abbrev e5013 : Expr := (Expr.app e4992 e128)
private abbrev e5014 : Expr := (Expr.app e4992 e133)
private abbrev e5015 : Expr := (Expr.app e1592 e4992)
private abbrev e5016 : Expr := (Expr.app e5015 e7)
private abbrev e5017 : Expr := (Expr.app e5016 e5)
private abbrev e5018 : Expr := (Expr.app e5017 e8)
private abbrev e5019 : Expr := (Expr.lam e5014 e5018)
private abbrev e5020 : Expr := (Expr.lam e5013 e5019)
private abbrev e5021 : Expr := (Expr.lam e122 e5020)
private abbrev e5022 : Expr := (Expr.app e5021 e133)
private abbrev e5023 : Expr := (Expr.app e5017 e133)
private abbrev e5024 : Expr := (Expr.lam e5014 e5023)
private abbrev e5025 : Expr := (Expr.lam e5013 e5024)
private abbrev e5026 : Expr := (Expr.app e5025 e5002)
private abbrev e5027 : Expr := (Expr.app e5015 e5002)
private abbrev e5028 : Expr := (Expr.app e5027 e5)
private abbrev e5029 : Expr := (Expr.app e5028 e133)
private abbrev e5030 : Expr := (Expr.lam e5014 e5029)
private abbrev e5031 : Expr := (Expr.app e5030 e5007)
private abbrev e5032 : Expr := (Expr.app e5027 e5007)
private abbrev e5033 : Expr := (Expr.app e5032 e133)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e5034 : Expr := (Expr.app e4679 e4992)
private abbrev e5035 : Expr := (Expr.app e5034 e5002)
private abbrev e5036 : Expr := (Expr.app e5035 e5007)
private abbrev e5037 : Expr := (Expr.lam e5014 e5)
private abbrev e5038 : Expr := (Expr.lam e5013 e5037)
private abbrev e5039 : Expr := (Expr.app e5038 e5002)
private abbrev e5040 : Expr := (Expr.app e5037 e5007)
private abbrev e4972 : Expr := (Expr.app e4944 e4971)
private abbrev e4973 : Expr := (Expr.app e4958 e4972)
private abbrev e4945 : Expr := (Expr.app e4944 e5)
private abbrev e4959 : Expr := (Expr.app e4958 e4945)
private abbrev e4960 : Expr := (Expr.pi e4940 e4959)
private abbrev e4948 : Expr := (Expr.app e193 e4940)
private abbrev e5045 : Expr := (Expr.app e309 e4940)
private abbrev e5046 : Expr := (Expr.pi e5045 e4941)
private abbrev e4949 : Expr := (Expr.app e4943 e128)
private abbrev e5042 : Expr := (Expr.fvar 2 e4948)
private abbrev e5047 : Expr := (Expr.app e4693 e4940)
private abbrev e5048 : Expr := (Expr.app e4699 e4940)
private abbrev e5049 : Expr := (Expr.app e4695 e4940)
private abbrev e5050 : Expr := (Expr.app e5049 e195)
private abbrev e5051 : Expr := (Expr.app e5050 e197)
private abbrev e5052 : Expr := (Expr.app e4704 e4940)
private abbrev e5053 : Expr := (Expr.app e5052 e195)
private abbrev e5054 : Expr := (Expr.app e5053 e197)
private abbrev e5055 : Expr := (Expr.app e4714 e4940)
private abbrev e5056 : Expr := (Expr.app e4993 e128)
private abbrev e5057 : Expr := (Expr.app e5056 e4995)
private abbrev e5058 : Expr := (Expr.app e5057 e4997)
private abbrev e5059 : Expr := (Expr.lam e4604 e5058)
private abbrev e5060 : Expr := (Expr.lam e4601 e5059)
private abbrev e5061 : Expr := (Expr.app e5060 e195)
private abbrev e5062 : Expr := (Expr.app e5056 e5002)
private abbrev e5063 : Expr := (Expr.app e5062 e4997)
private abbrev e5064 : Expr := (Expr.lam e4604 e5063)
private abbrev e5065 : Expr := (Expr.app e5064 e197)
private abbrev e5066 : Expr := (Expr.app e5062 e5007)
private abbrev e5067 : Expr := (Expr.app e5009 e128)
private abbrev e5068 : Expr := (Expr.app e5067 e5002)
private abbrev e5069 : Expr := (Expr.app e5068 e5007)
private abbrev e5070 : Expr := (Expr.app e5021 e128)
private abbrev e5071 : Expr := (Expr.app e5017 e128)
private abbrev e5072 : Expr := (Expr.lam e5014 e5071)
private abbrev e5073 : Expr := (Expr.lam e5013 e5072)
private abbrev e5074 : Expr := (Expr.app e5073 e5002)
private abbrev e5075 : Expr := (Expr.app e5028 e128)
private abbrev e5076 : Expr := (Expr.lam e5014 e5075)
private abbrev e5077 : Expr := (Expr.app e5076 e5007)
private abbrev e5078 : Expr := (Expr.app e5032 e128)
private abbrev e4739 : Expr := (Expr.lam e153 e7)
private abbrev e4740 : Expr := (Expr.lam e152 e4739)
private abbrev e4742 : Expr := (Expr.lam e4642 e4740)
private abbrev e5079 : Expr := (Expr.app e4742 e4992)
private abbrev e5080 : Expr := (Expr.app e5079 e5002)
private abbrev e5081 : Expr := (Expr.app e5080 e5007)
private abbrev e5082 : Expr := (Expr.lam e5014 e7)
private abbrev e5083 : Expr := (Expr.lam e5013 e5082)
private abbrev e5084 : Expr := (Expr.app e5083 e5002)
private abbrev e5085 : Expr := (Expr.lam e5014 e5002)
private abbrev e5086 : Expr := (Expr.app e5085 e5007)
private abbrev e5043 : Expr := (Expr.app e4949 e5042)
private abbrev e5044 : Expr := (Expr.app e4958 e5043)
private abbrev e4950 : Expr := (Expr.app e4949 e5)
private abbrev e4961 : Expr := (Expr.app e4958 e4950)
private abbrev e4962 : Expr := (Expr.pi e4948 e4961)
private abbrev e4967 : Expr := (Expr.fvar 2 e4941)
private abbrev e4968 : Expr := (Expr.app e4958 e4967)
private abbrev e4969 : Expr := (Expr.pi e4962 e4968)
private abbrev e5087 : Expr := (Expr.fvar 3 e4962)
private abbrev e4970 : Expr := (Expr.pi e4960 e4969)
private abbrev e5041 : Expr := (Expr.fvar 3 e4960)
private abbrev e4963 : Expr := (Expr.app e4958 e8)
private abbrev e4964 : Expr := (Expr.pi e4962 e4963)
private abbrev e4965 : Expr := (Expr.pi e4960 e4964)
private abbrev e4966 : Expr := (Expr.pi e4941 e4965)
private abbrev e4946 : Expr := (Expr.app e8 e4945)
private abbrev e4947 : Expr := (Expr.pi e4940 e4946)
private abbrev e4951 : Expr := (Expr.app e127 e4950)
private abbrev e4952 : Expr := (Expr.pi e4948 e4951)
private abbrev e4953 : Expr := (Expr.pi e4952 e147)
private abbrev e4954 : Expr := (Expr.pi e4947 e4953)
private abbrev e4955 : Expr := (Expr.pi e4941 e4954)
private abbrev e4956 : Expr := (Expr.pi e4942 e4955)
private abbrev e330 : Expr := (Expr.app e75 e5)
private abbrev e331 : Expr := (Expr.app e117 e330)
private abbrev e332 : Expr := (Expr.pi e331 e9)
private abbrev e333 : Expr := (Expr.app e75 e7)
private abbrev e334 : Expr := (Expr.app e117 e333)
private abbrev e335 : Expr := (Expr.app e75 e8)
private abbrev e336 : Expr := (Expr.app e75 e127)
private abbrev e337 : Expr := (Expr.app e209 e336)
private abbrev e338 : Expr := (Expr.app e337 e133)
private abbrev e339 : Expr := (Expr.app e338 e5)
private abbrev e340 : Expr := (Expr.app e8 e339)
private abbrev e341 : Expr := (Expr.pi e335 e340)
private abbrev e342 : Expr := (Expr.app e193 e336)
private abbrev e343 : Expr := (Expr.app e75 e132)
private abbrev e344 : Expr := (Expr.app e209 e343)
private abbrev e345 : Expr := (Expr.app e344 e128)
private abbrev e346 : Expr := (Expr.app e345 e5)
private abbrev e347 : Expr := (Expr.app e127 e346)
private abbrev e348 : Expr := (Expr.pi e342 e347)
private abbrev e349 : Expr := (Expr.pi e348 e147)
private abbrev e350 : Expr := (Expr.pi e341 e349)
private abbrev e351 : Expr := (Expr.pi e334 e350)
private abbrev e352 : Expr := (Expr.pi e332 e351)
private abbrev e353 : Expr := (Expr.pi e1 e352)
private abbrev e5092 : Expr := (Expr.app e4943 e7)
private abbrev e5093 : Expr := (Expr.app e5092 e5)
private abbrev e5150 : Expr := (Expr.app e127 e5093)
private abbrev e5151 : Expr := (Expr.pi e4974 e5150)
private abbrev e5152 : Expr := (Expr.pi e122 e5151)
private abbrev e5153 : Expr := (Expr.pi e5152 e216)
private abbrev e5154 : Expr := (Expr.pi e4941 e5153)
private abbrev e5155 : Expr := (Expr.pi e4942 e5154)
private abbrev e5088 : Expr := (Expr.app e278 e4940)
private abbrev e5111 : Expr := (Expr.app e4958 e5)
private abbrev e5112 : Expr := (Expr.lam e4941 e5111)
private abbrev e5156 : Expr := (Expr.app e5112 e5093)
private abbrev e5157 : Expr := (Expr.pi e4974 e5156)
private abbrev e5158 : Expr := (Expr.pi e122 e5157)
private abbrev e5159 : Expr := (Expr.app e5112 e7)
private abbrev e5160 : Expr := (Expr.pi e5158 e5159)
private abbrev e5161 : Expr := (Expr.pi e4941 e5160)
private abbrev e5113 : Expr := (Expr.app e5088 e5112)
private abbrev e5162 : Expr := (Expr.app e5112 e4967)
private abbrev e5163 : Expr := (Expr.pi e5158 e5162)
private abbrev e5129 : Expr := (Expr.app e5113 e4967)
private abbrev e5164 : Expr := (Expr.fvar 5 e122)
private abbrev e5165 : Expr := (Expr.app e201 e5164)
private abbrev e5166 : Expr := (Expr.app e5165 e4940)
private abbrev e5174 : Expr := (Expr.app e4439 e4940)
private abbrev e5182 : Expr := (Expr.pi e5174 e4941)
private abbrev e5175 : Expr := (Expr.app e4943 e4438)
private abbrev e5179 : Expr := (Expr.fvar 3 e5174)
private abbrev e5180 : Expr := (Expr.app e5175 e5179)
private abbrev e5181 : Expr := (Expr.app e4958 e5180)
private abbrev e5176 : Expr := (Expr.app e5175 e5)
private abbrev e5177 : Expr := (Expr.app e4958 e5176)
private abbrev e5178 : Expr := (Expr.pi e5174 e5177)
private abbrev e5115 : Expr := (Expr.app e4958 e5093)
private abbrev e5116 : Expr := (Expr.pi e4974 e5115)
private abbrev e5117 : Expr := (Expr.lam e122 e5116)
private abbrev e5183 : Expr := (Expr.app e5117 e128)
private abbrev e5184 : Expr := (Expr.app e5117 e133)
private abbrev e5185 : Expr := (Expr.app e5117 e8)
private abbrev e5186 : Expr := (Expr.pi e5184 e5185)
private abbrev e5187 : Expr := (Expr.pi e5183 e5186)
private abbrev e5188 : Expr := (Expr.pi e122 e5187)
private abbrev e5118 : Expr := (Expr.app e290 e5117)
private abbrev e5189 : Expr := (Expr.app e5117 e5164)
private abbrev e5190 : Expr := (Expr.pi e5184 e5189)
private abbrev e5191 : Expr := (Expr.pi e5183 e5190)
private abbrev e5167 : Expr := (Expr.app e5118 e5164)
private abbrev e5141 : Expr := (Expr.fvar 4 e4962)
private abbrev e5192 : Expr := (Expr.fvar 5 e5045)
private abbrev e5194 : Expr := (Expr.app e4949 e5192)
private abbrev e5195 : Expr := (Expr.app e4958 e5194)
private abbrev e5193 : Expr := (Expr.app e5141 e5192)
private abbrev e5196 : Expr := (Expr.pi e5045 e4961)
private abbrev e5142 : Expr := (Expr.app e5141 e5)
private abbrev e5143 : Expr := (Expr.lam e5045 e5142)
private abbrev e5168 : Expr := (Expr.app e5167 e5143)
private abbrev e5197 : Expr := (Expr.fvar 4 e4977)
private abbrev e5199 : Expr := (Expr.app e4944 e5197)
private abbrev e5200 : Expr := (Expr.app e4958 e5199)
private abbrev e5198 : Expr := (Expr.app e5041 e5197)
private abbrev e5201 : Expr := (Expr.pi e4977 e4959)
private abbrev e5133 : Expr := (Expr.app e5041 e5)
private abbrev e5134 : Expr := (Expr.lam e4977 e5133)
private abbrev e5169 : Expr := (Expr.app e5168 e5134)
private abbrev e5202 : Expr := (Expr.app e4943 e5164)
private abbrev e5203 : Expr := (Expr.app e5202 e5)
private abbrev e5204 : Expr := (Expr.app e4958 e5203)
private abbrev e5205 : Expr := (Expr.pi e5166 e5204)
private abbrev e5172 : Expr := (Expr.fvar 6 e5166)
private abbrev e5206 : Expr := (Expr.app e5202 e5172)
private abbrev e5207 : Expr := (Expr.app e4958 e5206)
private abbrev e5173 : Expr := (Expr.app e5169 e5172)
private abbrev e5170 : Expr := (Expr.app e5169 e5)
private abbrev e5171 : Expr := (Expr.lam e5166 e5170)
private abbrev e5208 : Expr := (Expr.pi e122 e5116)
private abbrev e5119 : Expr := (Expr.app e5118 e7)
private abbrev e5144 : Expr := (Expr.app e5119 e5143)
private abbrev e5145 : Expr := (Expr.app e5144 e5134)
private abbrev e5146 : Expr := (Expr.app e5145 e5)
private abbrev e5147 : Expr := (Expr.lam e4974 e5146)
private abbrev e5148 : Expr := (Expr.lam e122 e5147)
private abbrev e5211 : Expr := (Expr.app e5112 e5180)
private abbrev e5209 : Expr := (Expr.app e5112 e5176)
private abbrev e5210 : Expr := (Expr.pi e5174 e5209)
private abbrev e5149 : Expr := (Expr.app e5129 e5148)
private abbrev e5212 : Expr := (Expr.pi e4962 e5162)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e5099 : Expr := (Expr.lam e5045 e154)
private abbrev e5120 : Expr := (Expr.app e5119 e5099)
private abbrev e5135 : Expr := (Expr.app e5120 e5134)
private abbrev e5136 : Expr := (Expr.app e5135 e5)
private abbrev e5137 : Expr := (Expr.lam e4974 e5136)
private abbrev e5138 : Expr := (Expr.lam e122 e5137)
private abbrev e5139 : Expr := (Expr.app e5129 e5138)
private abbrev e5140 : Expr := (Expr.lam e4962 e5139)
private abbrev e5213 : Expr := (Expr.pi e4960 e5212)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e5101 : Expr := (Expr.lam e4977 e281)
private abbrev e5121 : Expr := (Expr.app e5120 e5101)
private abbrev e5122 : Expr := (Expr.app e5121 e5)
private abbrev e5123 : Expr := (Expr.lam e4974 e5122)
private abbrev e5124 : Expr := (Expr.lam e122 e5123)
private abbrev e5130 : Expr := (Expr.app e5129 e5124)
private abbrev e5131 : Expr := (Expr.lam e4962 e5130)
private abbrev e5132 : Expr := (Expr.lam e4960 e5131)
private abbrev e5214 : Expr := (Expr.app e5112 e8)
private abbrev e5215 : Expr := (Expr.pi e4962 e5214)
private abbrev e5216 : Expr := (Expr.pi e4960 e5215)
private abbrev e5217 : Expr := (Expr.pi e4941 e5216)
private abbrev e5114 : Expr := (Expr.app e5113 e8)
private abbrev e5125 : Expr := (Expr.app e5114 e5124)
private abbrev e5126 : Expr := (Expr.lam e4962 e5125)
private abbrev e5127 : Expr := (Expr.lam e4960 e5126)
private abbrev e5128 : Expr := (Expr.lam e4941 e5127)
private abbrev e5089 : Expr := (Expr.lam e4941 e281)
private abbrev e5218 : Expr := (Expr.app e5089 e8)
private abbrev e5219 : Expr := (Expr.pi e4952 e5218)
private abbrev e5220 : Expr := (Expr.pi e4947 e5219)
private abbrev e5221 : Expr := (Expr.pi e4941 e5220)
private abbrev e5222 : Expr := (Expr.pi e4942 e5221)
private abbrev e5090 : Expr := (Expr.app e5088 e5089)
private abbrev e5091 : Expr := (Expr.app e5090 e8)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e5094 : Expr := (Expr.app e291 e5093)
private abbrev e5095 : Expr := (Expr.pi e4974 e5094)
private abbrev e5096 : Expr := (Expr.lam e122 e5095)
private abbrev e5097 : Expr := (Expr.app e290 e5096)
private abbrev e5098 : Expr := (Expr.app e5097 e7)
private abbrev e5100 : Expr := (Expr.app e5098 e5099)
private abbrev e5102 : Expr := (Expr.app e5100 e5101)
private abbrev e5103 : Expr := (Expr.app e5102 e5)
private abbrev e5104 : Expr := (Expr.lam e4974 e5103)
private abbrev e5105 : Expr := (Expr.lam e122 e5104)
private abbrev e5106 : Expr := (Expr.app e5091 e5105)
private abbrev e5107 : Expr := (Expr.lam e4952 e5106)
private abbrev e5108 : Expr := (Expr.lam e4947 e5107)
private abbrev e5109 : Expr := (Expr.lam e4941 e5108)
private abbrev e5110 : Expr := (Expr.lam e4942 e5109)
private abbrev e355 : Expr := (Expr.app e117 e343)
private abbrev e356 : Expr := (Expr.lam e355 e281)
private abbrev e5223 : Expr := (Expr.app e356 e8)
private abbrev e5224 : Expr := (Expr.pi e348 e5223)
private abbrev e5225 : Expr := (Expr.pi e341 e5224)
private abbrev e5226 : Expr := (Expr.pi e334 e5225)
private abbrev e5227 : Expr := (Expr.pi e332 e5226)
private abbrev e5228 : Expr := (Expr.pi e1 e5227)
private abbrev e354 : Expr := (Expr.app e278 e343)
private abbrev e357 : Expr := (Expr.app e354 e356)
private abbrev e358 : Expr := (Expr.app e357 e8)
private abbrev e359 : Expr := (Expr.app e75 e169)
private abbrev e360 : Expr := (Expr.app e202 e359)
private abbrev e361 : Expr := (Expr.app e75 e291)
private abbrev e362 : Expr := (Expr.app e202 e361)
private abbrev e293 : Expr := (Expr.bvar 8)
private abbrev e363 : Expr := (Expr.app e75 e293)
private abbrev e364 : Expr := (Expr.app e209 e363)
private abbrev e365 : Expr := (Expr.app e364 e7)
private abbrev e366 : Expr := (Expr.app e365 e5)
private abbrev e367 : Expr := (Expr.app e291 e366)
private abbrev e368 : Expr := (Expr.pi e362 e367)
private abbrev e369 : Expr := (Expr.lam e122 e368)
private abbrev e370 : Expr := (Expr.app e290 e369)
private abbrev e371 : Expr := (Expr.app e370 e7)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e372 : Expr := (Expr.app e75 e286)
private abbrev e373 : Expr := (Expr.app e309 e372)
private abbrev e374 : Expr := (Expr.lam e373 e154)
private abbrev e375 : Expr := (Expr.app e371 e374)
private abbrev e376 : Expr := (Expr.app e316 e372)
private abbrev e377 : Expr := (Expr.lam e376 e281)
private abbrev e378 : Expr := (Expr.app e375 e377)
private abbrev e379 : Expr := (Expr.app e378 e5)
private abbrev e380 : Expr := (Expr.lam e360 e379)
private abbrev e381 : Expr := (Expr.lam e122 e380)
private abbrev e382 : Expr := (Expr.app e358 e381)
private abbrev e383 : Expr := (Expr.lam e348 e382)
private abbrev e384 : Expr := (Expr.lam e341 e383)
private abbrev e385 : Expr := (Expr.lam e334 e384)
private abbrev e386 : Expr := (Expr.lam e332 e385)
private abbrev e387 : Expr := (Expr.lam e1 e386)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 79 1 e13 0
  c4 : G.1.constType 80 0 e20 0
  c9 : G.1.constType 31 1 e49 0
  c11 : G.1.constType 32 0 e61 0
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
  v2 : G.1.constValue 79 e16 0
  v4 : G.1.constValue 80 e39 0
  v22 : G.1.constValue 159 e200 0
  v23 : G.1.constValue 158 e183 0
  v26 : G.1.constValue 157 e167 0
  plain2 : G.1.natOpClass 79 = 0
  elim2 : G.1.eliminator 79 = false
  plain4 : G.1.natOpClass 80 = 0
  elim4 : G.1.eliminator 80 = false
  plain6 : G.1.natOpClass 70 = 0
  elim6 : G.1.eliminator 70 = false
  plain22 : G.1.natOpClass 159 = 0
  elim22 : G.1.eliminator 159 = false
  plain23 : G.1.natOpClass 158 = 0
  elim23 : G.1.eliminator 158 = false
  plain26 : G.1.natOpClass 157 = 0
  elim26 : G.1.eliminator 157 = false
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
  bool : NatReflectsReduction.BoolColumns G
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

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

private theorem h285 (s : Reads G) : Core.Check G.1 G.2 e122 e0 :=
  baseFull (.check_const 15 0 0 [] e0 e0 rfl s.c21 (by lv) ⟨by decide, by decide⟩)

private theorem h301 (s : Reads G) : Core.Check G.1 G.2 e201 e124 :=
  baseFull (.check_const 159 0 0 [] e124 e124 rfl s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h302 (s : Reads G) : Core.Check G.1 G.2 e4438 e122 :=
  baseFull (.check_fvar 2 e122 ⟨by decide, by decide⟩)

private theorem h304 (s : Reads G) : Core.Check G.1 G.2 e4439 e123 :=
  baseFull (.check_app e201 e4438 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h302 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4438] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h315 (s : Reads G) : Core.Check G.1 G.2 e209 e208 :=
  baseFull (.check_const 163 0 0 [] e208 e208 rfl s.c30 (by lv) ⟨by decide, by decide⟩)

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

private theorem h1486 (s : Reads G) : Core.Check G.1 G.2 e290 e4875 :=
  baseFull (.check_const 157 1 0 [Level.zero] e151 e4875 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1546 (s : Reads G) : Core.Check G.1 G.2 e309 e123 :=
  baseFull (.check_app e201 e128 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1579 (s : Reads G) : Core.Check G.1 G.2 e316 e123 :=
  baseFull (.check_app e201 e133 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1900 (s : Reads G) : Core.Check G.1 G.2 e4940 e9 :=
  baseFull (.check_app e75 e4352 e28 e1 e9 e1 e9 (h68 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1902 (s : Reads G) : Core.Check G.1 G.2 e4941 e0 :=
  baseFull (.check_app e117 e4940 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1904 (s : Reads G) : Core.Check G.1 G.2 e4942 e0 :=
  baseFull (.check_pi e4941 e9 e9 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4957] rfl e9 0 (by decide)) (h1902 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1936 (s : Reads G) : Core.Check G.1 G.2 e4958 e4942 :=
  baseFull (.check_fvar 1 e4942 ⟨by decide, by decide⟩)

private theorem h1947 (s : Reads G) : Core.Check G.1 G.2 e4943 e4976 :=
  baseFull (.check_app e209 e4940 e208 e9 e207 e9 e4976 (h315 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1952 (s : Reads G) : Core.Check G.1 G.2 e4944 e4978 :=
  baseFull (.check_app e4943 e133 e4976 e122 e4975 e122 e4978 (h1947 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e4975 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1953 (s : Reads G) : Core.Check G.1 G.2 e4971 e4940 :=
  baseFull (.check_fvar 2 e4940 ⟨by decide, by decide⟩)

private theorem h1954 (s : Reads G) : Core.Red G.1 G.2 e4940 e4979 :=
  baseFull (.red_app e75 e4392 e4352 (h140 s) ⟨by decide, by decide⟩)

private theorem h1955 (s : Reads G) : Core.Red G.1 G.2 e4977 e4980 :=
  baseFull (.red_app e316 e4568 e4940 (h728 s) ⟨by decide, by decide⟩)

private theorem h1956 (s : Reads G) : Core.Red G.1 G.2 e4980 e4981 :=
  baseFull (.red_app e4568 e4574 e4940 (h741 s) ⟨by decide, by decide⟩)

private theorem h1964 (s : Reads G) : Core.Red G.1 G.2 e4981 e4984 :=
  baseFull (.red_beta e9 e4573 e4940 e4984 (by exact plugCorrect [e4940] rfl e4573 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1965 (s : Reads G) : Core.Red G.1 G.2 e4980 e4984 :=
  baseFull (.red_trans e4980 e4981 e4984 (h1956 s) (h1964 s) ⟨by decide, by decide⟩)

private theorem h1966 (s : Reads G) : Core.Red G.1 G.2 e4979 e4985 :=
  baseFull (.red_app e4392 e4397 e4352 (h151 s) ⟨by decide, by decide⟩)

private theorem h1967 (s : Reads G) : Core.Red G.1 G.2 e4985 e4986 :=
  baseFull (.red_app e4397 e4406 e4352 (h184 s) ⟨by decide, by decide⟩)

private theorem h1968 (s : Reads G) : Core.Red G.1 G.2 e4982 e4987 :=
  baseFull (.red_app e4570 e4595 e4940 (h783 s) ⟨by decide, by decide⟩)

private theorem h1969 (s : Reads G) : Core.Red G.1 G.2 e4983 e4988 :=
  baseFull (.red_app e4982 e4987 e195 (h1968 s) ⟨by decide, by decide⟩)

private theorem h1970 (s : Reads G) : Core.Red G.1 G.2 e4984 e4989 :=
  baseFull (.red_app e4983 e4988 e197 (h1969 s) ⟨by decide, by decide⟩)

private theorem h1971 (s : Reads G) : Core.Red G.1 G.2 e4987 e4990 :=
  baseFull (.red_app e4595 e4622 e4940 (h838 s) ⟨by decide, by decide⟩)

private theorem h1991 (s : Reads G) : Core.Red G.1 G.2 e4990 e5000 :=
  baseFull (.red_beta e9 e4621 e4940 e5000 (by exact plugCorrect [e4940] rfl e4621 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1992 (s : Reads G) : Core.Red G.1 G.2 e4987 e5000 :=
  baseFull (.red_trans e4987 e4990 e5000 (h1971 s) (h1991 s) ⟨by decide, by decide⟩)

private theorem h1993 (s : Reads G) : Core.Red G.1 G.2 e4988 e5001 :=
  baseFull (.red_app e4987 e5000 e195 (h1992 s) ⟨by decide, by decide⟩)

private theorem h2001 (s : Reads G) : Core.Red G.1 G.2 e5001 e5005 :=
  baseFull (.red_beta e4601 e4999 e195 e5005 (by exact plugCorrect [e195] rfl e4999 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2002 (s : Reads G) : Core.Red G.1 G.2 e4988 e5005 :=
  baseFull (.red_trans e4988 e5001 e5005 (h1993 s) (h2001 s) ⟨by decide, by decide⟩)

private theorem h2003 (s : Reads G) : Core.Red G.1 G.2 e4989 e5006 :=
  baseFull (.red_app e4988 e5005 e197 (h2002 s) ⟨by decide, by decide⟩)

private theorem h2008 (s : Reads G) : Core.Red G.1 G.2 e5006 e5008 :=
  baseFull (.red_beta e4604 e5004 e197 e5008 (by exact plugCorrect [e197] rfl e5004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2009 (s : Reads G) : Core.Red G.1 G.2 e4989 e5008 :=
  baseFull (.red_trans e4989 e5006 e5008 (h2003 s) (h2008 s) ⟨by decide, by decide⟩)

private theorem h2010 (s : Reads G) : Core.Red G.1 G.2 e4993 e5009 :=
  baseFull (.red_app e4584 e4650 e4992 (h898 s) ⟨by decide, by decide⟩)

private theorem h2011 (s : Reads G) : Core.Red G.1 G.2 e4994 e5010 :=
  baseFull (.red_app e4993 e5009 e133 (h2010 s) ⟨by decide, by decide⟩)

private theorem h2012 (s : Reads G) : Core.Red G.1 G.2 e5003 e5011 :=
  baseFull (.red_app e4994 e5010 e5002 (h2011 s) ⟨by decide, by decide⟩)

private theorem h2013 (s : Reads G) : Core.Red G.1 G.2 e5008 e5012 :=
  baseFull (.red_app e5003 e5011 e5007 (h2012 s) ⟨by decide, by decide⟩)

private theorem h2034 (s : Reads G) : Core.Red G.1 G.2 e5009 e5021 :=
  baseFull (.red_beta e4642 e4649 e4992 e5021 (by exact plugCorrect [e4992] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2035 (s : Reads G) : Core.Red G.1 G.2 e5010 e5022 :=
  baseFull (.red_app e5009 e5021 e133 (h2034 s) ⟨by decide, by decide⟩)

private theorem h2042 (s : Reads G) : Core.Red G.1 G.2 e5022 e5025 :=
  baseFull (.red_beta e122 e5020 e133 e5025 (by exact plugCorrect [e133] rfl e5020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2043 (s : Reads G) : Core.Red G.1 G.2 e5010 e5025 :=
  baseFull (.red_trans e5010 e5022 e5025 (h2035 s) (h2042 s) ⟨by decide, by decide⟩)

private theorem h2044 (s : Reads G) : Core.Red G.1 G.2 e5011 e5026 :=
  baseFull (.red_app e5010 e5025 e5002 (h2043 s) ⟨by decide, by decide⟩)

private theorem h2055 (s : Reads G) : Core.Red G.1 G.2 e5026 e5030 :=
  baseFull (.red_beta e5013 e5024 e5002 e5030 (by exact plugCorrect [e5002] rfl e5024 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2056 (s : Reads G) : Core.Red G.1 G.2 e5011 e5030 :=
  baseFull (.red_trans e5011 e5026 e5030 (h2044 s) (h2055 s) ⟨by decide, by decide⟩)

private theorem h2057 (s : Reads G) : Core.Red G.1 G.2 e5012 e5031 :=
  baseFull (.red_app e5011 e5030 e5007 (h2056 s) ⟨by decide, by decide⟩)

private theorem h2064 (s : Reads G) : Core.Red G.1 G.2 e5031 e5033 :=
  baseFull (.red_beta e5014 e5029 e5007 e5033 (by exact plugCorrect [e5007] rfl e5029 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2075 (s : Reads G) : Core.Red G.1 G.2 e5033 e5036 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e4992) (l := e5002) (r := e5007) (major := e133) (.inl rfl) rfl rfl rfl rfl

private theorem h2084 (s : Reads G) : Core.Red G.1 G.2 e5034 e5038 :=
  baseFull (.red_beta e4642 e4677 e4992 e5038 (by exact plugCorrect [e4992] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2085 (s : Reads G) : Core.Red G.1 G.2 e5035 e5039 :=
  baseFull (.red_app e5034 e5038 e5002 (h2084 s) ⟨by decide, by decide⟩)

private theorem h2087 (s : Reads G) : Core.Red G.1 G.2 e5039 e5037 :=
  baseFull (.red_beta e5013 e5037 e5002 e5037 (by exact plugCorrect [e5002] rfl e5037 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2088 (s : Reads G) : Core.Red G.1 G.2 e5035 e5037 :=
  baseFull (.red_trans e5035 e5039 e5037 (h2085 s) (h2087 s) ⟨by decide, by decide⟩)

private theorem h2089 (s : Reads G) : Core.Red G.1 G.2 e5036 e5040 :=
  baseFull (.red_app e5035 e5037 e5007 (h2088 s) ⟨by decide, by decide⟩)

private theorem h2090 (s : Reads G) : Core.Red G.1 G.2 e5040 e5007 :=
  baseFull (.red_beta e5014 e5 e5007 e5007 (by exact plugCorrect [e5007] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2091 (s : Reads G) : Core.Red G.1 G.2 e5007 e4940 :=
  baseFull (.red_beta e9 e5 e4940 e4940 (by exact plugCorrect [e4940] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2092 (s : Reads G) : Core.Red G.1 G.2 e5040 e4940 :=
  baseFull (.red_trans e5040 e5007 e4940 (h2090 s) (h2091 s) ⟨by decide, by decide⟩)

private theorem h2093 (s : Reads G) : Core.Red G.1 G.2 e5036 e4940 :=
  baseFull (.red_trans e5036 e5040 e4940 (h2089 s) (h2092 s) ⟨by decide, by decide⟩)

private theorem h2094 (s : Reads G) : Core.Red G.1 G.2 e5033 e4940 :=
  baseFull (.red_trans e5033 e5036 e4940 (h2075 s) (h2093 s) ⟨by decide, by decide⟩)

private theorem h2095 (s : Reads G) : Core.Red G.1 G.2 e5031 e4940 :=
  baseFull (.red_trans e5031 e5033 e4940 (h2064 s) (h2094 s) ⟨by decide, by decide⟩)

private theorem h2096 (s : Reads G) : Core.Red G.1 G.2 e5012 e4940 :=
  baseFull (.red_trans e5012 e5031 e4940 (h2057 s) (h2095 s) ⟨by decide, by decide⟩)

private theorem h2101 (s : Reads G) : Core.DefEq G.1 G.2 e4985 e4986 true :=
  baseFull (.defeq_red e4985 e4986 e4986 true true false (h1967 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 70 [] [e74,e4352]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2102 (s : Reads G) : Core.DefEq G.1 G.2 e4979 e4986 true :=
  baseFull (.defeq_red e4979 e4985 e4986 true true true (h1966 s) (fun _ => h2101 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2103 (s : Reads G) : Core.DefEq G.1 G.2 e4940 e4986 true :=
  baseFull (.defeq_red e4940 e4979 e4986 true true true (h1954 s) (fun _ => h2102 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2104 (s : Reads G) : Core.DefEq G.1 G.2 e5012 e4986 true :=
  baseFull (.defeq_red e5012 e4940 e4986 true true true (h2096 s) (fun _ => h2103 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2105 (s : Reads G) : Core.DefEq G.1 G.2 e5008 e4986 true :=
  baseFull (.defeq_red e5008 e5012 e4986 true true true (h2013 s) (fun _ => h2104 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2106 (s : Reads G) : Core.DefEq G.1 G.2 e4989 e4986 true :=
  baseFull (.defeq_red e4989 e5008 e4986 true true true (h2009 s) (fun _ => h2105 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2107 (s : Reads G) : Core.DefEq G.1 G.2 e4984 e4986 true :=
  baseFull (.defeq_red e4984 e4989 e4986 true true true (h1970 s) (fun _ => h2106 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2108 (s : Reads G) : Core.DefEq G.1 G.2 e4986 e4984 true :=
  baseFull (.defeq_symm e4986 e4984 true true (h2107 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2109 (s : Reads G) : Core.DefEq G.1 G.2 e4985 e4984 true :=
  baseFull (.defeq_red e4985 e4986 e4984 true true true (h1967 s) (fun _ => h2108 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2110 (s : Reads G) : Core.DefEq G.1 G.2 e4979 e4984 true :=
  baseFull (.defeq_red e4979 e4985 e4984 true true true (h1966 s) (fun _ => h2109 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2111 (s : Reads G) : Core.DefEq G.1 G.2 e4984 e4979 true :=
  baseFull (.defeq_symm e4984 e4979 true true (h2110 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2112 (s : Reads G) : Core.DefEq G.1 G.2 e4980 e4979 true :=
  baseFull (.defeq_red e4980 e4984 e4979 true true true (h1965 s) (fun _ => h2111 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2113 (s : Reads G) : Core.DefEq G.1 G.2 e4977 e4979 true :=
  baseFull (.defeq_red e4977 e4980 e4979 true true true (h1955 s) (fun _ => h2112 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2114 (s : Reads G) : Core.DefEq G.1 G.2 e4979 e4977 true :=
  baseFull (.defeq_symm e4979 e4977 true true (h2113 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2115 (s : Reads G) : Core.DefEq G.1 G.2 e4940 e4977 true :=
  baseFull (.defeq_red e4940 e4979 e4977 true true true (h1954 s) (fun _ => h2114 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2117 (s : Reads G) : Core.Check G.1 G.2 e4972 e4941 :=
  baseFull (.check_app e4944 e4971 e4978 e4977 e4941 e4940 e4941 (h1952 s) (.inl rfl) (h1953 s) (fun _ => h2115 s) (by exact plugCorrect [e4971] rfl e4941 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2119 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4958 e4972 e4942 e4941 e9 e4941 e9 (h1936 s) (.inl rfl) (h2117 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2120 (s : Reads G) : Core.Check G.1 G.2 e4960 e9 :=
  baseFull (.check_pi e4940 e4959 e4973 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4971] rfl e4959 0 (by decide)) (h1900 s) (.inl rfl) (h2119 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2123 (s : Reads G) : Core.Check G.1 G.2 e4948 e9 :=
  baseFull (.check_app e193 e4940 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2134 (s : Reads G) : Core.Check G.1 G.2 e4949 e5046 :=
  baseFull (.check_app e4943 e128 e4976 e122 e4975 e122 e5046 (h1947 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e4975 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2135 (s : Reads G) : Core.Check G.1 G.2 e5042 e4948 :=
  baseFull (.check_fvar 2 e4948 ⟨by decide, by decide⟩)

private theorem h2136 (s : Reads G) : Core.Red G.1 G.2 e5045 e5047 :=
  baseFull (.red_app e309 e4693 e4940 (h1048 s) ⟨by decide, by decide⟩)

private theorem h2137 (s : Reads G) : Core.Red G.1 G.2 e5047 e5048 :=
  baseFull (.red_app e4693 e4699 e4940 (h1061 s) ⟨by decide, by decide⟩)

private theorem h2142 (s : Reads G) : Core.Red G.1 G.2 e5048 e5051 :=
  baseFull (.red_beta e9 e4698 e4940 e5051 (by exact plugCorrect [e4940] rfl e4698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2143 (s : Reads G) : Core.Red G.1 G.2 e5047 e5051 :=
  baseFull (.red_trans e5047 e5048 e5051 (h2137 s) (h2142 s) ⟨by decide, by decide⟩)

private theorem h2144 (s : Reads G) : Core.Red G.1 G.2 e5049 e5052 :=
  baseFull (.red_app e4695 e4704 e4940 (h1069 s) ⟨by decide, by decide⟩)

private theorem h2145 (s : Reads G) : Core.Red G.1 G.2 e5050 e5053 :=
  baseFull (.red_app e5049 e5052 e195 (h2144 s) ⟨by decide, by decide⟩)

private theorem h2146 (s : Reads G) : Core.Red G.1 G.2 e5051 e5054 :=
  baseFull (.red_app e5050 e5053 e197 (h2145 s) ⟨by decide, by decide⟩)

private theorem h2147 (s : Reads G) : Core.Red G.1 G.2 e5052 e5055 :=
  baseFull (.red_app e4704 e4714 e4940 (h1087 s) ⟨by decide, by decide⟩)

private theorem h2154 (s : Reads G) : Core.Red G.1 G.2 e5055 e5060 :=
  baseFull (.red_beta e9 e4713 e4940 e5060 (by exact plugCorrect [e4940] rfl e4713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2155 (s : Reads G) : Core.Red G.1 G.2 e5052 e5060 :=
  baseFull (.red_trans e5052 e5055 e5060 (h2147 s) (h2154 s) ⟨by decide, by decide⟩)

private theorem h2156 (s : Reads G) : Core.Red G.1 G.2 e5053 e5061 :=
  baseFull (.red_app e5052 e5060 e195 (h2155 s) ⟨by decide, by decide⟩)

private theorem h2161 (s : Reads G) : Core.Red G.1 G.2 e5061 e5064 :=
  baseFull (.red_beta e4601 e5059 e195 e5064 (by exact plugCorrect [e195] rfl e5059 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2162 (s : Reads G) : Core.Red G.1 G.2 e5053 e5064 :=
  baseFull (.red_trans e5053 e5061 e5064 (h2156 s) (h2161 s) ⟨by decide, by decide⟩)

private theorem h2163 (s : Reads G) : Core.Red G.1 G.2 e5054 e5065 :=
  baseFull (.red_app e5053 e5064 e197 (h2162 s) ⟨by decide, by decide⟩)

private theorem h2166 (s : Reads G) : Core.Red G.1 G.2 e5065 e5066 :=
  baseFull (.red_beta e4604 e5063 e197 e5066 (by exact plugCorrect [e197] rfl e5063 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2167 (s : Reads G) : Core.Red G.1 G.2 e5054 e5066 :=
  baseFull (.red_trans e5054 e5065 e5066 (h2163 s) (h2166 s) ⟨by decide, by decide⟩)

private theorem h2168 (s : Reads G) : Core.Red G.1 G.2 e5056 e5067 :=
  baseFull (.red_app e4993 e5009 e128 (h2010 s) ⟨by decide, by decide⟩)

private theorem h2169 (s : Reads G) : Core.Red G.1 G.2 e5062 e5068 :=
  baseFull (.red_app e5056 e5067 e5002 (h2168 s) ⟨by decide, by decide⟩)

private theorem h2170 (s : Reads G) : Core.Red G.1 G.2 e5066 e5069 :=
  baseFull (.red_app e5062 e5068 e5007 (h2169 s) ⟨by decide, by decide⟩)

private theorem h2171 (s : Reads G) : Core.Red G.1 G.2 e5067 e5070 :=
  baseFull (.red_app e5009 e5021 e128 (h2034 s) ⟨by decide, by decide⟩)

private theorem h2178 (s : Reads G) : Core.Red G.1 G.2 e5070 e5073 :=
  baseFull (.red_beta e122 e5020 e128 e5073 (by exact plugCorrect [e128] rfl e5020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2179 (s : Reads G) : Core.Red G.1 G.2 e5067 e5073 :=
  baseFull (.red_trans e5067 e5070 e5073 (h2171 s) (h2178 s) ⟨by decide, by decide⟩)

private theorem h2180 (s : Reads G) : Core.Red G.1 G.2 e5068 e5074 :=
  baseFull (.red_app e5067 e5073 e5002 (h2179 s) ⟨by decide, by decide⟩)

private theorem h2184 (s : Reads G) : Core.Red G.1 G.2 e5074 e5076 :=
  baseFull (.red_beta e5013 e5072 e5002 e5076 (by exact plugCorrect [e5002] rfl e5072 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2185 (s : Reads G) : Core.Red G.1 G.2 e5068 e5076 :=
  baseFull (.red_trans e5068 e5074 e5076 (h2180 s) (h2184 s) ⟨by decide, by decide⟩)

private theorem h2186 (s : Reads G) : Core.Red G.1 G.2 e5069 e5077 :=
  baseFull (.red_app e5068 e5076 e5007 (h2185 s) ⟨by decide, by decide⟩)

private theorem h2189 (s : Reads G) : Core.Red G.1 G.2 e5077 e5078 :=
  baseFull (.red_beta e5014 e5075 e5007 e5078 (by exact plugCorrect [e5007] rfl e5075 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2196 (s : Reads G) : Core.Red G.1 G.2 e5078 e5081 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e4992) (l := e5002) (r := e5007) (major := e128) (.inl rfl) rfl rfl rfl rfl

private theorem h2200 (s : Reads G) : Core.Red G.1 G.2 e5079 e5083 :=
  baseFull (.red_beta e4642 e4740 e4992 e5083 (by exact plugCorrect [e4992] rfl e4740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2201 (s : Reads G) : Core.Red G.1 G.2 e5080 e5084 :=
  baseFull (.red_app e5079 e5083 e5002 (h2200 s) ⟨by decide, by decide⟩)

private theorem h2203 (s : Reads G) : Core.Red G.1 G.2 e5084 e5085 :=
  baseFull (.red_beta e5013 e5082 e5002 e5085 (by exact plugCorrect [e5002] rfl e5082 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2204 (s : Reads G) : Core.Red G.1 G.2 e5080 e5085 :=
  baseFull (.red_trans e5080 e5084 e5085 (h2201 s) (h2203 s) ⟨by decide, by decide⟩)

private theorem h2205 (s : Reads G) : Core.Red G.1 G.2 e5081 e5086 :=
  baseFull (.red_app e5080 e5085 e5007 (h2204 s) ⟨by decide, by decide⟩)

private theorem h2207 (s : Reads G) : Core.Red G.1 G.2 e5086 e5002 :=
  baseFull (.red_beta e5014 e5002 e5007 e5002 (by exact plugCorrect [e5007] rfl e5002 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2210 (s : Reads G) : Core.Red G.1 G.2 e5002 e4948 :=
  baseFull (.red_beta e9 e194 e4940 e4948 (by exact plugCorrect [e4940] rfl e194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2211 (s : Reads G) : Core.Red G.1 G.2 e5086 e4948 :=
  baseFull (.red_trans e5086 e5002 e4948 (h2207 s) (h2210 s) ⟨by decide, by decide⟩)

private theorem h2212 (s : Reads G) : Core.Red G.1 G.2 e5081 e4948 :=
  baseFull (.red_trans e5081 e5086 e4948 (h2205 s) (h2211 s) ⟨by decide, by decide⟩)

private theorem h2213 (s : Reads G) : Core.Red G.1 G.2 e5078 e4948 :=
  baseFull (.red_trans e5078 e5081 e4948 (h2196 s) (h2212 s) ⟨by decide, by decide⟩)

private theorem h2214 (s : Reads G) : Core.Red G.1 G.2 e5077 e4948 :=
  baseFull (.red_trans e5077 e5078 e4948 (h2189 s) (h2213 s) ⟨by decide, by decide⟩)

private theorem h2215 (s : Reads G) : Core.Red G.1 G.2 e5069 e4948 :=
  baseFull (.red_trans e5069 e5077 e4948 (h2186 s) (h2214 s) ⟨by decide, by decide⟩)

private theorem h2218 (s : Reads G) : Core.DefEq G.1 G.2 e5069 e4948 true :=
  baseFull (.defeq_red e5069 e4948 e4948 true true false (h2215 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 155 [] [e4940]) s.elim28 s.plain28) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2219 (s : Reads G) : Core.DefEq G.1 G.2 e5066 e4948 true :=
  baseFull (.defeq_red e5066 e5069 e4948 true true true (h2170 s) (fun _ => h2218 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2220 (s : Reads G) : Core.DefEq G.1 G.2 e5054 e4948 true :=
  baseFull (.defeq_red e5054 e5066 e4948 true true true (h2167 s) (fun _ => h2219 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2221 (s : Reads G) : Core.DefEq G.1 G.2 e5051 e4948 true :=
  baseFull (.defeq_red e5051 e5054 e4948 true true true (h2146 s) (fun _ => h2220 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2222 (s : Reads G) : Core.DefEq G.1 G.2 e5047 e4948 true :=
  baseFull (.defeq_red e5047 e5051 e4948 true true true (h2143 s) (fun _ => h2221 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2223 (s : Reads G) : Core.DefEq G.1 G.2 e5045 e4948 true :=
  baseFull (.defeq_red e5045 e5047 e4948 true true true (h2136 s) (fun _ => h2222 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2224 (s : Reads G) : Core.DefEq G.1 G.2 e4948 e5045 true :=
  baseFull (.defeq_symm e4948 e5045 true true (h2223 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2226 (s : Reads G) : Core.Check G.1 G.2 e5043 e4941 :=
  baseFull (.check_app e4949 e5042 e5046 e5045 e4941 e4948 e4941 (h2134 s) (.inl rfl) (h2135 s) (fun _ => h2224 s) (by exact plugCorrect [e5042] rfl e4941 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2228 (s : Reads G) : Core.Check G.1 G.2 e5044 e9 :=
  baseFull (.check_app e4958 e5043 e4942 e4941 e9 e4941 e9 (h1936 s) (.inl rfl) (h2226 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5043] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2229 (s : Reads G) : Core.Check G.1 G.2 e4962 e9 :=
  baseFull (.check_pi e4948 e4961 e5044 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5042] rfl e4961 0 (by decide)) (h2123 s) (.inl rfl) (h2228 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2231 (s : Reads G) : Core.Check G.1 G.2 e4967 e4941 :=
  baseFull (.check_fvar 2 e4941 ⟨by decide, by decide⟩)

private theorem h2233 (s : Reads G) : Core.Check G.1 G.2 e4968 e9 :=
  baseFull (.check_app e4958 e4967 e4942 e4941 e9 e4941 e9 (h1936 s) (.inl rfl) (h2231 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2234 (s : Reads G) : Core.Check G.1 G.2 e4969 e9 :=
  baseFull (.check_pi e4962 e4968 e4968 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5087] rfl e4968 0 (by decide)) (h2229 s) (.inl rfl) (h2233 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2235 (s : Reads G) : Core.Check G.1 G.2 e4970 e9 :=
  baseFull (.check_pi e4960 e4969 e4969 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5041] rfl e4969 0 (by decide)) (h2120 s) (.inl rfl) (h2234 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2236 (s : Reads G) : Core.Check G.1 G.2 e4966 e9 :=
  baseFull (.check_pi e4941 e4965 e4970 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4967] rfl e4965 0 (by decide)) (h1902 s) (.inl rfl) (h2235 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2237 (s : Reads G) : Core.Check G.1 G.2 e4956 e9 :=
  baseFull (.check_pi e4942 e4955 e4966 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4958] rfl e4955 0 (by decide)) (h1904 s) (.inl rfl) (h2236 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2238 (s : Reads G) : Core.Check G.1 G.2 e353 e9 :=
  baseFull (.check_pi e1 e352 e4956 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e352 0 (by decide)) (h1 s) (.inl rfl) (h2237 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2392 (s : Reads G) : Core.Check G.1 G.2 e5088 e5155 :=
  baseFull (.check_app e278 e4940 e4849 e9 e4848 e9 e5155 (h1407 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e4848 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2397 (s : Reads G) : Core.Check G.1 G.2 e5112 e4942 :=
  baseFull (.check_lam e4941 e5111 e4968 e9 e9 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4967] rfl e5111 0 (by decide)) (h1902 s) (.inl rfl) (h2233 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2412 (s : Reads G) : Core.Check G.1 G.2 e5113 e5161 :=
  baseFull (.check_app e5088 e5112 e5155 e4942 e5154 e4942 e5161 (h2392 s) (.inl rfl) (h2397 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5112] rfl e5154 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2418 (s : Reads G) : Core.Check G.1 G.2 e5129 e5163 :=
  baseFull (.check_app e5113 e4967 e5161 e4941 e5160 e4941 e5163 (h2412 s) (.inl rfl) (h2231 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e5160 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2435 (s : Reads G) : Core.Check G.1 G.2 e5164 e122 :=
  baseFull (.check_fvar 5 e122 ⟨by decide, by decide⟩)

private theorem h2437 (s : Reads G) : Core.Check G.1 G.2 e5165 e123 :=
  baseFull (.check_app e201 e5164 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h2435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5164] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2438 (s : Reads G) : Core.Check G.1 G.2 e5166 e9 :=
  baseFull (.check_app e5165 e4940 e123 e9 e9 e9 e9 (h2437 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2451 (s : Reads G) : Core.Check G.1 G.2 e5174 e9 :=
  baseFull (.check_app e4439 e4940 e123 e9 e9 e9 e9 (h304 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2460 (s : Reads G) : Core.Check G.1 G.2 e5175 e5182 :=
  baseFull (.check_app e4943 e4438 e4976 e122 e4975 e122 e5182 (h1947 s) (.inl rfl) (h302 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4438] rfl e4975 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2461 (s : Reads G) : Core.Check G.1 G.2 e5179 e5174 :=
  baseFull (.check_fvar 3 e5174 ⟨by decide, by decide⟩)

private theorem h2463 (s : Reads G) : Core.Check G.1 G.2 e5180 e4941 :=
  baseFull (.check_app e5175 e5179 e5182 e5174 e4941 e5174 e4941 (h2460 s) (.inl rfl) (h2461 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5179] rfl e4941 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2465 (s : Reads G) : Core.Check G.1 G.2 e5181 e9 :=
  baseFull (.check_app e4958 e5180 e4942 e4941 e9 e4941 e9 (h1936 s) (.inl rfl) (h2463 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5180] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2466 (s : Reads G) : Core.Check G.1 G.2 e5178 e9 :=
  baseFull (.check_pi e5174 e5177 e5181 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5179] rfl e5177 0 (by decide)) (h2451 s) (.inl rfl) (h2465 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h2468 (s : Reads G) : Core.Check G.1 G.2 e5117 e4874 :=
  baseFull (.check_lam e122 e5116 e5178 e9 e9 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4438] rfl e5116 0 (by decide)) (h285 s) (.inl rfl) (h2466 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2483 (s : Reads G) : Core.Check G.1 G.2 e5118 e5188 :=
  baseFull (.check_app e290 e5117 e4875 e4874 e150 e4874 e5188 (h1486 s) (.inl rfl) (h2468 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5117] rfl e150 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2491 (s : Reads G) : Core.Check G.1 G.2 e5167 e5191 :=
  baseFull (.check_app e5118 e5164 e5188 e122 e5187 e122 e5191 (h2483 s) (.inl rfl) (h2435 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5164] rfl e5187 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2492 (s : Reads G) : Core.Check G.1 G.2 e5045 e9 :=
  baseFull (.check_app e309 e4940 e123 e9 e9 e9 e9 (h1546 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2497 (s : Reads G) : Core.Check G.1 G.2 e5141 e4962 :=
  baseFull (.check_fvar 4 e4962 ⟨by decide, by decide⟩)

private theorem h2498 (s : Reads G) : Core.Check G.1 G.2 e5192 e5045 :=
  baseFull (.check_fvar 5 e5045 ⟨by decide, by decide⟩)

private theorem h2503 (s : Reads G) : Core.Check G.1 G.2 e5193 e5195 :=
  baseFull (.check_app e5141 e5192 e4962 e4948 e4961 e5045 e5195 (h2497 s) (.inl rfl) (h2498 s) (fun _ => h2223 s) (by exact plugCorrect [e5192] rfl e4961 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2509 (s : Reads G) : Core.Check G.1 G.2 e5143 e5196 :=
  baseFull (.check_lam e5045 e5142 e5193 e5195 e4961 e9 5 Level.zero (by decide) (by exact plugCorrect [e5192] rfl e5142 0 (by decide)) (h2492 s) (.inl rfl) (h2503 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2516 (s : Reads G) : Core.Red G.1 G.2 e5183 e5196 :=
  baseFull (.red_beta e122 e5116 e128 e5196 (by exact plugCorrect [e128] rfl e5116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2519 (s : Reads G) : Core.DefEq G.1 G.2 e5183 e5196 true :=
  baseFull (.defeq_red e5183 e5196 e5196 true true false (h2516 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5196 [] (Spine.spine_head e5196 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2520 (s : Reads G) : Core.DefEq G.1 G.2 e5196 e5183 true :=
  baseFull (.defeq_symm e5196 e5183 true true (h2519 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2522 (s : Reads G) : Core.Check G.1 G.2 e5168 e5190 :=
  baseFull (.check_app e5167 e5143 e5191 e5183 e5190 e5196 e5190 (h2491 s) (.inl rfl) (h2509 s) (fun _ => h2520 s) (by exact plugCorrect [e5143] rfl e5190 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2523 (s : Reads G) : Core.Check G.1 G.2 e4977 e9 :=
  baseFull (.check_app e316 e4940 e123 e9 e9 e9 e9 (h1579 s) (.inl rfl) (h1900 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4940] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2528 (s : Reads G) : Core.Check G.1 G.2 e5041 e4960 :=
  baseFull (.check_fvar 3 e4960 ⟨by decide, by decide⟩)

private theorem h2529 (s : Reads G) : Core.Check G.1 G.2 e5197 e4977 :=
  baseFull (.check_fvar 4 e4977 ⟨by decide, by decide⟩)

private theorem h2530 (s : Reads G) : Core.DefEq G.1 G.2 e4984 e4985 true :=
  baseFull (.defeq_symm e4984 e4985 true true (h2109 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2531 (s : Reads G) : Core.DefEq G.1 G.2 e4980 e4985 true :=
  baseFull (.defeq_red e4980 e4984 e4985 true true true (h1965 s) (fun _ => h2530 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2532 (s : Reads G) : Core.DefEq G.1 G.2 e4985 e4980 true :=
  baseFull (.defeq_symm e4985 e4980 true true (h2531 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2533 (s : Reads G) : Core.DefEq G.1 G.2 e4979 e4980 true :=
  baseFull (.defeq_red e4979 e4985 e4980 true true true (h1966 s) (fun _ => h2532 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2534 (s : Reads G) : Core.DefEq G.1 G.2 e4940 e4980 true :=
  baseFull (.defeq_red e4940 e4979 e4980 true true true (h1954 s) (fun _ => h2533 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2535 (s : Reads G) : Core.DefEq G.1 G.2 e4980 e4940 true :=
  baseFull (.defeq_symm e4980 e4940 true true (h2534 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2536 (s : Reads G) : Core.DefEq G.1 G.2 e4977 e4940 true :=
  baseFull (.defeq_red e4977 e4980 e4940 true true true (h1955 s) (fun _ => h2535 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2541 (s : Reads G) : Core.Check G.1 G.2 e5198 e5200 :=
  baseFull (.check_app e5041 e5197 e4960 e4940 e4959 e4977 e5200 (h2528 s) (.inl rfl) (h2529 s) (fun _ => h2536 s) (by exact plugCorrect [e5197] rfl e4959 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2547 (s : Reads G) : Core.Check G.1 G.2 e5134 e5201 :=
  baseFull (.check_lam e4977 e5133 e5198 e5200 e4959 e9 4 Level.zero (by decide) (by exact plugCorrect [e5197] rfl e5133 0 (by decide)) (h2523 s) (.inl rfl) (h2541 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2554 (s : Reads G) : Core.Red G.1 G.2 e5184 e5201 :=
  baseFull (.red_beta e122 e5116 e133 e5201 (by exact plugCorrect [e133] rfl e5116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2557 (s : Reads G) : Core.DefEq G.1 G.2 e5184 e5201 true :=
  baseFull (.defeq_red e5184 e5201 e5201 true true false (h2554 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e5201 [] (Spine.spine_head e5201 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2558 (s : Reads G) : Core.DefEq G.1 G.2 e5201 e5184 true :=
  baseFull (.defeq_symm e5201 e5184 true true (h2557 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2560 (s : Reads G) : Core.Check G.1 G.2 e5169 e5189 :=
  baseFull (.check_app e5168 e5134 e5190 e5184 e5189 e5201 e5189 (h2522 s) (.inl rfl) (h2547 s) (fun _ => h2558 s) (by exact plugCorrect [e5134] rfl e5189 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2567 (s : Reads G) : Core.Red G.1 G.2 e5189 e5205 :=
  baseFull (.red_beta e122 e5116 e5164 e5205 (by exact plugCorrect [e5164] rfl e5116 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2568 (s : Reads G) : Core.Check G.1 G.2 e5172 e5166 :=
  baseFull (.check_fvar 6 e5166 ⟨by decide, by decide⟩)

private theorem h2573 (s : Reads G) : Core.Check G.1 G.2 e5173 e5207 :=
  baseFull (.check_app e5169 e5172 e5189 e5166 e5204 e5166 e5207 (h2560 s) (.inr (h2567 s)) (h2568 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5172] rfl e5204 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2579 (s : Reads G) : Core.Check G.1 G.2 e5171 e5205 :=
  baseFull (.check_lam e5166 e5170 e5173 e5207 e5204 e9 6 Level.zero (by decide) (by exact plugCorrect [e5172] rfl e5170 0 (by decide)) (h2438 s) (.inl rfl) (h2573 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2593 (s : Reads G) : Core.Check G.1 G.2 e5148 e5208 :=
  baseFull (.check_lam e122 e5147 e5171 e5205 e5116 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5164] rfl e5147 0 (by decide)) (h285 s) (.inl rfl) (h2579 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2603 (s : Reads G) : Core.Red G.1 G.2 e5211 e5181 :=
  baseFull (.red_beta e4941 e5111 e5180 e5181 (by exact plugCorrect [e5180] rfl e5111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2607 (s : Reads G) : Core.DefEq G.1 G.2 e5211 e5181 true :=
  baseFull (.defeq_red e5211 e5181 e5181 true true false (h2603 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4958 [e5180] (Spine.spine_app _ e5180 _ [] (Spine.spine_head e4958 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2608 (s : Reads G) : Core.DefEq G.1 G.2 e5181 e5211 true :=
  baseFull (.defeq_symm e5181 e5211 true true (h2607 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2609 (s : Reads G) : Core.DefEq G.1 G.2 e5178 e5210 true :=
  baseFull (.defeq_pi e5174 e5174 e5177 e5209 e5181 e5211 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5179] rfl e5177 0 (by decide)) (by exact plugCorrect [e5179] rfl e5209 0 (by decide)) (fun _ => h2608 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2610 (s : Reads G) : Core.DefEq G.1 G.2 e5208 e5158 true :=
  baseFull (.defeq_pi e122 e122 e5116 e5157 e5178 e5210 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4438] rfl e5116 0 (by decide)) (by exact plugCorrect [e4438] rfl e5157 0 (by decide)) (fun _ => h2609 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2612 (s : Reads G) : Core.Check G.1 G.2 e5149 e5162 :=
  baseFull (.check_app e5129 e5148 e5163 e5158 e5162 e5208 e5162 (h2418 s) (.inl rfl) (h2593 s) (fun _ => h2610 s) (by exact plugCorrect [e5148] rfl e5162 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2614 (s : Reads G) : Core.Check G.1 G.2 e5140 e5212 :=
  baseFull (.check_lam e4962 e5139 e5149 e5162 e5162 e9 4 Level.zero (by decide) (by exact plugCorrect [e5141] rfl e5139 0 (by decide)) (h2229 s) (.inl rfl) (h2612 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2616 (s : Reads G) : Core.Check G.1 G.2 e5132 e5213 :=
  baseFull (.check_lam e4960 e5131 e5140 e5212 e5212 e9 3 Level.zero (by decide) (by exact plugCorrect [e5041] rfl e5131 0 (by decide)) (h2120 s) (.inl rfl) (h2614 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2624 (s : Reads G) : Core.Check G.1 G.2 e5128 e5217 :=
  baseFull (.check_lam e4941 e5127 e5132 e5213 e5216 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4967] rfl e5127 0 (by decide)) (h1902 s) (.inl rfl) (h2616 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2646 (s : Reads G) : Core.Check G.1 G.2 e5110 e5222 :=
  baseFull (.check_lam e4942 e5109 e5128 e5217 e5221 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4958] rfl e5109 0 (by decide)) (h1904 s) (.inl rfl) (h2624 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2689 (s : Reads G) : Core.Check G.1 G.2 e387 e5228 :=
  baseFull (.check_lam e1 e386 e5110 e5222 e5227 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e386 0 (by decide)) (h1 s) (.inl rfl) (h2646 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h2705 (s : Reads G) : Core.Red G.1 G.2 e5162 e4968 :=
  baseFull (.red_beta e4941 e5111 e4967 e4968 (by exact plugCorrect [e4967] rfl e5111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2708 (s : Reads G) : Core.DefEq G.1 G.2 e5162 e4968 true :=
  baseFull (.defeq_red e5162 e4968 e4968 true true false (h2705 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4958 [e4967] (Spine.spine_app _ e4967 _ [] (Spine.spine_head e4958 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h2709 (s : Reads G) : Core.DefEq G.1 G.2 e5212 e4969 true :=
  baseFull (.defeq_pi e4962 e4962 e5162 e4968 e5162 e4968 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5087] rfl e5162 0 (by decide)) (by exact plugCorrect [e5087] rfl e4968 0 (by decide)) (fun _ => h2708 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2710 (s : Reads G) : Core.DefEq G.1 G.2 e5213 e4970 true :=
  baseFull (.defeq_pi e4960 e4960 e5212 e4969 e5212 e4969 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5041] rfl e5212 0 (by decide)) (by exact plugCorrect [e5041] rfl e4969 0 (by decide)) (fun _ => h2709 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2711 (s : Reads G) : Core.DefEq G.1 G.2 e5217 e4966 true :=
  baseFull (.defeq_pi e4941 e4941 e5216 e4965 e5213 e4970 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4967] rfl e5216 0 (by decide)) (by exact plugCorrect [e4967] rfl e4965 0 (by decide)) (fun _ => h2710 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2712 (s : Reads G) : Core.DefEq G.1 G.2 e5222 e4956 true :=
  baseFull (.defeq_pi e4942 e4942 e5221 e4955 e5217 e4966 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4958] rfl e5221 0 (by decide)) (by exact plugCorrect [e4958] rfl e4955 0 (by decide)) (fun _ => h2711 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h2713 (s : Reads G) : Core.DefEq G.1 G.2 e5228 e353 true :=
  baseFull (.defeq_pi e1 e1 e5227 e352 e5222 e4956 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e5227 0 (by decide)) (by exact plugCorrect [e4352] rfl e352 0 (by decide)) (fun _ => h2712 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e353
def declValue : Expr := e387
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "modCore_lt") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h2238 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h2689 s,.inr (relax (h2713 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 15 => (ConLeche.Name.str .anonymous "Bool")
  | 159 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "Reflects")
  | 157 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "casesOn")
  | 16 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "false")
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 1108 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "casesOn")
  | 163 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "intro")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1134).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1134)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatModCore_ltMatch_1_1
