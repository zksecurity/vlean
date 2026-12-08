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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatMod_ltMatch_1_1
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
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e4353 : Expr := (Expr.app e32 e4352)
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
private abbrev e4523 : Expr := (Expr.app e97 e4522)
private abbrev e4524 : Expr := (Expr.app e4523 e4353)
private abbrev e4525 : Expr := (Expr.app e117 e4524)
private abbrev e4526 : Expr := (Expr.pi e4525 e9)
private abbrev e4544 : Expr := (Expr.fvar 2 e4525)
private abbrev e4545 : Expr := (Expr.fvar 2 e4526)
private abbrev e4561 : Expr := (Expr.app e202 e4524)
private abbrev e4562 : Expr := (Expr.pi e4561 e4525)
private abbrev e4563 : Expr := (Expr.pi e122 e4562)
private abbrev e4527 : Expr := (Expr.app e209 e4524)
private abbrev e316 : Expr := (Expr.app e201 e133)
private abbrev e4564 : Expr := (Expr.app e316 e4524)
private abbrev e4565 : Expr := (Expr.pi e4564 e4525)
private abbrev e4528 : Expr := (Expr.app e4527 e133)
private abbrev e4558 : Expr := (Expr.fvar 3 e4524)
private abbrev e4566 : Expr := (Expr.app e4385 e4522)
private abbrev e4567 : Expr := (Expr.app e4566 e4353)
private abbrev e4568 : Expr := (Expr.app e200 e133)
private abbrev e4569 : Expr := (Expr.app e4568 e4524)
private abbrev e4570 : Expr := (Expr.app e187 e133)
private abbrev e4571 : Expr := (Expr.app e4570 e5)
private abbrev e4572 : Expr := (Expr.app e4571 e195)
private abbrev e4573 : Expr := (Expr.app e4572 e197)
private abbrev e4574 : Expr := (Expr.lam e9 e4573)
private abbrev e4575 : Expr := (Expr.app e4574 e4524)
private abbrev e4576 : Expr := (Expr.app e4570 e4524)
private abbrev e4577 : Expr := (Expr.app e4576 e195)
private abbrev e4578 : Expr := (Expr.app e4577 e197)
private abbrev e4579 : Expr := (Expr.app e4401 e4522)
private abbrev e4580 : Expr := (Expr.app e4579 e4353)
private abbrev e4581 : Expr := (Expr.app e30 e4522)
private abbrev e4582 : Expr := (Expr.app e4581 e4353)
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
private abbrev e4596 : Expr := (Expr.app e4595 e4524)
private abbrev e4597 : Expr := (Expr.app e4596 e195)
private abbrev e4598 : Expr := (Expr.app e4597 e197)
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
private abbrev e4623 : Expr := (Expr.app e4622 e4524)
private abbrev e4624 : Expr := (Expr.app e4605 e4524)
private abbrev e4625 : Expr := (Expr.lam e122 e4624)
private abbrev e4626 : Expr := (Expr.app e4584 e4625)
private abbrev e4627 : Expr := (Expr.app e4626 e133)
private abbrev e4628 : Expr := (Expr.app e7 e4524)
private abbrev e4629 : Expr := (Expr.app e4627 e4628)
private abbrev e4630 : Expr := (Expr.app e5 e4524)
private abbrev e4631 : Expr := (Expr.app e4629 e4630)
private abbrev e4632 : Expr := (Expr.lam e4604 e4631)
private abbrev e4633 : Expr := (Expr.lam e4601 e4632)
private abbrev e4634 : Expr := (Expr.app e4633 e195)
private abbrev e4635 : Expr := (Expr.app e195 e4524)
private abbrev e4636 : Expr := (Expr.app e4627 e4635)
private abbrev e4637 : Expr := (Expr.app e4636 e4630)
private abbrev e4638 : Expr := (Expr.lam e4604 e4637)
private abbrev e4639 : Expr := (Expr.app e4638 e197)
private abbrev e4640 : Expr := (Expr.app e197 e4524)
private abbrev e4641 : Expr := (Expr.app e4636 e4640)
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
private abbrev e4651 : Expr := (Expr.app e4650 e4625)
private abbrev e4652 : Expr := (Expr.app e4651 e133)
private abbrev e4653 : Expr := (Expr.app e4652 e4635)
private abbrev e4654 : Expr := (Expr.app e4653 e4640)
private abbrev e4655 : Expr := (Expr.app e4625 e128)
private abbrev e4656 : Expr := (Expr.app e4625 e133)
private abbrev e4657 : Expr := (Expr.app e1592 e4625)
private abbrev e4658 : Expr := (Expr.app e4657 e7)
private abbrev e4659 : Expr := (Expr.app e4658 e5)
private abbrev e4660 : Expr := (Expr.app e4659 e8)
private abbrev e4661 : Expr := (Expr.lam e4656 e4660)
private abbrev e4662 : Expr := (Expr.lam e4655 e4661)
private abbrev e4663 : Expr := (Expr.lam e122 e4662)
private abbrev e4664 : Expr := (Expr.app e4663 e133)
private abbrev e4665 : Expr := (Expr.app e4659 e133)
private abbrev e4666 : Expr := (Expr.lam e4656 e4665)
private abbrev e4667 : Expr := (Expr.lam e4655 e4666)
private abbrev e4668 : Expr := (Expr.app e4667 e4635)
private abbrev e4669 : Expr := (Expr.app e4657 e4635)
private abbrev e4670 : Expr := (Expr.app e4669 e5)
private abbrev e4671 : Expr := (Expr.app e4670 e133)
private abbrev e4672 : Expr := (Expr.lam e4656 e4671)
private abbrev e4673 : Expr := (Expr.app e4672 e4640)
private abbrev e4674 : Expr := (Expr.app e4669 e4640)
private abbrev e4675 : Expr := (Expr.app e4674 e133)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e4680 : Expr := (Expr.app e4679 e4625)
private abbrev e4681 : Expr := (Expr.app e4680 e4635)
private abbrev e4682 : Expr := (Expr.app e4681 e4640)
private abbrev e4683 : Expr := (Expr.lam e4656 e5)
private abbrev e4684 : Expr := (Expr.lam e4655 e4683)
private abbrev e4685 : Expr := (Expr.app e4684 e4635)
private abbrev e4686 : Expr := (Expr.app e4683 e4640)
private abbrev e4559 : Expr := (Expr.app e4528 e4558)
private abbrev e4560 : Expr := (Expr.app e4545 e4559)
private abbrev e4529 : Expr := (Expr.app e4528 e5)
private abbrev e4546 : Expr := (Expr.app e4545 e4529)
private abbrev e4547 : Expr := (Expr.pi e4524 e4546)
private abbrev e4532 : Expr := (Expr.app e193 e4524)
private abbrev e309 : Expr := (Expr.app e201 e128)
private abbrev e4691 : Expr := (Expr.app e309 e4524)
private abbrev e4692 : Expr := (Expr.pi e4691 e4525)
private abbrev e4533 : Expr := (Expr.app e4527 e128)
private abbrev e4688 : Expr := (Expr.fvar 3 e4532)
private abbrev e4693 : Expr := (Expr.app e200 e128)
private abbrev e4694 : Expr := (Expr.app e4693 e4524)
private abbrev e4695 : Expr := (Expr.app e187 e128)
private abbrev e4696 : Expr := (Expr.app e4695 e5)
private abbrev e4697 : Expr := (Expr.app e4696 e195)
private abbrev e4698 : Expr := (Expr.app e4697 e197)
private abbrev e4699 : Expr := (Expr.lam e9 e4698)
private abbrev e4700 : Expr := (Expr.app e4699 e4524)
private abbrev e4701 : Expr := (Expr.app e4695 e4524)
private abbrev e4702 : Expr := (Expr.app e4701 e195)
private abbrev e4703 : Expr := (Expr.app e4702 e197)
private abbrev e4704 : Expr := (Expr.app e4594 e128)
private abbrev e4705 : Expr := (Expr.app e4704 e4524)
private abbrev e4706 : Expr := (Expr.app e4705 e195)
private abbrev e4707 : Expr := (Expr.app e4706 e197)
private abbrev e4708 : Expr := (Expr.app e4615 e128)
private abbrev e4709 : Expr := (Expr.app e4608 e128)
private abbrev e4710 : Expr := (Expr.app e4709 e175)
private abbrev e4711 : Expr := (Expr.app e4710 e177)
private abbrev e4712 : Expr := (Expr.lam e4604 e4711)
private abbrev e4713 : Expr := (Expr.lam e4601 e4712)
private abbrev e4714 : Expr := (Expr.lam e9 e4713)
private abbrev e4715 : Expr := (Expr.app e4714 e4524)
private abbrev e4716 : Expr := (Expr.app e4626 e128)
private abbrev e4717 : Expr := (Expr.app e4716 e4628)
private abbrev e4718 : Expr := (Expr.app e4717 e4630)
private abbrev e4719 : Expr := (Expr.lam e4604 e4718)
private abbrev e4720 : Expr := (Expr.lam e4601 e4719)
private abbrev e4721 : Expr := (Expr.app e4720 e195)
private abbrev e4722 : Expr := (Expr.app e4716 e4635)
private abbrev e4723 : Expr := (Expr.app e4722 e4630)
private abbrev e4724 : Expr := (Expr.lam e4604 e4723)
private abbrev e4725 : Expr := (Expr.app e4724 e197)
private abbrev e4726 : Expr := (Expr.app e4722 e4640)
private abbrev e4727 : Expr := (Expr.app e4651 e128)
private abbrev e4728 : Expr := (Expr.app e4727 e4635)
private abbrev e4729 : Expr := (Expr.app e4728 e4640)
private abbrev e4730 : Expr := (Expr.app e4663 e128)
private abbrev e4731 : Expr := (Expr.app e4659 e128)
private abbrev e4732 : Expr := (Expr.lam e4656 e4731)
private abbrev e4733 : Expr := (Expr.lam e4655 e4732)
private abbrev e4734 : Expr := (Expr.app e4733 e4635)
private abbrev e4735 : Expr := (Expr.app e4670 e128)
private abbrev e4736 : Expr := (Expr.lam e4656 e4735)
private abbrev e4737 : Expr := (Expr.app e4736 e4640)
private abbrev e4738 : Expr := (Expr.app e4674 e128)
private abbrev e4739 : Expr := (Expr.lam e153 e7)
private abbrev e4740 : Expr := (Expr.lam e152 e4739)
private abbrev e4742 : Expr := (Expr.lam e4642 e4740)
private abbrev e4743 : Expr := (Expr.app e4742 e4625)
private abbrev e4744 : Expr := (Expr.app e4743 e4635)
private abbrev e4745 : Expr := (Expr.app e4744 e4640)
private abbrev e4746 : Expr := (Expr.lam e4656 e7)
private abbrev e4747 : Expr := (Expr.lam e4655 e4746)
private abbrev e4748 : Expr := (Expr.app e4747 e4635)
private abbrev e4749 : Expr := (Expr.lam e4656 e4635)
private abbrev e4750 : Expr := (Expr.app e4749 e4640)
private abbrev e4689 : Expr := (Expr.app e4533 e4688)
private abbrev e4690 : Expr := (Expr.app e4545 e4689)
private abbrev e4534 : Expr := (Expr.app e4533 e5)
private abbrev e4548 : Expr := (Expr.app e4545 e4534)
private abbrev e4549 : Expr := (Expr.pi e4532 e4548)
private abbrev e4554 : Expr := (Expr.fvar 3 e4525)
private abbrev e4555 : Expr := (Expr.app e4545 e4554)
private abbrev e4556 : Expr := (Expr.pi e4549 e4555)
private abbrev e4751 : Expr := (Expr.fvar 4 e4549)
private abbrev e4557 : Expr := (Expr.pi e4547 e4556)
private abbrev e4687 : Expr := (Expr.fvar 4 e4547)
private abbrev e4550 : Expr := (Expr.app e4545 e8)
private abbrev e4551 : Expr := (Expr.pi e4549 e4550)
private abbrev e4552 : Expr := (Expr.pi e4547 e4551)
private abbrev e4553 : Expr := (Expr.pi e4525 e4552)
private abbrev e4530 : Expr := (Expr.app e8 e4529)
private abbrev e4531 : Expr := (Expr.pi e4524 e4530)
private abbrev e4535 : Expr := (Expr.app e127 e4534)
private abbrev e4536 : Expr := (Expr.pi e4532 e4535)
private abbrev e4537 : Expr := (Expr.pi e4536 e147)
private abbrev e4538 : Expr := (Expr.pi e4531 e4537)
private abbrev e4539 : Expr := (Expr.pi e4525 e4538)
private abbrev e4540 : Expr := (Expr.pi e4526 e4539)
private abbrev e246 : Expr := (Expr.app e97 e5)
private abbrev e4498 : Expr := (Expr.app e246 e4353)
private abbrev e4499 : Expr := (Expr.app e117 e4498)
private abbrev e4500 : Expr := (Expr.pi e4499 e9)
private abbrev e98 : Expr := (Expr.app e97 e7)
private abbrev e4501 : Expr := (Expr.app e98 e4353)
private abbrev e4502 : Expr := (Expr.app e117 e4501)
private abbrev e252 : Expr := (Expr.app e97 e8)
private abbrev e4503 : Expr := (Expr.app e252 e4353)
private abbrev e255 : Expr := (Expr.app e97 e127)
private abbrev e4504 : Expr := (Expr.app e255 e4353)
private abbrev e4505 : Expr := (Expr.app e209 e4504)
private abbrev e4506 : Expr := (Expr.app e4505 e133)
private abbrev e4507 : Expr := (Expr.app e4506 e5)
private abbrev e4508 : Expr := (Expr.app e8 e4507)
private abbrev e4509 : Expr := (Expr.pi e4503 e4508)
private abbrev e4510 : Expr := (Expr.app e193 e4504)
private abbrev e264 : Expr := (Expr.app e97 e132)
private abbrev e4511 : Expr := (Expr.app e264 e4353)
private abbrev e4512 : Expr := (Expr.app e209 e4511)
private abbrev e4513 : Expr := (Expr.app e4512 e128)
private abbrev e4514 : Expr := (Expr.app e4513 e5)
private abbrev e4515 : Expr := (Expr.app e127 e4514)
private abbrev e4516 : Expr := (Expr.pi e4510 e4515)
private abbrev e4517 : Expr := (Expr.pi e4516 e147)
private abbrev e4518 : Expr := (Expr.pi e4509 e4517)
private abbrev e4519 : Expr := (Expr.pi e4502 e4518)
private abbrev e4520 : Expr := (Expr.pi e4500 e4519)
private abbrev e4521 : Expr := (Expr.pi e1 e4520)
private abbrev e33 : Expr := (Expr.app e32 e7)
private abbrev e247 : Expr := (Expr.app e246 e33)
private abbrev e248 : Expr := (Expr.app e117 e247)
private abbrev e249 : Expr := (Expr.pi e248 e9)
private abbrev e100 : Expr := (Expr.app e32 e8)
private abbrev e250 : Expr := (Expr.app e98 e100)
private abbrev e251 : Expr := (Expr.app e117 e250)
private abbrev e253 : Expr := (Expr.app e32 e127)
private abbrev e254 : Expr := (Expr.app e252 e253)
private abbrev e256 : Expr := (Expr.app e32 e132)
private abbrev e257 : Expr := (Expr.app e255 e256)
private abbrev e258 : Expr := (Expr.app e209 e257)
private abbrev e259 : Expr := (Expr.app e258 e133)
private abbrev e260 : Expr := (Expr.app e259 e5)
private abbrev e261 : Expr := (Expr.app e8 e260)
private abbrev e262 : Expr := (Expr.pi e254 e261)
private abbrev e263 : Expr := (Expr.app e193 e257)
private abbrev e265 : Expr := (Expr.app e32 e169)
private abbrev e266 : Expr := (Expr.app e264 e265)
private abbrev e267 : Expr := (Expr.app e209 e266)
private abbrev e268 : Expr := (Expr.app e267 e128)
private abbrev e269 : Expr := (Expr.app e268 e5)
private abbrev e270 : Expr := (Expr.app e127 e269)
private abbrev e271 : Expr := (Expr.pi e263 e270)
private abbrev e272 : Expr := (Expr.pi e271 e147)
private abbrev e273 : Expr := (Expr.pi e262 e272)
private abbrev e274 : Expr := (Expr.pi e251 e273)
private abbrev e275 : Expr := (Expr.pi e249 e274)
private abbrev e276 : Expr := (Expr.pi e1 e275)
private abbrev e277 : Expr := (Expr.pi e1 e276)
private abbrev e3871 : Expr := (Expr.pi e118 e9)
private abbrev e4848 : Expr := (Expr.pi e3871 e218)
private abbrev e4849 : Expr := (Expr.pi e9 e4848)
private abbrev e278 : Expr := (Expr.const 1108 [Level.zero])
private abbrev e4790 : Expr := (Expr.app e4527 e7)
private abbrev e4791 : Expr := (Expr.app e4790 e5)
private abbrev e4850 : Expr := (Expr.app e127 e4791)
private abbrev e4851 : Expr := (Expr.pi e4561 e4850)
private abbrev e4852 : Expr := (Expr.pi e122 e4851)
private abbrev e4853 : Expr := (Expr.pi e4852 e216)
private abbrev e4854 : Expr := (Expr.pi e4525 e4853)
private abbrev e4855 : Expr := (Expr.pi e4526 e4854)
private abbrev e4786 : Expr := (Expr.app e278 e4524)
private abbrev e4809 : Expr := (Expr.app e4545 e5)
private abbrev e4810 : Expr := (Expr.lam e4525 e4809)
private abbrev e4856 : Expr := (Expr.app e4810 e4791)
private abbrev e4857 : Expr := (Expr.pi e4561 e4856)
private abbrev e4858 : Expr := (Expr.pi e122 e4857)
private abbrev e4859 : Expr := (Expr.app e4810 e7)
private abbrev e4860 : Expr := (Expr.pi e4858 e4859)
private abbrev e4861 : Expr := (Expr.pi e4525 e4860)
private abbrev e4811 : Expr := (Expr.app e4786 e4810)
private abbrev e4862 : Expr := (Expr.app e4810 e4554)
private abbrev e4863 : Expr := (Expr.pi e4858 e4862)
private abbrev e4827 : Expr := (Expr.app e4811 e4554)
private abbrev e4864 : Expr := (Expr.fvar 6 e122)
private abbrev e4865 : Expr := (Expr.app e201 e4864)
private abbrev e4866 : Expr := (Expr.app e4865 e4524)
private abbrev e4874 : Expr := (Expr.pi e122 e9)
private abbrev e4875 : Expr := (Expr.pi e4874 e150)
private abbrev e290 : Expr := (Expr.const 157 [Level.zero])
private abbrev e4876 : Expr := (Expr.fvar 3 e122)
private abbrev e4877 : Expr := (Expr.app e201 e4876)
private abbrev e4878 : Expr := (Expr.app e4877 e4524)
private abbrev e4886 : Expr := (Expr.pi e4878 e4525)
private abbrev e4879 : Expr := (Expr.app e4527 e4876)
private abbrev e4883 : Expr := (Expr.fvar 4 e4878)
private abbrev e4884 : Expr := (Expr.app e4879 e4883)
private abbrev e4885 : Expr := (Expr.app e4545 e4884)
private abbrev e4880 : Expr := (Expr.app e4879 e5)
private abbrev e4881 : Expr := (Expr.app e4545 e4880)
private abbrev e4882 : Expr := (Expr.pi e4878 e4881)
private abbrev e4813 : Expr := (Expr.app e4545 e4791)
private abbrev e4814 : Expr := (Expr.pi e4561 e4813)
private abbrev e4815 : Expr := (Expr.lam e122 e4814)
private abbrev e4887 : Expr := (Expr.app e4815 e128)
private abbrev e4888 : Expr := (Expr.app e4815 e133)
private abbrev e4889 : Expr := (Expr.app e4815 e8)
private abbrev e4890 : Expr := (Expr.pi e4888 e4889)
private abbrev e4891 : Expr := (Expr.pi e4887 e4890)
private abbrev e4892 : Expr := (Expr.pi e122 e4891)
private abbrev e4816 : Expr := (Expr.app e290 e4815)
private abbrev e4893 : Expr := (Expr.app e4815 e4864)
private abbrev e4894 : Expr := (Expr.pi e4888 e4893)
private abbrev e4895 : Expr := (Expr.pi e4887 e4894)
private abbrev e4867 : Expr := (Expr.app e4816 e4864)
private abbrev e4839 : Expr := (Expr.fvar 5 e4549)
private abbrev e4896 : Expr := (Expr.fvar 6 e4691)
private abbrev e4898 : Expr := (Expr.app e4533 e4896)
private abbrev e4899 : Expr := (Expr.app e4545 e4898)
private abbrev e4897 : Expr := (Expr.app e4839 e4896)
private abbrev e4900 : Expr := (Expr.pi e4691 e4548)
private abbrev e4840 : Expr := (Expr.app e4839 e5)
private abbrev e4841 : Expr := (Expr.lam e4691 e4840)
private abbrev e4868 : Expr := (Expr.app e4867 e4841)
private abbrev e4901 : Expr := (Expr.fvar 5 e4564)
private abbrev e4903 : Expr := (Expr.app e4528 e4901)
private abbrev e4904 : Expr := (Expr.app e4545 e4903)
private abbrev e4902 : Expr := (Expr.app e4687 e4901)
private abbrev e4905 : Expr := (Expr.pi e4564 e4546)
private abbrev e4831 : Expr := (Expr.app e4687 e5)
private abbrev e4832 : Expr := (Expr.lam e4564 e4831)
private abbrev e4869 : Expr := (Expr.app e4868 e4832)
private abbrev e4906 : Expr := (Expr.app e4527 e4864)
private abbrev e4907 : Expr := (Expr.app e4906 e5)
private abbrev e4908 : Expr := (Expr.app e4545 e4907)
private abbrev e4909 : Expr := (Expr.pi e4866 e4908)
private abbrev e4872 : Expr := (Expr.fvar 7 e4866)
private abbrev e4910 : Expr := (Expr.app e4906 e4872)
private abbrev e4911 : Expr := (Expr.app e4545 e4910)
private abbrev e4873 : Expr := (Expr.app e4869 e4872)
private abbrev e4870 : Expr := (Expr.app e4869 e5)
private abbrev e4871 : Expr := (Expr.lam e4866 e4870)
private abbrev e4912 : Expr := (Expr.pi e122 e4814)
private abbrev e4817 : Expr := (Expr.app e4816 e7)
private abbrev e4842 : Expr := (Expr.app e4817 e4841)
private abbrev e4843 : Expr := (Expr.app e4842 e4832)
private abbrev e4844 : Expr := (Expr.app e4843 e5)
private abbrev e4845 : Expr := (Expr.lam e4561 e4844)
private abbrev e4846 : Expr := (Expr.lam e122 e4845)
private abbrev e4915 : Expr := (Expr.app e4810 e4884)
private abbrev e4913 : Expr := (Expr.app e4810 e4880)
private abbrev e4914 : Expr := (Expr.pi e4878 e4913)
private abbrev e4847 : Expr := (Expr.app e4827 e4846)
private abbrev e4916 : Expr := (Expr.pi e4549 e4862)
private abbrev e154 : Expr := (Expr.app e127 e5)
private abbrev e4797 : Expr := (Expr.lam e4691 e154)
private abbrev e4818 : Expr := (Expr.app e4817 e4797)
private abbrev e4833 : Expr := (Expr.app e4818 e4832)
private abbrev e4834 : Expr := (Expr.app e4833 e5)
private abbrev e4835 : Expr := (Expr.lam e4561 e4834)
private abbrev e4836 : Expr := (Expr.lam e122 e4835)
private abbrev e4837 : Expr := (Expr.app e4827 e4836)
private abbrev e4838 : Expr := (Expr.lam e4549 e4837)
private abbrev e4917 : Expr := (Expr.pi e4547 e4916)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e4799 : Expr := (Expr.lam e4564 e281)
private abbrev e4819 : Expr := (Expr.app e4818 e4799)
private abbrev e4820 : Expr := (Expr.app e4819 e5)
private abbrev e4821 : Expr := (Expr.lam e4561 e4820)
private abbrev e4822 : Expr := (Expr.lam e122 e4821)
private abbrev e4828 : Expr := (Expr.app e4827 e4822)
private abbrev e4829 : Expr := (Expr.lam e4549 e4828)
private abbrev e4830 : Expr := (Expr.lam e4547 e4829)
private abbrev e4918 : Expr := (Expr.app e4810 e8)
private abbrev e4919 : Expr := (Expr.pi e4549 e4918)
private abbrev e4920 : Expr := (Expr.pi e4547 e4919)
private abbrev e4921 : Expr := (Expr.pi e4525 e4920)
private abbrev e4812 : Expr := (Expr.app e4811 e8)
private abbrev e4823 : Expr := (Expr.app e4812 e4822)
private abbrev e4824 : Expr := (Expr.lam e4549 e4823)
private abbrev e4825 : Expr := (Expr.lam e4547 e4824)
private abbrev e4826 : Expr := (Expr.lam e4525 e4825)
private abbrev e4787 : Expr := (Expr.lam e4525 e281)
private abbrev e4922 : Expr := (Expr.app e4787 e8)
private abbrev e4923 : Expr := (Expr.pi e4536 e4922)
private abbrev e4924 : Expr := (Expr.pi e4531 e4923)
private abbrev e4925 : Expr := (Expr.pi e4525 e4924)
private abbrev e4926 : Expr := (Expr.pi e4526 e4925)
private abbrev e4788 : Expr := (Expr.app e4786 e4787)
private abbrev e4789 : Expr := (Expr.app e4788 e8)
private abbrev e291 : Expr := (Expr.bvar 7)
private abbrev e4792 : Expr := (Expr.app e291 e4791)
private abbrev e4793 : Expr := (Expr.pi e4561 e4792)
private abbrev e4794 : Expr := (Expr.lam e122 e4793)
private abbrev e4795 : Expr := (Expr.app e290 e4794)
private abbrev e4796 : Expr := (Expr.app e4795 e7)
private abbrev e4798 : Expr := (Expr.app e4796 e4797)
private abbrev e4800 : Expr := (Expr.app e4798 e4799)
private abbrev e4801 : Expr := (Expr.app e4800 e5)
private abbrev e4802 : Expr := (Expr.lam e4561 e4801)
private abbrev e4803 : Expr := (Expr.lam e122 e4802)
private abbrev e4804 : Expr := (Expr.app e4789 e4803)
private abbrev e4805 : Expr := (Expr.lam e4536 e4804)
private abbrev e4806 : Expr := (Expr.lam e4531 e4805)
private abbrev e4807 : Expr := (Expr.lam e4525 e4806)
private abbrev e4808 : Expr := (Expr.lam e4526 e4807)
private abbrev e4753 : Expr := (Expr.app e117 e4511)
private abbrev e4754 : Expr := (Expr.lam e4753 e281)
private abbrev e4927 : Expr := (Expr.app e4754 e8)
private abbrev e4928 : Expr := (Expr.pi e4516 e4927)
private abbrev e4929 : Expr := (Expr.pi e4509 e4928)
private abbrev e4930 : Expr := (Expr.pi e4502 e4929)
private abbrev e4931 : Expr := (Expr.pi e4500 e4930)
private abbrev e4932 : Expr := (Expr.pi e1 e4931)
private abbrev e4752 : Expr := (Expr.app e278 e4511)
private abbrev e4755 : Expr := (Expr.app e4752 e4754)
private abbrev e4756 : Expr := (Expr.app e4755 e8)
private abbrev e285 : Expr := (Expr.app e97 e169)
private abbrev e4757 : Expr := (Expr.app e285 e4353)
private abbrev e4758 : Expr := (Expr.app e202 e4757)
private abbrev e292 : Expr := (Expr.app e97 e291)
private abbrev e4759 : Expr := (Expr.app e292 e4353)
private abbrev e4760 : Expr := (Expr.app e202 e4759)
private abbrev e293 : Expr := (Expr.bvar 8)
private abbrev e297 : Expr := (Expr.app e97 e293)
private abbrev e4761 : Expr := (Expr.app e297 e4353)
private abbrev e4762 : Expr := (Expr.app e209 e4761)
private abbrev e4763 : Expr := (Expr.app e4762 e7)
private abbrev e4764 : Expr := (Expr.app e4763 e5)
private abbrev e4765 : Expr := (Expr.app e291 e4764)
private abbrev e4766 : Expr := (Expr.pi e4760 e4765)
private abbrev e4767 : Expr := (Expr.lam e122 e4766)
private abbrev e4768 : Expr := (Expr.app e290 e4767)
private abbrev e4769 : Expr := (Expr.app e4768 e7)
private abbrev e286 : Expr := (Expr.bvar 6)
private abbrev e310 : Expr := (Expr.app e97 e286)
private abbrev e4770 : Expr := (Expr.app e310 e4353)
private abbrev e4771 : Expr := (Expr.app e309 e4770)
private abbrev e4772 : Expr := (Expr.lam e4771 e154)
private abbrev e4773 : Expr := (Expr.app e4769 e4772)
private abbrev e4774 : Expr := (Expr.app e316 e4770)
private abbrev e4775 : Expr := (Expr.lam e4774 e281)
private abbrev e4776 : Expr := (Expr.app e4773 e4775)
private abbrev e4777 : Expr := (Expr.app e4776 e5)
private abbrev e4778 : Expr := (Expr.lam e4758 e4777)
private abbrev e4779 : Expr := (Expr.lam e122 e4778)
private abbrev e4780 : Expr := (Expr.app e4756 e4779)
private abbrev e4781 : Expr := (Expr.lam e4516 e4780)
private abbrev e4782 : Expr := (Expr.lam e4509 e4781)
private abbrev e4783 : Expr := (Expr.lam e4502 e4782)
private abbrev e4784 : Expr := (Expr.lam e4500 e4783)
private abbrev e4785 : Expr := (Expr.lam e1 e4784)
private abbrev e280 : Expr := (Expr.app e117 e266)
private abbrev e282 : Expr := (Expr.lam e280 e281)
private abbrev e4933 : Expr := (Expr.app e282 e8)
private abbrev e4934 : Expr := (Expr.pi e271 e4933)
private abbrev e4935 : Expr := (Expr.pi e262 e4934)
private abbrev e4936 : Expr := (Expr.pi e251 e4935)
private abbrev e4937 : Expr := (Expr.pi e249 e4936)
private abbrev e4938 : Expr := (Expr.pi e1 e4937)
private abbrev e4939 : Expr := (Expr.pi e1 e4938)
private abbrev e279 : Expr := (Expr.app e278 e266)
private abbrev e283 : Expr := (Expr.app e279 e282)
private abbrev e284 : Expr := (Expr.app e283 e8)
private abbrev e287 : Expr := (Expr.app e32 e286)
private abbrev e288 : Expr := (Expr.app e285 e287)
private abbrev e289 : Expr := (Expr.app e202 e288)
private abbrev e294 : Expr := (Expr.app e32 e293)
private abbrev e295 : Expr := (Expr.app e292 e294)
private abbrev e296 : Expr := (Expr.app e202 e295)
private abbrev e298 : Expr := (Expr.bvar 9)
private abbrev e299 : Expr := (Expr.app e32 e298)
private abbrev e300 : Expr := (Expr.app e297 e299)
private abbrev e301 : Expr := (Expr.app e209 e300)
private abbrev e302 : Expr := (Expr.app e301 e7)
private abbrev e303 : Expr := (Expr.app e302 e5)
private abbrev e304 : Expr := (Expr.app e291 e303)
private abbrev e305 : Expr := (Expr.pi e296 e304)
private abbrev e306 : Expr := (Expr.lam e122 e305)
private abbrev e307 : Expr := (Expr.app e290 e306)
private abbrev e308 : Expr := (Expr.app e307 e7)
private abbrev e311 : Expr := (Expr.app e32 e291)
private abbrev e312 : Expr := (Expr.app e310 e311)
private abbrev e313 : Expr := (Expr.app e309 e312)
private abbrev e314 : Expr := (Expr.lam e313 e154)
private abbrev e315 : Expr := (Expr.app e308 e314)
private abbrev e317 : Expr := (Expr.app e316 e312)
private abbrev e318 : Expr := (Expr.lam e317 e281)
private abbrev e319 : Expr := (Expr.app e315 e318)
private abbrev e320 : Expr := (Expr.app e319 e5)
private abbrev e321 : Expr := (Expr.lam e289 e320)
private abbrev e322 : Expr := (Expr.lam e122 e321)
private abbrev e323 : Expr := (Expr.app e284 e322)
private abbrev e324 : Expr := (Expr.lam e271 e323)
private abbrev e325 : Expr := (Expr.lam e262 e324)
private abbrev e326 : Expr := (Expr.lam e251 e325)
private abbrev e327 : Expr := (Expr.lam e249 e326)
private abbrev e328 : Expr := (Expr.lam e1 e327)
private abbrev e329 : Expr := (Expr.lam e1 e328)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c8 : G.1.constType 2 0 e31 0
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

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h71 (s : Reads G) : Core.Check G.1 G.2 e4352 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h73 (s : Reads G) : Core.Check G.1 G.2 e4353 e1 :=
  baseFull (.check_app e32 e4352 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h71 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4352] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h661 (s : Reads G) : Core.Check G.1 G.2 e4523 e28 :=
  baseFull (.check_app e97 e4522 e29 e1 e28 e1 e28 (h658 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h662 (s : Reads G) : Core.Check G.1 G.2 e4524 e9 :=
  baseFull (.check_app e4523 e4353 e28 e1 e9 e1 e9 (h661 s) (.inl rfl) (h73 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4353] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h664 (s : Reads G) : Core.Check G.1 G.2 e4525 e0 :=
  baseFull (.check_app e117 e4524 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h668 (s : Reads G) : Core.Check G.1 G.2 e4526 e0 :=
  baseFull (.check_pi e4525 e9 e9 e0 e0 2 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4544] rfl e9 0 (by decide)) (h664 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h700 (s : Reads G) : Core.Check G.1 G.2 e4545 e4526 :=
  baseFull (.check_fvar 2 e4526 ⟨by decide, by decide⟩)

private theorem h711 (s : Reads G) : Core.Check G.1 G.2 e4527 e4563 :=
  baseFull (.check_app e209 e4524 e208 e9 e207 e9 e4563 (h315 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h713 (s : Reads G) : Core.Check G.1 G.2 e133 e122 :=
  baseFull (.check_const 17 0 0 [] e122 e122 rfl s.c25 (by lv) ⟨by decide, by decide⟩)

private theorem h722 (s : Reads G) : Core.Check G.1 G.2 e4528 e4565 :=
  baseFull (.check_app e4527 e133 e4563 e122 e4562 e122 e4565 (h711 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e4562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h723 (s : Reads G) : Core.Check G.1 G.2 e4558 e4524 :=
  baseFull (.check_fvar 3 e4524 ⟨by decide, by decide⟩)

private theorem h724 (s : Reads G) : Core.Red G.1 G.2 e4523 e4566 :=
  baseFull (.red_app e97 e4385 e4522 (h131 s) ⟨by decide, by decide⟩)

private theorem h725 (s : Reads G) : Core.Red G.1 G.2 e4524 e4567 :=
  baseFull (.red_app e4523 e4566 e4353 (h724 s) ⟨by decide, by decide⟩)

private theorem h727 (s : Reads G) : Core.Red G.1 G.2 e201 e200 :=
  baseFull (.red_delta 159 0 0 [] e200 e124 e200 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h728 (s : Reads G) : Core.Red G.1 G.2 e316 e4568 :=
  baseFull (.red_app e201 e200 e133 (h727 s) ⟨by decide, by decide⟩)

private theorem h729 (s : Reads G) : Core.Red G.1 G.2 e4564 e4569 :=
  baseFull (.red_app e316 e4568 e4524 (h728 s) ⟨by decide, by decide⟩)

private theorem h741 (s : Reads G) : Core.Red G.1 G.2 e4568 e4574 :=
  baseFull (.red_beta e122 e199 e133 e4574 (by exact plugCorrect [e133] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h742 (s : Reads G) : Core.Red G.1 G.2 e4569 e4575 :=
  baseFull (.red_app e4568 e4574 e4524 (h741 s) ⟨by decide, by decide⟩)

private theorem h750 (s : Reads G) : Core.Red G.1 G.2 e4575 e4578 :=
  baseFull (.red_beta e9 e4573 e4524 e4578 (by exact plugCorrect [e4524] rfl e4573 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h751 (s : Reads G) : Core.Red G.1 G.2 e4569 e4578 :=
  baseFull (.red_trans e4569 e4575 e4578 (h742 s) (h750 s) ⟨by decide, by decide⟩)

private theorem h752 (s : Reads G) : Core.Red G.1 G.2 e4566 e4579 :=
  baseFull (.red_app e4385 e4401 e4522 (h163 s) ⟨by decide, by decide⟩)

private theorem h753 (s : Reads G) : Core.Red G.1 G.2 e4567 e4580 :=
  baseFull (.red_app e4566 e4579 e4353 (h752 s) ⟨by decide, by decide⟩)

private theorem h754 (s : Reads G) : Core.Red G.1 G.2 e4579 e4581 :=
  baseFull (.red_app e4401 e30 e4522 (h173 s) ⟨by decide, by decide⟩)

private theorem h755 (s : Reads G) : Core.Red G.1 G.2 e4580 e4582 :=
  baseFull (.red_app e4579 e4581 e4353 (h754 s) ⟨by decide, by decide⟩)

private theorem h781 (s : Reads G) : Core.Red G.1 G.2 e184 e4593 :=
  baseFull (.red_delta 158 1 0 [(Level.succ Level.zero)] e183 e143 e4593 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h782 (s : Reads G) : Core.Red G.1 G.2 e187 e4594 :=
  baseFull (.red_app e184 e4593 e186 (h781 s) ⟨by decide, by decide⟩)

private theorem h783 (s : Reads G) : Core.Red G.1 G.2 e4570 e4595 :=
  baseFull (.red_app e187 e4594 e133 (h782 s) ⟨by decide, by decide⟩)

private theorem h784 (s : Reads G) : Core.Red G.1 G.2 e4576 e4596 :=
  baseFull (.red_app e4570 e4595 e4524 (h783 s) ⟨by decide, by decide⟩)

private theorem h785 (s : Reads G) : Core.Red G.1 G.2 e4577 e4597 :=
  baseFull (.red_app e4576 e4596 e195 (h784 s) ⟨by decide, by decide⟩)

private theorem h786 (s : Reads G) : Core.Red G.1 G.2 e4578 e4598 :=
  baseFull (.red_app e4577 e4597 e197 (h785 s) ⟨by decide, by decide⟩)

private theorem h823 (s : Reads G) : Core.Red G.1 G.2 e4594 e4615 :=
  baseFull (.red_beta e4583 e4592 e186 e4615 (by exact plugCorrect [e186] rfl e4592 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h824 (s : Reads G) : Core.Red G.1 G.2 e4595 e4616 :=
  baseFull (.red_app e4594 e4615 e133 (h823 s) ⟨by decide, by decide⟩)

private theorem h837 (s : Reads G) : Core.Red G.1 G.2 e4616 e4622 :=
  baseFull (.red_beta e122 e4614 e133 e4622 (by exact plugCorrect [e133] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h838 (s : Reads G) : Core.Red G.1 G.2 e4595 e4622 :=
  baseFull (.red_trans e4595 e4616 e4622 (h824 s) (h837 s) ⟨by decide, by decide⟩)

private theorem h839 (s : Reads G) : Core.Red G.1 G.2 e4596 e4623 :=
  baseFull (.red_app e4595 e4622 e4524 (h838 s) ⟨by decide, by decide⟩)

private theorem h859 (s : Reads G) : Core.Red G.1 G.2 e4623 e4633 :=
  baseFull (.red_beta e9 e4621 e4524 e4633 (by exact plugCorrect [e4524] rfl e4621 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h860 (s : Reads G) : Core.Red G.1 G.2 e4596 e4633 :=
  baseFull (.red_trans e4596 e4623 e4633 (h839 s) (h859 s) ⟨by decide, by decide⟩)

private theorem h861 (s : Reads G) : Core.Red G.1 G.2 e4597 e4634 :=
  baseFull (.red_app e4596 e4633 e195 (h860 s) ⟨by decide, by decide⟩)

private theorem h872 (s : Reads G) : Core.Red G.1 G.2 e4634 e4638 :=
  baseFull (.red_beta e4601 e4632 e195 e4638 (by exact plugCorrect [e195] rfl e4632 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h873 (s : Reads G) : Core.Red G.1 G.2 e4597 e4638 :=
  baseFull (.red_trans e4597 e4634 e4638 (h861 s) (h872 s) ⟨by decide, by decide⟩)

private theorem h874 (s : Reads G) : Core.Red G.1 G.2 e4598 e4639 :=
  baseFull (.red_app e4597 e4638 e197 (h873 s) ⟨by decide, by decide⟩)

private theorem h881 (s : Reads G) : Core.Red G.1 G.2 e4639 e4641 :=
  baseFull (.red_beta e4604 e4637 e197 e4641 (by exact plugCorrect [e197] rfl e4637 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h882 (s : Reads G) : Core.Red G.1 G.2 e4598 e4641 :=
  baseFull (.red_trans e4598 e4639 e4641 (h874 s) (h881 s) ⟨by decide, by decide⟩)

private theorem h898 (s : Reads G) : Core.Red G.1 G.2 e4584 e4650 :=
  baseFull (.red_delta 157 1 0 [(Level.succ Level.zero)] e167 e151 e4650 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h899 (s : Reads G) : Core.Red G.1 G.2 e4626 e4651 :=
  baseFull (.red_app e4584 e4650 e4625 (h898 s) ⟨by decide, by decide⟩)

private theorem h900 (s : Reads G) : Core.Red G.1 G.2 e4627 e4652 :=
  baseFull (.red_app e4626 e4651 e133 (h899 s) ⟨by decide, by decide⟩)

private theorem h901 (s : Reads G) : Core.Red G.1 G.2 e4636 e4653 :=
  baseFull (.red_app e4627 e4652 e4635 (h900 s) ⟨by decide, by decide⟩)

private theorem h902 (s : Reads G) : Core.Red G.1 G.2 e4641 e4654 :=
  baseFull (.red_app e4636 e4653 e4640 (h901 s) ⟨by decide, by decide⟩)

private theorem h923 (s : Reads G) : Core.Red G.1 G.2 e4651 e4663 :=
  baseFull (.red_beta e4642 e4649 e4625 e4663 (by exact plugCorrect [e4625] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e4652 e4664 :=
  baseFull (.red_app e4651 e4663 e133 (h923 s) ⟨by decide, by decide⟩)

private theorem h932 (s : Reads G) : Core.Red G.1 G.2 e4664 e4667 :=
  baseFull (.red_beta e122 e4662 e133 e4667 (by exact plugCorrect [e133] rfl e4662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h933 (s : Reads G) : Core.Red G.1 G.2 e4652 e4667 :=
  baseFull (.red_trans e4652 e4664 e4667 (h924 s) (h932 s) ⟨by decide, by decide⟩)

private theorem h934 (s : Reads G) : Core.Red G.1 G.2 e4653 e4668 :=
  baseFull (.red_app e4652 e4667 e4635 (h933 s) ⟨by decide, by decide⟩)

private theorem h945 (s : Reads G) : Core.Red G.1 G.2 e4668 e4672 :=
  baseFull (.red_beta e4655 e4666 e4635 e4672 (by exact plugCorrect [e4635] rfl e4666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h946 (s : Reads G) : Core.Red G.1 G.2 e4653 e4672 :=
  baseFull (.red_trans e4653 e4668 e4672 (h934 s) (h945 s) ⟨by decide, by decide⟩)

private theorem h947 (s : Reads G) : Core.Red G.1 G.2 e4654 e4673 :=
  baseFull (.red_app e4653 e4672 e4640 (h946 s) ⟨by decide, by decide⟩)

private theorem h954 (s : Reads G) : Core.Red G.1 G.2 e4673 e4675 :=
  baseFull (.red_beta e4656 e4671 e4640 e4675 (by exact plugCorrect [e4640] rfl e4671 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h980 (s : Reads G) : Core.Red G.1 G.2 e4675 e4682 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e4625) (l := e4635) (r := e4640) (major := e133) (.inl rfl) rfl rfl rfl rfl

private theorem h989 (s : Reads G) : Core.Red G.1 G.2 e4680 e4684 :=
  baseFull (.red_beta e4642 e4677 e4625 e4684 (by exact plugCorrect [e4625] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h990 (s : Reads G) : Core.Red G.1 G.2 e4681 e4685 :=
  baseFull (.red_app e4680 e4684 e4635 (h989 s) ⟨by decide, by decide⟩)

private theorem h992 (s : Reads G) : Core.Red G.1 G.2 e4685 e4683 :=
  baseFull (.red_beta e4655 e4683 e4635 e4683 (by exact plugCorrect [e4635] rfl e4683 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h993 (s : Reads G) : Core.Red G.1 G.2 e4681 e4683 :=
  baseFull (.red_trans e4681 e4685 e4683 (h990 s) (h992 s) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Red G.1 G.2 e4682 e4686 :=
  baseFull (.red_app e4681 e4683 e4640 (h993 s) ⟨by decide, by decide⟩)

private theorem h995 (s : Reads G) : Core.Red G.1 G.2 e4686 e4640 :=
  baseFull (.red_beta e4656 e5 e4640 e4640 (by exact plugCorrect [e4640] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h996 (s : Reads G) : Core.Red G.1 G.2 e4640 e4524 :=
  baseFull (.red_beta e9 e5 e4524 e4524 (by exact plugCorrect [e4524] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h997 (s : Reads G) : Core.Red G.1 G.2 e4686 e4524 :=
  baseFull (.red_trans e4686 e4640 e4524 (h995 s) (h996 s) ⟨by decide, by decide⟩)

private theorem h998 (s : Reads G) : Core.Red G.1 G.2 e4682 e4524 :=
  baseFull (.red_trans e4682 e4686 e4524 (h994 s) (h997 s) ⟨by decide, by decide⟩)

private theorem h999 (s : Reads G) : Core.Red G.1 G.2 e4675 e4524 :=
  baseFull (.red_trans e4675 e4682 e4524 (h980 s) (h998 s) ⟨by decide, by decide⟩)

private theorem h1000 (s : Reads G) : Core.Red G.1 G.2 e4673 e4524 :=
  baseFull (.red_trans e4673 e4675 e4524 (h954 s) (h999 s) ⟨by decide, by decide⟩)

private theorem h1001 (s : Reads G) : Core.Red G.1 G.2 e4654 e4524 :=
  baseFull (.red_trans e4654 e4673 e4524 (h947 s) (h1000 s) ⟨by decide, by decide⟩)

private theorem h1005 (s : Reads G) : Core.DefEq G.1 G.2 e4580 e4582 true :=
  baseFull (.defeq_red e4580 e4582 e4582 true true false (h755 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4522,e4353]) s.elim7 s.plain7) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1006 (s : Reads G) : Core.DefEq G.1 G.2 e4567 e4582 true :=
  baseFull (.defeq_red e4567 e4580 e4582 true true true (h753 s) (fun _ => h1005 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1007 (s : Reads G) : Core.DefEq G.1 G.2 e4524 e4582 true :=
  baseFull (.defeq_red e4524 e4567 e4582 true true true (h725 s) (fun _ => h1006 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1008 (s : Reads G) : Core.DefEq G.1 G.2 e4654 e4582 true :=
  baseFull (.defeq_red e4654 e4524 e4582 true true true (h1001 s) (fun _ => h1007 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1009 (s : Reads G) : Core.DefEq G.1 G.2 e4641 e4582 true :=
  baseFull (.defeq_red e4641 e4654 e4582 true true true (h902 s) (fun _ => h1008 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1010 (s : Reads G) : Core.DefEq G.1 G.2 e4598 e4582 true :=
  baseFull (.defeq_red e4598 e4641 e4582 true true true (h882 s) (fun _ => h1009 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1011 (s : Reads G) : Core.DefEq G.1 G.2 e4578 e4582 true :=
  baseFull (.defeq_red e4578 e4598 e4582 true true true (h786 s) (fun _ => h1010 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1012 (s : Reads G) : Core.DefEq G.1 G.2 e4582 e4578 true :=
  baseFull (.defeq_symm e4582 e4578 true true (h1011 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1013 (s : Reads G) : Core.DefEq G.1 G.2 e4580 e4578 true :=
  baseFull (.defeq_red e4580 e4582 e4578 true true true (h755 s) (fun _ => h1012 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1014 (s : Reads G) : Core.DefEq G.1 G.2 e4567 e4578 true :=
  baseFull (.defeq_red e4567 e4580 e4578 true true true (h753 s) (fun _ => h1013 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1015 (s : Reads G) : Core.DefEq G.1 G.2 e4578 e4567 true :=
  baseFull (.defeq_symm e4578 e4567 true true (h1014 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1016 (s : Reads G) : Core.DefEq G.1 G.2 e4569 e4567 true :=
  baseFull (.defeq_red e4569 e4578 e4567 true true true (h751 s) (fun _ => h1015 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1017 (s : Reads G) : Core.DefEq G.1 G.2 e4564 e4567 true :=
  baseFull (.defeq_red e4564 e4569 e4567 true true true (h729 s) (fun _ => h1016 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1018 (s : Reads G) : Core.DefEq G.1 G.2 e4567 e4564 true :=
  baseFull (.defeq_symm e4567 e4564 true true (h1017 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1019 (s : Reads G) : Core.DefEq G.1 G.2 e4524 e4564 true :=
  baseFull (.defeq_red e4524 e4567 e4564 true true true (h725 s) (fun _ => h1018 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1021 (s : Reads G) : Core.Check G.1 G.2 e4559 e4525 :=
  baseFull (.check_app e4528 e4558 e4565 e4564 e4525 e4524 e4525 (h722 s) (.inl rfl) (h723 s) (fun _ => h1019 s) (by exact plugCorrect [e4558] rfl e4525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1023 (s : Reads G) : Core.Check G.1 G.2 e4560 e9 :=
  baseFull (.check_app e4545 e4559 e4526 e4525 e9 e4525 e9 (h700 s) (.inl rfl) (h1021 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4559] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1025 (s : Reads G) : Core.Check G.1 G.2 e4547 e9 :=
  baseFull (.check_pi e4524 e4546 e4560 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4558] rfl e4546 0 (by decide)) (h662 s) (.inl rfl) (h1023 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h1030 (s : Reads G) : Core.Check G.1 G.2 e4532 e9 :=
  baseFull (.check_app e193 e4524 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1037 (s : Reads G) : Core.Check G.1 G.2 e128 e122 :=
  baseFull (.check_const 16 0 0 [] e122 e122 rfl s.c24 (by lv) ⟨by decide, by decide⟩)

private theorem h1046 (s : Reads G) : Core.Check G.1 G.2 e4533 e4692 :=
  baseFull (.check_app e4527 e128 e4563 e122 e4562 e122 e4692 (h711 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e4562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1047 (s : Reads G) : Core.Check G.1 G.2 e4688 e4532 :=
  baseFull (.check_fvar 3 e4532 ⟨by decide, by decide⟩)

private theorem h1048 (s : Reads G) : Core.Red G.1 G.2 e309 e4693 :=
  baseFull (.red_app e201 e200 e128 (h727 s) ⟨by decide, by decide⟩)

private theorem h1049 (s : Reads G) : Core.Red G.1 G.2 e4691 e4694 :=
  baseFull (.red_app e309 e4693 e4524 (h1048 s) ⟨by decide, by decide⟩)

private theorem h1061 (s : Reads G) : Core.Red G.1 G.2 e4693 e4699 :=
  baseFull (.red_beta e122 e199 e128 e4699 (by exact plugCorrect [e128] rfl e199 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1062 (s : Reads G) : Core.Red G.1 G.2 e4694 e4700 :=
  baseFull (.red_app e4693 e4699 e4524 (h1061 s) ⟨by decide, by decide⟩)

private theorem h1067 (s : Reads G) : Core.Red G.1 G.2 e4700 e4703 :=
  baseFull (.red_beta e9 e4698 e4524 e4703 (by exact plugCorrect [e4524] rfl e4698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1068 (s : Reads G) : Core.Red G.1 G.2 e4694 e4703 :=
  baseFull (.red_trans e4694 e4700 e4703 (h1062 s) (h1067 s) ⟨by decide, by decide⟩)

private theorem h1069 (s : Reads G) : Core.Red G.1 G.2 e4695 e4704 :=
  baseFull (.red_app e187 e4594 e128 (h782 s) ⟨by decide, by decide⟩)

private theorem h1070 (s : Reads G) : Core.Red G.1 G.2 e4701 e4705 :=
  baseFull (.red_app e4695 e4704 e4524 (h1069 s) ⟨by decide, by decide⟩)

private theorem h1071 (s : Reads G) : Core.Red G.1 G.2 e4702 e4706 :=
  baseFull (.red_app e4701 e4705 e195 (h1070 s) ⟨by decide, by decide⟩)

private theorem h1072 (s : Reads G) : Core.Red G.1 G.2 e4703 e4707 :=
  baseFull (.red_app e4702 e4706 e197 (h1071 s) ⟨by decide, by decide⟩)

private theorem h1073 (s : Reads G) : Core.Red G.1 G.2 e4704 e4708 :=
  baseFull (.red_app e4594 e4615 e128 (h823 s) ⟨by decide, by decide⟩)

private theorem h1086 (s : Reads G) : Core.Red G.1 G.2 e4708 e4714 :=
  baseFull (.red_beta e122 e4614 e128 e4714 (by exact plugCorrect [e128] rfl e4614 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1087 (s : Reads G) : Core.Red G.1 G.2 e4704 e4714 :=
  baseFull (.red_trans e4704 e4708 e4714 (h1073 s) (h1086 s) ⟨by decide, by decide⟩)

private theorem h1088 (s : Reads G) : Core.Red G.1 G.2 e4705 e4715 :=
  baseFull (.red_app e4704 e4714 e4524 (h1087 s) ⟨by decide, by decide⟩)

private theorem h1095 (s : Reads G) : Core.Red G.1 G.2 e4715 e4720 :=
  baseFull (.red_beta e9 e4713 e4524 e4720 (by exact plugCorrect [e4524] rfl e4713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1096 (s : Reads G) : Core.Red G.1 G.2 e4705 e4720 :=
  baseFull (.red_trans e4705 e4715 e4720 (h1088 s) (h1095 s) ⟨by decide, by decide⟩)

private theorem h1097 (s : Reads G) : Core.Red G.1 G.2 e4706 e4721 :=
  baseFull (.red_app e4705 e4720 e195 (h1096 s) ⟨by decide, by decide⟩)

private theorem h1102 (s : Reads G) : Core.Red G.1 G.2 e4721 e4724 :=
  baseFull (.red_beta e4601 e4719 e195 e4724 (by exact plugCorrect [e195] rfl e4719 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1103 (s : Reads G) : Core.Red G.1 G.2 e4706 e4724 :=
  baseFull (.red_trans e4706 e4721 e4724 (h1097 s) (h1102 s) ⟨by decide, by decide⟩)

private theorem h1104 (s : Reads G) : Core.Red G.1 G.2 e4707 e4725 :=
  baseFull (.red_app e4706 e4724 e197 (h1103 s) ⟨by decide, by decide⟩)

private theorem h1107 (s : Reads G) : Core.Red G.1 G.2 e4725 e4726 :=
  baseFull (.red_beta e4604 e4723 e197 e4726 (by exact plugCorrect [e197] rfl e4723 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1108 (s : Reads G) : Core.Red G.1 G.2 e4707 e4726 :=
  baseFull (.red_trans e4707 e4725 e4726 (h1104 s) (h1107 s) ⟨by decide, by decide⟩)

private theorem h1109 (s : Reads G) : Core.Red G.1 G.2 e4716 e4727 :=
  baseFull (.red_app e4626 e4651 e128 (h899 s) ⟨by decide, by decide⟩)

private theorem h1110 (s : Reads G) : Core.Red G.1 G.2 e4722 e4728 :=
  baseFull (.red_app e4716 e4727 e4635 (h1109 s) ⟨by decide, by decide⟩)

private theorem h1111 (s : Reads G) : Core.Red G.1 G.2 e4726 e4729 :=
  baseFull (.red_app e4722 e4728 e4640 (h1110 s) ⟨by decide, by decide⟩)

private theorem h1112 (s : Reads G) : Core.Red G.1 G.2 e4727 e4730 :=
  baseFull (.red_app e4651 e4663 e128 (h923 s) ⟨by decide, by decide⟩)

private theorem h1120 (s : Reads G) : Core.Red G.1 G.2 e4730 e4733 :=
  baseFull (.red_beta e122 e4662 e128 e4733 (by exact plugCorrect [e128] rfl e4662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1121 (s : Reads G) : Core.Red G.1 G.2 e4727 e4733 :=
  baseFull (.red_trans e4727 e4730 e4733 (h1112 s) (h1120 s) ⟨by decide, by decide⟩)

private theorem h1122 (s : Reads G) : Core.Red G.1 G.2 e4728 e4734 :=
  baseFull (.red_app e4727 e4733 e4635 (h1121 s) ⟨by decide, by decide⟩)

private theorem h1126 (s : Reads G) : Core.Red G.1 G.2 e4734 e4736 :=
  baseFull (.red_beta e4655 e4732 e4635 e4736 (by exact plugCorrect [e4635] rfl e4732 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1127 (s : Reads G) : Core.Red G.1 G.2 e4728 e4736 :=
  baseFull (.red_trans e4728 e4734 e4736 (h1122 s) (h1126 s) ⟨by decide, by decide⟩)

private theorem h1128 (s : Reads G) : Core.Red G.1 G.2 e4729 e4737 :=
  baseFull (.red_app e4728 e4736 e4640 (h1127 s) ⟨by decide, by decide⟩)

private theorem h1131 (s : Reads G) : Core.Red G.1 G.2 e4737 e4738 :=
  baseFull (.red_beta e4656 e4735 e4640 e4738 (by exact plugCorrect [e4640] rfl e4735 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1143 (s : Reads G) : Core.Red G.1 G.2 e4738 e4745 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e4625) (l := e4635) (r := e4640) (major := e128) (.inl rfl) rfl rfl rfl rfl

private theorem h1147 (s : Reads G) : Core.Red G.1 G.2 e4743 e4747 :=
  baseFull (.red_beta e4642 e4740 e4625 e4747 (by exact plugCorrect [e4625] rfl e4740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1148 (s : Reads G) : Core.Red G.1 G.2 e4744 e4748 :=
  baseFull (.red_app e4743 e4747 e4635 (h1147 s) ⟨by decide, by decide⟩)

private theorem h1150 (s : Reads G) : Core.Red G.1 G.2 e4748 e4749 :=
  baseFull (.red_beta e4655 e4746 e4635 e4749 (by exact plugCorrect [e4635] rfl e4746 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1151 (s : Reads G) : Core.Red G.1 G.2 e4744 e4749 :=
  baseFull (.red_trans e4744 e4748 e4749 (h1148 s) (h1150 s) ⟨by decide, by decide⟩)

private theorem h1152 (s : Reads G) : Core.Red G.1 G.2 e4745 e4750 :=
  baseFull (.red_app e4744 e4749 e4640 (h1151 s) ⟨by decide, by decide⟩)

private theorem h1154 (s : Reads G) : Core.Red G.1 G.2 e4750 e4635 :=
  baseFull (.red_beta e4656 e4635 e4640 e4635 (by exact plugCorrect [e4640] rfl e4635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1157 (s : Reads G) : Core.Red G.1 G.2 e4635 e4532 :=
  baseFull (.red_beta e9 e194 e4524 e4532 (by exact plugCorrect [e4524] rfl e194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1158 (s : Reads G) : Core.Red G.1 G.2 e4750 e4532 :=
  baseFull (.red_trans e4750 e4635 e4532 (h1154 s) (h1157 s) ⟨by decide, by decide⟩)

private theorem h1159 (s : Reads G) : Core.Red G.1 G.2 e4745 e4532 :=
  baseFull (.red_trans e4745 e4750 e4532 (h1152 s) (h1158 s) ⟨by decide, by decide⟩)

private theorem h1160 (s : Reads G) : Core.Red G.1 G.2 e4738 e4532 :=
  baseFull (.red_trans e4738 e4745 e4532 (h1143 s) (h1159 s) ⟨by decide, by decide⟩)

private theorem h1161 (s : Reads G) : Core.Red G.1 G.2 e4737 e4532 :=
  baseFull (.red_trans e4737 e4738 e4532 (h1131 s) (h1160 s) ⟨by decide, by decide⟩)

private theorem h1162 (s : Reads G) : Core.Red G.1 G.2 e4729 e4532 :=
  baseFull (.red_trans e4729 e4737 e4532 (h1128 s) (h1161 s) ⟨by decide, by decide⟩)

private theorem h1166 (s : Reads G) : Core.DefEq G.1 G.2 e4729 e4532 true :=
  baseFull (.defeq_red e4729 e4532 e4532 true true false (h1162 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 155 [] [e4524]) s.elim28 s.plain28) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1167 (s : Reads G) : Core.DefEq G.1 G.2 e4726 e4532 true :=
  baseFull (.defeq_red e4726 e4729 e4532 true true true (h1111 s) (fun _ => h1166 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1168 (s : Reads G) : Core.DefEq G.1 G.2 e4707 e4532 true :=
  baseFull (.defeq_red e4707 e4726 e4532 true true true (h1108 s) (fun _ => h1167 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1169 (s : Reads G) : Core.DefEq G.1 G.2 e4703 e4532 true :=
  baseFull (.defeq_red e4703 e4707 e4532 true true true (h1072 s) (fun _ => h1168 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1170 (s : Reads G) : Core.DefEq G.1 G.2 e4694 e4532 true :=
  baseFull (.defeq_red e4694 e4703 e4532 true true true (h1068 s) (fun _ => h1169 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1171 (s : Reads G) : Core.DefEq G.1 G.2 e4691 e4532 true :=
  baseFull (.defeq_red e4691 e4694 e4532 true true true (h1049 s) (fun _ => h1170 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1172 (s : Reads G) : Core.DefEq G.1 G.2 e4532 e4691 true :=
  baseFull (.defeq_symm e4532 e4691 true true (h1171 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1174 (s : Reads G) : Core.Check G.1 G.2 e4689 e4525 :=
  baseFull (.check_app e4533 e4688 e4692 e4691 e4525 e4532 e4525 (h1046 s) (.inl rfl) (h1047 s) (fun _ => h1172 s) (by exact plugCorrect [e4688] rfl e4525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1176 (s : Reads G) : Core.Check G.1 G.2 e4690 e9 :=
  baseFull (.check_app e4545 e4689 e4526 e4525 e9 e4525 e9 (h700 s) (.inl rfl) (h1174 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4689] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1177 (s : Reads G) : Core.Check G.1 G.2 e4549 e9 :=
  baseFull (.check_pi e4532 e4548 e4690 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4688] rfl e4548 0 (by decide)) (h1030 s) (.inl rfl) (h1176 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1179 (s : Reads G) : Core.Check G.1 G.2 e4554 e4525 :=
  baseFull (.check_fvar 3 e4525 ⟨by decide, by decide⟩)

private theorem h1181 (s : Reads G) : Core.Check G.1 G.2 e4555 e9 :=
  baseFull (.check_app e4545 e4554 e4526 e4525 e9 e4525 e9 (h700 s) (.inl rfl) (h1179 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4554] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1182 (s : Reads G) : Core.Check G.1 G.2 e4556 e9 :=
  baseFull (.check_pi e4549 e4555 e4555 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4751] rfl e4555 0 (by decide)) (h1177 s) (.inl rfl) (h1181 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1183 (s : Reads G) : Core.Check G.1 G.2 e4557 e9 :=
  baseFull (.check_pi e4547 e4556 e4556 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4687] rfl e4556 0 (by decide)) (h1025 s) (.inl rfl) (h1182 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1184 (s : Reads G) : Core.Check G.1 G.2 e4553 e9 :=
  baseFull (.check_pi e4525 e4552 e4557 e0 e9 3 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4554] rfl e4552 0 (by decide)) (h664 s) (.inl rfl) (h1183 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1185 (s : Reads G) : Core.Check G.1 G.2 e4540 e9 :=
  baseFull (.check_pi e4526 e4539 e4553 e0 e9 2 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4545] rfl e4539 0 (by decide)) (h668 s) (.inl rfl) (h1184 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1186 (s : Reads G) : Core.Check G.1 G.2 e4521 e9 :=
  baseFull (.check_pi e1 e4520 e4540 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e4520 0 (by decide)) (h1 s) (.inl rfl) (h1185 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1187 (s : Reads G) : Core.Check G.1 G.2 e277 e9 :=
  baseFull (.check_pi e1 e276 e4521 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4352] rfl e276 0 (by decide)) (h1 s) (.inl rfl) (h1186 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1407 (s : Reads G) : Core.Check G.1 G.2 e278 e4849 :=
  baseFull (.check_const 1108 1 0 [Level.zero] e220 e4849 rfl s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h1431 (s : Reads G) : Core.Check G.1 G.2 e4786 e4855 :=
  baseFull (.check_app e278 e4524 e4849 e9 e4848 e9 e4855 (h1407 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e4848 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1436 (s : Reads G) : Core.Check G.1 G.2 e4810 e4526 :=
  baseFull (.check_lam e4525 e4809 e4555 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4554] rfl e4809 0 (by decide)) (h664 s) (.inl rfl) (h1181 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1451 (s : Reads G) : Core.Check G.1 G.2 e4811 e4861 :=
  baseFull (.check_app e4786 e4810 e4855 e4526 e4854 e4526 e4861 (h1431 s) (.inl rfl) (h1436 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4810] rfl e4854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1457 (s : Reads G) : Core.Check G.1 G.2 e4827 e4863 :=
  baseFull (.check_app e4811 e4554 e4861 e4525 e4860 e4525 e4863 (h1451 s) (.inl rfl) (h1179 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4554] rfl e4860 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1474 (s : Reads G) : Core.Check G.1 G.2 e4864 e122 :=
  baseFull (.check_fvar 6 e122 ⟨by decide, by decide⟩)

private theorem h1476 (s : Reads G) : Core.Check G.1 G.2 e4865 e123 :=
  baseFull (.check_app e201 e4864 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1474 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4864] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1477 (s : Reads G) : Core.Check G.1 G.2 e4866 e9 :=
  baseFull (.check_app e4865 e4524 e123 e9 e9 e9 e9 (h1476 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1486 (s : Reads G) : Core.Check G.1 G.2 e290 e4875 :=
  baseFull (.check_const 157 1 0 [Level.zero] e151 e4875 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1501 (s : Reads G) : Core.Check G.1 G.2 e4876 e122 :=
  baseFull (.check_fvar 3 e122 ⟨by decide, by decide⟩)

private theorem h1503 (s : Reads G) : Core.Check G.1 G.2 e4877 e123 :=
  baseFull (.check_app e201 e4876 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4876] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1504 (s : Reads G) : Core.Check G.1 G.2 e4878 e9 :=
  baseFull (.check_app e4877 e4524 e123 e9 e9 e9 e9 (h1503 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1513 (s : Reads G) : Core.Check G.1 G.2 e4879 e4886 :=
  baseFull (.check_app e4527 e4876 e4563 e122 e4562 e122 e4886 (h711 s) (.inl rfl) (h1501 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4876] rfl e4562 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1514 (s : Reads G) : Core.Check G.1 G.2 e4883 e4878 :=
  baseFull (.check_fvar 4 e4878 ⟨by decide, by decide⟩)

private theorem h1516 (s : Reads G) : Core.Check G.1 G.2 e4884 e4525 :=
  baseFull (.check_app e4879 e4883 e4886 e4878 e4525 e4878 e4525 (h1513 s) (.inl rfl) (h1514 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4883] rfl e4525 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1518 (s : Reads G) : Core.Check G.1 G.2 e4885 e9 :=
  baseFull (.check_app e4545 e4884 e4526 e4525 e9 e4525 e9 (h700 s) (.inl rfl) (h1516 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4884] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1519 (s : Reads G) : Core.Check G.1 G.2 e4882 e9 :=
  baseFull (.check_pi e4878 e4881 e4885 e9 e9 4 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e4883] rfl e4881 0 (by decide)) (h1504 s) (.inl rfl) (h1518 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h1521 (s : Reads G) : Core.Check G.1 G.2 e4815 e4874 :=
  baseFull (.check_lam e122 e4814 e4882 e9 e9 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4876] rfl e4814 0 (by decide)) (h285 s) (.inl rfl) (h1519 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1536 (s : Reads G) : Core.Check G.1 G.2 e4816 e4892 :=
  baseFull (.check_app e290 e4815 e4875 e4874 e150 e4874 e4892 (h1486 s) (.inl rfl) (h1521 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4815] rfl e150 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1544 (s : Reads G) : Core.Check G.1 G.2 e4867 e4895 :=
  baseFull (.check_app e4816 e4864 e4892 e122 e4891 e122 e4895 (h1536 s) (.inl rfl) (h1474 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4864] rfl e4891 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1546 (s : Reads G) : Core.Check G.1 G.2 e309 e123 :=
  baseFull (.check_app e201 e128 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1547 (s : Reads G) : Core.Check G.1 G.2 e4691 e9 :=
  baseFull (.check_app e309 e4524 e123 e9 e9 e9 e9 (h1546 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1552 (s : Reads G) : Core.Check G.1 G.2 e4839 e4549 :=
  baseFull (.check_fvar 5 e4549 ⟨by decide, by decide⟩)

private theorem h1553 (s : Reads G) : Core.Check G.1 G.2 e4896 e4691 :=
  baseFull (.check_fvar 6 e4691 ⟨by decide, by decide⟩)

private theorem h1558 (s : Reads G) : Core.Check G.1 G.2 e4897 e4899 :=
  baseFull (.check_app e4839 e4896 e4549 e4532 e4548 e4691 e4899 (h1552 s) (.inl rfl) (h1553 s) (fun _ => h1171 s) (by exact plugCorrect [e4896] rfl e4548 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1564 (s : Reads G) : Core.Check G.1 G.2 e4841 e4900 :=
  baseFull (.check_lam e4691 e4840 e4897 e4899 e4548 e9 6 Level.zero (by decide) (by exact plugCorrect [e4896] rfl e4840 0 (by decide)) (h1547 s) (.inl rfl) (h1558 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1571 (s : Reads G) : Core.Red G.1 G.2 e4887 e4900 :=
  baseFull (.red_beta e122 e4814 e128 e4900 (by exact plugCorrect [e128] rfl e4814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1574 (s : Reads G) : Core.DefEq G.1 G.2 e4887 e4900 true :=
  baseFull (.defeq_red e4887 e4900 e4900 true true false (h1571 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4900 [] (Spine.spine_head e4900 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1575 (s : Reads G) : Core.DefEq G.1 G.2 e4900 e4887 true :=
  baseFull (.defeq_symm e4900 e4887 true true (h1574 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1577 (s : Reads G) : Core.Check G.1 G.2 e4868 e4894 :=
  baseFull (.check_app e4867 e4841 e4895 e4887 e4894 e4900 e4894 (h1544 s) (.inl rfl) (h1564 s) (fun _ => h1575 s) (by exact plugCorrect [e4841] rfl e4894 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1579 (s : Reads G) : Core.Check G.1 G.2 e316 e123 :=
  baseFull (.check_app e201 e133 e124 e122 e123 e122 e123 (h301 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1580 (s : Reads G) : Core.Check G.1 G.2 e4564 e9 :=
  baseFull (.check_app e316 e4524 e123 e9 e9 e9 e9 (h1579 s) (.inl rfl) (h662 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4524] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1585 (s : Reads G) : Core.Check G.1 G.2 e4687 e4547 :=
  baseFull (.check_fvar 4 e4547 ⟨by decide, by decide⟩)

private theorem h1586 (s : Reads G) : Core.Check G.1 G.2 e4901 e4564 :=
  baseFull (.check_fvar 5 e4564 ⟨by decide, by decide⟩)

private theorem h1587 (s : Reads G) : Core.DefEq G.1 G.2 e4578 e4580 true :=
  baseFull (.defeq_symm e4578 e4580 true true (h1013 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1588 (s : Reads G) : Core.DefEq G.1 G.2 e4569 e4580 true :=
  baseFull (.defeq_red e4569 e4578 e4580 true true true (h751 s) (fun _ => h1587 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1589 (s : Reads G) : Core.DefEq G.1 G.2 e4580 e4569 true :=
  baseFull (.defeq_symm e4580 e4569 true true (h1588 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1590 (s : Reads G) : Core.DefEq G.1 G.2 e4567 e4569 true :=
  baseFull (.defeq_red e4567 e4580 e4569 true true true (h753 s) (fun _ => h1589 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1591 (s : Reads G) : Core.DefEq G.1 G.2 e4524 e4569 true :=
  baseFull (.defeq_red e4524 e4567 e4569 true true true (h725 s) (fun _ => h1590 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1592 (s : Reads G) : Core.DefEq G.1 G.2 e4569 e4524 true :=
  baseFull (.defeq_symm e4569 e4524 true true (h1591 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1593 (s : Reads G) : Core.DefEq G.1 G.2 e4564 e4524 true :=
  baseFull (.defeq_red e4564 e4569 e4524 true true true (h729 s) (fun _ => h1592 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1598 (s : Reads G) : Core.Check G.1 G.2 e4902 e4904 :=
  baseFull (.check_app e4687 e4901 e4547 e4524 e4546 e4564 e4904 (h1585 s) (.inl rfl) (h1586 s) (fun _ => h1593 s) (by exact plugCorrect [e4901] rfl e4546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1604 (s : Reads G) : Core.Check G.1 G.2 e4832 e4905 :=
  baseFull (.check_lam e4564 e4831 e4902 e4904 e4546 e9 5 Level.zero (by decide) (by exact plugCorrect [e4901] rfl e4831 0 (by decide)) (h1580 s) (.inl rfl) (h1598 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1611 (s : Reads G) : Core.Red G.1 G.2 e4888 e4905 :=
  baseFull (.red_beta e122 e4814 e133 e4905 (by exact plugCorrect [e133] rfl e4814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1614 (s : Reads G) : Core.DefEq G.1 G.2 e4888 e4905 true :=
  baseFull (.defeq_red e4888 e4905 e4905 true true false (h1611 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4905 [] (Spine.spine_head e4905 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1615 (s : Reads G) : Core.DefEq G.1 G.2 e4905 e4888 true :=
  baseFull (.defeq_symm e4905 e4888 true true (h1614 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1617 (s : Reads G) : Core.Check G.1 G.2 e4869 e4893 :=
  baseFull (.check_app e4868 e4832 e4894 e4888 e4893 e4905 e4893 (h1577 s) (.inl rfl) (h1604 s) (fun _ => h1615 s) (by exact plugCorrect [e4832] rfl e4893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1624 (s : Reads G) : Core.Red G.1 G.2 e4893 e4909 :=
  baseFull (.red_beta e122 e4814 e4864 e4909 (by exact plugCorrect [e4864] rfl e4814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1625 (s : Reads G) : Core.Check G.1 G.2 e4872 e4866 :=
  baseFull (.check_fvar 7 e4866 ⟨by decide, by decide⟩)

private theorem h1630 (s : Reads G) : Core.Check G.1 G.2 e4873 e4911 :=
  baseFull (.check_app e4869 e4872 e4893 e4866 e4908 e4866 e4911 (h1617 s) (.inr (h1624 s)) (h1625 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4872] rfl e4908 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1636 (s : Reads G) : Core.Check G.1 G.2 e4871 e4909 :=
  baseFull (.check_lam e4866 e4870 e4873 e4911 e4908 e9 7 Level.zero (by decide) (by exact plugCorrect [e4872] rfl e4870 0 (by decide)) (h1477 s) (.inl rfl) (h1630 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1650 (s : Reads G) : Core.Check G.1 G.2 e4846 e4912 :=
  baseFull (.check_lam e122 e4845 e4871 e4909 e4814 e0 6 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4864] rfl e4845 0 (by decide)) (h285 s) (.inl rfl) (h1636 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1660 (s : Reads G) : Core.Red G.1 G.2 e4915 e4885 :=
  baseFull (.red_beta e4525 e4809 e4884 e4885 (by exact plugCorrect [e4884] rfl e4809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1664 (s : Reads G) : Core.DefEq G.1 G.2 e4915 e4885 true :=
  baseFull (.defeq_red e4915 e4885 e4885 true true false (h1660 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4545 [e4884] (Spine.spine_app _ e4884 _ [] (Spine.spine_head e4545 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1665 (s : Reads G) : Core.DefEq G.1 G.2 e4885 e4915 true :=
  baseFull (.defeq_symm e4885 e4915 true true (h1664 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1666 (s : Reads G) : Core.DefEq G.1 G.2 e4882 e4914 true :=
  baseFull (.defeq_pi e4878 e4878 e4881 e4913 e4885 e4915 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4883] rfl e4881 0 (by decide)) (by exact plugCorrect [e4883] rfl e4913 0 (by decide)) (fun _ => h1665 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1667 (s : Reads G) : Core.DefEq G.1 G.2 e4912 e4858 true :=
  baseFull (.defeq_pi e122 e122 e4814 e4857 e4882 e4914 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4876] rfl e4814 0 (by decide)) (by exact plugCorrect [e4876] rfl e4857 0 (by decide)) (fun _ => h1666 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1669 (s : Reads G) : Core.Check G.1 G.2 e4847 e4862 :=
  baseFull (.check_app e4827 e4846 e4863 e4858 e4862 e4912 e4862 (h1457 s) (.inl rfl) (h1650 s) (fun _ => h1667 s) (by exact plugCorrect [e4846] rfl e4862 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1671 (s : Reads G) : Core.Check G.1 G.2 e4838 e4916 :=
  baseFull (.check_lam e4549 e4837 e4847 e4862 e4862 e9 5 Level.zero (by decide) (by exact plugCorrect [e4839] rfl e4837 0 (by decide)) (h1177 s) (.inl rfl) (h1669 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1673 (s : Reads G) : Core.Check G.1 G.2 e4830 e4917 :=
  baseFull (.check_lam e4547 e4829 e4838 e4916 e4916 e9 4 Level.zero (by decide) (by exact plugCorrect [e4687] rfl e4829 0 (by decide)) (h1025 s) (.inl rfl) (h1671 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1681 (s : Reads G) : Core.Check G.1 G.2 e4826 e4921 :=
  baseFull (.check_lam e4525 e4825 e4830 e4917 e4920 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4554] rfl e4825 0 (by decide)) (h664 s) (.inl rfl) (h1673 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1703 (s : Reads G) : Core.Check G.1 G.2 e4808 e4926 :=
  baseFull (.check_lam e4526 e4807 e4826 e4921 e4925 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4545] rfl e4807 0 (by decide)) (h668 s) (.inl rfl) (h1681 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Check G.1 G.2 e4785 e4932 :=
  baseFull (.check_lam e1 e4784 e4808 e4926 e4931 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e4784 0 (by decide)) (h1 s) (.inl rfl) (h1703 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1829 (s : Reads G) : Core.Check G.1 G.2 e329 e4939 :=
  baseFull (.check_lam e1 e328 e4785 e4932 e4938 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e328 0 (by decide)) (h1 s) (.inl rfl) (h1765 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h1851 (s : Reads G) : Core.Red G.1 G.2 e4862 e4555 :=
  baseFull (.red_beta e4525 e4809 e4554 e4555 (by exact plugCorrect [e4554] rfl e4809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1854 (s : Reads G) : Core.DefEq G.1 G.2 e4862 e4555 true :=
  baseFull (.defeq_red e4862 e4555 e4555 true true false (h1851 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4545 [e4554] (Spine.spine_app _ e4554 _ [] (Spine.spine_head e4545 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h1855 (s : Reads G) : Core.DefEq G.1 G.2 e4916 e4556 true :=
  baseFull (.defeq_pi e4549 e4549 e4862 e4555 e4862 e4555 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4751] rfl e4862 0 (by decide)) (by exact plugCorrect [e4751] rfl e4555 0 (by decide)) (fun _ => h1854 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1856 (s : Reads G) : Core.DefEq G.1 G.2 e4917 e4557 true :=
  baseFull (.defeq_pi e4547 e4547 e4916 e4556 e4916 e4556 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4687] rfl e4916 0 (by decide)) (by exact plugCorrect [e4687] rfl e4556 0 (by decide)) (fun _ => h1855 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1857 (s : Reads G) : Core.DefEq G.1 G.2 e4921 e4553 true :=
  baseFull (.defeq_pi e4525 e4525 e4920 e4552 e4917 e4557 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4554] rfl e4920 0 (by decide)) (by exact plugCorrect [e4554] rfl e4552 0 (by decide)) (fun _ => h1856 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1858 (s : Reads G) : Core.DefEq G.1 G.2 e4926 e4540 true :=
  baseFull (.defeq_pi e4526 e4526 e4925 e4539 e4921 e4553 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4545] rfl e4925 0 (by decide)) (by exact plugCorrect [e4545] rfl e4539 0 (by decide)) (fun _ => h1857 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1859 (s : Reads G) : Core.DefEq G.1 G.2 e4932 e4521 true :=
  baseFull (.defeq_pi e1 e1 e4931 e4520 e4926 e4540 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e4931 0 (by decide)) (by exact plugCorrect [e4522] rfl e4520 0 (by decide)) (fun _ => h1858 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h1860 (s : Reads G) : Core.DefEq G.1 G.2 e4939 e277 true :=
  baseFull (.defeq_pi e1 e1 e4938 e276 e4932 e4521 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4352] rfl e4938 0 (by decide)) (by exact plugCorrect [e4352] rfl e276 0 (by decide)) (fun _ => h1859 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e277
def declValue : Expr := e329
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "mod_lt") "match_1_1"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h1187 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h1829 s,.inr (relax (h1860 s) rfl rfl)⟩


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
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1136).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1136)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatMod_ltMatch_1_1
