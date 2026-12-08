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

namespace VLean.TermAdmission.StringRealDecidableIsTrue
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
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e125 : Expr := (Expr.pi e9 e119)
private abbrev e126 : Expr := (Expr.pi e122 e125)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e128 : Expr := (Expr.const 16 [])
private abbrev e129 : Expr := (Expr.app e127 e128)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e130 : Expr := (Expr.app e129 e5)
private abbrev e131 : Expr := (Expr.pi e9 e130)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e133 : Expr := (Expr.const 17 [])
private abbrev e134 : Expr := (Expr.app e132 e133)
private abbrev e135 : Expr := (Expr.app e134 e5)
private abbrev e136 : Expr := (Expr.pi e9 e135)
private abbrev e137 : Expr := (Expr.app e132 e127)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e138 : Expr := (Expr.app e137 e8)
private abbrev e139 : Expr := (Expr.pi e136 e138)
private abbrev e140 : Expr := (Expr.pi e131 e139)
private abbrev e141 : Expr := (Expr.pi e9 e140)
private abbrev e142 : Expr := (Expr.pi e122 e141)
private abbrev e143 : Expr := (Expr.pi e126 e142)
private abbrev e144 : Expr := (Expr.pi e122 e119)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e145 : Expr := (Expr.app e7 e128)
private abbrev e146 : Expr := (Expr.app e8 e133)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e148 : Expr := (Expr.pi e146 e147)
private abbrev e149 : Expr := (Expr.pi e145 e148)
private abbrev e150 : Expr := (Expr.pi e122 e149)
private abbrev e151 : Expr := (Expr.pi e144 e150)
private abbrev e201 : Expr := (Expr.const 159 [])
private abbrev e202 : Expr := (Expr.app e201 e5)
private abbrev e204 : Expr := (Expr.app e202 e7)
private abbrev e117 : Expr := (Expr.const 162 [])
private abbrev e205 : Expr := (Expr.app e117 e8)
private abbrev e206 : Expr := (Expr.pi e204 e205)
private abbrev e207 : Expr := (Expr.pi e122 e206)
private abbrev e208 : Expr := (Expr.pi e9 e207)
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
private abbrev e4413 : Expr := (Expr.fvar 0 e9)
private abbrev e4414 : Expr := (Expr.app e117 e4413)
private abbrev e209 : Expr := (Expr.const 163 [])
private abbrev e4416 : Expr := (Expr.app e202 e4413)
private abbrev e4448 : Expr := (Expr.pi e4416 e4414)
private abbrev e4449 : Expr := (Expr.pi e122 e4448)
private abbrev e4417 : Expr := (Expr.app e209 e4413)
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
private abbrev e5612 : Expr := (Expr.pi e4413 e4414)
private abbrev e5613 : Expr := (Expr.fvar 1 e4413)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e459 : Expr := (Expr.pi e5 e121)
private abbrev e460 : Expr := (Expr.pi e9 e459)
private abbrev e5618 : Expr := (Expr.app e316 e4413)
private abbrev e5619 : Expr := (Expr.pi e5618 e4414)
private abbrev e5614 : Expr := (Expr.app e4417 e133)
private abbrev e5620 : Expr := (Expr.app e4568 e4413)
private abbrev e5621 : Expr := (Expr.app e4574 e4413)
private abbrev e5622 : Expr := (Expr.app e4570 e4413)
private abbrev e5623 : Expr := (Expr.app e5622 e195)
private abbrev e5624 : Expr := (Expr.app e5623 e197)
private abbrev e5625 : Expr := (Expr.app e4595 e4413)
private abbrev e5626 : Expr := (Expr.app e5625 e195)
private abbrev e5627 : Expr := (Expr.app e5626 e197)
private abbrev e5628 : Expr := (Expr.app e4622 e4413)
private abbrev e5629 : Expr := (Expr.app e4605 e4413)
private abbrev e5630 : Expr := (Expr.lam e122 e5629)
private abbrev e5631 : Expr := (Expr.app e4584 e5630)
private abbrev e5632 : Expr := (Expr.app e5631 e133)
private abbrev e5633 : Expr := (Expr.app e7 e4413)
private abbrev e5634 : Expr := (Expr.app e5632 e5633)
private abbrev e5635 : Expr := (Expr.app e5 e4413)
private abbrev e5636 : Expr := (Expr.app e5634 e5635)
private abbrev e5637 : Expr := (Expr.lam e4604 e5636)
private abbrev e5638 : Expr := (Expr.lam e4601 e5637)
private abbrev e5639 : Expr := (Expr.app e5638 e195)
private abbrev e5640 : Expr := (Expr.app e195 e4413)
private abbrev e5641 : Expr := (Expr.app e5632 e5640)
private abbrev e5642 : Expr := (Expr.app e5641 e5635)
private abbrev e5643 : Expr := (Expr.lam e4604 e5642)
private abbrev e5644 : Expr := (Expr.app e5643 e197)
private abbrev e5645 : Expr := (Expr.app e197 e4413)
private abbrev e5646 : Expr := (Expr.app e5641 e5645)
private abbrev e5647 : Expr := (Expr.app e4650 e5630)
private abbrev e5648 : Expr := (Expr.app e5647 e133)
private abbrev e5649 : Expr := (Expr.app e5648 e5640)
private abbrev e5650 : Expr := (Expr.app e5649 e5645)
private abbrev e5651 : Expr := (Expr.app e5630 e128)
private abbrev e5652 : Expr := (Expr.app e5630 e133)
private abbrev e5653 : Expr := (Expr.app e1592 e5630)
private abbrev e5654 : Expr := (Expr.app e5653 e7)
private abbrev e5655 : Expr := (Expr.app e5654 e5)
private abbrev e5656 : Expr := (Expr.app e5655 e8)
private abbrev e5657 : Expr := (Expr.lam e5652 e5656)
private abbrev e5658 : Expr := (Expr.lam e5651 e5657)
private abbrev e5659 : Expr := (Expr.lam e122 e5658)
private abbrev e5660 : Expr := (Expr.app e5659 e133)
private abbrev e5661 : Expr := (Expr.app e5655 e133)
private abbrev e5662 : Expr := (Expr.lam e5652 e5661)
private abbrev e5663 : Expr := (Expr.lam e5651 e5662)
private abbrev e5664 : Expr := (Expr.app e5663 e5640)
private abbrev e5665 : Expr := (Expr.app e5653 e5640)
private abbrev e5666 : Expr := (Expr.app e5665 e5)
private abbrev e5667 : Expr := (Expr.app e5666 e133)
private abbrev e5668 : Expr := (Expr.lam e5652 e5667)
private abbrev e5669 : Expr := (Expr.app e5668 e5645)
private abbrev e5670 : Expr := (Expr.app e5665 e5645)
private abbrev e5671 : Expr := (Expr.app e5670 e133)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4676 : Expr := (Expr.lam e153 e5)
private abbrev e4677 : Expr := (Expr.lam e152 e4676)
private abbrev e4679 : Expr := (Expr.lam e4642 e4677)
private abbrev e5672 : Expr := (Expr.app e4679 e5630)
private abbrev e5673 : Expr := (Expr.app e5672 e5640)
private abbrev e5674 : Expr := (Expr.app e5673 e5645)
private abbrev e5675 : Expr := (Expr.lam e5652 e5)
private abbrev e5676 : Expr := (Expr.lam e5651 e5675)
private abbrev e5677 : Expr := (Expr.app e5676 e5640)
private abbrev e5678 : Expr := (Expr.app e5675 e5645)
private abbrev e5617 : Expr := (Expr.app e5614 e5613)
private abbrev e5615 : Expr := (Expr.app e5614 e5)
private abbrev e5616 : Expr := (Expr.lam e4413 e5615)
private abbrev e461 : Expr := (Expr.app e209 e7)
private abbrev e462 : Expr := (Expr.app e461 e133)
private abbrev e463 : Expr := (Expr.app e462 e5)
private abbrev e464 : Expr := (Expr.lam e5 e463)
private abbrev e465 : Expr := (Expr.lam e9 e464)

structure Reads (G : Context) : Prop where
  c20 : G.1.constType 162 0 e116 0
  c22 : G.1.constType 159 0 e124 0
  c23 : G.1.constType 158 1 e143 0
  c25 : G.1.constType 17 0 e122 0
  c26 : G.1.constType 157 1 e151 0
  c30 : G.1.constType 163 0 e208 0
  v22 : G.1.constValue 159 e200 0
  v23 : G.1.constValue 158 e183 0
  v26 : G.1.constValue 157 e167 0
  plain22 : G.1.natOpClass 159 = 0
  elim22 : G.1.eliminator 159 = false
  plain23 : G.1.natOpClass 158 = 0
  elim23 : G.1.eliminator 158 = false
  plain26 : G.1.natOpClass 157 = 0
  elim26 : G.1.eliminator 157 = false
  bool : NatReflectsReduction.BoolColumns G

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h251 (s : Reads G) : Core.Check G.1 G.2 e117 e116 :=
  baseFull (.check_const 162 0 0 [] e116 e116 rfl s.c20 (by lv) ⟨by decide, by decide⟩)

private theorem h252 (s : Reads G) : Core.Check G.1 G.2 e4413 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h254 (s : Reads G) : Core.Check G.1 G.2 e4414 e0 :=
  baseFull (.check_app e117 e4413 e116 e9 e0 e9 e0 (h251 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h315 (s : Reads G) : Core.Check G.1 G.2 e209 e208 :=
  baseFull (.check_const 163 0 0 [] e208 e208 rfl s.c30 (by lv) ⟨by decide, by decide⟩)

private theorem h324 (s : Reads G) : Core.Check G.1 G.2 e4417 e4449 :=
  baseFull (.check_app e209 e4413 e208 e9 e207 e9 e4449 (h315 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e207 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h3737 (s : Reads G) : Core.Check G.1 G.2 e5612 e0 :=
  baseFull (.check_pi e4413 e4414 e4414 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5613] rfl e4414 0 (by decide)) (h252 s) (.inl rfl) (h254 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3738 (s : Reads G) : Core.Check G.1 G.2 e460 e0 :=
  baseFull (.check_pi e9 e459 e5612 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e459 0 (by decide)) (h221 s) (.inl rfl) (h3737 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h3754 (s : Reads G) : Core.Check G.1 G.2 e5614 e5619 :=
  baseFull (.check_app e4417 e133 e4449 e122 e4448 e122 e5619 (h324 s) (.inl rfl) (h713 s) (fun h => (h rfl).elim) (by exact plugCorrect [e133] rfl e4448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3755 (s : Reads G) : Core.Check G.1 G.2 e5613 e4413 :=
  baseFull (.check_fvar 1 e4413 ⟨by decide, by decide⟩)

private theorem h3756 (s : Reads G) : Core.Red G.1 G.2 e5618 e5620 :=
  baseFull (.red_app e316 e4568 e4413 (h728 s) ⟨by decide, by decide⟩)

private theorem h3757 (s : Reads G) : Core.Red G.1 G.2 e5620 e5621 :=
  baseFull (.red_app e4568 e4574 e4413 (h741 s) ⟨by decide, by decide⟩)

private theorem h3764 (s : Reads G) : Core.Red G.1 G.2 e5621 e5624 :=
  baseFull (.red_beta e9 e4573 e4413 e5624 (by exact plugCorrect [e4413] rfl e4573 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3765 (s : Reads G) : Core.Red G.1 G.2 e5620 e5624 :=
  baseFull (.red_trans e5620 e5621 e5624 (h3757 s) (h3764 s) ⟨by decide, by decide⟩)

private theorem h3766 (s : Reads G) : Core.Red G.1 G.2 e5622 e5625 :=
  baseFull (.red_app e4570 e4595 e4413 (h783 s) ⟨by decide, by decide⟩)

private theorem h3767 (s : Reads G) : Core.Red G.1 G.2 e5623 e5626 :=
  baseFull (.red_app e5622 e5625 e195 (h3766 s) ⟨by decide, by decide⟩)

private theorem h3768 (s : Reads G) : Core.Red G.1 G.2 e5624 e5627 :=
  baseFull (.red_app e5623 e5626 e197 (h3767 s) ⟨by decide, by decide⟩)

private theorem h3769 (s : Reads G) : Core.Red G.1 G.2 e5625 e5628 :=
  baseFull (.red_app e4595 e4622 e4413 (h838 s) ⟨by decide, by decide⟩)

private theorem h3787 (s : Reads G) : Core.Red G.1 G.2 e5628 e5638 :=
  baseFull (.red_beta e9 e4621 e4413 e5638 (by exact plugCorrect [e4413] rfl e4621 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3788 (s : Reads G) : Core.Red G.1 G.2 e5625 e5638 :=
  baseFull (.red_trans e5625 e5628 e5638 (h3769 s) (h3787 s) ⟨by decide, by decide⟩)

private theorem h3789 (s : Reads G) : Core.Red G.1 G.2 e5626 e5639 :=
  baseFull (.red_app e5625 e5638 e195 (h3788 s) ⟨by decide, by decide⟩)

private theorem h3797 (s : Reads G) : Core.Red G.1 G.2 e5639 e5643 :=
  baseFull (.red_beta e4601 e5637 e195 e5643 (by exact plugCorrect [e195] rfl e5637 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3798 (s : Reads G) : Core.Red G.1 G.2 e5626 e5643 :=
  baseFull (.red_trans e5626 e5639 e5643 (h3789 s) (h3797 s) ⟨by decide, by decide⟩)

private theorem h3799 (s : Reads G) : Core.Red G.1 G.2 e5627 e5644 :=
  baseFull (.red_app e5626 e5643 e197 (h3798 s) ⟨by decide, by decide⟩)

private theorem h3804 (s : Reads G) : Core.Red G.1 G.2 e5644 e5646 :=
  baseFull (.red_beta e4604 e5642 e197 e5646 (by exact plugCorrect [e197] rfl e5642 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3805 (s : Reads G) : Core.Red G.1 G.2 e5627 e5646 :=
  baseFull (.red_trans e5627 e5644 e5646 (h3799 s) (h3804 s) ⟨by decide, by decide⟩)

private theorem h3806 (s : Reads G) : Core.Red G.1 G.2 e5631 e5647 :=
  baseFull (.red_app e4584 e4650 e5630 (h898 s) ⟨by decide, by decide⟩)

private theorem h3807 (s : Reads G) : Core.Red G.1 G.2 e5632 e5648 :=
  baseFull (.red_app e5631 e5647 e133 (h3806 s) ⟨by decide, by decide⟩)

private theorem h3808 (s : Reads G) : Core.Red G.1 G.2 e5641 e5649 :=
  baseFull (.red_app e5632 e5648 e5640 (h3807 s) ⟨by decide, by decide⟩)

private theorem h3809 (s : Reads G) : Core.Red G.1 G.2 e5646 e5650 :=
  baseFull (.red_app e5641 e5649 e5645 (h3808 s) ⟨by decide, by decide⟩)

private theorem h3830 (s : Reads G) : Core.Red G.1 G.2 e5647 e5659 :=
  baseFull (.red_beta e4642 e4649 e5630 e5659 (by exact plugCorrect [e5630] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3831 (s : Reads G) : Core.Red G.1 G.2 e5648 e5660 :=
  baseFull (.red_app e5647 e5659 e133 (h3830 s) ⟨by decide, by decide⟩)

private theorem h3838 (s : Reads G) : Core.Red G.1 G.2 e5660 e5663 :=
  baseFull (.red_beta e122 e5658 e133 e5663 (by exact plugCorrect [e133] rfl e5658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3839 (s : Reads G) : Core.Red G.1 G.2 e5648 e5663 :=
  baseFull (.red_trans e5648 e5660 e5663 (h3831 s) (h3838 s) ⟨by decide, by decide⟩)

private theorem h3840 (s : Reads G) : Core.Red G.1 G.2 e5649 e5664 :=
  baseFull (.red_app e5648 e5663 e5640 (h3839 s) ⟨by decide, by decide⟩)

private theorem h3851 (s : Reads G) : Core.Red G.1 G.2 e5664 e5668 :=
  baseFull (.red_beta e5651 e5662 e5640 e5668 (by exact plugCorrect [e5640] rfl e5662 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3852 (s : Reads G) : Core.Red G.1 G.2 e5649 e5668 :=
  baseFull (.red_trans e5649 e5664 e5668 (h3840 s) (h3851 s) ⟨by decide, by decide⟩)

private theorem h3853 (s : Reads G) : Core.Red G.1 G.2 e5650 e5669 :=
  baseFull (.red_app e5649 e5668 e5645 (h3852 s) ⟨by decide, by decide⟩)

private theorem h3860 (s : Reads G) : Core.Red G.1 G.2 e5669 e5671 :=
  baseFull (.red_beta e5652 e5667 e5645 e5671 (by exact plugCorrect [e5645] rfl e5667 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3871 (s : Reads G) : Core.Red G.1 G.2 e5671 e5674 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) true (f := e5630) (l := e5640) (r := e5645) (major := e133) (.inl rfl) rfl rfl rfl rfl

private theorem h3880 (s : Reads G) : Core.Red G.1 G.2 e5672 e5676 :=
  baseFull (.red_beta e4642 e4677 e5630 e5676 (by exact plugCorrect [e5630] rfl e4677 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3881 (s : Reads G) : Core.Red G.1 G.2 e5673 e5677 :=
  baseFull (.red_app e5672 e5676 e5640 (h3880 s) ⟨by decide, by decide⟩)

private theorem h3883 (s : Reads G) : Core.Red G.1 G.2 e5677 e5675 :=
  baseFull (.red_beta e5651 e5675 e5640 e5675 (by exact plugCorrect [e5640] rfl e5675 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3884 (s : Reads G) : Core.Red G.1 G.2 e5673 e5675 :=
  baseFull (.red_trans e5673 e5677 e5675 (h3881 s) (h3883 s) ⟨by decide, by decide⟩)

private theorem h3885 (s : Reads G) : Core.Red G.1 G.2 e5674 e5678 :=
  baseFull (.red_app e5673 e5675 e5645 (h3884 s) ⟨by decide, by decide⟩)

private theorem h3886 (s : Reads G) : Core.Red G.1 G.2 e5678 e5645 :=
  baseFull (.red_beta e5652 e5 e5645 e5645 (by exact plugCorrect [e5645] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3887 (s : Reads G) : Core.Red G.1 G.2 e5645 e4413 :=
  baseFull (.red_beta e9 e5 e4413 e4413 (by exact plugCorrect [e4413] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3888 (s : Reads G) : Core.Red G.1 G.2 e5678 e4413 :=
  baseFull (.red_trans e5678 e5645 e4413 (h3886 s) (h3887 s) ⟨by decide, by decide⟩)

private theorem h3889 (s : Reads G) : Core.Red G.1 G.2 e5674 e4413 :=
  baseFull (.red_trans e5674 e5678 e4413 (h3885 s) (h3888 s) ⟨by decide, by decide⟩)

private theorem h3890 (s : Reads G) : Core.Red G.1 G.2 e5671 e4413 :=
  baseFull (.red_trans e5671 e5674 e4413 (h3871 s) (h3889 s) ⟨by decide, by decide⟩)

private theorem h3891 (s : Reads G) : Core.Red G.1 G.2 e5669 e4413 :=
  baseFull (.red_trans e5669 e5671 e4413 (h3860 s) (h3890 s) ⟨by decide, by decide⟩)

private theorem h3892 (s : Reads G) : Core.Red G.1 G.2 e5650 e4413 :=
  baseFull (.red_trans e5650 e5669 e4413 (h3853 s) (h3891 s) ⟨by decide, by decide⟩)

private theorem h3895 (s : Reads G) : Core.DefEq G.1 G.2 e5650 e4413 true :=
  baseFull (.defeq_red e5650 e4413 e4413 true true false (h3892 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4413 [] (Spine.spine_head e4413 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3896 (s : Reads G) : Core.DefEq G.1 G.2 e5646 e4413 true :=
  baseFull (.defeq_red e5646 e5650 e4413 true true true (h3809 s) (fun _ => h3895 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3897 (s : Reads G) : Core.DefEq G.1 G.2 e5627 e4413 true :=
  baseFull (.defeq_red e5627 e5646 e4413 true true true (h3805 s) (fun _ => h3896 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3898 (s : Reads G) : Core.DefEq G.1 G.2 e5624 e4413 true :=
  baseFull (.defeq_red e5624 e5627 e4413 true true true (h3768 s) (fun _ => h3897 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3899 (s : Reads G) : Core.DefEq G.1 G.2 e5620 e4413 true :=
  baseFull (.defeq_red e5620 e5624 e4413 true true true (h3765 s) (fun _ => h3898 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3900 (s : Reads G) : Core.DefEq G.1 G.2 e5618 e4413 true :=
  baseFull (.defeq_red e5618 e5620 e4413 true true true (h3756 s) (fun _ => h3899 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3901 (s : Reads G) : Core.DefEq G.1 G.2 e4413 e5618 true :=
  baseFull (.defeq_symm e4413 e5618 true true (h3900 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h3902 (s : Reads G) : Core.Check G.1 G.2 e5617 e4414 :=
  baseFull (.check_app e5614 e5613 e5619 e5618 e4414 e4413 e4414 (h3754 s) (.inl rfl) (h3755 s) (fun _ => h3901 s) (by exact plugCorrect [e5613] rfl e4414 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3904 (s : Reads G) : Core.Check G.1 G.2 e5616 e5612 :=
  baseFull (.check_lam e4413 e5615 e5617 e4414 e4414 e9 1 Level.zero (by decide) (by exact plugCorrect [e5613] rfl e5615 0 (by decide)) (h252 s) (.inl rfl) (h3902 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h3906 (s : Reads G) : Core.Check G.1 G.2 e465 e460 :=
  baseFull (.check_lam e9 e464 e5616 e5612 e459 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e464 0 (by decide)) (h221 s) (.inl rfl) (h3904 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e460
def declValue : Expr := e465
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "isTrue"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h3738 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h3906 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 17 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "true")
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 163 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "intro")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1109).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1109)) := by decide

end VLean.TermAdmission.StringRealDecidableIsTrue
