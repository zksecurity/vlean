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

namespace VLean.TermAdmission.StringRealDecidableIsFalse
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
private abbrev e5629 : Expr := (Expr.app e4605 e4413)
private abbrev e5630 : Expr := (Expr.lam e122 e5629)
private abbrev e5647 : Expr := (Expr.app e4650 e5630)
private abbrev e5631 : Expr := (Expr.app e4584 e5630)
private abbrev e5651 : Expr := (Expr.app e5630 e128)
private abbrev e5652 : Expr := (Expr.app e5630 e133)
private abbrev e5653 : Expr := (Expr.app e1592 e5630)
private abbrev e5654 : Expr := (Expr.app e5653 e7)
private abbrev e5655 : Expr := (Expr.app e5654 e5)
private abbrev e5656 : Expr := (Expr.app e5655 e8)
private abbrev e5657 : Expr := (Expr.lam e5652 e5656)
private abbrev e5658 : Expr := (Expr.lam e5651 e5657)
private abbrev e5659 : Expr := (Expr.lam e122 e5658)
private abbrev e8724 : Expr := (Expr.app e193 e4413)
private abbrev e8725 : Expr := (Expr.pi e8724 e4414)
private abbrev e8726 : Expr := (Expr.fvar 1 e8724)
private abbrev e121 : Expr := (Expr.app e117 e7)
private abbrev e1481 : Expr := (Expr.pi e194 e121)
private abbrev e1482 : Expr := (Expr.pi e9 e1481)
private abbrev e8731 : Expr := (Expr.app e309 e4413)
private abbrev e8732 : Expr := (Expr.pi e8731 e4414)
private abbrev e8727 : Expr := (Expr.app e4417 e128)
private abbrev e8733 : Expr := (Expr.app e4693 e4413)
private abbrev e8734 : Expr := (Expr.app e4699 e4413)
private abbrev e8735 : Expr := (Expr.app e4695 e4413)
private abbrev e8736 : Expr := (Expr.app e8735 e195)
private abbrev e8737 : Expr := (Expr.app e8736 e197)
private abbrev e8738 : Expr := (Expr.app e4704 e4413)
private abbrev e8739 : Expr := (Expr.app e8738 e195)
private abbrev e8740 : Expr := (Expr.app e8739 e197)
private abbrev e8741 : Expr := (Expr.app e4714 e4413)
private abbrev e8742 : Expr := (Expr.app e5631 e128)
private abbrev e5633 : Expr := (Expr.app e7 e4413)
private abbrev e8743 : Expr := (Expr.app e8742 e5633)
private abbrev e5635 : Expr := (Expr.app e5 e4413)
private abbrev e8744 : Expr := (Expr.app e8743 e5635)
private abbrev e8745 : Expr := (Expr.lam e4604 e8744)
private abbrev e8746 : Expr := (Expr.lam e4601 e8745)
private abbrev e8747 : Expr := (Expr.app e8746 e195)
private abbrev e5640 : Expr := (Expr.app e195 e4413)
private abbrev e8748 : Expr := (Expr.app e8742 e5640)
private abbrev e8749 : Expr := (Expr.app e8748 e5635)
private abbrev e8750 : Expr := (Expr.lam e4604 e8749)
private abbrev e8751 : Expr := (Expr.app e8750 e197)
private abbrev e5645 : Expr := (Expr.app e197 e4413)
private abbrev e8752 : Expr := (Expr.app e8748 e5645)
private abbrev e8753 : Expr := (Expr.app e5647 e128)
private abbrev e8754 : Expr := (Expr.app e8753 e5640)
private abbrev e8755 : Expr := (Expr.app e8754 e5645)
private abbrev e8756 : Expr := (Expr.app e5659 e128)
private abbrev e8757 : Expr := (Expr.app e5655 e128)
private abbrev e8758 : Expr := (Expr.lam e5652 e8757)
private abbrev e8759 : Expr := (Expr.lam e5651 e8758)
private abbrev e8760 : Expr := (Expr.app e8759 e5640)
private abbrev e5665 : Expr := (Expr.app e5653 e5640)
private abbrev e5666 : Expr := (Expr.app e5665 e5)
private abbrev e8761 : Expr := (Expr.app e5666 e128)
private abbrev e8762 : Expr := (Expr.lam e5652 e8761)
private abbrev e8763 : Expr := (Expr.app e8762 e5645)
private abbrev e5670 : Expr := (Expr.app e5665 e5645)
private abbrev e8764 : Expr := (Expr.app e5670 e128)
private abbrev e152 : Expr := (Expr.app e5 e128)
private abbrev e153 : Expr := (Expr.app e7 e133)
private abbrev e4739 : Expr := (Expr.lam e153 e7)
private abbrev e4740 : Expr := (Expr.lam e152 e4739)
private abbrev e4742 : Expr := (Expr.lam e4642 e4740)
private abbrev e8765 : Expr := (Expr.app e4742 e5630)
private abbrev e8766 : Expr := (Expr.app e8765 e5640)
private abbrev e8767 : Expr := (Expr.app e8766 e5645)
private abbrev e8768 : Expr := (Expr.lam e5652 e7)
private abbrev e8769 : Expr := (Expr.lam e5651 e8768)
private abbrev e8770 : Expr := (Expr.app e8769 e5640)
private abbrev e8771 : Expr := (Expr.lam e5652 e5640)
private abbrev e8772 : Expr := (Expr.app e8771 e5645)
private abbrev e8730 : Expr := (Expr.app e8727 e8726)
private abbrev e8728 : Expr := (Expr.app e8727 e5)
private abbrev e8729 : Expr := (Expr.lam e8724 e8728)
private abbrev e461 : Expr := (Expr.app e209 e7)
private abbrev e1483 : Expr := (Expr.app e461 e128)
private abbrev e1484 : Expr := (Expr.app e1483 e5)
private abbrev e1485 : Expr := (Expr.lam e194 e1484)
private abbrev e1486 : Expr := (Expr.lam e9 e1485)

structure Reads (G : Context) : Prop where
  c20 : G.1.constType 162 0 e116 0
  c22 : G.1.constType 159 0 e124 0
  c23 : G.1.constType 158 1 e143 0
  c24 : G.1.constType 16 0 e122 0
  c26 : G.1.constType 157 1 e151 0
  c28 : G.1.constType 155 0 e123 0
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
  plain28 : G.1.natOpClass 155 = 0
  elim28 : G.1.eliminator 155 = false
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

private theorem h727 (s : Reads G) : Core.Red G.1 G.2 e201 e200 :=
  baseFull (.red_delta 159 0 0 [] e200 e124 e200 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h781 (s : Reads G) : Core.Red G.1 G.2 e184 e4593 :=
  baseFull (.red_delta 158 1 0 [(Level.succ Level.zero)] e183 e143 e4593 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h782 (s : Reads G) : Core.Red G.1 G.2 e187 e4594 :=
  baseFull (.red_app e184 e4593 e186 (h781 s) ⟨by decide, by decide⟩)

private theorem h823 (s : Reads G) : Core.Red G.1 G.2 e4594 e4615 :=
  baseFull (.red_beta e4583 e4592 e186 e4615 (by exact plugCorrect [e186] rfl e4592 0 (by decide)) ⟨by decide, by decide⟩)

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

private theorem h3806 (s : Reads G) : Core.Red G.1 G.2 e5631 e5647 :=
  baseFull (.red_app e4584 e4650 e5630 (h898 s) ⟨by decide, by decide⟩)

private theorem h3830 (s : Reads G) : Core.Red G.1 G.2 e5647 e5659 :=
  baseFull (.red_beta e4642 e4649 e5630 e5659 (by exact plugCorrect [e5630] rfl e4649 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12277 (s : Reads G) : Core.Check G.1 G.2 e8724 e9 :=
  baseFull (.check_app e193 e4413 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12279 (s : Reads G) : Core.Check G.1 G.2 e8725 e0 :=
  baseFull (.check_pi e8724 e4414 e4414 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8726] rfl e4414 0 (by decide)) (h12277 s) (.inl rfl) (h254 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12280 (s : Reads G) : Core.Check G.1 G.2 e1482 e0 :=
  baseFull (.check_pi e9 e1481 e8725 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e1481 0 (by decide)) (h221 s) (.inl rfl) (h12279 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h12293 (s : Reads G) : Core.Check G.1 G.2 e8727 e8732 :=
  baseFull (.check_app e4417 e128 e4449 e122 e4448 e122 e8732 (h324 s) (.inl rfl) (h1037 s) (fun h => (h rfl).elim) (by exact plugCorrect [e128] rfl e4448 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12294 (s : Reads G) : Core.Check G.1 G.2 e8726 e8724 :=
  baseFull (.check_fvar 1 e8724 ⟨by decide, by decide⟩)

private theorem h12295 (s : Reads G) : Core.Red G.1 G.2 e8731 e8733 :=
  baseFull (.red_app e309 e4693 e4413 (h1048 s) ⟨by decide, by decide⟩)

private theorem h12296 (s : Reads G) : Core.Red G.1 G.2 e8733 e8734 :=
  baseFull (.red_app e4693 e4699 e4413 (h1061 s) ⟨by decide, by decide⟩)

private theorem h12301 (s : Reads G) : Core.Red G.1 G.2 e8734 e8737 :=
  baseFull (.red_beta e9 e4698 e4413 e8737 (by exact plugCorrect [e4413] rfl e4698 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12302 (s : Reads G) : Core.Red G.1 G.2 e8733 e8737 :=
  baseFull (.red_trans e8733 e8734 e8737 (h12296 s) (h12301 s) ⟨by decide, by decide⟩)

private theorem h12303 (s : Reads G) : Core.Red G.1 G.2 e8735 e8738 :=
  baseFull (.red_app e4695 e4704 e4413 (h1069 s) ⟨by decide, by decide⟩)

private theorem h12304 (s : Reads G) : Core.Red G.1 G.2 e8736 e8739 :=
  baseFull (.red_app e8735 e8738 e195 (h12303 s) ⟨by decide, by decide⟩)

private theorem h12305 (s : Reads G) : Core.Red G.1 G.2 e8737 e8740 :=
  baseFull (.red_app e8736 e8739 e197 (h12304 s) ⟨by decide, by decide⟩)

private theorem h12306 (s : Reads G) : Core.Red G.1 G.2 e8738 e8741 :=
  baseFull (.red_app e4704 e4714 e4413 (h1087 s) ⟨by decide, by decide⟩)

private theorem h12313 (s : Reads G) : Core.Red G.1 G.2 e8741 e8746 :=
  baseFull (.red_beta e9 e4713 e4413 e8746 (by exact plugCorrect [e4413] rfl e4713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12314 (s : Reads G) : Core.Red G.1 G.2 e8738 e8746 :=
  baseFull (.red_trans e8738 e8741 e8746 (h12306 s) (h12313 s) ⟨by decide, by decide⟩)

private theorem h12315 (s : Reads G) : Core.Red G.1 G.2 e8739 e8747 :=
  baseFull (.red_app e8738 e8746 e195 (h12314 s) ⟨by decide, by decide⟩)

private theorem h12320 (s : Reads G) : Core.Red G.1 G.2 e8747 e8750 :=
  baseFull (.red_beta e4601 e8745 e195 e8750 (by exact plugCorrect [e195] rfl e8745 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12321 (s : Reads G) : Core.Red G.1 G.2 e8739 e8750 :=
  baseFull (.red_trans e8739 e8747 e8750 (h12315 s) (h12320 s) ⟨by decide, by decide⟩)

private theorem h12322 (s : Reads G) : Core.Red G.1 G.2 e8740 e8751 :=
  baseFull (.red_app e8739 e8750 e197 (h12321 s) ⟨by decide, by decide⟩)

private theorem h12325 (s : Reads G) : Core.Red G.1 G.2 e8751 e8752 :=
  baseFull (.red_beta e4604 e8749 e197 e8752 (by exact plugCorrect [e197] rfl e8749 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12326 (s : Reads G) : Core.Red G.1 G.2 e8740 e8752 :=
  baseFull (.red_trans e8740 e8751 e8752 (h12322 s) (h12325 s) ⟨by decide, by decide⟩)

private theorem h12327 (s : Reads G) : Core.Red G.1 G.2 e8742 e8753 :=
  baseFull (.red_app e5631 e5647 e128 (h3806 s) ⟨by decide, by decide⟩)

private theorem h12328 (s : Reads G) : Core.Red G.1 G.2 e8748 e8754 :=
  baseFull (.red_app e8742 e8753 e5640 (h12327 s) ⟨by decide, by decide⟩)

private theorem h12329 (s : Reads G) : Core.Red G.1 G.2 e8752 e8755 :=
  baseFull (.red_app e8748 e8754 e5645 (h12328 s) ⟨by decide, by decide⟩)

private theorem h12330 (s : Reads G) : Core.Red G.1 G.2 e8753 e8756 :=
  baseFull (.red_app e5647 e5659 e128 (h3830 s) ⟨by decide, by decide⟩)

private theorem h12337 (s : Reads G) : Core.Red G.1 G.2 e8756 e8759 :=
  baseFull (.red_beta e122 e5658 e128 e8759 (by exact plugCorrect [e128] rfl e5658 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12338 (s : Reads G) : Core.Red G.1 G.2 e8753 e8759 :=
  baseFull (.red_trans e8753 e8756 e8759 (h12330 s) (h12337 s) ⟨by decide, by decide⟩)

private theorem h12339 (s : Reads G) : Core.Red G.1 G.2 e8754 e8760 :=
  baseFull (.red_app e8753 e8759 e5640 (h12338 s) ⟨by decide, by decide⟩)

private theorem h12343 (s : Reads G) : Core.Red G.1 G.2 e8760 e8762 :=
  baseFull (.red_beta e5651 e8758 e5640 e8762 (by exact plugCorrect [e5640] rfl e8758 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12344 (s : Reads G) : Core.Red G.1 G.2 e8754 e8762 :=
  baseFull (.red_trans e8754 e8760 e8762 (h12339 s) (h12343 s) ⟨by decide, by decide⟩)

private theorem h12345 (s : Reads G) : Core.Red G.1 G.2 e8755 e8763 :=
  baseFull (.red_app e8754 e8762 e5645 (h12344 s) ⟨by decide, by decide⟩)

private theorem h12348 (s : Reads G) : Core.Red G.1 G.2 e8763 e8764 :=
  baseFull (.red_beta e5652 e8761 e5645 e8764 (by exact plugCorrect [e5645] rfl e8761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12355 (s : Reads G) : Core.Red G.1 G.2 e8764 e8767 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e5630) (l := e5640) (r := e5645) (major := e128) (.inl rfl) rfl rfl rfl rfl

private theorem h12359 (s : Reads G) : Core.Red G.1 G.2 e8765 e8769 :=
  baseFull (.red_beta e4642 e4740 e5630 e8769 (by exact plugCorrect [e5630] rfl e4740 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12360 (s : Reads G) : Core.Red G.1 G.2 e8766 e8770 :=
  baseFull (.red_app e8765 e8769 e5640 (h12359 s) ⟨by decide, by decide⟩)

private theorem h12362 (s : Reads G) : Core.Red G.1 G.2 e8770 e8771 :=
  baseFull (.red_beta e5651 e8768 e5640 e8771 (by exact plugCorrect [e5640] rfl e8768 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12363 (s : Reads G) : Core.Red G.1 G.2 e8766 e8771 :=
  baseFull (.red_trans e8766 e8770 e8771 (h12360 s) (h12362 s) ⟨by decide, by decide⟩)

private theorem h12364 (s : Reads G) : Core.Red G.1 G.2 e8767 e8772 :=
  baseFull (.red_app e8766 e8771 e5645 (h12363 s) ⟨by decide, by decide⟩)

private theorem h12366 (s : Reads G) : Core.Red G.1 G.2 e8772 e5640 :=
  baseFull (.red_beta e5652 e5640 e5645 e5640 (by exact plugCorrect [e5645] rfl e5640 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12367 (s : Reads G) : Core.Red G.1 G.2 e5640 e8724 :=
  baseFull (.red_beta e9 e194 e4413 e8724 (by exact plugCorrect [e4413] rfl e194 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12368 (s : Reads G) : Core.Red G.1 G.2 e8772 e8724 :=
  baseFull (.red_trans e8772 e5640 e8724 (h12366 s) (h12367 s) ⟨by decide, by decide⟩)

private theorem h12369 (s : Reads G) : Core.Red G.1 G.2 e8767 e8724 :=
  baseFull (.red_trans e8767 e8772 e8724 (h12364 s) (h12368 s) ⟨by decide, by decide⟩)

private theorem h12370 (s : Reads G) : Core.Red G.1 G.2 e8764 e8724 :=
  baseFull (.red_trans e8764 e8767 e8724 (h12355 s) (h12369 s) ⟨by decide, by decide⟩)

private theorem h12371 (s : Reads G) : Core.Red G.1 G.2 e8763 e8724 :=
  baseFull (.red_trans e8763 e8764 e8724 (h12348 s) (h12370 s) ⟨by decide, by decide⟩)

private theorem h12372 (s : Reads G) : Core.Red G.1 G.2 e8755 e8724 :=
  baseFull (.red_trans e8755 e8763 e8724 (h12345 s) (h12371 s) ⟨by decide, by decide⟩)

private theorem h12375 (s : Reads G) : Core.DefEq G.1 G.2 e8755 e8724 true :=
  baseFull (.defeq_red e8755 e8724 e8724 true true false (h12372 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 155 [] [e4413]) s.elim28 s.plain28) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12376 (s : Reads G) : Core.DefEq G.1 G.2 e8752 e8724 true :=
  baseFull (.defeq_red e8752 e8755 e8724 true true true (h12329 s) (fun _ => h12375 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12377 (s : Reads G) : Core.DefEq G.1 G.2 e8740 e8724 true :=
  baseFull (.defeq_red e8740 e8752 e8724 true true true (h12326 s) (fun _ => h12376 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12378 (s : Reads G) : Core.DefEq G.1 G.2 e8737 e8724 true :=
  baseFull (.defeq_red e8737 e8740 e8724 true true true (h12305 s) (fun _ => h12377 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12379 (s : Reads G) : Core.DefEq G.1 G.2 e8733 e8724 true :=
  baseFull (.defeq_red e8733 e8737 e8724 true true true (h12302 s) (fun _ => h12378 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12380 (s : Reads G) : Core.DefEq G.1 G.2 e8731 e8724 true :=
  baseFull (.defeq_red e8731 e8733 e8724 true true true (h12295 s) (fun _ => h12379 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12381 (s : Reads G) : Core.DefEq G.1 G.2 e8724 e8731 true :=
  baseFull (.defeq_symm e8724 e8731 true true (h12380 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h12382 (s : Reads G) : Core.Check G.1 G.2 e8730 e4414 :=
  baseFull (.check_app e8727 e8726 e8732 e8731 e4414 e8724 e4414 (h12293 s) (.inl rfl) (h12294 s) (fun _ => h12381 s) (by exact plugCorrect [e8726] rfl e4414 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12384 (s : Reads G) : Core.Check G.1 G.2 e8729 e8725 :=
  baseFull (.check_lam e8724 e8728 e8730 e4414 e4414 e9 1 Level.zero (by decide) (by exact plugCorrect [e8726] rfl e8728 0 (by decide)) (h12277 s) (.inl rfl) (h12382 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h12388 (s : Reads G) : Core.Check G.1 G.2 e1486 e1482 :=
  baseFull (.check_lam e9 e1485 e8729 e8725 e1481 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e1485 0 (by decide)) (h221 s) (.inl rfl) (h12384 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1482
def declValue : Expr := e1486
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "isFalse"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h12280 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h12388 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 16 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Bool") "false")
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 163 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "intro")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1110).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1110)) := by decide

end VLean.TermAdmission.StringRealDecidableIsFalse
