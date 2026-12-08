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

namespace VLean.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_5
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
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e621 : Expr := (Expr.pi e1 e119)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e612 : Expr := (Expr.const 1 [])
private abbrev e622 : Expr := (Expr.app e7 e612)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e32 : Expr := (Expr.const 2 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e76 : Expr := (Expr.app e32 e5)
private abbrev e615 : Expr := (Expr.app e127 e76)
private abbrev e616 : Expr := (Expr.pi e1 e615)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e147 : Expr := (Expr.app e127 e8)
private abbrev e617 : Expr := (Expr.pi e616 e147)
private abbrev e623 : Expr := (Expr.pi e622 e617)
private abbrev e624 : Expr := (Expr.pi e1 e623)
private abbrev e625 : Expr := (Expr.pi e621 e624)
private abbrev e611 : Expr := (Expr.const 22 [])
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e4522 : Expr := (Expr.fvar 1 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e4352 : Expr := (Expr.fvar 0 e1)
private abbrev e6085 : Expr := (Expr.fvar 0 e28)
private abbrev e6086 : Expr := (Expr.app e6085 e612)
private abbrev e6087 : Expr := (Expr.pi e611 e6086)
private abbrev e6097 : Expr := (Expr.fvar 1 e611)
private abbrev e6099 : Expr := (Expr.app e32 e4522)
private abbrev e6100 : Expr := (Expr.app e6085 e6099)
private abbrev e6088 : Expr := (Expr.app e6085 e76)
private abbrev e6089 : Expr := (Expr.pi e1 e6088)
private abbrev e6094 : Expr := (Expr.app e6085 e4522)
private abbrev e6095 : Expr := (Expr.pi e6089 e6094)
private abbrev e6101 : Expr := (Expr.fvar 2 e6089)
private abbrev e6096 : Expr := (Expr.pi e6087 e6095)
private abbrev e6098 : Expr := (Expr.fvar 2 e6087)
private abbrev e6090 : Expr := (Expr.app e6085 e8)
private abbrev e6091 : Expr := (Expr.pi e6089 e6090)
private abbrev e6092 : Expr := (Expr.pi e6087 e6091)
private abbrev e6093 : Expr := (Expr.pi e1 e6092)
private abbrev e613 : Expr := (Expr.app e8 e612)
private abbrev e614 : Expr := (Expr.pi e611 e613)
private abbrev e618 : Expr := (Expr.pi e614 e617)
private abbrev e619 : Expr := (Expr.pi e1 e618)
private abbrev e620 : Expr := (Expr.pi e28 e619)
private abbrev e6124 : Expr := (Expr.pi e28 e624)
private abbrev e645 : Expr := (Expr.const 11 [Level.zero])
private abbrev e6102 : Expr := (Expr.app e6085 e5)
private abbrev e6103 : Expr := (Expr.lam e1 e6102)
private abbrev e6125 : Expr := (Expr.app e6103 e612)
private abbrev e6126 : Expr := (Expr.app e6103 e76)
private abbrev e6127 : Expr := (Expr.pi e1 e6126)
private abbrev e6128 : Expr := (Expr.app e6103 e8)
private abbrev e6129 : Expr := (Expr.pi e6127 e6128)
private abbrev e6130 : Expr := (Expr.pi e6125 e6129)
private abbrev e6131 : Expr := (Expr.pi e1 e6130)
private abbrev e6104 : Expr := (Expr.app e645 e6103)
private abbrev e6132 : Expr := (Expr.app e6103 e4522)
private abbrev e6133 : Expr := (Expr.pi e6127 e6132)
private abbrev e6134 : Expr := (Expr.pi e6125 e6133)
private abbrev e6111 : Expr := (Expr.app e6104 e4522)
private abbrev e649 : Expr := (Expr.const 23 [])
private abbrev e6116 : Expr := (Expr.app e6098 e649)
private abbrev e6117 : Expr := (Expr.app e6111 e6116)
private abbrev e6120 : Expr := (Expr.fvar 3 e6089)
private abbrev e6135 : Expr := (Expr.fvar 4 e1)
private abbrev e6137 : Expr := (Expr.app e32 e6135)
private abbrev e6138 : Expr := (Expr.app e6085 e6137)
private abbrev e6136 : Expr := (Expr.app e6120 e6135)
private abbrev e6121 : Expr := (Expr.app e6120 e5)
private abbrev e6122 : Expr := (Expr.lam e1 e6121)
private abbrev e6139 : Expr := (Expr.app e6103 e6099)
private abbrev e6123 : Expr := (Expr.app e6117 e6122)
private abbrev e6140 : Expr := (Expr.pi e6089 e6132)
private abbrev e521 : Expr := (Expr.app e7 e5)
private abbrev e652 : Expr := (Expr.lam e1 e521)
private abbrev e6118 : Expr := (Expr.app e6117 e652)
private abbrev e6119 : Expr := (Expr.lam e6089 e6118)
private abbrev e6141 : Expr := (Expr.pi e6087 e6140)
private abbrev e650 : Expr := (Expr.app e7 e649)
private abbrev e6112 : Expr := (Expr.app e6111 e650)
private abbrev e6113 : Expr := (Expr.app e6112 e652)
private abbrev e6114 : Expr := (Expr.lam e6089 e6113)
private abbrev e6115 : Expr := (Expr.lam e6087 e6114)
private abbrev e6142 : Expr := (Expr.pi e6089 e6128)
private abbrev e6143 : Expr := (Expr.pi e6087 e6142)
private abbrev e6144 : Expr := (Expr.pi e1 e6143)
private abbrev e6105 : Expr := (Expr.app e6104 e8)
private abbrev e6106 : Expr := (Expr.app e6105 e650)
private abbrev e6107 : Expr := (Expr.app e6106 e652)
private abbrev e6108 : Expr := (Expr.lam e6089 e6107)
private abbrev e6109 : Expr := (Expr.lam e6087 e6108)
private abbrev e6110 : Expr := (Expr.lam e1 e6109)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e281 : Expr := (Expr.app e132 e5)
private abbrev e646 : Expr := (Expr.lam e1 e281)
private abbrev e6145 : Expr := (Expr.app e646 e8)
private abbrev e6146 : Expr := (Expr.pi e616 e6145)
private abbrev e6147 : Expr := (Expr.pi e614 e6146)
private abbrev e6148 : Expr := (Expr.pi e1 e6147)
private abbrev e6149 : Expr := (Expr.pi e28 e6148)
private abbrev e647 : Expr := (Expr.app e645 e646)
private abbrev e648 : Expr := (Expr.app e647 e8)
private abbrev e651 : Expr := (Expr.app e648 e650)
private abbrev e653 : Expr := (Expr.app e651 e652)
private abbrev e654 : Expr := (Expr.lam e616 e653)
private abbrev e655 : Expr := (Expr.lam e614 e654)
private abbrev e656 : Expr := (Expr.lam e1 e655)
private abbrev e657 : Expr := (Expr.lam e28 e656)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c8 : G.1.constType 2 0 e31 0
  c50 : G.1.constType 22 0 e0 0
  c51 : G.1.constType 1 0 e1 0
  c52 : G.1.constType 11 1 e625 0
  c54 : G.1.constType 23 0 e611 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h70 (s : Reads G) : Core.Check G.1 G.2 e32 e31 :=
  baseFull (.check_const 2 0 0 [] e31 e31 rfl s.c8 (by lv) ⟨by decide, by decide⟩)

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h659 (s : Reads G) : Core.Check G.1 G.2 e4522 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h5031 (s : Reads G) : Core.Check G.1 G.2 e28 e0 :=
  baseFull (.check_pi e1 e9 e9 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4352] rfl e9 0 (by decide)) (h1 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5055 (s : Reads G) : Core.Check G.1 G.2 e611 e0 :=
  baseFull (.check_const 22 0 0 [] e0 e0 rfl s.c50 (by lv) ⟨by decide, by decide⟩)

private theorem h5057 (s : Reads G) : Core.Check G.1 G.2 e6085 e28 :=
  baseFull (.check_fvar 0 e28 ⟨by decide, by decide⟩)

private theorem h5059 (s : Reads G) : Core.Check G.1 G.2 e612 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c51 (by lv) ⟨by decide, by decide⟩)

private theorem h5061 (s : Reads G) : Core.Check G.1 G.2 e6086 e9 :=
  baseFull (.check_app e6085 e612 e28 e1 e9 e1 e9 (h5057 s) (.inl rfl) (h5059 s) (fun h => (h rfl).elim) (by exact plugCorrect [e612] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5062 (s : Reads G) : Core.Check G.1 G.2 e6087 e9 :=
  baseFull (.check_pi e611 e6086 e6086 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6097] rfl e6086 0 (by decide)) (h5055 s) (.inl rfl) (h5061 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5069 (s : Reads G) : Core.Check G.1 G.2 e6099 e1 :=
  baseFull (.check_app e32 e4522 e31 e1 e1 e1 e1 (h70 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5071 (s : Reads G) : Core.Check G.1 G.2 e6100 e9 :=
  baseFull (.check_app e6085 e6099 e28 e1 e9 e1 e9 (h5057 s) (.inl rfl) (h5069 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6099] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5072 (s : Reads G) : Core.Check G.1 G.2 e6089 e9 :=
  baseFull (.check_pi e1 e6088 e6100 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6088 0 (by decide)) (h1 s) (.inl rfl) (h5071 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5074 (s : Reads G) : Core.Check G.1 G.2 e6094 e9 :=
  baseFull (.check_app e6085 e4522 e28 e1 e9 e1 e9 (h5057 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5075 (s : Reads G) : Core.Check G.1 G.2 e6095 e9 :=
  baseFull (.check_pi e6089 e6094 e6094 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6101] rfl e6094 0 (by decide)) (h5072 s) (.inl rfl) (h5074 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5076 (s : Reads G) : Core.Check G.1 G.2 e6096 e9 :=
  baseFull (.check_pi e6087 e6095 e6095 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6098] rfl e6095 0 (by decide)) (h5062 s) (.inl rfl) (h5075 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5077 (s : Reads G) : Core.Check G.1 G.2 e6093 e9 :=
  baseFull (.check_pi e1 e6092 e6096 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4522] rfl e6092 0 (by decide)) (h1 s) (.inl rfl) (h5076 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5078 (s : Reads G) : Core.Check G.1 G.2 e620 e9 :=
  baseFull (.check_pi e28 e619 e6093 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e6085] rfl e619 0 (by decide)) (h5031 s) (.inl rfl) (h5077 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5123 (s : Reads G) : Core.Check G.1 G.2 e645 e6124 :=
  baseFull (.check_const 11 1 0 [Level.zero] e625 e6124 rfl s.c52 (by lv) ⟨by decide, by decide⟩)

private theorem h5126 (s : Reads G) : Core.Check G.1 G.2 e6103 e28 :=
  baseFull (.check_lam e1 e6102 e6094 e9 e9 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6102 0 (by decide)) (h1 s) (.inl rfl) (h5074 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5142 (s : Reads G) : Core.Check G.1 G.2 e6104 e6131 :=
  baseFull (.check_app e645 e6103 e6124 e28 e624 e28 e6131 (h5123 s) (.inl rfl) (h5126 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6103] rfl e624 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5149 (s : Reads G) : Core.Check G.1 G.2 e6111 e6134 :=
  baseFull (.check_app e6104 e4522 e6131 e1 e6130 e1 e6134 (h5142 s) (.inl rfl) (h659 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4522] rfl e6130 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5150 (s : Reads G) : Core.Check G.1 G.2 e6098 e6087 :=
  baseFull (.check_fvar 2 e6087 ⟨by decide, by decide⟩)

private theorem h5152 (s : Reads G) : Core.Check G.1 G.2 e649 e611 :=
  baseFull (.check_const 23 0 0 [] e611 e611 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h5154 (s : Reads G) : Core.Check G.1 G.2 e6116 e6086 :=
  baseFull (.check_app e6098 e649 e6087 e611 e6086 e611 e6086 (h5150 s) (.inl rfl) (h5152 s) (fun h => (h rfl).elim) (by exact plugCorrect [e649] rfl e6086 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5159 (s : Reads G) : Core.Red G.1 G.2 e6125 e6086 :=
  baseFull (.red_beta e1 e6102 e612 e6086 (by exact plugCorrect [e612] rfl e6102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5163 (s : Reads G) : Core.DefEq G.1 G.2 e6125 e6086 true :=
  baseFull (.defeq_red e6125 e6086 e6086 true true false (h5159 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6085 [e612] (Spine.spine_app _ e612 _ [] (Spine.spine_head e6085 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5164 (s : Reads G) : Core.DefEq G.1 G.2 e6086 e6125 true :=
  baseFull (.defeq_symm e6086 e6125 true true (h5163 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5166 (s : Reads G) : Core.Check G.1 G.2 e6117 e6133 :=
  baseFull (.check_app e6111 e6116 e6134 e6125 e6133 e6086 e6133 (h5149 s) (.inl rfl) (h5154 s) (fun _ => h5164 s) (by exact plugCorrect [e6116] rfl e6133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5171 (s : Reads G) : Core.Check G.1 G.2 e6120 e6089 :=
  baseFull (.check_fvar 3 e6089 ⟨by decide, by decide⟩)

private theorem h5172 (s : Reads G) : Core.Check G.1 G.2 e6135 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h5177 (s : Reads G) : Core.Check G.1 G.2 e6136 e6138 :=
  baseFull (.check_app e6120 e6135 e6089 e1 e6088 e1 e6138 (h5171 s) (.inl rfl) (h5172 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6135] rfl e6088 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5183 (s : Reads G) : Core.Check G.1 G.2 e6122 e6089 :=
  baseFull (.check_lam e1 e6121 e6136 e6138 e6088 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6135] rfl e6121 0 (by decide)) (h1 s) (.inl rfl) (h5177 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5190 (s : Reads G) : Core.Red G.1 G.2 e6139 e6100 :=
  baseFull (.red_beta e1 e6102 e6099 e6100 (by exact plugCorrect [e6099] rfl e6102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5193 (s : Reads G) : Core.DefEq G.1 G.2 e6139 e6100 true :=
  baseFull (.defeq_red e6139 e6100 e6100 true true false (h5190 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6085 [e6099] (Spine.spine_app _ e6099 _ [] (Spine.spine_head e6085 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5194 (s : Reads G) : Core.DefEq G.1 G.2 e6100 e6139 true :=
  baseFull (.defeq_symm e6100 e6139 true true (h5193 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5195 (s : Reads G) : Core.DefEq G.1 G.2 e6089 e6127 true :=
  baseFull (.defeq_pi e1 e1 e6088 e6126 e6100 e6139 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e6088 0 (by decide)) (by exact plugCorrect [e4522] rfl e6126 0 (by decide)) (fun _ => h5194 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5197 (s : Reads G) : Core.Check G.1 G.2 e6123 e6132 :=
  baseFull (.check_app e6117 e6122 e6133 e6127 e6132 e6089 e6132 (h5166 s) (.inl rfl) (h5183 s) (fun _ => h5195 s) (by exact plugCorrect [e6122] rfl e6132 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5199 (s : Reads G) : Core.Check G.1 G.2 e6119 e6140 :=
  baseFull (.check_lam e6089 e6118 e6123 e6132 e6132 e9 3 Level.zero (by decide) (by exact plugCorrect [e6120] rfl e6118 0 (by decide)) (h5072 s) (.inl rfl) (h5197 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5201 (s : Reads G) : Core.Check G.1 G.2 e6115 e6141 :=
  baseFull (.check_lam e6087 e6114 e6119 e6140 e6140 e9 2 Level.zero (by decide) (by exact plugCorrect [e6098] rfl e6114 0 (by decide)) (h5062 s) (.inl rfl) (h5199 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5208 (s : Reads G) : Core.Check G.1 G.2 e6110 e6144 :=
  baseFull (.check_lam e1 e6109 e6115 e6141 e6143 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4522] rfl e6109 0 (by decide)) (h1 s) (.inl rfl) (h5201 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5230 (s : Reads G) : Core.Check G.1 G.2 e657 e6149 :=
  baseFull (.check_lam e28 e656 e6110 e6144 e6148 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6085] rfl e656 0 (by decide)) (h5031 s) (.inl rfl) (h5208 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5239 (s : Reads G) : Core.Red G.1 G.2 e6132 e6094 :=
  baseFull (.red_beta e1 e6102 e4522 e6094 (by exact plugCorrect [e4522] rfl e6102 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5242 (s : Reads G) : Core.DefEq G.1 G.2 e6132 e6094 true :=
  baseFull (.defeq_red e6132 e6094 e6094 true true false (h5239 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e6085 [e4522] (Spine.spine_app _ e4522 _ [] (Spine.spine_head e6085 (fun _ _ h => nomatch h))) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h5243 (s : Reads G) : Core.DefEq G.1 G.2 e6140 e6095 true :=
  baseFull (.defeq_pi e6089 e6089 e6132 e6094 e6132 e6094 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6101] rfl e6132 0 (by decide)) (by exact plugCorrect [e6101] rfl e6094 0 (by decide)) (fun _ => h5242 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5244 (s : Reads G) : Core.DefEq G.1 G.2 e6141 e6096 true :=
  baseFull (.defeq_pi e6087 e6087 e6140 e6095 e6140 e6095 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6098] rfl e6140 0 (by decide)) (by exact plugCorrect [e6098] rfl e6095 0 (by decide)) (fun _ => h5243 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5245 (s : Reads G) : Core.DefEq G.1 G.2 e6144 e6093 true :=
  baseFull (.defeq_pi e1 e1 e6143 e6092 e6141 e6096 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4522] rfl e6143 0 (by decide)) (by exact plugCorrect [e4522] rfl e6092 0 (by decide)) (fun _ => h5244 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h5246 (s : Reads G) : Core.DefEq G.1 G.2 e6149 e620 true :=
  baseFull (.defeq_pi e28 e28 e6148 e619 e6144 e6093 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6085] rfl e6148 0 (by decide)) (by exact plugCorrect [e6085] rfl e619 0 (by decide)) (fun _ => h5245 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e620
def declValue : Expr := e657
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.num (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "_private") "Init") "Prelude") 0) "Nat") "lt_or_ge") "match_1_5"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h5078 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h5230 s,.inr (relax (h5246 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 22 => (ConLeche.Name.str .anonymous "Unit")
  | 23 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Unit") "unit")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1124).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1124)) := by decide

end VLean.TermAdmission.StringReal_privateInitPrelude0NatLt_or_geMatch_1_5
