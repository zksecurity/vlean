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

namespace VLean.TermAdmission.StringRealOrResolve_right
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
private abbrev e123 : Expr := (Expr.pi e9 e9)
private abbrev e466 : Expr := (Expr.pi e9 e123)
private abbrev e467 : Expr := (Expr.const 337 [])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e471 : Expr := (Expr.app e467 e8)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e472 : Expr := (Expr.app e471 e7)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e547 : Expr := (Expr.pi e127 e8)
private abbrev e548 : Expr := (Expr.pi e127 e127)
private abbrev e549 : Expr := (Expr.pi e548 e127)
private abbrev e550 : Expr := (Expr.pi e547 e549)
private abbrev e551 : Expr := (Expr.pi e472 e550)
private abbrev e552 : Expr := (Expr.pi e9 e551)
private abbrev e553 : Expr := (Expr.pi e9 e552)
private abbrev e554 : Expr := (Expr.pi e9 e553)
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e569 : Expr := (Expr.pi e5 e7)
private abbrev e570 : Expr := (Expr.pi e119 e569)
private abbrev e193 : Expr := (Expr.const 155 [])
private abbrev e586 : Expr := (Expr.app e193 e8)
private abbrev e587 : Expr := (Expr.pi e586 e8)
private abbrev e588 : Expr := (Expr.pi e7 e587)
private abbrev e589 : Expr := (Expr.pi e119 e588)
private abbrev e590 : Expr := (Expr.pi e9 e589)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e4413 : Expr := (Expr.fvar 0 e9)
private abbrev e5679 : Expr := (Expr.app e467 e4413)
private abbrev e5698 : Expr := (Expr.fvar 1 e9)
private abbrev e5699 : Expr := (Expr.app e5679 e5698)
private abbrev e6004 : Expr := (Expr.app e193 e5698)
private abbrev e6005 : Expr := (Expr.pi e6004 e4413)
private abbrev e6007 : Expr := (Expr.fvar 2 e6004)
private abbrev e6006 : Expr := (Expr.pi e5699 e6005)
private abbrev e5713 : Expr := (Expr.fvar 2 e5699)
private abbrev e5680 : Expr := (Expr.app e5679 e5)
private abbrev e573 : Expr := (Expr.app e193 e7)
private abbrev e6001 : Expr := (Expr.pi e573 e4413)
private abbrev e6002 : Expr := (Expr.pi e5680 e6001)
private abbrev e6003 : Expr := (Expr.pi e9 e6002)
private abbrev e468 : Expr := (Expr.app e467 e7)
private abbrev e469 : Expr := (Expr.app e468 e5)
private abbrev e574 : Expr := (Expr.pi e573 e127)
private abbrev e575 : Expr := (Expr.pi e469 e574)
private abbrev e576 : Expr := (Expr.pi e9 e575)
private abbrev e577 : Expr := (Expr.pi e9 e576)
private abbrev e578 : Expr := (Expr.const 1119 [])
private abbrev e5682 : Expr := (Expr.app e5679 e7)
private abbrev e5894 : Expr := (Expr.pi e4413 e8)
private abbrev e5895 : Expr := (Expr.pi e5894 e549)
private abbrev e5896 : Expr := (Expr.pi e5682 e5895)
private abbrev e5897 : Expr := (Expr.pi e9 e5896)
private abbrev e5898 : Expr := (Expr.pi e9 e5897)
private abbrev e6008 : Expr := (Expr.app e578 e4413)
private abbrev e5899 : Expr := (Expr.pi e5698 e127)
private abbrev e5900 : Expr := (Expr.pi e5899 e127)
private abbrev e5901 : Expr := (Expr.pi e5894 e5900)
private abbrev e5902 : Expr := (Expr.pi e5699 e5901)
private abbrev e5903 : Expr := (Expr.pi e9 e5902)
private abbrev e6022 : Expr := (Expr.app e6008 e5698)
private abbrev e6042 : Expr := (Expr.pi e4413 e4413)
private abbrev e6043 : Expr := (Expr.pi e5698 e4413)
private abbrev e6044 : Expr := (Expr.pi e6043 e4413)
private abbrev e6045 : Expr := (Expr.pi e6042 e6044)
private abbrev e6046 : Expr := (Expr.pi e5699 e6045)
private abbrev e6023 : Expr := (Expr.app e6022 e4413)
private abbrev e6034 : Expr := (Expr.app e6023 e5713)
private abbrev e6047 : Expr := (Expr.pi e9 e569)
private abbrev e583 : Expr := (Expr.const 1116 [Level.zero])
private abbrev e6012 : Expr := (Expr.app e583 e4413)
private abbrev e6035 : Expr := (Expr.app e6034 e6012)
private abbrev e6051 : Expr := (Expr.pi e9 e588)
private abbrev e6052 : Expr := (Expr.pi e9 e6051)
private abbrev e591 : Expr := (Expr.const 978 [Level.zero])
private abbrev e6053 : Expr := (Expr.pi e6004 e8)
private abbrev e6054 : Expr := (Expr.pi e5698 e6053)
private abbrev e6055 : Expr := (Expr.pi e9 e6054)
private abbrev e6026 : Expr := (Expr.app e591 e5698)
private abbrev e6056 : Expr := (Expr.pi e5698 e6005)
private abbrev e6027 : Expr := (Expr.app e6026 e4413)
private abbrev e6048 : Expr := (Expr.fvar 4 e5698)
private abbrev e6049 : Expr := (Expr.app e6027 e6048)
private abbrev e6038 : Expr := (Expr.fvar 3 e6004)
private abbrev e6050 : Expr := (Expr.app e6049 e6038)
private abbrev e6028 : Expr := (Expr.app e6027 e5)
private abbrev e6039 : Expr := (Expr.app e6028 e6038)
private abbrev e6040 : Expr := (Expr.lam e5698 e6039)
private abbrev e6041 : Expr := (Expr.app e6035 e6040)
private abbrev e6029 : Expr := (Expr.app e6028 e7)
private abbrev e6030 : Expr := (Expr.lam e5698 e6029)
private abbrev e6036 : Expr := (Expr.app e6035 e6030)
private abbrev e6037 : Expr := (Expr.lam e6004 e6036)
private abbrev e6024 : Expr := (Expr.app e6023 e7)
private abbrev e6025 : Expr := (Expr.app e6024 e6012)
private abbrev e6031 : Expr := (Expr.app e6025 e6030)
private abbrev e6032 : Expr := (Expr.lam e6004 e6031)
private abbrev e6033 : Expr := (Expr.lam e5699 e6032)
private abbrev e6009 : Expr := (Expr.app e6008 e8)
private abbrev e6010 : Expr := (Expr.app e6009 e4413)
private abbrev e6011 : Expr := (Expr.app e6010 e7)
private abbrev e6013 : Expr := (Expr.app e6011 e6012)
private abbrev e592 : Expr := (Expr.app e591 e127)
private abbrev e6014 : Expr := (Expr.app e592 e4413)
private abbrev e6015 : Expr := (Expr.app e6014 e5)
private abbrev e6016 : Expr := (Expr.app e6015 e7)
private abbrev e6017 : Expr := (Expr.lam e8 e6016)
private abbrev e6018 : Expr := (Expr.app e6013 e6017)
private abbrev e6019 : Expr := (Expr.lam e573 e6018)
private abbrev e6020 : Expr := (Expr.lam e5680 e6019)
private abbrev e6021 : Expr := (Expr.lam e9 e6020)
private abbrev e579 : Expr := (Expr.app e578 e127)
private abbrev e580 : Expr := (Expr.app e579 e8)
private abbrev e581 : Expr := (Expr.app e580 e127)
private abbrev e582 : Expr := (Expr.app e581 e7)
private abbrev e584 : Expr := (Expr.app e583 e127)
private abbrev e585 : Expr := (Expr.app e582 e584)
private abbrev e132 : Expr := (Expr.bvar 4)
private abbrev e593 : Expr := (Expr.app e592 e132)
private abbrev e594 : Expr := (Expr.app e593 e5)
private abbrev e595 : Expr := (Expr.app e594 e7)
private abbrev e596 : Expr := (Expr.lam e8 e595)
private abbrev e597 : Expr := (Expr.app e585 e596)
private abbrev e598 : Expr := (Expr.lam e573 e597)
private abbrev e599 : Expr := (Expr.lam e469 e598)
private abbrev e600 : Expr := (Expr.lam e9 e599)
private abbrev e601 : Expr := (Expr.lam e9 e600)

structure Reads (G : Context) : Prop where
  c28 : G.1.constType 155 0 e123 0
  c39 : G.1.constType 337 0 e466 0
  c44 : G.1.constType 1119 0 e554 0
  c45 : G.1.constType 1116 1 e570 0
  c47 : G.1.constType 978 1 e590 0

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h252 (s : Reads G) : Core.Check G.1 G.2 e4413 e9 :=
  baseFull (.check_fvar 0 e9 ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Check G.1 G.2 e193 e123 :=
  baseFull (.check_const 155 0 0 [] e123 e123 rfl s.c28 (by lv) ⟨by decide, by decide⟩)

private theorem h3971 (s : Reads G) : Core.Check G.1 G.2 e467 e466 :=
  baseFull (.check_const 337 0 0 [] e466 e466 rfl s.c39 (by lv) ⟨by decide, by decide⟩)

private theorem h3973 (s : Reads G) : Core.Check G.1 G.2 e5679 e123 :=
  baseFull (.check_app e467 e4413 e466 e9 e123 e9 e123 (h3971 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e123 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h3974 (s : Reads G) : Core.Check G.1 G.2 e5698 e9 :=
  baseFull (.check_fvar 1 e9 ⟨by decide, by decide⟩)

private theorem h3976 (s : Reads G) : Core.Check G.1 G.2 e5699 e9 :=
  baseFull (.check_app e5679 e5698 e123 e9 e9 e9 e9 (h3973 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4797 (s : Reads G) : Core.Check G.1 G.2 e6004 e9 :=
  baseFull (.check_app e193 e5698 e123 e9 e9 e9 e9 (h1028 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4799 (s : Reads G) : Core.Check G.1 G.2 e6005 e9 :=
  baseFull (.check_pi e6004 e4413 e4413 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e6007] rfl e4413 0 (by decide)) (h4797 s) (.inl rfl) (h252 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4800 (s : Reads G) : Core.Check G.1 G.2 e6006 e9 :=
  baseFull (.check_pi e5699 e6005 e6005 e9 e9 2 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e5713] rfl e6005 0 (by decide)) (h3976 s) (.inl rfl) (h4799 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4801 (s : Reads G) : Core.Check G.1 G.2 e6003 e9 :=
  baseFull (.check_pi e9 e6002 e6006 e0 e9 1 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e5698] rfl e6002 0 (by decide)) (h221 s) (.inl rfl) (h4800 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4802 (s : Reads G) : Core.Check G.1 G.2 e577 e9 :=
  baseFull (.check_pi e9 e576 e6003 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4413] rfl e576 0 (by decide)) (h221 s) (.inl rfl) (h4801 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4856 (s : Reads G) : Core.Check G.1 G.2 e578 e554 :=
  baseFull (.check_const 1119 0 0 [] e554 e554 rfl s.c44 (by lv) ⟨by decide, by decide⟩)

private theorem h4857 (s : Reads G) : Core.Check G.1 G.2 e6008 e5898 :=
  baseFull (.check_app e578 e4413 e554 e9 e553 e9 e5898 (h4856 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4858 (s : Reads G) : Core.Check G.1 G.2 e6022 e5903 :=
  baseFull (.check_app e6008 e5698 e5898 e9 e5897 e9 e5903 (h4857 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e5897 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4867 (s : Reads G) : Core.Check G.1 G.2 e6023 e6046 :=
  baseFull (.check_app e6022 e4413 e5903 e9 e5902 e9 e6046 (h4858 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e5902 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4868 (s : Reads G) : Core.Check G.1 G.2 e5713 e5699 :=
  baseFull (.check_fvar 2 e5699 ⟨by decide, by decide⟩)

private theorem h4870 (s : Reads G) : Core.Check G.1 G.2 e6034 e6045 :=
  baseFull (.check_app e6023 e5713 e6046 e5699 e6045 e5699 e6045 (h4867 s) (.inl rfl) (h4868 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5713] rfl e6045 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4873 (s : Reads G) : Core.Check G.1 G.2 e583 e6047 :=
  baseFull (.check_const 1116 1 0 [Level.zero] e570 e6047 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h4875 (s : Reads G) : Core.Check G.1 G.2 e6012 e6042 :=
  baseFull (.check_app e583 e4413 e6047 e9 e569 e9 e6042 (h4873 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e569 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4877 (s : Reads G) : Core.Check G.1 G.2 e6035 e6044 :=
  baseFull (.check_app e6034 e6012 e6045 e6042 e6044 e6042 e6044 (h4870 s) (.inl rfl) (h4875 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6012] rfl e6044 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4887 (s : Reads G) : Core.Check G.1 G.2 e591 e6052 :=
  baseFull (.check_const 978 1 0 [Level.zero] e590 e6052 rfl s.c47 (by lv) ⟨by decide, by decide⟩)

private theorem h4893 (s : Reads G) : Core.Check G.1 G.2 e6026 e6055 :=
  baseFull (.check_app e591 e5698 e6052 e9 e6051 e9 e6055 (h4887 s) (.inl rfl) (h3974 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5698] rfl e6051 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4898 (s : Reads G) : Core.Check G.1 G.2 e6027 e6056 :=
  baseFull (.check_app e6026 e4413 e6055 e9 e6054 e9 e6056 (h4893 s) (.inl rfl) (h252 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4413] rfl e6054 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4899 (s : Reads G) : Core.Check G.1 G.2 e6048 e5698 :=
  baseFull (.check_fvar 4 e5698 ⟨by decide, by decide⟩)

private theorem h4901 (s : Reads G) : Core.Check G.1 G.2 e6049 e6005 :=
  baseFull (.check_app e6027 e6048 e6056 e5698 e6005 e5698 e6005 (h4898 s) (.inl rfl) (h4899 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6048] rfl e6005 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4902 (s : Reads G) : Core.Check G.1 G.2 e6038 e6004 :=
  baseFull (.check_fvar 3 e6004 ⟨by decide, by decide⟩)

private theorem h4904 (s : Reads G) : Core.Check G.1 G.2 e6050 e4413 :=
  baseFull (.check_app e6049 e6038 e6005 e6004 e4413 e6004 e4413 (h4901 s) (.inl rfl) (h4902 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6038] rfl e4413 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4906 (s : Reads G) : Core.Check G.1 G.2 e6040 e6043 :=
  baseFull (.check_lam e5698 e6039 e6050 e4413 e4413 e9 4 Level.zero (by decide) (by exact plugCorrect [e6048] rfl e6039 0 (by decide)) (h3974 s) (.inl rfl) (h4904 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4908 (s : Reads G) : Core.Check G.1 G.2 e6041 e4413 :=
  baseFull (.check_app e6035 e6040 e6044 e6043 e4413 e6043 e4413 (h4877 s) (.inl rfl) (h4906 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6040] rfl e4413 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4910 (s : Reads G) : Core.Check G.1 G.2 e6037 e6005 :=
  baseFull (.check_lam e6004 e6036 e6041 e4413 e4413 e9 3 Level.zero (by decide) (by exact plugCorrect [e6038] rfl e6036 0 (by decide)) (h4797 s) (.inl rfl) (h4908 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4912 (s : Reads G) : Core.Check G.1 G.2 e6033 e6006 :=
  baseFull (.check_lam e5699 e6032 e6037 e6005 e6005 e9 2 Level.zero (by decide) (by exact plugCorrect [e5713] rfl e6032 0 (by decide)) (h3976 s) (.inl rfl) (h4910 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4917 (s : Reads G) : Core.Check G.1 G.2 e6021 e6003 :=
  baseFull (.check_lam e9 e6020 e6033 e6006 e6002 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5698] rfl e6020 0 (by decide)) (h221 s) (.inl rfl) (h4912 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4922 (s : Reads G) : Core.Check G.1 G.2 e601 e577 :=
  baseFull (.check_lam e9 e600 e6021 e6003 e576 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4413] rfl e600 0 (by decide)) (h221 s) (.inl rfl) (h4917 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e577
def declValue : Expr := e601
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "resolve_right"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h4802 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h4922 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 337 => (ConLeche.Name.str .anonymous "Or")
  | 1119 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Or") "elim")
  | 978 => (ConLeche.Name.str .anonymous "absurd")
  | 1116 => (ConLeche.Name.str .anonymous "id")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1120).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1120)) := by decide

end VLean.TermAdmission.StringRealOrResolve_right
