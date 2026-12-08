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

namespace VLean.TermAdmission.StringRealGEGe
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
private abbrev e3 : Expr := (Expr.pi e2 e2)
private abbrev e0 : Expr := (Expr.sort (Level.succ Level.zero))
private abbrev e6057 : Expr := (Expr.sort (Level.succ (Level.succ (Level.param 0))))
private abbrev e6058 : Expr := (Expr.fvar 0 e2)
private abbrev e6059 : Expr := (Expr.app e79 e6058)
private abbrev e6065 : Expr := (Expr.sort (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)))
private abbrev e6060 : Expr := (Expr.pi e6058 e9)
private abbrev e6064 : Expr := (Expr.fvar 1 e6058)
private abbrev e6061 : Expr := (Expr.pi e6058 e6060)
private abbrev e6062 : Expr := (Expr.pi e6059 e6061)
private abbrev e6063 : Expr := (Expr.fvar 1 e6059)
private abbrev e6066 : Expr := (Expr.sort (Level.max (Level.succ (Level.succ (Level.param 0))) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero))))
private abbrev e602 : Expr := (Expr.const 74 [(Level.param 0)])
private abbrev e6067 : Expr := (Expr.app e602 e6058)
private abbrev e6074 : Expr := (Expr.app e6067 e6063)
private abbrev e6082 : Expr := (Expr.fvar 3 e6058)
private abbrev e6083 : Expr := (Expr.app e6074 e6082)
private abbrev e6079 : Expr := (Expr.fvar 2 e6058)
private abbrev e6084 : Expr := (Expr.app e6083 e6079)
private abbrev e6075 : Expr := (Expr.app e6074 e5)
private abbrev e6080 : Expr := (Expr.app e6075 e6079)
private abbrev e6081 : Expr := (Expr.lam e6058 e6080)
private abbrev e6076 : Expr := (Expr.app e6075 e7)
private abbrev e6077 : Expr := (Expr.lam e6058 e6076)
private abbrev e6078 : Expr := (Expr.lam e6058 e6077)
private abbrev e6068 : Expr := (Expr.app e6067 e8)
private abbrev e6069 : Expr := (Expr.app e6068 e5)
private abbrev e6070 : Expr := (Expr.app e6069 e7)
private abbrev e6071 : Expr := (Expr.lam e6058 e6070)
private abbrev e6072 : Expr := (Expr.lam e6058 e6071)
private abbrev e6073 : Expr := (Expr.lam e6059 e6072)
private abbrev e127 : Expr := (Expr.bvar 3)
private abbrev e603 : Expr := (Expr.app e602 e127)
private abbrev e604 : Expr := (Expr.app e603 e8)
private abbrev e605 : Expr := (Expr.app e604 e5)
private abbrev e606 : Expr := (Expr.app e605 e7)
private abbrev e607 : Expr := (Expr.lam e8 e606)
private abbrev e608 : Expr := (Expr.lam e7 e607)
private abbrev e609 : Expr := (Expr.lam e80 e608)
private abbrev e610 : Expr := (Expr.lam e2 e609)

structure Reads (G : Context) : Prop where
  c14 : G.1.constType 74 1 e82 0
  c15 : G.1.constType 71 1 e3 0

private theorem h221 (s : Reads G) : Core.Check G.1 G.2 e9 e0 :=
  baseFull (.check_sort Level.zero ⟨by decide, by decide⟩)

private theorem h4924 (s : Reads G) : Core.Check G.1 G.2 e2 e6057 :=
  baseFull (.check_sort (Level.succ (Level.param 0)) ⟨by decide, by decide⟩)

private theorem h4938 (s : Reads G) : Core.Check G.1 G.2 e79 e3 :=
  baseFull (.check_const 71 1 0 [(Level.param 0)] e3 e3 rfl s.c15 (by lv) ⟨by decide, by decide⟩)

private theorem h4939 (s : Reads G) : Core.Check G.1 G.2 e6058 e2 :=
  baseFull (.check_fvar 0 e2 ⟨by decide, by decide⟩)

private theorem h4941 (s : Reads G) : Core.Check G.1 G.2 e6059 e2 :=
  baseFull (.check_app e79 e6058 e3 e2 e2 e2 e2 (h4938 s) (.inl rfl) (h4939 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6058] rfl e2 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4947 (s : Reads G) : Core.Check G.1 G.2 e6060 e6065 :=
  baseFull (.check_pi e6058 e9 e9 e2 e0 1 (Level.succ (Level.param 0)) (Level.succ Level.zero) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)) (by decide) (by exact plugCorrect [e6064] rfl e9 0 (by decide)) (h4939 s) (.inl rfl) (h221 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4950 (s : Reads G) : Core.Check G.1 G.2 e6061 e6065 :=
  baseFull (.check_pi e6058 e6060 e6060 e2 e6065 1 (Level.succ (Level.param 0)) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)) (by decide) (by exact plugCorrect [e6064] rfl e6060 0 (by decide)) (h4939 s) (.inl rfl) (h4947 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4951 (s : Reads G) : Core.Check G.1 G.2 e6062 e6065 :=
  baseFull (.check_pi e6059 e6061 e6061 e2 e6065 1 (Level.succ (Level.param 0)) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)) (by decide) (by exact plugCorrect [e6063] rfl e6061 0 (by decide)) (h4941 s) (.inl rfl) (h4950 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4959 (s : Reads G) : Core.Check G.1 G.2 e82 e6066 :=
  baseFull (.check_pi e2 e81 e6062 e6057 e6065 0 (Level.succ (Level.succ (Level.param 0))) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)) (Level.max (Level.succ (Level.succ (Level.param 0))) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero))) (by decide) (by exact plugCorrect [e6058] rfl e81 0 (by decide)) (h4924 s) (.inl rfl) (h4951 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h5004 (s : Reads G) : Core.Check G.1 G.2 e602 e82 :=
  baseFull (.check_const 74 1 0 [(Level.param 0)] e82 e82 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h5005 (s : Reads G) : Core.Check G.1 G.2 e6067 e6062 :=
  baseFull (.check_app e602 e6058 e82 e2 e81 e2 e6062 (h5004 s) (.inl rfl) (h4939 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6058] rfl e81 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5006 (s : Reads G) : Core.Check G.1 G.2 e6063 e6059 :=
  baseFull (.check_fvar 1 e6059 ⟨by decide, by decide⟩)

private theorem h5007 (s : Reads G) : Core.Check G.1 G.2 e6074 e6061 :=
  baseFull (.check_app e6067 e6063 e6062 e6059 e6061 e6059 e6061 (h5005 s) (.inl rfl) (h5006 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6063] rfl e6061 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5008 (s : Reads G) : Core.Check G.1 G.2 e6082 e6058 :=
  baseFull (.check_fvar 3 e6058 ⟨by decide, by decide⟩)

private theorem h5010 (s : Reads G) : Core.Check G.1 G.2 e6083 e6060 :=
  baseFull (.check_app e6074 e6082 e6061 e6058 e6060 e6058 e6060 (h5007 s) (.inl rfl) (h5008 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6082] rfl e6060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5011 (s : Reads G) : Core.Check G.1 G.2 e6079 e6058 :=
  baseFull (.check_fvar 2 e6058 ⟨by decide, by decide⟩)

private theorem h5013 (s : Reads G) : Core.Check G.1 G.2 e6084 e9 :=
  baseFull (.check_app e6083 e6079 e6060 e6058 e9 e6058 e9 (h5010 s) (.inl rfl) (h5011 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6079] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h5015 (s : Reads G) : Core.Check G.1 G.2 e6081 e6060 :=
  baseFull (.check_lam e6058 e6080 e6084 e9 e9 e2 3 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e6082] rfl e6080 0 (by decide)) (h4939 s) (.inl rfl) (h5013 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5017 (s : Reads G) : Core.Check G.1 G.2 e6078 e6061 :=
  baseFull (.check_lam e6058 e6077 e6081 e6060 e6060 e2 2 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e6079] rfl e6077 0 (by decide)) (h4939 s) (.inl rfl) (h5015 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5019 (s : Reads G) : Core.Check G.1 G.2 e6073 e6062 :=
  baseFull (.check_lam e6059 e6072 e6078 e6061 e6061 e2 1 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e6063] rfl e6072 0 (by decide)) (h4941 s) (.inl rfl) (h5017 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h5029 (s : Reads G) : Core.Check G.1 G.2 e610 e82 :=
  baseFull (.check_lam e2 e609 e6073 e6062 e81 e6057 0 (Level.succ (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e6058] rfl e609 0 (by decide)) (h4924 s) (.inl rfl) (h5019 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e82
def declValue : Expr := e610
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "GE") "ge"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.max (Level.succ (Level.succ (Level.param 0))) (Level.max (Level.succ (Level.param 0)) (Level.succ Level.zero)))
    ⟨_,h4959 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h5029 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 71 => (ConLeche.Name.str .anonymous "LE")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1117).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1117)) := by decide

end VLean.TermAdmission.StringRealGEGe
