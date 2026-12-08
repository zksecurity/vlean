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

namespace VLean.TermAdmission.StringRealId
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
private abbrev e119 : Expr := (Expr.sort (Level.param 0))
private abbrev e5996 : Expr := (Expr.fvar 0 e119)
private abbrev e5997 : Expr := (Expr.pi e5996 e5996)
private abbrev e5998 : Expr := (Expr.fvar 1 e5996)
private abbrev e5999 : Expr := (Expr.sort (Level.imax (Level.succ (Level.param 0)) (Level.param 0)))
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e569 : Expr := (Expr.pi e5 e7)
private abbrev e570 : Expr := (Expr.pi e119 e569)
private abbrev e6000 : Expr := (Expr.lam e5996 e5)
private abbrev e571 : Expr := (Expr.lam e5 e5)
private abbrev e572 : Expr := (Expr.lam e119 e571)

structure Reads (G : Context) : Prop where

private theorem h256 (s : Reads G) : Core.Check G.1 G.2 e119 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4770 (s : Reads G) : Core.Check G.1 G.2 e5996 e119 :=
  baseFull (.check_fvar 0 e119 ⟨by decide, by decide⟩)

private theorem h4772 (s : Reads G) : Core.Check G.1 G.2 e5997 e119 :=
  baseFull (.check_pi e5996 e5996 e5996 e119 e119 1 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e5998] rfl e5996 0 (by decide)) (h4770 s) (.inl rfl) (h4770 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4775 (s : Reads G) : Core.Check G.1 G.2 e570 e5999 :=
  baseFull (.check_pi e119 e569 e5997 e2 e119 0 (Level.succ (Level.param 0)) (Level.param 0) (Level.imax (Level.succ (Level.param 0)) (Level.param 0)) (by decide) (by exact plugCorrect [e5996] rfl e569 0 (by decide)) (h256 s) (.inl rfl) (h4772 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h4780 (s : Reads G) : Core.Check G.1 G.2 e5998 e5996 :=
  baseFull (.check_fvar 1 e5996 ⟨by decide, by decide⟩)

private theorem h4782 (s : Reads G) : Core.Check G.1 G.2 e6000 e5997 :=
  baseFull (.check_lam e5996 e5 e5998 e5996 e5996 e119 1 (Level.param 0) (by decide) (by exact plugCorrect [e5998] rfl e5 0 (by decide)) (h4770 s) (.inl rfl) (h4780 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h4786 (s : Reads G) : Core.Check G.1 G.2 e572 e570 :=
  baseFull (.check_lam e119 e571 e6000 e5997 e569 e2 0 (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e5996] rfl e571 0 (by decide)) (h256 s) (.inl rfl) (h4782 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e570
def declValue : Expr := e572
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str .anonymous "id"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.succ (Level.param 0)) (Level.param 0))
    ⟨_,h4775 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h4786 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with

  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    ((ArithmeticCertificateData.declarations ++ StringCertificateData.declarations).find? (fun d => d.names.contains (point 1116).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 1116)) := by decide

end VLean.TermAdmission.StringRealId
