/- Recorded checks of the exact exported order deciders, division
   worker, division entry point, and the successor-order facts. -/
import Proof.TermAdmission.NatDivisionLtSuccReal
import Proof.TermAdmission.NatBoolDispatchAt
import Proof.TermAdmission.NatAddOneUnfold
import Proof.TermAdmission.NatWitnessHSub
import Proof.TermAdmission.RecordedProjection
import Proof.TermAdmission.RecordedAndProjection
import Spec.ArithmeticCertificate.Data

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatdecLe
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e1803 : Expr := (Expr.const 159 [])
private abbrev e660 : Expr := (Expr.const 21 [])
private abbrev e661 : Expr := (Expr.app e660 e7)
private abbrev e662 : Expr := (Expr.app e661 e5)
private abbrev e1804 : Expr := (Expr.app e1803 e662)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1805 : Expr := (Expr.app e1804 e35)
private abbrev e1806 : Expr := (Expr.pi e1 e1805)
private abbrev e1807 : Expr := (Expr.pi e1 e1806)
private abbrev e1867 : Expr := (Expr.pi e9 e0)
private abbrev e1819 : Expr := (Expr.app e1803 e5)
private abbrev e1872 : Expr := (Expr.app e1819 e7)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e1873 : Expr := (Expr.app e1868 e8)
private abbrev e1874 : Expr := (Expr.pi e1872 e1873)
private abbrev e1875 : Expr := (Expr.pi e577 e1874)
private abbrev e1876 : Expr := (Expr.pi e9 e1875)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4973 : Expr := (Expr.app e4965 e4972)
private abbrev e5937 : Expr := (Expr.app e660 e4964)
private abbrev e5946 : Expr := (Expr.app e5937 e4972)
private abbrev e11418 : Expr := (Expr.app e1868 e4973)
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e11416 : Expr := (Expr.app e1868 e4966)
private abbrev e11417 : Expr := (Expr.pi e1 e11416)
private abbrev e1869 : Expr := (Expr.app e1868 e35)
private abbrev e1870 : Expr := (Expr.pi e1 e1869)
private abbrev e1871 : Expr := (Expr.pi e1 e1870)
private abbrev e1877 : Expr := (Expr.const 163 [])
private abbrev e11050 : Expr := (Expr.app e1819 e4973)
private abbrev e11429 : Expr := (Expr.pi e11050 e11418)
private abbrev e11430 : Expr := (Expr.pi e577 e11429)
private abbrev e11425 : Expr := (Expr.app e1877 e4973)
private abbrev e11020 : Expr := (Expr.app e1803 e5946)
private abbrev e11021 : Expr := (Expr.app e11020 e4973)
private abbrev e11431 : Expr := (Expr.pi e11021 e11418)
private abbrev e11426 : Expr := (Expr.app e11425 e5946)
private abbrev e1880 : Expr := (Expr.const 176 [])
private abbrev e5938 : Expr := (Expr.app e5937 e5)
private abbrev e11017 : Expr := (Expr.app e1803 e5938)
private abbrev e11018 : Expr := (Expr.app e11017 e4966)
private abbrev e11019 : Expr := (Expr.pi e1 e11018)
private abbrev e11421 : Expr := (Expr.app e1880 e4964)
private abbrev e11427 : Expr := (Expr.app e11421 e4972)
private abbrev e11428 : Expr := (Expr.app e11426 e11427)
private abbrev e11419 : Expr := (Expr.app e1877 e4966)
private abbrev e11420 : Expr := (Expr.app e11419 e5938)
private abbrev e11422 : Expr := (Expr.app e11421 e5)
private abbrev e11423 : Expr := (Expr.app e11420 e11422)
private abbrev e11424 : Expr := (Expr.lam e1 e11423)
private abbrev e1878 : Expr := (Expr.app e1877 e35)
private abbrev e1879 : Expr := (Expr.app e1878 e662)
private abbrev e1881 : Expr := (Expr.app e1880 e7)
private abbrev e1882 : Expr := (Expr.app e1881 e5)
private abbrev e1883 : Expr := (Expr.app e1879 e1882)
private abbrev e1884 : Expr := (Expr.lam e1 e1883)
private abbrev e1885 : Expr := (Expr.lam e1 e1884)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c45 : G.1.constType 21 0 e580 0
  c87 : G.1.constType 176 0 e1807 0
  c93 : G.1.constType 162 0 e1867 0
  c94 : G.1.constType 163 0 e1876 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h61 (s : Reads G) : Core.Check G.1 G.2 e4973 e9 :=
  baseFull (.check_app e4965 e4972 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2477 (s : Reads G) : Core.Check G.1 G.2 e660 e580 :=
  baseFull (.check_const 21 0 0 [] e580 e580 rfl s.c45 (by lv) ⟨by decide, by decide⟩)

private theorem h2479 (s : Reads G) : Core.Check G.1 G.2 e5937 e579 :=
  baseFull (.check_app e660 e4964 e580 e1 e579 e1 e579 (h2477 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e579 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2481 (s : Reads G) : Core.Check G.1 G.2 e5946 e577 :=
  baseFull (.check_app e5937 e4972 e579 e1 e577 e1 e577 (h2479 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e577 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16637 (s : Reads G) : Core.Check G.1 G.2 e1868 e1867 :=
  baseFull (.check_const 162 0 0 [] e1867 e1867 rfl s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h16639 (s : Reads G) : Core.Check G.1 G.2 e11418 e0 :=
  baseFull (.check_app e1868 e4973 e1867 e9 e0 e9 e0 (h16637 s) (.inl rfl) (h61 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4973] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16640 (s : Reads G) : Core.Check G.1 G.2 e11417 e0 :=
  baseFull (.check_pi e1 e11416 e11418 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e11416 0 (by decide)) (h1 s) (.inl rfl) (h16639 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16641 (s : Reads G) : Core.Check G.1 G.2 e1871 e0 :=
  baseFull (.check_pi e1 e1870 e11417 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1870 0 (by decide)) (h1 s) (.inl rfl) (h16640 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16657 (s : Reads G) : Core.Check G.1 G.2 e1877 e1876 :=
  baseFull (.check_const 163 0 0 [] e1876 e1876 rfl s.c94 (by lv) ⟨by decide, by decide⟩)

private theorem h16666 (s : Reads G) : Core.Check G.1 G.2 e11425 e11430 :=
  baseFull (.check_app e1877 e4973 e1876 e9 e1875 e9 e11430 (h16657 s) (.inl rfl) (h61 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4973] rfl e1875 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16669 (s : Reads G) : Core.Check G.1 G.2 e11426 e11431 :=
  baseFull (.check_app e11425 e5946 e11430 e577 e11429 e577 e11431 (h16666 s) (.inl rfl) (h2481 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5946] rfl e11429 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16671 (s : Reads G) : Core.Check G.1 G.2 e1880 e1807 :=
  baseFull (.check_const 176 0 0 [] e1807 e1807 rfl s.c87 (by lv) ⟨by decide, by decide⟩)

private theorem h16672 (s : Reads G) : Core.Check G.1 G.2 e11421 e11019 :=
  baseFull (.check_app e1880 e4964 e1807 e1 e1806 e1 e11019 (h16671 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1806 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16673 (s : Reads G) : Core.Check G.1 G.2 e11427 e11021 :=
  baseFull (.check_app e11421 e4972 e11019 e1 e11018 e1 e11021 (h16672 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e11018 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16675 (s : Reads G) : Core.Check G.1 G.2 e11428 e11418 :=
  baseFull (.check_app e11426 e11427 e11431 e11021 e11418 e11021 e11418 (h16669 s) (.inl rfl) (h16673 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11427] rfl e11418 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16678 (s : Reads G) : Core.Check G.1 G.2 e11424 e11417 :=
  baseFull (.check_lam e1 e11423 e11428 e11418 e11416 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e11423 0 (by decide)) (h1 s) (.inl rfl) (h16675 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16682 (s : Reads G) : Core.Check G.1 G.2 e1885 e1871 :=
  baseFull (.check_lam e1 e1884 e11424 e11417 e1870 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1884 0 (by decide)) (h1 s) (.inl rfl) (h16678 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1871
def declValue : Expr := e1885
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h16641 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h16682 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 163 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Decidable") "intro")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 21 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ble")
  | 176 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe") "_proof_1")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 177).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 177)) := by decide

end VLean.TermAdmission.NatSourceNatdecLe

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatdecLt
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1869 : Expr := (Expr.app e1868 e35)
private abbrev e1870 : Expr := (Expr.pi e1 e1869)
private abbrev e1871 : Expr := (Expr.pi e1 e1870)
private abbrev e1867 : Expr := (Expr.pi e9 e0)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e1902 : Expr := (Expr.app e30 e40)
private abbrev e1903 : Expr := (Expr.app e1902 e5)
private abbrev e1904 : Expr := (Expr.lam e1 e1903)
private abbrev e1905 : Expr := (Expr.lam e1 e1904)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5256 : Expr := (Expr.app e5094 e4967)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e5258 : Expr := (Expr.app e5099 e4967)
private abbrev e5243 : Expr := (Expr.app e30 e4967)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11436 : Expr := (Expr.app e11432 e4972)
private abbrev e11437 : Expr := (Expr.app e1868 e11436)
private abbrev e11433 : Expr := (Expr.app e11432 e5)
private abbrev e11434 : Expr := (Expr.app e1868 e11433)
private abbrev e11435 : Expr := (Expr.pi e1 e11434)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e1911 : Expr := (Expr.app e1910 e5)
private abbrev e1912 : Expr := (Expr.app e1868 e1911)
private abbrev e1913 : Expr := (Expr.pi e1 e1912)
private abbrev e1914 : Expr := (Expr.pi e1 e1913)
private abbrev e1915 : Expr := (Expr.const 177 [])
private abbrev e11446 : Expr := (Expr.app e4968 e5)
private abbrev e11447 : Expr := (Expr.app e1868 e11446)
private abbrev e11448 : Expr := (Expr.pi e1 e11447)
private abbrev e11442 : Expr := (Expr.app e1915 e4967)
private abbrev e11449 : Expr := (Expr.app e4968 e4972)
private abbrev e11450 : Expr := (Expr.app e1868 e11449)
private abbrev e11445 : Expr := (Expr.app e11442 e4972)
private abbrev e11443 : Expr := (Expr.app e11442 e5)
private abbrev e11444 : Expr := (Expr.lam e1 e11443)
private abbrev e3299 : Expr := (Expr.app e33 e40)
private abbrev e11451 : Expr := (Expr.app e3299 e5)
private abbrev e11452 : Expr := (Expr.app e1868 e11451)
private abbrev e11453 : Expr := (Expr.pi e1 e11452)
private abbrev e11454 : Expr := (Expr.pi e1 e11453)
private abbrev e1916 : Expr := (Expr.app e1915 e40)
private abbrev e1917 : Expr := (Expr.app e1916 e5)
private abbrev e1918 : Expr := (Expr.lam e1 e1917)
private abbrev e1919 : Expr := (Expr.lam e1 e1918)
private abbrev e11455 : Expr := (Expr.app e5256 e4972)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11461 : Expr := (Expr.app e11460 e4972)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11466 : Expr := (Expr.app e11465 e4972)
private abbrev e11467 : Expr := (Expr.app e5258 e4972)
private abbrev e11468 : Expr := (Expr.app e5243 e4972)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e11470 : Expr := (Expr.app e11469 e4972)
private abbrev e11471 : Expr := (Expr.app e1905 e4964)
private abbrev e11472 : Expr := (Expr.app e11471 e4972)
private abbrev e5276 : Expr := (Expr.app e5243 e5)
private abbrev e11473 : Expr := (Expr.lam e1 e5276)
private abbrev e11474 : Expr := (Expr.app e11473 e4972)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c92 : G.1.constType 177 0 e1871 0
  c93 : G.1.constType 162 0 e1867 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c100 : G.1.constType 70 0 e29 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  v100 : G.1.constValue 70 e1905 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain93 : G.1.natOpClass 162 = 0
  elim93 : G.1.eliminator 162 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  class93 : G.1.natOpClass 162 = 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h785 (s : Reads G) : Core.Red G.1 G.2 e4968 e5256 :=
  baseFull (.red_app e33 e5094 e4967 (h368 s) ⟨by decide, by decide⟩)

private theorem h787 (s : Reads G) : Core.Red G.1 G.2 e5256 e5258 :=
  baseFull (.red_app e5094 e5099 e4967 (h379 s) ⟨by decide, by decide⟩)

private theorem h789 (s : Reads G) : Core.Red G.1 G.2 e5258 e5243 :=
  baseFull (.red_app e5099 e30 e4967 (h389 s) ⟨by decide, by decide⟩)

private theorem h16637 (s : Reads G) : Core.Check G.1 G.2 e1868 e1867 :=
  baseFull (.check_const 162 0 0 [] e1867 e1867 rfl s.c93 (by lv) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16706 (s : Reads G) : Core.Check G.1 G.2 e11436 e9 :=
  baseFull (.check_app e11432 e4972 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16708 (s : Reads G) : Core.Check G.1 G.2 e11437 e0 :=
  baseFull (.check_app e1868 e11436 e1867 e9 e0 e9 e0 (h16637 s) (.inl rfl) (h16706 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11436] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16709 (s : Reads G) : Core.Check G.1 G.2 e11435 e0 :=
  baseFull (.check_pi e1 e11434 e11437 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e11434 0 (by decide)) (h1 s) (.inl rfl) (h16708 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16710 (s : Reads G) : Core.Check G.1 G.2 e1914 e0 :=
  baseFull (.check_pi e1 e1913 e11435 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1913 0 (by decide)) (h1 s) (.inl rfl) (h16709 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h16718 (s : Reads G) : Core.Check G.1 G.2 e1915 e1871 :=
  baseFull (.check_const 177 0 0 [] e1871 e1871 rfl s.c92 (by lv) ⟨by decide, by decide⟩)

private theorem h16725 (s : Reads G) : Core.Check G.1 G.2 e11442 e11448 :=
  baseFull (.check_app e1915 e4967 e1871 e1 e1870 e1 e11448 (h16718 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e1870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16729 (s : Reads G) : Core.Check G.1 G.2 e11445 e11450 :=
  baseFull (.check_app e11442 e4972 e11448 e1 e11447 e1 e11450 (h16725 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e11447 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16733 (s : Reads G) : Core.Check G.1 G.2 e11444 e11448 :=
  baseFull (.check_lam e1 e11443 e11445 e11450 e11447 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e11443 0 (by decide)) (h1 s) (.inl rfl) (h16729 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16738 (s : Reads G) : Core.Check G.1 G.2 e1919 e11454 :=
  baseFull (.check_lam e1 e1918 e11444 e11448 e11453 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1918 0 (by decide)) (h1 s) (.inl rfl) (h16733 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h16743 (s : Reads G) : Core.Red G.1 G.2 e11449 e11455 :=
  baseFull (.red_app e4968 e5256 e4972 (h785 s) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16751 (s : Reads G) : Core.Red G.1 G.2 e11436 e11461 :=
  baseFull (.red_app e11432 e11460 e4972 (h16750 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16762 (s : Reads G) : Core.Red G.1 G.2 e11461 e11466 :=
  baseFull (.red_app e11460 e11465 e4972 (h16761 s) ⟨by decide, by decide⟩)

private theorem h16763 (s : Reads G) : Core.Red G.1 G.2 e11455 e11467 :=
  baseFull (.red_app e5256 e5258 e4972 (h787 s) ⟨by decide, by decide⟩)

private theorem h16764 (s : Reads G) : Core.Red G.1 G.2 e11467 e11468 :=
  baseFull (.red_app e5258 e5243 e4972 (h789 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h16774 (s : Reads G) : Core.Red G.1 G.2 e11466 e11470 :=
  baseFull (.red_app e11465 e11469 e4972 (h16773 s) ⟨by decide, by decide⟩)

private theorem h16776 (s : Reads G) : Core.Red G.1 G.2 e1906 e1905 :=
  baseFull (.red_delta 70 0 0 [] e1905 e29 e1905 rfl s.plain100 s.elim100 s.v100 s.c100 (by lv) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e11469 e11471 :=
  baseFull (.red_app e1906 e1905 e4964 (h16776 s) ⟨by decide, by decide⟩)

private theorem h16778 (s : Reads G) : Core.Red G.1 G.2 e11470 e11472 :=
  baseFull (.red_app e11469 e11471 e4972 (h16777 s) ⟨by decide, by decide⟩)

private theorem h16782 (s : Reads G) : Core.Red G.1 G.2 e11471 e11473 :=
  baseFull (.red_beta e1 e1904 e4964 e11473 (by exact plugCorrect [e4964] rfl e1904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16783 (s : Reads G) : Core.Red G.1 G.2 e11472 e11474 :=
  baseFull (.red_app e11471 e11473 e4972 (h16782 s) ⟨by decide, by decide⟩)

private theorem h16786 (s : Reads G) : Core.Red G.1 G.2 e11474 e11468 :=
  baseFull (.red_beta e1 e5276 e4972 e11468 (by exact plugCorrect [e4972] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16787 (s : Reads G) : Core.Red G.1 G.2 e11472 e11468 :=
  baseFull (.red_trans e11472 e11474 e11468 (h16783 s) (h16786 s) ⟨by decide, by decide⟩)

private theorem h16790 (s : Reads G) : Core.DefEq G.1 G.2 e11472 e11468 true :=
  baseFull (.defeq_red e11472 e11468 e11468 true true false (h16787 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e4972]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16791 (s : Reads G) : Core.DefEq G.1 G.2 e11470 e11468 true :=
  baseFull (.defeq_red e11470 e11472 e11468 true true true (h16778 s) (fun _ => h16790 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16792 (s : Reads G) : Core.DefEq G.1 G.2 e11466 e11468 true :=
  baseFull (.defeq_red e11466 e11470 e11468 true true true (h16774 s) (fun _ => h16791 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16793 (s : Reads G) : Core.DefEq G.1 G.2 e11468 e11466 true :=
  baseFull (.defeq_symm e11468 e11466 true true (h16792 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16794 (s : Reads G) : Core.DefEq G.1 G.2 e11467 e11466 true :=
  baseFull (.defeq_red e11467 e11468 e11466 true true true (h16764 s) (fun _ => h16793 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16795 (s : Reads G) : Core.DefEq G.1 G.2 e11455 e11466 true :=
  baseFull (.defeq_red e11455 e11467 e11466 true true true (h16763 s) (fun _ => h16794 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16796 (s : Reads G) : Core.DefEq G.1 G.2 e11466 e11455 true :=
  baseFull (.defeq_symm e11466 e11455 true true (h16795 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16797 (s : Reads G) : Core.DefEq G.1 G.2 e11461 e11455 true :=
  baseFull (.defeq_red e11461 e11466 e11455 true true true (h16762 s) (fun _ => h16796 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16798 (s : Reads G) : Core.DefEq G.1 G.2 e11436 e11455 true :=
  baseFull (.defeq_red e11436 e11461 e11455 true true true (h16751 s) (fun _ => h16797 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16799 (s : Reads G) : Core.DefEq G.1 G.2 e11455 e11436 true :=
  baseFull (.defeq_symm e11455 e11436 true true (h16798 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16800 (s : Reads G) : Core.DefEq G.1 G.2 e11449 e11436 true :=
  baseFull (.defeq_red e11449 e11455 e11436 true true true (h16743 s) (fun _ => h16799 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h16806 (s : Reads G) : Core.DefEq G.1 G.2 e11450 e11437 true :=
  baseFull (.defeq_app e1868 e11449 e1868 e11436 true true (fun h => (h rfl).elim) (fun _ => h16800 s) (NatAddGo.shapeConst (IotaWitness.spine 162 [] [e11449]) s.elim93 s.plain93) (NatAddGo.shapeConst (IotaWitness.spine 162 [] [e11436]) s.elim93 s.plain93) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16807 (s : Reads G) : Core.DefEq G.1 G.2 e11448 e11435 true :=
  baseFull (.defeq_pi e1 e1 e11447 e11434 e11450 e11437 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4972] rfl e11447 0 (by decide)) (by exact plugCorrect [e4972] rfl e11434 0 (by decide)) (fun _ => h16806 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h16808 (s : Reads G) : Core.DefEq G.1 G.2 e11454 e1914 true :=
  baseFull (.defeq_pi e1 e1 e11453 e1913 e11448 e11435 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e11453 0 (by decide)) (by exact plugCorrect [e4964] rfl e1913 0 (by decide)) (fun _ => h16807 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e1914
def declValue : Expr := e1919
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLt"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h16710 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h16738 s,.inr (relax (h16808 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 162 => (ConLeche.Name.str .anonymous "Decidable")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 177 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 178).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 178)) := by decide

end VLean.TermAdmission.NatSourceNatdecLt

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatdivgomatch_1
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
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e132 : Expr := (Expr.app e30 e5)
private abbrev e133 : Expr := (Expr.app e132 e5)
private abbrev e134 : Expr := (Expr.pi e1 e133)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e56 : Expr := (Expr.app e30 e7)
private abbrev e57 : Expr := (Expr.app e56 e5)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e60 : Expr := (Expr.app e30 e8)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e175 : Expr := (Expr.app e60 e40)
private abbrev e176 : Expr := (Expr.pi e57 e175)
private abbrev e177 : Expr := (Expr.pi e1 e176)
private abbrev e178 : Expr := (Expr.pi e1 e177)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e21 : Expr := (Expr.pi e7 e9)
private abbrev e22 : Expr := (Expr.pi e5 e21)
private abbrev e575 : Expr := (Expr.pi e256 e22)
private abbrev e842 : Expr := (Expr.pi e5 e9)
private abbrev e843 : Expr := (Expr.pi e256 e842)
private abbrev e844 : Expr := (Expr.pi e5 e843)
private abbrev e845 : Expr := (Expr.pi e256 e844)
private abbrev e999 : Expr := (Expr.const 170 [(Level.param 0)])
private abbrev e1244 : Expr := (Expr.app e999 e7)
private abbrev e1245 : Expr := (Expr.app e1244 e5)
private abbrev e1246 : Expr := (Expr.app e1245 e5)
private abbrev e1247 : Expr := (Expr.pi e5 e1246)
private abbrev e1248 : Expr := (Expr.pi e256 e1247)
private abbrev e1014 : Expr := (Expr.const 173 [(Level.param 0)])
private abbrev e1253 : Expr := (Expr.app e1014 e7)
private abbrev e1254 : Expr := (Expr.app e1253 e5)
private abbrev e1255 : Expr := (Expr.app e1254 e7)
private abbrev e1256 : Expr := (Expr.app e1255 e5)
private abbrev e1257 : Expr := (Expr.pi e5 e1256)
private abbrev e1258 : Expr := (Expr.pi e256 e1257)
private abbrev e761 : Expr := (Expr.const 153 [])
private abbrev e1368 : Expr := (Expr.pi e761 e7)
private abbrev e1369 : Expr := (Expr.pi e256 e1368)
private abbrev e1430 : Expr := (Expr.pi e5 e1)
private abbrev e1003 : Expr := (Expr.app e999 e45)
private abbrev e1004 : Expr := (Expr.app e1003 e7)
private abbrev e1431 : Expr := (Expr.app e1004 e5)
private abbrev e1439 : Expr := (Expr.const 18 [(Level.succ Level.zero)])
private abbrev e577 : Expr := (Expr.const 15 [])
private abbrev e1440 : Expr := (Expr.lam e577 e9)
private abbrev e1441 : Expr := (Expr.app e1439 e1440)
private abbrev e1442 : Expr := (Expr.app e1441 e761)
private abbrev e1443 : Expr := (Expr.const 150 [])
private abbrev e1444 : Expr := (Expr.app e1442 e1443)
private abbrev e1516 : Expr := (Expr.const 26 [])
private abbrev e1517 : Expr := (Expr.app e1516 e79)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e1518 : Expr := (Expr.app e1517 e360)
private abbrev e1519 : Expr := (Expr.app e1444 e1518)
private abbrev e1520 : Expr := (Expr.pi e1431 e1519)
private abbrev e1521 : Expr := (Expr.pi e8 e1520)
private abbrev e1522 : Expr := (Expr.pi e7 e1521)
private abbrev e1523 : Expr := (Expr.pi e1430 e1522)
private abbrev e1524 : Expr := (Expr.pi e256 e1523)
private abbrev e579 : Expr := (Expr.pi e1 e577)
private abbrev e580 : Expr := (Expr.pi e1 e579)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e58 : Expr := (Expr.pi e57 e9)
private abbrev e59 : Expr := (Expr.pi e1 e58)
private abbrev e61 : Expr := (Expr.app e60 e5)
private abbrev e609 : Expr := (Expr.app e8 e45)
private abbrev e135 : Expr := (Expr.const 66 [])
private abbrev e1920 : Expr := (Expr.app e135 e45)
private abbrev e1921 : Expr := (Expr.app e609 e1920)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e1922 : Expr := (Expr.app e30 e69)
private abbrev e1923 : Expr := (Expr.app e1922 e5)
private abbrev e1924 : Expr := (Expr.app e69 e40)
private abbrev e179 : Expr := (Expr.const 67 [])
private abbrev e97 : Expr := (Expr.bvar 6)
private abbrev e1925 : Expr := (Expr.app e179 e97)
private abbrev e1926 : Expr := (Expr.app e1925 e7)
private abbrev e1927 : Expr := (Expr.app e1926 e5)
private abbrev e1928 : Expr := (Expr.app e1924 e1927)
private abbrev e1929 : Expr := (Expr.pi e1923 e1928)
private abbrev e1930 : Expr := (Expr.pi e1 e1929)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e1931 : Expr := (Expr.pi e1930 e450)
private abbrev e1932 : Expr := (Expr.pi e1921 e1931)
private abbrev e1933 : Expr := (Expr.pi e61 e1932)
private abbrev e1934 : Expr := (Expr.pi e1 e1933)
private abbrev e1935 : Expr := (Expr.pi e59 e1934)
private abbrev e1936 : Expr := (Expr.pi e1 e1935)
private abbrev e463 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e464 : Expr := (Expr.app e463 e45)
private abbrev e465 : Expr := (Expr.app e464 e7)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e467 : Expr := (Expr.lam e466 e90)
private abbrev e468 : Expr := (Expr.lam e1 e467)
private abbrev e469 : Expr := (Expr.app e465 e468)
private abbrev e470 : Expr := (Expr.app e469 e8)
private abbrev e471 : Expr := (Expr.lam e458 e470)
private abbrev e472 : Expr := (Expr.lam e456 e471)
private abbrev e473 : Expr := (Expr.lam e1 e472)
private abbrev e474 : Expr := (Expr.lam e335 e473)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e1902 : Expr := (Expr.app e30 e40)
private abbrev e1903 : Expr := (Expr.app e1902 e5)
private abbrev e1904 : Expr := (Expr.lam e1 e1903)
private abbrev e1905 : Expr := (Expr.lam e1 e1904)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e1972 : Expr := (Expr.lam e1 e1)
private abbrev e1973 : Expr := (Expr.app e1971 e1972)
private abbrev e1974 : Expr := (Expr.app e1973 e5)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e1975 : Expr := (Expr.app e1974 e683)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e1976 : Expr := (Expr.lam e1 e539)
private abbrev e1977 : Expr := (Expr.app e1975 e1976)
private abbrev e1978 : Expr := (Expr.lam e1 e1977)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5243 : Expr := (Expr.app e30 e4967)
private abbrev e5244 : Expr := (Expr.app e5243 e4967)
private abbrev e5013 : Expr := (Expr.app e135 e4967)
private abbrev e5276 : Expr := (Expr.app e5243 e5)
private abbrev e5277 : Expr := (Expr.app e5243 e40)
private abbrev e5278 : Expr := (Expr.pi e5276 e5277)
private abbrev e5279 : Expr := (Expr.pi e1 e5278)
private abbrev e5018 : Expr := (Expr.app e179 e4967)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e5450 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e5950 : Expr := (Expr.pi e0 e22)
private abbrev e576 : Expr := (Expr.const 170 [(Level.succ Level.zero)])
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e6794 : Expr := (Expr.app e37 e6751)
private abbrev e839 : Expr := (Expr.app e576 e1)
private abbrev e7669 : Expr := (Expr.pi e9 e842)
private abbrev e7670 : Expr := (Expr.pi e5 e7669)
private abbrev e7671 : Expr := (Expr.pi e9 e7670)
private abbrev e846 : Expr := (Expr.const 173 [Level.zero])
private abbrev e8806 : Expr := (Expr.app e576 e7)
private abbrev e8807 : Expr := (Expr.app e8806 e5)
private abbrev e8808 : Expr := (Expr.app e8807 e5)
private abbrev e8809 : Expr := (Expr.pi e5 e8808)
private abbrev e8810 : Expr := (Expr.pi e0 e8809)
private abbrev e1249 : Expr := (Expr.const 171 [(Level.succ Level.zero)])
private abbrev e3006 : Expr := (Expr.app e839 e5)
private abbrev e3007 : Expr := (Expr.app e3006 e5)
private abbrev e8811 : Expr := (Expr.pi e1 e3007)
private abbrev e1250 : Expr := (Expr.app e1249 e1)
private abbrev e8812 : Expr := (Expr.app e846 e7)
private abbrev e8813 : Expr := (Expr.app e8812 e5)
private abbrev e8814 : Expr := (Expr.app e8813 e7)
private abbrev e8815 : Expr := (Expr.app e8814 e5)
private abbrev e8816 : Expr := (Expr.pi e5 e8815)
private abbrev e8817 : Expr := (Expr.pi e9 e8816)
private abbrev e1259 : Expr := (Expr.const 174 [Level.zero])
private abbrev e9207 : Expr := (Expr.app e37 e5965)
private abbrev e9472 : Expr := (Expr.pi e9 e1368)
private abbrev e1370 : Expr := (Expr.const 156 [Level.zero])
private abbrev e8016 : Expr := (Expr.app e576 e45)
private abbrev e8017 : Expr := (Expr.app e8016 e7)
private abbrev e9542 : Expr := (Expr.app e8017 e5)
private abbrev e9543 : Expr := (Expr.pi e9542 e1519)
private abbrev e9544 : Expr := (Expr.pi e8 e9543)
private abbrev e9545 : Expr := (Expr.pi e7 e9544)
private abbrev e9546 : Expr := (Expr.pi e1430 e9545)
private abbrev e9547 : Expr := (Expr.pi e0 e9546)
private abbrev e1525 : Expr := (Expr.const 192 [(Level.succ Level.zero)])
private abbrev e641 : Expr := (Expr.const 16 [])
private abbrev e9891 : Expr := (Expr.app e1440 e641)
private abbrev e636 : Expr := (Expr.const 17 [])
private abbrev e9892 : Expr := (Expr.app e1440 e636)
private abbrev e9893 : Expr := (Expr.lam e9892 e7)
private abbrev e9894 : Expr := (Expr.lam e9891 e9893)
private abbrev e9815 : Expr := (Expr.pi e577 e0)
private abbrev e1433 : Expr := (Expr.app e5 e641)
private abbrev e1434 : Expr := (Expr.app e7 e636)
private abbrev e9876 : Expr := (Expr.lam e1434 e7)
private abbrev e9877 : Expr := (Expr.lam e1433 e9876)
private abbrev e9879 : Expr := (Expr.lam e9815 e9877)
private abbrev e9888 : Expr := (Expr.app e9879 e1440)
private abbrev e9895 : Expr := (Expr.app e9894 e761)
private abbrev e9889 : Expr := (Expr.app e9888 e761)
private abbrev e9896 : Expr := (Expr.lam e9892 e761)
private abbrev e9897 : Expr := (Expr.app e9896 e1443)
private abbrev e9890 : Expr := (Expr.app e9889 e1443)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11436 : Expr := (Expr.app e11432 e4972)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e11471 : Expr := (Expr.app e1905 e4964)
private abbrev e11473 : Expr := (Expr.lam e1 e5276)
private abbrev e11639 : Expr := (Expr.pi e11436 e256)
private abbrev e11640 : Expr := (Expr.fvar 2 e11436)
private abbrev e10755 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))))
private abbrev e11433 : Expr := (Expr.app e11432 e5)
private abbrev e11630 : Expr := (Expr.pi e11433 e256)
private abbrev e11631 : Expr := (Expr.pi e1 e11630)
private abbrev e11651 : Expr := (Expr.app e11432 e5965)
private abbrev e11659 : Expr := (Expr.app e11432 e9207)
private abbrev e11641 : Expr := (Expr.fvar 1 e11631)
private abbrev e11665 : Expr := (Expr.pi e11659 e256)
private abbrev e11660 : Expr := (Expr.app e11641 e9207)
private abbrev e11663 : Expr := (Expr.fvar 3 e11659)
private abbrev e11664 : Expr := (Expr.app e11660 e11663)
private abbrev e11661 : Expr := (Expr.app e11660 e5)
private abbrev e11662 : Expr := (Expr.pi e11659 e11661)
private abbrev e11632 : Expr := (Expr.app e11432 e445)
private abbrev e11642 : Expr := (Expr.app e11641 e40)
private abbrev e11643 : Expr := (Expr.app e11642 e5)
private abbrev e11644 : Expr := (Expr.pi e11632 e11643)
private abbrev e11645 : Expr := (Expr.pi e1 e11644)
private abbrev e11667 : Expr := (Expr.pi e11651 e256)
private abbrev e11652 : Expr := (Expr.app e11641 e5965)
private abbrev e11656 : Expr := (Expr.fvar 3 e11651)
private abbrev e11657 : Expr := (Expr.app e11652 e11656)
private abbrev e11658 : Expr := (Expr.pi e11645 e11657)
private abbrev e11666 : Expr := (Expr.fvar 4 e11645)
private abbrev e11653 : Expr := (Expr.app e11652 e7)
private abbrev e11654 : Expr := (Expr.pi e11645 e11653)
private abbrev e11655 : Expr := (Expr.pi e11651 e11654)
private abbrev e11646 : Expr := (Expr.app e11641 e8)
private abbrev e11647 : Expr := (Expr.app e11646 e7)
private abbrev e11648 : Expr := (Expr.pi e11645 e11647)
private abbrev e11649 : Expr := (Expr.pi e11433 e11648)
private abbrev e11650 : Expr := (Expr.pi e1 e11649)
private abbrev e11668 : Expr := (Expr.sort (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)))
private abbrev e407 : Expr := (Expr.app e50 e40)
private abbrev e1985 : Expr := (Expr.app e407 e5)
private abbrev e11633 : Expr := (Expr.pi e11632 e1985)
private abbrev e11634 : Expr := (Expr.pi e1 e11633)
private abbrev e80 : Expr := (Expr.app e79 e7)
private abbrev e11635 : Expr := (Expr.pi e11634 e80)
private abbrev e11636 : Expr := (Expr.pi e11433 e11635)
private abbrev e11637 : Expr := (Expr.pi e1 e11636)
private abbrev e11638 : Expr := (Expr.pi e11631 e11637)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e1911 : Expr := (Expr.app e1910 e5)
private abbrev e1979 : Expr := (Expr.pi e1911 e256)
private abbrev e1980 : Expr := (Expr.pi e1 e1979)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e1982 : Expr := (Expr.app e1981 e5)
private abbrev e1983 : Expr := (Expr.app e1909 e50)
private abbrev e1984 : Expr := (Expr.app e1983 e445)
private abbrev e1986 : Expr := (Expr.pi e1984 e1985)
private abbrev e1987 : Expr := (Expr.pi e1 e1986)
private abbrev e1988 : Expr := (Expr.pi e1987 e80)
private abbrev e1989 : Expr := (Expr.pi e1982 e1988)
private abbrev e1990 : Expr := (Expr.pi e1 e1989)
private abbrev e1991 : Expr := (Expr.pi e1980 e1990)
private abbrev e1992 : Expr := (Expr.pi e1 e1991)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e11756 : Expr := (Expr.app e11652 e5)
private abbrev e11757 : Expr := (Expr.pi e11651 e11756)
private abbrev e11725 : Expr := (Expr.app e11641 e7)
private abbrev e11726 : Expr := (Expr.app e11725 e5)
private abbrev e11727 : Expr := (Expr.pi e11433 e11726)
private abbrev e11728 : Expr := (Expr.lam e1 e11727)
private abbrev e11758 : Expr := (Expr.app e11728 e339)
private abbrev e11759 : Expr := (Expr.app e11728 e445)
private abbrev e11760 : Expr := (Expr.pi e1 e11759)
private abbrev e11761 : Expr := (Expr.app e11728 e8)
private abbrev e11762 : Expr := (Expr.pi e11760 e11761)
private abbrev e11763 : Expr := (Expr.pi e11758 e11762)
private abbrev e11764 : Expr := (Expr.pi e1 e11763)
private abbrev e11729 : Expr := (Expr.app e475 e11728)
private abbrev e11765 : Expr := (Expr.app e11728 e5965)
private abbrev e11766 : Expr := (Expr.pi e11760 e11765)
private abbrev e11767 : Expr := (Expr.pi e11758 e11766)
private abbrev e11742 : Expr := (Expr.app e11729 e5965)
private abbrev e11673 : Expr := (Expr.app e11432 e339)
private abbrev e2000 : Expr := (Expr.const 156 [(Level.param 0)])
private abbrev e11801 : Expr := (Expr.pi e11673 e256)
private abbrev e11731 : Expr := (Expr.app e11641 e339)
private abbrev e11768 : Expr := (Expr.fvar 2 e11673)
private abbrev e11769 : Expr := (Expr.app e11731 e11768)
private abbrev e11802 : Expr := (Expr.pi e761 e11769)
private abbrev e11770 : Expr := (Expr.app e2000 e11769)
private abbrev e2003 : Expr := (Expr.const 69 [])
private abbrev e11803 : Expr := (Expr.pi e5276 e9)
private abbrev e11804 : Expr := (Expr.pi e1 e11803)
private abbrev e9008 : Expr := (Expr.app e8 e4967)
private abbrev e11805 : Expr := (Expr.app e9008 e5013)
private abbrev e11806 : Expr := (Expr.app e5018 e7)
private abbrev e11807 : Expr := (Expr.app e11806 e5)
private abbrev e11808 : Expr := (Expr.app e1924 e11807)
private abbrev e11809 : Expr := (Expr.pi e5276 e11808)
private abbrev e11810 : Expr := (Expr.pi e1 e11809)
private abbrev e11811 : Expr := (Expr.pi e11810 e450)
private abbrev e11812 : Expr := (Expr.pi e11805 e11811)
private abbrev e11813 : Expr := (Expr.pi e5276 e11812)
private abbrev e11814 : Expr := (Expr.pi e1 e11813)
private abbrev e11815 : Expr := (Expr.pi e11804 e11814)
private abbrev e11674 : Expr := (Expr.app e2003 e4967)
private abbrev e11816 : Expr := (Expr.app e5243 e6751)
private abbrev e2007 : Expr := (Expr.app e839 e339)
private abbrev e11817 : Expr := (Expr.app e2007 e6751)
private abbrev e11828 : Expr := (Expr.pi e11673 e7669)
private abbrev e11675 : Expr := (Expr.app e846 e11673)
private abbrev e11771 : Expr := (Expr.app e11675 e11768)
private abbrev e11829 : Expr := (Expr.pi e11816 e9)
private abbrev e11818 : Expr := (Expr.app e11771 e11816)
private abbrev e11823 : Expr := (Expr.fvar 4 e11816)
private abbrev e11824 : Expr := (Expr.app e11818 e11823)
private abbrev e11825 : Expr := (Expr.pi e11824 e761)
private abbrev e11830 : Expr := (Expr.fvar 5 e11824)
private abbrev e11826 : Expr := (Expr.pi e11817 e11825)
private abbrev e11827 : Expr := (Expr.fvar 5 e11817)
private abbrev e11819 : Expr := (Expr.app e11818 e7)
private abbrev e11820 : Expr := (Expr.pi e11819 e761)
private abbrev e11821 : Expr := (Expr.pi e11817 e11820)
private abbrev e11822 : Expr := (Expr.lam e11816 e11821)
private abbrev e2008 : Expr := (Expr.app e2007 e7)
private abbrev e11677 : Expr := (Expr.app e5243 e8)
private abbrev e11772 : Expr := (Expr.app e11771 e11677)
private abbrev e11773 : Expr := (Expr.app e11772 e7)
private abbrev e11774 : Expr := (Expr.pi e11773 e761)
private abbrev e11775 : Expr := (Expr.pi e2008 e11774)
private abbrev e11776 : Expr := (Expr.lam e5276 e11775)
private abbrev e11777 : Expr := (Expr.lam e1 e11776)
private abbrev e11831 : Expr := (Expr.app e11777 e4967)
private abbrev e11832 : Expr := (Expr.app e11831 e5013)
private abbrev e11833 : Expr := (Expr.app e11777 e40)
private abbrev e11834 : Expr := (Expr.app e11833 e11807)
private abbrev e11835 : Expr := (Expr.pi e5276 e11834)
private abbrev e11836 : Expr := (Expr.pi e1 e11835)
private abbrev e11837 : Expr := (Expr.app e11777 e45)
private abbrev e11838 : Expr := (Expr.app e11837 e8)
private abbrev e11839 : Expr := (Expr.pi e11836 e11838)
private abbrev e11840 : Expr := (Expr.pi e11832 e11839)
private abbrev e11841 : Expr := (Expr.pi e5276 e11840)
private abbrev e11842 : Expr := (Expr.pi e1 e11841)
private abbrev e11778 : Expr := (Expr.app e11674 e11777)
private abbrev e11843 : Expr := (Expr.app e5243 e339)
private abbrev e11844 : Expr := (Expr.app e11777 e339)
private abbrev e11845 : Expr := (Expr.app e11844 e8)
private abbrev e11846 : Expr := (Expr.pi e11836 e11845)
private abbrev e11847 : Expr := (Expr.pi e11832 e11846)
private abbrev e11848 : Expr := (Expr.pi e11843 e11847)
private abbrev e11779 : Expr := (Expr.app e11778 e339)
private abbrev e11849 : Expr := (Expr.app e11460 e339)
private abbrev e11850 : Expr := (Expr.app e11465 e339)
private abbrev e11851 : Expr := (Expr.app e11469 e339)
private abbrev e11852 : Expr := (Expr.app e11471 e339)
private abbrev e11853 : Expr := (Expr.app e11473 e339)
private abbrev e11854 : Expr := (Expr.app e11844 e11768)
private abbrev e11855 : Expr := (Expr.pi e11836 e11854)
private abbrev e11856 : Expr := (Expr.pi e11832 e11855)
private abbrev e11780 : Expr := (Expr.app e11779 e11768)
private abbrev e11687 : Expr := (Expr.app e2007 e4967)
private abbrev e11860 : Expr := (Expr.pi e5244 e9)
private abbrev e11781 : Expr := (Expr.app e11771 e5244)
private abbrev e11782 : Expr := (Expr.app e11781 e5013)
private abbrev e11783 : Expr := (Expr.pi e11782 e761)
private abbrev e11861 : Expr := (Expr.fvar 3 e11782)
private abbrev e11862 : Expr := (Expr.pi e761 e11783)
private abbrev e11784 : Expr := (Expr.app e1370 e11783)
private abbrev e2974 : Expr := (Expr.app e839 e7)
private abbrev e2975 : Expr := (Expr.app e2974 e5)
private abbrev e11863 : Expr := (Expr.pi e2975 e1519)
private abbrev e11864 : Expr := (Expr.pi e1 e11863)
private abbrev e11865 : Expr := (Expr.pi e1 e11864)
private abbrev e11866 : Expr := (Expr.pi e36 e11865)
private abbrev e2035 : Expr := (Expr.app e1525 e1)
private abbrev e2036 : Expr := (Expr.const 179 [])
private abbrev e11867 : Expr := (Expr.app e2036 e8)
private abbrev e11868 : Expr := (Expr.app e1516 e11867)
private abbrev e11869 : Expr := (Expr.app e2036 e7)
private abbrev e11870 : Expr := (Expr.app e11868 e11869)
private abbrev e11871 : Expr := (Expr.app e1444 e11870)
private abbrev e11872 : Expr := (Expr.pi e2975 e11871)
private abbrev e11873 : Expr := (Expr.pi e1 e11872)
private abbrev e11874 : Expr := (Expr.pi e1 e11873)
private abbrev e2037 : Expr := (Expr.app e2035 e2036)
private abbrev e11875 : Expr := (Expr.app e2007 e5)
private abbrev e11876 : Expr := (Expr.app e2036 e339)
private abbrev e11877 : Expr := (Expr.app e1516 e11876)
private abbrev e11878 : Expr := (Expr.app e11877 e11869)
private abbrev e11879 : Expr := (Expr.app e1444 e11878)
private abbrev e11880 : Expr := (Expr.pi e11875 e11879)
private abbrev e11881 : Expr := (Expr.pi e1 e11880)
private abbrev e2038 : Expr := (Expr.app e2037 e339)
private abbrev e11882 : Expr := (Expr.app e2036 e4967)
private abbrev e11883 : Expr := (Expr.app e11877 e11882)
private abbrev e11884 : Expr := (Expr.app e1444 e11883)
private abbrev e11885 : Expr := (Expr.pi e11687 e11884)
private abbrev e11693 : Expr := (Expr.app e2038 e4967)
private abbrev e11857 : Expr := (Expr.fvar 3 e11687)
private abbrev e11858 : Expr := (Expr.app e11693 e11857)
private abbrev e11886 : Expr := (Expr.app e1978 e339)
private abbrev e11887 : Expr := (Expr.app e1973 e339)
private abbrev e11888 : Expr := (Expr.app e11887 e683)
private abbrev e11889 : Expr := (Expr.app e11888 e1976)
private abbrev e11890 : Expr := (Expr.app e5698 e1972)
private abbrev e11891 : Expr := (Expr.app e11890 e339)
private abbrev e11892 : Expr := (Expr.app e11891 e683)
private abbrev e11893 : Expr := (Expr.app e11892 e1976)
private abbrev e11617 : Expr := (Expr.app e1972 e339)
private abbrev e11618 : Expr := (Expr.app e1972 e445)
private abbrev e11619 : Expr := (Expr.pi e1 e11618)
private abbrev e11894 : Expr := (Expr.app e5450 e1972)
private abbrev e11895 : Expr := (Expr.app e11894 e7)
private abbrev e11628 : Expr := (Expr.app e1972 e5)
private abbrev e11896 : Expr := (Expr.lam e11628 e90)
private abbrev e11897 : Expr := (Expr.lam e1 e11896)
private abbrev e11898 : Expr := (Expr.app e11895 e11897)
private abbrev e11899 : Expr := (Expr.app e11898 e8)
private abbrev e11900 : Expr := (Expr.lam e11619 e11899)
private abbrev e11901 : Expr := (Expr.lam e11617 e11900)
private abbrev e11902 : Expr := (Expr.lam e1 e11901)
private abbrev e11903 : Expr := (Expr.app e11902 e339)
private abbrev e11904 : Expr := (Expr.app e11898 e339)
private abbrev e11905 : Expr := (Expr.lam e11619 e11904)
private abbrev e11906 : Expr := (Expr.lam e11617 e11905)
private abbrev e11907 : Expr := (Expr.app e11906 e683)
private abbrev e11908 : Expr := (Expr.app e11894 e683)
private abbrev e11909 : Expr := (Expr.app e11908 e11897)
private abbrev e11910 : Expr := (Expr.app e11909 e339)
private abbrev e11911 : Expr := (Expr.lam e11619 e11910)
private abbrev e11912 : Expr := (Expr.app e11911 e1976)
private abbrev e11913 : Expr := (Expr.app e1976 e7)
private abbrev e11914 : Expr := (Expr.lam e11628 e11913)
private abbrev e11915 : Expr := (Expr.lam e1 e11914)
private abbrev e11916 : Expr := (Expr.app e11908 e11915)
private abbrev e11917 : Expr := (Expr.app e11916 e339)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e11918 : Expr := (Expr.app e5779 e1972)
private abbrev e11919 : Expr := (Expr.app e11918 e683)
private abbrev e11920 : Expr := (Expr.app e11919 e11915)
private abbrev e11921 : Expr := (Expr.app e1972 e40)
private abbrev e11922 : Expr := (Expr.pi e11628 e11921)
private abbrev e11923 : Expr := (Expr.pi e1 e11922)
private abbrev e11924 : Expr := (Expr.lam e11923 e7)
private abbrev e11925 : Expr := (Expr.lam e11617 e11924)
private abbrev e11926 : Expr := (Expr.app e11925 e683)
private abbrev e11927 : Expr := (Expr.lam e11923 e683)
private abbrev e11928 : Expr := (Expr.app e11927 e11915)
private abbrev e11929 : Expr := (Expr.app e1978 e4967)
private abbrev e11930 : Expr := (Expr.app e1973 e4967)
private abbrev e11931 : Expr := (Expr.app e11930 e683)
private abbrev e11932 : Expr := (Expr.app e11931 e1976)
private abbrev e11933 : Expr := (Expr.app e11890 e4967)
private abbrev e11934 : Expr := (Expr.app e11933 e683)
private abbrev e11935 : Expr := (Expr.app e11934 e1976)
private abbrev e11936 : Expr := (Expr.app e11902 e4967)
private abbrev e11937 : Expr := (Expr.app e11898 e4967)
private abbrev e11938 : Expr := (Expr.lam e11619 e11937)
private abbrev e11939 : Expr := (Expr.lam e11617 e11938)
private abbrev e11940 : Expr := (Expr.app e11939 e683)
private abbrev e11941 : Expr := (Expr.app e11909 e4967)
private abbrev e11942 : Expr := (Expr.lam e11619 e11941)
private abbrev e11943 : Expr := (Expr.app e11942 e1976)
private abbrev e11944 : Expr := (Expr.app e11916 e4967)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e11945 : Expr := (Expr.app e5559 e1972)
private abbrev e11946 : Expr := (Expr.app e11945 e683)
private abbrev e11947 : Expr := (Expr.app e11946 e11915)
private abbrev e11948 : Expr := (Expr.app e11947 e4964)
private abbrev e11949 : Expr := (Expr.app e11894 e8)
private abbrev e11950 : Expr := (Expr.app e11949 e7)
private abbrev e11951 : Expr := (Expr.app e11950 e5)
private abbrev e11952 : Expr := (Expr.app e771 e11951)
private abbrev e11953 : Expr := (Expr.lam e1 e11952)
private abbrev e11954 : Expr := (Expr.lam e11923 e11953)
private abbrev e11955 : Expr := (Expr.lam e11617 e11954)
private abbrev e11956 : Expr := (Expr.app e11955 e683)
private abbrev e11957 : Expr := (Expr.app e11908 e7)
private abbrev e11958 : Expr := (Expr.app e11957 e5)
private abbrev e11959 : Expr := (Expr.app e771 e11958)
private abbrev e11960 : Expr := (Expr.lam e1 e11959)
private abbrev e11961 : Expr := (Expr.lam e11923 e11960)
private abbrev e11962 : Expr := (Expr.app e11961 e11915)
private abbrev e11963 : Expr := (Expr.app e11915 e5)
private abbrev e11964 : Expr := (Expr.app e11916 e5)
private abbrev e11965 : Expr := (Expr.app e11963 e11964)
private abbrev e11966 : Expr := (Expr.lam e1 e11965)
private abbrev e11967 : Expr := (Expr.app e11966 e4964)
private abbrev e11968 : Expr := (Expr.app e11915 e4964)
private abbrev e11969 : Expr := (Expr.app e11916 e4964)
private abbrev e11970 : Expr := (Expr.app e11968 e11969)
private abbrev e11624 : Expr := (Expr.app e1972 e4964)
private abbrev e11971 : Expr := (Expr.app e1976 e4964)
private abbrev e11972 : Expr := (Expr.lam e11624 e11971)
private abbrev e11973 : Expr := (Expr.app e11972 e11969)
private abbrev e11859 : Expr := (Expr.app e11784 e11858)
private abbrev e11974 : Expr := (Expr.pi e11687 e11783)
private abbrev e11694 : Expr := (Expr.app e11693 e5)
private abbrev e11785 : Expr := (Expr.app e11784 e11694)
private abbrev e11786 : Expr := (Expr.lam e11687 e11785)
private abbrev e11975 : Expr := (Expr.app e11781 e7)
private abbrev e11976 : Expr := (Expr.pi e11975 e761)
private abbrev e11977 : Expr := (Expr.pi e11687 e11976)
private abbrev e11978 : Expr := (Expr.lam e5244 e11977)
private abbrev e11979 : Expr := (Expr.app e11978 e5013)
private abbrev e11787 : Expr := (Expr.app e11780 e11786)
private abbrev e11980 : Expr := (Expr.app e2007 e6794)
private abbrev e11981 : Expr := (Expr.app e5243 e6794)
private abbrev e12002 : Expr := (Expr.pi e11981 e9)
private abbrev e11982 : Expr := (Expr.app e11771 e11981)
private abbrev e12003 : Expr := (Expr.pi e11816 e11981)
private abbrev e11983 : Expr := (Expr.app e5018 e6751)
private abbrev e11993 : Expr := (Expr.app e11983 e11823)
private abbrev e11994 : Expr := (Expr.app e11982 e11993)
private abbrev e11995 : Expr := (Expr.pi e11994 e761)
private abbrev e12004 : Expr := (Expr.fvar 5 e11994)
private abbrev e12005 : Expr := (Expr.pi e761 e11995)
private abbrev e11996 : Expr := (Expr.app e1370 e11995)
private abbrev e12006 : Expr := (Expr.app e2036 e6794)
private abbrev e12007 : Expr := (Expr.app e11877 e12006)
private abbrev e12008 : Expr := (Expr.app e1444 e12007)
private abbrev e12009 : Expr := (Expr.pi e11980 e12008)
private abbrev e11988 : Expr := (Expr.app e2038 e6794)
private abbrev e11999 : Expr := (Expr.fvar 5 e11980)
private abbrev e12000 : Expr := (Expr.app e11988 e11999)
private abbrev e12010 : Expr := (Expr.app e1978 e6794)
private abbrev e12011 : Expr := (Expr.app e1973 e6794)
private abbrev e12012 : Expr := (Expr.app e12011 e683)
private abbrev e12013 : Expr := (Expr.app e12012 e1976)
private abbrev e12014 : Expr := (Expr.app e11890 e6794)
private abbrev e12015 : Expr := (Expr.app e12014 e683)
private abbrev e12016 : Expr := (Expr.app e12015 e1976)
private abbrev e12017 : Expr := (Expr.app e11902 e6794)
private abbrev e12018 : Expr := (Expr.app e11898 e6794)
private abbrev e12019 : Expr := (Expr.lam e11619 e12018)
private abbrev e12020 : Expr := (Expr.lam e11617 e12019)
private abbrev e12021 : Expr := (Expr.app e12020 e683)
private abbrev e12022 : Expr := (Expr.app e11909 e6794)
private abbrev e12023 : Expr := (Expr.lam e11619 e12022)
private abbrev e12024 : Expr := (Expr.app e12023 e1976)
private abbrev e12025 : Expr := (Expr.app e11916 e6794)
private abbrev e12026 : Expr := (Expr.app e11947 e6751)
private abbrev e12027 : Expr := (Expr.app e11966 e6751)
private abbrev e12028 : Expr := (Expr.app e11915 e6751)
private abbrev e12029 : Expr := (Expr.app e11916 e6751)
private abbrev e12030 : Expr := (Expr.app e12028 e12029)
private abbrev e12031 : Expr := (Expr.app e1972 e6751)
private abbrev e12032 : Expr := (Expr.app e1976 e6751)
private abbrev e12033 : Expr := (Expr.lam e12031 e12032)
private abbrev e12034 : Expr := (Expr.app e12033 e12029)
private abbrev e12001 : Expr := (Expr.app e11996 e12000)
private abbrev e12035 : Expr := (Expr.pi e11980 e11995)
private abbrev e11989 : Expr := (Expr.app e11988 e5)
private abbrev e11997 : Expr := (Expr.app e11996 e11989)
private abbrev e11998 : Expr := (Expr.lam e11980 e11997)
private abbrev e11984 : Expr := (Expr.app e11983 e7)
private abbrev e11985 : Expr := (Expr.app e11982 e11984)
private abbrev e11986 : Expr := (Expr.pi e11985 e761)
private abbrev e12036 : Expr := (Expr.pi e11980 e11986)
private abbrev e12037 : Expr := (Expr.pi e11816 e12036)
private abbrev e11987 : Expr := (Expr.app e1370 e11986)
private abbrev e11990 : Expr := (Expr.app e11987 e11989)
private abbrev e11991 : Expr := (Expr.lam e11980 e11990)
private abbrev e11992 : Expr := (Expr.lam e11816 e11991)
private abbrev e2044 : Expr := (Expr.app e2007 e40)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e11698 : Expr := (Expr.app e5243 e38)
private abbrev e11788 : Expr := (Expr.app e11771 e11698)
private abbrev e11700 : Expr := (Expr.app e5018 e8)
private abbrev e11701 : Expr := (Expr.app e11700 e7)
private abbrev e11789 : Expr := (Expr.app e11788 e11701)
private abbrev e11790 : Expr := (Expr.pi e11789 e761)
private abbrev e12038 : Expr := (Expr.pi e2044 e11790)
private abbrev e12039 : Expr := (Expr.pi e5276 e12038)
private abbrev e12040 : Expr := (Expr.pi e1 e12039)
private abbrev e11791 : Expr := (Expr.app e1370 e11790)
private abbrev e2053 : Expr := (Expr.app e2038 e38)
private abbrev e2054 : Expr := (Expr.app e2053 e5)
private abbrev e11792 : Expr := (Expr.app e11791 e2054)
private abbrev e11793 : Expr := (Expr.lam e2044 e11792)
private abbrev e11794 : Expr := (Expr.lam e5276 e11793)
private abbrev e11795 : Expr := (Expr.lam e1 e11794)
private abbrev e12046 : Expr := (Expr.app e11982 e7)
private abbrev e12047 : Expr := (Expr.pi e12046 e761)
private abbrev e12048 : Expr := (Expr.pi e11980 e12047)
private abbrev e12049 : Expr := (Expr.lam e11981 e12048)
private abbrev e12041 : Expr := (Expr.app e11777 e6794)
private abbrev e12050 : Expr := (Expr.app e12049 e11993)
private abbrev e12045 : Expr := (Expr.app e12041 e11993)
private abbrev e12042 : Expr := (Expr.app e11983 e5)
private abbrev e12043 : Expr := (Expr.app e12041 e12042)
private abbrev e12044 : Expr := (Expr.pi e11816 e12043)
private abbrev e11796 : Expr := (Expr.app e11787 e11795)
private abbrev e4727 : Expr := (Expr.app e2007 e339)
private abbrev e12051 : Expr := (Expr.app e11771 e11843)
private abbrev e12052 : Expr := (Expr.app e12051 e7)
private abbrev e12053 : Expr := (Expr.pi e12052 e761)
private abbrev e12054 : Expr := (Expr.pi e4727 e12053)
private abbrev e12055 : Expr := (Expr.lam e11843 e12054)
private abbrev e12056 : Expr := (Expr.app e12055 e11768)
private abbrev e12057 : Expr := (Expr.app e12051 e11768)
private abbrev e12058 : Expr := (Expr.pi e12057 e761)
private abbrev e12059 : Expr := (Expr.pi e4727 e12058)
private abbrev e2060 : Expr := (Expr.app e1250 e339)
private abbrev e11797 : Expr := (Expr.app e11796 e2060)
private abbrev e12060 : Expr := (Expr.app e11675 e5)
private abbrev e12061 : Expr := (Expr.app e12060 e11673)
private abbrev e12062 : Expr := (Expr.app e12061 e5)
private abbrev e12063 : Expr := (Expr.pi e11673 e12062)
private abbrev e11711 : Expr := (Expr.app e1259 e11673)
private abbrev e12064 : Expr := (Expr.app e11771 e11673)
private abbrev e12065 : Expr := (Expr.app e12064 e11768)
private abbrev e11798 : Expr := (Expr.app e11711 e11768)
private abbrev e11799 : Expr := (Expr.app e11797 e11798)
private abbrev e11800 : Expr := (Expr.app e11770 e11799)
private abbrev e11732 : Expr := (Expr.app e11731 e5)
private abbrev e12066 : Expr := (Expr.pi e11673 e11732)
private abbrev e11733 : Expr := (Expr.app e2000 e11732)
private abbrev e11676 : Expr := (Expr.app e11675 e45)
private abbrev e11678 : Expr := (Expr.app e11676 e11677)
private abbrev e11679 : Expr := (Expr.app e11678 e7)
private abbrev e11680 : Expr := (Expr.pi e11679 e761)
private abbrev e11681 : Expr := (Expr.pi e2008 e11680)
private abbrev e11682 : Expr := (Expr.lam e5276 e11681)
private abbrev e11683 : Expr := (Expr.lam e1 e11682)
private abbrev e11684 : Expr := (Expr.app e11674 e11683)
private abbrev e11685 : Expr := (Expr.app e11684 e339)
private abbrev e11686 : Expr := (Expr.app e11685 e5)
private abbrev e11688 : Expr := (Expr.app e11675 e7)
private abbrev e11689 : Expr := (Expr.app e11688 e5244)
private abbrev e11690 : Expr := (Expr.app e11689 e5013)
private abbrev e11691 : Expr := (Expr.pi e11690 e761)
private abbrev e11692 : Expr := (Expr.app e1370 e11691)
private abbrev e11695 : Expr := (Expr.app e11692 e11694)
private abbrev e11696 : Expr := (Expr.lam e11687 e11695)
private abbrev e11697 : Expr := (Expr.app e11686 e11696)
private abbrev e11699 : Expr := (Expr.app e11676 e11698)
private abbrev e11702 : Expr := (Expr.app e11699 e11701)
private abbrev e11703 : Expr := (Expr.pi e11702 e761)
private abbrev e11704 : Expr := (Expr.app e1370 e11703)
private abbrev e11705 : Expr := (Expr.app e11704 e2054)
private abbrev e11706 : Expr := (Expr.lam e2044 e11705)
private abbrev e11707 : Expr := (Expr.lam e5276 e11706)
private abbrev e11708 : Expr := (Expr.lam e1 e11707)
private abbrev e11709 : Expr := (Expr.app e11697 e11708)
private abbrev e11710 : Expr := (Expr.app e11709 e2060)
private abbrev e11712 : Expr := (Expr.app e11711 e5)
private abbrev e11713 : Expr := (Expr.app e11710 e11712)
private abbrev e11734 : Expr := (Expr.app e11733 e11713)
private abbrev e11735 : Expr := (Expr.lam e11673 e11734)
private abbrev e11743 : Expr := (Expr.app e11742 e11735)
private abbrev e12067 : Expr := (Expr.fvar 5 e1)
private abbrev e12068 : Expr := (Expr.app e37 e12067)
private abbrev e12069 : Expr := (Expr.app e11432 e12068)
private abbrev e12075 : Expr := (Expr.app e11641 e12068)
private abbrev e12076 : Expr := (Expr.app e12075 e5)
private abbrev e12077 : Expr := (Expr.pi e12069 e12076)
private abbrev e12070 : Expr := (Expr.app e11666 e12067)
private abbrev e12073 : Expr := (Expr.fvar 6 e12069)
private abbrev e12078 : Expr := (Expr.app e12075 e12073)
private abbrev e12074 : Expr := (Expr.app e12070 e12073)
private abbrev e12071 : Expr := (Expr.app e12070 e5)
private abbrev e12072 : Expr := (Expr.lam e12069 e12071)
private abbrev e11750 : Expr := (Expr.app e11666 e7)
private abbrev e11751 : Expr := (Expr.app e11750 e5)
private abbrev e11752 : Expr := (Expr.lam e11632 e11751)
private abbrev e11753 : Expr := (Expr.lam e1 e11752)
private abbrev e12079 : Expr := (Expr.app e11728 e9207)
private abbrev e11754 : Expr := (Expr.app e11743 e11753)
private abbrev e11755 : Expr := (Expr.app e11754 e11656)
private abbrev e91 : Expr := (Expr.app e90 e5)
private abbrev e11717 : Expr := (Expr.lam e11632 e91)
private abbrev e11718 : Expr := (Expr.lam e1 e11717)
private abbrev e11744 : Expr := (Expr.app e11743 e11718)
private abbrev e11748 : Expr := (Expr.app e11744 e11656)
private abbrev e11749 : Expr := (Expr.lam e11645 e11748)
private abbrev e11745 : Expr := (Expr.app e11744 e7)
private abbrev e11746 : Expr := (Expr.lam e11645 e11745)
private abbrev e11747 : Expr := (Expr.lam e11651 e11746)
private abbrev e11730 : Expr := (Expr.app e11729 e8)
private abbrev e11736 : Expr := (Expr.app e11730 e11735)
private abbrev e11737 : Expr := (Expr.app e11736 e11718)
private abbrev e11738 : Expr := (Expr.app e11737 e7)
private abbrev e11739 : Expr := (Expr.lam e11645 e11738)
private abbrev e11740 : Expr := (Expr.lam e11433 e11739)
private abbrev e11741 : Expr := (Expr.lam e1 e11740)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e124 : Expr := (Expr.app e123 e5)
private abbrev e11669 : Expr := (Expr.pi e11433 e124)
private abbrev e11670 : Expr := (Expr.lam e1 e11669)
private abbrev e11671 : Expr := (Expr.app e475 e11670)
private abbrev e11672 : Expr := (Expr.app e11671 e8)
private abbrev e1447 : Expr := (Expr.app e50 e339)
private abbrev e2001 : Expr := (Expr.app e1447 e5)
private abbrev e2002 : Expr := (Expr.app e2000 e2001)
private abbrev e11714 : Expr := (Expr.app e2002 e11713)
private abbrev e11715 : Expr := (Expr.lam e11673 e11714)
private abbrev e11716 : Expr := (Expr.app e11672 e11715)
private abbrev e11719 : Expr := (Expr.app e11716 e11718)
private abbrev e11720 : Expr := (Expr.app e11719 e7)
private abbrev e11721 : Expr := (Expr.lam e11634 e11720)
private abbrev e11722 : Expr := (Expr.lam e11433 e11721)
private abbrev e11723 : Expr := (Expr.lam e1 e11722)
private abbrev e11724 : Expr := (Expr.lam e11631 e11723)
private abbrev e1993 : Expr := (Expr.app e1909 e69)
private abbrev e1994 : Expr := (Expr.app e1993 e5)
private abbrev e1995 : Expr := (Expr.pi e1994 e124)
private abbrev e1996 : Expr := (Expr.lam e1 e1995)
private abbrev e1997 : Expr := (Expr.app e475 e1996)
private abbrev e1998 : Expr := (Expr.app e1997 e8)
private abbrev e1999 : Expr := (Expr.app e1983 e339)
private abbrev e1125 : Expr := (Expr.app e37 e69)
private abbrev e2004 : Expr := (Expr.app e2003 e1125)
private abbrev e1128 : Expr := (Expr.app e37 e97)
private abbrev e2005 : Expr := (Expr.app e30 e1128)
private abbrev e2006 : Expr := (Expr.app e2005 e5)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e2009 : Expr := (Expr.app e1909 e159)
private abbrev e2010 : Expr := (Expr.app e2009 e339)
private abbrev e2011 : Expr := (Expr.app e846 e2010)
private abbrev e2012 : Expr := (Expr.app e2011 e45)
private abbrev e1101 : Expr := (Expr.app e37 e159)
private abbrev e2013 : Expr := (Expr.app e30 e1101)
private abbrev e2014 : Expr := (Expr.app e2013 e8)
private abbrev e2015 : Expr := (Expr.app e2012 e2014)
private abbrev e2016 : Expr := (Expr.app e2015 e7)
private abbrev e2017 : Expr := (Expr.pi e2016 e761)
private abbrev e2018 : Expr := (Expr.pi e2008 e2017)
private abbrev e2019 : Expr := (Expr.lam e2006 e2018)
private abbrev e2020 : Expr := (Expr.lam e1 e2019)
private abbrev e2021 : Expr := (Expr.app e2004 e2020)
private abbrev e2022 : Expr := (Expr.app e2021 e339)
private abbrev e2023 : Expr := (Expr.app e2022 e5)
private abbrev e2024 : Expr := (Expr.app e2007 e1125)
private abbrev e2025 : Expr := (Expr.app e1909 e97)
private abbrev e2026 : Expr := (Expr.app e2025 e339)
private abbrev e2027 : Expr := (Expr.app e846 e2026)
private abbrev e2028 : Expr := (Expr.app e2027 e7)
private abbrev e2029 : Expr := (Expr.app e2005 e1128)
private abbrev e2030 : Expr := (Expr.app e2028 e2029)
private abbrev e2031 : Expr := (Expr.app e135 e1128)
private abbrev e2032 : Expr := (Expr.app e2030 e2031)
private abbrev e2033 : Expr := (Expr.pi e2032 e761)
private abbrev e2034 : Expr := (Expr.app e1370 e2033)
private abbrev e2039 : Expr := (Expr.app e2038 e1128)
private abbrev e2040 : Expr := (Expr.app e2039 e5)
private abbrev e2041 : Expr := (Expr.app e2034 e2040)
private abbrev e2042 : Expr := (Expr.lam e2024 e2041)
private abbrev e2043 : Expr := (Expr.app e2023 e2042)
private abbrev e2045 : Expr := (Expr.app e2013 e38)
private abbrev e2046 : Expr := (Expr.app e2012 e2045)
private abbrev e2047 : Expr := (Expr.app e179 e1101)
private abbrev e2048 : Expr := (Expr.app e2047 e8)
private abbrev e2049 : Expr := (Expr.app e2048 e7)
private abbrev e2050 : Expr := (Expr.app e2046 e2049)
private abbrev e2051 : Expr := (Expr.pi e2050 e761)
private abbrev e2052 : Expr := (Expr.app e1370 e2051)
private abbrev e2055 : Expr := (Expr.app e2052 e2054)
private abbrev e2056 : Expr := (Expr.lam e2044 e2055)
private abbrev e2057 : Expr := (Expr.lam e2006 e2056)
private abbrev e2058 : Expr := (Expr.lam e1 e2057)
private abbrev e2059 : Expr := (Expr.app e2043 e2058)
private abbrev e2061 : Expr := (Expr.app e2059 e2060)
private abbrev e2062 : Expr := (Expr.app e1993 e339)
private abbrev e2063 : Expr := (Expr.app e1259 e2062)
private abbrev e2064 : Expr := (Expr.app e2063 e5)
private abbrev e2065 : Expr := (Expr.app e2061 e2064)
private abbrev e2066 : Expr := (Expr.app e2002 e2065)
private abbrev e2067 : Expr := (Expr.lam e1999 e2066)
private abbrev e2068 : Expr := (Expr.app e1998 e2067)
private abbrev e2069 : Expr := (Expr.app e1993 e445)
private abbrev e2070 : Expr := (Expr.lam e2069 e91)
private abbrev e2071 : Expr := (Expr.lam e1 e2070)
private abbrev e2072 : Expr := (Expr.app e2068 e2071)
private abbrev e2073 : Expr := (Expr.app e2072 e7)
private abbrev e2074 : Expr := (Expr.lam e1987 e2073)
private abbrev e2075 : Expr := (Expr.lam e1982 e2074)
private abbrev e2076 : Expr := (Expr.lam e1 e2075)
private abbrev e2077 : Expr := (Expr.lam e1980 e2076)
private abbrev e2078 : Expr := (Expr.lam e1 e2077)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c6 : G.1.constType 65 0 e29 0
  c7 : G.1.constType 2 0 e36 0
  c12 : G.1.constType 66 0 e134 0
  c14 : G.1.constType 67 0 e178 0
  c29 : G.1.constType 1 0 e1 0
  c37 : G.1.constType 11 1 e462 0
  c43 : G.1.constType 170 1 e575 0
  c55 : G.1.constType 153 0 e9 0
  c59 : G.1.constType 173 1 e845 0
  c64 : G.1.constType 171 1 e1248 0
  c65 : G.1.constType 174 1 e1258 0
  c71 : G.1.constType 156 1 e1369 0
  c73 : G.1.constType 192 1 e1524 0
  c76 : G.1.constType 26 0 e580 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c100 : G.1.constType 70 0 e29 0
  c101 : G.1.constType 69 0 e1936 0
  c103 : G.1.constType 179 0 e36 0
  v37 : G.1.constValue 11 e474 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  v100 : G.1.constValue 70 e1905 0
  v103 : G.1.constValue 179 e1978 0
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain55 : G.1.natOpClass 153 = 0
  elim55 : G.1.eliminator 153 = false
  plain59 : G.1.natOpClass 173 = 0
  elim59 : G.1.eliminator 173 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  plain103 : G.1.natOpClass 179 = 0
  elim103 : G.1.eliminator 179 = false
  bool : NatReflectsReduction.BoolColumns G
  lt : NatWitnessLT.Slots G
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  boolFalse : G.1.constType 16 0 BoolWitness.choice 0
  boolAddrFalse : G.1.boolCtorAddress 16 = some false
  class7 : G.1.natOpClass 2 = 15
  class59 : G.1.natOpClass 173 = 0
  class76 : G.1.natOpClass 26 = 8
  elimSucc : G.1.eliminator 2 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h750 (s : Reads G) : Core.Check G.1 G.2 e135 e134 :=
  baseFull (.check_const 66 0 0 [] e134 e134 rfl s.c12 (by lv) ⟨by decide, by decide⟩)

private theorem h756 (s : Reads G) : Core.Check G.1 G.2 e5013 e5244 :=
  baseFull (.check_app e135 e4967 e134 e1 e133 e1 e5244 (h750 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h818 (s : Reads G) : Core.Check G.1 G.2 e30 e29 :=
  baseFull (.check_const 65 0 0 [] e29 e29 rfl s.c6 (by lv) ⟨by decide, by decide⟩)

private theorem h842 (s : Reads G) : Core.Check G.1 G.2 e179 e178 :=
  baseFull (.check_const 67 0 0 [] e178 e178 rfl s.c14 (by lv) ⟨by decide, by decide⟩)

private theorem h856 (s : Reads G) : Core.Check G.1 G.2 e5018 e5279 :=
  baseFull (.check_app e179 e4967 e178 e1 e177 e1 e5279 (h842 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e177 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h2467 (s : Reads G) : Core.Check G.1 G.2 e576 e5950 :=
  baseFull (.check_const 170 1 0 [(Level.succ Level.zero)] e575 e5950 rfl s.c43 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2913 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4964 true :=
  baseFull (.stuck_fvar e4964 e1 0 [] (by decide) (Spine.spine_head e4964 (fun _ _ h => nomatch h)))

private theorem h2914 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e4967 false :=
  baseFull (.stuck_succ 2 e4964 e4964 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h2913 s))

private theorem h2915 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e4967 e4964 :=
  baseFull (.nat_safe_stuck e37 e4964 (h2914 s) ⟨by decide, by decide⟩)

private theorem h4270 (s : Reads G) : Core.Check G.1 G.2 e256 e2 :=
  baseFull (.check_sort (Level.param 0) ⟨by decide, by decide⟩)

private theorem h4331 (s : Reads G) : Core.Check G.1 G.2 e761 e9 :=
  baseFull (.check_const 153 0 0 [] e9 e9 rfl s.c55 (by lv) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h4799 (s : Reads G) : Core.Check G.1 G.2 e6794 e1 :=
  baseFull (.check_app e37 e6751 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6534 (s : Reads G) : Core.Check G.1 G.2 e839 e29 :=
  baseFull (.check_app e576 e1 e5950 e0 e22 e0 e29 (h2467 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e22 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h6543 (s : Reads G) : Core.Check G.1 G.2 e846 e7671 :=
  baseFull (.check_const 173 1 0 [Level.zero] e845 e7671 rfl s.c59 (by lv) ⟨by decide, by decide⟩)

private theorem h9461 (s : Reads G) : Core.Check G.1 G.2 e1249 e8810 :=
  baseFull (.check_const 171 1 0 [(Level.succ Level.zero)] e1248 e8810 rfl s.c64 (by lv) ⟨by decide, by decide⟩)

private theorem h9467 (s : Reads G) : Core.Check G.1 G.2 e1250 e8811 :=
  baseFull (.check_app e1249 e1 e8810 e0 e8809 e0 e8811 (h9461 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e8809 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h9480 (s : Reads G) : Core.Check G.1 G.2 e1259 e8817 :=
  baseFull (.check_const 174 1 0 [Level.zero] e1258 e8817 rfl s.c65 (by lv) ⟨by decide, by decide⟩)

private theorem h10880 (s : Reads G) : Core.Check G.1 G.2 e9207 e1 :=
  baseFull (.check_app e37 e5965 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h11162 (s : Reads G) : Core.Check G.1 G.2 e339 e1 :=
  baseFull (.check_const 1 0 0 [] e1 e1 rfl s.c29 (by lv) ⟨by decide, by decide⟩)

private theorem h11514 (s : Reads G) : Core.Check G.1 G.2 e1370 e9472 :=
  baseFull (.check_const 156 1 0 [Level.zero] e1369 e9472 rfl s.c71 (by lv) ⟨by decide, by decide⟩)

private theorem h11741 (s : Reads G) : Core.Check G.1 G.2 e1525 e9547 :=
  baseFull (.check_const 192 1 0 [(Level.succ Level.zero)] e1524 e9547 rfl s.c73 (by lv) ⟨by decide, by decide⟩)

private theorem h12555 (s : Reads G) : Core.Red G.1 G.2 e9888 e9894 :=
  baseFull (.red_beta e9815 e9877 e1440 e9894 (by exact plugCorrect [e1440] rfl e9877 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12556 (s : Reads G) : Core.Red G.1 G.2 e9889 e9895 :=
  baseFull (.red_app e9888 e9894 e761 (h12555 s) ⟨by decide, by decide⟩)

private theorem h12561 (s : Reads G) : Core.Red G.1 G.2 e9895 e9896 :=
  baseFull (.red_beta e9891 e9893 e761 e9896 (by exact plugCorrect [e761] rfl e9893 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12562 (s : Reads G) : Core.Red G.1 G.2 e9889 e9896 :=
  baseFull (.red_trans e9889 e9895 e9896 (h12556 s) (h12561 s) ⟨by decide, by decide⟩)

private theorem h12563 (s : Reads G) : Core.Red G.1 G.2 e9890 e9897 :=
  baseFull (.red_app e9889 e9896 e1443 (h12562 s) ⟨by decide, by decide⟩)

private theorem h12565 (s : Reads G) : Core.Red G.1 G.2 e9897 e761 :=
  baseFull (.red_beta e9892 e761 e1443 e761 (by exact plugCorrect [e1443] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h12566 (s : Reads G) : Core.Red G.1 G.2 e9890 e761 :=
  baseFull (.red_trans e9890 e9897 e761 (h12563 s) (h12565 s) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16706 (s : Reads G) : Core.Check G.1 G.2 e11436 e9 :=
  baseFull (.check_app e11432 e4972 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h16776 (s : Reads G) : Core.Red G.1 G.2 e1906 e1905 :=
  baseFull (.red_delta 70 0 0 [] e1905 e29 e1905 rfl s.plain100 s.elim100 s.v100 s.c100 (by lv) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e11469 e11471 :=
  baseFull (.red_app e1906 e1905 e4964 (h16776 s) ⟨by decide, by decide⟩)

private theorem h16782 (s : Reads G) : Core.Red G.1 G.2 e11471 e11473 :=
  baseFull (.red_beta e1 e1904 e4964 e11473 (by exact plugCorrect [e4964] rfl e1904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17274 (s : Reads G) : Core.Check G.1 G.2 e11639 e2 :=
  baseFull (.check_pi e11436 e256 e256 e9 e2 2 Level.zero (Level.succ (Level.param 0)) (Level.succ (Level.param 0)) (by decide) (by exact plugCorrect [e11640] rfl e256 0 (by decide)) (h16706 s) (.inl rfl) (h4270 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17275 (s : Reads G) : Core.Check G.1 G.2 e11631 e10755 :=
  baseFull (.check_pi e1 e11630 e11639 e0 e2 1 (Level.succ Level.zero) (Level.succ (Level.param 0)) (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e4972] rfl e11630 0 (by decide)) (h1 s) (.inl rfl) (h17274 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17305 (s : Reads G) : Core.Check G.1 G.2 e11651 e9 :=
  baseFull (.check_app e11432 e5965 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17318 (s : Reads G) : Core.Check G.1 G.2 e11659 e9 :=
  baseFull (.check_app e11432 e9207 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17323 (s : Reads G) : Core.Check G.1 G.2 e11641 e11631 :=
  baseFull (.check_fvar 1 e11631 ⟨by decide, by decide⟩)

private theorem h17328 (s : Reads G) : Core.Check G.1 G.2 e11660 e11665 :=
  baseFull (.check_app e11641 e9207 e11631 e1 e11630 e1 e11665 (h17323 s) (.inl rfl) (h10880 s) (fun h => (h rfl).elim) (by exact plugCorrect [e9207] rfl e11630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17329 (s : Reads G) : Core.Check G.1 G.2 e11663 e11659 :=
  baseFull (.check_fvar 3 e11659 ⟨by decide, by decide⟩)

private theorem h17331 (s : Reads G) : Core.Check G.1 G.2 e11664 e256 :=
  baseFull (.check_app e11660 e11663 e11665 e11659 e256 e11659 e256 (h17328 s) (.inl rfl) (h17329 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11663] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17332 (s : Reads G) : Core.Check G.1 G.2 e11662 e256 :=
  baseFull (.check_pi e11659 e11661 e11664 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e11663] rfl e11661 0 (by decide)) (h17318 s) (.inl rfl) (h17331 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17333 (s : Reads G) : Core.Check G.1 G.2 e11645 e256 :=
  baseFull (.check_pi e1 e11644 e11662 e0 e256 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e5965] rfl e11644 0 (by decide)) (h1 s) (.inl rfl) (h17332 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17337 (s : Reads G) : Core.Check G.1 G.2 e11652 e11667 :=
  baseFull (.check_app e11641 e5965 e11631 e1 e11630 e1 e11667 (h17323 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e11630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17338 (s : Reads G) : Core.Check G.1 G.2 e11656 e11651 :=
  baseFull (.check_fvar 3 e11651 ⟨by decide, by decide⟩)

private theorem h17340 (s : Reads G) : Core.Check G.1 G.2 e11657 e256 :=
  baseFull (.check_app e11652 e11656 e11667 e11651 e256 e11651 e256 (h17337 s) (.inl rfl) (h17338 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11656] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17341 (s : Reads G) : Core.Check G.1 G.2 e11658 e256 :=
  baseFull (.check_pi e11645 e11657 e11657 e256 e256 4 (Level.param 0) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e11666] rfl e11657 0 (by decide)) (h17333 s) (.inl rfl) (h17340 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17342 (s : Reads G) : Core.Check G.1 G.2 e11655 e256 :=
  baseFull (.check_pi e11651 e11654 e11658 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e11656] rfl e11654 0 (by decide)) (h17305 s) (.inl rfl) (h17341 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17343 (s : Reads G) : Core.Check G.1 G.2 e11650 e256 :=
  baseFull (.check_pi e1 e11649 e11655 e0 e256 2 (Level.succ Level.zero) (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e5965] rfl e11649 0 (by decide)) (h1 s) (.inl rfl) (h17342 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17347 (s : Reads G) : Core.Check G.1 G.2 e11638 e11668 :=
  baseFull (.check_pi e11631 e11637 e11650 e10755 e256 1 (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (by decide) (by exact plugCorrect [e11641] rfl e11637 0 (by decide)) (h17275 s) (.inl rfl) (h17343 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17349 (s : Reads G) : Core.Check G.1 G.2 e1992 e11668 :=
  baseFull (.check_pi e1 e1991 e11638 e0 e11668 0 (Level.succ Level.zero) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0)) (by decide) (by exact plugCorrect [e4964] rfl e1991 0 (by decide)) (h1 s) (.inl rfl) (h17347 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17511 (s : Reads G) : Core.Check G.1 G.2 e475 e462 :=
  baseFull (.check_const 11 1 0 [(Level.param 0)] e462 e462 rfl s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h17518 (s : Reads G) : Core.Check G.1 G.2 e11757 e256 :=
  baseFull (.check_pi e11651 e11756 e11657 e9 e256 3 Level.zero (Level.param 0) (Level.param 0) (by decide) (by exact plugCorrect [e11656] rfl e11756 0 (by decide)) (h17305 s) (.inl rfl) (h17340 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17520 (s : Reads G) : Core.Check G.1 G.2 e11728 e335 :=
  baseFull (.check_lam e1 e11727 e11757 e256 e256 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e11727 0 (by decide)) (h1 s) (.inl rfl) (h17518 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17536 (s : Reads G) : Core.Check G.1 G.2 e11729 e11764 :=
  baseFull (.check_app e475 e11728 e462 e335 e461 e335 e11764 (h17511 s) (.inl rfl) (h17520 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11728] rfl e461 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17543 (s : Reads G) : Core.Check G.1 G.2 e11742 e11767 :=
  baseFull (.check_app e11729 e5965 e11764 e1 e11763 e1 e11767 (h17536 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e11763 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17545 (s : Reads G) : Core.Check G.1 G.2 e11673 e9 :=
  baseFull (.check_app e11432 e339 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17610 (s : Reads G) : Core.Check G.1 G.2 e2000 e1369 :=
  baseFull (.check_const 156 1 0 [(Level.param 0)] e1369 e1369 rfl s.c71 (by lv) ⟨by decide, by decide⟩)

private theorem h17615 (s : Reads G) : Core.Check G.1 G.2 e11731 e11801 :=
  baseFull (.check_app e11641 e339 e11631 e1 e11630 e1 e11801 (h17323 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e11630 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17616 (s : Reads G) : Core.Check G.1 G.2 e11768 e11673 :=
  baseFull (.check_fvar 2 e11673 ⟨by decide, by decide⟩)

private theorem h17618 (s : Reads G) : Core.Check G.1 G.2 e11769 e256 :=
  baseFull (.check_app e11731 e11768 e11801 e11673 e256 e11673 e256 (h17615 s) (.inl rfl) (h17616 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11768] rfl e256 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17623 (s : Reads G) : Core.Check G.1 G.2 e11770 e11802 :=
  baseFull (.check_app e2000 e11769 e1369 e256 e1368 e256 e11802 (h17610 s) (.inl rfl) (h17618 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11769] rfl e1368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17625 (s : Reads G) : Core.Check G.1 G.2 e2003 e1936 :=
  baseFull (.check_const 69 0 0 [] e1936 e1936 rfl s.c101 (by lv) ⟨by decide, by decide⟩)

private theorem h17656 (s : Reads G) : Core.Check G.1 G.2 e11674 e11815 :=
  baseFull (.check_app e2003 e4967 e1936 e1 e1935 e1 e11815 (h17625 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e1935 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17670 (s : Reads G) : Core.Check G.1 G.2 e5243 e28 :=
  baseFull (.check_app e30 e4967 e29 e1 e28 e1 e28 (h818 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17671 (s : Reads G) : Core.Check G.1 G.2 e11816 e9 :=
  baseFull (.check_app e5243 e6751 e28 e1 e9 e1 e9 (h17670 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17681 (s : Reads G) : Core.Check G.1 G.2 e2007 e28 :=
  baseFull (.check_app e839 e339 e29 e1 e28 e1 e28 (h6534 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17682 (s : Reads G) : Core.Check G.1 G.2 e11817 e9 :=
  baseFull (.check_app e2007 e6751 e28 e1 e9 e1 e9 (h17681 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17688 (s : Reads G) : Core.Check G.1 G.2 e11675 e11828 :=
  baseFull (.check_app e846 e11673 e7671 e9 e7670 e9 e11828 (h6543 s) (.inl rfl) (h17545 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11673] rfl e7670 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17690 (s : Reads G) : Core.Check G.1 G.2 e11771 e7669 :=
  baseFull (.check_app e11675 e11768 e11828 e11673 e7669 e11673 e7669 (h17688 s) (.inl rfl) (h17616 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11768] rfl e7669 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17695 (s : Reads G) : Core.Check G.1 G.2 e11818 e11829 :=
  baseFull (.check_app e11771 e11816 e7669 e9 e842 e9 e11829 (h17690 s) (.inl rfl) (h17671 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11816] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17696 (s : Reads G) : Core.Check G.1 G.2 e11823 e11816 :=
  baseFull (.check_fvar 4 e11816 ⟨by decide, by decide⟩)

private theorem h17698 (s : Reads G) : Core.Check G.1 G.2 e11824 e9 :=
  baseFull (.check_app e11818 e11823 e11829 e11816 e9 e11816 e9 (h17695 s) (.inl rfl) (h17696 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11823] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17700 (s : Reads G) : Core.Check G.1 G.2 e11825 e9 :=
  baseFull (.check_pi e11824 e761 e761 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e11830] rfl e761 0 (by decide)) (h17698 s) (.inl rfl) (h4331 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17701 (s : Reads G) : Core.Check G.1 G.2 e11826 e9 :=
  baseFull (.check_pi e11817 e11825 e11825 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e11827] rfl e11825 0 (by decide)) (h17682 s) (.inl rfl) (h17700 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17703 (s : Reads G) : Core.Check G.1 G.2 e11822 e11829 :=
  baseFull (.check_lam e11816 e11821 e11826 e9 e9 e9 4 Level.zero (by decide) (by exact plugCorrect [e11823] rfl e11821 0 (by decide)) (h17671 s) (.inl rfl) (h17701 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17708 (s : Reads G) : Core.Check G.1 G.2 e11777 e11804 :=
  baseFull (.check_lam e1 e11776 e11822 e11829 e11803 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e11776 0 (by decide)) (h1 s) (.inl rfl) (h17703 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h17735 (s : Reads G) : Core.Check G.1 G.2 e11778 e11842 :=
  baseFull (.check_app e11674 e11777 e11815 e11804 e11814 e11804 e11842 (h17656 s) (.inl rfl) (h17708 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11777] rfl e11814 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17746 (s : Reads G) : Core.Check G.1 G.2 e11779 e11848 :=
  baseFull (.check_app e11778 e339 e11842 e1 e11841 e1 e11848 (h17735 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e11841 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17747 (s : Reads G) : Core.Red G.1 G.2 e11673 e11849 :=
  baseFull (.red_app e11432 e11460 e339 (h16750 s) ⟨by decide, by decide⟩)

private theorem h17748 (s : Reads G) : Core.Red G.1 G.2 e11849 e11850 :=
  baseFull (.red_app e11460 e11465 e339 (h16761 s) ⟨by decide, by decide⟩)

private theorem h17749 (s : Reads G) : Core.Red G.1 G.2 e11850 e11851 :=
  baseFull (.red_app e11465 e11469 e339 (h16773 s) ⟨by decide, by decide⟩)

private theorem h17750 (s : Reads G) : Core.Red G.1 G.2 e11851 e11852 :=
  baseFull (.red_app e11469 e11471 e339 (h16777 s) ⟨by decide, by decide⟩)

private theorem h17751 (s : Reads G) : Core.Red G.1 G.2 e11852 e11853 :=
  baseFull (.red_app e11471 e11473 e339 (h16782 s) ⟨by decide, by decide⟩)

private theorem h17752 (s : Reads G) : Core.Red G.1 G.2 e11853 e11843 :=
  baseFull (.red_beta e1 e5276 e339 e11843 (by exact plugCorrect [e339] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17753 (s : Reads G) : Core.Red G.1 G.2 e11852 e11843 :=
  baseFull (.red_trans e11852 e11853 e11843 (h17751 s) (h17752 s) ⟨by decide, by decide⟩)

private theorem h17756 (s : Reads G) : Core.DefEq G.1 G.2 e11852 e11843 true :=
  baseFull (.defeq_red e11852 e11843 e11843 true true false (h17753 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e339]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17757 (s : Reads G) : Core.DefEq G.1 G.2 e11851 e11843 true :=
  baseFull (.defeq_red e11851 e11852 e11843 true true true (h17750 s) (fun _ => h17756 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17758 (s : Reads G) : Core.DefEq G.1 G.2 e11850 e11843 true :=
  baseFull (.defeq_red e11850 e11851 e11843 true true true (h17749 s) (fun _ => h17757 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17759 (s : Reads G) : Core.DefEq G.1 G.2 e11849 e11843 true :=
  baseFull (.defeq_red e11849 e11850 e11843 true true true (h17748 s) (fun _ => h17758 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17760 (s : Reads G) : Core.DefEq G.1 G.2 e11673 e11843 true :=
  baseFull (.defeq_red e11673 e11849 e11843 true true true (h17747 s) (fun _ => h17759 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h17768 (s : Reads G) : Core.Check G.1 G.2 e11780 e11856 :=
  baseFull (.check_app e11779 e11768 e11848 e11843 e11847 e11673 e11856 (h17746 s) (.inl rfl) (h17616 s) (fun _ => h17760 s) (by exact plugCorrect [e11768] rfl e11847 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17770 (s : Reads G) : Core.Check G.1 G.2 e11687 e9 :=
  baseFull (.check_app e2007 e4967 e28 e1 e9 e1 e9 (h17681 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17777 (s : Reads G) : Core.Check G.1 G.2 e5244 e9 :=
  baseFull (.check_app e5243 e4967 e28 e1 e9 e1 e9 (h17670 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17782 (s : Reads G) : Core.Check G.1 G.2 e11781 e11860 :=
  baseFull (.check_app e11771 e5244 e7669 e9 e842 e9 e11860 (h17690 s) (.inl rfl) (h17777 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5244] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17784 (s : Reads G) : Core.Check G.1 G.2 e11782 e9 :=
  baseFull (.check_app e11781 e5013 e11860 e5244 e9 e5244 e9 (h17782 s) (.inl rfl) (h756 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5013] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17786 (s : Reads G) : Core.Check G.1 G.2 e11783 e9 :=
  baseFull (.check_pi e11782 e761 e761 e9 e9 3 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e11861] rfl e761 0 (by decide)) (h17784 s) (.inl rfl) (h4331 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h17791 (s : Reads G) : Core.Check G.1 G.2 e11784 e11862 :=
  baseFull (.check_app e1370 e11783 e9472 e9 e1368 e9 e11862 (h11514 s) (.inl rfl) (h17786 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11783] rfl e1368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17799 (s : Reads G) : Core.Check G.1 G.2 e2035 e11866 :=
  baseFull (.check_app e1525 e1 e9547 e0 e9546 e0 e11866 (h11741 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e9546 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17800 (s : Reads G) : Core.Check G.1 G.2 e2036 e36 :=
  baseFull (.check_const 179 0 0 [] e36 e36 rfl s.c103 (by lv) ⟨by decide, by decide⟩)

private theorem h17818 (s : Reads G) : Core.Check G.1 G.2 e2037 e11874 :=
  baseFull (.check_app e2035 e2036 e11866 e36 e11865 e36 e11874 (h17799 s) (.inl rfl) (h17800 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2036] rfl e11865 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17832 (s : Reads G) : Core.Check G.1 G.2 e2038 e11881 :=
  baseFull (.check_app e2037 e339 e11874 e1 e11873 e1 e11881 (h17818 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e11873 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17842 (s : Reads G) : Core.Check G.1 G.2 e11693 e11885 :=
  baseFull (.check_app e2038 e4967 e11881 e1 e11880 e1 e11885 (h17832 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e11880 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17843 (s : Reads G) : Core.Check G.1 G.2 e11857 e11687 :=
  baseFull (.check_fvar 3 e11687 ⟨by decide, by decide⟩)

private theorem h17845 (s : Reads G) : Core.Check G.1 G.2 e11858 e11884 :=
  baseFull (.check_app e11693 e11857 e11885 e11687 e11884 e11687 e11884 (h17842 s) (.inl rfl) (h17843 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11857] rfl e11884 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17847 (s : Reads G) : Core.Red G.1 G.2 e2036 e1978 :=
  baseFull (.red_delta 179 0 0 [] e1978 e36 e1978 rfl s.plain103 s.elim103 s.v103 s.c103 (by lv) ⟨by decide, by decide⟩)

private theorem h17848 (s : Reads G) : Core.Red G.1 G.2 e11876 e11886 :=
  baseFull (.red_app e2036 e1978 e339 (h17847 s) ⟨by decide, by decide⟩)

private theorem h17855 (s : Reads G) : Core.Red G.1 G.2 e11886 e11889 :=
  baseFull (.red_beta e1 e1977 e339 e11889 (by exact plugCorrect [e339] rfl e1977 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17856 (s : Reads G) : Core.Red G.1 G.2 e1973 e11890 :=
  baseFull (.red_app e1971 e5698 e1972 (h1765 s) ⟨by decide, by decide⟩)

private theorem h17857 (s : Reads G) : Core.Red G.1 G.2 e11887 e11891 :=
  baseFull (.red_app e1973 e11890 e339 (h17856 s) ⟨by decide, by decide⟩)

private theorem h17858 (s : Reads G) : Core.Red G.1 G.2 e11888 e11892 :=
  baseFull (.red_app e11887 e11891 e683 (h17857 s) ⟨by decide, by decide⟩)

private theorem h17859 (s : Reads G) : Core.Red G.1 G.2 e11889 e11893 :=
  baseFull (.red_app e11888 e11892 e1976 (h17858 s) ⟨by decide, by decide⟩)

private theorem h17876 (s : Reads G) : Core.Red G.1 G.2 e11890 e11902 :=
  baseFull (.red_beta e5415 e5697 e1972 e11902 (by exact plugCorrect [e1972] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17877 (s : Reads G) : Core.Red G.1 G.2 e11891 e11903 :=
  baseFull (.red_app e11890 e11902 e339 (h17876 s) ⟨by decide, by decide⟩)

private theorem h17884 (s : Reads G) : Core.Red G.1 G.2 e11903 e11906 :=
  baseFull (.red_beta e1 e11901 e339 e11906 (by exact plugCorrect [e339] rfl e11901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17885 (s : Reads G) : Core.Red G.1 G.2 e11891 e11906 :=
  baseFull (.red_trans e11891 e11903 e11906 (h17877 s) (h17884 s) ⟨by decide, by decide⟩)

private theorem h17886 (s : Reads G) : Core.Red G.1 G.2 e11892 e11907 :=
  baseFull (.red_app e11891 e11906 e683 (h17885 s) ⟨by decide, by decide⟩)

private theorem h17895 (s : Reads G) : Core.Red G.1 G.2 e11907 e11911 :=
  baseFull (.red_beta e11617 e11905 e683 e11911 (by exact plugCorrect [e683] rfl e11905 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17896 (s : Reads G) : Core.Red G.1 G.2 e11892 e11911 :=
  baseFull (.red_trans e11892 e11907 e11911 (h17886 s) (h17895 s) ⟨by decide, by decide⟩)

private theorem h17897 (s : Reads G) : Core.Red G.1 G.2 e11893 e11912 :=
  baseFull (.red_app e11892 e11911 e1976 (h17896 s) ⟨by decide, by decide⟩)

private theorem h17910 (s : Reads G) : Core.Red G.1 G.2 e11912 e11917 :=
  baseFull (.red_beta e11619 e11910 e1976 e11917 (by exact plugCorrect [e1976] rfl e11910 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17921 (s : Reads G) : Core.Red G.1 G.2 e11917 e11920 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e1972) (z := e683) (s := e11915) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h17936 (s : Reads G) : Core.Red G.1 G.2 e11918 e11925 :=
  baseFull (.red_beta e5415 e5777 e1972 e11925 (by exact plugCorrect [e1972] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17937 (s : Reads G) : Core.Red G.1 G.2 e11919 e11926 :=
  baseFull (.red_app e11918 e11925 e683 (h17936 s) ⟨by decide, by decide⟩)

private theorem h17940 (s : Reads G) : Core.Red G.1 G.2 e11926 e11927 :=
  baseFull (.red_beta e11617 e11924 e683 e11927 (by exact plugCorrect [e683] rfl e11924 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17941 (s : Reads G) : Core.Red G.1 G.2 e11919 e11927 :=
  baseFull (.red_trans e11919 e11926 e11927 (h17937 s) (h17940 s) ⟨by decide, by decide⟩)

private theorem h17942 (s : Reads G) : Core.Red G.1 G.2 e11920 e11928 :=
  baseFull (.red_app e11919 e11927 e11915 (h17941 s) ⟨by decide, by decide⟩)

private theorem h17944 (s : Reads G) : Core.Red G.1 G.2 e11928 e683 :=
  baseFull (.red_beta e11923 e683 e11915 e683 (by exact plugCorrect [e11915] rfl e683 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17945 (s : Reads G) : Core.Red G.1 G.2 e11920 e683 :=
  baseFull (.red_trans e11920 e11928 e683 (h17942 s) (h17944 s) ⟨by decide, by decide⟩)

private theorem h17946 (s : Reads G) : Core.Red G.1 G.2 e11917 e683 :=
  baseFull (.red_trans e11917 e11920 e683 (h17921 s) (h17945 s) ⟨by decide, by decide⟩)

private theorem h17947 (s : Reads G) : Core.Red G.1 G.2 e11912 e683 :=
  baseFull (.red_trans e11912 e11917 e683 (h17910 s) (h17946 s) ⟨by decide, by decide⟩)

private theorem h17948 (s : Reads G) : Core.Red G.1 G.2 e11893 e683 :=
  baseFull (.red_trans e11893 e11912 e683 (h17897 s) (h17947 s) ⟨by decide, by decide⟩)

private theorem h17949 (s : Reads G) : Core.Red G.1 G.2 e11889 e683 :=
  baseFull (.red_trans e11889 e11893 e683 (h17859 s) (h17948 s) ⟨by decide, by decide⟩)

private theorem h17950 (s : Reads G) : Core.Red G.1 G.2 e11886 e683 :=
  baseFull (.red_trans e11886 e11889 e683 (h17855 s) (h17949 s) ⟨by decide, by decide⟩)

private theorem h17951 (s : Reads G) : Core.Red G.1 G.2 e11876 e683 :=
  baseFull (.red_trans e11876 e11886 e683 (h17848 s) (h17950 s) ⟨by decide, by decide⟩)

private theorem h17952 (s : Reads G) : Core.Red G.1 G.2 e11882 e11929 :=
  baseFull (.red_app e2036 e1978 e4967 (h17847 s) ⟨by decide, by decide⟩)

private theorem h17959 (s : Reads G) : Core.Red G.1 G.2 e11929 e11932 :=
  baseFull (.red_beta e1 e1977 e4967 e11932 (by exact plugCorrect [e4967] rfl e1977 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17960 (s : Reads G) : Core.Red G.1 G.2 e11930 e11933 :=
  baseFull (.red_app e1973 e11890 e4967 (h17856 s) ⟨by decide, by decide⟩)

private theorem h17961 (s : Reads G) : Core.Red G.1 G.2 e11931 e11934 :=
  baseFull (.red_app e11930 e11933 e683 (h17960 s) ⟨by decide, by decide⟩)

private theorem h17962 (s : Reads G) : Core.Red G.1 G.2 e11932 e11935 :=
  baseFull (.red_app e11931 e11934 e1976 (h17961 s) ⟨by decide, by decide⟩)

private theorem h17963 (s : Reads G) : Core.Red G.1 G.2 e11933 e11936 :=
  baseFull (.red_app e11890 e11902 e4967 (h17876 s) ⟨by decide, by decide⟩)

private theorem h17970 (s : Reads G) : Core.Red G.1 G.2 e11936 e11939 :=
  baseFull (.red_beta e1 e11901 e4967 e11939 (by exact plugCorrect [e4967] rfl e11901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17971 (s : Reads G) : Core.Red G.1 G.2 e11933 e11939 :=
  baseFull (.red_trans e11933 e11936 e11939 (h17963 s) (h17970 s) ⟨by decide, by decide⟩)

private theorem h17972 (s : Reads G) : Core.Red G.1 G.2 e11934 e11940 :=
  baseFull (.red_app e11933 e11939 e683 (h17971 s) ⟨by decide, by decide⟩)

private theorem h17976 (s : Reads G) : Core.Red G.1 G.2 e11940 e11942 :=
  baseFull (.red_beta e11617 e11938 e683 e11942 (by exact plugCorrect [e683] rfl e11938 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17977 (s : Reads G) : Core.Red G.1 G.2 e11934 e11942 :=
  baseFull (.red_trans e11934 e11940 e11942 (h17972 s) (h17976 s) ⟨by decide, by decide⟩)

private theorem h17978 (s : Reads G) : Core.Red G.1 G.2 e11935 e11943 :=
  baseFull (.red_app e11934 e11942 e1976 (h17977 s) ⟨by decide, by decide⟩)

private theorem h17981 (s : Reads G) : Core.Red G.1 G.2 e11943 e11944 :=
  baseFull (.red_beta e11619 e11941 e1976 e11944 (by exact plugCorrect [e1976] rfl e11941 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17990 (s : Reads G) : Core.Red G.1 G.2 e11944 e11948 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e1972) (z := e683) (s := e11915) (mj := e4967) (ts := []) (x := e4964) (safe := e4964) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h2915 s)

private theorem h18000 (s : Reads G) : Core.Red G.1 G.2 e11945 e11955 :=
  baseFull (.red_beta e5415 e5557 e1972 e11955 (by exact plugCorrect [e1972] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18001 (s : Reads G) : Core.Red G.1 G.2 e11946 e11956 :=
  baseFull (.red_app e11945 e11955 e683 (h18000 s) ⟨by decide, by decide⟩)

private theorem h18013 (s : Reads G) : Core.Red G.1 G.2 e11956 e11961 :=
  baseFull (.red_beta e11617 e11954 e683 e11961 (by exact plugCorrect [e683] rfl e11954 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18014 (s : Reads G) : Core.Red G.1 G.2 e11946 e11961 :=
  baseFull (.red_trans e11946 e11956 e11961 (h18001 s) (h18013 s) ⟨by decide, by decide⟩)

private theorem h18015 (s : Reads G) : Core.Red G.1 G.2 e11947 e11962 :=
  baseFull (.red_app e11946 e11961 e11915 (h18014 s) ⟨by decide, by decide⟩)

private theorem h18026 (s : Reads G) : Core.Red G.1 G.2 e11962 e11966 :=
  baseFull (.red_beta e11923 e11960 e11915 e11966 (by exact plugCorrect [e11915] rfl e11960 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18027 (s : Reads G) : Core.Red G.1 G.2 e11947 e11966 :=
  baseFull (.red_trans e11947 e11962 e11966 (h18015 s) (h18026 s) ⟨by decide, by decide⟩)

private theorem h18028 (s : Reads G) : Core.Red G.1 G.2 e11948 e11967 :=
  baseFull (.red_app e11947 e11966 e4964 (h18027 s) ⟨by decide, by decide⟩)

private theorem h18034 (s : Reads G) : Core.Red G.1 G.2 e11967 e11970 :=
  baseFull (.red_beta e1 e11965 e4964 e11970 (by exact plugCorrect [e4964] rfl e11965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18038 (s : Reads G) : Core.Red G.1 G.2 e11968 e11972 :=
  baseFull (.red_beta e1 e11914 e4964 e11972 (by exact plugCorrect [e4964] rfl e11914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18039 (s : Reads G) : Core.Red G.1 G.2 e11970 e11973 :=
  baseFull (.red_app e11968 e11972 e11969 (h18038 s) ⟨by decide, by decide⟩)

private theorem h18041 (s : Reads G) : Core.Red G.1 G.2 e11973 e11971 :=
  baseFull (.red_beta e11624 e11971 e11969 e11971 (by exact plugCorrect [e11969] rfl e11971 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18042 (s : Reads G) : Core.Red G.1 G.2 e11971 e539 :=
  baseFull (.red_beta e1 e539 e4964 e539 (by exact plugCorrect [e4964] rfl e539 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18043 (s : Reads G) : Core.Red G.1 G.2 e11973 e539 :=
  baseFull (.red_trans e11973 e11971 e539 (h18041 s) (h18042 s) ⟨by decide, by decide⟩)

private theorem h18044 (s : Reads G) : Core.Red G.1 G.2 e11970 e539 :=
  baseFull (.red_trans e11970 e11973 e539 (h18039 s) (h18043 s) ⟨by decide, by decide⟩)

private theorem h18045 (s : Reads G) : Core.Red G.1 G.2 e11967 e539 :=
  baseFull (.red_trans e11967 e11970 e539 (h18034 s) (h18044 s) ⟨by decide, by decide⟩)

private theorem h18046 (s : Reads G) : Core.Red G.1 G.2 e11948 e539 :=
  baseFull (.red_trans e11948 e11967 e539 (h18028 s) (h18045 s) ⟨by decide, by decide⟩)

private theorem h18047 (s : Reads G) : Core.Red G.1 G.2 e11944 e539 :=
  baseFull (.red_trans e11944 e11948 e539 (h17990 s) (h18046 s) ⟨by decide, by decide⟩)

private theorem h18048 (s : Reads G) : Core.Red G.1 G.2 e11943 e539 :=
  baseFull (.red_trans e11943 e11944 e539 (h17981 s) (h18047 s) ⟨by decide, by decide⟩)

private theorem h18049 (s : Reads G) : Core.Red G.1 G.2 e11935 e539 :=
  baseFull (.red_trans e11935 e11943 e539 (h17978 s) (h18048 s) ⟨by decide, by decide⟩)

private theorem h18050 (s : Reads G) : Core.Red G.1 G.2 e11932 e539 :=
  baseFull (.red_trans e11932 e11935 e539 (h17962 s) (h18049 s) ⟨by decide, by decide⟩)

private theorem h18051 (s : Reads G) : Core.Red G.1 G.2 e11929 e539 :=
  baseFull (.red_trans e11929 e11932 e539 (h17959 s) (h18050 s) ⟨by decide, by decide⟩)

private theorem h18052 (s : Reads G) : Core.Red G.1 G.2 e11882 e539 :=
  baseFull (.red_trans e11882 e11929 e539 (h17952 s) (h18051 s) ⟨by decide, by decide⟩)

private theorem h18053 (s : Reads G) : Core.Red G.1 G.2 e11883 e641 :=
  baseFull (.red_nat_beq_less 26 0 e580 e11876 e11882 e683 e539 (⟨[],by decide⟩ : Core.Primitive.Literal) (⟨[1],by decide⟩ : Core.Primitive.Literal) s.class76 s.c76 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h17951 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h18052 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 16 0 BoolWitness.choice s.boolAddrFalse s.boolFalse (⟨[1],by decide⟩ : Core.Primitive.Literal) (by decide) (by unfold Core.Primitive.Sum; first | exact .nat_add_nil | exact .nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨by decide, by decide⟩)

private theorem h18056 (s : Reads G) : Core.Red G.1 G.2 e11884 e9890 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e1440) (l := e761) (r := e1443) (major := e11883) (.inr (h18053 s)) rfl rfl rfl rfl

private theorem h18057 (s : Reads G) : Core.Red G.1 G.2 e11884 e761 :=
  baseFull (.red_trans e11884 e9890 e761 (h18056 s) (h12566 s) ⟨by decide, by decide⟩)

private theorem h18058 (s : Reads G) : Core.DefEq G.1 G.2 e11884 e761 true :=
  baseFull (.defeq_red e11884 e761 e761 true true false (h18057 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim55 s.plain55) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18060 (s : Reads G) : Core.Check G.1 G.2 e11859 e11783 :=
  baseFull (.check_app e11784 e11858 e11862 e761 e11783 e11884 e11783 (h17791 s) (.inl rfl) (h17845 s) (fun _ => h18058 s) (by exact plugCorrect [e11858] rfl e11783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18062 (s : Reads G) : Core.Check G.1 G.2 e11786 e11974 :=
  baseFull (.check_lam e11687 e11785 e11859 e11783 e11783 e9 3 Level.zero (by decide) (by exact plugCorrect [e11857] rfl e11785 0 (by decide)) (h17770 s) (.inl rfl) (h18060 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18076 (s : Reads G) : Core.Red G.1 G.2 e11831 e11978 :=
  baseFull (.red_beta e1 e11776 e4967 e11978 (by exact plugCorrect [e4967] rfl e11776 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18077 (s : Reads G) : Core.Red G.1 G.2 e11832 e11979 :=
  baseFull (.red_app e11831 e11978 e5013 (h18076 s) ⟨by decide, by decide⟩)

private theorem h18086 (s : Reads G) : Core.Red G.1 G.2 e11979 e11974 :=
  baseFull (.red_beta e5244 e11977 e5013 e11974 (by exact plugCorrect [e5013] rfl e11977 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18087 (s : Reads G) : Core.Red G.1 G.2 e11832 e11974 :=
  baseFull (.red_trans e11832 e11979 e11974 (h18077 s) (h18086 s) ⟨by decide, by decide⟩)

private theorem h18090 (s : Reads G) : Core.DefEq G.1 G.2 e11832 e11974 true :=
  baseFull (.defeq_red e11832 e11974 e11974 true true false (h18087 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e11974 [] (Spine.spine_head e11974 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18091 (s : Reads G) : Core.DefEq G.1 G.2 e11974 e11832 true :=
  baseFull (.defeq_symm e11974 e11832 true true (h18090 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18093 (s : Reads G) : Core.Check G.1 G.2 e11787 e11855 :=
  baseFull (.check_app e11780 e11786 e11856 e11832 e11855 e11974 e11855 (h17768 s) (.inl rfl) (h18062 s) (fun _ => h18091 s) (by exact plugCorrect [e11786] rfl e11855 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18125 (s : Reads G) : Core.Check G.1 G.2 e11980 e9 :=
  baseFull (.check_app e2007 e6794 e28 e1 e9 e1 e9 (h17681 s) (.inl rfl) (h4799 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6794] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18132 (s : Reads G) : Core.Check G.1 G.2 e11981 e9 :=
  baseFull (.check_app e5243 e6794 e28 e1 e9 e1 e9 (h17670 s) (.inl rfl) (h4799 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6794] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18137 (s : Reads G) : Core.Check G.1 G.2 e11982 e12002 :=
  baseFull (.check_app e11771 e11981 e7669 e9 e842 e9 e12002 (h17690 s) (.inl rfl) (h18132 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11981] rfl e842 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18141 (s : Reads G) : Core.Check G.1 G.2 e11983 e12003 :=
  baseFull (.check_app e5018 e6751 e5279 e1 e5278 e1 e12003 (h856 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e5278 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18143 (s : Reads G) : Core.Check G.1 G.2 e11993 e11981 :=
  baseFull (.check_app e11983 e11823 e12003 e11816 e11981 e11816 e11981 (h18141 s) (.inl rfl) (h17696 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11823] rfl e11981 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18145 (s : Reads G) : Core.Check G.1 G.2 e11994 e9 :=
  baseFull (.check_app e11982 e11993 e12002 e11981 e9 e11981 e9 (h18137 s) (.inl rfl) (h18143 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11993] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18147 (s : Reads G) : Core.Check G.1 G.2 e11995 e9 :=
  baseFull (.check_pi e11994 e761 e761 e9 e9 5 Level.zero Level.zero Level.zero (by decide) (by exact plugCorrect [e12004] rfl e761 0 (by decide)) (h18145 s) (.inl rfl) (h4331 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h18152 (s : Reads G) : Core.Check G.1 G.2 e11996 e12005 :=
  baseFull (.check_app e1370 e11995 e9472 e9 e1368 e9 e12005 (h11514 s) (.inl rfl) (h18147 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11995] rfl e1368 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18162 (s : Reads G) : Core.Check G.1 G.2 e11988 e12009 :=
  baseFull (.check_app e2038 e6794 e11881 e1 e11880 e1 e12009 (h17832 s) (.inl rfl) (h4799 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6794] rfl e11880 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18163 (s : Reads G) : Core.Check G.1 G.2 e11999 e11980 :=
  baseFull (.check_fvar 5 e11980 ⟨by decide, by decide⟩)

private theorem h18165 (s : Reads G) : Core.Check G.1 G.2 e12000 e12008 :=
  baseFull (.check_app e11988 e11999 e12009 e11980 e12008 e11980 e12008 (h18162 s) (.inl rfl) (h18163 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11999] rfl e12008 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18166 (s : Reads G) : Core.Red G.1 G.2 e12006 e12010 :=
  baseFull (.red_app e2036 e1978 e6794 (h17847 s) ⟨by decide, by decide⟩)

private theorem h18173 (s : Reads G) : Core.Red G.1 G.2 e12010 e12013 :=
  baseFull (.red_beta e1 e1977 e6794 e12013 (by exact plugCorrect [e6794] rfl e1977 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18174 (s : Reads G) : Core.Red G.1 G.2 e12011 e12014 :=
  baseFull (.red_app e1973 e11890 e6794 (h17856 s) ⟨by decide, by decide⟩)

private theorem h18175 (s : Reads G) : Core.Red G.1 G.2 e12012 e12015 :=
  baseFull (.red_app e12011 e12014 e683 (h18174 s) ⟨by decide, by decide⟩)

private theorem h18176 (s : Reads G) : Core.Red G.1 G.2 e12013 e12016 :=
  baseFull (.red_app e12012 e12015 e1976 (h18175 s) ⟨by decide, by decide⟩)

private theorem h18177 (s : Reads G) : Core.Red G.1 G.2 e12014 e12017 :=
  baseFull (.red_app e11890 e11902 e6794 (h17876 s) ⟨by decide, by decide⟩)

private theorem h18185 (s : Reads G) : Core.Red G.1 G.2 e12017 e12020 :=
  baseFull (.red_beta e1 e11901 e6794 e12020 (by exact plugCorrect [e6794] rfl e11901 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18186 (s : Reads G) : Core.Red G.1 G.2 e12014 e12020 :=
  baseFull (.red_trans e12014 e12017 e12020 (h18177 s) (h18185 s) ⟨by decide, by decide⟩)

private theorem h18187 (s : Reads G) : Core.Red G.1 G.2 e12015 e12021 :=
  baseFull (.red_app e12014 e12020 e683 (h18186 s) ⟨by decide, by decide⟩)

private theorem h18191 (s : Reads G) : Core.Red G.1 G.2 e12021 e12023 :=
  baseFull (.red_beta e11617 e12019 e683 e12023 (by exact plugCorrect [e683] rfl e12019 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18192 (s : Reads G) : Core.Red G.1 G.2 e12015 e12023 :=
  baseFull (.red_trans e12015 e12021 e12023 (h18187 s) (h18191 s) ⟨by decide, by decide⟩)

private theorem h18193 (s : Reads G) : Core.Red G.1 G.2 e12016 e12024 :=
  baseFull (.red_app e12015 e12023 e1976 (h18192 s) ⟨by decide, by decide⟩)

private theorem h18196 (s : Reads G) : Core.Red G.1 G.2 e12024 e12025 :=
  baseFull (.red_beta e11619 e12022 e1976 e12025 (by exact plugCorrect [e1976] rfl e12022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18204 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6751 true :=
  baseFull (.stuck_fvar e6751 e1 3 [] (by decide) (Spine.spine_head e6751 (fun _ _ h => nomatch h)))

private theorem h18205 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e6794 false :=
  baseFull (.stuck_succ 2 e6751 e6751 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h18204 s))

private theorem h18206 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e6794 e6751 :=
  baseFull (.nat_safe_stuck e37 e6751 (h18205 s) ⟨by decide, by decide⟩)

private theorem h18207 (s : Reads G) : Core.Red G.1 G.2 e12025 e12026 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e1972) (z := e683) (s := e11915) (mj := e6794) (ts := []) (x := e6751) (safe := e6751) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h18206 s)

private theorem h18208 (s : Reads G) : Core.Red G.1 G.2 e12026 e12027 :=
  baseFull (.red_app e11947 e11966 e6751 (h18027 s) ⟨by decide, by decide⟩)

private theorem h18214 (s : Reads G) : Core.Red G.1 G.2 e12027 e12030 :=
  baseFull (.red_beta e1 e11965 e6751 e12030 (by exact plugCorrect [e6751] rfl e11965 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18220 (s : Reads G) : Core.Red G.1 G.2 e12028 e12033 :=
  baseFull (.red_beta e1 e11914 e6751 e12033 (by exact plugCorrect [e6751] rfl e11914 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18221 (s : Reads G) : Core.Red G.1 G.2 e12030 e12034 :=
  baseFull (.red_app e12028 e12033 e12029 (h18220 s) ⟨by decide, by decide⟩)

private theorem h18223 (s : Reads G) : Core.Red G.1 G.2 e12034 e12032 :=
  baseFull (.red_beta e12031 e12032 e12029 e12032 (by exact plugCorrect [e12029] rfl e12032 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18225 (s : Reads G) : Core.Red G.1 G.2 e12032 e539 :=
  baseFull (.red_beta e1 e539 e6751 e539 (by exact plugCorrect [e6751] rfl e539 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18226 (s : Reads G) : Core.Red G.1 G.2 e12034 e539 :=
  baseFull (.red_trans e12034 e12032 e539 (h18223 s) (h18225 s) ⟨by decide, by decide⟩)

private theorem h18227 (s : Reads G) : Core.Red G.1 G.2 e12030 e539 :=
  baseFull (.red_trans e12030 e12034 e539 (h18221 s) (h18226 s) ⟨by decide, by decide⟩)

private theorem h18228 (s : Reads G) : Core.Red G.1 G.2 e12027 e539 :=
  baseFull (.red_trans e12027 e12030 e539 (h18214 s) (h18227 s) ⟨by decide, by decide⟩)

private theorem h18229 (s : Reads G) : Core.Red G.1 G.2 e12026 e539 :=
  baseFull (.red_trans e12026 e12027 e539 (h18208 s) (h18228 s) ⟨by decide, by decide⟩)

private theorem h18230 (s : Reads G) : Core.Red G.1 G.2 e12025 e539 :=
  baseFull (.red_trans e12025 e12026 e539 (h18207 s) (h18229 s) ⟨by decide, by decide⟩)

private theorem h18231 (s : Reads G) : Core.Red G.1 G.2 e12024 e539 :=
  baseFull (.red_trans e12024 e12025 e539 (h18196 s) (h18230 s) ⟨by decide, by decide⟩)

private theorem h18232 (s : Reads G) : Core.Red G.1 G.2 e12016 e539 :=
  baseFull (.red_trans e12016 e12024 e539 (h18193 s) (h18231 s) ⟨by decide, by decide⟩)

private theorem h18233 (s : Reads G) : Core.Red G.1 G.2 e12013 e539 :=
  baseFull (.red_trans e12013 e12016 e539 (h18176 s) (h18232 s) ⟨by decide, by decide⟩)

private theorem h18234 (s : Reads G) : Core.Red G.1 G.2 e12010 e539 :=
  baseFull (.red_trans e12010 e12013 e539 (h18173 s) (h18233 s) ⟨by decide, by decide⟩)

private theorem h18235 (s : Reads G) : Core.Red G.1 G.2 e12006 e539 :=
  baseFull (.red_trans e12006 e12010 e539 (h18166 s) (h18234 s) ⟨by decide, by decide⟩)

private theorem h18236 (s : Reads G) : Core.Red G.1 G.2 e12007 e641 :=
  baseFull (.red_nat_beq_less 26 0 e580 e11876 e12006 e683 e539 (⟨[],by decide⟩ : Core.Primitive.Literal) (⟨[1],by decide⟩ : Core.Primitive.Literal) s.class76 s.c76 ⟨true,false⟩ ⟨true,false⟩ (by intro fromLit h; cases fromLit <;> first | exact h17951 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) (by intro fromLit h; cases fromLit <;> first | exact h18235 s | cases h) (by intro fromLit h; cases fromLit <;> first | rfl | cases h) 16 0 BoolWitness.choice s.boolAddrFalse s.boolFalse (⟨[1],by decide⟩ : Core.Primitive.Literal) (by decide) (by unfold Core.Primitive.Sum; first | exact .nat_add_nil | exact .nat_add_snoc 0 false false .nat_add_nil (by decide)) ⟨by decide, by decide⟩)

private theorem h18239 (s : Reads G) : Core.Red G.1 G.2 e12008 e9890 :=
  NatBoolDispatchAt.dispatchReduced s.bool (Level.succ Level.zero) false (f := e1440) (l := e761) (r := e1443) (major := e12007) (.inr (h18236 s)) rfl rfl rfl rfl

private theorem h18240 (s : Reads G) : Core.Red G.1 G.2 e12008 e761 :=
  baseFull (.red_trans e12008 e9890 e761 (h18239 s) (h12566 s) ⟨by decide, by decide⟩)

private theorem h18241 (s : Reads G) : Core.DefEq G.1 G.2 e12008 e761 true :=
  baseFull (.defeq_red e12008 e761 e761 true true false (h18240 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 153 [] []) s.elim55 s.plain55) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18243 (s : Reads G) : Core.Check G.1 G.2 e12001 e11995 :=
  baseFull (.check_app e11996 e12000 e12005 e761 e11995 e12008 e11995 (h18152 s) (.inl rfl) (h18165 s) (fun _ => h18241 s) (by exact plugCorrect [e12000] rfl e11995 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18245 (s : Reads G) : Core.Check G.1 G.2 e11998 e12035 :=
  baseFull (.check_lam e11980 e11997 e12001 e11995 e11995 e9 5 Level.zero (by decide) (by exact plugCorrect [e11999] rfl e11997 0 (by decide)) (h18125 s) (.inl rfl) (h18243 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18255 (s : Reads G) : Core.Check G.1 G.2 e11992 e12037 :=
  baseFull (.check_lam e11816 e11991 e11998 e12035 e12036 e9 4 Level.zero (by decide) (by exact plugCorrect [e11823] rfl e11991 0 (by decide)) (h17671 s) (.inl rfl) (h18245 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18276 (s : Reads G) : Core.Check G.1 G.2 e11795 e12040 :=
  baseFull (.check_lam e1 e11794 e11992 e12037 e12039 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e11794 0 (by decide)) (h1 s) (.inl rfl) (h18255 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18306 (s : Reads G) : Core.Red G.1 G.2 e12041 e12049 :=
  baseFull (.red_beta e1 e11776 e6794 e12049 (by exact plugCorrect [e6794] rfl e11776 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18307 (s : Reads G) : Core.Red G.1 G.2 e12045 e12050 :=
  baseFull (.red_app e12041 e12049 e11993 (h18306 s) ⟨by decide, by decide⟩)

private theorem h18316 (s : Reads G) : Core.Red G.1 G.2 e12050 e12035 :=
  baseFull (.red_beta e11981 e12048 e11993 e12035 (by exact plugCorrect [e11993] rfl e12048 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18317 (s : Reads G) : Core.Red G.1 G.2 e12045 e12035 :=
  baseFull (.red_trans e12045 e12050 e12035 (h18307 s) (h18316 s) ⟨by decide, by decide⟩)

private theorem h18320 (s : Reads G) : Core.DefEq G.1 G.2 e12045 e12035 true :=
  baseFull (.defeq_red e12045 e12035 e12035 true true false (h18317 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12035 [] (Spine.spine_head e12035 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18321 (s : Reads G) : Core.DefEq G.1 G.2 e12035 e12045 true :=
  baseFull (.defeq_symm e12035 e12045 true true (h18320 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18322 (s : Reads G) : Core.DefEq G.1 G.2 e12037 e12044 true :=
  baseFull (.defeq_pi e11816 e11816 e12036 e12043 e12035 e12045 4 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e11823] rfl e12036 0 (by decide)) (by exact plugCorrect [e11823] rfl e12043 0 (by decide)) (fun _ => h18321 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h18323 (s : Reads G) : Core.DefEq G.1 G.2 e12040 e11836 true :=
  baseFull (.defeq_pi e1 e1 e12039 e11835 e12037 e12044 3 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e6751] rfl e12039 0 (by decide)) (by exact plugCorrect [e6751] rfl e11835 0 (by decide)) (fun _ => h18322 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h18325 (s : Reads G) : Core.Check G.1 G.2 e11796 e11854 :=
  baseFull (.check_app e11787 e11795 e11855 e11836 e11854 e12040 e11854 (h18093 s) (.inl rfl) (h18276 s) (fun _ => h18323 s) (by exact plugCorrect [e11795] rfl e11854 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18337 (s : Reads G) : Core.Red G.1 G.2 e11844 e12055 :=
  baseFull (.red_beta e1 e11776 e339 e12055 (by exact plugCorrect [e339] rfl e11776 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18338 (s : Reads G) : Core.Red G.1 G.2 e11854 e12056 :=
  baseFull (.red_app e11844 e12055 e11768 (h18337 s) ⟨by decide, by decide⟩)

private theorem h18344 (s : Reads G) : Core.Red G.1 G.2 e12056 e12059 :=
  baseFull (.red_beta e11843 e12054 e11768 e12059 (by exact plugCorrect [e11768] rfl e12054 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18345 (s : Reads G) : Core.Red G.1 G.2 e11854 e12059 :=
  baseFull (.red_trans e11854 e12056 e12059 (h18338 s) (h18344 s) ⟨by decide, by decide⟩)

private theorem h18349 (s : Reads G) : Core.Check G.1 G.2 e2060 e4727 :=
  baseFull (.check_app e1250 e339 e8811 e1 e3007 e1 e4727 (h9467 s) (.inl rfl) (h11162 s) (fun h => (h rfl).elim) (by exact plugCorrect [e339] rfl e3007 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18351 (s : Reads G) : Core.Check G.1 G.2 e11797 e12058 :=
  baseFull (.check_app e11796 e2060 e11854 e4727 e12058 e4727 e12058 (h18325 s) (.inr (h18345 s)) (h18349 s) (fun h => (h rfl).elim) (by exact plugCorrect [e2060] rfl e12058 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18360 (s : Reads G) : Core.Check G.1 G.2 e11711 e12063 :=
  baseFull (.check_app e1259 e11673 e8817 e9 e8816 e9 e12063 (h9480 s) (.inl rfl) (h17545 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11673] rfl e8816 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18366 (s : Reads G) : Core.Check G.1 G.2 e11798 e12065 :=
  baseFull (.check_app e11711 e11768 e12063 e11673 e12062 e11673 e12065 (h18360 s) (.inl rfl) (h17616 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11768] rfl e12062 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18373 (s : Reads G) : Core.DefEq G.1 G.2 e12064 e12051 true :=
  baseFull (.defeq_app e11771 e11673 e11771 e11843 true true (fun h => (h rfl).elim) (fun _ => h17760 s) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e11673,e11768,e11673]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e11673,e11768,e11843]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h18378 (s : Reads G) : Core.DefEq G.1 G.2 e12065 e12057 true :=
  baseFull (.defeq_app e12064 e11768 e12051 e11768 true true (fun _ => h18373 s) (fun h => (h rfl).elim) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e11673,e11768,e11673,e11768]) s.elim59 s.plain59) (NatAddGo.shapeConst (IotaWitness.spine 173 [Level.zero] [e11673,e11768,e11843,e11768]) s.elim59 s.plain59) ⟨by decide,by decide,.inr rfl⟩)

private theorem h18380 (s : Reads G) : Core.Check G.1 G.2 e11799 e761 :=
  baseFull (.check_app e11797 e11798 e12058 e12057 e761 e12065 e761 (h18351 s) (.inl rfl) (h18366 s) (fun _ => h18378 s) (by exact plugCorrect [e11798] rfl e761 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18382 (s : Reads G) : Core.Check G.1 G.2 e11800 e11769 :=
  baseFull (.check_app e11770 e11799 e11802 e761 e11769 e761 e11769 (h17623 s) (.inl rfl) (h18380 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11799] rfl e11769 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18386 (s : Reads G) : Core.Check G.1 G.2 e11735 e12066 :=
  baseFull (.check_lam e11673 e11734 e11800 e11769 e11732 e9 2 Level.zero (by decide) (by exact plugCorrect [e11768] rfl e11734 0 (by decide)) (h17545 s) (.inl rfl) (h18382 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18391 (s : Reads G) : Core.Red G.1 G.2 e11758 e12066 :=
  baseFull (.red_beta e1 e11727 e339 e12066 (by exact plugCorrect [e339] rfl e11727 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18394 (s : Reads G) : Core.DefEq G.1 G.2 e11758 e12066 true :=
  baseFull (.defeq_red e11758 e12066 e12066 true true false (h18391 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12066 [] (Spine.spine_head e12066 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18395 (s : Reads G) : Core.DefEq G.1 G.2 e12066 e11758 true :=
  baseFull (.defeq_symm e12066 e11758 true true (h18394 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18397 (s : Reads G) : Core.Check G.1 G.2 e11743 e11766 :=
  baseFull (.check_app e11742 e11735 e11767 e11758 e11766 e12066 e11766 (h17543 s) (.inl rfl) (h18386 s) (fun _ => h18395 s) (by exact plugCorrect [e11735] rfl e11766 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18410 (s : Reads G) : Core.Check G.1 G.2 e12067 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h18412 (s : Reads G) : Core.Check G.1 G.2 e12068 e1 :=
  baseFull (.check_app e37 e12067 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18414 (s : Reads G) : Core.Check G.1 G.2 e12069 e9 :=
  baseFull (.check_app e11432 e12068 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18419 (s : Reads G) : Core.Check G.1 G.2 e11666 e11645 :=
  baseFull (.check_fvar 4 e11645 ⟨by decide, by decide⟩)

private theorem h18426 (s : Reads G) : Core.Check G.1 G.2 e12070 e12077 :=
  baseFull (.check_app e11666 e12067 e11645 e1 e11644 e1 e12077 (h18419 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e11644 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18427 (s : Reads G) : Core.Check G.1 G.2 e12073 e12069 :=
  baseFull (.check_fvar 6 e12069 ⟨by decide, by decide⟩)

private theorem h18430 (s : Reads G) : Core.Check G.1 G.2 e12074 e12078 :=
  baseFull (.check_app e12070 e12073 e12077 e12069 e12076 e12069 e12078 (h18426 s) (.inl rfl) (h18427 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12073] rfl e12076 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18434 (s : Reads G) : Core.Check G.1 G.2 e12072 e12077 :=
  baseFull (.check_lam e12069 e12071 e12074 e12078 e12076 e9 6 Level.zero (by decide) (by exact plugCorrect [e12073] rfl e12071 0 (by decide)) (h18414 s) (.inl rfl) (h18430 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18448 (s : Reads G) : Core.Check G.1 G.2 e11753 e11645 :=
  baseFull (.check_lam e1 e11752 e12072 e12077 e11644 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e11752 0 (by decide)) (h1 s) (.inl rfl) (h18434 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18457 (s : Reads G) : Core.Red G.1 G.2 e12079 e11662 :=
  baseFull (.red_beta e1 e11727 e9207 e11662 (by exact plugCorrect [e9207] rfl e11727 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18460 (s : Reads G) : Core.DefEq G.1 G.2 e12079 e11662 true :=
  baseFull (.defeq_red e12079 e11662 e11662 true true false (h18457 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e11662 [] (Spine.spine_head e11662 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18461 (s : Reads G) : Core.DefEq G.1 G.2 e11662 e12079 true :=
  baseFull (.defeq_symm e11662 e12079 true true (h18460 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h18462 (s : Reads G) : Core.DefEq G.1 G.2 e11645 e11760 true :=
  baseFull (.defeq_pi e1 e1 e11644 e11759 e11662 e12079 2 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e5965] rfl e11644 0 (by decide)) (by exact plugCorrect [e5965] rfl e11759 0 (by decide)) (fun _ => h18461 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h18464 (s : Reads G) : Core.Check G.1 G.2 e11754 e11765 :=
  baseFull (.check_app e11743 e11753 e11766 e11760 e11765 e11645 e11765 (h18397 s) (.inl rfl) (h18448 s) (fun _ => h18462 s) (by exact plugCorrect [e11753] rfl e11765 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18465 (s : Reads G) : Core.Red G.1 G.2 e11765 e11757 :=
  baseFull (.red_beta e1 e11727 e5965 e11757 (by exact plugCorrect [e5965] rfl e11727 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18466 (s : Reads G) : Core.Check G.1 G.2 e11755 e11657 :=
  baseFull (.check_app e11754 e11656 e11765 e11651 e11756 e11651 e11657 (h18464 s) (.inr (h18465 s)) (h17338 s) (fun h => (h rfl).elim) (by exact plugCorrect [e11656] rfl e11756 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h18468 (s : Reads G) : Core.Check G.1 G.2 e11749 e11658 :=
  baseFull (.check_lam e11645 e11748 e11755 e11657 e11657 e256 4 (Level.param 0) (by decide) (by exact plugCorrect [e11666] rfl e11748 0 (by decide)) (h17333 s) (.inl rfl) (h18466 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18474 (s : Reads G) : Core.Check G.1 G.2 e11747 e11655 :=
  baseFull (.check_lam e11651 e11746 e11749 e11658 e11654 e9 3 Level.zero (by decide) (by exact plugCorrect [e11656] rfl e11746 0 (by decide)) (h17305 s) (.inl rfl) (h18468 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18485 (s : Reads G) : Core.Check G.1 G.2 e11741 e11650 :=
  baseFull (.check_lam e1 e11740 e11747 e11655 e11649 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e11740 0 (by decide)) (h1 s) (.inl rfl) (h18474 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18505 (s : Reads G) : Core.Check G.1 G.2 e11724 e11638 :=
  baseFull (.check_lam e11631 e11723 e11741 e11650 e11637 e10755 1 (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (by decide) (by exact plugCorrect [e11641] rfl e11723 0 (by decide)) (h17275 s) (.inl rfl) (h18485 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h18527 (s : Reads G) : Core.Check G.1 G.2 e2078 e1992 :=
  baseFull (.check_lam e1 e2077 e11724 e11638 e1991 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e2077 0 (by decide)) (h1 s) (.inl rfl) (h18505 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e1992
def declValue : Expr := e2078
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go") "match_1"),1,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 1; decide⟩ (Level.imax (Level.max (Level.succ Level.zero) (Level.succ (Level.param 0))) (Level.param 0))
    ⟨_,h17349 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 1; decide⟩,_,h18527 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 170 => (ConLeche.Name.str .anonymous "Eq")
  | 171 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Eq") "refl")
  | 153 => (ConLeche.Name.str .anonymous "False")
  | 156 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "False") "elim")
  | 173 => (ConLeche.Name.str .anonymous "HEq")
  | 174 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HEq") "refl")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 11 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "casesOn")
  | 179 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "ctorIdx")
  | 65 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le")
  | 69 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "casesOn")
  | 66 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "refl")
  | 67 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "step")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 1 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "zero")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 192 => (ConLeche.Name.str .anonymous "noConfusion_of_Nat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 184).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 184)) := by decide

end VLean.TermAdmission.NatSourceNatdivgomatch_1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatdivgo_f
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e266 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e267 : Expr := (Expr.app e266 e8)
private abbrev e268 : Expr := (Expr.app e267 e7)
private abbrev e269 : Expr := (Expr.app e268 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e272 : Expr := (Expr.pi e269 e271)
private abbrev e273 : Expr := (Expr.pi e261 e272)
private abbrev e274 : Expr := (Expr.pi e255 e273)
private abbrev e275 : Expr := (Expr.pi e2 e274)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e257 : Expr := (Expr.pi e256 e256)
private abbrev e285 : Expr := (Expr.const 92 [(Level.param 0)])
private abbrev e286 : Expr := (Expr.app e285 e5)
private abbrev e287 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e288 : Expr := (Expr.app e287 e7)
private abbrev e289 : Expr := (Expr.app e288 e7)
private abbrev e290 : Expr := (Expr.app e289 e7)
private abbrev e291 : Expr := (Expr.pi e286 e290)
private abbrev e292 : Expr := (Expr.pi e2 e291)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e307 : Expr := (Expr.pi e7 e306)
private abbrev e308 : Expr := (Expr.pi e286 e307)
private abbrev e309 : Expr := (Expr.pi e2 e308)
private abbrev e325 : Expr := (Expr.const 92 [Level.zero])
private abbrev e326 : Expr := (Expr.app e325 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e336 : Expr := (Expr.sort (Level.max (Level.succ Level.zero) (Level.param 0)))
private abbrev e337 : Expr := (Expr.pi e1 e336)
private abbrev e338 : Expr := (Expr.pi e335 e337)
private abbrev e359 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e377 : Expr := (Expr.app e359 e90)
private abbrev e378 : Expr := (Expr.app e370 e7)
private abbrev e379 : Expr := (Expr.app e377 e378)
private abbrev e380 : Expr := (Expr.pi e373 e379)
private abbrev e381 : Expr := (Expr.pi e1 e380)
private abbrev e382 : Expr := (Expr.pi e335 e381)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e434 : Expr := (Expr.lam e1 e36)
private abbrev e438 : Expr := (Expr.app e437 e434)
private abbrev e439 : Expr := (Expr.app e438 e5)
private abbrev e440 : Expr := (Expr.pi e439 e36)
private abbrev e441 : Expr := (Expr.pi e1 e440)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e443 : Expr := (Expr.app e345 e339)
private abbrev e444 : Expr := (Expr.pi e1 e443)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e446 : Expr := (Expr.app e123 e445)
private abbrev e447 : Expr := (Expr.pi e1 e446)
private abbrev e448 : Expr := (Expr.pi e1 e447)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e451 : Expr := (Expr.pi e448 e450)
private abbrev e452 : Expr := (Expr.pi e444 e451)
private abbrev e453 : Expr := (Expr.pi e1 e452)
private abbrev e454 : Expr := (Expr.pi e1 e453)
private abbrev e455 : Expr := (Expr.pi e442 e454)
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e34 : Expr := (Expr.app e33 e7)
private abbrev e35 : Expr := (Expr.app e34 e5)
private abbrev e1869 : Expr := (Expr.app e1868 e35)
private abbrev e1870 : Expr := (Expr.pi e1 e1869)
private abbrev e1871 : Expr := (Expr.pi e1 e1870)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e1911 : Expr := (Expr.app e1910 e5)
private abbrev e1979 : Expr := (Expr.pi e1911 e256)
private abbrev e1980 : Expr := (Expr.pi e1 e1979)
private abbrev e1981 : Expr := (Expr.app e1909 e8)
private abbrev e1982 : Expr := (Expr.app e1981 e5)
private abbrev e1983 : Expr := (Expr.app e1909 e50)
private abbrev e1984 : Expr := (Expr.app e1983 e445)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e407 : Expr := (Expr.app e50 e40)
private abbrev e1985 : Expr := (Expr.app e407 e5)
private abbrev e1986 : Expr := (Expr.pi e1984 e1985)
private abbrev e1987 : Expr := (Expr.pi e1 e1986)
private abbrev e80 : Expr := (Expr.app e79 e7)
private abbrev e1988 : Expr := (Expr.pi e1987 e80)
private abbrev e1989 : Expr := (Expr.pi e1982 e1988)
private abbrev e1990 : Expr := (Expr.pi e1 e1989)
private abbrev e1991 : Expr := (Expr.pi e1980 e1990)
private abbrev e1992 : Expr := (Expr.pi e1 e1991)
private abbrev e2079 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e2109 : Expr := (Expr.app e2079 e8)
private abbrev e2110 : Expr := (Expr.app e2109 e7)
private abbrev e2111 : Expr := (Expr.app e2110 e5)
private abbrev e2112 : Expr := (Expr.pi e2111 e271)
private abbrev e2113 : Expr := (Expr.pi e261 e2112)
private abbrev e2114 : Expr := (Expr.pi e255 e2113)
private abbrev e2115 : Expr := (Expr.pi e2 e2114)
private abbrev e2121 : Expr := (Expr.const 102 [(Level.param 0)])
private abbrev e2138 : Expr := (Expr.app e2121 e5)
private abbrev e2144 : Expr := (Expr.const 107 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e2145 : Expr := (Expr.app e2144 e7)
private abbrev e2146 : Expr := (Expr.app e2145 e7)
private abbrev e2147 : Expr := (Expr.app e2146 e7)
private abbrev e2148 : Expr := (Expr.pi e2138 e2147)
private abbrev e2149 : Expr := (Expr.pi e2 e2148)
private abbrev e2164 : Expr := (Expr.const 102 [Level.zero])
private abbrev e2165 : Expr := (Expr.app e2164 e1)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2843 : Expr := (Expr.app e2836 e7)
private abbrev e109 : Expr := (Expr.app e33 e8)
private abbrev e3578 : Expr := (Expr.app e109 e45)
private abbrev e281 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e282 : Expr := (Expr.app e281 e1)
private abbrev e283 : Expr := (Expr.app e282 e1)
private abbrev e284 : Expr := (Expr.app e283 e1)
private abbrev e323 : Expr := (Expr.const 101 [Level.zero])
private abbrev e324 : Expr := (Expr.app e323 e1)
private abbrev e521 : Expr := (Expr.const 96 [])
private abbrev e522 : Expr := (Expr.app e324 e521)
private abbrev e523 : Expr := (Expr.app e284 e522)
private abbrev e3332 : Expr := (Expr.app e523 e8)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e540 : Expr := (Expr.app e538 e539)
private abbrev e556 : Expr := (Expr.app e555 e539)
private abbrev e557 : Expr := (Expr.app e540 e556)
private abbrev e3333 : Expr := (Expr.app e3332 e557)
private abbrev e3604 : Expr := (Expr.app e1983 e3333)
private abbrev e3399 : Expr := (Expr.const 110 [Level.zero,Level.zero,Level.zero])
private abbrev e3400 : Expr := (Expr.app e3399 e1)
private abbrev e3401 : Expr := (Expr.app e3400 e1)
private abbrev e3402 : Expr := (Expr.app e3401 e1)
private abbrev e3403 : Expr := (Expr.const 111 [Level.zero])
private abbrev e3404 : Expr := (Expr.app e3403 e1)
private abbrev e3405 : Expr := (Expr.const 106 [])
private abbrev e3406 : Expr := (Expr.app e3404 e3405)
private abbrev e3407 : Expr := (Expr.app e3402 e3406)
private abbrev e3605 : Expr := (Expr.app e3407 e69)
private abbrev e3606 : Expr := (Expr.app e3605 e50)
private abbrev e3607 : Expr := (Expr.app e1909 e3606)
private abbrev e3608 : Expr := (Expr.app e3607 e45)
private abbrev e3609 : Expr := (Expr.pi e3604 e3608)
private abbrev e3610 : Expr := (Expr.pi e3578 e3609)
private abbrev e3611 : Expr := (Expr.pi e2843 e3610)
private abbrev e3612 : Expr := (Expr.pi e1 e3611)
private abbrev e3613 : Expr := (Expr.pi e1 e3612)
private abbrev e3614 : Expr := (Expr.pi e1 e3613)
private abbrev e3660 : Expr := (Expr.app e1868 e5)
private abbrev e3661 : Expr := (Expr.pi e7 e45)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e3662 : Expr := (Expr.pi e765 e50)
private abbrev e3663 : Expr := (Expr.pi e3662 e50)
private abbrev e3664 : Expr := (Expr.pi e3661 e3663)
private abbrev e3665 : Expr := (Expr.pi e3660 e3664)
private abbrev e3666 : Expr := (Expr.pi e9 e3665)
private abbrev e3667 : Expr := (Expr.pi e256 e3666)
private abbrev e276 : Expr := (Expr.proj 97 0 e5)
private abbrev e277 : Expr := (Expr.lam e269 e276)
private abbrev e278 : Expr := (Expr.lam e261 e277)
private abbrev e279 : Expr := (Expr.lam e255 e278)
private abbrev e280 : Expr := (Expr.lam e2 e279)
private abbrev e258 : Expr := (Expr.lam e256 e5)
private abbrev e302 : Expr := (Expr.const 98 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e303 : Expr := (Expr.app e302 e7)
private abbrev e304 : Expr := (Expr.app e303 e7)
private abbrev e305 : Expr := (Expr.app e304 e7)
private abbrev e313 : Expr := (Expr.const 95 [(Level.param 0)])
private abbrev e314 : Expr := (Expr.app e313 e45)
private abbrev e315 : Expr := (Expr.app e314 e8)
private abbrev e316 : Expr := (Expr.app e315 e7)
private abbrev e317 : Expr := (Expr.app e316 e5)
private abbrev e318 : Expr := (Expr.lam e8 e317)
private abbrev e319 : Expr := (Expr.lam e7 e318)
private abbrev e320 : Expr := (Expr.app e305 e319)
private abbrev e321 : Expr := (Expr.lam e286 e320)
private abbrev e322 : Expr := (Expr.lam e2 e321)
private abbrev e310 : Expr := (Expr.proj 92 0 e5)
private abbrev e311 : Expr := (Expr.lam e286 e310)
private abbrev e312 : Expr := (Expr.lam e2 e311)
private abbrev e332 : Expr := (Expr.const 93 [Level.zero])
private abbrev e333 : Expr := (Expr.app e332 e1)
private abbrev e519 : Expr := (Expr.const 50 [])
private abbrev e520 : Expr := (Expr.app e333 e519)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e435 : Expr := (Expr.app e433 e434)
private abbrev e436 : Expr := (Expr.app e435 e5)
private abbrev e514 : Expr := (Expr.const 49 [])
private abbrev e515 : Expr := (Expr.app e436 e514)
private abbrev e516 : Expr := (Expr.app e515 e7)
private abbrev e517 : Expr := (Expr.lam e1 e516)
private abbrev e518 : Expr := (Expr.lam e1 e517)
private abbrev e425 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e426 : Expr := (Expr.app e425 e8)
private abbrev e427 : Expr := (Expr.app e426 e7)
private abbrev e428 : Expr := (Expr.app e427 e5)
private abbrev e429 : Expr := (Expr.proj 7 0 e428)
private abbrev e430 : Expr := (Expr.lam e373 e429)
private abbrev e431 : Expr := (Expr.lam e1 e430)
private abbrev e432 : Expr := (Expr.lam e335 e431)
private abbrev e350 : Expr := (Expr.const 3 [(Level.succ (Level.max (Level.succ Level.zero) (Level.param 0)))])
private abbrev e351 : Expr := (Expr.lam e1 e336)
private abbrev e352 : Expr := (Expr.app e350 e351)
private abbrev e353 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e354 : Expr := (Expr.app e352 e353)
private abbrev e361 : Expr := (Expr.app e359 e360)
private abbrev e362 : Expr := (Expr.app e361 e5)
private abbrev e363 : Expr := (Expr.lam e336 e362)
private abbrev e364 : Expr := (Expr.lam e1 e363)
private abbrev e365 : Expr := (Expr.app e354 e364)
private abbrev e366 : Expr := (Expr.app e365 e5)
private abbrev e367 : Expr := (Expr.lam e1 e366)
private abbrev e368 : Expr := (Expr.lam e335 e367)
private abbrev e383 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e384 : Expr := (Expr.app e359 e345)
private abbrev e385 : Expr := (Expr.app e369 e45)
private abbrev e386 : Expr := (Expr.app e385 e5)
private abbrev e387 : Expr := (Expr.app e384 e386)
private abbrev e388 : Expr := (Expr.lam e1 e387)
private abbrev e389 : Expr := (Expr.app e383 e388)
private abbrev e397 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e398 : Expr := (Expr.app e8 e339)
private abbrev e399 : Expr := (Expr.app e397 e398)
private abbrev e400 : Expr := (Expr.app e399 e353)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
private abbrev e408 : Expr := (Expr.app e397 e407)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e409 : Expr := (Expr.app e359 e100)
private abbrev e410 : Expr := (Expr.app e369 e50)
private abbrev e411 : Expr := (Expr.app e410 e7)
private abbrev e412 : Expr := (Expr.app e409 e411)
private abbrev e413 : Expr := (Expr.app e408 e412)
private abbrev e414 : Expr := (Expr.app e8 e40)
private abbrev e415 : Expr := (Expr.app e414 e5)
private abbrev e416 : Expr := (Expr.app e413 e415)
private abbrev e417 : Expr := (Expr.app e416 e5)
private abbrev e418 : Expr := (Expr.lam e387 e417)
private abbrev e419 : Expr := (Expr.lam e1 e418)
private abbrev e420 : Expr := (Expr.app e406 e419)
private abbrev e421 : Expr := (Expr.app e420 e7)
private abbrev e422 : Expr := (Expr.lam e373 e421)
private abbrev e423 : Expr := (Expr.lam e1 e422)
private abbrev e424 : Expr := (Expr.lam e335 e423)
private abbrev e491 : Expr := (Expr.const 12 [(Level.succ Level.zero)])
private abbrev e492 : Expr := (Expr.pi e439 e1)
private abbrev e493 : Expr := (Expr.lam e1 e492)
private abbrev e494 : Expr := (Expr.lam e1 e493)
private abbrev e495 : Expr := (Expr.app e491 e494)
private abbrev e496 : Expr := (Expr.app e495 e5)
private abbrev e497 : Expr := (Expr.app e496 e8)
private abbrev e498 : Expr := (Expr.app e438 e339)
private abbrev e499 : Expr := (Expr.lam e498 e7)
private abbrev e500 : Expr := (Expr.lam e1 e499)
private abbrev e501 : Expr := (Expr.app e497 e500)
private abbrev e502 : Expr := (Expr.app e438 e445)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e505 : Expr := (Expr.app e37 e504)
private abbrev e506 : Expr := (Expr.lam e502 e505)
private abbrev e507 : Expr := (Expr.lam e1 e506)
private abbrev e508 : Expr := (Expr.lam e1 e507)
private abbrev e509 : Expr := (Expr.app e501 e508)
private abbrev e510 : Expr := (Expr.app e509 e7)
private abbrev e511 : Expr := (Expr.lam e1 e510)
private abbrev e512 : Expr := (Expr.lam e439 e511)
private abbrev e513 : Expr := (Expr.lam e1 e512)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e476 : Expr := (Expr.app e218 e5)
private abbrev e477 : Expr := (Expr.lam e1 e476)
private abbrev e478 : Expr := (Expr.app e475 e477)
private abbrev e479 : Expr := (Expr.app e478 e8)
private abbrev e480 : Expr := (Expr.app e7 e45)
private abbrev e481 : Expr := (Expr.app e479 e480)
private abbrev e482 : Expr := (Expr.app e7 e50)
private abbrev e483 : Expr := (Expr.app e482 e5)
private abbrev e484 : Expr := (Expr.lam e1 e483)
private abbrev e485 : Expr := (Expr.app e481 e484)
private abbrev e486 : Expr := (Expr.lam e448 e485)
private abbrev e487 : Expr := (Expr.lam e444 e486)
private abbrev e488 : Expr := (Expr.lam e1 e487)
private abbrev e489 : Expr := (Expr.lam e1 e488)
private abbrev e490 : Expr := (Expr.lam e442 e489)
private abbrev e463 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e464 : Expr := (Expr.app e463 e45)
private abbrev e465 : Expr := (Expr.app e464 e7)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e467 : Expr := (Expr.lam e466 e90)
private abbrev e468 : Expr := (Expr.lam e1 e467)
private abbrev e469 : Expr := (Expr.app e465 e468)
private abbrev e470 : Expr := (Expr.app e469 e8)
private abbrev e471 : Expr := (Expr.lam e458 e470)
private abbrev e472 : Expr := (Expr.lam e456 e471)
private abbrev e473 : Expr := (Expr.lam e1 e472)
private abbrev e474 : Expr := (Expr.lam e335 e473)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5282 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e5283 : Expr := (Expr.app e5282 e8)
private abbrev e5284 : Expr := (Expr.app e5283 e7)
private abbrev e5285 : Expr := (Expr.app e5284 e5)
private abbrev e5286 : Expr := (Expr.pi e5285 e271)
private abbrev e5287 : Expr := (Expr.pi e5281 e5286)
private abbrev e5288 : Expr := (Expr.pi e0 e5287)
private abbrev e5289 : Expr := (Expr.pi e0 e5288)
private abbrev e5290 : Expr := (Expr.app e5282 e1)
private abbrev e5291 : Expr := (Expr.app e5290 e7)
private abbrev e5292 : Expr := (Expr.app e5291 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e5294 : Expr := (Expr.pi e5292 e5293)
private abbrev e5295 : Expr := (Expr.pi e5281 e5294)
private abbrev e5296 : Expr := (Expr.pi e0 e5295)
private abbrev e5297 : Expr := (Expr.app e5290 e1)
private abbrev e5298 : Expr := (Expr.app e5297 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e5301 : Expr := (Expr.pi e5298 e5300)
private abbrev e5302 : Expr := (Expr.pi e5281 e5301)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5306 : Expr := (Expr.app e5297 e1)
private abbrev e5307 : Expr := (Expr.pi e5306 e334)
private abbrev e5308 : Expr := (Expr.app e325 e5)
private abbrev e5309 : Expr := (Expr.app e5282 e7)
private abbrev e5310 : Expr := (Expr.app e5309 e7)
private abbrev e5311 : Expr := (Expr.app e5310 e7)
private abbrev e5312 : Expr := (Expr.pi e5308 e5311)
private abbrev e5313 : Expr := (Expr.pi e0 e5312)
private abbrev e5314 : Expr := (Expr.pi e326 e5306)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e5322 : Expr := (Expr.app e542 e539)
private abbrev e5323 : Expr := (Expr.pi e5322 e1)
private abbrev e5332 : Expr := (Expr.lam e5285 e276)
private abbrev e5333 : Expr := (Expr.lam e5281 e5332)
private abbrev e5334 : Expr := (Expr.lam e0 e5333)
private abbrev e5335 : Expr := (Expr.lam e0 e5334)
private abbrev e5336 : Expr := (Expr.app e5335 e1)
private abbrev e5337 : Expr := (Expr.app e5336 e1)
private abbrev e5338 : Expr := (Expr.app e5337 e1)
private abbrev e5339 : Expr := (Expr.app e5338 e522)
private abbrev e5342 : Expr := (Expr.lam e5292 e276)
private abbrev e5343 : Expr := (Expr.lam e5281 e5342)
private abbrev e5344 : Expr := (Expr.lam e0 e5343)
private abbrev e5345 : Expr := (Expr.app e5344 e1)
private abbrev e5346 : Expr := (Expr.lam e5298 e276)
private abbrev e5347 : Expr := (Expr.lam e5281 e5346)
private abbrev e5348 : Expr := (Expr.app e5347 e1)
private abbrev e5349 : Expr := (Expr.lam e5306 e276)
private abbrev e5350 : Expr := (Expr.app e5349 e522)
private abbrev e5351 : Expr := (Expr.proj 97 0 e522)
private abbrev e5354 : Expr := (Expr.const 98 [Level.zero,Level.zero,Level.zero])
private abbrev e5355 : Expr := (Expr.app e5354 e7)
private abbrev e5356 : Expr := (Expr.app e5355 e7)
private abbrev e5357 : Expr := (Expr.app e5356 e7)
private abbrev e5358 : Expr := (Expr.const 95 [Level.zero])
private abbrev e5359 : Expr := (Expr.app e5358 e45)
private abbrev e5360 : Expr := (Expr.app e5359 e8)
private abbrev e5361 : Expr := (Expr.app e5360 e7)
private abbrev e5362 : Expr := (Expr.app e5361 e5)
private abbrev e5363 : Expr := (Expr.lam e8 e5362)
private abbrev e5364 : Expr := (Expr.lam e7 e5363)
private abbrev e5365 : Expr := (Expr.app e5357 e5364)
private abbrev e5366 : Expr := (Expr.lam e5308 e5365)
private abbrev e5367 : Expr := (Expr.lam e0 e5366)
private abbrev e5368 : Expr := (Expr.app e5367 e1)
private abbrev e5369 : Expr := (Expr.app e5368 e521)
private abbrev e5370 : Expr := (Expr.app e5354 e1)
private abbrev e5371 : Expr := (Expr.app e5370 e1)
private abbrev e5372 : Expr := (Expr.app e5371 e1)
private abbrev e5373 : Expr := (Expr.app e5358 e1)
private abbrev e5374 : Expr := (Expr.app e5373 e8)
private abbrev e5375 : Expr := (Expr.app e5374 e7)
private abbrev e5376 : Expr := (Expr.app e5375 e5)
private abbrev e5377 : Expr := (Expr.lam e1 e5376)
private abbrev e5378 : Expr := (Expr.lam e1 e5377)
private abbrev e5379 : Expr := (Expr.app e5372 e5378)
private abbrev e5380 : Expr := (Expr.lam e326 e5379)
private abbrev e5381 : Expr := (Expr.app e5380 e521)
private abbrev e5382 : Expr := (Expr.app e5373 e521)
private abbrev e5383 : Expr := (Expr.app e5382 e7)
private abbrev e5384 : Expr := (Expr.app e5383 e5)
private abbrev e5385 : Expr := (Expr.lam e1 e5384)
private abbrev e5386 : Expr := (Expr.lam e1 e5385)
private abbrev e5387 : Expr := (Expr.app e5372 e5386)
private abbrev e5394 : Expr := (Expr.lam e5308 e310)
private abbrev e5395 : Expr := (Expr.lam e0 e5394)
private abbrev e5396 : Expr := (Expr.app e5395 e1)
private abbrev e5397 : Expr := (Expr.app e5396 e521)
private abbrev e5400 : Expr := (Expr.lam e326 e310)
private abbrev e5401 : Expr := (Expr.app e5400 e521)
private abbrev e5402 : Expr := (Expr.proj 92 0 e521)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e5420 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e5421 : Expr := (Expr.app e5420 e8)
private abbrev e5422 : Expr := (Expr.app e5421 e7)
private abbrev e5423 : Expr := (Expr.app e5422 e5)
private abbrev e5424 : Expr := (Expr.proj 7 0 e5423)
private abbrev e5425 : Expr := (Expr.lam e5419 e5424)
private abbrev e5426 : Expr := (Expr.lam e1 e5425)
private abbrev e5427 : Expr := (Expr.lam e5415 e5426)
private abbrev e5428 : Expr := (Expr.app e5427 e434)
private abbrev e5429 : Expr := (Expr.app e5428 e557)
private abbrev e5412 : Expr := (Expr.app e435 e557)
private abbrev e5430 : Expr := (Expr.app e5429 e514)
private abbrev e5413 : Expr := (Expr.app e5412 e514)
private abbrev e5432 : Expr := (Expr.app e434 e7)
private abbrev e5433 : Expr := (Expr.pi e439 e5432)
private abbrev e5434 : Expr := (Expr.pi e1 e5433)
private abbrev e5435 : Expr := (Expr.app e5420 e434)
private abbrev e5436 : Expr := (Expr.app e5435 e7)
private abbrev e5437 : Expr := (Expr.app e5436 e5)
private abbrev e5438 : Expr := (Expr.proj 7 0 e5437)
private abbrev e5439 : Expr := (Expr.lam e5434 e5438)
private abbrev e5440 : Expr := (Expr.lam e1 e5439)
private abbrev e5441 : Expr := (Expr.app e5440 e557)
private abbrev e5442 : Expr := (Expr.app e5435 e557)
private abbrev e5443 : Expr := (Expr.app e5442 e5)
private abbrev e5444 : Expr := (Expr.proj 7 0 e5443)
private abbrev e5445 : Expr := (Expr.lam e5434 e5444)
private abbrev e5446 : Expr := (Expr.app e5445 e514)
private abbrev e5447 : Expr := (Expr.app e5442 e514)
private abbrev e5448 : Expr := (Expr.proj 7 0 e5447)
private abbrev e5450 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5451 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5452 : Expr := (Expr.app e5451 e345)
private abbrev e5453 : Expr := (Expr.app e437 e45)
private abbrev e5454 : Expr := (Expr.app e5453 e5)
private abbrev e5455 : Expr := (Expr.app e5452 e5454)
private abbrev e5456 : Expr := (Expr.lam e1 e5455)
private abbrev e5457 : Expr := (Expr.app e5450 e5456)
private abbrev e5458 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5459 : Expr := (Expr.app e5458 e398)
private abbrev e5460 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e5461 : Expr := (Expr.app e5459 e5460)
private abbrev e5462 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e5463 : Expr := (Expr.app e340 e5462)
private abbrev e5464 : Expr := (Expr.app e5461 e5463)
private abbrev e5465 : Expr := (Expr.app e5464 e5462)
private abbrev e5466 : Expr := (Expr.app e5457 e5465)
private abbrev e5467 : Expr := (Expr.app e5458 e407)
private abbrev e5468 : Expr := (Expr.app e5451 e100)
private abbrev e5469 : Expr := (Expr.app e437 e50)
private abbrev e5470 : Expr := (Expr.app e5469 e7)
private abbrev e5471 : Expr := (Expr.app e5468 e5470)
private abbrev e5472 : Expr := (Expr.app e5467 e5471)
private abbrev e5473 : Expr := (Expr.app e5472 e415)
private abbrev e5474 : Expr := (Expr.app e5473 e5)
private abbrev e5475 : Expr := (Expr.lam e5455 e5474)
private abbrev e5476 : Expr := (Expr.lam e1 e5475)
private abbrev e5477 : Expr := (Expr.app e5466 e5476)
private abbrev e5478 : Expr := (Expr.app e5477 e7)
private abbrev e5479 : Expr := (Expr.lam e5419 e5478)
private abbrev e5480 : Expr := (Expr.lam e1 e5479)
private abbrev e5481 : Expr := (Expr.lam e5415 e5480)
private abbrev e5482 : Expr := (Expr.app e5481 e434)
private abbrev e5483 : Expr := (Expr.app e5482 e557)
private abbrev e5484 : Expr := (Expr.app e5483 e514)
private abbrev e5485 : Expr := (Expr.app e434 e5)
private abbrev e5486 : Expr := (Expr.app e5451 e5485)
private abbrev e5487 : Expr := (Expr.app e5486 e439)
private abbrev e5488 : Expr := (Expr.lam e1 e5487)
private abbrev e5489 : Expr := (Expr.app e5450 e5488)
private abbrev e5490 : Expr := (Expr.app e434 e339)
private abbrev e5491 : Expr := (Expr.app e5458 e5490)
private abbrev e5492 : Expr := (Expr.app e5491 e5460)
private abbrev e5493 : Expr := (Expr.app e5492 e5463)
private abbrev e5494 : Expr := (Expr.app e5493 e5462)
private abbrev e5495 : Expr := (Expr.app e5489 e5494)
private abbrev e5496 : Expr := (Expr.app e434 e40)
private abbrev e5497 : Expr := (Expr.app e5458 e5496)
private abbrev e5498 : Expr := (Expr.app e5451 e5432)
private abbrev e5499 : Expr := (Expr.app e438 e7)
private abbrev e5500 : Expr := (Expr.app e5498 e5499)
private abbrev e5501 : Expr := (Expr.app e5497 e5500)
private abbrev e5502 : Expr := (Expr.app e5501 e415)
private abbrev e5503 : Expr := (Expr.app e5502 e5)
private abbrev e5504 : Expr := (Expr.lam e5487 e5503)
private abbrev e5505 : Expr := (Expr.lam e1 e5504)
private abbrev e5506 : Expr := (Expr.app e5495 e5505)
private abbrev e5507 : Expr := (Expr.app e5506 e7)
private abbrev e5508 : Expr := (Expr.lam e5434 e5507)
private abbrev e5509 : Expr := (Expr.lam e1 e5508)
private abbrev e5510 : Expr := (Expr.app e5509 e557)
private abbrev e5511 : Expr := (Expr.app e5506 e557)
private abbrev e5512 : Expr := (Expr.lam e5434 e5511)
private abbrev e5513 : Expr := (Expr.app e5512 e514)
private abbrev e5514 : Expr := (Expr.app e514 e339)
private abbrev e5515 : Expr := (Expr.app e5514 e5462)
private abbrev e5516 : Expr := (Expr.app e5492 e5515)
private abbrev e5517 : Expr := (Expr.app e5516 e5462)
private abbrev e5518 : Expr := (Expr.app e5489 e5517)
private abbrev e5519 : Expr := (Expr.app e514 e40)
private abbrev e5520 : Expr := (Expr.app e5519 e5)
private abbrev e5521 : Expr := (Expr.app e5501 e5520)
private abbrev e5522 : Expr := (Expr.app e5521 e5)
private abbrev e5523 : Expr := (Expr.lam e5487 e5522)
private abbrev e5524 : Expr := (Expr.lam e1 e5523)
private abbrev e5525 : Expr := (Expr.app e5518 e5524)
private abbrev e5526 : Expr := (Expr.app e5525 e557)
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5531 : Expr := (Expr.app e5530 e539)
private abbrev e5532 : Expr := (Expr.app e5531 e556)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e5535 : Expr := (Expr.app e5534 e539)
private abbrev e5536 : Expr := (Expr.lam e5322 e533)
private abbrev e5537 : Expr := (Expr.app e5536 e556)
private abbrev e5538 : Expr := (Expr.proj 28 0 e556)
private abbrev e5539 : Expr := (Expr.app e554 e539)
private abbrev e5540 : Expr := (Expr.app e551 e539)
private abbrev e5541 : Expr := (Expr.app e5540 e539)
private abbrev e5542 : Expr := (Expr.app e37 e683)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e5560 : Expr := (Expr.app e5559 e5488)
private abbrev e5561 : Expr := (Expr.app e5560 e5517)
private abbrev e5562 : Expr := (Expr.app e5561 e5524)
private abbrev e5563 : Expr := (Expr.app e5562 e683)
private abbrev e5564 : Expr := (Expr.app e5488 e339)
private abbrev e5565 : Expr := (Expr.app e5488 e5)
private abbrev e5566 : Expr := (Expr.app e5488 e40)
private abbrev e5567 : Expr := (Expr.pi e5565 e5566)
private abbrev e5568 : Expr := (Expr.pi e1 e5567)
private abbrev e5569 : Expr := (Expr.app e5489 e8)
private abbrev e5570 : Expr := (Expr.app e5569 e7)
private abbrev e5571 : Expr := (Expr.app e5570 e5)
private abbrev e5572 : Expr := (Expr.app e771 e5571)
private abbrev e5573 : Expr := (Expr.lam e1 e5572)
private abbrev e5574 : Expr := (Expr.lam e5568 e5573)
private abbrev e5575 : Expr := (Expr.lam e5564 e5574)
private abbrev e5576 : Expr := (Expr.app e5575 e5517)
private abbrev e5577 : Expr := (Expr.app e5518 e7)
private abbrev e5578 : Expr := (Expr.app e5577 e5)
private abbrev e5579 : Expr := (Expr.app e771 e5578)
private abbrev e5580 : Expr := (Expr.lam e1 e5579)
private abbrev e5581 : Expr := (Expr.lam e5568 e5580)
private abbrev e5582 : Expr := (Expr.app e5581 e5524)
private abbrev e5583 : Expr := (Expr.app e5524 e5)
private abbrev e5584 : Expr := (Expr.app e5525 e5)
private abbrev e5585 : Expr := (Expr.app e5583 e5584)
private abbrev e5586 : Expr := (Expr.lam e1 e5585)
private abbrev e5587 : Expr := (Expr.app e5586 e683)
private abbrev e5588 : Expr := (Expr.app e5524 e683)
private abbrev e5589 : Expr := (Expr.app e5525 e683)
private abbrev e5590 : Expr := (Expr.app e5588 e5589)
private abbrev e5591 : Expr := (Expr.app e434 e683)
private abbrev e5592 : Expr := (Expr.app e5451 e5591)
private abbrev e5593 : Expr := (Expr.app e438 e683)
private abbrev e5594 : Expr := (Expr.app e5592 e5593)
private abbrev e5595 : Expr := (Expr.app e434 e5542)
private abbrev e5596 : Expr := (Expr.app e5458 e5595)
private abbrev e5597 : Expr := (Expr.app e5596 e5594)
private abbrev e5598 : Expr := (Expr.app e514 e5542)
private abbrev e5599 : Expr := (Expr.app e5598 e5)
private abbrev e5600 : Expr := (Expr.app e5597 e5599)
private abbrev e5601 : Expr := (Expr.app e5600 e5)
private abbrev e5602 : Expr := (Expr.lam e5594 e5601)
private abbrev e5603 : Expr := (Expr.app e5602 e5589)
private abbrev e5604 : Expr := (Expr.app e5598 e5589)
private abbrev e5605 : Expr := (Expr.app e5597 e5604)
private abbrev e5606 : Expr := (Expr.app e5605 e5589)
private abbrev e5608 : Expr := (Expr.app e513 e5542)
private abbrev e5609 : Expr := (Expr.app e5608 e5589)
private abbrev e5611 : Expr := (Expr.app e438 e5542)
private abbrev e5612 : Expr := (Expr.app e496 e5542)
private abbrev e5613 : Expr := (Expr.app e5612 e500)
private abbrev e5614 : Expr := (Expr.app e5613 e508)
private abbrev e5615 : Expr := (Expr.app e5614 e7)
private abbrev e5616 : Expr := (Expr.lam e1 e5615)
private abbrev e5617 : Expr := (Expr.lam e5611 e5616)
private abbrev e5618 : Expr := (Expr.app e5617 e5589)
private abbrev e5619 : Expr := (Expr.app e5614 e5589)
private abbrev e5620 : Expr := (Expr.lam e1 e5619)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5628 : Expr := (Expr.app e1971 e477)
private abbrev e5629 : Expr := (Expr.app e5628 e8)
private abbrev e5630 : Expr := (Expr.app e5629 e480)
private abbrev e5631 : Expr := (Expr.app e5630 e484)
private abbrev e5632 : Expr := (Expr.lam e448 e5631)
private abbrev e5633 : Expr := (Expr.lam e444 e5632)
private abbrev e5634 : Expr := (Expr.lam e1 e5633)
private abbrev e5635 : Expr := (Expr.lam e1 e5634)
private abbrev e5636 : Expr := (Expr.lam e5627 e5635)
private abbrev e5637 : Expr := (Expr.app e5636 e494)
private abbrev e5643 : Expr := (Expr.app e494 e5)
private abbrev e5644 : Expr := (Expr.app e5643 e339)
private abbrev e5645 : Expr := (Expr.pi e1 e5644)
private abbrev e5646 : Expr := (Expr.app e494 e7)
private abbrev e5647 : Expr := (Expr.app e5646 e445)
private abbrev e5648 : Expr := (Expr.pi e1 e5647)
private abbrev e5649 : Expr := (Expr.pi e1 e5648)
private abbrev e5650 : Expr := (Expr.app e494 e50)
private abbrev e5651 : Expr := (Expr.app e5650 e5)
private abbrev e5652 : Expr := (Expr.lam e1 e5651)
private abbrev e5653 : Expr := (Expr.app e1971 e5652)
private abbrev e5654 : Expr := (Expr.app e5653 e8)
private abbrev e5655 : Expr := (Expr.app e5654 e480)
private abbrev e5656 : Expr := (Expr.app e5655 e484)
private abbrev e5657 : Expr := (Expr.lam e5649 e5656)
private abbrev e5658 : Expr := (Expr.lam e5645 e5657)
private abbrev e5659 : Expr := (Expr.lam e1 e5658)
private abbrev e5660 : Expr := (Expr.lam e1 e5659)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e5780 : Expr := (Expr.app e5779 e5488)
private abbrev e5781 : Expr := (Expr.app e5780 e5517)
private abbrev e5782 : Expr := (Expr.app e5781 e5524)
private abbrev e5783 : Expr := (Expr.lam e5568 e7)
private abbrev e5784 : Expr := (Expr.lam e5564 e5783)
private abbrev e5785 : Expr := (Expr.app e5784 e5517)
private abbrev e5786 : Expr := (Expr.lam e5568 e5517)
private abbrev e5787 : Expr := (Expr.app e5786 e5524)
private abbrev e5773 : Expr := (Expr.proj 7 0 e5589)
private abbrev e5789 : Expr := (Expr.app e513 e339)
private abbrev e5790 : Expr := (Expr.app e5789 e5462)
private abbrev e5792 : Expr := (Expr.app e496 e339)
private abbrev e5793 : Expr := (Expr.app e5792 e500)
private abbrev e5794 : Expr := (Expr.app e5793 e508)
private abbrev e5795 : Expr := (Expr.app e5794 e7)
private abbrev e5796 : Expr := (Expr.lam e1 e5795)
private abbrev e5797 : Expr := (Expr.lam e498 e5796)
private abbrev e5798 : Expr := (Expr.app e5797 e5462)
private abbrev e5799 : Expr := (Expr.app e5794 e5462)
private abbrev e5800 : Expr := (Expr.lam e1 e5799)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e6079 : Expr := (Expr.lam e1 e0)
private abbrev e6117 : Expr := (Expr.app e6079 e339)
private abbrev e6118 : Expr := (Expr.app e6079 e5)
private abbrev e6119 : Expr := (Expr.app e6079 e40)
private abbrev e6120 : Expr := (Expr.pi e6118 e6119)
private abbrev e6121 : Expr := (Expr.pi e1 e6120)
private abbrev e6078 : Expr := (Expr.const 3 [(Level.succ (Level.succ Level.zero))])
private abbrev e6080 : Expr := (Expr.app e6078 e6079)
private abbrev e6122 : Expr := (Expr.app e6080 e8)
private abbrev e6123 : Expr := (Expr.app e6122 e7)
private abbrev e6124 : Expr := (Expr.app e6123 e5)
private abbrev e6125 : Expr := (Expr.app e771 e6124)
private abbrev e6126 : Expr := (Expr.lam e1 e6125)
private abbrev e6127 : Expr := (Expr.lam e6121 e6126)
private abbrev e6128 : Expr := (Expr.lam e6117 e6127)
private abbrev e6103 : Expr := (Expr.pi e1 e5303)
private abbrev e6104 : Expr := (Expr.app e6078 e45)
private abbrev e6105 : Expr := (Expr.app e6104 e8)
private abbrev e6106 : Expr := (Expr.app e6105 e7)
private abbrev e6107 : Expr := (Expr.app e6106 e5)
private abbrev e6108 : Expr := (Expr.app e771 e6107)
private abbrev e6109 : Expr := (Expr.lam e1 e6108)
private abbrev e6110 : Expr := (Expr.lam e344 e6109)
private abbrev e6111 : Expr := (Expr.lam e340 e6110)
private abbrev e6112 : Expr := (Expr.lam e6103 e6111)
private abbrev e6113 : Expr := (Expr.app e6112 e6079)
private abbrev e6129 : Expr := (Expr.app e6128 e5460)
private abbrev e6114 : Expr := (Expr.app e6113 e5460)
private abbrev e6081 : Expr := (Expr.app e6080 e5460)
private abbrev e6130 : Expr := (Expr.app e6081 e7)
private abbrev e6131 : Expr := (Expr.app e6130 e5)
private abbrev e6132 : Expr := (Expr.app e771 e6131)
private abbrev e6133 : Expr := (Expr.lam e1 e6132)
private abbrev e6134 : Expr := (Expr.lam e6121 e6133)
private abbrev e8886 : Expr := (Expr.fvar 4 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1915 : Expr := (Expr.const 177 [])
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e12067 : Expr := (Expr.fvar 5 e1)
private abbrev e12068 : Expr := (Expr.app e37 e12067)
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e18998 : Expr := (Expr.const 107 [Level.zero,Level.zero,Level.zero])
private abbrev e18999 : Expr := (Expr.app e18998 e8)
private abbrev e19000 : Expr := (Expr.app e18999 e7)
private abbrev e19001 : Expr := (Expr.app e19000 e5)
private abbrev e19002 : Expr := (Expr.pi e19001 e271)
private abbrev e19003 : Expr := (Expr.pi e5281 e19002)
private abbrev e19004 : Expr := (Expr.pi e0 e19003)
private abbrev e19005 : Expr := (Expr.pi e0 e19004)
private abbrev e19006 : Expr := (Expr.app e18998 e1)
private abbrev e19007 : Expr := (Expr.app e19006 e7)
private abbrev e19008 : Expr := (Expr.app e19007 e5)
private abbrev e19009 : Expr := (Expr.pi e19008 e5293)
private abbrev e19010 : Expr := (Expr.pi e5281 e19009)
private abbrev e19011 : Expr := (Expr.pi e0 e19010)
private abbrev e19012 : Expr := (Expr.app e19006 e1)
private abbrev e19013 : Expr := (Expr.app e19012 e5)
private abbrev e19014 : Expr := (Expr.pi e19013 e5300)
private abbrev e19015 : Expr := (Expr.pi e5281 e19014)
private abbrev e19016 : Expr := (Expr.app e19012 e1)
private abbrev e19017 : Expr := (Expr.pi e19016 e334)
private abbrev e19018 : Expr := (Expr.app e2164 e5)
private abbrev e19019 : Expr := (Expr.app e18998 e7)
private abbrev e19020 : Expr := (Expr.app e19019 e7)
private abbrev e19021 : Expr := (Expr.app e19020 e7)
private abbrev e19022 : Expr := (Expr.pi e19018 e19021)
private abbrev e19023 : Expr := (Expr.pi e0 e19022)
private abbrev e19024 : Expr := (Expr.pi e2165 e19016)
private abbrev e20883 : Expr := (Expr.pi e5415 e5415)
private abbrev e20884 : Expr := (Expr.app e1909 e4972)
private abbrev e20885 : Expr := (Expr.app e20884 e4964)
private abbrev e20886 : Expr := (Expr.pi e20885 e1)
private abbrev e20887 : Expr := (Expr.fvar 2 e20885)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e20879 : Expr := (Expr.app e3358 e4964)
private abbrev e20880 : Expr := (Expr.pi e20879 e1)
private abbrev e20881 : Expr := (Expr.pi e1 e20880)
private abbrev e3636 : Expr := (Expr.app e3358 e7)
private abbrev e3637 : Expr := (Expr.pi e3636 e1)
private abbrev e3638 : Expr := (Expr.pi e1 e3637)
private abbrev e3639 : Expr := (Expr.lam e1 e3638)
private abbrev e3640 : Expr := (Expr.app e437 e3639)
private abbrev e20878 : Expr := (Expr.app e3640 e4964)
private abbrev e20882 : Expr := (Expr.pi e20878 e20881)
private abbrev e20888 : Expr := (Expr.fvar 1 e20878)
private abbrev e3641 : Expr := (Expr.app e3640 e5)
private abbrev e3642 : Expr := (Expr.app e3358 e8)
private abbrev e3643 : Expr := (Expr.pi e3642 e1)
private abbrev e3644 : Expr := (Expr.pi e1 e3643)
private abbrev e3645 : Expr := (Expr.pi e3641 e3644)
private abbrev e3646 : Expr := (Expr.pi e1 e3645)
private abbrev e20876 : Expr := (Expr.pi e16117 e3646)
private abbrev e20877 : Expr := (Expr.fvar 1 e16117)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e3647 : Expr := (Expr.pi e2837 e3646)
private abbrev e3648 : Expr := (Expr.pi e1 e3647)
private abbrev e20936 : Expr := (Expr.app e3640 e5965)
private abbrev e20949 : Expr := (Expr.app e1909 e8886)
private abbrev e20950 : Expr := (Expr.app e20949 e5965)
private abbrev e20990 : Expr := (Expr.pi e1911 e0)
private abbrev e20991 : Expr := (Expr.pi e1 e20990)
private abbrev e20992 : Expr := (Expr.pi e20991 e1990)
private abbrev e20993 : Expr := (Expr.pi e1 e20992)
private abbrev e3649 : Expr := (Expr.const 184 [(Level.succ Level.zero)])
private abbrev e20952 : Expr := (Expr.app e20949 e5)
private abbrev e20994 : Expr := (Expr.pi e20952 e0)
private abbrev e20995 : Expr := (Expr.pi e1 e20994)
private abbrev e20958 : Expr := (Expr.app e20949 e445)
private abbrev e20996 : Expr := (Expr.pi e20958 e1985)
private abbrev e20997 : Expr := (Expr.pi e1 e20996)
private abbrev e20998 : Expr := (Expr.pi e20997 e80)
private abbrev e20999 : Expr := (Expr.pi e20952 e20998)
private abbrev e21000 : Expr := (Expr.pi e1 e20999)
private abbrev e21001 : Expr := (Expr.pi e20995 e21000)
private abbrev e20951 : Expr := (Expr.app e3649 e8886)
private abbrev e21002 : Expr := (Expr.app e20949 e12067)
private abbrev e21003 : Expr := (Expr.app e3640 e12067)
private abbrev e21004 : Expr := (Expr.pi e21003 e1)
private abbrev e21007 : Expr := (Expr.fvar 6 e21003)
private abbrev e21008 : Expr := (Expr.pi e21002 e0)
private abbrev e21005 : Expr := (Expr.lam e21002 e21004)
private abbrev e21006 : Expr := (Expr.fvar 6 e21002)
private abbrev e3651 : Expr := (Expr.app e3640 e7)
private abbrev e3652 : Expr := (Expr.pi e3651 e1)
private abbrev e20953 : Expr := (Expr.lam e20952 e3652)
private abbrev e20954 : Expr := (Expr.lam e1 e20953)
private abbrev e21009 : Expr := (Expr.app e20954 e40)
private abbrev e21010 : Expr := (Expr.app e21009 e5)
private abbrev e21011 : Expr := (Expr.pi e20958 e21010)
private abbrev e21012 : Expr := (Expr.pi e1 e21011)
private abbrev e21013 : Expr := (Expr.app e20954 e8)
private abbrev e21014 : Expr := (Expr.app e21013 e7)
private abbrev e21015 : Expr := (Expr.pi e21012 e21014)
private abbrev e21016 : Expr := (Expr.pi e20952 e21015)
private abbrev e21017 : Expr := (Expr.pi e1 e21016)
private abbrev e20955 : Expr := (Expr.app e20951 e20954)
private abbrev e21018 : Expr := (Expr.app e20954 e5965)
private abbrev e21019 : Expr := (Expr.app e21018 e7)
private abbrev e21020 : Expr := (Expr.pi e21012 e21019)
private abbrev e21021 : Expr := (Expr.pi e20950 e21020)
private abbrev e20956 : Expr := (Expr.app e20955 e5965)
private abbrev e20986 : Expr := (Expr.fvar 5 e20950)
private abbrev e21022 : Expr := (Expr.app e21018 e20986)
private abbrev e21023 : Expr := (Expr.pi e21012 e21022)
private abbrev e20987 : Expr := (Expr.app e20956 e20986)
private abbrev e21024 : Expr := (Expr.app e20949 e12068)
private abbrev e21025 : Expr := (Expr.app e3640 e12068)
private abbrev e21056 : Expr := (Expr.pi e0 e3666)
private abbrev e3698 : Expr := (Expr.const 166 [(Level.succ Level.zero)])
private abbrev e4033 : Expr := (Expr.pi e7 e1)
private abbrev e21057 : Expr := (Expr.pi e765 e1)
private abbrev e21058 : Expr := (Expr.pi e21057 e1)
private abbrev e21059 : Expr := (Expr.pi e4033 e21058)
private abbrev e21060 : Expr := (Expr.pi e3660 e21059)
private abbrev e21061 : Expr := (Expr.pi e9 e21060)
private abbrev e3699 : Expr := (Expr.app e3698 e1)
private abbrev e20959 : Expr := (Expr.app e4965 e8886)
private abbrev e21062 : Expr := (Expr.app e1868 e20959)
private abbrev e21063 : Expr := (Expr.pi e20959 e1)
private abbrev e20977 : Expr := (Expr.app e764 e20959)
private abbrev e21064 : Expr := (Expr.pi e20977 e1)
private abbrev e21065 : Expr := (Expr.pi e21064 e1)
private abbrev e21066 : Expr := (Expr.pi e21063 e21065)
private abbrev e21067 : Expr := (Expr.pi e21062 e21066)
private abbrev e20960 : Expr := (Expr.app e3699 e20959)
private abbrev e4966 : Expr := (Expr.app e4965 e5)
private abbrev e11416 : Expr := (Expr.app e1868 e4966)
private abbrev e11417 : Expr := (Expr.pi e1 e11416)
private abbrev e20890 : Expr := (Expr.app e1915 e4964)
private abbrev e20961 : Expr := (Expr.app e20890 e8886)
private abbrev e20962 : Expr := (Expr.app e20960 e20961)
private abbrev e21047 : Expr := (Expr.fvar 7 e21025)
private abbrev e21074 : Expr := (Expr.app e5451 e360)
private abbrev e21075 : Expr := (Expr.app e21074 e5)
private abbrev e21076 : Expr := (Expr.lam e0 e21075)
private abbrev e21077 : Expr := (Expr.lam e1 e21076)
private abbrev e21078 : Expr := (Expr.app e6081 e21077)
private abbrev e21079 : Expr := (Expr.app e21078 e5)
private abbrev e21080 : Expr := (Expr.lam e1 e21079)
private abbrev e21081 : Expr := (Expr.lam e5415 e21080)
private abbrev e21082 : Expr := (Expr.app e21081 e3639)
private abbrev e21083 : Expr := (Expr.app e21082 e12068)
private abbrev e21084 : Expr := (Expr.app e3639 e7)
private abbrev e21085 : Expr := (Expr.app e5451 e21084)
private abbrev e21086 : Expr := (Expr.app e21085 e5)
private abbrev e21087 : Expr := (Expr.lam e0 e21086)
private abbrev e21088 : Expr := (Expr.lam e1 e21087)
private abbrev e21089 : Expr := (Expr.app e6081 e21088)
private abbrev e21090 : Expr := (Expr.app e21089 e5)
private abbrev e21091 : Expr := (Expr.lam e1 e21090)
private abbrev e21092 : Expr := (Expr.app e21091 e12068)
private abbrev e21093 : Expr := (Expr.app e21089 e12068)
private abbrev e21094 : Expr := (Expr.app e6114 e21088)
private abbrev e21095 : Expr := (Expr.app e21094 e12067)
private abbrev e21096 : Expr := (Expr.app e6134 e21088)
private abbrev e21097 : Expr := (Expr.app e21088 e5)
private abbrev e21098 : Expr := (Expr.app e21097 e21090)
private abbrev e21099 : Expr := (Expr.lam e1 e21098)
private abbrev e21100 : Expr := (Expr.app e21099 e12067)
private abbrev e21101 : Expr := (Expr.app e21088 e12067)
private abbrev e21102 : Expr := (Expr.app e21089 e12067)
private abbrev e21103 : Expr := (Expr.app e21101 e21102)
private abbrev e21104 : Expr := (Expr.app e3639 e12067)
private abbrev e21105 : Expr := (Expr.app e5451 e21104)
private abbrev e21106 : Expr := (Expr.app e21105 e5)
private abbrev e21107 : Expr := (Expr.lam e0 e21106)
private abbrev e21108 : Expr := (Expr.app e21107 e21102)
private abbrev e21109 : Expr := (Expr.app e21105 e21102)
private abbrev e21048 : Expr := (Expr.proj 7 0 e21047)
private abbrev e21116 : Expr := (Expr.app e3358 e12067)
private abbrev e21117 : Expr := (Expr.pi e21116 e1)
private abbrev e21118 : Expr := (Expr.pi e1 e21117)
private abbrev e20963 : Expr := (Expr.app e3407 e8886)
private abbrev e20964 : Expr := (Expr.app e20963 e4964)
private abbrev e21119 : Expr := (Expr.app e1909 e20964)
private abbrev e21120 : Expr := (Expr.app e21119 e12067)
private abbrev e21121 : Expr := (Expr.pi e21120 e1)
private abbrev e21049 : Expr := (Expr.app e21048 e20964)
private abbrev e3707 : Expr := (Expr.const 189 [])
private abbrev e21122 : Expr := (Expr.app e109 e8886)
private abbrev e21123 : Expr := (Expr.app e20949 e3333)
private abbrev e21124 : Expr := (Expr.app e20963 e50)
private abbrev e21125 : Expr := (Expr.app e1909 e21124)
private abbrev e21126 : Expr := (Expr.app e21125 e45)
private abbrev e21127 : Expr := (Expr.pi e21123 e21126)
private abbrev e21128 : Expr := (Expr.pi e21122 e21127)
private abbrev e21129 : Expr := (Expr.pi e2843 e21128)
private abbrev e21130 : Expr := (Expr.pi e1 e21129)
private abbrev e21131 : Expr := (Expr.pi e1 e21130)
private abbrev e20966 : Expr := (Expr.app e3707 e8886)
private abbrev e21132 : Expr := (Expr.app e21119 e45)
private abbrev e21133 : Expr := (Expr.pi e21123 e21132)
private abbrev e21134 : Expr := (Expr.pi e20959 e21133)
private abbrev e21135 : Expr := (Expr.pi e16117 e21134)
private abbrev e21136 : Expr := (Expr.pi e1 e21135)
private abbrev e20967 : Expr := (Expr.app e20966 e4964)
private abbrev e21137 : Expr := (Expr.app e523 e12067)
private abbrev e21138 : Expr := (Expr.app e21137 e557)
private abbrev e21139 : Expr := (Expr.app e20949 e21138)
private abbrev e21140 : Expr := (Expr.pi e21139 e21120)
private abbrev e21141 : Expr := (Expr.pi e20959 e21140)
private abbrev e21142 : Expr := (Expr.pi e16117 e21141)
private abbrev e21026 : Expr := (Expr.app e20967 e12067)
private abbrev e21027 : Expr := (Expr.app e21026 e20877)
private abbrev e21068 : Expr := (Expr.fvar 8 e20959)
private abbrev e21069 : Expr := (Expr.app e21027 e21068)
private abbrev e21038 : Expr := (Expr.fvar 6 e21024)
private abbrev e21143 : Expr := (Expr.app e11459 e8886)
private abbrev e21144 : Expr := (Expr.app e21143 e12068)
private abbrev e21145 : Expr := (Expr.app e21143 e21138)
private abbrev e21146 : Expr := (Expr.app e11464 e8886)
private abbrev e21147 : Expr := (Expr.app e21146 e21138)
private abbrev e21148 : Expr := (Expr.app e21146 e12068)
private abbrev e21149 : Expr := (Expr.app e1906 e8886)
private abbrev e21150 : Expr := (Expr.app e21149 e12068)
private abbrev e21151 : Expr := (Expr.app e21149 e21138)
private abbrev e21152 : Expr := (Expr.app e5339 e12067)
private abbrev e21153 : Expr := (Expr.app e21152 e557)
private abbrev e21154 : Expr := (Expr.app e5351 e12067)
private abbrev e21155 : Expr := (Expr.app e21154 e557)
private abbrev e21156 : Expr := (Expr.app e5386 e12067)
private abbrev e21157 : Expr := (Expr.app e5382 e12067)
private abbrev e21158 : Expr := (Expr.app e21157 e5)
private abbrev e21159 : Expr := (Expr.lam e1 e21158)
private abbrev e21160 : Expr := (Expr.app e21159 e557)
private abbrev e21161 : Expr := (Expr.app e21157 e557)
private abbrev e21162 : Expr := (Expr.app e5397 e12067)
private abbrev e21163 : Expr := (Expr.app e21162 e557)
private abbrev e21164 : Expr := (Expr.app e5402 e12067)
private abbrev e21165 : Expr := (Expr.app e21164 e557)
private abbrev e21166 : Expr := (Expr.app e519 e12067)
private abbrev e21167 : Expr := (Expr.app e21166 e557)
private abbrev e21170 : Expr := (Expr.app e515 e12067)
private abbrev e21171 : Expr := (Expr.lam e1 e21170)
private abbrev e21168 : Expr := (Expr.app e518 e12067)
private abbrev e21172 : Expr := (Expr.app e21171 e557)
private abbrev e21169 : Expr := (Expr.app e21168 e557)
private abbrev e21173 : Expr := (Expr.app e5413 e12067)
private abbrev e21174 : Expr := (Expr.app e5430 e12067)
private abbrev e21175 : Expr := (Expr.app e5448 e12067)
private abbrev e21176 : Expr := (Expr.app e5604 e12067)
private abbrev e21177 : Expr := (Expr.app e5609 e12067)
private abbrev e21178 : Expr := (Expr.app e5620 e12067)
private abbrev e21179 : Expr := (Expr.app e495 e12067)
private abbrev e21180 : Expr := (Expr.app e21179 e5542)
private abbrev e21181 : Expr := (Expr.app e21180 e500)
private abbrev e21182 : Expr := (Expr.app e21181 e508)
private abbrev e21183 : Expr := (Expr.app e21182 e5589)
private abbrev e21184 : Expr := (Expr.app e5637 e12067)
private abbrev e21185 : Expr := (Expr.app e21184 e5542)
private abbrev e21186 : Expr := (Expr.app e21185 e500)
private abbrev e21187 : Expr := (Expr.app e21186 e508)
private abbrev e21188 : Expr := (Expr.app e21187 e5589)
private abbrev e21189 : Expr := (Expr.app e5660 e12067)
private abbrev e21190 : Expr := (Expr.app e494 e12067)
private abbrev e21191 : Expr := (Expr.app e21190 e5)
private abbrev e21192 : Expr := (Expr.lam e1 e21191)
private abbrev e21193 : Expr := (Expr.app e1971 e21192)
private abbrev e21194 : Expr := (Expr.app e21193 e8)
private abbrev e21195 : Expr := (Expr.app e7 e12067)
private abbrev e21196 : Expr := (Expr.app e21194 e21195)
private abbrev e21197 : Expr := (Expr.app e21195 e5)
private abbrev e21198 : Expr := (Expr.lam e1 e21197)
private abbrev e21199 : Expr := (Expr.app e21196 e21198)
private abbrev e21200 : Expr := (Expr.lam e5649 e21199)
private abbrev e21201 : Expr := (Expr.lam e5645 e21200)
private abbrev e21202 : Expr := (Expr.lam e1 e21201)
private abbrev e21203 : Expr := (Expr.app e21202 e5542)
private abbrev e21204 : Expr := (Expr.app e21193 e5542)
private abbrev e21205 : Expr := (Expr.app e21204 e21195)
private abbrev e21206 : Expr := (Expr.app e21205 e21198)
private abbrev e21207 : Expr := (Expr.lam e5649 e21206)
private abbrev e21208 : Expr := (Expr.lam e5645 e21207)
private abbrev e21209 : Expr := (Expr.app e21208 e500)
private abbrev e21210 : Expr := (Expr.app e500 e12067)
private abbrev e21211 : Expr := (Expr.app e21204 e21210)
private abbrev e21212 : Expr := (Expr.app e21211 e21198)
private abbrev e21213 : Expr := (Expr.lam e5649 e21212)
private abbrev e21214 : Expr := (Expr.app e21213 e508)
private abbrev e21215 : Expr := (Expr.app e508 e12067)
private abbrev e21216 : Expr := (Expr.app e21215 e5)
private abbrev e21217 : Expr := (Expr.lam e1 e21216)
private abbrev e21218 : Expr := (Expr.app e21211 e21217)
private abbrev e21219 : Expr := (Expr.app e21218 e5589)
private abbrev e21220 : Expr := (Expr.app e5698 e21192)
private abbrev e21221 : Expr := (Expr.app e21220 e5542)
private abbrev e21222 : Expr := (Expr.app e21221 e21210)
private abbrev e21223 : Expr := (Expr.app e21222 e21217)
private abbrev e21224 : Expr := (Expr.app e21223 e5589)
private abbrev e21225 : Expr := (Expr.app e21192 e339)
private abbrev e21226 : Expr := (Expr.app e21192 e445)
private abbrev e21227 : Expr := (Expr.pi e1 e21226)
private abbrev e21228 : Expr := (Expr.app e5450 e21192)
private abbrev e21229 : Expr := (Expr.app e21228 e7)
private abbrev e21230 : Expr := (Expr.app e21192 e5)
private abbrev e21231 : Expr := (Expr.lam e21230 e90)
private abbrev e21232 : Expr := (Expr.lam e1 e21231)
private abbrev e21233 : Expr := (Expr.app e21229 e21232)
private abbrev e21234 : Expr := (Expr.app e21233 e8)
private abbrev e21235 : Expr := (Expr.lam e21227 e21234)
private abbrev e21236 : Expr := (Expr.lam e21225 e21235)
private abbrev e21237 : Expr := (Expr.lam e1 e21236)
private abbrev e21238 : Expr := (Expr.app e21237 e5542)
private abbrev e21239 : Expr := (Expr.app e21233 e5542)
private abbrev e21240 : Expr := (Expr.lam e21227 e21239)
private abbrev e21241 : Expr := (Expr.lam e21225 e21240)
private abbrev e21242 : Expr := (Expr.app e21241 e21210)
private abbrev e21243 : Expr := (Expr.app e21228 e21210)
private abbrev e21244 : Expr := (Expr.app e21243 e21232)
private abbrev e21245 : Expr := (Expr.app e21244 e5542)
private abbrev e21246 : Expr := (Expr.lam e21227 e21245)
private abbrev e21247 : Expr := (Expr.app e21246 e21217)
private abbrev e21248 : Expr := (Expr.app e21217 e7)
private abbrev e21249 : Expr := (Expr.lam e21230 e21248)
private abbrev e21250 : Expr := (Expr.lam e1 e21249)
private abbrev e21251 : Expr := (Expr.app e21243 e21250)
private abbrev e21252 : Expr := (Expr.app e21251 e5542)
private abbrev e21253 : Expr := (Expr.app e5559 e21192)
private abbrev e21254 : Expr := (Expr.app e21253 e21210)
private abbrev e21255 : Expr := (Expr.app e21254 e21250)
private abbrev e21256 : Expr := (Expr.app e21255 e683)
private abbrev e21257 : Expr := (Expr.app e21192 e40)
private abbrev e21258 : Expr := (Expr.pi e21230 e21257)
private abbrev e21259 : Expr := (Expr.pi e1 e21258)
private abbrev e21260 : Expr := (Expr.app e21228 e8)
private abbrev e21261 : Expr := (Expr.app e21260 e7)
private abbrev e21262 : Expr := (Expr.app e21261 e5)
private abbrev e21263 : Expr := (Expr.app e771 e21262)
private abbrev e21264 : Expr := (Expr.lam e1 e21263)
private abbrev e21265 : Expr := (Expr.lam e21259 e21264)
private abbrev e21266 : Expr := (Expr.lam e21225 e21265)
private abbrev e21267 : Expr := (Expr.app e21266 e21210)
private abbrev e21268 : Expr := (Expr.app e21243 e7)
private abbrev e21269 : Expr := (Expr.app e21268 e5)
private abbrev e21270 : Expr := (Expr.app e771 e21269)
private abbrev e21271 : Expr := (Expr.lam e1 e21270)
private abbrev e21272 : Expr := (Expr.lam e21259 e21271)
private abbrev e21273 : Expr := (Expr.app e21272 e21250)
private abbrev e21274 : Expr := (Expr.app e21250 e5)
private abbrev e21275 : Expr := (Expr.app e21251 e5)
private abbrev e21276 : Expr := (Expr.app e21274 e21275)
private abbrev e21277 : Expr := (Expr.lam e1 e21276)
private abbrev e21278 : Expr := (Expr.app e21277 e683)
private abbrev e21279 : Expr := (Expr.app e21250 e683)
private abbrev e21280 : Expr := (Expr.app e21251 e683)
private abbrev e21281 : Expr := (Expr.app e21279 e21280)
private abbrev e21282 : Expr := (Expr.app e21192 e683)
private abbrev e21283 : Expr := (Expr.app e21217 e683)
private abbrev e21284 : Expr := (Expr.lam e21282 e21283)
private abbrev e21285 : Expr := (Expr.app e21284 e21280)
private abbrev e21286 : Expr := (Expr.app e21215 e683)
private abbrev e21287 : Expr := (Expr.app e503 e12067)
private abbrev e21288 : Expr := (Expr.app e37 e21287)
private abbrev e21289 : Expr := (Expr.lam e502 e21288)
private abbrev e21290 : Expr := (Expr.lam e1 e21289)
private abbrev e21291 : Expr := (Expr.app e21290 e683)
private abbrev e21292 : Expr := (Expr.lam e5611 e21288)
private abbrev e21293 : Expr := (Expr.app e21292 e5589)
private abbrev e21294 : Expr := (Expr.app e5773 e12067)
private abbrev e21295 : Expr := (Expr.app e37 e21294)
private abbrev e21296 : Expr := (Expr.app e5515 e12067)
private abbrev e21297 : Expr := (Expr.app e5790 e12067)
private abbrev e21298 : Expr := (Expr.app e5800 e12067)
private abbrev e21299 : Expr := (Expr.app e21179 e339)
private abbrev e21300 : Expr := (Expr.app e21299 e500)
private abbrev e21301 : Expr := (Expr.app e21300 e508)
private abbrev e21302 : Expr := (Expr.app e21301 e5462)
private abbrev e21303 : Expr := (Expr.app e21184 e339)
private abbrev e21304 : Expr := (Expr.app e21303 e500)
private abbrev e21305 : Expr := (Expr.app e21304 e508)
private abbrev e21306 : Expr := (Expr.app e21305 e5462)
private abbrev e21307 : Expr := (Expr.app e21202 e339)
private abbrev e21308 : Expr := (Expr.app e21193 e339)
private abbrev e21309 : Expr := (Expr.app e21308 e21195)
private abbrev e21310 : Expr := (Expr.app e21309 e21198)
private abbrev e21311 : Expr := (Expr.lam e5649 e21310)
private abbrev e21312 : Expr := (Expr.lam e5645 e21311)
private abbrev e21313 : Expr := (Expr.app e21312 e500)
private abbrev e21314 : Expr := (Expr.app e21308 e21210)
private abbrev e21315 : Expr := (Expr.app e21314 e21198)
private abbrev e21316 : Expr := (Expr.lam e5649 e21315)
private abbrev e21317 : Expr := (Expr.app e21316 e508)
private abbrev e21318 : Expr := (Expr.app e21314 e21217)
private abbrev e21319 : Expr := (Expr.app e21318 e5462)
private abbrev e21320 : Expr := (Expr.app e21220 e339)
private abbrev e21321 : Expr := (Expr.app e21320 e21210)
private abbrev e21322 : Expr := (Expr.app e21321 e21217)
private abbrev e21323 : Expr := (Expr.app e21322 e5462)
private abbrev e21324 : Expr := (Expr.app e21237 e339)
private abbrev e21325 : Expr := (Expr.app e21233 e339)
private abbrev e21326 : Expr := (Expr.lam e21227 e21325)
private abbrev e21327 : Expr := (Expr.lam e21225 e21326)
private abbrev e21328 : Expr := (Expr.app e21327 e21210)
private abbrev e21329 : Expr := (Expr.app e21244 e339)
private abbrev e21330 : Expr := (Expr.lam e21227 e21329)
private abbrev e21331 : Expr := (Expr.app e21330 e21217)
private abbrev e21332 : Expr := (Expr.app e21251 e339)
private abbrev e21333 : Expr := (Expr.app e5779 e21192)
private abbrev e21334 : Expr := (Expr.app e21333 e21210)
private abbrev e21335 : Expr := (Expr.app e21334 e21250)
private abbrev e21336 : Expr := (Expr.lam e21259 e7)
private abbrev e21337 : Expr := (Expr.lam e21225 e21336)
private abbrev e21338 : Expr := (Expr.app e21337 e21210)
private abbrev e21339 : Expr := (Expr.lam e21259 e21210)
private abbrev e21340 : Expr := (Expr.app e21339 e21250)
private abbrev e21341 : Expr := (Expr.lam e498 e12067)
private abbrev e21342 : Expr := (Expr.app e21341 e5462)
private abbrev e21070 : Expr := (Expr.app e21069 e21038)
private abbrev e21071 : Expr := (Expr.app e21049 e21070)
private abbrev e21072 : Expr := (Expr.app e523 e21071)
private abbrev e21073 : Expr := (Expr.app e21072 e557)
private abbrev e21028 : Expr := (Expr.app e21027 e5)
private abbrev e21039 : Expr := (Expr.app e21028 e21038)
private abbrev e21050 : Expr := (Expr.app e21049 e21039)
private abbrev e21051 : Expr := (Expr.app e523 e21050)
private abbrev e21052 : Expr := (Expr.app e21051 e557)
private abbrev e21053 : Expr := (Expr.lam e20959 e21052)
private abbrev e21054 : Expr := (Expr.app e20962 e21053)
private abbrev e20978 : Expr := (Expr.lam e20977 e686)
private abbrev e21343 : Expr := (Expr.fvar 5 e20977)
private abbrev e21055 : Expr := (Expr.app e21054 e20978)
private abbrev e21344 : Expr := (Expr.pi e21025 e1)
private abbrev e3343 : Expr := (Expr.proj 7 0 e7)
private abbrev e20965 : Expr := (Expr.app e3343 e20964)
private abbrev e21040 : Expr := (Expr.app e20965 e21039)
private abbrev e21041 : Expr := (Expr.app e523 e21040)
private abbrev e21042 : Expr := (Expr.app e21041 e557)
private abbrev e21043 : Expr := (Expr.lam e20959 e21042)
private abbrev e21044 : Expr := (Expr.app e20962 e21043)
private abbrev e21045 : Expr := (Expr.app e21044 e20978)
private abbrev e21046 : Expr := (Expr.lam e21025 e21045)
private abbrev e21345 : Expr := (Expr.pi e21024 e21344)
private abbrev e21029 : Expr := (Expr.app e21028 e8)
private abbrev e21030 : Expr := (Expr.app e20965 e21029)
private abbrev e21031 : Expr := (Expr.app e523 e21030)
private abbrev e21032 : Expr := (Expr.app e21031 e557)
private abbrev e21033 : Expr := (Expr.lam e20959 e21032)
private abbrev e21034 : Expr := (Expr.app e20962 e21033)
private abbrev e21035 : Expr := (Expr.app e21034 e20978)
private abbrev e21036 : Expr := (Expr.lam e21025 e21035)
private abbrev e21037 : Expr := (Expr.lam e21024 e21036)
private abbrev e3659 : Expr := (Expr.app e3640 e40)
private abbrev e21346 : Expr := (Expr.pi e3659 e1)
private abbrev e21347 : Expr := (Expr.pi e20958 e21346)
private abbrev e21348 : Expr := (Expr.pi e1 e21347)
private abbrev e20968 : Expr := (Expr.app e20967 e45)
private abbrev e20969 : Expr := (Expr.app e20968 e20877)
private abbrev e20970 : Expr := (Expr.app e20969 e5)
private abbrev e20971 : Expr := (Expr.app e20970 e8)
private abbrev e20972 : Expr := (Expr.app e20965 e20971)
private abbrev e20973 : Expr := (Expr.app e523 e20972)
private abbrev e20974 : Expr := (Expr.app e20973 e557)
private abbrev e20975 : Expr := (Expr.lam e20959 e20974)
private abbrev e20976 : Expr := (Expr.app e20962 e20975)
private abbrev e20979 : Expr := (Expr.app e20976 e20978)
private abbrev e20980 : Expr := (Expr.lam e3659 e20979)
private abbrev e20981 : Expr := (Expr.lam e20958 e20980)
private abbrev e20982 : Expr := (Expr.lam e1 e20981)
private abbrev e21353 : Expr := (Expr.lam e21024 e21344)
private abbrev e21349 : Expr := (Expr.app e20954 e12068)
private abbrev e21354 : Expr := (Expr.app e21353 e21038)
private abbrev e21352 : Expr := (Expr.app e21349 e21038)
private abbrev e21350 : Expr := (Expr.app e21349 e5)
private abbrev e21351 : Expr := (Expr.pi e21024 e21350)
private abbrev e20988 : Expr := (Expr.app e20987 e20982)
private abbrev e21355 : Expr := (Expr.pi e20936 e1)
private abbrev e21356 : Expr := (Expr.lam e20950 e21355)
private abbrev e21357 : Expr := (Expr.app e21356 e20986)
private abbrev e20945 : Expr := (Expr.fvar 3 e20936)
private abbrev e20989 : Expr := (Expr.app e20988 e20945)
private abbrev e21358 : Expr := (Expr.pi e20950 e1)
private abbrev e20957 : Expr := (Expr.app e20956 e5)
private abbrev e20983 : Expr := (Expr.app e20957 e20982)
private abbrev e20984 : Expr := (Expr.app e20983 e20945)
private abbrev e20985 : Expr := (Expr.lam e20950 e20984)
private abbrev e20937 : Expr := (Expr.app e3358 e5965)
private abbrev e21359 : Expr := (Expr.pi e20937 e1)
private abbrev e21360 : Expr := (Expr.pi e1 e21359)
private abbrev e3650 : Expr := (Expr.app e3649 e7)
private abbrev e3653 : Expr := (Expr.lam e1982 e3652)
private abbrev e3654 : Expr := (Expr.lam e1 e3653)
private abbrev e3655 : Expr := (Expr.app e3650 e3654)
private abbrev e20938 : Expr := (Expr.app e3655 e5965)
private abbrev e20939 : Expr := (Expr.app e20938 e5)
private abbrev e3658 : Expr := (Expr.app e1981 e445)
private abbrev e7141 : Expr := (Expr.app e4965 e50)
private abbrev e20889 : Expr := (Expr.app e3699 e7141)
private abbrev e20891 : Expr := (Expr.app e20890 e50)
private abbrev e20892 : Expr := (Expr.app e20889 e20891)
private abbrev e20893 : Expr := (Expr.app e3605 e4964)
private abbrev e20894 : Expr := (Expr.app e3343 e20893)
private abbrev e3708 : Expr := (Expr.app e3707 e69)
private abbrev e20895 : Expr := (Expr.app e3708 e4964)
private abbrev e20896 : Expr := (Expr.app e20895 e45)
private abbrev e20918 : Expr := (Expr.app e20896 e20877)
private abbrev e20919 : Expr := (Expr.app e20918 e5)
private abbrev e20920 : Expr := (Expr.app e20919 e8)
private abbrev e20921 : Expr := (Expr.app e20894 e20920)
private abbrev e20922 : Expr := (Expr.app e523 e20921)
private abbrev e20923 : Expr := (Expr.app e20922 e557)
private abbrev e20924 : Expr := (Expr.lam e7141 e20923)
private abbrev e20925 : Expr := (Expr.app e20892 e20924)
private abbrev e20905 : Expr := (Expr.app e764 e7141)
private abbrev e20906 : Expr := (Expr.lam e20905 e686)
private abbrev e20926 : Expr := (Expr.app e20925 e20906)
private abbrev e20927 : Expr := (Expr.lam e3659 e20926)
private abbrev e20928 : Expr := (Expr.lam e3658 e20927)
private abbrev e20929 : Expr := (Expr.lam e1 e20928)
private abbrev e20940 : Expr := (Expr.app e20939 e20929)
private abbrev e20946 : Expr := (Expr.app e20940 e20945)
private abbrev e20947 : Expr := (Expr.lam e20937 e20946)
private abbrev e20948 : Expr := (Expr.lam e1 e20947)
private abbrev e21361 : Expr := (Expr.pi e20936 e21360)
private abbrev e20941 : Expr := (Expr.app e20940 e8)
private abbrev e20942 : Expr := (Expr.lam e20937 e20941)
private abbrev e20943 : Expr := (Expr.lam e1 e20942)
private abbrev e20944 : Expr := (Expr.lam e20936 e20943)
private abbrev e3656 : Expr := (Expr.app e3655 e45)
private abbrev e3657 : Expr := (Expr.app e3656 e5)
private abbrev e20930 : Expr := (Expr.app e3657 e20929)
private abbrev e20931 : Expr := (Expr.app e20930 e8)
private abbrev e20932 : Expr := (Expr.lam e3642 e20931)
private abbrev e20933 : Expr := (Expr.lam e1 e20932)
private abbrev e20934 : Expr := (Expr.lam e3641 e20933)
private abbrev e20935 : Expr := (Expr.lam e1 e20934)
private abbrev e159 : Expr := (Expr.bvar 8)
private abbrev e20897 : Expr := (Expr.app e20896 e159)
private abbrev e20898 : Expr := (Expr.app e20897 e5)
private abbrev e20899 : Expr := (Expr.app e20898 e8)
private abbrev e20900 : Expr := (Expr.app e20894 e20899)
private abbrev e20901 : Expr := (Expr.app e523 e20900)
private abbrev e20902 : Expr := (Expr.app e20901 e557)
private abbrev e20903 : Expr := (Expr.lam e7141 e20902)
private abbrev e20904 : Expr := (Expr.app e20892 e20903)
private abbrev e20907 : Expr := (Expr.app e20904 e20906)
private abbrev e20908 : Expr := (Expr.lam e3659 e20907)
private abbrev e20909 : Expr := (Expr.lam e3658 e20908)
private abbrev e20910 : Expr := (Expr.lam e1 e20909)
private abbrev e20911 : Expr := (Expr.app e3657 e20910)
private abbrev e20912 : Expr := (Expr.app e20911 e8)
private abbrev e20913 : Expr := (Expr.lam e3642 e20912)
private abbrev e20914 : Expr := (Expr.lam e1 e20913)
private abbrev e20915 : Expr := (Expr.lam e3641 e20914)
private abbrev e20916 : Expr := (Expr.lam e1 e20915)
private abbrev e20917 : Expr := (Expr.lam e16117 e20916)
private abbrev e820 : Expr := (Expr.app e33 e159)
private abbrev e3700 : Expr := (Expr.app e820 e50)
private abbrev e3701 : Expr := (Expr.app e3699 e3700)
private abbrev e3702 : Expr := (Expr.app e1915 e159)
private abbrev e3703 : Expr := (Expr.app e3702 e50)
private abbrev e3704 : Expr := (Expr.app e3701 e3703)
private abbrev e161 : Expr := (Expr.bvar 9)
private abbrev e3705 : Expr := (Expr.app e3605 e161)
private abbrev e3706 : Expr := (Expr.app e3343 e3705)
private abbrev e3709 : Expr := (Expr.app e3708 e161)
private abbrev e3710 : Expr := (Expr.app e3709 e45)
private abbrev e3711 : Expr := (Expr.app e3710 e159)
private abbrev e3712 : Expr := (Expr.app e3711 e5)
private abbrev e3713 : Expr := (Expr.app e3712 e8)
private abbrev e3714 : Expr := (Expr.app e3706 e3713)
private abbrev e3715 : Expr := (Expr.app e523 e3714)
private abbrev e3716 : Expr := (Expr.app e3715 e557)
private abbrev e3717 : Expr := (Expr.lam e3700 e3716)
private abbrev e3718 : Expr := (Expr.app e3704 e3717)
private abbrev e3719 : Expr := (Expr.app e764 e3700)
private abbrev e3720 : Expr := (Expr.lam e3719 e686)
private abbrev e3721 : Expr := (Expr.app e3718 e3720)
private abbrev e3722 : Expr := (Expr.lam e3659 e3721)
private abbrev e3723 : Expr := (Expr.lam e3658 e3722)
private abbrev e3724 : Expr := (Expr.lam e1 e3723)
private abbrev e3725 : Expr := (Expr.app e3657 e3724)
private abbrev e3726 : Expr := (Expr.app e3725 e8)
private abbrev e3727 : Expr := (Expr.lam e3642 e3726)
private abbrev e3728 : Expr := (Expr.lam e1 e3727)
private abbrev e3729 : Expr := (Expr.lam e3641 e3728)
private abbrev e3730 : Expr := (Expr.lam e1 e3729)
private abbrev e3731 : Expr := (Expr.lam e2837 e3730)
private abbrev e3732 : Expr := (Expr.lam e1 e3731)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c16 : G.1.constType 100 3 e275 0
  c17 : G.1.constType 81 1 e257 0
  c19 : G.1.constType 101 1 e292 0
  c22 : G.1.constType 95 1 e309 0
  c23 : G.1.constType 96 0 e326 0
  c25 : G.1.constType 50 0 e334 0
  c26 : G.1.constType 14 1 e376 0
  c27 : G.1.constType 10 1 e338 0
  c32 : G.1.constType 13 1 e382 0
  c35 : G.1.constType 49 0 e441 0
  c36 : G.1.constType 12 1 e455 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c54 : G.1.constType 155 0 e760 0
  c92 : G.1.constType 177 0 e1871 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c104 : G.1.constType 184 1 e1992 0
  c108 : G.1.constType 110 3 e2115 0
  c113 : G.1.constType 111 1 e2149 0
  c114 : G.1.constType 106 0 e2165 0
  c150 : G.1.constType 189 0 e3614 0
  c152 : G.1.constType 166 1 e3667 0
  v16 : G.1.constValue 100 e280 0
  v17 : G.1.constValue 81 e258 0
  v19 : G.1.constValue 101 e322 0
  v22 : G.1.constValue 95 e312 0
  v23 : G.1.constValue 96 e520 0
  v25 : G.1.constValue 50 e518 0
  v26 : G.1.constValue 14 e432 0
  v27 : G.1.constValue 10 e368 0
  v32 : G.1.constValue 13 e424 0
  v35 : G.1.constValue 49 e513 0
  v36 : G.1.constValue 12 e490 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  plain16 : G.1.natOpClass 100 = 0
  elim16 : G.1.eliminator 100 = false
  plain17 : G.1.natOpClass 81 = 0
  elim17 : G.1.eliminator 81 = false
  plain19 : G.1.natOpClass 101 = 0
  elim19 : G.1.eliminator 101 = false
  plain22 : G.1.natOpClass 95 = 0
  elim22 : G.1.eliminator 95 = false
  plain23 : G.1.natOpClass 96 = 0
  elim23 : G.1.eliminator 96 = false
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain27 : G.1.natOpClass 10 = 0
  elim27 : G.1.eliminator 10 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain35 : G.1.natOpClass 49 = 0
  elim35 : G.1.eliminator 49 = false
  plain36 : G.1.natOpClass 12 = 0
  elim36 : G.1.eliminator 12 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 2 = 15
  class25 : G.1.natOpClass 50 = 1
  class100 : G.1.natOpClass 70 = 0
  proj : StringListBelowAt.ProdSlots G
  elimSucc : G.1.eliminator 2 = false

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h891 (s : Reads G) : Core.Check G.1 G.2 e281 e5289 :=
  baseFull (.check_const 100 3 0 [Level.zero,Level.zero,Level.zero] e275 e5289 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h906 (s : Reads G) : Core.Check G.1 G.2 e282 e5296 :=
  baseFull (.check_app e281 e1 e5289 e0 e5288 e0 e5296 (h891 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5288 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h918 (s : Reads G) : Core.Check G.1 G.2 e283 e5302 :=
  baseFull (.check_app e282 e1 e5296 e0 e5295 e0 e5302 (h906 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e5280 e5304 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e258 e257 e5304 rfl s.plain17 s.elim17 s.v17 s.c17 (by lv) ⟨by decide, by decide⟩)

private theorem h925 (s : Reads G) : Core.Red G.1 G.2 e5281 e5305 :=
  baseFull (.red_app e5280 e5304 e0 (h924 s) ⟨by decide, by decide⟩)

private theorem h928 (s : Reads G) : Core.Red G.1 G.2 e5305 e0 :=
  baseFull (.red_beta e5303 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h931 (s : Reads G) : Core.DefEq G.1 G.2 e5305 e0 true :=
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h932 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e0 true :=
  baseFull (.defeq_red e5281 e5305 e0 true true true (h925 s) (fun _ => h931 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h933 (s : Reads G) : Core.DefEq G.1 G.2 e0 e5281 true :=
  baseFull (.defeq_symm e0 e5281 true true (h932 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h940 (s : Reads G) : Core.Check G.1 G.2 e284 e5307 :=
  baseFull (.check_app e283 e1 e5302 e5281 e5301 e0 e5307 (h918 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e5301 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h952 (s : Reads G) : Core.Check G.1 G.2 e323 e5313 :=
  baseFull (.check_const 101 1 0 [Level.zero] e292 e5313 rfl s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h960 (s : Reads G) : Core.Check G.1 G.2 e324 e5314 :=
  baseFull (.check_app e323 e1 e5313 e0 e5312 e0 e5314 (h952 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5312 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h962 (s : Reads G) : Core.Check G.1 G.2 e521 e326 :=
  baseFull (.check_const 96 0 0 [] e326 e326 rfl s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h964 (s : Reads G) : Core.Check G.1 G.2 e522 e5306 :=
  baseFull (.check_app e324 e521 e5314 e326 e5306 e326 e5306 (h960 s) (.inl rfl) (h962 s) (fun h => (h rfl).elim) (by exact plugCorrect [e521] rfl e5306 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h966 (s : Reads G) : Core.Check G.1 G.2 e523 e334 :=
  baseFull (.check_app e284 e522 e5307 e5306 e334 e5306 e334 (h940 s) (.inl rfl) (h964 s) (fun h => (h rfl).elim) (by exact plugCorrect [e522] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h985 (s : Reads G) : Core.Check G.1 G.2 e539 e1 :=
  baseFull (.check_nat 1 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h992 (s : Reads G) : Core.Check G.1 G.2 e540 e5323 :=
  baseFull (.check_app e538 e539 e5321 e1 e5320 e1 e5323 (h984 s) (.inl rfl) (h985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e539] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h995 (s : Reads G) : Core.Check G.1 G.2 e556 e5322 :=
  baseFull (.check_app e555 e539 e544 e1 e543 e1 e5322 (h994 s) (.inl rfl) (h985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e539] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h997 (s : Reads G) : Core.Check G.1 G.2 e557 e1 :=
  baseFull (.check_app e540 e556 e5323 e5322 e1 e5322 e1 (h992 s) (.inl rfl) (h995 s) (fun h => (h rfl).elim) (by exact plugCorrect [e556] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1025 (s : Reads G) : Core.Red G.1 G.2 e281 e5335 :=
  baseFull (.red_delta 100 3 0 [Level.zero,Level.zero,Level.zero] e280 e275 e5335 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h1026 (s : Reads G) : Core.Red G.1 G.2 e282 e5336 :=
  baseFull (.red_app e281 e5335 e1 (h1025 s) ⟨by decide, by decide⟩)

private theorem h1027 (s : Reads G) : Core.Red G.1 G.2 e283 e5337 :=
  baseFull (.red_app e282 e5336 e1 (h1026 s) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Red G.1 G.2 e284 e5338 :=
  baseFull (.red_app e283 e5337 e1 (h1027 s) ⟨by decide, by decide⟩)

private theorem h1029 (s : Reads G) : Core.Red G.1 G.2 e523 e5339 :=
  baseFull (.red_app e284 e5338 e522 (h1028 s) ⟨by decide, by decide⟩)

private theorem h1036 (s : Reads G) : Core.Red G.1 G.2 e5336 e5344 :=
  baseFull (.red_beta e0 e5334 e1 e5344 (by exact plugCorrect [e1] rfl e5334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1037 (s : Reads G) : Core.Red G.1 G.2 e5337 e5345 :=
  baseFull (.red_app e5336 e5344 e1 (h1036 s) ⟨by decide, by decide⟩)

private theorem h1041 (s : Reads G) : Core.Red G.1 G.2 e5345 e5347 :=
  baseFull (.red_beta e0 e5343 e1 e5347 (by exact plugCorrect [e1] rfl e5343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1042 (s : Reads G) : Core.Red G.1 G.2 e5337 e5347 :=
  baseFull (.red_trans e5337 e5345 e5347 (h1037 s) (h1041 s) ⟨by decide, by decide⟩)

private theorem h1043 (s : Reads G) : Core.Red G.1 G.2 e5338 e5348 :=
  baseFull (.red_app e5337 e5347 e1 (h1042 s) ⟨by decide, by decide⟩)

private theorem h1046 (s : Reads G) : Core.Red G.1 G.2 e5348 e5349 :=
  baseFull (.red_beta e5281 e5346 e1 e5349 (by exact plugCorrect [e1] rfl e5346 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1047 (s : Reads G) : Core.Red G.1 G.2 e5338 e5349 :=
  baseFull (.red_trans e5338 e5348 e5349 (h1043 s) (h1046 s) ⟨by decide, by decide⟩)

private theorem h1048 (s : Reads G) : Core.Red G.1 G.2 e5339 e5350 :=
  baseFull (.red_app e5338 e5349 e522 (h1047 s) ⟨by decide, by decide⟩)

private theorem h1052 (s : Reads G) : Core.Red G.1 G.2 e5350 e5351 :=
  baseFull (.red_beta e5306 e276 e522 e5351 (by exact plugCorrect [e522] rfl e276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1053 (s : Reads G) : Core.Red G.1 G.2 e5339 e5351 :=
  baseFull (.red_trans e5339 e5350 e5351 (h1048 s) (h1052 s) ⟨by decide, by decide⟩)

private theorem h1071 (s : Reads G) : Core.Red G.1 G.2 e323 e5367 :=
  baseFull (.red_delta 101 1 0 [Level.zero] e322 e292 e5367 rfl s.plain19 s.elim19 s.v19 s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h1072 (s : Reads G) : Core.Red G.1 G.2 e324 e5368 :=
  baseFull (.red_app e323 e5367 e1 (h1071 s) ⟨by decide, by decide⟩)

private theorem h1073 (s : Reads G) : Core.Red G.1 G.2 e522 e5369 :=
  baseFull (.red_app e324 e5368 e521 (h1072 s) ⟨by decide, by decide⟩)

private theorem h1090 (s : Reads G) : Core.Red G.1 G.2 e5368 e5380 :=
  baseFull (.red_beta e0 e5366 e1 e5380 (by exact plugCorrect [e1] rfl e5366 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1091 (s : Reads G) : Core.Red G.1 G.2 e5369 e5381 :=
  baseFull (.red_app e5368 e5380 e521 (h1090 s) ⟨by decide, by decide⟩)

private theorem h1106 (s : Reads G) : Core.Red G.1 G.2 e5381 e5387 :=
  baseFull (.red_beta e326 e5379 e521 e5387 (by exact plugCorrect [e521] rfl e5379 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1107 (s : Reads G) : Core.Red G.1 G.2 e5369 e5387 :=
  baseFull (.red_trans e5369 e5381 e5387 (h1091 s) (h1106 s) ⟨by decide, by decide⟩)

private theorem h1108 (s : Reads G) : Core.Red G.1 G.2 e522 e5387 :=
  baseFull (.red_trans e522 e5369 e5387 (h1073 s) (h1107 s) ⟨by decide, by decide⟩)

private theorem h1116 (s : Reads G) : Core.Red G.1 G.2 e5351 e5386 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 97 0 e522 e5387 e5386 (.inr (h1108 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨98,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e5386],s.hadd.fields,by decide,s.hadd.parent,IotaWitness.spine 98 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e5386],getOfLookup rfl,⟨rfl,⟨0,s.hadd.data⟩,rfl,s.hadd.universes.symm⟩⟩

private theorem h1134 (s : Reads G) : Core.Red G.1 G.2 e5358 e5395 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e312 e309 e5395 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h1135 (s : Reads G) : Core.Red G.1 G.2 e5373 e5396 :=
  baseFull (.red_app e5358 e5395 e1 (h1134 s) ⟨by decide, by decide⟩)

private theorem h1136 (s : Reads G) : Core.Red G.1 G.2 e5382 e5397 :=
  baseFull (.red_app e5373 e5396 e521 (h1135 s) ⟨by decide, by decide⟩)

private theorem h1141 (s : Reads G) : Core.Red G.1 G.2 e5396 e5400 :=
  baseFull (.red_beta e0 e5394 e1 e5400 (by exact plugCorrect [e1] rfl e5394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1142 (s : Reads G) : Core.Red G.1 G.2 e5397 e5401 :=
  baseFull (.red_app e5396 e5400 e521 (h1141 s) ⟨by decide, by decide⟩)

private theorem h1145 (s : Reads G) : Core.Red G.1 G.2 e5401 e5402 :=
  baseFull (.red_beta e326 e310 e521 e5402 (by exact plugCorrect [e521] rfl e310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1146 (s : Reads G) : Core.Red G.1 G.2 e5397 e5402 :=
  baseFull (.red_trans e5397 e5401 e5402 (h1142 s) (h1145 s) ⟨by decide, by decide⟩)

private theorem h1150 (s : Reads G) : Core.Red G.1 G.2 e521 e520 :=
  baseFull (.red_delta 96 0 0 [] e520 e326 e520 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h1156 (s : Reads G) : Core.Red G.1 G.2 e5402 e519 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e521 e520 e519 (.inr (h1150 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e519],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e519],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1204 (s : Reads G) : Core.Red G.1 G.2 e435 e5428 :=
  baseFull (.red_app e433 e5427 e434 (h1203 s) ⟨by decide, by decide⟩)

private theorem h1205 (s : Reads G) : Core.Red G.1 G.2 e5412 e5429 :=
  baseFull (.red_app e435 e5428 e557 (h1204 s) ⟨by decide, by decide⟩)

private theorem h1206 (s : Reads G) : Core.Red G.1 G.2 e5413 e5430 :=
  baseFull (.red_app e5412 e5429 e514 (h1205 s) ⟨by decide, by decide⟩)

private theorem h1229 (s : Reads G) : Core.Red G.1 G.2 e5428 e5440 :=
  baseFull (.red_beta e5415 e5426 e434 e5440 (by exact plugCorrect [e434] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1230 (s : Reads G) : Core.Red G.1 G.2 e5429 e5441 :=
  baseFull (.red_app e5428 e5440 e557 (h1229 s) ⟨by decide, by decide⟩)

private theorem h1239 (s : Reads G) : Core.Red G.1 G.2 e5441 e5445 :=
  baseFull (.red_beta e1 e5439 e557 e5445 (by exact plugCorrect [e557] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1240 (s : Reads G) : Core.Red G.1 G.2 e5429 e5445 :=
  baseFull (.red_trans e5429 e5441 e5445 (h1230 s) (h1239 s) ⟨by decide, by decide⟩)

private theorem h1241 (s : Reads G) : Core.Red G.1 G.2 e5430 e5446 :=
  baseFull (.red_app e5429 e5445 e514 (h1240 s) ⟨by decide, by decide⟩)

private theorem h1247 (s : Reads G) : Core.Red G.1 G.2 e5446 e5448 :=
  baseFull (.red_beta e5434 e5444 e514 e5448 (by exact plugCorrect [e514] rfl e5444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1248 (s : Reads G) : Core.Red G.1 G.2 e5430 e5448 :=
  baseFull (.red_trans e5430 e5446 e5448 (h1241 s) (h1247 s) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1295 (s : Reads G) : Core.Red G.1 G.2 e5435 e5482 :=
  baseFull (.red_app e5420 e5481 e434 (h1294 s) ⟨by decide, by decide⟩)

private theorem h1296 (s : Reads G) : Core.Red G.1 G.2 e5442 e5483 :=
  baseFull (.red_app e5435 e5482 e557 (h1295 s) ⟨by decide, by decide⟩)

private theorem h1297 (s : Reads G) : Core.Red G.1 G.2 e5447 e5484 :=
  baseFull (.red_app e5442 e5483 e514 (h1296 s) ⟨by decide, by decide⟩)

private theorem h1345 (s : Reads G) : Core.Red G.1 G.2 e5482 e5509 :=
  baseFull (.red_beta e5415 e5480 e434 e5509 (by exact plugCorrect [e434] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1346 (s : Reads G) : Core.Red G.1 G.2 e5483 e5510 :=
  baseFull (.red_app e5482 e5509 e557 (h1345 s) ⟨by decide, by decide⟩)

private theorem h1350 (s : Reads G) : Core.Red G.1 G.2 e5510 e5512 :=
  baseFull (.red_beta e1 e5508 e557 e5512 (by exact plugCorrect [e557] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1351 (s : Reads G) : Core.Red G.1 G.2 e5483 e5512 :=
  baseFull (.red_trans e5483 e5510 e5512 (h1346 s) (h1350 s) ⟨by decide, by decide⟩)

private theorem h1352 (s : Reads G) : Core.Red G.1 G.2 e5484 e5513 :=
  baseFull (.red_app e5483 e5512 e514 (h1351 s) ⟨by decide, by decide⟩)

private theorem h1377 (s : Reads G) : Core.Red G.1 G.2 e5513 e5526 :=
  baseFull (.red_beta e5434 e5511 e514 e5526 (by exact plugCorrect [e514] rfl e5511 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1384 (s : Reads G) : Core.Red G.1 G.2 e540 e5531 :=
  baseFull (.red_app e538 e5530 e539 (h1383 s) ⟨by decide, by decide⟩)

private theorem h1385 (s : Reads G) : Core.Red G.1 G.2 e557 e5532 :=
  baseFull (.red_app e540 e5531 e556 (h1384 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1390 (s : Reads G) : Core.Red G.1 G.2 e5531 e5535 :=
  baseFull (.red_app e5530 e5534 e539 (h1389 s) ⟨by decide, by decide⟩)

private theorem h1393 (s : Reads G) : Core.Red G.1 G.2 e5535 e5536 :=
  baseFull (.red_beta e1 e5533 e539 e5536 (by exact plugCorrect [e539] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1394 (s : Reads G) : Core.Red G.1 G.2 e5531 e5536 :=
  baseFull (.red_trans e5531 e5535 e5536 (h1390 s) (h1393 s) ⟨by decide, by decide⟩)

private theorem h1395 (s : Reads G) : Core.Red G.1 G.2 e5532 e5537 :=
  baseFull (.red_app e5531 e5536 e556 (h1394 s) ⟨by decide, by decide⟩)

private theorem h1399 (s : Reads G) : Core.Red G.1 G.2 e5537 e5538 :=
  baseFull (.red_beta e5322 e533 e556 e5538 (by exact plugCorrect [e556] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1402 (s : Reads G) : Core.Red G.1 G.2 e556 e5539 :=
  baseFull (.red_app e555 e554 e539 (h1401 s) ⟨by decide, by decide⟩)

private theorem h1406 (s : Reads G) : Core.Red G.1 G.2 e5539 e5541 :=
  baseFull (.red_beta e1 e553 e539 e5541 (by exact plugCorrect [e539] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1407 (s : Reads G) : Core.Red G.1 G.2 e556 e5541 :=
  baseFull (.red_trans e556 e5539 e5541 (h1402 s) (h1406 s) ⟨by decide, by decide⟩)

private theorem h1414 (s : Reads G) : Core.Red G.1 G.2 e5538 e539 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e556 e5541 e539 (.inr (h1407 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e539,e539],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e539,e539],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h1415 (s : Reads G) : Core.Red G.1 G.2 e5537 e539 :=
  baseFull (.red_trans e5537 e5538 e539 (h1399 s) (h1414 s) ⟨by decide, by decide⟩)

private theorem h1416 (s : Reads G) : Core.Red G.1 G.2 e5532 e539 :=
  baseFull (.red_trans e5532 e5537 e539 (h1395 s) (h1415 s) ⟨by decide, by decide⟩)

private theorem h1417 (s : Reads G) : Core.Red G.1 G.2 e557 e539 :=
  baseFull (.red_trans e557 e5532 e539 (h1385 s) (h1416 s) ⟨by decide, by decide⟩)

private theorem h1420 (s : Reads G) : Core.Red G.1 G.2 e539 e5542 :=
  NaturalLiteral.succLawOne s.literals

private theorem h1421 (s : Reads G) : Core.Red G.1 G.2 e557 e5542 :=
  baseFull (.red_trans e557 e539 e5542 (h1417 s) (h1420 s) ⟨by decide, by decide⟩)

private theorem h1452 (s : Reads G) : Core.Red G.1 G.2 e5542 e539 :=
  baseFull (.red_nat_succ_lit NaturalLiteral.oneLiteral NaturalLiteral.zeroLiteral NaturalLiteral.oneLiteral 2 0 e36 e683 e683 NaturalLiteral.boundedOne false (fun h => nomatch h) (by intro h; first | rfl | cases h) false (fun h => nomatch h) (by intro h; first | rfl | cases h) rfl rfl (by decide) (.nat_add_snoc 0 false false .nat_add_nil (by decide)) s.literals.succ s.literals.succType ⟨1,0,_,s.literals.zero,s.literals.zeroType⟩ ⟨by decide, by decide⟩)

private theorem h1453 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5542 e539 :=
  baseFull (.nat_safe_red e5542 e539 (h1452 s) ⟨by decide, by decide⟩)

private theorem h1463 (s : Reads G) : Core.Red G.1 G.2 e5526 e5563 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e557) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1421 s)) (h1453 s)

private theorem h1491 (s : Reads G) : Core.Red G.1 G.2 e5560 e5575 :=
  baseFull (.red_beta e5415 e5557 e5488 e5575 (by exact plugCorrect [e5488] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1492 (s : Reads G) : Core.Red G.1 G.2 e5561 e5576 :=
  baseFull (.red_app e5560 e5575 e5517 (h1491 s) ⟨by decide, by decide⟩)

private theorem h1507 (s : Reads G) : Core.Red G.1 G.2 e5576 e5581 :=
  baseFull (.red_beta e5564 e5574 e5517 e5581 (by exact plugCorrect [e5517] rfl e5574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1508 (s : Reads G) : Core.Red G.1 G.2 e5561 e5581 :=
  baseFull (.red_trans e5561 e5576 e5581 (h1492 s) (h1507 s) ⟨by decide, by decide⟩)

private theorem h1509 (s : Reads G) : Core.Red G.1 G.2 e5562 e5582 :=
  baseFull (.red_app e5561 e5581 e5524 (h1508 s) ⟨by decide, by decide⟩)

private theorem h1520 (s : Reads G) : Core.Red G.1 G.2 e5582 e5586 :=
  baseFull (.red_beta e5568 e5580 e5524 e5586 (by exact plugCorrect [e5524] rfl e5580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1521 (s : Reads G) : Core.Red G.1 G.2 e5562 e5586 :=
  baseFull (.red_trans e5562 e5582 e5586 (h1509 s) (h1520 s) ⟨by decide, by decide⟩)

private theorem h1522 (s : Reads G) : Core.Red G.1 G.2 e5563 e5587 :=
  baseFull (.red_app e5562 e5586 e683 (h1521 s) ⟨by decide, by decide⟩)

private theorem h1530 (s : Reads G) : Core.Red G.1 G.2 e5587 e5590 :=
  baseFull (.red_beta e1 e5585 e683 e5590 (by exact plugCorrect [e683] rfl e5585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1559 (s : Reads G) : Core.Red G.1 G.2 e5588 e5602 :=
  baseFull (.red_beta e1 e5523 e683 e5602 (by exact plugCorrect [e683] rfl e5523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1560 (s : Reads G) : Core.Red G.1 G.2 e5590 e5603 :=
  baseFull (.red_app e5588 e5602 e5589 (h1559 s) ⟨by decide, by decide⟩)

private theorem h1568 (s : Reads G) : Core.Red G.1 G.2 e5603 e5606 :=
  baseFull (.red_beta e5594 e5601 e5589 e5606 (by exact plugCorrect [e5589] rfl e5601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1569 (s : Reads G) : Core.Red G.1 G.2 e5590 e5606 :=
  baseFull (.red_trans e5590 e5603 e5606 (h1560 s) (h1568 s) ⟨by decide, by decide⟩)

private theorem h1570 (s : Reads G) : Core.Red G.1 G.2 e5587 e5606 :=
  baseFull (.red_trans e5587 e5590 e5606 (h1530 s) (h1569 s) ⟨by decide, by decide⟩)

private theorem h1571 (s : Reads G) : Core.Red G.1 G.2 e5563 e5606 :=
  baseFull (.red_trans e5563 e5587 e5606 (h1522 s) (h1570 s) ⟨by decide, by decide⟩)

private theorem h1572 (s : Reads G) : Core.Red G.1 G.2 e5526 e5606 :=
  baseFull (.red_trans e5526 e5563 e5606 (h1463 s) (h1571 s) ⟨by decide, by decide⟩)

private theorem h1573 (s : Reads G) : Core.Red G.1 G.2 e5513 e5606 :=
  baseFull (.red_trans e5513 e5526 e5606 (h1377 s) (h1572 s) ⟨by decide, by decide⟩)

private theorem h1574 (s : Reads G) : Core.Red G.1 G.2 e5484 e5606 :=
  baseFull (.red_trans e5484 e5513 e5606 (h1352 s) (h1573 s) ⟨by decide, by decide⟩)

private theorem h1575 (s : Reads G) : Core.Red G.1 G.2 e5447 e5606 :=
  baseFull (.red_trans e5447 e5484 e5606 (h1297 s) (h1574 s) ⟨by decide, by decide⟩)

private theorem h1584 (s : Reads G) : Core.Red G.1 G.2 e5448 e5604 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5447 e5606 e5604 (.inr (h1575 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5595,e5594,e5604,e5589],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5595,e5594,e5604,e5589],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1587 (s : Reads G) : Core.Red G.1 G.2 e514 e513 :=
  baseFull (.red_delta 49 0 0 [] e513 e441 e513 rfl s.plain35 s.elim35 s.v35 s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h1588 (s : Reads G) : Core.Red G.1 G.2 e5598 e5608 :=
  baseFull (.red_app e514 e513 e5542 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1589 (s : Reads G) : Core.Red G.1 G.2 e5604 e5609 :=
  baseFull (.red_app e5598 e5608 e5589 (h1588 s) ⟨by decide, by decide⟩)

private theorem h1607 (s : Reads G) : Core.Red G.1 G.2 e5608 e5617 :=
  baseFull (.red_beta e1 e512 e5542 e5617 (by exact plugCorrect [e5542] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1608 (s : Reads G) : Core.Red G.1 G.2 e5609 e5618 :=
  baseFull (.red_app e5608 e5617 e5589 (h1607 s) ⟨by decide, by decide⟩)

private theorem h1614 (s : Reads G) : Core.Red G.1 G.2 e5618 e5620 :=
  baseFull (.red_beta e5611 e5616 e5589 e5620 (by exact plugCorrect [e5589] rfl e5616 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1615 (s : Reads G) : Core.Red G.1 G.2 e5609 e5620 :=
  baseFull (.red_trans e5609 e5618 e5620 (h1608 s) (h1614 s) ⟨by decide, by decide⟩)

private theorem h1645 (s : Reads G) : Core.Red G.1 G.2 e491 e5636 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e490 e455 e5636 rfl s.plain36 s.elim36 s.v36 s.c36 (by lv) ⟨by decide, by decide⟩)

private theorem h1646 (s : Reads G) : Core.Red G.1 G.2 e495 e5637 :=
  baseFull (.red_app e491 e5636 e494 (h1645 s) ⟨by decide, by decide⟩)

private theorem h1688 (s : Reads G) : Core.Red G.1 G.2 e5637 e5660 :=
  baseFull (.red_beta e5627 e5635 e494 e5660 (by exact plugCorrect [e494] rfl e5635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h1960 (s : Reads G) : Core.Red G.1 G.2 e5589 e5782 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e683) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1948 s))

private theorem h1964 (s : Reads G) : Core.Red G.1 G.2 e5780 e5784 :=
  baseFull (.red_beta e5415 e5777 e5488 e5784 (by exact plugCorrect [e5488] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1965 (s : Reads G) : Core.Red G.1 G.2 e5781 e5785 :=
  baseFull (.red_app e5780 e5784 e5517 (h1964 s) ⟨by decide, by decide⟩)

private theorem h1968 (s : Reads G) : Core.Red G.1 G.2 e5785 e5786 :=
  baseFull (.red_beta e5564 e5783 e5517 e5786 (by exact plugCorrect [e5517] rfl e5783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1969 (s : Reads G) : Core.Red G.1 G.2 e5781 e5786 :=
  baseFull (.red_trans e5781 e5785 e5786 (h1965 s) (h1968 s) ⟨by decide, by decide⟩)

private theorem h1970 (s : Reads G) : Core.Red G.1 G.2 e5782 e5787 :=
  baseFull (.red_app e5781 e5786 e5524 (h1969 s) ⟨by decide, by decide⟩)

private theorem h1972 (s : Reads G) : Core.Red G.1 G.2 e5787 e5517 :=
  baseFull (.red_beta e5568 e5517 e5524 e5517 (by exact plugCorrect [e5524] rfl e5517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1973 (s : Reads G) : Core.Red G.1 G.2 e5782 e5517 :=
  baseFull (.red_trans e5782 e5787 e5517 (h1970 s) (h1972 s) ⟨by decide, by decide⟩)

private theorem h1974 (s : Reads G) : Core.Red G.1 G.2 e5589 e5517 :=
  baseFull (.red_trans e5589 e5782 e5517 (h1960 s) (h1973 s) ⟨by decide, by decide⟩)

private theorem h1981 (s : Reads G) : Core.Red G.1 G.2 e5773 e5515 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5589 e5517 e5515 (.inr (h1974 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e5515,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e5515,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1983 (s : Reads G) : Core.Red G.1 G.2 e5514 e5789 :=
  baseFull (.red_app e514 e513 e339 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1984 (s : Reads G) : Core.Red G.1 G.2 e5515 e5790 :=
  baseFull (.red_app e5514 e5789 e5462 (h1983 s) ⟨by decide, by decide⟩)

private theorem h2002 (s : Reads G) : Core.Red G.1 G.2 e5789 e5797 :=
  baseFull (.red_beta e1 e512 e339 e5797 (by exact plugCorrect [e339] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2003 (s : Reads G) : Core.Red G.1 G.2 e5790 e5798 :=
  baseFull (.red_app e5789 e5797 e5462 (h2002 s) ⟨by decide, by decide⟩)

private theorem h2010 (s : Reads G) : Core.Red G.1 G.2 e5798 e5800 :=
  baseFull (.red_beta e498 e5796 e5462 e5800 (by exact plugCorrect [e5462] rfl e5796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2011 (s : Reads G) : Core.Red G.1 G.2 e5790 e5800 :=
  baseFull (.red_trans e5790 e5798 e5800 (h2003 s) (h2010 s) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2944 (s : Reads G) : Core.Red G.1 G.2 e6113 e6128 :=
  baseFull (.red_beta e6103 e6111 e6079 e6128 (by exact plugCorrect [e6079] rfl e6111 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2945 (s : Reads G) : Core.Red G.1 G.2 e6114 e6129 :=
  baseFull (.red_app e6113 e6128 e5460 (h2944 s) ⟨by decide, by decide⟩)

private theorem h2960 (s : Reads G) : Core.Red G.1 G.2 e6129 e6134 :=
  baseFull (.red_beta e6117 e6127 e5460 e6134 (by exact plugCorrect [e5460] rfl e6127 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2961 (s : Reads G) : Core.Red G.1 G.2 e6114 e6134 :=
  baseFull (.red_trans e6114 e6129 e6134 (h2945 s) (h2960 s) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h9990 (s : Reads G) : Core.Check G.1 G.2 e8886 e1 :=
  baseFull (.check_fvar 4 e1 ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16718 (s : Reads G) : Core.Check G.1 G.2 e1915 e1871 :=
  baseFull (.check_const 177 0 0 [] e1871 e1871 rfl s.c92 (by lv) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h18410 (s : Reads G) : Core.Check G.1 G.2 e12067 e1 :=
  baseFull (.check_fvar 5 e1 ⟨by decide, by decide⟩)

private theorem h18412 (s : Reads G) : Core.Check G.1 G.2 e12068 e1 :=
  baseFull (.check_app e37 e12067 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Check G.1 G.2 e16117 e9 :=
  baseFull (.check_app e2836 e4964 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37261 (s : Reads G) : Core.Check G.1 G.2 e3399 e19005 :=
  baseFull (.check_const 110 3 0 [Level.zero,Level.zero,Level.zero] e2115 e19005 rfl s.c108 (by lv) ⟨by decide, by decide⟩)

private theorem h37269 (s : Reads G) : Core.Check G.1 G.2 e3400 e19011 :=
  baseFull (.check_app e3399 e1 e19005 e0 e19004 e0 e19011 (h37261 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19004 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37275 (s : Reads G) : Core.Check G.1 G.2 e3401 e19015 :=
  baseFull (.check_app e3400 e1 e19011 e0 e19010 e0 e19015 (h37269 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19010 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37279 (s : Reads G) : Core.Check G.1 G.2 e3402 e19017 :=
  baseFull (.check_app e3401 e1 e19015 e5281 e19014 e0 e19017 (h37275 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e19014 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37287 (s : Reads G) : Core.Check G.1 G.2 e3403 e19023 :=
  baseFull (.check_const 111 1 0 [Level.zero] e2149 e19023 rfl s.c113 (by lv) ⟨by decide, by decide⟩)

private theorem h37295 (s : Reads G) : Core.Check G.1 G.2 e3404 e19024 :=
  baseFull (.check_app e3403 e1 e19023 e0 e19022 e0 e19024 (h37287 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e19022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37297 (s : Reads G) : Core.Check G.1 G.2 e3405 e2165 :=
  baseFull (.check_const 106 0 0 [] e2165 e2165 rfl s.c114 (by lv) ⟨by decide, by decide⟩)

private theorem h37299 (s : Reads G) : Core.Check G.1 G.2 e3406 e19016 :=
  baseFull (.check_app e3404 e3405 e19024 e2165 e19016 e2165 e19016 (h37295 s) (.inl rfl) (h37297 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3405] rfl e19016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h37301 (s : Reads G) : Core.Check G.1 G.2 e3407 e334 :=
  baseFull (.check_app e3402 e3406 e19017 e19016 e334 e19016 e334 (h37279 s) (.inl rfl) (h37299 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3406] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41910 (s : Reads G) : Core.Check G.1 G.2 e437 e20883 :=
  baseFull (.check_const 10 1 0 [(Level.succ Level.zero)] e338 e20883 rfl s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h41919 (s : Reads G) : Core.Check G.1 G.2 e20884 e28 :=
  baseFull (.check_app e1909 e4972 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41920 (s : Reads G) : Core.Check G.1 G.2 e20885 e9 :=
  baseFull (.check_app e20884 e4964 e28 e1 e9 e1 e9 (h41919 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41922 (s : Reads G) : Core.Check G.1 G.2 e20886 e0 :=
  baseFull (.check_pi e20885 e1 e1 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20887] rfl e1 0 (by decide)) (h41920 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41923 (s : Reads G) : Core.Check G.1 G.2 e20881 e0 :=
  baseFull (.check_pi e1 e20880 e20886 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20880 0 (by decide)) (h1 s) (.inl rfl) (h41922 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41924 (s : Reads G) : Core.Check G.1 G.2 e3639 e5415 :=
  baseFull (.check_lam e1 e3638 e20881 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) (h1 s) (.inl rfl) (h41923 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h41926 (s : Reads G) : Core.Check G.1 G.2 e3640 e5415 :=
  baseFull (.check_app e437 e3639 e20883 e5415 e5415 e5415 e5415 (h41910 s) (.inl rfl) (h41924 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3639] rfl e5415 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41927 (s : Reads G) : Core.Check G.1 G.2 e20878 e0 :=
  baseFull (.check_app e3640 e4964 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41929 (s : Reads G) : Core.Check G.1 G.2 e20882 e0 :=
  baseFull (.check_pi e20878 e20881 e20881 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20888] rfl e20881 0 (by decide)) (h41927 s) (.inl rfl) (h41923 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41930 (s : Reads G) : Core.Check G.1 G.2 e3646 e0 :=
  baseFull (.check_pi e1 e3645 e20882 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3645 0 (by decide)) (h1 s) (.inl rfl) (h41929 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41931 (s : Reads G) : Core.Check G.1 G.2 e20876 e0 :=
  baseFull (.check_pi e16117 e3646 e3646 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20877] rfl e3646 0 (by decide)) (h29867 s) (.inl rfl) (h41930 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41932 (s : Reads G) : Core.Check G.1 G.2 e3648 e0 :=
  baseFull (.check_pi e1 e3647 e20876 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3647 0 (by decide)) (h1 s) (.inl rfl) (h41931 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h42030 (s : Reads G) : Core.Check G.1 G.2 e20936 e0 :=
  baseFull (.check_app e3640 e5965 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42100 (s : Reads G) : Core.Check G.1 G.2 e20949 e28 :=
  baseFull (.check_app e1909 e8886 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42101 (s : Reads G) : Core.Check G.1 G.2 e20950 e9 :=
  baseFull (.check_app e20949 e5965 e28 e1 e9 e1 e9 (h42100 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42116 (s : Reads G) : Core.Check G.1 G.2 e3649 e20993 :=
  baseFull (.check_const 184 1 0 [(Level.succ Level.zero)] e1992 e20993 rfl s.c104 (by lv) ⟨by decide, by decide⟩)

private theorem h42136 (s : Reads G) : Core.Check G.1 G.2 e20951 e21001 :=
  baseFull (.check_app e3649 e8886 e20993 e1 e20992 e1 e21001 (h42116 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e20992 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42144 (s : Reads G) : Core.Check G.1 G.2 e21002 e9 :=
  baseFull (.check_app e20949 e12067 e28 e1 e9 e1 e9 (h42100 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42147 (s : Reads G) : Core.Check G.1 G.2 e21003 e0 :=
  baseFull (.check_app e3640 e12067 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42149 (s : Reads G) : Core.Check G.1 G.2 e21004 e0 :=
  baseFull (.check_pi e21003 e1 e1 e0 e0 6 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e21007] rfl e1 0 (by decide)) (h42147 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h42151 (s : Reads G) : Core.Check G.1 G.2 e21005 e21008 :=
  baseFull (.check_lam e21002 e21004 e21004 e0 e0 e9 6 Level.zero (by decide) (by exact plugCorrect [e21006] rfl e21004 0 (by decide)) (h42144 s) (.inl rfl) (h42149 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42156 (s : Reads G) : Core.Check G.1 G.2 e20954 e20995 :=
  baseFull (.check_lam e1 e20953 e21005 e21008 e20994 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e20953 0 (by decide)) (h1 s) (.inl rfl) (h42151 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42177 (s : Reads G) : Core.Check G.1 G.2 e20955 e21017 :=
  baseFull (.check_app e20951 e20954 e21001 e20995 e21000 e20995 e21017 (h42136 s) (.inl rfl) (h42156 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20954] rfl e21000 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42186 (s : Reads G) : Core.Check G.1 G.2 e20956 e21021 :=
  baseFull (.check_app e20955 e5965 e21017 e1 e21016 e1 e21021 (h42177 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e21016 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42187 (s : Reads G) : Core.Check G.1 G.2 e20986 e20950 :=
  baseFull (.check_fvar 5 e20950 ⟨by decide, by decide⟩)

private theorem h42193 (s : Reads G) : Core.Check G.1 G.2 e20987 e21023 :=
  baseFull (.check_app e20956 e20986 e21021 e20950 e21020 e20950 e21023 (h42186 s) (.inl rfl) (h42187 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20986] rfl e21020 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42216 (s : Reads G) : Core.Check G.1 G.2 e21024 e9 :=
  baseFull (.check_app e20949 e12068 e28 e1 e9 e1 e9 (h42100 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42236 (s : Reads G) : Core.Check G.1 G.2 e21025 e0 :=
  baseFull (.check_app e3640 e12068 e5415 e1 e0 e1 e0 (h41926 s) (.inl rfl) (h18412 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12068] rfl e0 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42256 (s : Reads G) : Core.Check G.1 G.2 e3698 e21056 :=
  baseFull (.check_const 166 1 0 [(Level.succ Level.zero)] e3667 e21056 rfl s.c152 (by lv) ⟨by decide, by decide⟩)

private theorem h42266 (s : Reads G) : Core.Check G.1 G.2 e3699 e21061 :=
  baseFull (.check_app e3698 e1 e21056 e0 e3666 e0 e21061 (h42256 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e3666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42267 (s : Reads G) : Core.Check G.1 G.2 e20959 e9 :=
  baseFull (.check_app e4965 e8886 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42283 (s : Reads G) : Core.Check G.1 G.2 e20960 e21067 :=
  baseFull (.check_app e3699 e20959 e21061 e9 e21060 e9 e21067 (h42266 s) (.inl rfl) (h42267 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20959] rfl e21060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42284 (s : Reads G) : Core.Check G.1 G.2 e20890 e11417 :=
  baseFull (.check_app e1915 e4964 e1871 e1 e1870 e1 e11417 (h16718 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1870 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42289 (s : Reads G) : Core.Check G.1 G.2 e20961 e21062 :=
  baseFull (.check_app e20890 e8886 e11417 e1 e11416 e1 e21062 (h42284 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e11416 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42291 (s : Reads G) : Core.Check G.1 G.2 e20962 e21066 :=
  baseFull (.check_app e20960 e20961 e21067 e21062 e21066 e21062 e21066 (h42283 s) (.inl rfl) (h42289 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20961] rfl e21066 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42304 (s : Reads G) : Core.Check G.1 G.2 e21047 e21025 :=
  baseFull (.check_fvar 7 e21025 ⟨by decide, by decide⟩)

private theorem h42319 (s : Reads G) : Core.Red G.1 G.2 e437 e21081 :=
  baseFull (.red_delta 10 1 0 [(Level.succ Level.zero)] e368 e338 e21081 rfl s.plain27 s.elim27 s.v27 s.c27 (by lv) ⟨by decide, by decide⟩)

private theorem h42320 (s : Reads G) : Core.Red G.1 G.2 e3640 e21082 :=
  baseFull (.red_app e437 e21081 e3639 (h42319 s) ⟨by decide, by decide⟩)

private theorem h42321 (s : Reads G) : Core.Red G.1 G.2 e21025 e21083 :=
  baseFull (.red_app e3640 e21082 e12068 (h42320 s) ⟨by decide, by decide⟩)

private theorem h42340 (s : Reads G) : Core.Red G.1 G.2 e21082 e21091 :=
  baseFull (.red_beta e5415 e21080 e3639 e21091 (by exact plugCorrect [e3639] rfl e21080 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42341 (s : Reads G) : Core.Red G.1 G.2 e21083 e21092 :=
  baseFull (.red_app e21082 e21091 e12068 (h42340 s) ⟨by decide, by decide⟩)

private theorem h42344 (s : Reads G) : Core.Red G.1 G.2 e21092 e21093 :=
  baseFull (.red_beta e1 e21090 e12068 e21093 (by exact plugCorrect [e12068] rfl e21090 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42356 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12067 true :=
  baseFull (.stuck_fvar e12067 e1 5 [] (by decide) (Spine.spine_head e12067 (fun _ _ h => nomatch h)))

private theorem h42357 (s : Reads G) : Core.Recursive.Stuck (Core.Recursive.Full G.1 G.2) e12068 false :=
  baseFull (.stuck_succ 2 e12067 e12067 true (by decide) s.class7 s.elimSucc false (fun h => nomatch h) (by intro h; first | rfl | cases h) (h42356 s))

private theorem h42358 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e12068 e12067 :=
  baseFull (.nat_safe_stuck e37 e12067 (h42357 s) ⟨by decide, by decide⟩)

private theorem h42359 (s : Reads G) : Core.Red G.1 G.2 e21093 e21095 :=
  NatAddOne.iotaSucc s.recf (Level.succ (Level.succ Level.zero)) (m := e6079) (z := e5460) (s := e21088) (mj := e12068) (ts := []) (x := e12067) (safe := e12067) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h42358 s)

private theorem h42360 (s : Reads G) : Core.Red G.1 G.2 e21094 e21096 :=
  baseFull (.red_app e6114 e6134 e21088 (h2961 s) ⟨by decide, by decide⟩)

private theorem h42371 (s : Reads G) : Core.Red G.1 G.2 e21096 e21099 :=
  baseFull (.red_beta e6121 e6133 e21088 e21099 (by exact plugCorrect [e21088] rfl e6133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42372 (s : Reads G) : Core.Red G.1 G.2 e21094 e21099 :=
  baseFull (.red_trans e21094 e21096 e21099 (h42360 s) (h42371 s) ⟨by decide, by decide⟩)

private theorem h42373 (s : Reads G) : Core.Red G.1 G.2 e21095 e21100 :=
  baseFull (.red_app e21094 e21099 e12067 (h42372 s) ⟨by decide, by decide⟩)

private theorem h42379 (s : Reads G) : Core.Red G.1 G.2 e21100 e21103 :=
  baseFull (.red_beta e1 e21098 e12067 e21103 (by exact plugCorrect [e12067] rfl e21098 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42386 (s : Reads G) : Core.Red G.1 G.2 e21101 e21107 :=
  baseFull (.red_beta e1 e21087 e12067 e21107 (by exact plugCorrect [e12067] rfl e21087 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42387 (s : Reads G) : Core.Red G.1 G.2 e21103 e21108 :=
  baseFull (.red_app e21101 e21107 e21102 (h42386 s) ⟨by decide, by decide⟩)

private theorem h42392 (s : Reads G) : Core.Red G.1 G.2 e21108 e21109 :=
  baseFull (.red_beta e0 e21106 e21102 e21109 (by exact plugCorrect [e21102] rfl e21106 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42393 (s : Reads G) : Core.Red G.1 G.2 e21103 e21109 :=
  baseFull (.red_trans e21103 e21108 e21109 (h42387 s) (h42392 s) ⟨by decide, by decide⟩)

private theorem h42394 (s : Reads G) : Core.Red G.1 G.2 e21100 e21109 :=
  baseFull (.red_trans e21100 e21103 e21109 (h42379 s) (h42393 s) ⟨by decide, by decide⟩)

private theorem h42395 (s : Reads G) : Core.Red G.1 G.2 e21095 e21109 :=
  baseFull (.red_trans e21095 e21100 e21109 (h42373 s) (h42394 s) ⟨by decide, by decide⟩)

private theorem h42396 (s : Reads G) : Core.Red G.1 G.2 e21093 e21109 :=
  baseFull (.red_trans e21093 e21095 e21109 (h42359 s) (h42395 s) ⟨by decide, by decide⟩)

private theorem h42397 (s : Reads G) : Core.Red G.1 G.2 e21092 e21109 :=
  baseFull (.red_trans e21092 e21093 e21109 (h42344 s) (h42396 s) ⟨by decide, by decide⟩)

private theorem h42398 (s : Reads G) : Core.Red G.1 G.2 e21083 e21109 :=
  baseFull (.red_trans e21083 e21092 e21109 (h42341 s) (h42397 s) ⟨by decide, by decide⟩)

private theorem h42399 (s : Reads G) : Core.Red G.1 G.2 e21025 e21109 :=
  baseFull (.red_trans e21025 e21083 e21109 (h42321 s) (h42398 s) ⟨by decide, by decide⟩)

private theorem h42430 (s : Reads G) : Core.Check G.1 G.2 e21048 e21104 :=
  StringListBelowAt.firstField s.proj (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (.lmax_same _) (.lmax_same _) rfl (a := e21104) (b := e21102) (h42304 s) (.inr (h42399 s)) rfl rfl rfl

private theorem h42435 (s : Reads G) : Core.Red G.1 G.2 e21104 e21118 :=
  baseFull (.red_beta e1 e3638 e12067 e21118 (by exact plugCorrect [e12067] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42437 (s : Reads G) : Core.Check G.1 G.2 e20963 e36 :=
  baseFull (.check_app e3407 e8886 e334 e1 e36 e1 e36 (h37301 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42438 (s : Reads G) : Core.Check G.1 G.2 e20964 e1 :=
  baseFull (.check_app e20963 e4964 e36 e1 e1 e1 e1 (h42437 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42447 (s : Reads G) : Core.Check G.1 G.2 e21049 e21121 :=
  baseFull (.check_app e21048 e20964 e21104 e1 e21117 e1 e21121 (h42430 s) (.inr (h42435 s)) (h42438 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20964] rfl e21117 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42449 (s : Reads G) : Core.Check G.1 G.2 e3707 e3614 :=
  baseFull (.check_const 189 0 0 [] e3614 e3614 rfl s.c150 (by lv) ⟨by decide, by decide⟩)

private theorem h42464 (s : Reads G) : Core.Check G.1 G.2 e20966 e21131 :=
  baseFull (.check_app e3707 e8886 e3614 e1 e3613 e1 e21131 (h42449 s) (.inl rfl) (h9990 s) (fun h => (h rfl).elim) (by exact plugCorrect [e8886] rfl e3613 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42476 (s : Reads G) : Core.Check G.1 G.2 e20967 e21136 :=
  baseFull (.check_app e20966 e4964 e21131 e1 e21130 e1 e21136 (h42464 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e21130 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42490 (s : Reads G) : Core.Check G.1 G.2 e21026 e21142 :=
  baseFull (.check_app e20967 e12067 e21136 e1 e21135 e1 e21142 (h42476 s) (.inl rfl) (h18410 s) (fun h => (h rfl).elim) (by exact plugCorrect [e12067] rfl e21135 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42491 (s : Reads G) : Core.Check G.1 G.2 e20877 e16117 :=
  baseFull (.check_fvar 1 e16117 ⟨by decide, by decide⟩)

private theorem h42493 (s : Reads G) : Core.Check G.1 G.2 e21027 e21141 :=
  baseFull (.check_app e21026 e20877 e21142 e16117 e21141 e16117 e21141 (h42490 s) (.inl rfl) (h42491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20877] rfl e21141 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42494 (s : Reads G) : Core.Check G.1 G.2 e21068 e20959 :=
  baseFull (.check_fvar 8 e20959 ⟨by decide, by decide⟩)

private theorem h42496 (s : Reads G) : Core.Check G.1 G.2 e21069 e21140 :=
  baseFull (.check_app e21027 e21068 e21141 e20959 e21140 e20959 e21140 (h42493 s) (.inl rfl) (h42494 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21068] rfl e21140 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42497 (s : Reads G) : Core.Check G.1 G.2 e21038 e21024 :=
  baseFull (.check_fvar 6 e21024 ⟨by decide, by decide⟩)

private theorem h42498 (s : Reads G) : Core.Red G.1 G.2 e20949 e21143 :=
  baseFull (.red_app e1909 e11459 e8886 (h16749 s) ⟨by decide, by decide⟩)

private theorem h42499 (s : Reads G) : Core.Red G.1 G.2 e21024 e21144 :=
  baseFull (.red_app e20949 e21143 e12068 (h42498 s) ⟨by decide, by decide⟩)

private theorem h42500 (s : Reads G) : Core.Red G.1 G.2 e21139 e21145 :=
  baseFull (.red_app e20949 e21143 e21138 (h42498 s) ⟨by decide, by decide⟩)

private theorem h42501 (s : Reads G) : Core.Red G.1 G.2 e21143 e21146 :=
  baseFull (.red_app e11459 e11464 e8886 (h16760 s) ⟨by decide, by decide⟩)

private theorem h42502 (s : Reads G) : Core.Red G.1 G.2 e21145 e21147 :=
  baseFull (.red_app e21143 e21146 e21138 (h42501 s) ⟨by decide, by decide⟩)

private theorem h42503 (s : Reads G) : Core.Red G.1 G.2 e21144 e21148 :=
  baseFull (.red_app e21143 e21146 e12068 (h42501 s) ⟨by decide, by decide⟩)

private theorem h42504 (s : Reads G) : Core.Red G.1 G.2 e21146 e21149 :=
  baseFull (.red_app e11464 e1906 e8886 (h16772 s) ⟨by decide, by decide⟩)

private theorem h42505 (s : Reads G) : Core.Red G.1 G.2 e21148 e21150 :=
  baseFull (.red_app e21146 e21149 e12068 (h42504 s) ⟨by decide, by decide⟩)

private theorem h42506 (s : Reads G) : Core.Red G.1 G.2 e21147 e21151 :=
  baseFull (.red_app e21146 e21149 e21138 (h42504 s) ⟨by decide, by decide⟩)

private theorem h42507 (s : Reads G) : Core.Red G.1 G.2 e21137 e21152 :=
  baseFull (.red_app e523 e5339 e12067 (h1029 s) ⟨by decide, by decide⟩)

private theorem h42508 (s : Reads G) : Core.Red G.1 G.2 e21138 e21153 :=
  baseFull (.red_app e21137 e21152 e557 (h42507 s) ⟨by decide, by decide⟩)

private theorem h42509 (s : Reads G) : Core.Red G.1 G.2 e21152 e21154 :=
  baseFull (.red_app e5339 e5351 e12067 (h1053 s) ⟨by decide, by decide⟩)

private theorem h42510 (s : Reads G) : Core.Red G.1 G.2 e21153 e21155 :=
  baseFull (.red_app e21152 e21154 e557 (h42509 s) ⟨by decide, by decide⟩)

private theorem h42511 (s : Reads G) : Core.Red G.1 G.2 e21154 e21156 :=
  baseFull (.red_app e5351 e5386 e12067 (h1116 s) ⟨by decide, by decide⟩)

private theorem h42516 (s : Reads G) : Core.Red G.1 G.2 e21156 e21159 :=
  baseFull (.red_beta e1 e5385 e12067 e21159 (by exact plugCorrect [e12067] rfl e5385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42517 (s : Reads G) : Core.Red G.1 G.2 e21154 e21159 :=
  baseFull (.red_trans e21154 e21156 e21159 (h42511 s) (h42516 s) ⟨by decide, by decide⟩)

private theorem h42518 (s : Reads G) : Core.Red G.1 G.2 e21155 e21160 :=
  baseFull (.red_app e21154 e21159 e557 (h42517 s) ⟨by decide, by decide⟩)

private theorem h42521 (s : Reads G) : Core.Red G.1 G.2 e21160 e21161 :=
  baseFull (.red_beta e1 e21158 e557 e21161 (by exact plugCorrect [e557] rfl e21158 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42522 (s : Reads G) : Core.Red G.1 G.2 e21155 e21161 :=
  baseFull (.red_trans e21155 e21160 e21161 (h42518 s) (h42521 s) ⟨by decide, by decide⟩)

private theorem h42523 (s : Reads G) : Core.Red G.1 G.2 e21157 e21162 :=
  baseFull (.red_app e5382 e5397 e12067 (h1136 s) ⟨by decide, by decide⟩)

private theorem h42524 (s : Reads G) : Core.Red G.1 G.2 e21161 e21163 :=
  baseFull (.red_app e21157 e21162 e557 (h42523 s) ⟨by decide, by decide⟩)

private theorem h42525 (s : Reads G) : Core.Red G.1 G.2 e21162 e21164 :=
  baseFull (.red_app e5397 e5402 e12067 (h1146 s) ⟨by decide, by decide⟩)

private theorem h42526 (s : Reads G) : Core.Red G.1 G.2 e21163 e21165 :=
  baseFull (.red_app e21162 e21164 e557 (h42525 s) ⟨by decide, by decide⟩)

private theorem h42527 (s : Reads G) : Core.Red G.1 G.2 e21164 e21166 :=
  baseFull (.red_app e5402 e519 e12067 (h1156 s) ⟨by decide, by decide⟩)

private theorem h42528 (s : Reads G) : Core.Red G.1 G.2 e21165 e21167 :=
  baseFull (.red_app e21164 e21166 e557 (h42527 s) ⟨by decide, by decide⟩)

private theorem h42536 (s : Reads G) : Core.Red G.1 G.2 e21168 e21171 :=
  baseFull (.red_beta e1 e517 e12067 e21171 (by exact plugCorrect [e12067] rfl e517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42537 (s : Reads G) : Core.Red G.1 G.2 e21169 e21172 :=
  baseFull (.red_app e21168 e21171 e557 (h42536 s) ⟨by decide, by decide⟩)

private theorem h42540 (s : Reads G) : Core.Red G.1 G.2 e21172 e21173 :=
  baseFull (.red_beta e1 e21170 e557 e21173 (by exact plugCorrect [e557] rfl e21170 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42541 (s : Reads G) : Core.Red G.1 G.2 e21169 e21173 :=
  baseFull (.red_trans e21169 e21172 e21173 (h42537 s) (h42540 s) ⟨by decide, by decide⟩)

private theorem h42542 (s : Reads G) : Core.Red G.1 G.2 e21173 e21174 :=
  baseFull (.red_app e5413 e5430 e12067 (h1206 s) ⟨by decide, by decide⟩)

private theorem h42543 (s : Reads G) : Core.Red G.1 G.2 e21174 e21175 :=
  baseFull (.red_app e5430 e5448 e12067 (h1248 s) ⟨by decide, by decide⟩)

private theorem h42544 (s : Reads G) : Core.Red G.1 G.2 e21175 e21176 :=
  baseFull (.red_app e5448 e5604 e12067 (h1584 s) ⟨by decide, by decide⟩)

private theorem h42545 (s : Reads G) : Core.Red G.1 G.2 e21176 e21177 :=
  baseFull (.red_app e5604 e5609 e12067 (h1589 s) ⟨by decide, by decide⟩)

private theorem h42546 (s : Reads G) : Core.Red G.1 G.2 e21177 e21178 :=
  baseFull (.red_app e5609 e5620 e12067 (h1615 s) ⟨by decide, by decide⟩)

private theorem h42557 (s : Reads G) : Core.Red G.1 G.2 e21178 e21183 :=
  baseFull (.red_beta e1 e5619 e12067 e21183 (by exact plugCorrect [e12067] rfl e5619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42558 (s : Reads G) : Core.Red G.1 G.2 e21177 e21183 :=
  baseFull (.red_trans e21177 e21178 e21183 (h42546 s) (h42557 s) ⟨by decide, by decide⟩)

private theorem h42559 (s : Reads G) : Core.Red G.1 G.2 e21179 e21184 :=
  baseFull (.red_app e495 e5637 e12067 (h1646 s) ⟨by decide, by decide⟩)

private theorem h42560 (s : Reads G) : Core.Red G.1 G.2 e21180 e21185 :=
  baseFull (.red_app e21179 e21184 e5542 (h42559 s) ⟨by decide, by decide⟩)

private theorem h42561 (s : Reads G) : Core.Red G.1 G.2 e21181 e21186 :=
  baseFull (.red_app e21180 e21185 e500 (h42560 s) ⟨by decide, by decide⟩)

private theorem h42562 (s : Reads G) : Core.Red G.1 G.2 e21182 e21187 :=
  baseFull (.red_app e21181 e21186 e508 (h42561 s) ⟨by decide, by decide⟩)

private theorem h42563 (s : Reads G) : Core.Red G.1 G.2 e21183 e21188 :=
  baseFull (.red_app e21182 e21187 e5589 (h42562 s) ⟨by decide, by decide⟩)

private theorem h42564 (s : Reads G) : Core.Red G.1 G.2 e21184 e21189 :=
  baseFull (.red_app e5637 e5660 e12067 (h1688 s) ⟨by decide, by decide⟩)

private theorem h42587 (s : Reads G) : Core.Red G.1 G.2 e21189 e21202 :=
  baseFull (.red_beta e1 e5659 e12067 e21202 (by exact plugCorrect [e12067] rfl e5659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42588 (s : Reads G) : Core.Red G.1 G.2 e21184 e21202 :=
  baseFull (.red_trans e21184 e21189 e21202 (h42564 s) (h42587 s) ⟨by decide, by decide⟩)

private theorem h42589 (s : Reads G) : Core.Red G.1 G.2 e21185 e21203 :=
  baseFull (.red_app e21184 e21202 e5542 (h42588 s) ⟨by decide, by decide⟩)

private theorem h42598 (s : Reads G) : Core.Red G.1 G.2 e21203 e21208 :=
  baseFull (.red_beta e1 e21201 e5542 e21208 (by exact plugCorrect [e5542] rfl e21201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42599 (s : Reads G) : Core.Red G.1 G.2 e21185 e21208 :=
  baseFull (.red_trans e21185 e21203 e21208 (h42589 s) (h42598 s) ⟨by decide, by decide⟩)

private theorem h42600 (s : Reads G) : Core.Red G.1 G.2 e21186 e21209 :=
  baseFull (.red_app e21185 e21208 e500 (h42599 s) ⟨by decide, by decide⟩)

private theorem h42608 (s : Reads G) : Core.Red G.1 G.2 e21209 e21213 :=
  baseFull (.red_beta e5645 e21207 e500 e21213 (by exact plugCorrect [e500] rfl e21207 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42609 (s : Reads G) : Core.Red G.1 G.2 e21186 e21213 :=
  baseFull (.red_trans e21186 e21209 e21213 (h42600 s) (h42608 s) ⟨by decide, by decide⟩)

private theorem h42610 (s : Reads G) : Core.Red G.1 G.2 e21187 e21214 :=
  baseFull (.red_app e21186 e21213 e508 (h42609 s) ⟨by decide, by decide⟩)

private theorem h42617 (s : Reads G) : Core.Red G.1 G.2 e21214 e21218 :=
  baseFull (.red_beta e5649 e21212 e508 e21218 (by exact plugCorrect [e508] rfl e21212 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42618 (s : Reads G) : Core.Red G.1 G.2 e21187 e21218 :=
  baseFull (.red_trans e21187 e21214 e21218 (h42610 s) (h42617 s) ⟨by decide, by decide⟩)

private theorem h42619 (s : Reads G) : Core.Red G.1 G.2 e21188 e21219 :=
  baseFull (.red_app e21187 e21218 e5589 (h42618 s) ⟨by decide, by decide⟩)

private theorem h42620 (s : Reads G) : Core.Red G.1 G.2 e21193 e21220 :=
  baseFull (.red_app e1971 e5698 e21192 (h1765 s) ⟨by decide, by decide⟩)

private theorem h42621 (s : Reads G) : Core.Red G.1 G.2 e21204 e21221 :=
  baseFull (.red_app e21193 e21220 e5542 (h42620 s) ⟨by decide, by decide⟩)

private theorem h42622 (s : Reads G) : Core.Red G.1 G.2 e21211 e21222 :=
  baseFull (.red_app e21204 e21221 e21210 (h42621 s) ⟨by decide, by decide⟩)

private theorem h42623 (s : Reads G) : Core.Red G.1 G.2 e21218 e21223 :=
  baseFull (.red_app e21211 e21222 e21217 (h42622 s) ⟨by decide, by decide⟩)

private theorem h42624 (s : Reads G) : Core.Red G.1 G.2 e21219 e21224 :=
  baseFull (.red_app e21218 e21223 e5589 (h42623 s) ⟨by decide, by decide⟩)

private theorem h42652 (s : Reads G) : Core.Red G.1 G.2 e21220 e21237 :=
  baseFull (.red_beta e5415 e5697 e21192 e21237 (by exact plugCorrect [e21192] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42653 (s : Reads G) : Core.Red G.1 G.2 e21221 e21238 :=
  baseFull (.red_app e21220 e21237 e5542 (h42652 s) ⟨by decide, by decide⟩)

private theorem h42660 (s : Reads G) : Core.Red G.1 G.2 e21238 e21241 :=
  baseFull (.red_beta e1 e21236 e5542 e21241 (by exact plugCorrect [e5542] rfl e21236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42661 (s : Reads G) : Core.Red G.1 G.2 e21221 e21241 :=
  baseFull (.red_trans e21221 e21238 e21241 (h42653 s) (h42660 s) ⟨by decide, by decide⟩)

private theorem h42662 (s : Reads G) : Core.Red G.1 G.2 e21222 e21242 :=
  baseFull (.red_app e21221 e21241 e21210 (h42661 s) ⟨by decide, by decide⟩)

private theorem h42673 (s : Reads G) : Core.Red G.1 G.2 e21242 e21246 :=
  baseFull (.red_beta e21225 e21240 e21210 e21246 (by exact plugCorrect [e21210] rfl e21240 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42674 (s : Reads G) : Core.Red G.1 G.2 e21222 e21246 :=
  baseFull (.red_trans e21222 e21242 e21246 (h42662 s) (h42673 s) ⟨by decide, by decide⟩)

private theorem h42675 (s : Reads G) : Core.Red G.1 G.2 e21223 e21247 :=
  baseFull (.red_app e21222 e21246 e21217 (h42674 s) ⟨by decide, by decide⟩)

private theorem h42688 (s : Reads G) : Core.Red G.1 G.2 e21247 e21252 :=
  baseFull (.red_beta e21227 e21245 e21217 e21252 (by exact plugCorrect [e21217] rfl e21245 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42701 (s : Reads G) : Core.Red G.1 G.2 e21252 e21256 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e21192) (z := e21210) (s := e21250) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h42722 (s : Reads G) : Core.Red G.1 G.2 e21253 e21266 :=
  baseFull (.red_beta e5415 e5557 e21192 e21266 (by exact plugCorrect [e21192] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42723 (s : Reads G) : Core.Red G.1 G.2 e21254 e21267 :=
  baseFull (.red_app e21253 e21266 e21210 (h42722 s) ⟨by decide, by decide⟩)

private theorem h42737 (s : Reads G) : Core.Red G.1 G.2 e21267 e21272 :=
  baseFull (.red_beta e21225 e21265 e21210 e21272 (by exact plugCorrect [e21210] rfl e21265 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42738 (s : Reads G) : Core.Red G.1 G.2 e21254 e21272 :=
  baseFull (.red_trans e21254 e21267 e21272 (h42723 s) (h42737 s) ⟨by decide, by decide⟩)

private theorem h42739 (s : Reads G) : Core.Red G.1 G.2 e21255 e21273 :=
  baseFull (.red_app e21254 e21272 e21250 (h42738 s) ⟨by decide, by decide⟩)

private theorem h42750 (s : Reads G) : Core.Red G.1 G.2 e21273 e21277 :=
  baseFull (.red_beta e21259 e21271 e21250 e21277 (by exact plugCorrect [e21250] rfl e21271 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42751 (s : Reads G) : Core.Red G.1 G.2 e21255 e21277 :=
  baseFull (.red_trans e21255 e21273 e21277 (h42739 s) (h42750 s) ⟨by decide, by decide⟩)

private theorem h42752 (s : Reads G) : Core.Red G.1 G.2 e21256 e21278 :=
  baseFull (.red_app e21255 e21277 e683 (h42751 s) ⟨by decide, by decide⟩)

private theorem h42758 (s : Reads G) : Core.Red G.1 G.2 e21278 e21281 :=
  baseFull (.red_beta e1 e21276 e683 e21281 (by exact plugCorrect [e683] rfl e21276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42764 (s : Reads G) : Core.Red G.1 G.2 e21279 e21284 :=
  baseFull (.red_beta e1 e21249 e683 e21284 (by exact plugCorrect [e683] rfl e21249 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42765 (s : Reads G) : Core.Red G.1 G.2 e21281 e21285 :=
  baseFull (.red_app e21279 e21284 e21280 (h42764 s) ⟨by decide, by decide⟩)

private theorem h42767 (s : Reads G) : Core.Red G.1 G.2 e21285 e21283 :=
  baseFull (.red_beta e21282 e21283 e21280 e21283 (by exact plugCorrect [e21280] rfl e21283 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42770 (s : Reads G) : Core.Red G.1 G.2 e21283 e21286 :=
  baseFull (.red_beta e1 e21216 e683 e21286 (by exact plugCorrect [e683] rfl e21216 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42778 (s : Reads G) : Core.Red G.1 G.2 e21215 e21290 :=
  baseFull (.red_beta e1 e507 e12067 e21290 (by exact plugCorrect [e12067] rfl e507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42779 (s : Reads G) : Core.Red G.1 G.2 e21286 e21291 :=
  baseFull (.red_app e21215 e21290 e683 (h42778 s) ⟨by decide, by decide⟩)

private theorem h42782 (s : Reads G) : Core.Red G.1 G.2 e21291 e21292 :=
  baseFull (.red_beta e1 e21289 e683 e21292 (by exact plugCorrect [e683] rfl e21289 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42783 (s : Reads G) : Core.Red G.1 G.2 e21286 e21292 :=
  baseFull (.red_trans e21286 e21291 e21292 (h42779 s) (h42782 s) ⟨by decide, by decide⟩)

private theorem h42784 (s : Reads G) : Core.Red G.1 G.2 e21283 e21292 :=
  baseFull (.red_trans e21283 e21286 e21292 (h42770 s) (h42783 s) ⟨by decide, by decide⟩)

private theorem h42785 (s : Reads G) : Core.Red G.1 G.2 e21285 e21292 :=
  baseFull (.red_trans e21285 e21283 e21292 (h42767 s) (h42784 s) ⟨by decide, by decide⟩)

private theorem h42786 (s : Reads G) : Core.Red G.1 G.2 e21281 e21292 :=
  baseFull (.red_trans e21281 e21285 e21292 (h42765 s) (h42785 s) ⟨by decide, by decide⟩)

private theorem h42787 (s : Reads G) : Core.Red G.1 G.2 e21278 e21292 :=
  baseFull (.red_trans e21278 e21281 e21292 (h42758 s) (h42786 s) ⟨by decide, by decide⟩)

private theorem h42788 (s : Reads G) : Core.Red G.1 G.2 e21256 e21292 :=
  baseFull (.red_trans e21256 e21278 e21292 (h42752 s) (h42787 s) ⟨by decide, by decide⟩)

private theorem h42789 (s : Reads G) : Core.Red G.1 G.2 e21252 e21292 :=
  baseFull (.red_trans e21252 e21256 e21292 (h42701 s) (h42788 s) ⟨by decide, by decide⟩)

private theorem h42790 (s : Reads G) : Core.Red G.1 G.2 e21247 e21292 :=
  baseFull (.red_trans e21247 e21252 e21292 (h42688 s) (h42789 s) ⟨by decide, by decide⟩)

private theorem h42791 (s : Reads G) : Core.Red G.1 G.2 e21223 e21292 :=
  baseFull (.red_trans e21223 e21247 e21292 (h42675 s) (h42790 s) ⟨by decide, by decide⟩)

private theorem h42792 (s : Reads G) : Core.Red G.1 G.2 e21224 e21293 :=
  baseFull (.red_app e21223 e21292 e5589 (h42791 s) ⟨by decide, by decide⟩)

private theorem h42796 (s : Reads G) : Core.Red G.1 G.2 e21293 e21295 :=
  baseFull (.red_beta e5611 e21288 e5589 e21295 (by exact plugCorrect [e5589] rfl e21288 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42797 (s : Reads G) : Core.Red G.1 G.2 e21224 e21295 :=
  baseFull (.red_trans e21224 e21293 e21295 (h42792 s) (h42796 s) ⟨by decide, by decide⟩)

private theorem h42798 (s : Reads G) : Core.Red G.1 G.2 e21294 e21296 :=
  baseFull (.red_app e5773 e5515 e12067 (h1981 s) ⟨by decide, by decide⟩)

private theorem h42799 (s : Reads G) : Core.Red G.1 G.2 e21296 e21297 :=
  baseFull (.red_app e5515 e5790 e12067 (h1984 s) ⟨by decide, by decide⟩)

private theorem h42800 (s : Reads G) : Core.Red G.1 G.2 e21297 e21298 :=
  baseFull (.red_app e5790 e5800 e12067 (h2011 s) ⟨by decide, by decide⟩)

private theorem h42807 (s : Reads G) : Core.Red G.1 G.2 e21298 e21302 :=
  baseFull (.red_beta e1 e5799 e12067 e21302 (by exact plugCorrect [e12067] rfl e5799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42808 (s : Reads G) : Core.Red G.1 G.2 e21297 e21302 :=
  baseFull (.red_trans e21297 e21298 e21302 (h42800 s) (h42807 s) ⟨by decide, by decide⟩)

private theorem h42809 (s : Reads G) : Core.Red G.1 G.2 e21299 e21303 :=
  baseFull (.red_app e21179 e21184 e339 (h42559 s) ⟨by decide, by decide⟩)

private theorem h42810 (s : Reads G) : Core.Red G.1 G.2 e21300 e21304 :=
  baseFull (.red_app e21299 e21303 e500 (h42809 s) ⟨by decide, by decide⟩)

private theorem h42811 (s : Reads G) : Core.Red G.1 G.2 e21301 e21305 :=
  baseFull (.red_app e21300 e21304 e508 (h42810 s) ⟨by decide, by decide⟩)

private theorem h42812 (s : Reads G) : Core.Red G.1 G.2 e21302 e21306 :=
  baseFull (.red_app e21301 e21305 e5462 (h42811 s) ⟨by decide, by decide⟩)

private theorem h42813 (s : Reads G) : Core.Red G.1 G.2 e21303 e21307 :=
  baseFull (.red_app e21184 e21202 e339 (h42588 s) ⟨by decide, by decide⟩)

private theorem h42822 (s : Reads G) : Core.Red G.1 G.2 e21307 e21312 :=
  baseFull (.red_beta e1 e21201 e339 e21312 (by exact plugCorrect [e339] rfl e21201 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42823 (s : Reads G) : Core.Red G.1 G.2 e21303 e21312 :=
  baseFull (.red_trans e21303 e21307 e21312 (h42813 s) (h42822 s) ⟨by decide, by decide⟩)

private theorem h42824 (s : Reads G) : Core.Red G.1 G.2 e21304 e21313 :=
  baseFull (.red_app e21303 e21312 e500 (h42823 s) ⟨by decide, by decide⟩)

private theorem h42829 (s : Reads G) : Core.Red G.1 G.2 e21313 e21316 :=
  baseFull (.red_beta e5645 e21311 e500 e21316 (by exact plugCorrect [e500] rfl e21311 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42830 (s : Reads G) : Core.Red G.1 G.2 e21304 e21316 :=
  baseFull (.red_trans e21304 e21313 e21316 (h42824 s) (h42829 s) ⟨by decide, by decide⟩)

private theorem h42831 (s : Reads G) : Core.Red G.1 G.2 e21305 e21317 :=
  baseFull (.red_app e21304 e21316 e508 (h42830 s) ⟨by decide, by decide⟩)

private theorem h42834 (s : Reads G) : Core.Red G.1 G.2 e21317 e21318 :=
  baseFull (.red_beta e5649 e21315 e508 e21318 (by exact plugCorrect [e508] rfl e21315 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42835 (s : Reads G) : Core.Red G.1 G.2 e21305 e21318 :=
  baseFull (.red_trans e21305 e21317 e21318 (h42831 s) (h42834 s) ⟨by decide, by decide⟩)

private theorem h42836 (s : Reads G) : Core.Red G.1 G.2 e21306 e21319 :=
  baseFull (.red_app e21305 e21318 e5462 (h42835 s) ⟨by decide, by decide⟩)

private theorem h42837 (s : Reads G) : Core.Red G.1 G.2 e21308 e21320 :=
  baseFull (.red_app e21193 e21220 e339 (h42620 s) ⟨by decide, by decide⟩)

private theorem h42838 (s : Reads G) : Core.Red G.1 G.2 e21314 e21321 :=
  baseFull (.red_app e21308 e21320 e21210 (h42837 s) ⟨by decide, by decide⟩)

private theorem h42839 (s : Reads G) : Core.Red G.1 G.2 e21318 e21322 :=
  baseFull (.red_app e21314 e21321 e21217 (h42838 s) ⟨by decide, by decide⟩)

private theorem h42840 (s : Reads G) : Core.Red G.1 G.2 e21319 e21323 :=
  baseFull (.red_app e21318 e21322 e5462 (h42839 s) ⟨by decide, by decide⟩)

private theorem h42841 (s : Reads G) : Core.Red G.1 G.2 e21320 e21324 :=
  baseFull (.red_app e21220 e21237 e339 (h42652 s) ⟨by decide, by decide⟩)

private theorem h42848 (s : Reads G) : Core.Red G.1 G.2 e21324 e21327 :=
  baseFull (.red_beta e1 e21236 e339 e21327 (by exact plugCorrect [e339] rfl e21236 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42849 (s : Reads G) : Core.Red G.1 G.2 e21320 e21327 :=
  baseFull (.red_trans e21320 e21324 e21327 (h42841 s) (h42848 s) ⟨by decide, by decide⟩)

private theorem h42850 (s : Reads G) : Core.Red G.1 G.2 e21321 e21328 :=
  baseFull (.red_app e21320 e21327 e21210 (h42849 s) ⟨by decide, by decide⟩)

private theorem h42854 (s : Reads G) : Core.Red G.1 G.2 e21328 e21330 :=
  baseFull (.red_beta e21225 e21326 e21210 e21330 (by exact plugCorrect [e21210] rfl e21326 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42855 (s : Reads G) : Core.Red G.1 G.2 e21321 e21330 :=
  baseFull (.red_trans e21321 e21328 e21330 (h42850 s) (h42854 s) ⟨by decide, by decide⟩)

private theorem h42856 (s : Reads G) : Core.Red G.1 G.2 e21322 e21331 :=
  baseFull (.red_app e21321 e21330 e21217 (h42855 s) ⟨by decide, by decide⟩)

private theorem h42859 (s : Reads G) : Core.Red G.1 G.2 e21331 e21332 :=
  baseFull (.red_beta e21227 e21329 e21217 e21332 (by exact plugCorrect [e21217] rfl e21329 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42866 (s : Reads G) : Core.Red G.1 G.2 e21332 e21335 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e21192) (z := e21210) (s := e21250) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h42870 (s : Reads G) : Core.Red G.1 G.2 e21333 e21337 :=
  baseFull (.red_beta e5415 e5777 e21192 e21337 (by exact plugCorrect [e21192] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42871 (s : Reads G) : Core.Red G.1 G.2 e21334 e21338 :=
  baseFull (.red_app e21333 e21337 e21210 (h42870 s) ⟨by decide, by decide⟩)

private theorem h42873 (s : Reads G) : Core.Red G.1 G.2 e21338 e21339 :=
  baseFull (.red_beta e21225 e21336 e21210 e21339 (by exact plugCorrect [e21210] rfl e21336 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42874 (s : Reads G) : Core.Red G.1 G.2 e21334 e21339 :=
  baseFull (.red_trans e21334 e21338 e21339 (h42871 s) (h42873 s) ⟨by decide, by decide⟩)

private theorem h42875 (s : Reads G) : Core.Red G.1 G.2 e21335 e21340 :=
  baseFull (.red_app e21334 e21339 e21250 (h42874 s) ⟨by decide, by decide⟩)

private theorem h42877 (s : Reads G) : Core.Red G.1 G.2 e21340 e21210 :=
  baseFull (.red_beta e21259 e21210 e21250 e21210 (by exact plugCorrect [e21250] rfl e21210 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42880 (s : Reads G) : Core.Red G.1 G.2 e21210 e21341 :=
  baseFull (.red_beta e1 e499 e12067 e21341 (by exact plugCorrect [e12067] rfl e499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42881 (s : Reads G) : Core.Red G.1 G.2 e21340 e21341 :=
  baseFull (.red_trans e21340 e21210 e21341 (h42877 s) (h42880 s) ⟨by decide, by decide⟩)

private theorem h42882 (s : Reads G) : Core.Red G.1 G.2 e21335 e21341 :=
  baseFull (.red_trans e21335 e21340 e21341 (h42875 s) (h42881 s) ⟨by decide, by decide⟩)

private theorem h42883 (s : Reads G) : Core.Red G.1 G.2 e21332 e21341 :=
  baseFull (.red_trans e21332 e21335 e21341 (h42866 s) (h42882 s) ⟨by decide, by decide⟩)

private theorem h42884 (s : Reads G) : Core.Red G.1 G.2 e21331 e21341 :=
  baseFull (.red_trans e21331 e21332 e21341 (h42859 s) (h42883 s) ⟨by decide, by decide⟩)

private theorem h42885 (s : Reads G) : Core.Red G.1 G.2 e21322 e21341 :=
  baseFull (.red_trans e21322 e21331 e21341 (h42856 s) (h42884 s) ⟨by decide, by decide⟩)

private theorem h42886 (s : Reads G) : Core.Red G.1 G.2 e21323 e21342 :=
  baseFull (.red_app e21322 e21341 e5462 (h42885 s) ⟨by decide, by decide⟩)

private theorem h42888 (s : Reads G) : Core.Red G.1 G.2 e21342 e12067 :=
  baseFull (.red_beta e498 e12067 e5462 e12067 (by exact plugCorrect [e5462] rfl e12067 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42889 (s : Reads G) : Core.Red G.1 G.2 e21323 e12067 :=
  baseFull (.red_trans e21323 e21342 e12067 (h42886 s) (h42888 s) ⟨by decide, by decide⟩)

private theorem h42891 (s : Reads G) : Core.DefEq G.1 G.2 e21323 e12067 true :=
  baseFull (.defeq_red e21323 e12067 e12067 true true false (h42889 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e12067 [] (Spine.spine_head e12067 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42892 (s : Reads G) : Core.DefEq G.1 G.2 e21319 e12067 true :=
  baseFull (.defeq_red e21319 e21323 e12067 true true true (h42840 s) (fun _ => h42891 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42893 (s : Reads G) : Core.DefEq G.1 G.2 e21306 e12067 true :=
  baseFull (.defeq_red e21306 e21319 e12067 true true true (h42836 s) (fun _ => h42892 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42894 (s : Reads G) : Core.DefEq G.1 G.2 e21302 e12067 true :=
  baseFull (.defeq_red e21302 e21306 e12067 true true true (h42812 s) (fun _ => h42893 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42895 (s : Reads G) : Core.DefEq G.1 G.2 e21297 e12067 true :=
  baseFull (.defeq_red e21297 e21302 e12067 true true true (h42808 s) (fun _ => h42894 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42896 (s : Reads G) : Core.DefEq G.1 G.2 e21296 e12067 true :=
  baseFull (.defeq_red e21296 e21297 e12067 true true true (h42799 s) (fun _ => h42895 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42897 (s : Reads G) : Core.DefEq G.1 G.2 e21294 e12067 true :=
  baseFull (.defeq_red e21294 e21296 e12067 true true true (h42798 s) (fun _ => h42896 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42898 (s : Reads G) : Core.DefEq G.1 G.2 e21295 e12068 true :=
  baseFull (.defeq_app_ev e37 e21294 e37 e12067 e21295 e12068 true true (fun h => (h rfl).elim) (fun _ => h42897 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class100,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class7, s.class25, s.class100,Expr.fvb]⟩, (by simp [primitiveClass,s.class7, s.class25, s.class100]), (by simp [primitiveClass,s.class7, s.class25, s.class100])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h42899 (s : Reads G) : Core.DefEq G.1 G.2 e21224 e12068 true :=
  baseFull (.defeq_red e21224 e21295 e12068 true true true (h42797 s) (fun _ => h42898 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42900 (s : Reads G) : Core.DefEq G.1 G.2 e21219 e12068 true :=
  baseFull (.defeq_red e21219 e21224 e12068 true true true (h42624 s) (fun _ => h42899 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42901 (s : Reads G) : Core.DefEq G.1 G.2 e21188 e12068 true :=
  baseFull (.defeq_red e21188 e21219 e12068 true true true (h42619 s) (fun _ => h42900 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42902 (s : Reads G) : Core.DefEq G.1 G.2 e21183 e12068 true :=
  baseFull (.defeq_red e21183 e21188 e12068 true true true (h42563 s) (fun _ => h42901 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42903 (s : Reads G) : Core.DefEq G.1 G.2 e21177 e12068 true :=
  baseFull (.defeq_red e21177 e21183 e12068 true true true (h42558 s) (fun _ => h42902 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42904 (s : Reads G) : Core.DefEq G.1 G.2 e21176 e12068 true :=
  baseFull (.defeq_red e21176 e21177 e12068 true true true (h42545 s) (fun _ => h42903 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42905 (s : Reads G) : Core.DefEq G.1 G.2 e21175 e12068 true :=
  baseFull (.defeq_red e21175 e21176 e12068 true true true (h42544 s) (fun _ => h42904 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42906 (s : Reads G) : Core.DefEq G.1 G.2 e21174 e12068 true :=
  baseFull (.defeq_red e21174 e21175 e12068 true true true (h42543 s) (fun _ => h42905 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42907 (s : Reads G) : Core.DefEq G.1 G.2 e21173 e12068 true :=
  baseFull (.defeq_red e21173 e21174 e12068 true true true (h42542 s) (fun _ => h42906 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42908 (s : Reads G) : Core.DefEq G.1 G.2 e21169 e12068 true :=
  baseFull (.defeq_red e21169 e21173 e12068 true true true (h42541 s) (fun _ => h42907 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42909 (s : Reads G) : Core.DefEq G.1 G.2 e21167 e12068 false :=
  baseFull (.defeq_delta_nat 50 0 e518 e334 e21167 e12068 e12068 e12068 [e12067,e557] false false (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) rfl (by decide) (fun _ => relax (h42908 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class7, s.class25, s.class100,Expr.fvb]) (by simp [primitiveClass,s.class7, s.class25, s.class100]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h42910 (s : Reads G) : Core.DefEq G.1 G.2 e21165 e12068 false :=
  baseFull (.defeq_red e21165 e21167 e12068 false false true (h42528 s) (fun _ => h42909 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42911 (s : Reads G) : Core.DefEq G.1 G.2 e21163 e12068 false :=
  baseFull (.defeq_red e21163 e21165 e12068 false false true (h42526 s) (fun _ => h42910 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42912 (s : Reads G) : Core.DefEq G.1 G.2 e21161 e12068 false :=
  baseFull (.defeq_red e21161 e21163 e12068 false false true (h42524 s) (fun _ => h42911 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42913 (s : Reads G) : Core.DefEq G.1 G.2 e21155 e12068 false :=
  baseFull (.defeq_red e21155 e21161 e12068 false false true (h42522 s) (fun _ => h42912 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42914 (s : Reads G) : Core.DefEq G.1 G.2 e21153 e12068 false :=
  baseFull (.defeq_red e21153 e21155 e12068 false false true (h42510 s) (fun _ => h42913 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42915 (s : Reads G) : Core.DefEq G.1 G.2 e21138 e12068 false :=
  baseFull (.defeq_red e21138 e21153 e12068 false false true (h42508 s) (fun _ => h42914 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42921 (s : Reads G) : Core.DefEq G.1 G.2 e21151 e21150 false :=
  baseFull (.defeq_app e21149 e21138 e21149 e12068 false false (fun h => (h rfl).elim) (fun _ => h42915 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e8886,e21138]) s.elim100 s.plain100) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e8886,e12068]) s.elim100 s.plain100) ⟨by decide,by decide,.inl rfl⟩)

private theorem h42922 (s : Reads G) : Core.DefEq G.1 G.2 e21147 e21150 false :=
  baseFull (.defeq_red e21147 e21151 e21150 false false true (h42506 s) (fun _ => h42921 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42923 (s : Reads G) : Core.DefEq G.1 G.2 e21150 e21147 false :=
  baseFull (.defeq_symm e21150 e21147 false false (h42922 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42924 (s : Reads G) : Core.DefEq G.1 G.2 e21148 e21147 false :=
  baseFull (.defeq_red e21148 e21150 e21147 false false true (h42505 s) (fun _ => h42923 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42925 (s : Reads G) : Core.DefEq G.1 G.2 e21144 e21147 false :=
  baseFull (.defeq_red e21144 e21148 e21147 false false true (h42503 s) (fun _ => h42924 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42926 (s : Reads G) : Core.DefEq G.1 G.2 e21147 e21144 false :=
  baseFull (.defeq_symm e21147 e21144 false false (h42925 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42927 (s : Reads G) : Core.DefEq G.1 G.2 e21145 e21144 false :=
  baseFull (.defeq_red e21145 e21147 e21144 false false true (h42502 s) (fun _ => h42926 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42928 (s : Reads G) : Core.DefEq G.1 G.2 e21139 e21144 false :=
  baseFull (.defeq_red e21139 e21145 e21144 false false true (h42500 s) (fun _ => h42927 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42929 (s : Reads G) : Core.DefEq G.1 G.2 e21144 e21139 false :=
  baseFull (.defeq_symm e21144 e21139 false false (h42928 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42930 (s : Reads G) : Core.DefEq G.1 G.2 e21024 e21139 false :=
  baseFull (.defeq_red e21024 e21144 e21139 false false true (h42499 s) (fun _ => h42929 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h42932 (s : Reads G) : Core.Check G.1 G.2 e21070 e21120 :=
  baseFull (.check_app_open e21069 e21038 e21140 e21139 e21120 e21024 e21120 (h42496 s) (.inl rfl) (h42497 s) (fun _ => h42930 s) trivial (by exact plugCorrect [e21038] rfl e21120 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42934 (s : Reads G) : Core.Check G.1 G.2 e21071 e1 :=
  baseFull (.check_app e21049 e21070 e21121 e21120 e1 e21120 e1 (h42447 s) (.inl rfl) (h42932 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21070] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42936 (s : Reads G) : Core.Check G.1 G.2 e21072 e36 :=
  baseFull (.check_app e523 e21071 e334 e1 e36 e1 e36 (h966 s) (.inl rfl) (h42934 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21071] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42937 (s : Reads G) : Core.Check G.1 G.2 e21073 e1 :=
  baseFull (.check_app e21072 e557 e36 e1 e1 e1 e1 (h42936 s) (.inl rfl) (h997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e557] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42939 (s : Reads G) : Core.Check G.1 G.2 e21053 e21063 :=
  baseFull (.check_lam e20959 e21052 e21073 e1 e1 e9 8 Level.zero (by decide) (by exact plugCorrect [e21068] rfl e21052 0 (by decide)) (h42267 s) (.inl rfl) (h42937 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42941 (s : Reads G) : Core.Check G.1 G.2 e21054 e21065 :=
  baseFull (.check_app e20962 e21053 e21066 e21063 e21065 e21063 e21065 (h42291 s) (.inl rfl) (h42939 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21053] rfl e21065 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42943 (s : Reads G) : Core.Check G.1 G.2 e20977 e9 :=
  baseFull (.check_app e764 e20959 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h42267 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20959] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42946 (s : Reads G) : Core.Check G.1 G.2 e20978 e21064 :=
  baseFull (.check_lam e20977 e686 e686 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e21343] rfl e686 0 (by decide)) (h42943 s) (.inl rfl) (h2685 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42948 (s : Reads G) : Core.Check G.1 G.2 e21055 e1 :=
  baseFull (.check_app e21054 e20978 e21065 e21064 e1 e21064 e1 (h42941 s) (.inl rfl) (h42946 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20978] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42950 (s : Reads G) : Core.Check G.1 G.2 e21046 e21344 :=
  baseFull (.check_lam e21025 e21045 e21055 e1 e1 e0 7 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e21047] rfl e21045 0 (by decide)) (h42236 s) (.inl rfl) (h42948 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42952 (s : Reads G) : Core.Check G.1 G.2 e21037 e21345 :=
  baseFull (.check_lam e21024 e21036 e21046 e21344 e21344 e9 6 Level.zero (by decide) (by exact plugCorrect [e21038] rfl e21036 0 (by decide)) (h42216 s) (.inl rfl) (h42950 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42959 (s : Reads G) : Core.Check G.1 G.2 e20982 e21348 :=
  baseFull (.check_lam e1 e20981 e21037 e21345 e21347 e0 5 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e12067] rfl e20981 0 (by decide)) (h1 s) (.inl rfl) (h42952 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42977 (s : Reads G) : Core.Red G.1 G.2 e21349 e21353 :=
  baseFull (.red_beta e1 e20953 e12068 e21353 (by exact plugCorrect [e12068] rfl e20953 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42978 (s : Reads G) : Core.Red G.1 G.2 e21352 e21354 :=
  baseFull (.red_app e21349 e21353 e21038 (h42977 s) ⟨by decide, by decide⟩)

private theorem h42979 (s : Reads G) : Core.Red G.1 G.2 e21354 e21344 :=
  baseFull (.red_beta e21024 e21344 e21038 e21344 (by exact plugCorrect [e21038] rfl e21344 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42980 (s : Reads G) : Core.Red G.1 G.2 e21352 e21344 :=
  baseFull (.red_trans e21352 e21354 e21344 (h42978 s) (h42979 s) ⟨by decide, by decide⟩)

private theorem h42983 (s : Reads G) : Core.DefEq G.1 G.2 e21352 e21344 true :=
  baseFull (.defeq_red e21352 e21344 e21344 true true false (h42980 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e21344 [] (Spine.spine_head e21344 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42984 (s : Reads G) : Core.DefEq G.1 G.2 e21344 e21352 true :=
  baseFull (.defeq_symm e21344 e21352 true true (h42983 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h42985 (s : Reads G) : Core.DefEq G.1 G.2 e21345 e21351 true :=
  baseFull (.defeq_pi e21024 e21024 e21344 e21350 e21344 e21352 6 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e21038] rfl e21344 0 (by decide)) (by exact plugCorrect [e21038] rfl e21350 0 (by decide)) (fun _ => h42984 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h42986 (s : Reads G) : Core.DefEq G.1 G.2 e21348 e21012 true :=
  baseFull (.defeq_pi e1 e1 e21347 e21011 e21345 e21351 5 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e12067] rfl e21347 0 (by decide)) (by exact plugCorrect [e12067] rfl e21011 0 (by decide)) (fun _ => h42985 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h42988 (s : Reads G) : Core.Check G.1 G.2 e20988 e21022 :=
  baseFull (.check_app e20987 e20982 e21023 e21012 e21022 e21348 e21022 (h42193 s) (.inl rfl) (h42959 s) (fun _ => h42986 s) (by exact plugCorrect [e20982] rfl e21022 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42994 (s : Reads G) : Core.Red G.1 G.2 e21018 e21356 :=
  baseFull (.red_beta e1 e20953 e5965 e21356 (by exact plugCorrect [e5965] rfl e20953 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42995 (s : Reads G) : Core.Red G.1 G.2 e21022 e21357 :=
  baseFull (.red_app e21018 e21356 e20986 (h42994 s) ⟨by decide, by decide⟩)

private theorem h42997 (s : Reads G) : Core.Red G.1 G.2 e21357 e21355 :=
  baseFull (.red_beta e20950 e21355 e20986 e21355 (by exact plugCorrect [e20986] rfl e21355 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h42998 (s : Reads G) : Core.Red G.1 G.2 e21022 e21355 :=
  baseFull (.red_trans e21022 e21357 e21355 (h42995 s) (h42997 s) ⟨by decide, by decide⟩)

private theorem h42999 (s : Reads G) : Core.Check G.1 G.2 e20945 e20936 :=
  baseFull (.check_fvar 3 e20936 ⟨by decide, by decide⟩)

private theorem h43000 (s : Reads G) : Core.Check G.1 G.2 e20989 e1 :=
  baseFull (.check_app e20988 e20945 e21022 e20936 e1 e20936 e1 (h42988 s) (.inr (h42998 s)) (h42999 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20945] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43002 (s : Reads G) : Core.Check G.1 G.2 e20985 e21358 :=
  baseFull (.check_lam e20950 e20984 e20989 e1 e1 e9 5 Level.zero (by decide) (by exact plugCorrect [e20986] rfl e20984 0 (by decide)) (h42101 s) (.inl rfl) (h43000 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43009 (s : Reads G) : Core.Check G.1 G.2 e20948 e21360 :=
  baseFull (.check_lam e1 e20947 e20985 e21358 e21359 e0 4 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e8886] rfl e20947 0 (by decide)) (h1 s) (.inl rfl) (h43002 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43011 (s : Reads G) : Core.Check G.1 G.2 e20944 e21361 :=
  baseFull (.check_lam e20936 e20943 e20948 e21360 e21360 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20945] rfl e20943 0 (by decide)) (h42030 s) (.inl rfl) (h43009 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43021 (s : Reads G) : Core.Check G.1 G.2 e20935 e3646 :=
  baseFull (.check_lam e1 e20934 e20944 e21361 e3645 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e20934 0 (by decide)) (h1 s) (.inl rfl) (h43011 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43023 (s : Reads G) : Core.Check G.1 G.2 e20917 e20876 :=
  baseFull (.check_lam e16117 e20916 e20935 e3646 e3646 e9 1 Level.zero (by decide) (by exact plugCorrect [e20877] rfl e20916 0 (by decide)) (h29867 s) (.inl rfl) (h43021 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43027 (s : Reads G) : Core.Check G.1 G.2 e3732 e3648 :=
  baseFull (.check_lam e1 e3731 e20917 e20876 e3647 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3731 0 (by decide)) (h1 s) (.inl rfl) (h43023 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3648
def declValue : Expr := e3732
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go") "_f"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h41932 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h43027 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HAdd") "hAdd")
  | 110 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HSub") "hSub")
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 10 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "below")
  | 177 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLe")
  | 184 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go") "match_1")
  | 189 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div_rec_fuel_lemma")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 7 => (ConLeche.Name.str .anonymous "PProd")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | 96 => (ConLeche.Name.str .anonymous "instAddNat")
  | 101 => (ConLeche.Name.str .anonymous "instHAdd")
  | 111 => (ConLeche.Name.str .anonymous "instHSub")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | 106 => (ConLeche.Name.str .anonymous "instSubNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 185).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 185)) := by decide

end VLean.TermAdmission.NatSourceNatdivgo_f

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatdivgo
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
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e3636 : Expr := (Expr.app e3358 e7)
private abbrev e3637 : Expr := (Expr.pi e3636 e1)
private abbrev e3638 : Expr := (Expr.pi e1 e3637)
private abbrev e3639 : Expr := (Expr.lam e1 e3638)
private abbrev e3640 : Expr := (Expr.app e437 e3639)
private abbrev e3641 : Expr := (Expr.app e3640 e5)
private abbrev e3642 : Expr := (Expr.app e3358 e8)
private abbrev e3643 : Expr := (Expr.pi e3642 e1)
private abbrev e3644 : Expr := (Expr.pi e1 e3643)
private abbrev e3645 : Expr := (Expr.pi e3641 e3644)
private abbrev e3646 : Expr := (Expr.pi e1 e3645)
private abbrev e3647 : Expr := (Expr.pi e2837 e3646)
private abbrev e3648 : Expr := (Expr.pi e1 e3647)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e5965 : Expr := (Expr.fvar 2 e1)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e6751 : Expr := (Expr.fvar 3 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e16117 : Expr := (Expr.app e2836 e4964)
private abbrev e20884 : Expr := (Expr.app e1909 e4972)
private abbrev e20885 : Expr := (Expr.app e20884 e4964)
private abbrev e20886 : Expr := (Expr.pi e20885 e1)
private abbrev e20887 : Expr := (Expr.fvar 2 e20885)
private abbrev e20879 : Expr := (Expr.app e3358 e4964)
private abbrev e20880 : Expr := (Expr.pi e20879 e1)
private abbrev e20881 : Expr := (Expr.pi e1 e20880)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e20877 : Expr := (Expr.fvar 1 e16117)
private abbrev e3733 : Expr := (Expr.pi e1 e3638)
private abbrev e21362 : Expr := (Expr.pi e16117 e3733)
private abbrev e3734 : Expr := (Expr.pi e2837 e3733)
private abbrev e3735 : Expr := (Expr.pi e1 e3734)
private abbrev e21385 : Expr := (Expr.app e1909 e6751)
private abbrev e21386 : Expr := (Expr.app e21385 e5965)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e21392 : Expr := (Expr.pi e5419 e90)
private abbrev e21393 : Expr := (Expr.pi e1 e21392)
private abbrev e21394 : Expr := (Expr.pi e5415 e21393)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e21084 : Expr := (Expr.app e3639 e7)
private abbrev e21395 : Expr := (Expr.pi e3641 e21084)
private abbrev e21396 : Expr := (Expr.pi e1 e21395)
private abbrev e21397 : Expr := (Expr.pi e21396 e21084)
private abbrev e21398 : Expr := (Expr.pi e1 e21397)
private abbrev e3736 : Expr := (Expr.app e433 e3639)
private abbrev e21399 : Expr := (Expr.app e3639 e5965)
private abbrev e21400 : Expr := (Expr.pi e21396 e21399)
private abbrev e21379 : Expr := (Expr.app e3736 e5965)
private abbrev e3738 : Expr := (Expr.const 185 [])
private abbrev e20876 : Expr := (Expr.pi e16117 e3646)
private abbrev e21363 : Expr := (Expr.app e3738 e4964)
private abbrev e21372 : Expr := (Expr.app e21363 e20877)
private abbrev e21401 : Expr := (Expr.app e3639 e4964)
private abbrev e20878 : Expr := (Expr.app e3640 e4964)
private abbrev e21402 : Expr := (Expr.pi e20878 e21401)
private abbrev e20882 : Expr := (Expr.pi e20878 e20881)
private abbrev e20888 : Expr := (Expr.fvar 1 e20878)
private abbrev e21380 : Expr := (Expr.app e21379 e21372)
private abbrev e20937 : Expr := (Expr.app e3358 e5965)
private abbrev e21359 : Expr := (Expr.pi e20937 e1)
private abbrev e21360 : Expr := (Expr.pi e1 e21359)
private abbrev e21403 : Expr := (Expr.pi e21386 e1)
private abbrev e21387 : Expr := (Expr.app e21380 e6751)
private abbrev e21390 : Expr := (Expr.fvar 4 e21386)
private abbrev e21391 : Expr := (Expr.app e21387 e21390)
private abbrev e21388 : Expr := (Expr.app e21387 e5)
private abbrev e21389 : Expr := (Expr.lam e21386 e21388)
private abbrev e21381 : Expr := (Expr.app e21380 e7)
private abbrev e21382 : Expr := (Expr.app e21381 e5)
private abbrev e21383 : Expr := (Expr.lam e20937 e21382)
private abbrev e21384 : Expr := (Expr.lam e1 e21383)
private abbrev e3737 : Expr := (Expr.app e3736 e8)
private abbrev e21373 : Expr := (Expr.app e3737 e21372)
private abbrev e21374 : Expr := (Expr.app e21373 e7)
private abbrev e21375 : Expr := (Expr.app e21374 e5)
private abbrev e21376 : Expr := (Expr.lam e3636 e21375)
private abbrev e21377 : Expr := (Expr.lam e1 e21376)
private abbrev e21378 : Expr := (Expr.lam e1 e21377)
private abbrev e21364 : Expr := (Expr.app e21363 e45)
private abbrev e21365 : Expr := (Expr.app e3737 e21364)
private abbrev e21366 : Expr := (Expr.app e21365 e7)
private abbrev e21367 : Expr := (Expr.app e21366 e5)
private abbrev e21368 : Expr := (Expr.lam e3636 e21367)
private abbrev e21369 : Expr := (Expr.lam e1 e21368)
private abbrev e21370 : Expr := (Expr.lam e1 e21369)
private abbrev e21371 : Expr := (Expr.lam e16117 e21370)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e3739 : Expr := (Expr.app e3738 e50)
private abbrev e3740 : Expr := (Expr.app e3739 e45)
private abbrev e3741 : Expr := (Expr.app e3737 e3740)
private abbrev e3742 : Expr := (Expr.app e3741 e7)
private abbrev e3743 : Expr := (Expr.app e3742 e5)
private abbrev e3744 : Expr := (Expr.lam e3636 e3743)
private abbrev e3745 : Expr := (Expr.lam e1 e3744)
private abbrev e3746 : Expr := (Expr.lam e1 e3745)
private abbrev e3747 : Expr := (Expr.lam e2837 e3746)
private abbrev e3748 : Expr := (Expr.lam e1 e3747)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c26 : G.1.constType 14 1 e376 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c151 : G.1.constType 185 0 e3648 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2540 (s : Reads G) : Core.Check G.1 G.2 e5965 e1 :=
  baseFull (.check_fvar 2 e1 ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4636 (s : Reads G) : Core.Check G.1 G.2 e6751 e1 :=
  baseFull (.check_fvar 3 e1 ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29867 (s : Reads G) : Core.Check G.1 G.2 e16117 e9 :=
  baseFull (.check_app e2836 e4964 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41919 (s : Reads G) : Core.Check G.1 G.2 e20884 e28 :=
  baseFull (.check_app e1909 e4972 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41920 (s : Reads G) : Core.Check G.1 G.2 e20885 e9 :=
  baseFull (.check_app e20884 e4964 e28 e1 e9 e1 e9 (h41919 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41922 (s : Reads G) : Core.Check G.1 G.2 e20886 e0 :=
  baseFull (.check_pi e20885 e1 e1 e9 e0 2 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20887] rfl e1 0 (by decide)) (h41920 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41923 (s : Reads G) : Core.Check G.1 G.2 e20881 e0 :=
  baseFull (.check_pi e1 e20880 e20886 e0 e0 1 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e20880 0 (by decide)) (h1 s) (.inl rfl) (h41922 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h41924 (s : Reads G) : Core.Check G.1 G.2 e3639 e5415 :=
  baseFull (.check_lam e1 e3638 e20881 e0 e0 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) (h1 s) (.inl rfl) (h41923 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h42491 (s : Reads G) : Core.Check G.1 G.2 e20877 e16117 :=
  baseFull (.check_fvar 1 e16117 ⟨by decide, by decide⟩)

private theorem h43032 (s : Reads G) : Core.Check G.1 G.2 e3733 e0 :=
  baseFull (.check_pi e1 e3638 e20881 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) (h1 s) (.inl rfl) (h41923 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43033 (s : Reads G) : Core.Check G.1 G.2 e21362 e0 :=
  baseFull (.check_pi e16117 e3733 e3733 e9 e0 1 Level.zero (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e20877] rfl e3733 0 (by decide)) (h29867 s) (.inl rfl) (h43032 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43034 (s : Reads G) : Core.Check G.1 G.2 e3735 e0 :=
  baseFull (.check_pi e1 e3734 e21362 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3734 0 (by decide)) (h1 s) (.inl rfl) (h43033 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43078 (s : Reads G) : Core.Check G.1 G.2 e21385 e28 :=
  baseFull (.check_app e1909 e6751 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43079 (s : Reads G) : Core.Check G.1 G.2 e21386 e9 :=
  baseFull (.check_app e21385 e5965 e28 e1 e9 e1 e9 (h43078 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43088 (s : Reads G) : Core.Check G.1 G.2 e433 e21394 :=
  baseFull (.check_const 14 1 0 [(Level.succ Level.zero)] e376 e21394 rfl s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h43100 (s : Reads G) : Core.Check G.1 G.2 e3736 e21398 :=
  baseFull (.check_app e433 e3639 e21394 e5415 e21393 e5415 e21398 (h43088 s) (.inl rfl) (h41924 s) (fun h => (h rfl).elim) (by exact plugCorrect [e3639] rfl e21393 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43105 (s : Reads G) : Core.Check G.1 G.2 e21379 e21400 :=
  baseFull (.check_app e3736 e5965 e21398 e1 e21397 e1 e21400 (h43100 s) (.inl rfl) (h2540 s) (fun h => (h rfl).elim) (by exact plugCorrect [e5965] rfl e21397 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43107 (s : Reads G) : Core.Check G.1 G.2 e3738 e3648 :=
  baseFull (.check_const 185 0 0 [] e3648 e3648 rfl s.c151 (by lv) ⟨by decide, by decide⟩)

private theorem h43108 (s : Reads G) : Core.Check G.1 G.2 e21363 e20876 :=
  baseFull (.check_app e3738 e4964 e3648 e1 e3647 e1 e20876 (h43107 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43109 (s : Reads G) : Core.Check G.1 G.2 e21372 e3646 :=
  baseFull (.check_app e21363 e20877 e20876 e16117 e3646 e16117 e3646 (h43108 s) (.inl rfl) (h42491 s) (fun h => (h rfl).elim) (by exact plugCorrect [e20877] rfl e3646 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43114 (s : Reads G) : Core.Red G.1 G.2 e21401 e20881 :=
  baseFull (.red_beta e1 e3638 e4964 e20881 (by exact plugCorrect [e4964] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43117 (s : Reads G) : Core.DefEq G.1 G.2 e21401 e20881 true :=
  baseFull (.defeq_red e21401 e20881 e20881 true true false (h43114 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e20881 [] (Spine.spine_head e20881 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h43118 (s : Reads G) : Core.DefEq G.1 G.2 e20881 e21401 true :=
  baseFull (.defeq_symm e20881 e21401 true true (h43117 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h43119 (s : Reads G) : Core.DefEq G.1 G.2 e20882 e21402 true :=
  baseFull (.defeq_pi e20878 e20878 e20881 e21401 e20881 e21401 1 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e20888] rfl e20881 0 (by decide)) (by exact plugCorrect [e20888] rfl e21401 0 (by decide)) (fun _ => h43118 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h43120 (s : Reads G) : Core.DefEq G.1 G.2 e3646 e21396 true :=
  baseFull (.defeq_pi e1 e1 e3645 e21395 e20882 e21402 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e3645 0 (by decide)) (by exact plugCorrect [e4964] rfl e21395 0 (by decide)) (fun _ => h43119 s) ⟨by decide,by decide,.inr rfl⟩)

private theorem h43122 (s : Reads G) : Core.Check G.1 G.2 e21380 e21399 :=
  baseFull (.check_app e21379 e21372 e21400 e21396 e21399 e3646 e21399 (h43105 s) (.inl rfl) (h43109 s) (fun _ => h43120 s) (by exact plugCorrect [e21372] rfl e21399 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43125 (s : Reads G) : Core.Red G.1 G.2 e21399 e21360 :=
  baseFull (.red_beta e1 e3638 e5965 e21360 (by exact plugCorrect [e5965] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43128 (s : Reads G) : Core.Check G.1 G.2 e21387 e21403 :=
  baseFull (.check_app e21380 e6751 e21399 e1 e21359 e1 e21403 (h43122 s) (.inr (h43125 s)) (h4636 s) (fun h => (h rfl).elim) (by exact plugCorrect [e6751] rfl e21359 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43129 (s : Reads G) : Core.Check G.1 G.2 e21390 e21386 :=
  baseFull (.check_fvar 4 e21386 ⟨by decide, by decide⟩)

private theorem h43131 (s : Reads G) : Core.Check G.1 G.2 e21391 e1 :=
  baseFull (.check_app e21387 e21390 e21403 e21386 e1 e21386 e1 (h43128 s) (.inl rfl) (h43129 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21390] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43133 (s : Reads G) : Core.Check G.1 G.2 e21389 e21403 :=
  baseFull (.check_lam e21386 e21388 e21391 e1 e1 e9 4 Level.zero (by decide) (by exact plugCorrect [e21390] rfl e21388 0 (by decide)) (h43079 s) (.inl rfl) (h43131 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43140 (s : Reads G) : Core.Check G.1 G.2 e21384 e21360 :=
  baseFull (.check_lam e1 e21383 e21389 e21403 e21359 e0 3 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e6751] rfl e21383 0 (by decide)) (h1 s) (.inl rfl) (h43133 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43147 (s : Reads G) : Core.Check G.1 G.2 e21378 e3733 :=
  baseFull (.check_lam e1 e21377 e21384 e21360 e3638 e0 2 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e5965] rfl e21377 0 (by decide)) (h1 s) (.inl rfl) (h43140 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43149 (s : Reads G) : Core.Check G.1 G.2 e21371 e21362 :=
  baseFull (.check_lam e16117 e21370 e21378 e3733 e3733 e9 1 Level.zero (by decide) (by exact plugCorrect [e20877] rfl e21370 0 (by decide)) (h29867 s) (.inl rfl) (h43147 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43152 (s : Reads G) : Core.Check G.1 G.2 e3748 e3735 :=
  baseFull (.check_lam e1 e3747 e21371 e21362 e3734 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3747 0 (by decide)) (h1 s) (.inl rfl) (h43149 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e3735
def declValue : Expr := e3748
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h43034 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h43152 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 14 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "brecOn")
  | 185 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go") "_f")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 186).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 186)) := by decide

end VLean.TermAdmission.NatSourceNatdivgo

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatSourceNatdiv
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
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e760 : Expr := (Expr.pi e9 e9)
private abbrev e1868 : Expr := (Expr.const 162 [])
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e1910 : Expr := (Expr.app e1909 e7)
private abbrev e1911 : Expr := (Expr.app e1910 e5)
private abbrev e1912 : Expr := (Expr.app e1868 e1911)
private abbrev e1913 : Expr := (Expr.pi e1 e1912)
private abbrev e1914 : Expr := (Expr.pi e1 e1913)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e3660 : Expr := (Expr.app e1868 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e3661 : Expr := (Expr.pi e7 e45)
private abbrev e764 : Expr := (Expr.const 155 [])
private abbrev e765 : Expr := (Expr.app e764 e8)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e3662 : Expr := (Expr.pi e765 e50)
private abbrev e3663 : Expr := (Expr.pi e3662 e50)
private abbrev e3664 : Expr := (Expr.pi e3661 e3663)
private abbrev e3665 : Expr := (Expr.pi e3660 e3664)
private abbrev e3666 : Expr := (Expr.pi e9 e3665)
private abbrev e3667 : Expr := (Expr.pi e256 e3666)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e684 : Expr := (Expr.app e538 e683)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e685 : Expr := (Expr.app e555 e683)
private abbrev e686 : Expr := (Expr.app e684 e685)
private abbrev e2836 : Expr := (Expr.app e1909 e686)
private abbrev e2837 : Expr := (Expr.app e2836 e5)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e3636 : Expr := (Expr.app e3358 e7)
private abbrev e3637 : Expr := (Expr.pi e3636 e1)
private abbrev e3638 : Expr := (Expr.pi e1 e3637)
private abbrev e3733 : Expr := (Expr.pi e1 e3638)
private abbrev e3734 : Expr := (Expr.pi e2837 e3733)
private abbrev e3735 : Expr := (Expr.pi e1 e3734)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e3755 : Expr := (Expr.app e3358 e445)
private abbrev e3756 : Expr := (Expr.pi e1 e3755)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4972 : Expr := (Expr.fvar 1 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e6030 : Expr := (Expr.app e542 e683)
private abbrev e6031 : Expr := (Expr.pi e6030 e1)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e15980 : Expr := (Expr.app e2836 e4972)
private abbrev e16123 : Expr := (Expr.fvar 2 e15980)
private abbrev e21056 : Expr := (Expr.pi e0 e3666)
private abbrev e3698 : Expr := (Expr.const 166 [(Level.succ Level.zero)])
private abbrev e4033 : Expr := (Expr.pi e7 e1)
private abbrev e21057 : Expr := (Expr.pi e765 e1)
private abbrev e21058 : Expr := (Expr.pi e21057 e1)
private abbrev e21059 : Expr := (Expr.pi e4033 e21058)
private abbrev e21060 : Expr := (Expr.pi e3660 e21059)
private abbrev e21061 : Expr := (Expr.pi e9 e21060)
private abbrev e3699 : Expr := (Expr.app e3698 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e21440 : Expr := (Expr.app e1868 e15980)
private abbrev e21441 : Expr := (Expr.pi e15980 e1)
private abbrev e21437 : Expr := (Expr.app e764 e15980)
private abbrev e21442 : Expr := (Expr.pi e21437 e1)
private abbrev e21443 : Expr := (Expr.pi e21442 e1)
private abbrev e21444 : Expr := (Expr.pi e21441 e21443)
private abbrev e21445 : Expr := (Expr.pi e21440 e21444)
private abbrev e21427 : Expr := (Expr.app e3699 e15980)
private abbrev e3761 : Expr := (Expr.const 178 [])
private abbrev e21446 : Expr := (Expr.app e1868 e2837)
private abbrev e21447 : Expr := (Expr.pi e1 e21446)
private abbrev e3762 : Expr := (Expr.app e3761 e686)
private abbrev e21428 : Expr := (Expr.app e3762 e4972)
private abbrev e21429 : Expr := (Expr.app e21427 e21428)
private abbrev e3765 : Expr := (Expr.const 186 [])
private abbrev e21452 : Expr := (Expr.pi e15980 e3733)
private abbrev e21430 : Expr := (Expr.app e3765 e4972)
private abbrev e21448 : Expr := (Expr.app e21430 e16123)
private abbrev e21453 : Expr := (Expr.app e3358 e4967)
private abbrev e21454 : Expr := (Expr.pi e21453 e1)
private abbrev e21455 : Expr := (Expr.pi e1 e21454)
private abbrev e21449 : Expr := (Expr.app e21448 e4967)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e21414 : Expr := (Expr.app e11432 e4967)
private abbrev e21456 : Expr := (Expr.pi e21414 e1)
private abbrev e21450 : Expr := (Expr.app e21449 e4964)
private abbrev e3770 : Expr := (Expr.const 188 [])
private abbrev e21421 : Expr := (Expr.app e3770 e4964)
private abbrev e21451 : Expr := (Expr.app e21450 e21421)
private abbrev e21431 : Expr := (Expr.app e21430 e5)
private abbrev e21432 : Expr := (Expr.app e21431 e4967)
private abbrev e21433 : Expr := (Expr.app e21432 e4964)
private abbrev e21434 : Expr := (Expr.app e21433 e21421)
private abbrev e21435 : Expr := (Expr.lam e15980 e21434)
private abbrev e21436 : Expr := (Expr.app e21429 e21435)
private abbrev e21438 : Expr := (Expr.lam e21437 e686)
private abbrev e21457 : Expr := (Expr.fvar 2 e21437)
private abbrev e21439 : Expr := (Expr.app e21436 e21438)
private abbrev e3760 : Expr := (Expr.app e3699 e2837)
private abbrev e3763 : Expr := (Expr.app e3762 e5)
private abbrev e3764 : Expr := (Expr.app e3760 e3763)
private abbrev e3766 : Expr := (Expr.app e3765 e7)
private abbrev e3767 : Expr := (Expr.app e3766 e5)
private abbrev e21419 : Expr := (Expr.app e3767 e4967)
private abbrev e21420 : Expr := (Expr.app e21419 e4964)
private abbrev e21422 : Expr := (Expr.app e21420 e21421)
private abbrev e21423 : Expr := (Expr.lam e2837 e21422)
private abbrev e21424 : Expr := (Expr.app e3764 e21423)
private abbrev e3775 : Expr := (Expr.app e764 e2837)
private abbrev e3776 : Expr := (Expr.lam e3775 e686)
private abbrev e21425 : Expr := (Expr.app e21424 e3776)
private abbrev e21426 : Expr := (Expr.lam e1 e21425)
private abbrev e38 : Expr := (Expr.app e37 e8)
private abbrev e3768 : Expr := (Expr.app e3767 e38)
private abbrev e3769 : Expr := (Expr.app e3768 e8)
private abbrev e3771 : Expr := (Expr.app e3770 e8)
private abbrev e3772 : Expr := (Expr.app e3769 e3771)
private abbrev e3773 : Expr := (Expr.lam e2837 e3772)
private abbrev e3774 : Expr := (Expr.app e3764 e3773)
private abbrev e3777 : Expr := (Expr.app e3774 e3776)
private abbrev e3778 : Expr := (Expr.lam e1 e3777)
private abbrev e3779 : Expr := (Expr.lam e1 e3778)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c54 : G.1.constType 155 0 e760 0
  c95 : G.1.constType 178 0 e1914 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c152 : G.1.constType 166 1 e3667 0
  c155 : G.1.constType 186 0 e3735 0
  c157 : G.1.constType 188 0 e3756 0
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h59 (s : Reads G) : Core.Check G.1 G.2 e4972 e1 :=
  baseFull (.check_fvar 1 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h2677 (s : Reads G) : Core.Check G.1 G.2 e683 e1 :=
  baseFull (.check_nat 0 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h2682 (s : Reads G) : Core.Check G.1 G.2 e684 e6031 :=
  baseFull (.check_app e538 e683 e5321 e1 e5320 e1 e6031 (h984 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2683 (s : Reads G) : Core.Check G.1 G.2 e685 e6030 :=
  baseFull (.check_app e555 e683 e544 e1 e543 e1 e6030 (h994 s) (.inl rfl) (h2677 s) (fun h => (h rfl).elim) (by exact plugCorrect [e683] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2685 (s : Reads G) : Core.Check G.1 G.2 e686 e1 :=
  baseFull (.check_app e684 e685 e6031 e6030 e1 e6030 e1 (h2682 s) (.inl rfl) (h2683 s) (fun h => (h rfl).elim) (by exact plugCorrect [e685] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4280 (s : Reads G) : Core.Check G.1 G.2 e764 e760 :=
  baseFull (.check_const 155 0 0 [] e760 e760 rfl s.c54 (by lv) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h17193 (s : Reads G) : Core.Check G.1 G.2 e36 e0 :=
  baseFull (.check_pi e1 e1 e1 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) (h1 s) (.inl rfl) (h1 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h29431 (s : Reads G) : Core.Check G.1 G.2 e2836 e28 :=
  baseFull (.check_app e1909 e686 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h29432 (s : Reads G) : Core.Check G.1 G.2 e15980 e9 :=
  baseFull (.check_app e2836 e4972 e28 e1 e9 e1 e9 (h29431 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h41155 (s : Reads G) : Core.Check G.1 G.2 e16123 e15980 :=
  baseFull (.check_fvar 2 e15980 ⟨by decide, by decide⟩)

private theorem h42256 (s : Reads G) : Core.Check G.1 G.2 e3698 e21056 :=
  baseFull (.check_const 166 1 0 [(Level.succ Level.zero)] e3667 e21056 rfl s.c152 (by lv) ⟨by decide, by decide⟩)

private theorem h42266 (s : Reads G) : Core.Check G.1 G.2 e3699 e21061 :=
  baseFull (.check_app e3698 e1 e21056 e0 e3666 e0 e21061 (h42256 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e3666 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43232 (s : Reads G) : Core.Check G.1 G.2 e334 e0 :=
  baseFull (.check_pi e1 e36 e36 e0 e0 0 (Level.succ Level.zero) (Level.succ Level.zero) (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) (h1 s) (.inl rfl) (h17193 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43276 (s : Reads G) : Core.Check G.1 G.2 e21427 e21445 :=
  baseFull (.check_app e3699 e15980 e21061 e9 e21060 e9 e21445 (h42266 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e21060 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43278 (s : Reads G) : Core.Check G.1 G.2 e3761 e1914 :=
  baseFull (.check_const 178 0 0 [] e1914 e1914 rfl s.c95 (by lv) ⟨by decide, by decide⟩)

private theorem h43285 (s : Reads G) : Core.Check G.1 G.2 e3762 e21447 :=
  baseFull (.check_app e3761 e686 e1914 e1 e1913 e1 e21447 (h43278 s) (.inl rfl) (h2685 s) (fun h => (h rfl).elim) (by exact plugCorrect [e686] rfl e1913 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43287 (s : Reads G) : Core.Check G.1 G.2 e21428 e21440 :=
  baseFull (.check_app e3762 e4972 e21447 e1 e21446 e1 e21440 (h43285 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e21446 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43289 (s : Reads G) : Core.Check G.1 G.2 e21429 e21444 :=
  baseFull (.check_app e21427 e21428 e21445 e21440 e21444 e21440 e21444 (h43276 s) (.inl rfl) (h43287 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21428] rfl e21444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43300 (s : Reads G) : Core.Check G.1 G.2 e3765 e3735 :=
  baseFull (.check_const 186 0 0 [] e3735 e3735 rfl s.c155 (by lv) ⟨by decide, by decide⟩)

private theorem h43303 (s : Reads G) : Core.Check G.1 G.2 e21430 e21452 :=
  baseFull (.check_app e3765 e4972 e3735 e1 e3734 e1 e21452 (h43300 s) (.inl rfl) (h59 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4972] rfl e3734 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43305 (s : Reads G) : Core.Check G.1 G.2 e21448 e3733 :=
  baseFull (.check_app e21430 e16123 e21452 e15980 e3733 e15980 e3733 (h43303 s) (.inl rfl) (h41155 s) (fun h => (h rfl).elim) (by exact plugCorrect [e16123] rfl e3733 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43311 (s : Reads G) : Core.Check G.1 G.2 e21449 e21455 :=
  baseFull (.check_app e21448 e4967 e3733 e1 e3638 e1 e21455 (h43305 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e3638 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43314 (s : Reads G) : Core.Check G.1 G.2 e21450 e21456 :=
  baseFull (.check_app e21449 e4964 e21455 e1 e21454 e1 e21456 (h43311 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e21454 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43316 (s : Reads G) : Core.Check G.1 G.2 e3770 e3756 :=
  baseFull (.check_const 188 0 0 [] e3756 e3756 rfl s.c157 (by lv) ⟨by decide, by decide⟩)

private theorem h43317 (s : Reads G) : Core.Check G.1 G.2 e21421 e21414 :=
  baseFull (.check_app e3770 e4964 e3756 e1 e3755 e1 e21414 (h43316 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3755 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43319 (s : Reads G) : Core.Check G.1 G.2 e21451 e1 :=
  baseFull (.check_app e21450 e21421 e21456 e21414 e1 e21414 e1 (h43314 s) (.inl rfl) (h43317 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21421] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43321 (s : Reads G) : Core.Check G.1 G.2 e21435 e21441 :=
  baseFull (.check_lam e15980 e21434 e21451 e1 e1 e9 2 Level.zero (by decide) (by exact plugCorrect [e16123] rfl e21434 0 (by decide)) (h29432 s) (.inl rfl) (h43319 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43323 (s : Reads G) : Core.Check G.1 G.2 e21436 e21443 :=
  baseFull (.check_app e21429 e21435 e21444 e21441 e21443 e21441 e21443 (h43289 s) (.inl rfl) (h43321 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21435] rfl e21443 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43324 (s : Reads G) : Core.Check G.1 G.2 e21437 e9 :=
  baseFull (.check_app e764 e15980 e760 e9 e9 e9 e9 (h4280 s) (.inl rfl) (h29432 s) (fun h => (h rfl).elim) (by exact plugCorrect [e15980] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43327 (s : Reads G) : Core.Check G.1 G.2 e21438 e21442 :=
  baseFull (.check_lam e21437 e686 e686 e1 e1 e9 2 Level.zero (by decide) (by exact plugCorrect [e21457] rfl e686 0 (by decide)) (h43324 s) (.inl rfl) (h2685 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43329 (s : Reads G) : Core.Check G.1 G.2 e21439 e1 :=
  baseFull (.check_app e21436 e21438 e21443 e21442 e1 e21442 e1 (h43323 s) (.inl rfl) (h43327 s) (fun h => (h rfl).elim) (by exact plugCorrect [e21438] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43330 (s : Reads G) : Core.Check G.1 G.2 e21426 e36 :=
  baseFull (.check_lam e1 e21425 e21439 e1 e1 e0 1 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4972] rfl e21425 0 (by decide)) (h1 s) (.inl rfl) (h43329 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43332 (s : Reads G) : Core.Check G.1 G.2 e3779 e334 :=
  baseFull (.check_lam e1 e3778 e21426 e36 e36 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3778 0 (by decide)) (h1 s) (.inl rfl) (h43330 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

def declType : Expr := e334
def declValue : Expr := e3779
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div"),0,declType,.definition declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ (Level.succ Level.zero)
    ⟨_,h43232 s,(.inl rfl)⟩ ?_ (fun _ h => nomatch h)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h43332 s,.inl rfl⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 178 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "decLt")
  | 186 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "div") "go")
  | 188 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_succ_self")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 155 => (ConLeche.Name.str .anonymous "Not")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 166 => (ConLeche.Name.str .anonymous "dite")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .defnDecl cv v _ => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 187).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 187)) := by decide

end VLean.TermAdmission.NatSourceNatdiv

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatle_refl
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e132 : Expr := (Expr.app e30 e5)
private abbrev e133 : Expr := (Expr.app e132 e5)
private abbrev e134 : Expr := (Expr.pi e1 e133)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e4978 : Expr := (Expr.pi e4977 e11)
private abbrev e4979 : Expr := (Expr.pi e0 e4978)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e4980 : Expr := (Expr.pi e20 e29)
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4965 : Expr := (Expr.app e33 e4964)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5095 : Expr := (Expr.app e5094 e4964)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5100 : Expr := (Expr.app e5099 e4964)
private abbrev e5016 : Expr := (Expr.app e30 e4964)
private abbrev e135 : Expr := (Expr.const 66 [])
private abbrev e6782 : Expr := (Expr.app e5016 e4964)
private abbrev e5145 : Expr := (Expr.app e135 e4964)
private abbrev e6783 : Expr := (Expr.app e5095 e4964)
private abbrev e5246 : Expr := (Expr.app e4965 e4964)
private abbrev e6784 : Expr := (Expr.app e5100 e4964)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e3373 : Expr := (Expr.app e2839 e5)
private abbrev e3374 : Expr := (Expr.pi e1 e3373)
private abbrev e3070 : Expr := (Expr.app e135 e5)
private abbrev e3375 : Expr := (Expr.lam e1 e3070)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c12 : G.1.constType 66 0 e134 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  le : NatWitnessLE.Slots G

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h40 (s : Reads G) : Core.Check G.1 G.2 e17 e4979 :=
  baseFull (.check_const 74 1 0 [Level.zero] e13 e4979 rfl s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h51 (s : Reads G) : Core.Check G.1 G.2 e18 e4980 :=
  baseFull (.check_app e17 e1 e4979 e0 e4978 e0 e4980 (h40 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e4978 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h53 (s : Reads G) : Core.Check G.1 G.2 e32 e20 :=
  baseFull (.check_const 75 0 0 [] e20 e20 rfl s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h55 (s : Reads G) : Core.Check G.1 G.2 e33 e29 :=
  baseFull (.check_app e18 e32 e4980 e20 e29 e20 e29 (h51 s) (.inl rfl) (h53 s) (fun h => (h rfl).elim) (by exact plugCorrect [e32] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h58 (s : Reads G) : Core.Check G.1 G.2 e4965 e28 :=
  baseFull (.check_app e33 e4964 e29 e1 e28 e1 e28 (h55 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h369 (s : Reads G) : Core.Red G.1 G.2 e4965 e5095 :=
  baseFull (.red_app e33 e5094 e4964 (h368 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h380 (s : Reads G) : Core.Red G.1 G.2 e5095 e5100 :=
  baseFull (.red_app e5094 e5099 e4964 (h379 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h390 (s : Reads G) : Core.Red G.1 G.2 e5100 e5016 :=
  baseFull (.red_app e5099 e30 e4964 (h389 s) ⟨by decide, by decide⟩)

private theorem h750 (s : Reads G) : Core.Check G.1 G.2 e135 e134 :=
  baseFull (.check_const 66 0 0 [] e134 e134 rfl s.c12 (by lv) ⟨by decide, by decide⟩)

private theorem h4688 (s : Reads G) : Core.Check G.1 G.2 e5145 e6782 :=
  baseFull (.check_app e135 e4964 e134 e1 e133 e1 e6782 (h750 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e133 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h4689 (s : Reads G) : Core.Red G.1 G.2 e5246 e6783 :=
  baseFull (.red_app e4965 e5095 e4964 (h369 s) ⟨by decide, by decide⟩)

private theorem h4690 (s : Reads G) : Core.Red G.1 G.2 e6783 e6784 :=
  baseFull (.red_app e5095 e5100 e4964 (h380 s) ⟨by decide, by decide⟩)

private theorem h4691 (s : Reads G) : Core.Red G.1 G.2 e6784 e6782 :=
  baseFull (.red_app e5100 e5016 e4964 (h390 s) ⟨by decide, by decide⟩)

private theorem h4694 (s : Reads G) : Core.DefEq G.1 G.2 e6784 e6782 true :=
  baseFull (.defeq_red e6784 e6782 e6782 true true false (h4691 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4964,e4964]) s.elim6 s.plain6) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4695 (s : Reads G) : Core.DefEq G.1 G.2 e6783 e6782 true :=
  baseFull (.defeq_red e6783 e6784 e6782 true true true (h4690 s) (fun _ => h4694 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4696 (s : Reads G) : Core.DefEq G.1 G.2 e5246 e6782 true :=
  baseFull (.defeq_red e5246 e6783 e6782 true true true (h4689 s) (fun _ => h4695 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h4697 (s : Reads G) : Core.DefEq G.1 G.2 e6782 e5246 true :=
  baseFull (.defeq_symm e6782 e5246 true true (h4696 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h6810 (s : Reads G) : Core.Check G.1 G.2 e5246 e9 :=
  baseFull (.check_app e4965 e4964 e28 e1 e9 e1 e9 (h58 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36981 (s : Reads G) : Core.Check G.1 G.2 e3374 e9 :=
  baseFull (.check_pi e1 e3373 e5246 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3373 0 (by decide)) (h1 s) (.inl rfl) (h6810 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h36983 (s : Reads G) : Core.Check G.1 G.2 e3375 e134 :=
  baseFull (.check_lam e1 e3070 e5145 e6782 e133 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3070 0 (by decide)) (h1 s) (.inl rfl) (h4688 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h36984 (s : Reads G) : Core.DefEq G.1 G.2 e134 e3374 true :=
  baseFull (.defeq_pi e1 e1 e133 e3373 e6782 e5246 0 true true (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e133 0 (by decide)) (by exact plugCorrect [e4964] rfl e3373 0 (by decide)) (fun _ => h4697 s) ⟨by decide,by decide,.inr rfl⟩)

def declType : Expr := e3374
def declValue : Expr := e3375
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_refl"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h36981 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h36983 s,.inr (relax (h36984 s) rfl rfl)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 74 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LE") "le")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 66 => (ConLeche.Name.str (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le") "refl")
  | 75 => (ConLeche.Name.str .anonymous "instLENat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 190).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 190)) := by decide

end VLean.TermAdmission.NatProofNatle_refl

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatlt_add_one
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
private abbrev e4 : Expr := (Expr.const 71 [(Level.param 0)])
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e6 : Expr := (Expr.app e4 e5)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e12 : Expr := (Expr.pi e6 e11)
private abbrev e13 : Expr := (Expr.pi e2 e12)
private abbrev e19 : Expr := (Expr.const 71 [Level.zero])
private abbrev e1 : Expr := (Expr.const 0 [])
private abbrev e20 : Expr := (Expr.app e19 e1)
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e266 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e267 : Expr := (Expr.app e266 e8)
private abbrev e268 : Expr := (Expr.app e267 e7)
private abbrev e269 : Expr := (Expr.app e268 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e272 : Expr := (Expr.pi e269 e271)
private abbrev e273 : Expr := (Expr.pi e261 e272)
private abbrev e274 : Expr := (Expr.pi e255 e273)
private abbrev e275 : Expr := (Expr.pi e2 e274)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e257 : Expr := (Expr.pi e256 e256)
private abbrev e285 : Expr := (Expr.const 92 [(Level.param 0)])
private abbrev e286 : Expr := (Expr.app e285 e5)
private abbrev e287 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e288 : Expr := (Expr.app e287 e7)
private abbrev e289 : Expr := (Expr.app e288 e7)
private abbrev e290 : Expr := (Expr.app e289 e7)
private abbrev e291 : Expr := (Expr.pi e286 e290)
private abbrev e292 : Expr := (Expr.pi e2 e291)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e307 : Expr := (Expr.pi e7 e306)
private abbrev e308 : Expr := (Expr.pi e286 e307)
private abbrev e309 : Expr := (Expr.pi e2 e308)
private abbrev e325 : Expr := (Expr.const 92 [Level.zero])
private abbrev e326 : Expr := (Expr.app e325 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e359 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e377 : Expr := (Expr.app e359 e90)
private abbrev e378 : Expr := (Expr.app e370 e7)
private abbrev e379 : Expr := (Expr.app e377 e378)
private abbrev e380 : Expr := (Expr.pi e373 e379)
private abbrev e381 : Expr := (Expr.pi e1 e380)
private abbrev e382 : Expr := (Expr.pi e335 e381)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e434 : Expr := (Expr.lam e1 e36)
private abbrev e438 : Expr := (Expr.app e437 e434)
private abbrev e439 : Expr := (Expr.app e438 e5)
private abbrev e440 : Expr := (Expr.pi e439 e36)
private abbrev e441 : Expr := (Expr.pi e1 e440)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e443 : Expr := (Expr.app e345 e339)
private abbrev e444 : Expr := (Expr.pi e1 e443)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e446 : Expr := (Expr.app e123 e445)
private abbrev e447 : Expr := (Expr.pi e1 e446)
private abbrev e448 : Expr := (Expr.pi e1 e447)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e451 : Expr := (Expr.pi e448 e450)
private abbrev e452 : Expr := (Expr.pi e444 e451)
private abbrev e453 : Expr := (Expr.pi e1 e452)
private abbrev e454 : Expr := (Expr.pi e1 e453)
private abbrev e455 : Expr := (Expr.pi e442 e454)
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e17 : Expr := (Expr.const 74 [Level.zero])
private abbrev e18 : Expr := (Expr.app e17 e1)
private abbrev e32 : Expr := (Expr.const 75 [])
private abbrev e33 : Expr := (Expr.app e18 e32)
private abbrev e2839 : Expr := (Expr.app e33 e5)
private abbrev e3373 : Expr := (Expr.app e2839 e5)
private abbrev e3374 : Expr := (Expr.pi e1 e3373)
private abbrev e14 : Expr := (Expr.proj 71 0 e5)
private abbrev e15 : Expr := (Expr.lam e6 e14)
private abbrev e16 : Expr := (Expr.lam e2 e15)
private abbrev e26 : Expr := (Expr.const 72 [Level.zero])
private abbrev e27 : Expr := (Expr.app e26 e1)
private abbrev e30 : Expr := (Expr.const 65 [])
private abbrev e31 : Expr := (Expr.app e27 e30)
private abbrev e276 : Expr := (Expr.proj 97 0 e5)
private abbrev e277 : Expr := (Expr.lam e269 e276)
private abbrev e278 : Expr := (Expr.lam e261 e277)
private abbrev e279 : Expr := (Expr.lam e255 e278)
private abbrev e280 : Expr := (Expr.lam e2 e279)
private abbrev e258 : Expr := (Expr.lam e256 e5)
private abbrev e302 : Expr := (Expr.const 98 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e303 : Expr := (Expr.app e302 e7)
private abbrev e304 : Expr := (Expr.app e303 e7)
private abbrev e305 : Expr := (Expr.app e304 e7)
private abbrev e313 : Expr := (Expr.const 95 [(Level.param 0)])
private abbrev e314 : Expr := (Expr.app e313 e45)
private abbrev e315 : Expr := (Expr.app e314 e8)
private abbrev e316 : Expr := (Expr.app e315 e7)
private abbrev e317 : Expr := (Expr.app e316 e5)
private abbrev e318 : Expr := (Expr.lam e8 e317)
private abbrev e319 : Expr := (Expr.lam e7 e318)
private abbrev e320 : Expr := (Expr.app e305 e319)
private abbrev e321 : Expr := (Expr.lam e286 e320)
private abbrev e322 : Expr := (Expr.lam e2 e321)
private abbrev e310 : Expr := (Expr.proj 92 0 e5)
private abbrev e311 : Expr := (Expr.lam e286 e310)
private abbrev e312 : Expr := (Expr.lam e2 e311)
private abbrev e332 : Expr := (Expr.const 93 [Level.zero])
private abbrev e333 : Expr := (Expr.app e332 e1)
private abbrev e519 : Expr := (Expr.const 50 [])
private abbrev e520 : Expr := (Expr.app e333 e519)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e435 : Expr := (Expr.app e433 e434)
private abbrev e436 : Expr := (Expr.app e435 e5)
private abbrev e514 : Expr := (Expr.const 49 [])
private abbrev e515 : Expr := (Expr.app e436 e514)
private abbrev e516 : Expr := (Expr.app e515 e7)
private abbrev e517 : Expr := (Expr.lam e1 e516)
private abbrev e518 : Expr := (Expr.lam e1 e517)
private abbrev e425 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e426 : Expr := (Expr.app e425 e8)
private abbrev e427 : Expr := (Expr.app e426 e7)
private abbrev e428 : Expr := (Expr.app e427 e5)
private abbrev e429 : Expr := (Expr.proj 7 0 e428)
private abbrev e430 : Expr := (Expr.lam e373 e429)
private abbrev e431 : Expr := (Expr.lam e1 e430)
private abbrev e432 : Expr := (Expr.lam e335 e431)
private abbrev e383 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e384 : Expr := (Expr.app e359 e345)
private abbrev e385 : Expr := (Expr.app e369 e45)
private abbrev e386 : Expr := (Expr.app e385 e5)
private abbrev e387 : Expr := (Expr.app e384 e386)
private abbrev e388 : Expr := (Expr.lam e1 e387)
private abbrev e389 : Expr := (Expr.app e383 e388)
private abbrev e397 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e398 : Expr := (Expr.app e8 e339)
private abbrev e399 : Expr := (Expr.app e397 e398)
private abbrev e353 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e400 : Expr := (Expr.app e399 e353)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e407 : Expr := (Expr.app e50 e40)
private abbrev e408 : Expr := (Expr.app e397 e407)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e409 : Expr := (Expr.app e359 e100)
private abbrev e410 : Expr := (Expr.app e369 e50)
private abbrev e411 : Expr := (Expr.app e410 e7)
private abbrev e412 : Expr := (Expr.app e409 e411)
private abbrev e413 : Expr := (Expr.app e408 e412)
private abbrev e414 : Expr := (Expr.app e8 e40)
private abbrev e415 : Expr := (Expr.app e414 e5)
private abbrev e416 : Expr := (Expr.app e413 e415)
private abbrev e417 : Expr := (Expr.app e416 e5)
private abbrev e418 : Expr := (Expr.lam e387 e417)
private abbrev e419 : Expr := (Expr.lam e1 e418)
private abbrev e420 : Expr := (Expr.app e406 e419)
private abbrev e421 : Expr := (Expr.app e420 e7)
private abbrev e422 : Expr := (Expr.lam e373 e421)
private abbrev e423 : Expr := (Expr.lam e1 e422)
private abbrev e424 : Expr := (Expr.lam e335 e423)
private abbrev e491 : Expr := (Expr.const 12 [(Level.succ Level.zero)])
private abbrev e492 : Expr := (Expr.pi e439 e1)
private abbrev e493 : Expr := (Expr.lam e1 e492)
private abbrev e494 : Expr := (Expr.lam e1 e493)
private abbrev e495 : Expr := (Expr.app e491 e494)
private abbrev e496 : Expr := (Expr.app e495 e5)
private abbrev e497 : Expr := (Expr.app e496 e8)
private abbrev e498 : Expr := (Expr.app e438 e339)
private abbrev e499 : Expr := (Expr.lam e498 e7)
private abbrev e500 : Expr := (Expr.lam e1 e499)
private abbrev e501 : Expr := (Expr.app e497 e500)
private abbrev e502 : Expr := (Expr.app e438 e445)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e505 : Expr := (Expr.app e37 e504)
private abbrev e506 : Expr := (Expr.lam e502 e505)
private abbrev e507 : Expr := (Expr.lam e1 e506)
private abbrev e508 : Expr := (Expr.lam e1 e507)
private abbrev e509 : Expr := (Expr.app e501 e508)
private abbrev e510 : Expr := (Expr.app e509 e7)
private abbrev e511 : Expr := (Expr.lam e1 e510)
private abbrev e512 : Expr := (Expr.lam e439 e511)
private abbrev e513 : Expr := (Expr.lam e1 e512)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e476 : Expr := (Expr.app e218 e5)
private abbrev e477 : Expr := (Expr.lam e1 e476)
private abbrev e478 : Expr := (Expr.app e475 e477)
private abbrev e479 : Expr := (Expr.app e478 e8)
private abbrev e480 : Expr := (Expr.app e7 e45)
private abbrev e481 : Expr := (Expr.app e479 e480)
private abbrev e482 : Expr := (Expr.app e7 e50)
private abbrev e483 : Expr := (Expr.app e482 e5)
private abbrev e484 : Expr := (Expr.lam e1 e483)
private abbrev e485 : Expr := (Expr.app e481 e484)
private abbrev e486 : Expr := (Expr.lam e448 e485)
private abbrev e487 : Expr := (Expr.lam e444 e486)
private abbrev e488 : Expr := (Expr.lam e1 e487)
private abbrev e489 : Expr := (Expr.lam e1 e488)
private abbrev e490 : Expr := (Expr.lam e442 e489)
private abbrev e463 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e464 : Expr := (Expr.app e463 e45)
private abbrev e465 : Expr := (Expr.app e464 e7)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e467 : Expr := (Expr.lam e466 e90)
private abbrev e468 : Expr := (Expr.lam e1 e467)
private abbrev e469 : Expr := (Expr.app e465 e468)
private abbrev e470 : Expr := (Expr.app e469 e8)
private abbrev e471 : Expr := (Expr.lam e458 e470)
private abbrev e472 : Expr := (Expr.lam e456 e471)
private abbrev e473 : Expr := (Expr.lam e1 e472)
private abbrev e474 : Expr := (Expr.lam e335 e473)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e1902 : Expr := (Expr.app e30 e40)
private abbrev e1903 : Expr := (Expr.app e1902 e5)
private abbrev e1904 : Expr := (Expr.lam e1 e1903)
private abbrev e1905 : Expr := (Expr.lam e1 e1904)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e4977 : Expr := (Expr.app e19 e5)
private abbrev e5091 : Expr := (Expr.lam e4977 e14)
private abbrev e5092 : Expr := (Expr.lam e0 e5091)
private abbrev e5093 : Expr := (Expr.app e5092 e1)
private abbrev e5094 : Expr := (Expr.app e5093 e32)
private abbrev e5097 : Expr := (Expr.lam e20 e14)
private abbrev e5098 : Expr := (Expr.app e5097 e32)
private abbrev e5099 : Expr := (Expr.proj 71 0 e32)
private abbrev e5256 : Expr := (Expr.app e5094 e4967)
private abbrev e4968 : Expr := (Expr.app e33 e4967)
private abbrev e5257 : Expr := (Expr.app e5256 e4967)
private abbrev e5249 : Expr := (Expr.app e4968 e4967)
private abbrev e5258 : Expr := (Expr.app e5099 e4967)
private abbrev e5259 : Expr := (Expr.app e5258 e4967)
private abbrev e5243 : Expr := (Expr.app e30 e4967)
private abbrev e5244 : Expr := (Expr.app e5243 e4967)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5282 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e5283 : Expr := (Expr.app e5282 e8)
private abbrev e5284 : Expr := (Expr.app e5283 e7)
private abbrev e5285 : Expr := (Expr.app e5284 e5)
private abbrev e5286 : Expr := (Expr.pi e5285 e271)
private abbrev e5287 : Expr := (Expr.pi e5281 e5286)
private abbrev e5288 : Expr := (Expr.pi e0 e5287)
private abbrev e5289 : Expr := (Expr.pi e0 e5288)
private abbrev e281 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e5290 : Expr := (Expr.app e5282 e1)
private abbrev e5291 : Expr := (Expr.app e5290 e7)
private abbrev e5292 : Expr := (Expr.app e5291 e5)
private abbrev e5293 : Expr := (Expr.pi e1 e270)
private abbrev e5294 : Expr := (Expr.pi e5292 e5293)
private abbrev e5295 : Expr := (Expr.pi e5281 e5294)
private abbrev e5296 : Expr := (Expr.pi e0 e5295)
private abbrev e282 : Expr := (Expr.app e281 e1)
private abbrev e5297 : Expr := (Expr.app e5290 e1)
private abbrev e5298 : Expr := (Expr.app e5297 e5)
private abbrev e5299 : Expr := (Expr.pi e1 e45)
private abbrev e5300 : Expr := (Expr.pi e1 e5299)
private abbrev e5301 : Expr := (Expr.pi e5298 e5300)
private abbrev e5302 : Expr := (Expr.pi e5281 e5301)
private abbrev e283 : Expr := (Expr.app e282 e1)
private abbrev e5303 : Expr := (Expr.sort (Level.succ (Level.succ Level.zero)))
private abbrev e5304 : Expr := (Expr.lam e5303 e5)
private abbrev e5305 : Expr := (Expr.app e5304 e0)
private abbrev e5306 : Expr := (Expr.app e5297 e1)
private abbrev e5307 : Expr := (Expr.pi e5306 e334)
private abbrev e284 : Expr := (Expr.app e283 e1)
private abbrev e5308 : Expr := (Expr.app e325 e5)
private abbrev e5309 : Expr := (Expr.app e5282 e7)
private abbrev e5310 : Expr := (Expr.app e5309 e7)
private abbrev e5311 : Expr := (Expr.app e5310 e7)
private abbrev e5312 : Expr := (Expr.pi e5308 e5311)
private abbrev e5313 : Expr := (Expr.pi e0 e5312)
private abbrev e323 : Expr := (Expr.const 101 [Level.zero])
private abbrev e5314 : Expr := (Expr.pi e326 e5306)
private abbrev e324 : Expr := (Expr.app e323 e1)
private abbrev e521 : Expr := (Expr.const 96 [])
private abbrev e522 : Expr := (Expr.app e324 e521)
private abbrev e523 : Expr := (Expr.app e284 e522)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5317 : Expr := (Expr.pi e5316 e8)
private abbrev e5318 : Expr := (Expr.pi e1 e5317)
private abbrev e5319 : Expr := (Expr.pi e0 e5318)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e5320 : Expr := (Expr.pi e543 e1)
private abbrev e5321 : Expr := (Expr.pi e1 e5320)
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e5322 : Expr := (Expr.app e542 e539)
private abbrev e5323 : Expr := (Expr.pi e5322 e1)
private abbrev e540 : Expr := (Expr.app e538 e539)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e556 : Expr := (Expr.app e555 e539)
private abbrev e557 : Expr := (Expr.app e540 e556)
private abbrev e5332 : Expr := (Expr.lam e5285 e276)
private abbrev e5333 : Expr := (Expr.lam e5281 e5332)
private abbrev e5334 : Expr := (Expr.lam e0 e5333)
private abbrev e5335 : Expr := (Expr.lam e0 e5334)
private abbrev e5336 : Expr := (Expr.app e5335 e1)
private abbrev e5337 : Expr := (Expr.app e5336 e1)
private abbrev e5338 : Expr := (Expr.app e5337 e1)
private abbrev e5339 : Expr := (Expr.app e5338 e522)
private abbrev e5342 : Expr := (Expr.lam e5292 e276)
private abbrev e5343 : Expr := (Expr.lam e5281 e5342)
private abbrev e5344 : Expr := (Expr.lam e0 e5343)
private abbrev e5345 : Expr := (Expr.app e5344 e1)
private abbrev e5346 : Expr := (Expr.lam e5298 e276)
private abbrev e5347 : Expr := (Expr.lam e5281 e5346)
private abbrev e5348 : Expr := (Expr.app e5347 e1)
private abbrev e5349 : Expr := (Expr.lam e5306 e276)
private abbrev e5350 : Expr := (Expr.app e5349 e522)
private abbrev e5351 : Expr := (Expr.proj 97 0 e522)
private abbrev e5354 : Expr := (Expr.const 98 [Level.zero,Level.zero,Level.zero])
private abbrev e5355 : Expr := (Expr.app e5354 e7)
private abbrev e5356 : Expr := (Expr.app e5355 e7)
private abbrev e5357 : Expr := (Expr.app e5356 e7)
private abbrev e5358 : Expr := (Expr.const 95 [Level.zero])
private abbrev e5359 : Expr := (Expr.app e5358 e45)
private abbrev e5360 : Expr := (Expr.app e5359 e8)
private abbrev e5361 : Expr := (Expr.app e5360 e7)
private abbrev e5362 : Expr := (Expr.app e5361 e5)
private abbrev e5363 : Expr := (Expr.lam e8 e5362)
private abbrev e5364 : Expr := (Expr.lam e7 e5363)
private abbrev e5365 : Expr := (Expr.app e5357 e5364)
private abbrev e5366 : Expr := (Expr.lam e5308 e5365)
private abbrev e5367 : Expr := (Expr.lam e0 e5366)
private abbrev e5368 : Expr := (Expr.app e5367 e1)
private abbrev e5369 : Expr := (Expr.app e5368 e521)
private abbrev e5370 : Expr := (Expr.app e5354 e1)
private abbrev e5371 : Expr := (Expr.app e5370 e1)
private abbrev e5372 : Expr := (Expr.app e5371 e1)
private abbrev e5373 : Expr := (Expr.app e5358 e1)
private abbrev e5374 : Expr := (Expr.app e5373 e8)
private abbrev e5375 : Expr := (Expr.app e5374 e7)
private abbrev e5376 : Expr := (Expr.app e5375 e5)
private abbrev e5377 : Expr := (Expr.lam e1 e5376)
private abbrev e5378 : Expr := (Expr.lam e1 e5377)
private abbrev e5379 : Expr := (Expr.app e5372 e5378)
private abbrev e5380 : Expr := (Expr.lam e326 e5379)
private abbrev e5381 : Expr := (Expr.app e5380 e521)
private abbrev e5382 : Expr := (Expr.app e5373 e521)
private abbrev e5383 : Expr := (Expr.app e5382 e7)
private abbrev e5384 : Expr := (Expr.app e5383 e5)
private abbrev e5385 : Expr := (Expr.lam e1 e5384)
private abbrev e5386 : Expr := (Expr.lam e1 e5385)
private abbrev e5387 : Expr := (Expr.app e5372 e5386)
private abbrev e5394 : Expr := (Expr.lam e5308 e310)
private abbrev e5395 : Expr := (Expr.lam e0 e5394)
private abbrev e5396 : Expr := (Expr.app e5395 e1)
private abbrev e5397 : Expr := (Expr.app e5396 e521)
private abbrev e5400 : Expr := (Expr.lam e326 e310)
private abbrev e5401 : Expr := (Expr.app e5400 e521)
private abbrev e5402 : Expr := (Expr.proj 92 0 e521)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e5420 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e5421 : Expr := (Expr.app e5420 e8)
private abbrev e5422 : Expr := (Expr.app e5421 e7)
private abbrev e5423 : Expr := (Expr.app e5422 e5)
private abbrev e5424 : Expr := (Expr.proj 7 0 e5423)
private abbrev e5425 : Expr := (Expr.lam e5419 e5424)
private abbrev e5426 : Expr := (Expr.lam e1 e5425)
private abbrev e5427 : Expr := (Expr.lam e5415 e5426)
private abbrev e5428 : Expr := (Expr.app e5427 e434)
private abbrev e5429 : Expr := (Expr.app e5428 e557)
private abbrev e5412 : Expr := (Expr.app e435 e557)
private abbrev e5430 : Expr := (Expr.app e5429 e514)
private abbrev e5413 : Expr := (Expr.app e5412 e514)
private abbrev e5432 : Expr := (Expr.app e434 e7)
private abbrev e5433 : Expr := (Expr.pi e439 e5432)
private abbrev e5434 : Expr := (Expr.pi e1 e5433)
private abbrev e5435 : Expr := (Expr.app e5420 e434)
private abbrev e5436 : Expr := (Expr.app e5435 e7)
private abbrev e5437 : Expr := (Expr.app e5436 e5)
private abbrev e5438 : Expr := (Expr.proj 7 0 e5437)
private abbrev e5439 : Expr := (Expr.lam e5434 e5438)
private abbrev e5440 : Expr := (Expr.lam e1 e5439)
private abbrev e5441 : Expr := (Expr.app e5440 e557)
private abbrev e5442 : Expr := (Expr.app e5435 e557)
private abbrev e5443 : Expr := (Expr.app e5442 e5)
private abbrev e5444 : Expr := (Expr.proj 7 0 e5443)
private abbrev e5445 : Expr := (Expr.lam e5434 e5444)
private abbrev e5446 : Expr := (Expr.app e5445 e514)
private abbrev e5447 : Expr := (Expr.app e5442 e514)
private abbrev e5448 : Expr := (Expr.proj 7 0 e5447)
private abbrev e5450 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5451 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5452 : Expr := (Expr.app e5451 e345)
private abbrev e5453 : Expr := (Expr.app e437 e45)
private abbrev e5454 : Expr := (Expr.app e5453 e5)
private abbrev e5455 : Expr := (Expr.app e5452 e5454)
private abbrev e5456 : Expr := (Expr.lam e1 e5455)
private abbrev e5457 : Expr := (Expr.app e5450 e5456)
private abbrev e5458 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5459 : Expr := (Expr.app e5458 e398)
private abbrev e5460 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e5461 : Expr := (Expr.app e5459 e5460)
private abbrev e5462 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e5463 : Expr := (Expr.app e340 e5462)
private abbrev e5464 : Expr := (Expr.app e5461 e5463)
private abbrev e5465 : Expr := (Expr.app e5464 e5462)
private abbrev e5466 : Expr := (Expr.app e5457 e5465)
private abbrev e5467 : Expr := (Expr.app e5458 e407)
private abbrev e5468 : Expr := (Expr.app e5451 e100)
private abbrev e5469 : Expr := (Expr.app e437 e50)
private abbrev e5470 : Expr := (Expr.app e5469 e7)
private abbrev e5471 : Expr := (Expr.app e5468 e5470)
private abbrev e5472 : Expr := (Expr.app e5467 e5471)
private abbrev e5473 : Expr := (Expr.app e5472 e415)
private abbrev e5474 : Expr := (Expr.app e5473 e5)
private abbrev e5475 : Expr := (Expr.lam e5455 e5474)
private abbrev e5476 : Expr := (Expr.lam e1 e5475)
private abbrev e5477 : Expr := (Expr.app e5466 e5476)
private abbrev e5478 : Expr := (Expr.app e5477 e7)
private abbrev e5479 : Expr := (Expr.lam e5419 e5478)
private abbrev e5480 : Expr := (Expr.lam e1 e5479)
private abbrev e5481 : Expr := (Expr.lam e5415 e5480)
private abbrev e5482 : Expr := (Expr.app e5481 e434)
private abbrev e5483 : Expr := (Expr.app e5482 e557)
private abbrev e5484 : Expr := (Expr.app e5483 e514)
private abbrev e5485 : Expr := (Expr.app e434 e5)
private abbrev e5486 : Expr := (Expr.app e5451 e5485)
private abbrev e5487 : Expr := (Expr.app e5486 e439)
private abbrev e5488 : Expr := (Expr.lam e1 e5487)
private abbrev e5489 : Expr := (Expr.app e5450 e5488)
private abbrev e5490 : Expr := (Expr.app e434 e339)
private abbrev e5491 : Expr := (Expr.app e5458 e5490)
private abbrev e5492 : Expr := (Expr.app e5491 e5460)
private abbrev e5493 : Expr := (Expr.app e5492 e5463)
private abbrev e5494 : Expr := (Expr.app e5493 e5462)
private abbrev e5495 : Expr := (Expr.app e5489 e5494)
private abbrev e5496 : Expr := (Expr.app e434 e40)
private abbrev e5497 : Expr := (Expr.app e5458 e5496)
private abbrev e5498 : Expr := (Expr.app e5451 e5432)
private abbrev e5499 : Expr := (Expr.app e438 e7)
private abbrev e5500 : Expr := (Expr.app e5498 e5499)
private abbrev e5501 : Expr := (Expr.app e5497 e5500)
private abbrev e5502 : Expr := (Expr.app e5501 e415)
private abbrev e5503 : Expr := (Expr.app e5502 e5)
private abbrev e5504 : Expr := (Expr.lam e5487 e5503)
private abbrev e5505 : Expr := (Expr.lam e1 e5504)
private abbrev e5506 : Expr := (Expr.app e5495 e5505)
private abbrev e5507 : Expr := (Expr.app e5506 e7)
private abbrev e5508 : Expr := (Expr.lam e5434 e5507)
private abbrev e5509 : Expr := (Expr.lam e1 e5508)
private abbrev e5510 : Expr := (Expr.app e5509 e557)
private abbrev e5511 : Expr := (Expr.app e5506 e557)
private abbrev e5512 : Expr := (Expr.lam e5434 e5511)
private abbrev e5513 : Expr := (Expr.app e5512 e514)
private abbrev e5514 : Expr := (Expr.app e514 e339)
private abbrev e5515 : Expr := (Expr.app e5514 e5462)
private abbrev e5516 : Expr := (Expr.app e5492 e5515)
private abbrev e5517 : Expr := (Expr.app e5516 e5462)
private abbrev e5518 : Expr := (Expr.app e5489 e5517)
private abbrev e5519 : Expr := (Expr.app e514 e40)
private abbrev e5520 : Expr := (Expr.app e5519 e5)
private abbrev e5521 : Expr := (Expr.app e5501 e5520)
private abbrev e5522 : Expr := (Expr.app e5521 e5)
private abbrev e5523 : Expr := (Expr.lam e5487 e5522)
private abbrev e5524 : Expr := (Expr.lam e1 e5523)
private abbrev e5525 : Expr := (Expr.app e5518 e5524)
private abbrev e5526 : Expr := (Expr.app e5525 e557)
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5531 : Expr := (Expr.app e5530 e539)
private abbrev e5532 : Expr := (Expr.app e5531 e556)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e5535 : Expr := (Expr.app e5534 e539)
private abbrev e5536 : Expr := (Expr.lam e5322 e533)
private abbrev e5537 : Expr := (Expr.app e5536 e556)
private abbrev e5538 : Expr := (Expr.proj 28 0 e556)
private abbrev e5539 : Expr := (Expr.app e554 e539)
private abbrev e5540 : Expr := (Expr.app e551 e539)
private abbrev e5541 : Expr := (Expr.app e5540 e539)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e5542 : Expr := (Expr.app e37 e683)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e5560 : Expr := (Expr.app e5559 e5488)
private abbrev e5561 : Expr := (Expr.app e5560 e5517)
private abbrev e5562 : Expr := (Expr.app e5561 e5524)
private abbrev e5563 : Expr := (Expr.app e5562 e683)
private abbrev e5564 : Expr := (Expr.app e5488 e339)
private abbrev e5565 : Expr := (Expr.app e5488 e5)
private abbrev e5566 : Expr := (Expr.app e5488 e40)
private abbrev e5567 : Expr := (Expr.pi e5565 e5566)
private abbrev e5568 : Expr := (Expr.pi e1 e5567)
private abbrev e5569 : Expr := (Expr.app e5489 e8)
private abbrev e5570 : Expr := (Expr.app e5569 e7)
private abbrev e5571 : Expr := (Expr.app e5570 e5)
private abbrev e5572 : Expr := (Expr.app e771 e5571)
private abbrev e5573 : Expr := (Expr.lam e1 e5572)
private abbrev e5574 : Expr := (Expr.lam e5568 e5573)
private abbrev e5575 : Expr := (Expr.lam e5564 e5574)
private abbrev e5576 : Expr := (Expr.app e5575 e5517)
private abbrev e5577 : Expr := (Expr.app e5518 e7)
private abbrev e5578 : Expr := (Expr.app e5577 e5)
private abbrev e5579 : Expr := (Expr.app e771 e5578)
private abbrev e5580 : Expr := (Expr.lam e1 e5579)
private abbrev e5581 : Expr := (Expr.lam e5568 e5580)
private abbrev e5582 : Expr := (Expr.app e5581 e5524)
private abbrev e5583 : Expr := (Expr.app e5524 e5)
private abbrev e5584 : Expr := (Expr.app e5525 e5)
private abbrev e5585 : Expr := (Expr.app e5583 e5584)
private abbrev e5586 : Expr := (Expr.lam e1 e5585)
private abbrev e5587 : Expr := (Expr.app e5586 e683)
private abbrev e5588 : Expr := (Expr.app e5524 e683)
private abbrev e5589 : Expr := (Expr.app e5525 e683)
private abbrev e5590 : Expr := (Expr.app e5588 e5589)
private abbrev e5591 : Expr := (Expr.app e434 e683)
private abbrev e5592 : Expr := (Expr.app e5451 e5591)
private abbrev e5593 : Expr := (Expr.app e438 e683)
private abbrev e5594 : Expr := (Expr.app e5592 e5593)
private abbrev e5595 : Expr := (Expr.app e434 e5542)
private abbrev e5596 : Expr := (Expr.app e5458 e5595)
private abbrev e5597 : Expr := (Expr.app e5596 e5594)
private abbrev e5598 : Expr := (Expr.app e514 e5542)
private abbrev e5599 : Expr := (Expr.app e5598 e5)
private abbrev e5600 : Expr := (Expr.app e5597 e5599)
private abbrev e5601 : Expr := (Expr.app e5600 e5)
private abbrev e5602 : Expr := (Expr.lam e5594 e5601)
private abbrev e5603 : Expr := (Expr.app e5602 e5589)
private abbrev e5604 : Expr := (Expr.app e5598 e5589)
private abbrev e5605 : Expr := (Expr.app e5597 e5604)
private abbrev e5606 : Expr := (Expr.app e5605 e5589)
private abbrev e5608 : Expr := (Expr.app e513 e5542)
private abbrev e5609 : Expr := (Expr.app e5608 e5589)
private abbrev e5611 : Expr := (Expr.app e438 e5542)
private abbrev e5612 : Expr := (Expr.app e496 e5542)
private abbrev e5613 : Expr := (Expr.app e5612 e500)
private abbrev e5614 : Expr := (Expr.app e5613 e508)
private abbrev e5615 : Expr := (Expr.app e5614 e7)
private abbrev e5616 : Expr := (Expr.lam e1 e5615)
private abbrev e5617 : Expr := (Expr.lam e5611 e5616)
private abbrev e5618 : Expr := (Expr.app e5617 e5589)
private abbrev e5619 : Expr := (Expr.app e5614 e5589)
private abbrev e5620 : Expr := (Expr.lam e1 e5619)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5628 : Expr := (Expr.app e1971 e477)
private abbrev e5629 : Expr := (Expr.app e5628 e8)
private abbrev e5630 : Expr := (Expr.app e5629 e480)
private abbrev e5631 : Expr := (Expr.app e5630 e484)
private abbrev e5632 : Expr := (Expr.lam e448 e5631)
private abbrev e5633 : Expr := (Expr.lam e444 e5632)
private abbrev e5634 : Expr := (Expr.lam e1 e5633)
private abbrev e5635 : Expr := (Expr.lam e1 e5634)
private abbrev e5636 : Expr := (Expr.lam e5627 e5635)
private abbrev e5637 : Expr := (Expr.app e5636 e494)
private abbrev e5643 : Expr := (Expr.app e494 e5)
private abbrev e5644 : Expr := (Expr.app e5643 e339)
private abbrev e5645 : Expr := (Expr.pi e1 e5644)
private abbrev e5646 : Expr := (Expr.app e494 e7)
private abbrev e5647 : Expr := (Expr.app e5646 e445)
private abbrev e5648 : Expr := (Expr.pi e1 e5647)
private abbrev e5649 : Expr := (Expr.pi e1 e5648)
private abbrev e5650 : Expr := (Expr.app e494 e50)
private abbrev e5651 : Expr := (Expr.app e5650 e5)
private abbrev e5652 : Expr := (Expr.lam e1 e5651)
private abbrev e5653 : Expr := (Expr.app e1971 e5652)
private abbrev e5654 : Expr := (Expr.app e5653 e8)
private abbrev e5655 : Expr := (Expr.app e5654 e480)
private abbrev e5656 : Expr := (Expr.app e5655 e484)
private abbrev e5657 : Expr := (Expr.lam e5649 e5656)
private abbrev e5658 : Expr := (Expr.lam e5645 e5657)
private abbrev e5659 : Expr := (Expr.lam e1 e5658)
private abbrev e5660 : Expr := (Expr.lam e1 e5659)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e5780 : Expr := (Expr.app e5779 e5488)
private abbrev e5781 : Expr := (Expr.app e5780 e5517)
private abbrev e5782 : Expr := (Expr.app e5781 e5524)
private abbrev e5783 : Expr := (Expr.lam e5568 e7)
private abbrev e5784 : Expr := (Expr.lam e5564 e5783)
private abbrev e5785 : Expr := (Expr.app e5784 e5517)
private abbrev e5786 : Expr := (Expr.lam e5568 e5517)
private abbrev e5787 : Expr := (Expr.app e5786 e5524)
private abbrev e5773 : Expr := (Expr.proj 7 0 e5589)
private abbrev e5789 : Expr := (Expr.app e513 e339)
private abbrev e5790 : Expr := (Expr.app e5789 e5462)
private abbrev e5792 : Expr := (Expr.app e496 e339)
private abbrev e5793 : Expr := (Expr.app e5792 e500)
private abbrev e5794 : Expr := (Expr.app e5793 e508)
private abbrev e5795 : Expr := (Expr.app e5794 e7)
private abbrev e5796 : Expr := (Expr.lam e1 e5795)
private abbrev e5797 : Expr := (Expr.lam e498 e5796)
private abbrev e5798 : Expr := (Expr.app e5797 e5462)
private abbrev e5799 : Expr := (Expr.app e5794 e5462)
private abbrev e5800 : Expr := (Expr.lam e1 e5799)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e11471 : Expr := (Expr.app e1905 e4964)
private abbrev e5276 : Expr := (Expr.app e5243 e5)
private abbrev e11473 : Expr := (Expr.lam e1 e5276)
private abbrev e18582 : Expr := (Expr.app e523 e4964)
private abbrev e18583 : Expr := (Expr.app e18582 e557)
private abbrev e18629 : Expr := (Expr.app e5339 e4964)
private abbrev e18630 : Expr := (Expr.app e18629 e557)
private abbrev e18631 : Expr := (Expr.app e5351 e4964)
private abbrev e18632 : Expr := (Expr.app e18631 e557)
private abbrev e18633 : Expr := (Expr.app e5386 e4964)
private abbrev e18634 : Expr := (Expr.app e5382 e4964)
private abbrev e18635 : Expr := (Expr.app e18634 e5)
private abbrev e18636 : Expr := (Expr.lam e1 e18635)
private abbrev e18637 : Expr := (Expr.app e18636 e557)
private abbrev e18638 : Expr := (Expr.app e18634 e557)
private abbrev e18639 : Expr := (Expr.app e5397 e4964)
private abbrev e18640 : Expr := (Expr.app e18639 e557)
private abbrev e18641 : Expr := (Expr.app e5402 e4964)
private abbrev e18642 : Expr := (Expr.app e18641 e557)
private abbrev e18643 : Expr := (Expr.app e519 e4964)
private abbrev e18644 : Expr := (Expr.app e18643 e557)
private abbrev e18647 : Expr := (Expr.app e515 e4964)
private abbrev e18648 : Expr := (Expr.lam e1 e18647)
private abbrev e18645 : Expr := (Expr.app e518 e4964)
private abbrev e18649 : Expr := (Expr.app e18648 e557)
private abbrev e18646 : Expr := (Expr.app e18645 e557)
private abbrev e18650 : Expr := (Expr.app e5413 e4964)
private abbrev e18651 : Expr := (Expr.app e5430 e4964)
private abbrev e18652 : Expr := (Expr.app e5448 e4964)
private abbrev e18653 : Expr := (Expr.app e5604 e4964)
private abbrev e18654 : Expr := (Expr.app e5609 e4964)
private abbrev e18655 : Expr := (Expr.app e5620 e4964)
private abbrev e18656 : Expr := (Expr.app e495 e4964)
private abbrev e18657 : Expr := (Expr.app e18656 e5542)
private abbrev e18658 : Expr := (Expr.app e18657 e500)
private abbrev e18659 : Expr := (Expr.app e18658 e508)
private abbrev e18660 : Expr := (Expr.app e18659 e5589)
private abbrev e18661 : Expr := (Expr.app e5637 e4964)
private abbrev e18662 : Expr := (Expr.app e18661 e5542)
private abbrev e18663 : Expr := (Expr.app e18662 e500)
private abbrev e18664 : Expr := (Expr.app e18663 e508)
private abbrev e18665 : Expr := (Expr.app e18664 e5589)
private abbrev e18666 : Expr := (Expr.app e5660 e4964)
private abbrev e18667 : Expr := (Expr.app e494 e4964)
private abbrev e18668 : Expr := (Expr.app e18667 e5)
private abbrev e18669 : Expr := (Expr.lam e1 e18668)
private abbrev e18670 : Expr := (Expr.app e1971 e18669)
private abbrev e18671 : Expr := (Expr.app e18670 e8)
private abbrev e18672 : Expr := (Expr.app e7 e4964)
private abbrev e18673 : Expr := (Expr.app e18671 e18672)
private abbrev e18674 : Expr := (Expr.app e18672 e5)
private abbrev e18675 : Expr := (Expr.lam e1 e18674)
private abbrev e18676 : Expr := (Expr.app e18673 e18675)
private abbrev e18677 : Expr := (Expr.lam e5649 e18676)
private abbrev e18678 : Expr := (Expr.lam e5645 e18677)
private abbrev e18679 : Expr := (Expr.lam e1 e18678)
private abbrev e18680 : Expr := (Expr.app e18679 e5542)
private abbrev e18681 : Expr := (Expr.app e18670 e5542)
private abbrev e18682 : Expr := (Expr.app e18681 e18672)
private abbrev e18683 : Expr := (Expr.app e18682 e18675)
private abbrev e18684 : Expr := (Expr.lam e5649 e18683)
private abbrev e18685 : Expr := (Expr.lam e5645 e18684)
private abbrev e18686 : Expr := (Expr.app e18685 e500)
private abbrev e18687 : Expr := (Expr.app e500 e4964)
private abbrev e18688 : Expr := (Expr.app e18681 e18687)
private abbrev e18689 : Expr := (Expr.app e18688 e18675)
private abbrev e18690 : Expr := (Expr.lam e5649 e18689)
private abbrev e18691 : Expr := (Expr.app e18690 e508)
private abbrev e18692 : Expr := (Expr.app e508 e4964)
private abbrev e18693 : Expr := (Expr.app e18692 e5)
private abbrev e18694 : Expr := (Expr.lam e1 e18693)
private abbrev e18695 : Expr := (Expr.app e18688 e18694)
private abbrev e18696 : Expr := (Expr.app e18695 e5589)
private abbrev e18697 : Expr := (Expr.app e5698 e18669)
private abbrev e18698 : Expr := (Expr.app e18697 e5542)
private abbrev e18699 : Expr := (Expr.app e18698 e18687)
private abbrev e18700 : Expr := (Expr.app e18699 e18694)
private abbrev e18701 : Expr := (Expr.app e18700 e5589)
private abbrev e18702 : Expr := (Expr.app e18669 e339)
private abbrev e18703 : Expr := (Expr.app e18669 e445)
private abbrev e18704 : Expr := (Expr.pi e1 e18703)
private abbrev e18705 : Expr := (Expr.app e5450 e18669)
private abbrev e18706 : Expr := (Expr.app e18705 e7)
private abbrev e18707 : Expr := (Expr.app e18669 e5)
private abbrev e18708 : Expr := (Expr.lam e18707 e90)
private abbrev e18709 : Expr := (Expr.lam e1 e18708)
private abbrev e18710 : Expr := (Expr.app e18706 e18709)
private abbrev e18711 : Expr := (Expr.app e18710 e8)
private abbrev e18712 : Expr := (Expr.lam e18704 e18711)
private abbrev e18713 : Expr := (Expr.lam e18702 e18712)
private abbrev e18714 : Expr := (Expr.lam e1 e18713)
private abbrev e18715 : Expr := (Expr.app e18714 e5542)
private abbrev e18716 : Expr := (Expr.app e18710 e5542)
private abbrev e18717 : Expr := (Expr.lam e18704 e18716)
private abbrev e18718 : Expr := (Expr.lam e18702 e18717)
private abbrev e18719 : Expr := (Expr.app e18718 e18687)
private abbrev e18720 : Expr := (Expr.app e18705 e18687)
private abbrev e18721 : Expr := (Expr.app e18720 e18709)
private abbrev e18722 : Expr := (Expr.app e18721 e5542)
private abbrev e18723 : Expr := (Expr.lam e18704 e18722)
private abbrev e18724 : Expr := (Expr.app e18723 e18694)
private abbrev e18725 : Expr := (Expr.app e18694 e7)
private abbrev e18726 : Expr := (Expr.lam e18707 e18725)
private abbrev e18727 : Expr := (Expr.lam e1 e18726)
private abbrev e18728 : Expr := (Expr.app e18720 e18727)
private abbrev e18729 : Expr := (Expr.app e18728 e5542)
private abbrev e18730 : Expr := (Expr.app e5559 e18669)
private abbrev e18731 : Expr := (Expr.app e18730 e18687)
private abbrev e18732 : Expr := (Expr.app e18731 e18727)
private abbrev e18733 : Expr := (Expr.app e18732 e683)
private abbrev e18734 : Expr := (Expr.app e18669 e40)
private abbrev e18735 : Expr := (Expr.pi e18707 e18734)
private abbrev e18736 : Expr := (Expr.pi e1 e18735)
private abbrev e18737 : Expr := (Expr.app e18705 e8)
private abbrev e18738 : Expr := (Expr.app e18737 e7)
private abbrev e18739 : Expr := (Expr.app e18738 e5)
private abbrev e18740 : Expr := (Expr.app e771 e18739)
private abbrev e18741 : Expr := (Expr.lam e1 e18740)
private abbrev e18742 : Expr := (Expr.lam e18736 e18741)
private abbrev e18743 : Expr := (Expr.lam e18702 e18742)
private abbrev e18744 : Expr := (Expr.app e18743 e18687)
private abbrev e18745 : Expr := (Expr.app e18720 e7)
private abbrev e18746 : Expr := (Expr.app e18745 e5)
private abbrev e18747 : Expr := (Expr.app e771 e18746)
private abbrev e18748 : Expr := (Expr.lam e1 e18747)
private abbrev e18749 : Expr := (Expr.lam e18736 e18748)
private abbrev e18750 : Expr := (Expr.app e18749 e18727)
private abbrev e18751 : Expr := (Expr.app e18727 e5)
private abbrev e18752 : Expr := (Expr.app e18728 e5)
private abbrev e18753 : Expr := (Expr.app e18751 e18752)
private abbrev e18754 : Expr := (Expr.lam e1 e18753)
private abbrev e18755 : Expr := (Expr.app e18754 e683)
private abbrev e18756 : Expr := (Expr.app e18727 e683)
private abbrev e18757 : Expr := (Expr.app e18728 e683)
private abbrev e18758 : Expr := (Expr.app e18756 e18757)
private abbrev e18759 : Expr := (Expr.app e18669 e683)
private abbrev e18760 : Expr := (Expr.app e18694 e683)
private abbrev e18761 : Expr := (Expr.lam e18759 e18760)
private abbrev e18762 : Expr := (Expr.app e18761 e18757)
private abbrev e18763 : Expr := (Expr.app e18692 e683)
private abbrev e9129 : Expr := (Expr.app e503 e4964)
private abbrev e18764 : Expr := (Expr.app e37 e9129)
private abbrev e18765 : Expr := (Expr.lam e502 e18764)
private abbrev e18766 : Expr := (Expr.lam e1 e18765)
private abbrev e18767 : Expr := (Expr.app e18766 e683)
private abbrev e18768 : Expr := (Expr.lam e5611 e18764)
private abbrev e18769 : Expr := (Expr.app e18768 e5589)
private abbrev e18770 : Expr := (Expr.app e5773 e4964)
private abbrev e18771 : Expr := (Expr.app e37 e18770)
private abbrev e18772 : Expr := (Expr.app e5515 e4964)
private abbrev e18773 : Expr := (Expr.app e5790 e4964)
private abbrev e18774 : Expr := (Expr.app e5800 e4964)
private abbrev e18775 : Expr := (Expr.app e18656 e339)
private abbrev e18776 : Expr := (Expr.app e18775 e500)
private abbrev e18777 : Expr := (Expr.app e18776 e508)
private abbrev e18778 : Expr := (Expr.app e18777 e5462)
private abbrev e18779 : Expr := (Expr.app e18661 e339)
private abbrev e18780 : Expr := (Expr.app e18779 e500)
private abbrev e18781 : Expr := (Expr.app e18780 e508)
private abbrev e18782 : Expr := (Expr.app e18781 e5462)
private abbrev e18783 : Expr := (Expr.app e18679 e339)
private abbrev e18784 : Expr := (Expr.app e18670 e339)
private abbrev e18785 : Expr := (Expr.app e18784 e18672)
private abbrev e18786 : Expr := (Expr.app e18785 e18675)
private abbrev e18787 : Expr := (Expr.lam e5649 e18786)
private abbrev e18788 : Expr := (Expr.lam e5645 e18787)
private abbrev e18789 : Expr := (Expr.app e18788 e500)
private abbrev e18790 : Expr := (Expr.app e18784 e18687)
private abbrev e18791 : Expr := (Expr.app e18790 e18675)
private abbrev e18792 : Expr := (Expr.lam e5649 e18791)
private abbrev e18793 : Expr := (Expr.app e18792 e508)
private abbrev e18794 : Expr := (Expr.app e18790 e18694)
private abbrev e18795 : Expr := (Expr.app e18794 e5462)
private abbrev e18796 : Expr := (Expr.app e18697 e339)
private abbrev e18797 : Expr := (Expr.app e18796 e18687)
private abbrev e18798 : Expr := (Expr.app e18797 e18694)
private abbrev e18799 : Expr := (Expr.app e18798 e5462)
private abbrev e18800 : Expr := (Expr.app e18714 e339)
private abbrev e18801 : Expr := (Expr.app e18710 e339)
private abbrev e18802 : Expr := (Expr.lam e18704 e18801)
private abbrev e18803 : Expr := (Expr.lam e18702 e18802)
private abbrev e18804 : Expr := (Expr.app e18803 e18687)
private abbrev e18805 : Expr := (Expr.app e18721 e339)
private abbrev e18806 : Expr := (Expr.lam e18704 e18805)
private abbrev e18807 : Expr := (Expr.app e18806 e18694)
private abbrev e18808 : Expr := (Expr.app e18728 e339)
private abbrev e18809 : Expr := (Expr.app e5779 e18669)
private abbrev e18810 : Expr := (Expr.app e18809 e18687)
private abbrev e18811 : Expr := (Expr.app e18810 e18727)
private abbrev e18812 : Expr := (Expr.lam e18736 e7)
private abbrev e18813 : Expr := (Expr.lam e18702 e18812)
private abbrev e18814 : Expr := (Expr.app e18813 e18687)
private abbrev e18815 : Expr := (Expr.lam e18736 e18687)
private abbrev e18816 : Expr := (Expr.app e18815 e18727)
private abbrev e18817 : Expr := (Expr.lam e498 e4964)
private abbrev e18818 : Expr := (Expr.app e18817 e5462)
private abbrev e3421 : Expr := (Expr.const 190 [])
private abbrev e21404 : Expr := (Expr.app e11432 e18583)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e3749 : Expr := (Expr.app e523 e5)
private abbrev e3750 : Expr := (Expr.app e3749 e557)
private abbrev e3751 : Expr := (Expr.app e3358 e3750)
private abbrev e3752 : Expr := (Expr.pi e1 e3751)
private abbrev e21405 : Expr := (Expr.app e3421 e4967)
private abbrev e3021 : Expr := (Expr.app e33 e445)
private abbrev e21406 : Expr := (Expr.app e3021 e445)
private abbrev e21407 : Expr := (Expr.pi e1 e21406)
private abbrev e3753 : Expr := (Expr.app e3421 e445)
private abbrev e3754 : Expr := (Expr.lam e1 e3753)
private abbrev e21408 : Expr := (Expr.app e11460 e18583)
private abbrev e21409 : Expr := (Expr.app e11465 e18583)
private abbrev e21410 : Expr := (Expr.app e11469 e18583)
private abbrev e21411 : Expr := (Expr.app e11471 e18583)
private abbrev e21412 : Expr := (Expr.app e11473 e18583)
private abbrev e21413 : Expr := (Expr.app e5243 e18583)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c2 : G.1.constType 74 1 e13 0
  c4 : G.1.constType 75 0 e20 0
  c7 : G.1.constType 2 0 e36 0
  c16 : G.1.constType 100 3 e275 0
  c17 : G.1.constType 81 1 e257 0
  c19 : G.1.constType 101 1 e292 0
  c22 : G.1.constType 95 1 e309 0
  c23 : G.1.constType 96 0 e326 0
  c25 : G.1.constType 50 0 e334 0
  c26 : G.1.constType 14 1 e376 0
  c32 : G.1.constType 13 1 e382 0
  c35 : G.1.constType 49 0 e441 0
  c36 : G.1.constType 12 1 e455 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c100 : G.1.constType 70 0 e29 0
  c141 : G.1.constType 190 0 e3374 0
  v2 : G.1.constValue 74 e16 0
  v4 : G.1.constValue 75 e31 0
  v16 : G.1.constValue 100 e280 0
  v17 : G.1.constValue 81 e258 0
  v19 : G.1.constValue 101 e322 0
  v22 : G.1.constValue 95 e312 0
  v23 : G.1.constValue 96 e520 0
  v25 : G.1.constValue 50 e518 0
  v26 : G.1.constValue 14 e432 0
  v32 : G.1.constValue 13 e424 0
  v35 : G.1.constValue 49 e513 0
  v36 : G.1.constValue 12 e490 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  v100 : G.1.constValue 70 e1905 0
  plain2 : G.1.natOpClass 74 = 0
  elim2 : G.1.eliminator 74 = false
  plain4 : G.1.natOpClass 75 = 0
  elim4 : G.1.eliminator 75 = false
  plain6 : G.1.natOpClass 65 = 0
  elim6 : G.1.eliminator 65 = false
  plain16 : G.1.natOpClass 100 = 0
  elim16 : G.1.eliminator 100 = false
  plain17 : G.1.natOpClass 81 = 0
  elim17 : G.1.eliminator 81 = false
  plain19 : G.1.natOpClass 101 = 0
  elim19 : G.1.eliminator 101 = false
  plain22 : G.1.natOpClass 95 = 0
  elim22 : G.1.eliminator 95 = false
  plain23 : G.1.natOpClass 96 = 0
  elim23 : G.1.eliminator 96 = false
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain35 : G.1.natOpClass 49 = 0
  elim35 : G.1.eliminator 49 = false
  plain36 : G.1.natOpClass 12 = 0
  elim36 : G.1.eliminator 12 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  le : NatWitnessLE.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  nat : Core.NatSlots G.1
  natAddr : G.1.natAddress 0 = true
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class6 : G.1.natOpClass 65 = 0
  class7 : G.1.natOpClass 2 = 15
  class25 : G.1.natOpClass 50 = 1

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h366 (s : Reads G) : Core.Red G.1 G.2 e17 e5092 :=
  baseFull (.red_delta 74 1 0 [Level.zero] e16 e13 e5092 rfl s.plain2 s.elim2 s.v2 s.c2 (by lv) ⟨by decide, by decide⟩)

private theorem h367 (s : Reads G) : Core.Red G.1 G.2 e18 e5093 :=
  baseFull (.red_app e17 e5092 e1 (h366 s) ⟨by decide, by decide⟩)

private theorem h368 (s : Reads G) : Core.Red G.1 G.2 e33 e5094 :=
  baseFull (.red_app e18 e5093 e32 (h367 s) ⟨by decide, by decide⟩)

private theorem h373 (s : Reads G) : Core.Red G.1 G.2 e5093 e5097 :=
  baseFull (.red_beta e0 e5091 e1 e5097 (by exact plugCorrect [e1] rfl e5091 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h374 (s : Reads G) : Core.Red G.1 G.2 e5094 e5098 :=
  baseFull (.red_app e5093 e5097 e32 (h373 s) ⟨by decide, by decide⟩)

private theorem h378 (s : Reads G) : Core.Red G.1 G.2 e5098 e5099 :=
  baseFull (.red_beta e20 e14 e32 e5099 (by exact plugCorrect [e32] rfl e14 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h379 (s : Reads G) : Core.Red G.1 G.2 e5094 e5099 :=
  baseFull (.red_trans e5094 e5098 e5099 (h374 s) (h378 s) ⟨by decide, by decide⟩)

private theorem h383 (s : Reads G) : Core.Red G.1 G.2 e32 e31 :=
  baseFull (.red_delta 75 0 0 [] e31 e20 e31 rfl s.plain4 s.elim4 s.v4 s.c4 (by lv) ⟨by decide, by decide⟩)

private theorem h389 (s : Reads G) : Core.Red G.1 G.2 e5099 e30 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 71 0 e32 e31 e30 (.inr (h383 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨72,1,1,0,0,[Level.zero],[e1,e30],s.le.fields,by decide,s.le.parent,IotaWitness.spine 72 [Level.zero] [e1,e30],getOfLookup rfl,⟨rfl,⟨0,s.le.data⟩,rfl,s.le.universes.symm⟩⟩

private theorem h785 (s : Reads G) : Core.Red G.1 G.2 e4968 e5256 :=
  baseFull (.red_app e33 e5094 e4967 (h368 s) ⟨by decide, by decide⟩)

private theorem h786 (s : Reads G) : Core.Red G.1 G.2 e5249 e5257 :=
  baseFull (.red_app e4968 e5256 e4967 (h785 s) ⟨by decide, by decide⟩)

private theorem h787 (s : Reads G) : Core.Red G.1 G.2 e5256 e5258 :=
  baseFull (.red_app e5094 e5099 e4967 (h379 s) ⟨by decide, by decide⟩)

private theorem h788 (s : Reads G) : Core.Red G.1 G.2 e5257 e5259 :=
  baseFull (.red_app e5256 e5258 e4967 (h787 s) ⟨by decide, by decide⟩)

private theorem h789 (s : Reads G) : Core.Red G.1 G.2 e5258 e5243 :=
  baseFull (.red_app e5099 e30 e4967 (h389 s) ⟨by decide, by decide⟩)

private theorem h790 (s : Reads G) : Core.Red G.1 G.2 e5259 e5244 :=
  baseFull (.red_app e5258 e5243 e4967 (h789 s) ⟨by decide, by decide⟩)

private theorem h891 (s : Reads G) : Core.Check G.1 G.2 e281 e5289 :=
  baseFull (.check_const 100 3 0 [Level.zero,Level.zero,Level.zero] e275 e5289 rfl s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h906 (s : Reads G) : Core.Check G.1 G.2 e282 e5296 :=
  baseFull (.check_app e281 e1 e5289 e0 e5288 e0 e5296 (h891 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5288 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h918 (s : Reads G) : Core.Check G.1 G.2 e283 e5302 :=
  baseFull (.check_app e282 e1 e5296 e0 e5295 e0 e5302 (h906 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5295 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h924 (s : Reads G) : Core.Red G.1 G.2 e5280 e5304 :=
  baseFull (.red_delta 81 1 0 [(Level.succ (Level.succ Level.zero))] e258 e257 e5304 rfl s.plain17 s.elim17 s.v17 s.c17 (by lv) ⟨by decide, by decide⟩)

private theorem h925 (s : Reads G) : Core.Red G.1 G.2 e5281 e5305 :=
  baseFull (.red_app e5280 e5304 e0 (h924 s) ⟨by decide, by decide⟩)

private theorem h928 (s : Reads G) : Core.Red G.1 G.2 e5305 e0 :=
  baseFull (.red_beta e5303 e5 e0 e0 (by exact plugCorrect [e0] rfl e5 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h931 (s : Reads G) : Core.DefEq G.1 G.2 e5305 e0 true :=
  baseFull (.defeq_red e5305 e0 e0 true true false (h928 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e0 [] (Spine.spine_head e0 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h932 (s : Reads G) : Core.DefEq G.1 G.2 e5281 e0 true :=
  baseFull (.defeq_red e5281 e5305 e0 true true true (h925 s) (fun _ => h931 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h933 (s : Reads G) : Core.DefEq G.1 G.2 e0 e5281 true :=
  baseFull (.defeq_symm e0 e5281 true true (h932 s) ⟨by decide, by decide,.inr rfl⟩)

private theorem h940 (s : Reads G) : Core.Check G.1 G.2 e284 e5307 :=
  baseFull (.check_app e283 e1 e5302 e5281 e5301 e0 e5307 (h918 s) (.inl rfl) (h1 s) (fun _ => h933 s) (by exact plugCorrect [e1] rfl e5301 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h952 (s : Reads G) : Core.Check G.1 G.2 e323 e5313 :=
  baseFull (.check_const 101 1 0 [Level.zero] e292 e5313 rfl s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h960 (s : Reads G) : Core.Check G.1 G.2 e324 e5314 :=
  baseFull (.check_app e323 e1 e5313 e0 e5312 e0 e5314 (h952 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5312 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h962 (s : Reads G) : Core.Check G.1 G.2 e521 e326 :=
  baseFull (.check_const 96 0 0 [] e326 e326 rfl s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h964 (s : Reads G) : Core.Check G.1 G.2 e522 e5306 :=
  baseFull (.check_app e324 e521 e5314 e326 e5306 e326 e5306 (h960 s) (.inl rfl) (h962 s) (fun h => (h rfl).elim) (by exact plugCorrect [e521] rfl e5306 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h966 (s : Reads G) : Core.Check G.1 G.2 e523 e334 :=
  baseFull (.check_app e284 e522 e5307 e5306 e334 e5306 e334 (h940 s) (.inl rfl) (h964 s) (fun h => (h rfl).elim) (by exact plugCorrect [e522] rfl e334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h977 (s : Reads G) : Core.Check G.1 G.2 e537 e5319 :=
  baseFull (.check_const 31 1 0 [Level.zero] e532 e5319 rfl s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h984 (s : Reads G) : Core.Check G.1 G.2 e538 e5321 :=
  baseFull (.check_app e537 e1 e5319 e0 e5318 e0 e5321 (h977 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e5318 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h985 (s : Reads G) : Core.Check G.1 G.2 e539 e1 :=
  baseFull (.check_nat 1 0 0 e0 (by unfold natBounded; decide) s.natAddr s.c1 s.nat ⟨by decide, by decide⟩)

private theorem h992 (s : Reads G) : Core.Check G.1 G.2 e540 e5323 :=
  baseFull (.check_app e538 e539 e5321 e1 e5320 e1 e5323 (h984 s) (.inl rfl) (h985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e539] rfl e5320 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h994 (s : Reads G) : Core.Check G.1 G.2 e555 e544 :=
  baseFull (.check_const 32 0 0 [] e544 e544 rfl s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h995 (s : Reads G) : Core.Check G.1 G.2 e556 e5322 :=
  baseFull (.check_app e555 e539 e544 e1 e543 e1 e5322 (h994 s) (.inl rfl) (h985 s) (fun h => (h rfl).elim) (by exact plugCorrect [e539] rfl e543 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h997 (s : Reads G) : Core.Check G.1 G.2 e557 e1 :=
  baseFull (.check_app e540 e556 e5323 e5322 e1 e5322 e1 (h992 s) (.inl rfl) (h995 s) (fun h => (h rfl).elim) (by exact plugCorrect [e556] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1025 (s : Reads G) : Core.Red G.1 G.2 e281 e5335 :=
  baseFull (.red_delta 100 3 0 [Level.zero,Level.zero,Level.zero] e280 e275 e5335 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h1026 (s : Reads G) : Core.Red G.1 G.2 e282 e5336 :=
  baseFull (.red_app e281 e5335 e1 (h1025 s) ⟨by decide, by decide⟩)

private theorem h1027 (s : Reads G) : Core.Red G.1 G.2 e283 e5337 :=
  baseFull (.red_app e282 e5336 e1 (h1026 s) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Red G.1 G.2 e284 e5338 :=
  baseFull (.red_app e283 e5337 e1 (h1027 s) ⟨by decide, by decide⟩)

private theorem h1029 (s : Reads G) : Core.Red G.1 G.2 e523 e5339 :=
  baseFull (.red_app e284 e5338 e522 (h1028 s) ⟨by decide, by decide⟩)

private theorem h1036 (s : Reads G) : Core.Red G.1 G.2 e5336 e5344 :=
  baseFull (.red_beta e0 e5334 e1 e5344 (by exact plugCorrect [e1] rfl e5334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1037 (s : Reads G) : Core.Red G.1 G.2 e5337 e5345 :=
  baseFull (.red_app e5336 e5344 e1 (h1036 s) ⟨by decide, by decide⟩)

private theorem h1041 (s : Reads G) : Core.Red G.1 G.2 e5345 e5347 :=
  baseFull (.red_beta e0 e5343 e1 e5347 (by exact plugCorrect [e1] rfl e5343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1042 (s : Reads G) : Core.Red G.1 G.2 e5337 e5347 :=
  baseFull (.red_trans e5337 e5345 e5347 (h1037 s) (h1041 s) ⟨by decide, by decide⟩)

private theorem h1043 (s : Reads G) : Core.Red G.1 G.2 e5338 e5348 :=
  baseFull (.red_app e5337 e5347 e1 (h1042 s) ⟨by decide, by decide⟩)

private theorem h1046 (s : Reads G) : Core.Red G.1 G.2 e5348 e5349 :=
  baseFull (.red_beta e5281 e5346 e1 e5349 (by exact plugCorrect [e1] rfl e5346 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1047 (s : Reads G) : Core.Red G.1 G.2 e5338 e5349 :=
  baseFull (.red_trans e5338 e5348 e5349 (h1043 s) (h1046 s) ⟨by decide, by decide⟩)

private theorem h1048 (s : Reads G) : Core.Red G.1 G.2 e5339 e5350 :=
  baseFull (.red_app e5338 e5349 e522 (h1047 s) ⟨by decide, by decide⟩)

private theorem h1052 (s : Reads G) : Core.Red G.1 G.2 e5350 e5351 :=
  baseFull (.red_beta e5306 e276 e522 e5351 (by exact plugCorrect [e522] rfl e276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1053 (s : Reads G) : Core.Red G.1 G.2 e5339 e5351 :=
  baseFull (.red_trans e5339 e5350 e5351 (h1048 s) (h1052 s) ⟨by decide, by decide⟩)

private theorem h1071 (s : Reads G) : Core.Red G.1 G.2 e323 e5367 :=
  baseFull (.red_delta 101 1 0 [Level.zero] e322 e292 e5367 rfl s.plain19 s.elim19 s.v19 s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h1072 (s : Reads G) : Core.Red G.1 G.2 e324 e5368 :=
  baseFull (.red_app e323 e5367 e1 (h1071 s) ⟨by decide, by decide⟩)

private theorem h1073 (s : Reads G) : Core.Red G.1 G.2 e522 e5369 :=
  baseFull (.red_app e324 e5368 e521 (h1072 s) ⟨by decide, by decide⟩)

private theorem h1090 (s : Reads G) : Core.Red G.1 G.2 e5368 e5380 :=
  baseFull (.red_beta e0 e5366 e1 e5380 (by exact plugCorrect [e1] rfl e5366 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1091 (s : Reads G) : Core.Red G.1 G.2 e5369 e5381 :=
  baseFull (.red_app e5368 e5380 e521 (h1090 s) ⟨by decide, by decide⟩)

private theorem h1106 (s : Reads G) : Core.Red G.1 G.2 e5381 e5387 :=
  baseFull (.red_beta e326 e5379 e521 e5387 (by exact plugCorrect [e521] rfl e5379 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1107 (s : Reads G) : Core.Red G.1 G.2 e5369 e5387 :=
  baseFull (.red_trans e5369 e5381 e5387 (h1091 s) (h1106 s) ⟨by decide, by decide⟩)

private theorem h1108 (s : Reads G) : Core.Red G.1 G.2 e522 e5387 :=
  baseFull (.red_trans e522 e5369 e5387 (h1073 s) (h1107 s) ⟨by decide, by decide⟩)

private theorem h1116 (s : Reads G) : Core.Red G.1 G.2 e5351 e5386 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 97 0 e522 e5387 e5386 (.inr (h1108 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨98,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e5386],s.hadd.fields,by decide,s.hadd.parent,IotaWitness.spine 98 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e5386],getOfLookup rfl,⟨rfl,⟨0,s.hadd.data⟩,rfl,s.hadd.universes.symm⟩⟩

private theorem h1134 (s : Reads G) : Core.Red G.1 G.2 e5358 e5395 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e312 e309 e5395 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h1135 (s : Reads G) : Core.Red G.1 G.2 e5373 e5396 :=
  baseFull (.red_app e5358 e5395 e1 (h1134 s) ⟨by decide, by decide⟩)

private theorem h1136 (s : Reads G) : Core.Red G.1 G.2 e5382 e5397 :=
  baseFull (.red_app e5373 e5396 e521 (h1135 s) ⟨by decide, by decide⟩)

private theorem h1141 (s : Reads G) : Core.Red G.1 G.2 e5396 e5400 :=
  baseFull (.red_beta e0 e5394 e1 e5400 (by exact plugCorrect [e1] rfl e5394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1142 (s : Reads G) : Core.Red G.1 G.2 e5397 e5401 :=
  baseFull (.red_app e5396 e5400 e521 (h1141 s) ⟨by decide, by decide⟩)

private theorem h1145 (s : Reads G) : Core.Red G.1 G.2 e5401 e5402 :=
  baseFull (.red_beta e326 e310 e521 e5402 (by exact plugCorrect [e521] rfl e310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1146 (s : Reads G) : Core.Red G.1 G.2 e5397 e5402 :=
  baseFull (.red_trans e5397 e5401 e5402 (h1142 s) (h1145 s) ⟨by decide, by decide⟩)

private theorem h1150 (s : Reads G) : Core.Red G.1 G.2 e521 e520 :=
  baseFull (.red_delta 96 0 0 [] e520 e326 e520 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h1156 (s : Reads G) : Core.Red G.1 G.2 e5402 e519 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e521 e520 e519 (.inr (h1150 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e519],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e519],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1204 (s : Reads G) : Core.Red G.1 G.2 e435 e5428 :=
  baseFull (.red_app e433 e5427 e434 (h1203 s) ⟨by decide, by decide⟩)

private theorem h1205 (s : Reads G) : Core.Red G.1 G.2 e5412 e5429 :=
  baseFull (.red_app e435 e5428 e557 (h1204 s) ⟨by decide, by decide⟩)

private theorem h1206 (s : Reads G) : Core.Red G.1 G.2 e5413 e5430 :=
  baseFull (.red_app e5412 e5429 e514 (h1205 s) ⟨by decide, by decide⟩)

private theorem h1229 (s : Reads G) : Core.Red G.1 G.2 e5428 e5440 :=
  baseFull (.red_beta e5415 e5426 e434 e5440 (by exact plugCorrect [e434] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1230 (s : Reads G) : Core.Red G.1 G.2 e5429 e5441 :=
  baseFull (.red_app e5428 e5440 e557 (h1229 s) ⟨by decide, by decide⟩)

private theorem h1239 (s : Reads G) : Core.Red G.1 G.2 e5441 e5445 :=
  baseFull (.red_beta e1 e5439 e557 e5445 (by exact plugCorrect [e557] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1240 (s : Reads G) : Core.Red G.1 G.2 e5429 e5445 :=
  baseFull (.red_trans e5429 e5441 e5445 (h1230 s) (h1239 s) ⟨by decide, by decide⟩)

private theorem h1241 (s : Reads G) : Core.Red G.1 G.2 e5430 e5446 :=
  baseFull (.red_app e5429 e5445 e514 (h1240 s) ⟨by decide, by decide⟩)

private theorem h1247 (s : Reads G) : Core.Red G.1 G.2 e5446 e5448 :=
  baseFull (.red_beta e5434 e5444 e514 e5448 (by exact plugCorrect [e514] rfl e5444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1248 (s : Reads G) : Core.Red G.1 G.2 e5430 e5448 :=
  baseFull (.red_trans e5430 e5446 e5448 (h1241 s) (h1247 s) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1295 (s : Reads G) : Core.Red G.1 G.2 e5435 e5482 :=
  baseFull (.red_app e5420 e5481 e434 (h1294 s) ⟨by decide, by decide⟩)

private theorem h1296 (s : Reads G) : Core.Red G.1 G.2 e5442 e5483 :=
  baseFull (.red_app e5435 e5482 e557 (h1295 s) ⟨by decide, by decide⟩)

private theorem h1297 (s : Reads G) : Core.Red G.1 G.2 e5447 e5484 :=
  baseFull (.red_app e5442 e5483 e514 (h1296 s) ⟨by decide, by decide⟩)

private theorem h1345 (s : Reads G) : Core.Red G.1 G.2 e5482 e5509 :=
  baseFull (.red_beta e5415 e5480 e434 e5509 (by exact plugCorrect [e434] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1346 (s : Reads G) : Core.Red G.1 G.2 e5483 e5510 :=
  baseFull (.red_app e5482 e5509 e557 (h1345 s) ⟨by decide, by decide⟩)

private theorem h1350 (s : Reads G) : Core.Red G.1 G.2 e5510 e5512 :=
  baseFull (.red_beta e1 e5508 e557 e5512 (by exact plugCorrect [e557] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1351 (s : Reads G) : Core.Red G.1 G.2 e5483 e5512 :=
  baseFull (.red_trans e5483 e5510 e5512 (h1346 s) (h1350 s) ⟨by decide, by decide⟩)

private theorem h1352 (s : Reads G) : Core.Red G.1 G.2 e5484 e5513 :=
  baseFull (.red_app e5483 e5512 e514 (h1351 s) ⟨by decide, by decide⟩)

private theorem h1377 (s : Reads G) : Core.Red G.1 G.2 e5513 e5526 :=
  baseFull (.red_beta e5434 e5511 e514 e5526 (by exact plugCorrect [e514] rfl e5511 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1384 (s : Reads G) : Core.Red G.1 G.2 e540 e5531 :=
  baseFull (.red_app e538 e5530 e539 (h1383 s) ⟨by decide, by decide⟩)

private theorem h1385 (s : Reads G) : Core.Red G.1 G.2 e557 e5532 :=
  baseFull (.red_app e540 e5531 e556 (h1384 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1390 (s : Reads G) : Core.Red G.1 G.2 e5531 e5535 :=
  baseFull (.red_app e5530 e5534 e539 (h1389 s) ⟨by decide, by decide⟩)

private theorem h1393 (s : Reads G) : Core.Red G.1 G.2 e5535 e5536 :=
  baseFull (.red_beta e1 e5533 e539 e5536 (by exact plugCorrect [e539] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1394 (s : Reads G) : Core.Red G.1 G.2 e5531 e5536 :=
  baseFull (.red_trans e5531 e5535 e5536 (h1390 s) (h1393 s) ⟨by decide, by decide⟩)

private theorem h1395 (s : Reads G) : Core.Red G.1 G.2 e5532 e5537 :=
  baseFull (.red_app e5531 e5536 e556 (h1394 s) ⟨by decide, by decide⟩)

private theorem h1399 (s : Reads G) : Core.Red G.1 G.2 e5537 e5538 :=
  baseFull (.red_beta e5322 e533 e556 e5538 (by exact plugCorrect [e556] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1402 (s : Reads G) : Core.Red G.1 G.2 e556 e5539 :=
  baseFull (.red_app e555 e554 e539 (h1401 s) ⟨by decide, by decide⟩)

private theorem h1406 (s : Reads G) : Core.Red G.1 G.2 e5539 e5541 :=
  baseFull (.red_beta e1 e553 e539 e5541 (by exact plugCorrect [e539] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1407 (s : Reads G) : Core.Red G.1 G.2 e556 e5541 :=
  baseFull (.red_trans e556 e5539 e5541 (h1402 s) (h1406 s) ⟨by decide, by decide⟩)

private theorem h1414 (s : Reads G) : Core.Red G.1 G.2 e5538 e539 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e556 e5541 e539 (.inr (h1407 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e539,e539],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e539,e539],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h1415 (s : Reads G) : Core.Red G.1 G.2 e5537 e539 :=
  baseFull (.red_trans e5537 e5538 e539 (h1399 s) (h1414 s) ⟨by decide, by decide⟩)

private theorem h1416 (s : Reads G) : Core.Red G.1 G.2 e5532 e539 :=
  baseFull (.red_trans e5532 e5537 e539 (h1395 s) (h1415 s) ⟨by decide, by decide⟩)

private theorem h1417 (s : Reads G) : Core.Red G.1 G.2 e557 e539 :=
  baseFull (.red_trans e557 e5532 e539 (h1385 s) (h1416 s) ⟨by decide, by decide⟩)

private theorem h1420 (s : Reads G) : Core.Red G.1 G.2 e539 e5542 :=
  NaturalLiteral.succLawOne s.literals

private theorem h1421 (s : Reads G) : Core.Red G.1 G.2 e557 e5542 :=
  baseFull (.red_trans e557 e539 e5542 (h1417 s) (h1420 s) ⟨by decide, by decide⟩)

private theorem h1452 (s : Reads G) : Core.Red G.1 G.2 e5542 e539 :=
  NaturalLiteral.packOne s.literals

private theorem h1453 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5542 e539 :=
  baseFull (.nat_safe_red e5542 e539 (h1452 s) ⟨by decide, by decide⟩)

private theorem h1463 (s : Reads G) : Core.Red G.1 G.2 e5526 e5563 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e557) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1421 s)) (h1453 s)

private theorem h1491 (s : Reads G) : Core.Red G.1 G.2 e5560 e5575 :=
  baseFull (.red_beta e5415 e5557 e5488 e5575 (by exact plugCorrect [e5488] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1492 (s : Reads G) : Core.Red G.1 G.2 e5561 e5576 :=
  baseFull (.red_app e5560 e5575 e5517 (h1491 s) ⟨by decide, by decide⟩)

private theorem h1507 (s : Reads G) : Core.Red G.1 G.2 e5576 e5581 :=
  baseFull (.red_beta e5564 e5574 e5517 e5581 (by exact plugCorrect [e5517] rfl e5574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1508 (s : Reads G) : Core.Red G.1 G.2 e5561 e5581 :=
  baseFull (.red_trans e5561 e5576 e5581 (h1492 s) (h1507 s) ⟨by decide, by decide⟩)

private theorem h1509 (s : Reads G) : Core.Red G.1 G.2 e5562 e5582 :=
  baseFull (.red_app e5561 e5581 e5524 (h1508 s) ⟨by decide, by decide⟩)

private theorem h1520 (s : Reads G) : Core.Red G.1 G.2 e5582 e5586 :=
  baseFull (.red_beta e5568 e5580 e5524 e5586 (by exact plugCorrect [e5524] rfl e5580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1521 (s : Reads G) : Core.Red G.1 G.2 e5562 e5586 :=
  baseFull (.red_trans e5562 e5582 e5586 (h1509 s) (h1520 s) ⟨by decide, by decide⟩)

private theorem h1522 (s : Reads G) : Core.Red G.1 G.2 e5563 e5587 :=
  baseFull (.red_app e5562 e5586 e683 (h1521 s) ⟨by decide, by decide⟩)

private theorem h1530 (s : Reads G) : Core.Red G.1 G.2 e5587 e5590 :=
  baseFull (.red_beta e1 e5585 e683 e5590 (by exact plugCorrect [e683] rfl e5585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1559 (s : Reads G) : Core.Red G.1 G.2 e5588 e5602 :=
  baseFull (.red_beta e1 e5523 e683 e5602 (by exact plugCorrect [e683] rfl e5523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1560 (s : Reads G) : Core.Red G.1 G.2 e5590 e5603 :=
  baseFull (.red_app e5588 e5602 e5589 (h1559 s) ⟨by decide, by decide⟩)

private theorem h1568 (s : Reads G) : Core.Red G.1 G.2 e5603 e5606 :=
  baseFull (.red_beta e5594 e5601 e5589 e5606 (by exact plugCorrect [e5589] rfl e5601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1569 (s : Reads G) : Core.Red G.1 G.2 e5590 e5606 :=
  baseFull (.red_trans e5590 e5603 e5606 (h1560 s) (h1568 s) ⟨by decide, by decide⟩)

private theorem h1570 (s : Reads G) : Core.Red G.1 G.2 e5587 e5606 :=
  baseFull (.red_trans e5587 e5590 e5606 (h1530 s) (h1569 s) ⟨by decide, by decide⟩)

private theorem h1571 (s : Reads G) : Core.Red G.1 G.2 e5563 e5606 :=
  baseFull (.red_trans e5563 e5587 e5606 (h1522 s) (h1570 s) ⟨by decide, by decide⟩)

private theorem h1572 (s : Reads G) : Core.Red G.1 G.2 e5526 e5606 :=
  baseFull (.red_trans e5526 e5563 e5606 (h1463 s) (h1571 s) ⟨by decide, by decide⟩)

private theorem h1573 (s : Reads G) : Core.Red G.1 G.2 e5513 e5606 :=
  baseFull (.red_trans e5513 e5526 e5606 (h1377 s) (h1572 s) ⟨by decide, by decide⟩)

private theorem h1574 (s : Reads G) : Core.Red G.1 G.2 e5484 e5606 :=
  baseFull (.red_trans e5484 e5513 e5606 (h1352 s) (h1573 s) ⟨by decide, by decide⟩)

private theorem h1575 (s : Reads G) : Core.Red G.1 G.2 e5447 e5606 :=
  baseFull (.red_trans e5447 e5484 e5606 (h1297 s) (h1574 s) ⟨by decide, by decide⟩)

private theorem h1584 (s : Reads G) : Core.Red G.1 G.2 e5448 e5604 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5447 e5606 e5604 (.inr (h1575 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5595,e5594,e5604,e5589],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5595,e5594,e5604,e5589],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1587 (s : Reads G) : Core.Red G.1 G.2 e514 e513 :=
  baseFull (.red_delta 49 0 0 [] e513 e441 e513 rfl s.plain35 s.elim35 s.v35 s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h1588 (s : Reads G) : Core.Red G.1 G.2 e5598 e5608 :=
  baseFull (.red_app e514 e513 e5542 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1589 (s : Reads G) : Core.Red G.1 G.2 e5604 e5609 :=
  baseFull (.red_app e5598 e5608 e5589 (h1588 s) ⟨by decide, by decide⟩)

private theorem h1607 (s : Reads G) : Core.Red G.1 G.2 e5608 e5617 :=
  baseFull (.red_beta e1 e512 e5542 e5617 (by exact plugCorrect [e5542] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1608 (s : Reads G) : Core.Red G.1 G.2 e5609 e5618 :=
  baseFull (.red_app e5608 e5617 e5589 (h1607 s) ⟨by decide, by decide⟩)

private theorem h1614 (s : Reads G) : Core.Red G.1 G.2 e5618 e5620 :=
  baseFull (.red_beta e5611 e5616 e5589 e5620 (by exact plugCorrect [e5589] rfl e5616 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1615 (s : Reads G) : Core.Red G.1 G.2 e5609 e5620 :=
  baseFull (.red_trans e5609 e5618 e5620 (h1608 s) (h1614 s) ⟨by decide, by decide⟩)

private theorem h1645 (s : Reads G) : Core.Red G.1 G.2 e491 e5636 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e490 e455 e5636 rfl s.plain36 s.elim36 s.v36 s.c36 (by lv) ⟨by decide, by decide⟩)

private theorem h1646 (s : Reads G) : Core.Red G.1 G.2 e495 e5637 :=
  baseFull (.red_app e491 e5636 e494 (h1645 s) ⟨by decide, by decide⟩)

private theorem h1688 (s : Reads G) : Core.Red G.1 G.2 e5637 e5660 :=
  baseFull (.red_beta e5627 e5635 e494 e5660 (by exact plugCorrect [e494] rfl e5635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h1960 (s : Reads G) : Core.Red G.1 G.2 e5589 e5782 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e683) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1948 s))

private theorem h1964 (s : Reads G) : Core.Red G.1 G.2 e5780 e5784 :=
  baseFull (.red_beta e5415 e5777 e5488 e5784 (by exact plugCorrect [e5488] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1965 (s : Reads G) : Core.Red G.1 G.2 e5781 e5785 :=
  baseFull (.red_app e5780 e5784 e5517 (h1964 s) ⟨by decide, by decide⟩)

private theorem h1968 (s : Reads G) : Core.Red G.1 G.2 e5785 e5786 :=
  baseFull (.red_beta e5564 e5783 e5517 e5786 (by exact plugCorrect [e5517] rfl e5783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1969 (s : Reads G) : Core.Red G.1 G.2 e5781 e5786 :=
  baseFull (.red_trans e5781 e5785 e5786 (h1965 s) (h1968 s) ⟨by decide, by decide⟩)

private theorem h1970 (s : Reads G) : Core.Red G.1 G.2 e5782 e5787 :=
  baseFull (.red_app e5781 e5786 e5524 (h1969 s) ⟨by decide, by decide⟩)

private theorem h1972 (s : Reads G) : Core.Red G.1 G.2 e5787 e5517 :=
  baseFull (.red_beta e5568 e5517 e5524 e5517 (by exact plugCorrect [e5524] rfl e5517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1973 (s : Reads G) : Core.Red G.1 G.2 e5782 e5517 :=
  baseFull (.red_trans e5782 e5787 e5517 (h1970 s) (h1972 s) ⟨by decide, by decide⟩)

private theorem h1974 (s : Reads G) : Core.Red G.1 G.2 e5589 e5517 :=
  baseFull (.red_trans e5589 e5782 e5517 (h1960 s) (h1973 s) ⟨by decide, by decide⟩)

private theorem h1981 (s : Reads G) : Core.Red G.1 G.2 e5773 e5515 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5589 e5517 e5515 (.inr (h1974 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e5515,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e5515,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1983 (s : Reads G) : Core.Red G.1 G.2 e5514 e5789 :=
  baseFull (.red_app e514 e513 e339 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1984 (s : Reads G) : Core.Red G.1 G.2 e5515 e5790 :=
  baseFull (.red_app e5514 e5789 e5462 (h1983 s) ⟨by decide, by decide⟩)

private theorem h2002 (s : Reads G) : Core.Red G.1 G.2 e5789 e5797 :=
  baseFull (.red_beta e1 e512 e339 e5797 (by exact plugCorrect [e339] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2003 (s : Reads G) : Core.Red G.1 G.2 e5790 e5798 :=
  baseFull (.red_app e5789 e5797 e5462 (h2002 s) ⟨by decide, by decide⟩)

private theorem h2010 (s : Reads G) : Core.Red G.1 G.2 e5798 e5800 :=
  baseFull (.red_beta e498 e5796 e5462 e5800 (by exact plugCorrect [e5462] rfl e5796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2011 (s : Reads G) : Core.Red G.1 G.2 e5790 e5800 :=
  baseFull (.red_trans e5790 e5798 e5800 (h2003 s) (h2010 s) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h16776 (s : Reads G) : Core.Red G.1 G.2 e1906 e1905 :=
  baseFull (.red_delta 70 0 0 [] e1905 e29 e1905 rfl s.plain100 s.elim100 s.v100 s.c100 (by lv) ⟨by decide, by decide⟩)

private theorem h16777 (s : Reads G) : Core.Red G.1 G.2 e11469 e11471 :=
  baseFull (.red_app e1906 e1905 e4964 (h16776 s) ⟨by decide, by decide⟩)

private theorem h16782 (s : Reads G) : Core.Red G.1 G.2 e11471 e11473 :=
  baseFull (.red_beta e1 e1904 e4964 e11473 (by exact plugCorrect [e4964] rfl e1904 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36174 (s : Reads G) : Core.Check G.1 G.2 e18582 e36 :=
  baseFull (.check_app e523 e4964 e334 e1 e36 e1 e36 (h966 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e36 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36175 (s : Reads G) : Core.Check G.1 G.2 e18583 e1 :=
  baseFull (.check_app e18582 e557 e36 e1 e1 e1 e1 (h36174 s) (.inl rfl) (h997 s) (fun h => (h rfl).elim) (by exact plugCorrect [e557] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36233 (s : Reads G) : Core.Red G.1 G.2 e18582 e18629 :=
  baseFull (.red_app e523 e5339 e4964 (h1029 s) ⟨by decide, by decide⟩)

private theorem h36234 (s : Reads G) : Core.Red G.1 G.2 e18583 e18630 :=
  baseFull (.red_app e18582 e18629 e557 (h36233 s) ⟨by decide, by decide⟩)

private theorem h36235 (s : Reads G) : Core.Red G.1 G.2 e18629 e18631 :=
  baseFull (.red_app e5339 e5351 e4964 (h1053 s) ⟨by decide, by decide⟩)

private theorem h36236 (s : Reads G) : Core.Red G.1 G.2 e18630 e18632 :=
  baseFull (.red_app e18629 e18631 e557 (h36235 s) ⟨by decide, by decide⟩)

private theorem h36237 (s : Reads G) : Core.Red G.1 G.2 e18631 e18633 :=
  baseFull (.red_app e5351 e5386 e4964 (h1116 s) ⟨by decide, by decide⟩)

private theorem h36242 (s : Reads G) : Core.Red G.1 G.2 e18633 e18636 :=
  baseFull (.red_beta e1 e5385 e4964 e18636 (by exact plugCorrect [e4964] rfl e5385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36243 (s : Reads G) : Core.Red G.1 G.2 e18631 e18636 :=
  baseFull (.red_trans e18631 e18633 e18636 (h36237 s) (h36242 s) ⟨by decide, by decide⟩)

private theorem h36244 (s : Reads G) : Core.Red G.1 G.2 e18632 e18637 :=
  baseFull (.red_app e18631 e18636 e557 (h36243 s) ⟨by decide, by decide⟩)

private theorem h36247 (s : Reads G) : Core.Red G.1 G.2 e18637 e18638 :=
  baseFull (.red_beta e1 e18635 e557 e18638 (by exact plugCorrect [e557] rfl e18635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36248 (s : Reads G) : Core.Red G.1 G.2 e18632 e18638 :=
  baseFull (.red_trans e18632 e18637 e18638 (h36244 s) (h36247 s) ⟨by decide, by decide⟩)

private theorem h36249 (s : Reads G) : Core.Red G.1 G.2 e18634 e18639 :=
  baseFull (.red_app e5382 e5397 e4964 (h1136 s) ⟨by decide, by decide⟩)

private theorem h36250 (s : Reads G) : Core.Red G.1 G.2 e18638 e18640 :=
  baseFull (.red_app e18634 e18639 e557 (h36249 s) ⟨by decide, by decide⟩)

private theorem h36251 (s : Reads G) : Core.Red G.1 G.2 e18639 e18641 :=
  baseFull (.red_app e5397 e5402 e4964 (h1146 s) ⟨by decide, by decide⟩)

private theorem h36252 (s : Reads G) : Core.Red G.1 G.2 e18640 e18642 :=
  baseFull (.red_app e18639 e18641 e557 (h36251 s) ⟨by decide, by decide⟩)

private theorem h36253 (s : Reads G) : Core.Red G.1 G.2 e18641 e18643 :=
  baseFull (.red_app e5402 e519 e4964 (h1156 s) ⟨by decide, by decide⟩)

private theorem h36254 (s : Reads G) : Core.Red G.1 G.2 e18642 e18644 :=
  baseFull (.red_app e18641 e18643 e557 (h36253 s) ⟨by decide, by decide⟩)

private theorem h36262 (s : Reads G) : Core.Red G.1 G.2 e18645 e18648 :=
  baseFull (.red_beta e1 e517 e4964 e18648 (by exact plugCorrect [e4964] rfl e517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36263 (s : Reads G) : Core.Red G.1 G.2 e18646 e18649 :=
  baseFull (.red_app e18645 e18648 e557 (h36262 s) ⟨by decide, by decide⟩)

private theorem h36266 (s : Reads G) : Core.Red G.1 G.2 e18649 e18650 :=
  baseFull (.red_beta e1 e18647 e557 e18650 (by exact plugCorrect [e557] rfl e18647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36267 (s : Reads G) : Core.Red G.1 G.2 e18646 e18650 :=
  baseFull (.red_trans e18646 e18649 e18650 (h36263 s) (h36266 s) ⟨by decide, by decide⟩)

private theorem h36268 (s : Reads G) : Core.Red G.1 G.2 e18650 e18651 :=
  baseFull (.red_app e5413 e5430 e4964 (h1206 s) ⟨by decide, by decide⟩)

private theorem h36269 (s : Reads G) : Core.Red G.1 G.2 e18651 e18652 :=
  baseFull (.red_app e5430 e5448 e4964 (h1248 s) ⟨by decide, by decide⟩)

private theorem h36270 (s : Reads G) : Core.Red G.1 G.2 e18652 e18653 :=
  baseFull (.red_app e5448 e5604 e4964 (h1584 s) ⟨by decide, by decide⟩)

private theorem h36271 (s : Reads G) : Core.Red G.1 G.2 e18653 e18654 :=
  baseFull (.red_app e5604 e5609 e4964 (h1589 s) ⟨by decide, by decide⟩)

private theorem h36272 (s : Reads G) : Core.Red G.1 G.2 e18654 e18655 :=
  baseFull (.red_app e5609 e5620 e4964 (h1615 s) ⟨by decide, by decide⟩)

private theorem h36283 (s : Reads G) : Core.Red G.1 G.2 e18655 e18660 :=
  baseFull (.red_beta e1 e5619 e4964 e18660 (by exact plugCorrect [e4964] rfl e5619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36284 (s : Reads G) : Core.Red G.1 G.2 e18654 e18660 :=
  baseFull (.red_trans e18654 e18655 e18660 (h36272 s) (h36283 s) ⟨by decide, by decide⟩)

private theorem h36285 (s : Reads G) : Core.Red G.1 G.2 e18656 e18661 :=
  baseFull (.red_app e495 e5637 e4964 (h1646 s) ⟨by decide, by decide⟩)

private theorem h36286 (s : Reads G) : Core.Red G.1 G.2 e18657 e18662 :=
  baseFull (.red_app e18656 e18661 e5542 (h36285 s) ⟨by decide, by decide⟩)

private theorem h36287 (s : Reads G) : Core.Red G.1 G.2 e18658 e18663 :=
  baseFull (.red_app e18657 e18662 e500 (h36286 s) ⟨by decide, by decide⟩)

private theorem h36288 (s : Reads G) : Core.Red G.1 G.2 e18659 e18664 :=
  baseFull (.red_app e18658 e18663 e508 (h36287 s) ⟨by decide, by decide⟩)

private theorem h36289 (s : Reads G) : Core.Red G.1 G.2 e18660 e18665 :=
  baseFull (.red_app e18659 e18664 e5589 (h36288 s) ⟨by decide, by decide⟩)

private theorem h36290 (s : Reads G) : Core.Red G.1 G.2 e18661 e18666 :=
  baseFull (.red_app e5637 e5660 e4964 (h1688 s) ⟨by decide, by decide⟩)

private theorem h36309 (s : Reads G) : Core.Red G.1 G.2 e18666 e18679 :=
  baseFull (.red_beta e1 e5659 e4964 e18679 (by exact plugCorrect [e4964] rfl e5659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36310 (s : Reads G) : Core.Red G.1 G.2 e18661 e18679 :=
  baseFull (.red_trans e18661 e18666 e18679 (h36290 s) (h36309 s) ⟨by decide, by decide⟩)

private theorem h36311 (s : Reads G) : Core.Red G.1 G.2 e18662 e18680 :=
  baseFull (.red_app e18661 e18679 e5542 (h36310 s) ⟨by decide, by decide⟩)

private theorem h36320 (s : Reads G) : Core.Red G.1 G.2 e18680 e18685 :=
  baseFull (.red_beta e1 e18678 e5542 e18685 (by exact plugCorrect [e5542] rfl e18678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36321 (s : Reads G) : Core.Red G.1 G.2 e18662 e18685 :=
  baseFull (.red_trans e18662 e18680 e18685 (h36311 s) (h36320 s) ⟨by decide, by decide⟩)

private theorem h36322 (s : Reads G) : Core.Red G.1 G.2 e18663 e18686 :=
  baseFull (.red_app e18662 e18685 e500 (h36321 s) ⟨by decide, by decide⟩)

private theorem h36330 (s : Reads G) : Core.Red G.1 G.2 e18686 e18690 :=
  baseFull (.red_beta e5645 e18684 e500 e18690 (by exact plugCorrect [e500] rfl e18684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36331 (s : Reads G) : Core.Red G.1 G.2 e18663 e18690 :=
  baseFull (.red_trans e18663 e18686 e18690 (h36322 s) (h36330 s) ⟨by decide, by decide⟩)

private theorem h36332 (s : Reads G) : Core.Red G.1 G.2 e18664 e18691 :=
  baseFull (.red_app e18663 e18690 e508 (h36331 s) ⟨by decide, by decide⟩)

private theorem h36339 (s : Reads G) : Core.Red G.1 G.2 e18691 e18695 :=
  baseFull (.red_beta e5649 e18689 e508 e18695 (by exact plugCorrect [e508] rfl e18689 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36340 (s : Reads G) : Core.Red G.1 G.2 e18664 e18695 :=
  baseFull (.red_trans e18664 e18691 e18695 (h36332 s) (h36339 s) ⟨by decide, by decide⟩)

private theorem h36341 (s : Reads G) : Core.Red G.1 G.2 e18665 e18696 :=
  baseFull (.red_app e18664 e18695 e5589 (h36340 s) ⟨by decide, by decide⟩)

private theorem h36342 (s : Reads G) : Core.Red G.1 G.2 e18670 e18697 :=
  baseFull (.red_app e1971 e5698 e18669 (h1765 s) ⟨by decide, by decide⟩)

private theorem h36343 (s : Reads G) : Core.Red G.1 G.2 e18681 e18698 :=
  baseFull (.red_app e18670 e18697 e5542 (h36342 s) ⟨by decide, by decide⟩)

private theorem h36344 (s : Reads G) : Core.Red G.1 G.2 e18688 e18699 :=
  baseFull (.red_app e18681 e18698 e18687 (h36343 s) ⟨by decide, by decide⟩)

private theorem h36345 (s : Reads G) : Core.Red G.1 G.2 e18695 e18700 :=
  baseFull (.red_app e18688 e18699 e18694 (h36344 s) ⟨by decide, by decide⟩)

private theorem h36346 (s : Reads G) : Core.Red G.1 G.2 e18696 e18701 :=
  baseFull (.red_app e18695 e18700 e5589 (h36345 s) ⟨by decide, by decide⟩)

private theorem h36374 (s : Reads G) : Core.Red G.1 G.2 e18697 e18714 :=
  baseFull (.red_beta e5415 e5697 e18669 e18714 (by exact plugCorrect [e18669] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36375 (s : Reads G) : Core.Red G.1 G.2 e18698 e18715 :=
  baseFull (.red_app e18697 e18714 e5542 (h36374 s) ⟨by decide, by decide⟩)

private theorem h36382 (s : Reads G) : Core.Red G.1 G.2 e18715 e18718 :=
  baseFull (.red_beta e1 e18713 e5542 e18718 (by exact plugCorrect [e5542] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36383 (s : Reads G) : Core.Red G.1 G.2 e18698 e18718 :=
  baseFull (.red_trans e18698 e18715 e18718 (h36375 s) (h36382 s) ⟨by decide, by decide⟩)

private theorem h36384 (s : Reads G) : Core.Red G.1 G.2 e18699 e18719 :=
  baseFull (.red_app e18698 e18718 e18687 (h36383 s) ⟨by decide, by decide⟩)

private theorem h36395 (s : Reads G) : Core.Red G.1 G.2 e18719 e18723 :=
  baseFull (.red_beta e18702 e18717 e18687 e18723 (by exact plugCorrect [e18687] rfl e18717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36396 (s : Reads G) : Core.Red G.1 G.2 e18699 e18723 :=
  baseFull (.red_trans e18699 e18719 e18723 (h36384 s) (h36395 s) ⟨by decide, by decide⟩)

private theorem h36397 (s : Reads G) : Core.Red G.1 G.2 e18700 e18724 :=
  baseFull (.red_app e18699 e18723 e18694 (h36396 s) ⟨by decide, by decide⟩)

private theorem h36410 (s : Reads G) : Core.Red G.1 G.2 e18724 e18729 :=
  baseFull (.red_beta e18704 e18722 e18694 e18729 (by exact plugCorrect [e18694] rfl e18722 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36423 (s : Reads G) : Core.Red G.1 G.2 e18729 e18733 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e18669) (z := e18687) (s := e18727) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h36444 (s : Reads G) : Core.Red G.1 G.2 e18730 e18743 :=
  baseFull (.red_beta e5415 e5557 e18669 e18743 (by exact plugCorrect [e18669] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36445 (s : Reads G) : Core.Red G.1 G.2 e18731 e18744 :=
  baseFull (.red_app e18730 e18743 e18687 (h36444 s) ⟨by decide, by decide⟩)

private theorem h36459 (s : Reads G) : Core.Red G.1 G.2 e18744 e18749 :=
  baseFull (.red_beta e18702 e18742 e18687 e18749 (by exact plugCorrect [e18687] rfl e18742 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36460 (s : Reads G) : Core.Red G.1 G.2 e18731 e18749 :=
  baseFull (.red_trans e18731 e18744 e18749 (h36445 s) (h36459 s) ⟨by decide, by decide⟩)

private theorem h36461 (s : Reads G) : Core.Red G.1 G.2 e18732 e18750 :=
  baseFull (.red_app e18731 e18749 e18727 (h36460 s) ⟨by decide, by decide⟩)

private theorem h36472 (s : Reads G) : Core.Red G.1 G.2 e18750 e18754 :=
  baseFull (.red_beta e18736 e18748 e18727 e18754 (by exact plugCorrect [e18727] rfl e18748 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36473 (s : Reads G) : Core.Red G.1 G.2 e18732 e18754 :=
  baseFull (.red_trans e18732 e18750 e18754 (h36461 s) (h36472 s) ⟨by decide, by decide⟩)

private theorem h36474 (s : Reads G) : Core.Red G.1 G.2 e18733 e18755 :=
  baseFull (.red_app e18732 e18754 e683 (h36473 s) ⟨by decide, by decide⟩)

private theorem h36480 (s : Reads G) : Core.Red G.1 G.2 e18755 e18758 :=
  baseFull (.red_beta e1 e18753 e683 e18758 (by exact plugCorrect [e683] rfl e18753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36486 (s : Reads G) : Core.Red G.1 G.2 e18756 e18761 :=
  baseFull (.red_beta e1 e18726 e683 e18761 (by exact plugCorrect [e683] rfl e18726 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36487 (s : Reads G) : Core.Red G.1 G.2 e18758 e18762 :=
  baseFull (.red_app e18756 e18761 e18757 (h36486 s) ⟨by decide, by decide⟩)

private theorem h36489 (s : Reads G) : Core.Red G.1 G.2 e18762 e18760 :=
  baseFull (.red_beta e18759 e18760 e18757 e18760 (by exact plugCorrect [e18757] rfl e18760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36492 (s : Reads G) : Core.Red G.1 G.2 e18760 e18763 :=
  baseFull (.red_beta e1 e18693 e683 e18763 (by exact plugCorrect [e683] rfl e18693 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36499 (s : Reads G) : Core.Red G.1 G.2 e18692 e18766 :=
  baseFull (.red_beta e1 e507 e4964 e18766 (by exact plugCorrect [e4964] rfl e507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36500 (s : Reads G) : Core.Red G.1 G.2 e18763 e18767 :=
  baseFull (.red_app e18692 e18766 e683 (h36499 s) ⟨by decide, by decide⟩)

private theorem h36503 (s : Reads G) : Core.Red G.1 G.2 e18767 e18768 :=
  baseFull (.red_beta e1 e18765 e683 e18768 (by exact plugCorrect [e683] rfl e18765 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36504 (s : Reads G) : Core.Red G.1 G.2 e18763 e18768 :=
  baseFull (.red_trans e18763 e18767 e18768 (h36500 s) (h36503 s) ⟨by decide, by decide⟩)

private theorem h36505 (s : Reads G) : Core.Red G.1 G.2 e18760 e18768 :=
  baseFull (.red_trans e18760 e18763 e18768 (h36492 s) (h36504 s) ⟨by decide, by decide⟩)

private theorem h36506 (s : Reads G) : Core.Red G.1 G.2 e18762 e18768 :=
  baseFull (.red_trans e18762 e18760 e18768 (h36489 s) (h36505 s) ⟨by decide, by decide⟩)

private theorem h36507 (s : Reads G) : Core.Red G.1 G.2 e18758 e18768 :=
  baseFull (.red_trans e18758 e18762 e18768 (h36487 s) (h36506 s) ⟨by decide, by decide⟩)

private theorem h36508 (s : Reads G) : Core.Red G.1 G.2 e18755 e18768 :=
  baseFull (.red_trans e18755 e18758 e18768 (h36480 s) (h36507 s) ⟨by decide, by decide⟩)

private theorem h36509 (s : Reads G) : Core.Red G.1 G.2 e18733 e18768 :=
  baseFull (.red_trans e18733 e18755 e18768 (h36474 s) (h36508 s) ⟨by decide, by decide⟩)

private theorem h36510 (s : Reads G) : Core.Red G.1 G.2 e18729 e18768 :=
  baseFull (.red_trans e18729 e18733 e18768 (h36423 s) (h36509 s) ⟨by decide, by decide⟩)

private theorem h36511 (s : Reads G) : Core.Red G.1 G.2 e18724 e18768 :=
  baseFull (.red_trans e18724 e18729 e18768 (h36410 s) (h36510 s) ⟨by decide, by decide⟩)

private theorem h36512 (s : Reads G) : Core.Red G.1 G.2 e18700 e18768 :=
  baseFull (.red_trans e18700 e18724 e18768 (h36397 s) (h36511 s) ⟨by decide, by decide⟩)

private theorem h36513 (s : Reads G) : Core.Red G.1 G.2 e18701 e18769 :=
  baseFull (.red_app e18700 e18768 e5589 (h36512 s) ⟨by decide, by decide⟩)

private theorem h36517 (s : Reads G) : Core.Red G.1 G.2 e18769 e18771 :=
  baseFull (.red_beta e5611 e18764 e5589 e18771 (by exact plugCorrect [e5589] rfl e18764 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36518 (s : Reads G) : Core.Red G.1 G.2 e18701 e18771 :=
  baseFull (.red_trans e18701 e18769 e18771 (h36513 s) (h36517 s) ⟨by decide, by decide⟩)

private theorem h36519 (s : Reads G) : Core.Red G.1 G.2 e18770 e18772 :=
  baseFull (.red_app e5773 e5515 e4964 (h1981 s) ⟨by decide, by decide⟩)

private theorem h36520 (s : Reads G) : Core.Red G.1 G.2 e18772 e18773 :=
  baseFull (.red_app e5515 e5790 e4964 (h1984 s) ⟨by decide, by decide⟩)

private theorem h36521 (s : Reads G) : Core.Red G.1 G.2 e18773 e18774 :=
  baseFull (.red_app e5790 e5800 e4964 (h2011 s) ⟨by decide, by decide⟩)

private theorem h36528 (s : Reads G) : Core.Red G.1 G.2 e18774 e18778 :=
  baseFull (.red_beta e1 e5799 e4964 e18778 (by exact plugCorrect [e4964] rfl e5799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36529 (s : Reads G) : Core.Red G.1 G.2 e18773 e18778 :=
  baseFull (.red_trans e18773 e18774 e18778 (h36521 s) (h36528 s) ⟨by decide, by decide⟩)

private theorem h36530 (s : Reads G) : Core.Red G.1 G.2 e18775 e18779 :=
  baseFull (.red_app e18656 e18661 e339 (h36285 s) ⟨by decide, by decide⟩)

private theorem h36531 (s : Reads G) : Core.Red G.1 G.2 e18776 e18780 :=
  baseFull (.red_app e18775 e18779 e500 (h36530 s) ⟨by decide, by decide⟩)

private theorem h36532 (s : Reads G) : Core.Red G.1 G.2 e18777 e18781 :=
  baseFull (.red_app e18776 e18780 e508 (h36531 s) ⟨by decide, by decide⟩)

private theorem h36533 (s : Reads G) : Core.Red G.1 G.2 e18778 e18782 :=
  baseFull (.red_app e18777 e18781 e5462 (h36532 s) ⟨by decide, by decide⟩)

private theorem h36534 (s : Reads G) : Core.Red G.1 G.2 e18779 e18783 :=
  baseFull (.red_app e18661 e18679 e339 (h36310 s) ⟨by decide, by decide⟩)

private theorem h36543 (s : Reads G) : Core.Red G.1 G.2 e18783 e18788 :=
  baseFull (.red_beta e1 e18678 e339 e18788 (by exact plugCorrect [e339] rfl e18678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36544 (s : Reads G) : Core.Red G.1 G.2 e18779 e18788 :=
  baseFull (.red_trans e18779 e18783 e18788 (h36534 s) (h36543 s) ⟨by decide, by decide⟩)

private theorem h36545 (s : Reads G) : Core.Red G.1 G.2 e18780 e18789 :=
  baseFull (.red_app e18779 e18788 e500 (h36544 s) ⟨by decide, by decide⟩)

private theorem h36550 (s : Reads G) : Core.Red G.1 G.2 e18789 e18792 :=
  baseFull (.red_beta e5645 e18787 e500 e18792 (by exact plugCorrect [e500] rfl e18787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36551 (s : Reads G) : Core.Red G.1 G.2 e18780 e18792 :=
  baseFull (.red_trans e18780 e18789 e18792 (h36545 s) (h36550 s) ⟨by decide, by decide⟩)

private theorem h36552 (s : Reads G) : Core.Red G.1 G.2 e18781 e18793 :=
  baseFull (.red_app e18780 e18792 e508 (h36551 s) ⟨by decide, by decide⟩)

private theorem h36555 (s : Reads G) : Core.Red G.1 G.2 e18793 e18794 :=
  baseFull (.red_beta e5649 e18791 e508 e18794 (by exact plugCorrect [e508] rfl e18791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36556 (s : Reads G) : Core.Red G.1 G.2 e18781 e18794 :=
  baseFull (.red_trans e18781 e18793 e18794 (h36552 s) (h36555 s) ⟨by decide, by decide⟩)

private theorem h36557 (s : Reads G) : Core.Red G.1 G.2 e18782 e18795 :=
  baseFull (.red_app e18781 e18794 e5462 (h36556 s) ⟨by decide, by decide⟩)

private theorem h36558 (s : Reads G) : Core.Red G.1 G.2 e18784 e18796 :=
  baseFull (.red_app e18670 e18697 e339 (h36342 s) ⟨by decide, by decide⟩)

private theorem h36559 (s : Reads G) : Core.Red G.1 G.2 e18790 e18797 :=
  baseFull (.red_app e18784 e18796 e18687 (h36558 s) ⟨by decide, by decide⟩)

private theorem h36560 (s : Reads G) : Core.Red G.1 G.2 e18794 e18798 :=
  baseFull (.red_app e18790 e18797 e18694 (h36559 s) ⟨by decide, by decide⟩)

private theorem h36561 (s : Reads G) : Core.Red G.1 G.2 e18795 e18799 :=
  baseFull (.red_app e18794 e18798 e5462 (h36560 s) ⟨by decide, by decide⟩)

private theorem h36562 (s : Reads G) : Core.Red G.1 G.2 e18796 e18800 :=
  baseFull (.red_app e18697 e18714 e339 (h36374 s) ⟨by decide, by decide⟩)

private theorem h36569 (s : Reads G) : Core.Red G.1 G.2 e18800 e18803 :=
  baseFull (.red_beta e1 e18713 e339 e18803 (by exact plugCorrect [e339] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36570 (s : Reads G) : Core.Red G.1 G.2 e18796 e18803 :=
  baseFull (.red_trans e18796 e18800 e18803 (h36562 s) (h36569 s) ⟨by decide, by decide⟩)

private theorem h36571 (s : Reads G) : Core.Red G.1 G.2 e18797 e18804 :=
  baseFull (.red_app e18796 e18803 e18687 (h36570 s) ⟨by decide, by decide⟩)

private theorem h36575 (s : Reads G) : Core.Red G.1 G.2 e18804 e18806 :=
  baseFull (.red_beta e18702 e18802 e18687 e18806 (by exact plugCorrect [e18687] rfl e18802 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36576 (s : Reads G) : Core.Red G.1 G.2 e18797 e18806 :=
  baseFull (.red_trans e18797 e18804 e18806 (h36571 s) (h36575 s) ⟨by decide, by decide⟩)

private theorem h36577 (s : Reads G) : Core.Red G.1 G.2 e18798 e18807 :=
  baseFull (.red_app e18797 e18806 e18694 (h36576 s) ⟨by decide, by decide⟩)

private theorem h36580 (s : Reads G) : Core.Red G.1 G.2 e18807 e18808 :=
  baseFull (.red_beta e18704 e18805 e18694 e18808 (by exact plugCorrect [e18694] rfl e18805 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36587 (s : Reads G) : Core.Red G.1 G.2 e18808 e18811 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e18669) (z := e18687) (s := e18727) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h36591 (s : Reads G) : Core.Red G.1 G.2 e18809 e18813 :=
  baseFull (.red_beta e5415 e5777 e18669 e18813 (by exact plugCorrect [e18669] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36592 (s : Reads G) : Core.Red G.1 G.2 e18810 e18814 :=
  baseFull (.red_app e18809 e18813 e18687 (h36591 s) ⟨by decide, by decide⟩)

private theorem h36594 (s : Reads G) : Core.Red G.1 G.2 e18814 e18815 :=
  baseFull (.red_beta e18702 e18812 e18687 e18815 (by exact plugCorrect [e18687] rfl e18812 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36595 (s : Reads G) : Core.Red G.1 G.2 e18810 e18815 :=
  baseFull (.red_trans e18810 e18814 e18815 (h36592 s) (h36594 s) ⟨by decide, by decide⟩)

private theorem h36596 (s : Reads G) : Core.Red G.1 G.2 e18811 e18816 :=
  baseFull (.red_app e18810 e18815 e18727 (h36595 s) ⟨by decide, by decide⟩)

private theorem h36598 (s : Reads G) : Core.Red G.1 G.2 e18816 e18687 :=
  baseFull (.red_beta e18736 e18687 e18727 e18687 (by exact plugCorrect [e18727] rfl e18687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36601 (s : Reads G) : Core.Red G.1 G.2 e18687 e18817 :=
  baseFull (.red_beta e1 e499 e4964 e18817 (by exact plugCorrect [e4964] rfl e499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36602 (s : Reads G) : Core.Red G.1 G.2 e18816 e18817 :=
  baseFull (.red_trans e18816 e18687 e18817 (h36598 s) (h36601 s) ⟨by decide, by decide⟩)

private theorem h36603 (s : Reads G) : Core.Red G.1 G.2 e18811 e18817 :=
  baseFull (.red_trans e18811 e18816 e18817 (h36596 s) (h36602 s) ⟨by decide, by decide⟩)

private theorem h36604 (s : Reads G) : Core.Red G.1 G.2 e18808 e18817 :=
  baseFull (.red_trans e18808 e18811 e18817 (h36587 s) (h36603 s) ⟨by decide, by decide⟩)

private theorem h36605 (s : Reads G) : Core.Red G.1 G.2 e18807 e18817 :=
  baseFull (.red_trans e18807 e18808 e18817 (h36580 s) (h36604 s) ⟨by decide, by decide⟩)

private theorem h36606 (s : Reads G) : Core.Red G.1 G.2 e18798 e18817 :=
  baseFull (.red_trans e18798 e18807 e18817 (h36577 s) (h36605 s) ⟨by decide, by decide⟩)

private theorem h36607 (s : Reads G) : Core.Red G.1 G.2 e18799 e18818 :=
  baseFull (.red_app e18798 e18817 e5462 (h36606 s) ⟨by decide, by decide⟩)

private theorem h36609 (s : Reads G) : Core.Red G.1 G.2 e18818 e4964 :=
  baseFull (.red_beta e498 e4964 e5462 e4964 (by exact plugCorrect [e5462] rfl e4964 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36610 (s : Reads G) : Core.Red G.1 G.2 e18799 e4964 :=
  baseFull (.red_trans e18799 e18818 e4964 (h36607 s) (h36609 s) ⟨by decide, by decide⟩)

private theorem h36611 (s : Reads G) : Core.DefEq G.1 G.2 e18799 e4964 true :=
  baseFull (.defeq_red e18799 e4964 e4964 true true false (h36610 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4964 [] (Spine.spine_head e4964 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36612 (s : Reads G) : Core.DefEq G.1 G.2 e18795 e4964 true :=
  baseFull (.defeq_red e18795 e18799 e4964 true true true (h36561 s) (fun _ => h36611 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36613 (s : Reads G) : Core.DefEq G.1 G.2 e18782 e4964 true :=
  baseFull (.defeq_red e18782 e18795 e4964 true true true (h36557 s) (fun _ => h36612 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36614 (s : Reads G) : Core.DefEq G.1 G.2 e18778 e4964 true :=
  baseFull (.defeq_red e18778 e18782 e4964 true true true (h36533 s) (fun _ => h36613 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36615 (s : Reads G) : Core.DefEq G.1 G.2 e18773 e4964 true :=
  baseFull (.defeq_red e18773 e18778 e4964 true true true (h36529 s) (fun _ => h36614 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36616 (s : Reads G) : Core.DefEq G.1 G.2 e18772 e4964 true :=
  baseFull (.defeq_red e18772 e18773 e4964 true true true (h36520 s) (fun _ => h36615 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36617 (s : Reads G) : Core.DefEq G.1 G.2 e18770 e4964 true :=
  baseFull (.defeq_red e18770 e18772 e4964 true true true (h36519 s) (fun _ => h36616 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36618 (s : Reads G) : Core.DefEq G.1 G.2 e18771 e4967 true :=
  baseFull (.defeq_app_ev e37 e18770 e37 e4964 e18771 e4967 true true (fun h => (h rfl).elim) (fun _ => h36617 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class6, s.class7, s.class25,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class6, s.class7, s.class25,Expr.fvb]⟩, (by simp [primitiveClass,s.class6, s.class7, s.class25]), (by simp [primitiveClass,s.class6, s.class7, s.class25])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h36619 (s : Reads G) : Core.DefEq G.1 G.2 e18701 e4967 true :=
  baseFull (.defeq_red e18701 e18771 e4967 true true true (h36518 s) (fun _ => h36618 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36620 (s : Reads G) : Core.DefEq G.1 G.2 e18696 e4967 true :=
  baseFull (.defeq_red e18696 e18701 e4967 true true true (h36346 s) (fun _ => h36619 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36621 (s : Reads G) : Core.DefEq G.1 G.2 e18665 e4967 true :=
  baseFull (.defeq_red e18665 e18696 e4967 true true true (h36341 s) (fun _ => h36620 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36622 (s : Reads G) : Core.DefEq G.1 G.2 e18660 e4967 true :=
  baseFull (.defeq_red e18660 e18665 e4967 true true true (h36289 s) (fun _ => h36621 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36623 (s : Reads G) : Core.DefEq G.1 G.2 e18654 e4967 true :=
  baseFull (.defeq_red e18654 e18660 e4967 true true true (h36284 s) (fun _ => h36622 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36624 (s : Reads G) : Core.DefEq G.1 G.2 e18653 e4967 true :=
  baseFull (.defeq_red e18653 e18654 e4967 true true true (h36271 s) (fun _ => h36623 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36625 (s : Reads G) : Core.DefEq G.1 G.2 e18652 e4967 true :=
  baseFull (.defeq_red e18652 e18653 e4967 true true true (h36270 s) (fun _ => h36624 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36626 (s : Reads G) : Core.DefEq G.1 G.2 e18651 e4967 true :=
  baseFull (.defeq_red e18651 e18652 e4967 true true true (h36269 s) (fun _ => h36625 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36627 (s : Reads G) : Core.DefEq G.1 G.2 e18650 e4967 true :=
  baseFull (.defeq_red e18650 e18651 e4967 true true true (h36268 s) (fun _ => h36626 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36628 (s : Reads G) : Core.DefEq G.1 G.2 e18646 e4967 true :=
  baseFull (.defeq_red e18646 e18650 e4967 true true true (h36267 s) (fun _ => h36627 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36629 (s : Reads G) : Core.DefEq G.1 G.2 e18644 e4967 false :=
  baseFull (.defeq_delta_nat 50 0 e518 e334 e18644 e4967 e4967 e4967 [e4964,e557] false false (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) rfl (by decide) (fun _ => relax (h36628 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class6, s.class7, s.class25,Expr.fvb]) (by simp [primitiveClass,s.class6, s.class7, s.class25]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h36630 (s : Reads G) : Core.DefEq G.1 G.2 e18642 e4967 false :=
  baseFull (.defeq_red e18642 e18644 e4967 false false true (h36254 s) (fun _ => h36629 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36631 (s : Reads G) : Core.DefEq G.1 G.2 e18640 e4967 false :=
  baseFull (.defeq_red e18640 e18642 e4967 false false true (h36252 s) (fun _ => h36630 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36632 (s : Reads G) : Core.DefEq G.1 G.2 e18638 e4967 false :=
  baseFull (.defeq_red e18638 e18640 e4967 false false true (h36250 s) (fun _ => h36631 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36633 (s : Reads G) : Core.DefEq G.1 G.2 e18632 e4967 false :=
  baseFull (.defeq_red e18632 e18638 e4967 false false true (h36248 s) (fun _ => h36632 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36634 (s : Reads G) : Core.DefEq G.1 G.2 e18630 e4967 false :=
  baseFull (.defeq_red e18630 e18632 e4967 false false true (h36236 s) (fun _ => h36633 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36635 (s : Reads G) : Core.DefEq G.1 G.2 e18583 e4967 false :=
  baseFull (.defeq_red e18583 e18630 e4967 false false true (h36234 s) (fun _ => h36634 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h37368 (s : Reads G) : Core.Check G.1 G.2 e3421 e3374 :=
  baseFull (.check_const 190 0 0 [] e3374 e3374 rfl s.c141 (by lv) ⟨by decide, by decide⟩)

private theorem h43160 (s : Reads G) : Core.Check G.1 G.2 e21404 e9 :=
  baseFull (.check_app e11432 e18583 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h36175 s) (fun h => (h rfl).elim) (by exact plugCorrect [e18583] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43161 (s : Reads G) : Core.Check G.1 G.2 e3752 e9 :=
  baseFull (.check_pi e1 e3751 e21404 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3751 0 (by decide)) (h1 s) (.inl rfl) (h43160 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43166 (s : Reads G) : Core.Check G.1 G.2 e21405 e5249 :=
  baseFull (.check_app e3421 e4967 e3374 e1 e3373 e1 e5249 (h37368 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e3373 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43168 (s : Reads G) : Core.Check G.1 G.2 e3754 e21407 :=
  baseFull (.check_lam e1 e3753 e21405 e5249 e21406 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3753 0 (by decide)) (h1 s) (.inl rfl) (h43166 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43170 (s : Reads G) : Core.Red G.1 G.2 e21404 e21408 :=
  baseFull (.red_app e11432 e11460 e18583 (h16750 s) ⟨by decide, by decide⟩)

private theorem h43171 (s : Reads G) : Core.Red G.1 G.2 e21408 e21409 :=
  baseFull (.red_app e11460 e11465 e18583 (h16761 s) ⟨by decide, by decide⟩)

private theorem h43172 (s : Reads G) : Core.Red G.1 G.2 e21409 e21410 :=
  baseFull (.red_app e11465 e11469 e18583 (h16773 s) ⟨by decide, by decide⟩)

private theorem h43173 (s : Reads G) : Core.Red G.1 G.2 e21410 e21411 :=
  baseFull (.red_app e11469 e11471 e18583 (h16777 s) ⟨by decide, by decide⟩)

private theorem h43174 (s : Reads G) : Core.Red G.1 G.2 e21411 e21412 :=
  baseFull (.red_app e11471 e11473 e18583 (h16782 s) ⟨by decide, by decide⟩)

private theorem h43178 (s : Reads G) : Core.Red G.1 G.2 e21412 e21413 :=
  baseFull (.red_beta e1 e5276 e18583 e21413 (by exact plugCorrect [e18583] rfl e5276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43179 (s : Reads G) : Core.Red G.1 G.2 e21411 e21413 :=
  baseFull (.red_trans e21411 e21412 e21413 (h43174 s) (h43178 s) ⟨by decide, by decide⟩)

private theorem h43182 (s : Reads G) : Core.DefEq G.1 G.2 e21413 e5244 false :=
  baseFull (.defeq_app e5243 e18583 e5243 e4967 false false (fun h => (h rfl).elim) (fun _ => h36635 s) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e18583]) s.elim6 s.plain6) (NatAddGo.shapeConst (IotaWitness.spine 65 [] [e4967,e4967]) s.elim6 s.plain6) ⟨by decide,by decide,.inl rfl⟩)

private theorem h43183 (s : Reads G) : Core.DefEq G.1 G.2 e21411 e5244 false :=
  baseFull (.defeq_red e21411 e21413 e5244 false false true (h43179 s) (fun _ => h43182 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43184 (s : Reads G) : Core.DefEq G.1 G.2 e21410 e5244 false :=
  baseFull (.defeq_red e21410 e21411 e5244 false false true (h43173 s) (fun _ => h43183 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43185 (s : Reads G) : Core.DefEq G.1 G.2 e21409 e5244 false :=
  baseFull (.defeq_red e21409 e21410 e5244 false false true (h43172 s) (fun _ => h43184 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43186 (s : Reads G) : Core.DefEq G.1 G.2 e5244 e21409 false :=
  baseFull (.defeq_symm e5244 e21409 false false (h43185 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43187 (s : Reads G) : Core.DefEq G.1 G.2 e5259 e21409 false :=
  baseFull (.defeq_red e5259 e5244 e21409 false false true (h790 s) (fun _ => h43186 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43188 (s : Reads G) : Core.DefEq G.1 G.2 e5257 e21409 false :=
  baseFull (.defeq_red e5257 e5259 e21409 false false true (h788 s) (fun _ => h43187 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43189 (s : Reads G) : Core.DefEq G.1 G.2 e21409 e5257 false :=
  baseFull (.defeq_symm e21409 e5257 false false (h43188 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43190 (s : Reads G) : Core.DefEq G.1 G.2 e21408 e5257 false :=
  baseFull (.defeq_red e21408 e21409 e5257 false false true (h43171 s) (fun _ => h43189 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43191 (s : Reads G) : Core.DefEq G.1 G.2 e21404 e5257 false :=
  baseFull (.defeq_red e21404 e21408 e5257 false false true (h43170 s) (fun _ => h43190 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43192 (s : Reads G) : Core.DefEq G.1 G.2 e5257 e21404 false :=
  baseFull (.defeq_symm e5257 e21404 false false (h43191 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43193 (s : Reads G) : Core.DefEq G.1 G.2 e5249 e21404 false :=
  baseFull (.defeq_red e5249 e5257 e21404 false false true (h786 s) (fun _ => h43192 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43194 (s : Reads G) : Core.DefEq G.1 G.2 e21407 e3752 false :=
  baseFull (.defeq_pi e1 e1 e21406 e3751 e5249 e21404 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e21406 0 (by decide)) (by exact plugCorrect [e4964] rfl e3751 0 (by decide)) (fun _ => h43193 s) ⟨by decide,by decide,.inl rfl⟩)

def declType : Expr := e3752
def declValue : Expr := e3754
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_add_one"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h43161 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h43168 s,.inr (h43194 s)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 100 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "HAdd") "hAdd")
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 190 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "le_refl")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 31 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "OfNat") "ofNat")
  | 96 => (ConLeche.Name.str .anonymous "instAddNat")
  | 101 => (ConLeche.Name.str .anonymous "instHAdd")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | 32 => (ConLeche.Name.str .anonymous "instOfNatNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 930).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 930)) := by decide

end VLean.TermAdmission.NatProofNatlt_add_one

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace VLean.TermAdmission.NatProofNatlt_succ_self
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
private abbrev e36 : Expr := (Expr.pi e1 e1)
private abbrev e2 : Expr := (Expr.sort (Level.succ (Level.param 0)))
private abbrev e255 : Expr := (Expr.sort (Level.succ (Level.param 1)))
private abbrev e259 : Expr := (Expr.const 81 [(Level.succ (Level.succ (Level.param 2)))])
private abbrev e260 : Expr := (Expr.sort (Level.succ (Level.param 2)))
private abbrev e261 : Expr := (Expr.app e259 e260)
private abbrev e266 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 1),(Level.param 2)])
private abbrev e8 : Expr := (Expr.bvar 2)
private abbrev e267 : Expr := (Expr.app e266 e8)
private abbrev e7 : Expr := (Expr.bvar 1)
private abbrev e268 : Expr := (Expr.app e267 e7)
private abbrev e5 : Expr := (Expr.bvar 0)
private abbrev e269 : Expr := (Expr.app e268 e5)
private abbrev e45 : Expr := (Expr.bvar 3)
private abbrev e270 : Expr := (Expr.pi e45 e45)
private abbrev e271 : Expr := (Expr.pi e45 e270)
private abbrev e272 : Expr := (Expr.pi e269 e271)
private abbrev e273 : Expr := (Expr.pi e261 e272)
private abbrev e274 : Expr := (Expr.pi e255 e273)
private abbrev e275 : Expr := (Expr.pi e2 e274)
private abbrev e285 : Expr := (Expr.const 92 [(Level.param 0)])
private abbrev e286 : Expr := (Expr.app e285 e5)
private abbrev e287 : Expr := (Expr.const 97 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e288 : Expr := (Expr.app e287 e7)
private abbrev e289 : Expr := (Expr.app e288 e7)
private abbrev e290 : Expr := (Expr.app e289 e7)
private abbrev e291 : Expr := (Expr.pi e286 e290)
private abbrev e292 : Expr := (Expr.pi e2 e291)
private abbrev e306 : Expr := (Expr.pi e8 e45)
private abbrev e307 : Expr := (Expr.pi e7 e306)
private abbrev e308 : Expr := (Expr.pi e286 e307)
private abbrev e309 : Expr := (Expr.pi e2 e308)
private abbrev e325 : Expr := (Expr.const 92 [Level.zero])
private abbrev e326 : Expr := (Expr.app e325 e1)
private abbrev e334 : Expr := (Expr.pi e1 e36)
private abbrev e256 : Expr := (Expr.sort (Level.param 0))
private abbrev e335 : Expr := (Expr.pi e1 e256)
private abbrev e369 : Expr := (Expr.const 10 [(Level.param 0)])
private abbrev e370 : Expr := (Expr.app e369 e8)
private abbrev e371 : Expr := (Expr.app e370 e5)
private abbrev e360 : Expr := (Expr.app e45 e7)
private abbrev e372 : Expr := (Expr.pi e371 e360)
private abbrev e373 : Expr := (Expr.pi e1 e372)
private abbrev e90 : Expr := (Expr.app e8 e7)
private abbrev e374 : Expr := (Expr.pi e373 e90)
private abbrev e375 : Expr := (Expr.pi e1 e374)
private abbrev e376 : Expr := (Expr.pi e335 e375)
private abbrev e359 : Expr := (Expr.const 7 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e377 : Expr := (Expr.app e359 e90)
private abbrev e378 : Expr := (Expr.app e370 e7)
private abbrev e379 : Expr := (Expr.app e377 e378)
private abbrev e380 : Expr := (Expr.pi e373 e379)
private abbrev e381 : Expr := (Expr.pi e1 e380)
private abbrev e382 : Expr := (Expr.pi e335 e381)
private abbrev e437 : Expr := (Expr.const 10 [(Level.succ Level.zero)])
private abbrev e434 : Expr := (Expr.lam e1 e36)
private abbrev e438 : Expr := (Expr.app e437 e434)
private abbrev e439 : Expr := (Expr.app e438 e5)
private abbrev e440 : Expr := (Expr.pi e439 e36)
private abbrev e441 : Expr := (Expr.pi e1 e440)
private abbrev e442 : Expr := (Expr.pi e1 e335)
private abbrev e345 : Expr := (Expr.app e45 e5)
private abbrev e339 : Expr := (Expr.const 1 [])
private abbrev e443 : Expr := (Expr.app e345 e339)
private abbrev e444 : Expr := (Expr.pi e1 e443)
private abbrev e69 : Expr := (Expr.bvar 5)
private abbrev e123 : Expr := (Expr.app e69 e7)
private abbrev e37 : Expr := (Expr.const 2 [])
private abbrev e445 : Expr := (Expr.app e37 e5)
private abbrev e446 : Expr := (Expr.app e123 e445)
private abbrev e447 : Expr := (Expr.pi e1 e446)
private abbrev e448 : Expr := (Expr.pi e1 e447)
private abbrev e50 : Expr := (Expr.bvar 4)
private abbrev e449 : Expr := (Expr.app e50 e45)
private abbrev e450 : Expr := (Expr.app e449 e8)
private abbrev e451 : Expr := (Expr.pi e448 e450)
private abbrev e452 : Expr := (Expr.pi e444 e451)
private abbrev e453 : Expr := (Expr.pi e1 e452)
private abbrev e454 : Expr := (Expr.pi e1 e453)
private abbrev e455 : Expr := (Expr.pi e442 e454)
private abbrev e456 : Expr := (Expr.app e7 e339)
private abbrev e457 : Expr := (Expr.app e45 e445)
private abbrev e458 : Expr := (Expr.pi e1 e457)
private abbrev e79 : Expr := (Expr.app e45 e8)
private abbrev e459 : Expr := (Expr.pi e458 e79)
private abbrev e460 : Expr := (Expr.pi e456 e459)
private abbrev e461 : Expr := (Expr.pi e1 e460)
private abbrev e462 : Expr := (Expr.pi e335 e461)
private abbrev e527 : Expr := (Expr.const 28 [(Level.param 0)])
private abbrev e528 : Expr := (Expr.app e527 e7)
private abbrev e529 : Expr := (Expr.app e528 e5)
private abbrev e530 : Expr := (Expr.pi e529 e8)
private abbrev e531 : Expr := (Expr.pi e1 e530)
private abbrev e532 : Expr := (Expr.pi e2 e531)
private abbrev e541 : Expr := (Expr.const 28 [Level.zero])
private abbrev e542 : Expr := (Expr.app e541 e1)
private abbrev e543 : Expr := (Expr.app e542 e5)
private abbrev e544 : Expr := (Expr.pi e1 e543)
private abbrev e1886 : Expr := (Expr.const 76 [(Level.param 0)])
private abbrev e1887 : Expr := (Expr.app e1886 e5)
private abbrev e9 : Expr := (Expr.sort Level.zero)
private abbrev e10 : Expr := (Expr.pi e8 e9)
private abbrev e11 : Expr := (Expr.pi e7 e10)
private abbrev e1888 : Expr := (Expr.pi e1887 e11)
private abbrev e1889 : Expr := (Expr.pi e2 e1888)
private abbrev e1895 : Expr := (Expr.const 76 [Level.zero])
private abbrev e1896 : Expr := (Expr.app e1895 e1)
private abbrev e1893 : Expr := (Expr.const 79 [Level.zero])
private abbrev e1894 : Expr := (Expr.app e1893 e1)
private abbrev e1908 : Expr := (Expr.const 80 [])
private abbrev e1909 : Expr := (Expr.app e1894 e1908)
private abbrev e3358 : Expr := (Expr.app e1909 e5)
private abbrev e281 : Expr := (Expr.const 100 [Level.zero,Level.zero,Level.zero])
private abbrev e282 : Expr := (Expr.app e281 e1)
private abbrev e283 : Expr := (Expr.app e282 e1)
private abbrev e284 : Expr := (Expr.app e283 e1)
private abbrev e323 : Expr := (Expr.const 101 [Level.zero])
private abbrev e324 : Expr := (Expr.app e323 e1)
private abbrev e521 : Expr := (Expr.const 96 [])
private abbrev e522 : Expr := (Expr.app e324 e521)
private abbrev e523 : Expr := (Expr.app e284 e522)
private abbrev e3749 : Expr := (Expr.app e523 e5)
private abbrev e537 : Expr := (Expr.const 31 [Level.zero])
private abbrev e538 : Expr := (Expr.app e537 e1)
private abbrev e539 : Expr := (Expr.natLit 1)
private abbrev e540 : Expr := (Expr.app e538 e539)
private abbrev e555 : Expr := (Expr.const 32 [])
private abbrev e556 : Expr := (Expr.app e555 e539)
private abbrev e557 : Expr := (Expr.app e540 e556)
private abbrev e3750 : Expr := (Expr.app e3749 e557)
private abbrev e3751 : Expr := (Expr.app e3358 e3750)
private abbrev e3752 : Expr := (Expr.pi e1 e3751)
private abbrev e276 : Expr := (Expr.proj 97 0 e5)
private abbrev e277 : Expr := (Expr.lam e269 e276)
private abbrev e278 : Expr := (Expr.lam e261 e277)
private abbrev e279 : Expr := (Expr.lam e255 e278)
private abbrev e280 : Expr := (Expr.lam e2 e279)
private abbrev e302 : Expr := (Expr.const 98 [(Level.param 0),(Level.param 0),(Level.param 0)])
private abbrev e303 : Expr := (Expr.app e302 e7)
private abbrev e304 : Expr := (Expr.app e303 e7)
private abbrev e305 : Expr := (Expr.app e304 e7)
private abbrev e313 : Expr := (Expr.const 95 [(Level.param 0)])
private abbrev e314 : Expr := (Expr.app e313 e45)
private abbrev e315 : Expr := (Expr.app e314 e8)
private abbrev e316 : Expr := (Expr.app e315 e7)
private abbrev e317 : Expr := (Expr.app e316 e5)
private abbrev e318 : Expr := (Expr.lam e8 e317)
private abbrev e319 : Expr := (Expr.lam e7 e318)
private abbrev e320 : Expr := (Expr.app e305 e319)
private abbrev e321 : Expr := (Expr.lam e286 e320)
private abbrev e322 : Expr := (Expr.lam e2 e321)
private abbrev e310 : Expr := (Expr.proj 92 0 e5)
private abbrev e311 : Expr := (Expr.lam e286 e310)
private abbrev e312 : Expr := (Expr.lam e2 e311)
private abbrev e332 : Expr := (Expr.const 93 [Level.zero])
private abbrev e333 : Expr := (Expr.app e332 e1)
private abbrev e519 : Expr := (Expr.const 50 [])
private abbrev e520 : Expr := (Expr.app e333 e519)
private abbrev e433 : Expr := (Expr.const 14 [(Level.succ Level.zero)])
private abbrev e435 : Expr := (Expr.app e433 e434)
private abbrev e436 : Expr := (Expr.app e435 e5)
private abbrev e514 : Expr := (Expr.const 49 [])
private abbrev e515 : Expr := (Expr.app e436 e514)
private abbrev e516 : Expr := (Expr.app e515 e7)
private abbrev e517 : Expr := (Expr.lam e1 e516)
private abbrev e518 : Expr := (Expr.lam e1 e517)
private abbrev e425 : Expr := (Expr.const 13 [(Level.param 0)])
private abbrev e426 : Expr := (Expr.app e425 e8)
private abbrev e427 : Expr := (Expr.app e426 e7)
private abbrev e428 : Expr := (Expr.app e427 e5)
private abbrev e429 : Expr := (Expr.proj 7 0 e428)
private abbrev e430 : Expr := (Expr.lam e373 e429)
private abbrev e431 : Expr := (Expr.lam e1 e430)
private abbrev e432 : Expr := (Expr.lam e335 e431)
private abbrev e383 : Expr := (Expr.const 3 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e384 : Expr := (Expr.app e359 e345)
private abbrev e385 : Expr := (Expr.app e369 e45)
private abbrev e386 : Expr := (Expr.app e385 e5)
private abbrev e387 : Expr := (Expr.app e384 e386)
private abbrev e388 : Expr := (Expr.lam e1 e387)
private abbrev e389 : Expr := (Expr.app e383 e388)
private abbrev e397 : Expr := (Expr.const 8 [(Level.param 0),(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e398 : Expr := (Expr.app e8 e339)
private abbrev e399 : Expr := (Expr.app e397 e398)
private abbrev e353 : Expr := (Expr.const 4 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e400 : Expr := (Expr.app e399 e353)
private abbrev e340 : Expr := (Expr.app e5 e339)
private abbrev e402 : Expr := (Expr.const 5 [(Level.max (Level.succ Level.zero) (Level.param 0))])
private abbrev e403 : Expr := (Expr.app e340 e402)
private abbrev e404 : Expr := (Expr.app e400 e403)
private abbrev e405 : Expr := (Expr.app e404 e402)
private abbrev e406 : Expr := (Expr.app e389 e405)
private abbrev e40 : Expr := (Expr.app e37 e7)
private abbrev e407 : Expr := (Expr.app e50 e40)
private abbrev e408 : Expr := (Expr.app e397 e407)
private abbrev e100 : Expr := (Expr.app e50 e7)
private abbrev e409 : Expr := (Expr.app e359 e100)
private abbrev e410 : Expr := (Expr.app e369 e50)
private abbrev e411 : Expr := (Expr.app e410 e7)
private abbrev e412 : Expr := (Expr.app e409 e411)
private abbrev e413 : Expr := (Expr.app e408 e412)
private abbrev e414 : Expr := (Expr.app e8 e40)
private abbrev e415 : Expr := (Expr.app e414 e5)
private abbrev e416 : Expr := (Expr.app e413 e415)
private abbrev e417 : Expr := (Expr.app e416 e5)
private abbrev e418 : Expr := (Expr.lam e387 e417)
private abbrev e419 : Expr := (Expr.lam e1 e418)
private abbrev e420 : Expr := (Expr.app e406 e419)
private abbrev e421 : Expr := (Expr.app e420 e7)
private abbrev e422 : Expr := (Expr.lam e373 e421)
private abbrev e423 : Expr := (Expr.lam e1 e422)
private abbrev e424 : Expr := (Expr.lam e335 e423)
private abbrev e491 : Expr := (Expr.const 12 [(Level.succ Level.zero)])
private abbrev e492 : Expr := (Expr.pi e439 e1)
private abbrev e493 : Expr := (Expr.lam e1 e492)
private abbrev e494 : Expr := (Expr.lam e1 e493)
private abbrev e495 : Expr := (Expr.app e491 e494)
private abbrev e496 : Expr := (Expr.app e495 e5)
private abbrev e497 : Expr := (Expr.app e496 e8)
private abbrev e498 : Expr := (Expr.app e438 e339)
private abbrev e499 : Expr := (Expr.lam e498 e7)
private abbrev e500 : Expr := (Expr.lam e1 e499)
private abbrev e501 : Expr := (Expr.app e497 e500)
private abbrev e502 : Expr := (Expr.app e438 e445)
private abbrev e503 : Expr := (Expr.proj 7 0 e5)
private abbrev e504 : Expr := (Expr.app e503 e8)
private abbrev e505 : Expr := (Expr.app e37 e504)
private abbrev e506 : Expr := (Expr.lam e502 e505)
private abbrev e507 : Expr := (Expr.lam e1 e506)
private abbrev e508 : Expr := (Expr.lam e1 e507)
private abbrev e509 : Expr := (Expr.app e501 e508)
private abbrev e510 : Expr := (Expr.app e509 e7)
private abbrev e511 : Expr := (Expr.lam e1 e510)
private abbrev e512 : Expr := (Expr.lam e439 e511)
private abbrev e513 : Expr := (Expr.lam e1 e512)
private abbrev e475 : Expr := (Expr.const 11 [(Level.param 0)])
private abbrev e218 : Expr := (Expr.app e69 e50)
private abbrev e476 : Expr := (Expr.app e218 e5)
private abbrev e477 : Expr := (Expr.lam e1 e476)
private abbrev e478 : Expr := (Expr.app e475 e477)
private abbrev e479 : Expr := (Expr.app e478 e8)
private abbrev e480 : Expr := (Expr.app e7 e45)
private abbrev e481 : Expr := (Expr.app e479 e480)
private abbrev e482 : Expr := (Expr.app e7 e50)
private abbrev e483 : Expr := (Expr.app e482 e5)
private abbrev e484 : Expr := (Expr.lam e1 e483)
private abbrev e485 : Expr := (Expr.app e481 e484)
private abbrev e486 : Expr := (Expr.lam e448 e485)
private abbrev e487 : Expr := (Expr.lam e444 e486)
private abbrev e488 : Expr := (Expr.lam e1 e487)
private abbrev e489 : Expr := (Expr.lam e1 e488)
private abbrev e490 : Expr := (Expr.lam e442 e489)
private abbrev e463 : Expr := (Expr.const 3 [(Level.param 0)])
private abbrev e464 : Expr := (Expr.app e463 e45)
private abbrev e465 : Expr := (Expr.app e464 e7)
private abbrev e466 : Expr := (Expr.app e50 e5)
private abbrev e467 : Expr := (Expr.lam e466 e90)
private abbrev e468 : Expr := (Expr.lam e1 e467)
private abbrev e469 : Expr := (Expr.app e465 e468)
private abbrev e470 : Expr := (Expr.app e469 e8)
private abbrev e471 : Expr := (Expr.lam e458 e470)
private abbrev e472 : Expr := (Expr.lam e456 e471)
private abbrev e473 : Expr := (Expr.lam e1 e472)
private abbrev e474 : Expr := (Expr.lam e335 e473)
private abbrev e533 : Expr := (Expr.proj 28 0 e5)
private abbrev e534 : Expr := (Expr.lam e529 e533)
private abbrev e535 : Expr := (Expr.lam e1 e534)
private abbrev e536 : Expr := (Expr.lam e2 e535)
private abbrev e550 : Expr := (Expr.const 29 [Level.zero])
private abbrev e551 : Expr := (Expr.app e550 e1)
private abbrev e552 : Expr := (Expr.app e551 e5)
private abbrev e553 : Expr := (Expr.app e552 e5)
private abbrev e554 : Expr := (Expr.lam e1 e553)
private abbrev e1890 : Expr := (Expr.proj 76 0 e5)
private abbrev e1891 : Expr := (Expr.lam e1887 e1890)
private abbrev e1892 : Expr := (Expr.lam e2 e1891)
private abbrev e1900 : Expr := (Expr.const 77 [Level.zero])
private abbrev e1901 : Expr := (Expr.app e1900 e1)
private abbrev e1906 : Expr := (Expr.const 70 [])
private abbrev e1907 : Expr := (Expr.app e1901 e1906)
private abbrev e4964 : Expr := (Expr.fvar 0 e1)
private abbrev e4967 : Expr := (Expr.app e37 e4964)
private abbrev e5280 : Expr := (Expr.const 81 [(Level.succ (Level.succ Level.zero))])
private abbrev e5281 : Expr := (Expr.app e5280 e0)
private abbrev e5282 : Expr := (Expr.const 97 [Level.zero,Level.zero,Level.zero])
private abbrev e5283 : Expr := (Expr.app e5282 e8)
private abbrev e5284 : Expr := (Expr.app e5283 e7)
private abbrev e5285 : Expr := (Expr.app e5284 e5)
private abbrev e5332 : Expr := (Expr.lam e5285 e276)
private abbrev e5333 : Expr := (Expr.lam e5281 e5332)
private abbrev e5334 : Expr := (Expr.lam e0 e5333)
private abbrev e5335 : Expr := (Expr.lam e0 e5334)
private abbrev e5336 : Expr := (Expr.app e5335 e1)
private abbrev e5337 : Expr := (Expr.app e5336 e1)
private abbrev e5338 : Expr := (Expr.app e5337 e1)
private abbrev e5339 : Expr := (Expr.app e5338 e522)
private abbrev e5290 : Expr := (Expr.app e5282 e1)
private abbrev e5291 : Expr := (Expr.app e5290 e7)
private abbrev e5292 : Expr := (Expr.app e5291 e5)
private abbrev e5342 : Expr := (Expr.lam e5292 e276)
private abbrev e5343 : Expr := (Expr.lam e5281 e5342)
private abbrev e5344 : Expr := (Expr.lam e0 e5343)
private abbrev e5345 : Expr := (Expr.app e5344 e1)
private abbrev e5297 : Expr := (Expr.app e5290 e1)
private abbrev e5298 : Expr := (Expr.app e5297 e5)
private abbrev e5346 : Expr := (Expr.lam e5298 e276)
private abbrev e5347 : Expr := (Expr.lam e5281 e5346)
private abbrev e5348 : Expr := (Expr.app e5347 e1)
private abbrev e5306 : Expr := (Expr.app e5297 e1)
private abbrev e5349 : Expr := (Expr.lam e5306 e276)
private abbrev e5350 : Expr := (Expr.app e5349 e522)
private abbrev e5351 : Expr := (Expr.proj 97 0 e522)
private abbrev e5308 : Expr := (Expr.app e325 e5)
private abbrev e5354 : Expr := (Expr.const 98 [Level.zero,Level.zero,Level.zero])
private abbrev e5355 : Expr := (Expr.app e5354 e7)
private abbrev e5356 : Expr := (Expr.app e5355 e7)
private abbrev e5357 : Expr := (Expr.app e5356 e7)
private abbrev e5358 : Expr := (Expr.const 95 [Level.zero])
private abbrev e5359 : Expr := (Expr.app e5358 e45)
private abbrev e5360 : Expr := (Expr.app e5359 e8)
private abbrev e5361 : Expr := (Expr.app e5360 e7)
private abbrev e5362 : Expr := (Expr.app e5361 e5)
private abbrev e5363 : Expr := (Expr.lam e8 e5362)
private abbrev e5364 : Expr := (Expr.lam e7 e5363)
private abbrev e5365 : Expr := (Expr.app e5357 e5364)
private abbrev e5366 : Expr := (Expr.lam e5308 e5365)
private abbrev e5367 : Expr := (Expr.lam e0 e5366)
private abbrev e5368 : Expr := (Expr.app e5367 e1)
private abbrev e5369 : Expr := (Expr.app e5368 e521)
private abbrev e5370 : Expr := (Expr.app e5354 e1)
private abbrev e5371 : Expr := (Expr.app e5370 e1)
private abbrev e5372 : Expr := (Expr.app e5371 e1)
private abbrev e5373 : Expr := (Expr.app e5358 e1)
private abbrev e5374 : Expr := (Expr.app e5373 e8)
private abbrev e5375 : Expr := (Expr.app e5374 e7)
private abbrev e5376 : Expr := (Expr.app e5375 e5)
private abbrev e5377 : Expr := (Expr.lam e1 e5376)
private abbrev e5378 : Expr := (Expr.lam e1 e5377)
private abbrev e5379 : Expr := (Expr.app e5372 e5378)
private abbrev e5380 : Expr := (Expr.lam e326 e5379)
private abbrev e5381 : Expr := (Expr.app e5380 e521)
private abbrev e5382 : Expr := (Expr.app e5373 e521)
private abbrev e5383 : Expr := (Expr.app e5382 e7)
private abbrev e5384 : Expr := (Expr.app e5383 e5)
private abbrev e5385 : Expr := (Expr.lam e1 e5384)
private abbrev e5386 : Expr := (Expr.lam e1 e5385)
private abbrev e5387 : Expr := (Expr.app e5372 e5386)
private abbrev e5394 : Expr := (Expr.lam e5308 e310)
private abbrev e5395 : Expr := (Expr.lam e0 e5394)
private abbrev e5396 : Expr := (Expr.app e5395 e1)
private abbrev e5397 : Expr := (Expr.app e5396 e521)
private abbrev e5400 : Expr := (Expr.lam e326 e310)
private abbrev e5401 : Expr := (Expr.app e5400 e521)
private abbrev e5402 : Expr := (Expr.proj 92 0 e521)
private abbrev e5415 : Expr := (Expr.pi e1 e0)
private abbrev e5416 : Expr := (Expr.app e437 e8)
private abbrev e5417 : Expr := (Expr.app e5416 e5)
private abbrev e5418 : Expr := (Expr.pi e5417 e360)
private abbrev e5419 : Expr := (Expr.pi e1 e5418)
private abbrev e5420 : Expr := (Expr.const 13 [(Level.succ Level.zero)])
private abbrev e5421 : Expr := (Expr.app e5420 e8)
private abbrev e5422 : Expr := (Expr.app e5421 e7)
private abbrev e5423 : Expr := (Expr.app e5422 e5)
private abbrev e5424 : Expr := (Expr.proj 7 0 e5423)
private abbrev e5425 : Expr := (Expr.lam e5419 e5424)
private abbrev e5426 : Expr := (Expr.lam e1 e5425)
private abbrev e5427 : Expr := (Expr.lam e5415 e5426)
private abbrev e5428 : Expr := (Expr.app e5427 e434)
private abbrev e5429 : Expr := (Expr.app e5428 e557)
private abbrev e5412 : Expr := (Expr.app e435 e557)
private abbrev e5430 : Expr := (Expr.app e5429 e514)
private abbrev e5413 : Expr := (Expr.app e5412 e514)
private abbrev e5432 : Expr := (Expr.app e434 e7)
private abbrev e5433 : Expr := (Expr.pi e439 e5432)
private abbrev e5434 : Expr := (Expr.pi e1 e5433)
private abbrev e5435 : Expr := (Expr.app e5420 e434)
private abbrev e5436 : Expr := (Expr.app e5435 e7)
private abbrev e5437 : Expr := (Expr.app e5436 e5)
private abbrev e5438 : Expr := (Expr.proj 7 0 e5437)
private abbrev e5439 : Expr := (Expr.lam e5434 e5438)
private abbrev e5440 : Expr := (Expr.lam e1 e5439)
private abbrev e5441 : Expr := (Expr.app e5440 e557)
private abbrev e5442 : Expr := (Expr.app e5435 e557)
private abbrev e5443 : Expr := (Expr.app e5442 e5)
private abbrev e5444 : Expr := (Expr.proj 7 0 e5443)
private abbrev e5445 : Expr := (Expr.lam e5434 e5444)
private abbrev e5446 : Expr := (Expr.app e5445 e514)
private abbrev e5447 : Expr := (Expr.app e5442 e514)
private abbrev e5448 : Expr := (Expr.proj 7 0 e5447)
private abbrev e5450 : Expr := (Expr.const 3 [(Level.succ Level.zero)])
private abbrev e5451 : Expr := (Expr.const 7 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5452 : Expr := (Expr.app e5451 e345)
private abbrev e5453 : Expr := (Expr.app e437 e45)
private abbrev e5454 : Expr := (Expr.app e5453 e5)
private abbrev e5455 : Expr := (Expr.app e5452 e5454)
private abbrev e5456 : Expr := (Expr.lam e1 e5455)
private abbrev e5457 : Expr := (Expr.app e5450 e5456)
private abbrev e5458 : Expr := (Expr.const 8 [(Level.succ Level.zero),(Level.succ Level.zero)])
private abbrev e5459 : Expr := (Expr.app e5458 e398)
private abbrev e5460 : Expr := (Expr.const 4 [(Level.succ Level.zero)])
private abbrev e5461 : Expr := (Expr.app e5459 e5460)
private abbrev e5462 : Expr := (Expr.const 5 [(Level.succ Level.zero)])
private abbrev e5463 : Expr := (Expr.app e340 e5462)
private abbrev e5464 : Expr := (Expr.app e5461 e5463)
private abbrev e5465 : Expr := (Expr.app e5464 e5462)
private abbrev e5466 : Expr := (Expr.app e5457 e5465)
private abbrev e5467 : Expr := (Expr.app e5458 e407)
private abbrev e5468 : Expr := (Expr.app e5451 e100)
private abbrev e5469 : Expr := (Expr.app e437 e50)
private abbrev e5470 : Expr := (Expr.app e5469 e7)
private abbrev e5471 : Expr := (Expr.app e5468 e5470)
private abbrev e5472 : Expr := (Expr.app e5467 e5471)
private abbrev e5473 : Expr := (Expr.app e5472 e415)
private abbrev e5474 : Expr := (Expr.app e5473 e5)
private abbrev e5475 : Expr := (Expr.lam e5455 e5474)
private abbrev e5476 : Expr := (Expr.lam e1 e5475)
private abbrev e5477 : Expr := (Expr.app e5466 e5476)
private abbrev e5478 : Expr := (Expr.app e5477 e7)
private abbrev e5479 : Expr := (Expr.lam e5419 e5478)
private abbrev e5480 : Expr := (Expr.lam e1 e5479)
private abbrev e5481 : Expr := (Expr.lam e5415 e5480)
private abbrev e5482 : Expr := (Expr.app e5481 e434)
private abbrev e5483 : Expr := (Expr.app e5482 e557)
private abbrev e5484 : Expr := (Expr.app e5483 e514)
private abbrev e5485 : Expr := (Expr.app e434 e5)
private abbrev e5486 : Expr := (Expr.app e5451 e5485)
private abbrev e5487 : Expr := (Expr.app e5486 e439)
private abbrev e5488 : Expr := (Expr.lam e1 e5487)
private abbrev e5489 : Expr := (Expr.app e5450 e5488)
private abbrev e5490 : Expr := (Expr.app e434 e339)
private abbrev e5491 : Expr := (Expr.app e5458 e5490)
private abbrev e5492 : Expr := (Expr.app e5491 e5460)
private abbrev e5493 : Expr := (Expr.app e5492 e5463)
private abbrev e5494 : Expr := (Expr.app e5493 e5462)
private abbrev e5495 : Expr := (Expr.app e5489 e5494)
private abbrev e5496 : Expr := (Expr.app e434 e40)
private abbrev e5497 : Expr := (Expr.app e5458 e5496)
private abbrev e5498 : Expr := (Expr.app e5451 e5432)
private abbrev e5499 : Expr := (Expr.app e438 e7)
private abbrev e5500 : Expr := (Expr.app e5498 e5499)
private abbrev e5501 : Expr := (Expr.app e5497 e5500)
private abbrev e5502 : Expr := (Expr.app e5501 e415)
private abbrev e5503 : Expr := (Expr.app e5502 e5)
private abbrev e5504 : Expr := (Expr.lam e5487 e5503)
private abbrev e5505 : Expr := (Expr.lam e1 e5504)
private abbrev e5506 : Expr := (Expr.app e5495 e5505)
private abbrev e5507 : Expr := (Expr.app e5506 e7)
private abbrev e5508 : Expr := (Expr.lam e5434 e5507)
private abbrev e5509 : Expr := (Expr.lam e1 e5508)
private abbrev e5510 : Expr := (Expr.app e5509 e557)
private abbrev e5511 : Expr := (Expr.app e5506 e557)
private abbrev e5512 : Expr := (Expr.lam e5434 e5511)
private abbrev e5513 : Expr := (Expr.app e5512 e514)
private abbrev e5514 : Expr := (Expr.app e514 e339)
private abbrev e5515 : Expr := (Expr.app e5514 e5462)
private abbrev e5516 : Expr := (Expr.app e5492 e5515)
private abbrev e5517 : Expr := (Expr.app e5516 e5462)
private abbrev e5518 : Expr := (Expr.app e5489 e5517)
private abbrev e5519 : Expr := (Expr.app e514 e40)
private abbrev e5520 : Expr := (Expr.app e5519 e5)
private abbrev e5521 : Expr := (Expr.app e5501 e5520)
private abbrev e5522 : Expr := (Expr.app e5521 e5)
private abbrev e5523 : Expr := (Expr.lam e5487 e5522)
private abbrev e5524 : Expr := (Expr.lam e1 e5523)
private abbrev e5525 : Expr := (Expr.app e5518 e5524)
private abbrev e5526 : Expr := (Expr.app e5525 e557)
private abbrev e5315 : Expr := (Expr.app e541 e7)
private abbrev e5316 : Expr := (Expr.app e5315 e5)
private abbrev e5527 : Expr := (Expr.lam e5316 e533)
private abbrev e5528 : Expr := (Expr.lam e1 e5527)
private abbrev e5529 : Expr := (Expr.lam e0 e5528)
private abbrev e5530 : Expr := (Expr.app e5529 e1)
private abbrev e5531 : Expr := (Expr.app e5530 e539)
private abbrev e5532 : Expr := (Expr.app e5531 e556)
private abbrev e5533 : Expr := (Expr.lam e543 e533)
private abbrev e5534 : Expr := (Expr.lam e1 e5533)
private abbrev e5535 : Expr := (Expr.app e5534 e539)
private abbrev e5322 : Expr := (Expr.app e542 e539)
private abbrev e5536 : Expr := (Expr.lam e5322 e533)
private abbrev e5537 : Expr := (Expr.app e5536 e556)
private abbrev e5538 : Expr := (Expr.proj 28 0 e556)
private abbrev e5539 : Expr := (Expr.app e554 e539)
private abbrev e5540 : Expr := (Expr.app e551 e539)
private abbrev e5541 : Expr := (Expr.app e5540 e539)
private abbrev e683 : Expr := (Expr.natLit 0)
private abbrev e5542 : Expr := (Expr.app e37 e683)
private abbrev e341 : Expr := (Expr.app e8 e5)
private abbrev e342 : Expr := (Expr.app e45 e40)
private abbrev e343 : Expr := (Expr.pi e341 e342)
private abbrev e344 : Expr := (Expr.pi e1 e343)
private abbrev e771 : Expr := (Expr.app e7 e5)
private abbrev e5543 : Expr := (Expr.app e5450 e45)
private abbrev e5545 : Expr := (Expr.app e5543 e8)
private abbrev e5547 : Expr := (Expr.app e5545 e7)
private abbrev e5549 : Expr := (Expr.app e5547 e5)
private abbrev e5551 : Expr := (Expr.app e771 e5549)
private abbrev e5553 : Expr := (Expr.lam e1 e5551)
private abbrev e5555 : Expr := (Expr.lam e344 e5553)
private abbrev e5557 : Expr := (Expr.lam e340 e5555)
private abbrev e5559 : Expr := (Expr.lam e5415 e5557)
private abbrev e5560 : Expr := (Expr.app e5559 e5488)
private abbrev e5561 : Expr := (Expr.app e5560 e5517)
private abbrev e5562 : Expr := (Expr.app e5561 e5524)
private abbrev e5563 : Expr := (Expr.app e5562 e683)
private abbrev e5564 : Expr := (Expr.app e5488 e339)
private abbrev e5565 : Expr := (Expr.app e5488 e5)
private abbrev e5566 : Expr := (Expr.app e5488 e40)
private abbrev e5567 : Expr := (Expr.pi e5565 e5566)
private abbrev e5568 : Expr := (Expr.pi e1 e5567)
private abbrev e5569 : Expr := (Expr.app e5489 e8)
private abbrev e5570 : Expr := (Expr.app e5569 e7)
private abbrev e5571 : Expr := (Expr.app e5570 e5)
private abbrev e5572 : Expr := (Expr.app e771 e5571)
private abbrev e5573 : Expr := (Expr.lam e1 e5572)
private abbrev e5574 : Expr := (Expr.lam e5568 e5573)
private abbrev e5575 : Expr := (Expr.lam e5564 e5574)
private abbrev e5576 : Expr := (Expr.app e5575 e5517)
private abbrev e5577 : Expr := (Expr.app e5518 e7)
private abbrev e5578 : Expr := (Expr.app e5577 e5)
private abbrev e5579 : Expr := (Expr.app e771 e5578)
private abbrev e5580 : Expr := (Expr.lam e1 e5579)
private abbrev e5581 : Expr := (Expr.lam e5568 e5580)
private abbrev e5582 : Expr := (Expr.app e5581 e5524)
private abbrev e5583 : Expr := (Expr.app e5524 e5)
private abbrev e5584 : Expr := (Expr.app e5525 e5)
private abbrev e5585 : Expr := (Expr.app e5583 e5584)
private abbrev e5586 : Expr := (Expr.lam e1 e5585)
private abbrev e5587 : Expr := (Expr.app e5586 e683)
private abbrev e5588 : Expr := (Expr.app e5524 e683)
private abbrev e5589 : Expr := (Expr.app e5525 e683)
private abbrev e5590 : Expr := (Expr.app e5588 e5589)
private abbrev e5591 : Expr := (Expr.app e434 e683)
private abbrev e5592 : Expr := (Expr.app e5451 e5591)
private abbrev e5593 : Expr := (Expr.app e438 e683)
private abbrev e5594 : Expr := (Expr.app e5592 e5593)
private abbrev e5595 : Expr := (Expr.app e434 e5542)
private abbrev e5596 : Expr := (Expr.app e5458 e5595)
private abbrev e5597 : Expr := (Expr.app e5596 e5594)
private abbrev e5598 : Expr := (Expr.app e514 e5542)
private abbrev e5599 : Expr := (Expr.app e5598 e5)
private abbrev e5600 : Expr := (Expr.app e5597 e5599)
private abbrev e5601 : Expr := (Expr.app e5600 e5)
private abbrev e5602 : Expr := (Expr.lam e5594 e5601)
private abbrev e5603 : Expr := (Expr.app e5602 e5589)
private abbrev e5604 : Expr := (Expr.app e5598 e5589)
private abbrev e5605 : Expr := (Expr.app e5597 e5604)
private abbrev e5606 : Expr := (Expr.app e5605 e5589)
private abbrev e5608 : Expr := (Expr.app e513 e5542)
private abbrev e5609 : Expr := (Expr.app e5608 e5589)
private abbrev e5611 : Expr := (Expr.app e438 e5542)
private abbrev e5612 : Expr := (Expr.app e496 e5542)
private abbrev e5613 : Expr := (Expr.app e5612 e500)
private abbrev e5614 : Expr := (Expr.app e5613 e508)
private abbrev e5615 : Expr := (Expr.app e5614 e7)
private abbrev e5616 : Expr := (Expr.lam e1 e5615)
private abbrev e5617 : Expr := (Expr.lam e5611 e5616)
private abbrev e5618 : Expr := (Expr.app e5617 e5589)
private abbrev e5619 : Expr := (Expr.app e5614 e5589)
private abbrev e5620 : Expr := (Expr.lam e1 e5619)
private abbrev e5627 : Expr := (Expr.pi e1 e5415)
private abbrev e1971 : Expr := (Expr.const 11 [(Level.succ Level.zero)])
private abbrev e5628 : Expr := (Expr.app e1971 e477)
private abbrev e5629 : Expr := (Expr.app e5628 e8)
private abbrev e5630 : Expr := (Expr.app e5629 e480)
private abbrev e5631 : Expr := (Expr.app e5630 e484)
private abbrev e5632 : Expr := (Expr.lam e448 e5631)
private abbrev e5633 : Expr := (Expr.lam e444 e5632)
private abbrev e5634 : Expr := (Expr.lam e1 e5633)
private abbrev e5635 : Expr := (Expr.lam e1 e5634)
private abbrev e5636 : Expr := (Expr.lam e5627 e5635)
private abbrev e5637 : Expr := (Expr.app e5636 e494)
private abbrev e5643 : Expr := (Expr.app e494 e5)
private abbrev e5644 : Expr := (Expr.app e5643 e339)
private abbrev e5645 : Expr := (Expr.pi e1 e5644)
private abbrev e5646 : Expr := (Expr.app e494 e7)
private abbrev e5647 : Expr := (Expr.app e5646 e445)
private abbrev e5648 : Expr := (Expr.pi e1 e5647)
private abbrev e5649 : Expr := (Expr.pi e1 e5648)
private abbrev e5650 : Expr := (Expr.app e494 e50)
private abbrev e5651 : Expr := (Expr.app e5650 e5)
private abbrev e5652 : Expr := (Expr.lam e1 e5651)
private abbrev e5653 : Expr := (Expr.app e1971 e5652)
private abbrev e5654 : Expr := (Expr.app e5653 e8)
private abbrev e5655 : Expr := (Expr.app e5654 e480)
private abbrev e5656 : Expr := (Expr.app e5655 e484)
private abbrev e5657 : Expr := (Expr.lam e5649 e5656)
private abbrev e5658 : Expr := (Expr.lam e5645 e5657)
private abbrev e5659 : Expr := (Expr.lam e1 e5658)
private abbrev e5660 : Expr := (Expr.lam e1 e5659)
private abbrev e5692 : Expr := (Expr.app e5543 e7)
private abbrev e5693 : Expr := (Expr.app e5692 e468)
private abbrev e5694 : Expr := (Expr.app e5693 e8)
private abbrev e5695 : Expr := (Expr.lam e458 e5694)
private abbrev e5696 : Expr := (Expr.lam e456 e5695)
private abbrev e5697 : Expr := (Expr.lam e1 e5696)
private abbrev e5698 : Expr := (Expr.lam e5415 e5697)
private abbrev e5776 : Expr := (Expr.lam e344 e7)
private abbrev e5777 : Expr := (Expr.lam e340 e5776)
private abbrev e5779 : Expr := (Expr.lam e5415 e5777)
private abbrev e5780 : Expr := (Expr.app e5779 e5488)
private abbrev e5781 : Expr := (Expr.app e5780 e5517)
private abbrev e5782 : Expr := (Expr.app e5781 e5524)
private abbrev e5783 : Expr := (Expr.lam e5568 e7)
private abbrev e5784 : Expr := (Expr.lam e5564 e5783)
private abbrev e5785 : Expr := (Expr.app e5784 e5517)
private abbrev e5786 : Expr := (Expr.lam e5568 e5517)
private abbrev e5787 : Expr := (Expr.app e5786 e5524)
private abbrev e5773 : Expr := (Expr.proj 7 0 e5589)
private abbrev e5789 : Expr := (Expr.app e513 e339)
private abbrev e5790 : Expr := (Expr.app e5789 e5462)
private abbrev e5792 : Expr := (Expr.app e496 e339)
private abbrev e5793 : Expr := (Expr.app e5792 e500)
private abbrev e5794 : Expr := (Expr.app e5793 e508)
private abbrev e5795 : Expr := (Expr.app e5794 e7)
private abbrev e5796 : Expr := (Expr.lam e1 e5795)
private abbrev e5797 : Expr := (Expr.lam e498 e5796)
private abbrev e5798 : Expr := (Expr.app e5797 e5462)
private abbrev e5799 : Expr := (Expr.app e5794 e5462)
private abbrev e5800 : Expr := (Expr.lam e1 e5799)
private abbrev e11438 : Expr := (Expr.app e1895 e5)
private abbrev e11439 : Expr := (Expr.pi e11438 e11)
private abbrev e11440 : Expr := (Expr.pi e0 e11439)
private abbrev e28 : Expr := (Expr.pi e1 e9)
private abbrev e29 : Expr := (Expr.pi e1 e28)
private abbrev e11441 : Expr := (Expr.pi e1896 e29)
private abbrev e11432 : Expr := (Expr.app e1909 e4964)
private abbrev e11456 : Expr := (Expr.lam e11438 e1890)
private abbrev e11457 : Expr := (Expr.lam e0 e11456)
private abbrev e11458 : Expr := (Expr.app e11457 e1)
private abbrev e11459 : Expr := (Expr.app e11458 e1908)
private abbrev e11460 : Expr := (Expr.app e11459 e4964)
private abbrev e11462 : Expr := (Expr.lam e1896 e1890)
private abbrev e11463 : Expr := (Expr.app e11462 e1908)
private abbrev e11464 : Expr := (Expr.proj 76 0 e1908)
private abbrev e11465 : Expr := (Expr.app e11464 e4964)
private abbrev e11469 : Expr := (Expr.app e1906 e4964)
private abbrev e18629 : Expr := (Expr.app e5339 e4964)
private abbrev e18582 : Expr := (Expr.app e523 e4964)
private abbrev e18630 : Expr := (Expr.app e18629 e557)
private abbrev e18583 : Expr := (Expr.app e18582 e557)
private abbrev e18631 : Expr := (Expr.app e5351 e4964)
private abbrev e18632 : Expr := (Expr.app e18631 e557)
private abbrev e18633 : Expr := (Expr.app e5386 e4964)
private abbrev e18634 : Expr := (Expr.app e5382 e4964)
private abbrev e18635 : Expr := (Expr.app e18634 e5)
private abbrev e18636 : Expr := (Expr.lam e1 e18635)
private abbrev e18637 : Expr := (Expr.app e18636 e557)
private abbrev e18638 : Expr := (Expr.app e18634 e557)
private abbrev e18639 : Expr := (Expr.app e5397 e4964)
private abbrev e18640 : Expr := (Expr.app e18639 e557)
private abbrev e18641 : Expr := (Expr.app e5402 e4964)
private abbrev e18642 : Expr := (Expr.app e18641 e557)
private abbrev e18643 : Expr := (Expr.app e519 e4964)
private abbrev e18644 : Expr := (Expr.app e18643 e557)
private abbrev e18647 : Expr := (Expr.app e515 e4964)
private abbrev e18648 : Expr := (Expr.lam e1 e18647)
private abbrev e18645 : Expr := (Expr.app e518 e4964)
private abbrev e18649 : Expr := (Expr.app e18648 e557)
private abbrev e18646 : Expr := (Expr.app e18645 e557)
private abbrev e18650 : Expr := (Expr.app e5413 e4964)
private abbrev e18651 : Expr := (Expr.app e5430 e4964)
private abbrev e18652 : Expr := (Expr.app e5448 e4964)
private abbrev e18653 : Expr := (Expr.app e5604 e4964)
private abbrev e18654 : Expr := (Expr.app e5609 e4964)
private abbrev e18655 : Expr := (Expr.app e5620 e4964)
private abbrev e18656 : Expr := (Expr.app e495 e4964)
private abbrev e18657 : Expr := (Expr.app e18656 e5542)
private abbrev e18658 : Expr := (Expr.app e18657 e500)
private abbrev e18659 : Expr := (Expr.app e18658 e508)
private abbrev e18660 : Expr := (Expr.app e18659 e5589)
private abbrev e18661 : Expr := (Expr.app e5637 e4964)
private abbrev e18662 : Expr := (Expr.app e18661 e5542)
private abbrev e18663 : Expr := (Expr.app e18662 e500)
private abbrev e18664 : Expr := (Expr.app e18663 e508)
private abbrev e18665 : Expr := (Expr.app e18664 e5589)
private abbrev e18666 : Expr := (Expr.app e5660 e4964)
private abbrev e18667 : Expr := (Expr.app e494 e4964)
private abbrev e18668 : Expr := (Expr.app e18667 e5)
private abbrev e18669 : Expr := (Expr.lam e1 e18668)
private abbrev e18670 : Expr := (Expr.app e1971 e18669)
private abbrev e18671 : Expr := (Expr.app e18670 e8)
private abbrev e18672 : Expr := (Expr.app e7 e4964)
private abbrev e18673 : Expr := (Expr.app e18671 e18672)
private abbrev e18674 : Expr := (Expr.app e18672 e5)
private abbrev e18675 : Expr := (Expr.lam e1 e18674)
private abbrev e18676 : Expr := (Expr.app e18673 e18675)
private abbrev e18677 : Expr := (Expr.lam e5649 e18676)
private abbrev e18678 : Expr := (Expr.lam e5645 e18677)
private abbrev e18679 : Expr := (Expr.lam e1 e18678)
private abbrev e18680 : Expr := (Expr.app e18679 e5542)
private abbrev e18681 : Expr := (Expr.app e18670 e5542)
private abbrev e18682 : Expr := (Expr.app e18681 e18672)
private abbrev e18683 : Expr := (Expr.app e18682 e18675)
private abbrev e18684 : Expr := (Expr.lam e5649 e18683)
private abbrev e18685 : Expr := (Expr.lam e5645 e18684)
private abbrev e18686 : Expr := (Expr.app e18685 e500)
private abbrev e18687 : Expr := (Expr.app e500 e4964)
private abbrev e18688 : Expr := (Expr.app e18681 e18687)
private abbrev e18689 : Expr := (Expr.app e18688 e18675)
private abbrev e18690 : Expr := (Expr.lam e5649 e18689)
private abbrev e18691 : Expr := (Expr.app e18690 e508)
private abbrev e18692 : Expr := (Expr.app e508 e4964)
private abbrev e18693 : Expr := (Expr.app e18692 e5)
private abbrev e18694 : Expr := (Expr.lam e1 e18693)
private abbrev e18695 : Expr := (Expr.app e18688 e18694)
private abbrev e18696 : Expr := (Expr.app e18695 e5589)
private abbrev e18697 : Expr := (Expr.app e5698 e18669)
private abbrev e18698 : Expr := (Expr.app e18697 e5542)
private abbrev e18699 : Expr := (Expr.app e18698 e18687)
private abbrev e18700 : Expr := (Expr.app e18699 e18694)
private abbrev e18701 : Expr := (Expr.app e18700 e5589)
private abbrev e18702 : Expr := (Expr.app e18669 e339)
private abbrev e18703 : Expr := (Expr.app e18669 e445)
private abbrev e18704 : Expr := (Expr.pi e1 e18703)
private abbrev e18705 : Expr := (Expr.app e5450 e18669)
private abbrev e18706 : Expr := (Expr.app e18705 e7)
private abbrev e18707 : Expr := (Expr.app e18669 e5)
private abbrev e18708 : Expr := (Expr.lam e18707 e90)
private abbrev e18709 : Expr := (Expr.lam e1 e18708)
private abbrev e18710 : Expr := (Expr.app e18706 e18709)
private abbrev e18711 : Expr := (Expr.app e18710 e8)
private abbrev e18712 : Expr := (Expr.lam e18704 e18711)
private abbrev e18713 : Expr := (Expr.lam e18702 e18712)
private abbrev e18714 : Expr := (Expr.lam e1 e18713)
private abbrev e18715 : Expr := (Expr.app e18714 e5542)
private abbrev e18716 : Expr := (Expr.app e18710 e5542)
private abbrev e18717 : Expr := (Expr.lam e18704 e18716)
private abbrev e18718 : Expr := (Expr.lam e18702 e18717)
private abbrev e18719 : Expr := (Expr.app e18718 e18687)
private abbrev e18720 : Expr := (Expr.app e18705 e18687)
private abbrev e18721 : Expr := (Expr.app e18720 e18709)
private abbrev e18722 : Expr := (Expr.app e18721 e5542)
private abbrev e18723 : Expr := (Expr.lam e18704 e18722)
private abbrev e18724 : Expr := (Expr.app e18723 e18694)
private abbrev e18725 : Expr := (Expr.app e18694 e7)
private abbrev e18726 : Expr := (Expr.lam e18707 e18725)
private abbrev e18727 : Expr := (Expr.lam e1 e18726)
private abbrev e18728 : Expr := (Expr.app e18720 e18727)
private abbrev e18729 : Expr := (Expr.app e18728 e5542)
private abbrev e18730 : Expr := (Expr.app e5559 e18669)
private abbrev e18731 : Expr := (Expr.app e18730 e18687)
private abbrev e18732 : Expr := (Expr.app e18731 e18727)
private abbrev e18733 : Expr := (Expr.app e18732 e683)
private abbrev e18734 : Expr := (Expr.app e18669 e40)
private abbrev e18735 : Expr := (Expr.pi e18707 e18734)
private abbrev e18736 : Expr := (Expr.pi e1 e18735)
private abbrev e18737 : Expr := (Expr.app e18705 e8)
private abbrev e18738 : Expr := (Expr.app e18737 e7)
private abbrev e18739 : Expr := (Expr.app e18738 e5)
private abbrev e18740 : Expr := (Expr.app e771 e18739)
private abbrev e18741 : Expr := (Expr.lam e1 e18740)
private abbrev e18742 : Expr := (Expr.lam e18736 e18741)
private abbrev e18743 : Expr := (Expr.lam e18702 e18742)
private abbrev e18744 : Expr := (Expr.app e18743 e18687)
private abbrev e18745 : Expr := (Expr.app e18720 e7)
private abbrev e18746 : Expr := (Expr.app e18745 e5)
private abbrev e18747 : Expr := (Expr.app e771 e18746)
private abbrev e18748 : Expr := (Expr.lam e1 e18747)
private abbrev e18749 : Expr := (Expr.lam e18736 e18748)
private abbrev e18750 : Expr := (Expr.app e18749 e18727)
private abbrev e18751 : Expr := (Expr.app e18727 e5)
private abbrev e18752 : Expr := (Expr.app e18728 e5)
private abbrev e18753 : Expr := (Expr.app e18751 e18752)
private abbrev e18754 : Expr := (Expr.lam e1 e18753)
private abbrev e18755 : Expr := (Expr.app e18754 e683)
private abbrev e18756 : Expr := (Expr.app e18727 e683)
private abbrev e18757 : Expr := (Expr.app e18728 e683)
private abbrev e18758 : Expr := (Expr.app e18756 e18757)
private abbrev e18759 : Expr := (Expr.app e18669 e683)
private abbrev e18760 : Expr := (Expr.app e18694 e683)
private abbrev e18761 : Expr := (Expr.lam e18759 e18760)
private abbrev e18762 : Expr := (Expr.app e18761 e18757)
private abbrev e18763 : Expr := (Expr.app e18692 e683)
private abbrev e9129 : Expr := (Expr.app e503 e4964)
private abbrev e18764 : Expr := (Expr.app e37 e9129)
private abbrev e18765 : Expr := (Expr.lam e502 e18764)
private abbrev e18766 : Expr := (Expr.lam e1 e18765)
private abbrev e18767 : Expr := (Expr.app e18766 e683)
private abbrev e18768 : Expr := (Expr.lam e5611 e18764)
private abbrev e18769 : Expr := (Expr.app e18768 e5589)
private abbrev e18770 : Expr := (Expr.app e5773 e4964)
private abbrev e18771 : Expr := (Expr.app e37 e18770)
private abbrev e18772 : Expr := (Expr.app e5515 e4964)
private abbrev e18773 : Expr := (Expr.app e5790 e4964)
private abbrev e18774 : Expr := (Expr.app e5800 e4964)
private abbrev e18775 : Expr := (Expr.app e18656 e339)
private abbrev e18776 : Expr := (Expr.app e18775 e500)
private abbrev e18777 : Expr := (Expr.app e18776 e508)
private abbrev e18778 : Expr := (Expr.app e18777 e5462)
private abbrev e18779 : Expr := (Expr.app e18661 e339)
private abbrev e18780 : Expr := (Expr.app e18779 e500)
private abbrev e18781 : Expr := (Expr.app e18780 e508)
private abbrev e18782 : Expr := (Expr.app e18781 e5462)
private abbrev e18783 : Expr := (Expr.app e18679 e339)
private abbrev e18784 : Expr := (Expr.app e18670 e339)
private abbrev e18785 : Expr := (Expr.app e18784 e18672)
private abbrev e18786 : Expr := (Expr.app e18785 e18675)
private abbrev e18787 : Expr := (Expr.lam e5649 e18786)
private abbrev e18788 : Expr := (Expr.lam e5645 e18787)
private abbrev e18789 : Expr := (Expr.app e18788 e500)
private abbrev e18790 : Expr := (Expr.app e18784 e18687)
private abbrev e18791 : Expr := (Expr.app e18790 e18675)
private abbrev e18792 : Expr := (Expr.lam e5649 e18791)
private abbrev e18793 : Expr := (Expr.app e18792 e508)
private abbrev e18794 : Expr := (Expr.app e18790 e18694)
private abbrev e18795 : Expr := (Expr.app e18794 e5462)
private abbrev e18796 : Expr := (Expr.app e18697 e339)
private abbrev e18797 : Expr := (Expr.app e18796 e18687)
private abbrev e18798 : Expr := (Expr.app e18797 e18694)
private abbrev e18799 : Expr := (Expr.app e18798 e5462)
private abbrev e18800 : Expr := (Expr.app e18714 e339)
private abbrev e18801 : Expr := (Expr.app e18710 e339)
private abbrev e18802 : Expr := (Expr.lam e18704 e18801)
private abbrev e18803 : Expr := (Expr.lam e18702 e18802)
private abbrev e18804 : Expr := (Expr.app e18803 e18687)
private abbrev e18805 : Expr := (Expr.app e18721 e339)
private abbrev e18806 : Expr := (Expr.lam e18704 e18805)
private abbrev e18807 : Expr := (Expr.app e18806 e18694)
private abbrev e18808 : Expr := (Expr.app e18728 e339)
private abbrev e18809 : Expr := (Expr.app e5779 e18669)
private abbrev e18810 : Expr := (Expr.app e18809 e18687)
private abbrev e18811 : Expr := (Expr.app e18810 e18727)
private abbrev e18812 : Expr := (Expr.lam e18736 e7)
private abbrev e18813 : Expr := (Expr.lam e18702 e18812)
private abbrev e18814 : Expr := (Expr.app e18813 e18687)
private abbrev e18815 : Expr := (Expr.lam e18736 e18687)
private abbrev e18816 : Expr := (Expr.app e18815 e18727)
private abbrev e18817 : Expr := (Expr.lam e498 e4964)
private abbrev e18818 : Expr := (Expr.app e18817 e5462)
private abbrev e21408 : Expr := (Expr.app e11460 e18583)
private abbrev e21404 : Expr := (Expr.app e11432 e18583)
private abbrev e21409 : Expr := (Expr.app e11465 e18583)
private abbrev e21410 : Expr := (Expr.app e11469 e18583)
private abbrev e21414 : Expr := (Expr.app e11432 e4967)
private abbrev e3755 : Expr := (Expr.app e3358 e445)
private abbrev e3756 : Expr := (Expr.pi e1 e3755)
private abbrev e3757 : Expr := (Expr.const 930 [])
private abbrev e21415 : Expr := (Expr.app e3757 e4964)
private abbrev e3758 : Expr := (Expr.app e3757 e5)
private abbrev e3759 : Expr := (Expr.lam e1 e3758)
private abbrev e21416 : Expr := (Expr.app e11460 e4967)
private abbrev e21417 : Expr := (Expr.app e11465 e4967)
private abbrev e21418 : Expr := (Expr.app e11469 e4967)

structure Reads (G : Context) : Prop where
  c1 : G.1.constType 0 0 e0 0
  c7 : G.1.constType 2 0 e36 0
  c16 : G.1.constType 100 3 e275 0
  c19 : G.1.constType 101 1 e292 0
  c22 : G.1.constType 95 1 e309 0
  c23 : G.1.constType 96 0 e326 0
  c25 : G.1.constType 50 0 e334 0
  c26 : G.1.constType 14 1 e376 0
  c32 : G.1.constType 13 1 e382 0
  c35 : G.1.constType 49 0 e441 0
  c36 : G.1.constType 12 1 e455 0
  c37 : G.1.constType 11 1 e462 0
  c38 : G.1.constType 31 1 e532 0
  c40 : G.1.constType 32 0 e544 0
  c96 : G.1.constType 79 1 e1889 0
  c98 : G.1.constType 80 0 e1896 0
  c156 : G.1.constType 930 0 e3752 0
  v16 : G.1.constValue 100 e280 0
  v19 : G.1.constValue 101 e322 0
  v22 : G.1.constValue 95 e312 0
  v23 : G.1.constValue 96 e520 0
  v25 : G.1.constValue 50 e518 0
  v26 : G.1.constValue 14 e432 0
  v32 : G.1.constValue 13 e424 0
  v35 : G.1.constValue 49 e513 0
  v36 : G.1.constValue 12 e490 0
  v37 : G.1.constValue 11 e474 0
  v38 : G.1.constValue 31 e536 0
  v40 : G.1.constValue 32 e554 0
  v96 : G.1.constValue 79 e1892 0
  v98 : G.1.constValue 80 e1907 0
  plain16 : G.1.natOpClass 100 = 0
  elim16 : G.1.eliminator 100 = false
  plain19 : G.1.natOpClass 101 = 0
  elim19 : G.1.eliminator 101 = false
  plain22 : G.1.natOpClass 95 = 0
  elim22 : G.1.eliminator 95 = false
  plain23 : G.1.natOpClass 96 = 0
  elim23 : G.1.eliminator 96 = false
  plain26 : G.1.natOpClass 14 = 0
  elim26 : G.1.eliminator 14 = false
  plain32 : G.1.natOpClass 13 = 0
  elim32 : G.1.eliminator 13 = false
  plain35 : G.1.natOpClass 49 = 0
  elim35 : G.1.eliminator 49 = false
  plain36 : G.1.natOpClass 12 = 0
  elim36 : G.1.eliminator 12 = false
  plain37 : G.1.natOpClass 11 = 0
  elim37 : G.1.eliminator 11 = false
  plain38 : G.1.natOpClass 31 = 0
  elim38 : G.1.eliminator 31 = false
  plain40 : G.1.natOpClass 32 = 0
  elim40 : G.1.eliminator 32 = false
  plain96 : G.1.natOpClass 79 = 0
  elim96 : G.1.eliminator 79 = false
  plain98 : G.1.natOpClass 80 = 0
  elim98 : G.1.eliminator 80 = false
  plain100 : G.1.natOpClass 70 = 0
  elim100 : G.1.eliminator 70 = false
  add : NatWitnessAdd.Slots G
  hadd : NatWitnessHAdd.Slots G
  lt : NatWitnessLT.Slots G
  ofnat : NatWitnessOfNat.Slots G
  pprod : WitnessPProd.Slots G
  literals : NaturalLiteral.NatColumns G.1
  recf : NatAddGo.RecFacts G
  zerof : NatAddGo.ZeroFacts G
  class7 : G.1.natOpClass 2 = 15
  class25 : G.1.natOpClass 50 = 1
  class100 : G.1.natOpClass 70 = 0

private theorem h1 (s : Reads G) : Core.Check G.1 G.2 e1 e0 :=
  baseFull (.check_const 0 0 0 [] e0 e0 rfl s.c1 (by lv) ⟨by decide, by decide⟩)

private theorem h56 (s : Reads G) : Core.Check G.1 G.2 e4964 e1 :=
  baseFull (.check_fvar 0 e1 ⟨by decide, by decide⟩)

private theorem h64 (s : Reads G) : Core.Check G.1 G.2 e37 e36 :=
  baseFull (.check_const 2 0 0 [] e36 e36 rfl s.c7 (by lv) ⟨by decide, by decide⟩)

private theorem h65 (s : Reads G) : Core.Check G.1 G.2 e4967 e1 :=
  baseFull (.check_app e37 e4964 e36 e1 e1 e1 e1 (h64 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e1 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1025 (s : Reads G) : Core.Red G.1 G.2 e281 e5335 :=
  baseFull (.red_delta 100 3 0 [Level.zero,Level.zero,Level.zero] e280 e275 e5335 rfl s.plain16 s.elim16 s.v16 s.c16 (by lv) ⟨by decide, by decide⟩)

private theorem h1026 (s : Reads G) : Core.Red G.1 G.2 e282 e5336 :=
  baseFull (.red_app e281 e5335 e1 (h1025 s) ⟨by decide, by decide⟩)

private theorem h1027 (s : Reads G) : Core.Red G.1 G.2 e283 e5337 :=
  baseFull (.red_app e282 e5336 e1 (h1026 s) ⟨by decide, by decide⟩)

private theorem h1028 (s : Reads G) : Core.Red G.1 G.2 e284 e5338 :=
  baseFull (.red_app e283 e5337 e1 (h1027 s) ⟨by decide, by decide⟩)

private theorem h1029 (s : Reads G) : Core.Red G.1 G.2 e523 e5339 :=
  baseFull (.red_app e284 e5338 e522 (h1028 s) ⟨by decide, by decide⟩)

private theorem h1036 (s : Reads G) : Core.Red G.1 G.2 e5336 e5344 :=
  baseFull (.red_beta e0 e5334 e1 e5344 (by exact plugCorrect [e1] rfl e5334 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1037 (s : Reads G) : Core.Red G.1 G.2 e5337 e5345 :=
  baseFull (.red_app e5336 e5344 e1 (h1036 s) ⟨by decide, by decide⟩)

private theorem h1041 (s : Reads G) : Core.Red G.1 G.2 e5345 e5347 :=
  baseFull (.red_beta e0 e5343 e1 e5347 (by exact plugCorrect [e1] rfl e5343 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1042 (s : Reads G) : Core.Red G.1 G.2 e5337 e5347 :=
  baseFull (.red_trans e5337 e5345 e5347 (h1037 s) (h1041 s) ⟨by decide, by decide⟩)

private theorem h1043 (s : Reads G) : Core.Red G.1 G.2 e5338 e5348 :=
  baseFull (.red_app e5337 e5347 e1 (h1042 s) ⟨by decide, by decide⟩)

private theorem h1046 (s : Reads G) : Core.Red G.1 G.2 e5348 e5349 :=
  baseFull (.red_beta e5281 e5346 e1 e5349 (by exact plugCorrect [e1] rfl e5346 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1047 (s : Reads G) : Core.Red G.1 G.2 e5338 e5349 :=
  baseFull (.red_trans e5338 e5348 e5349 (h1043 s) (h1046 s) ⟨by decide, by decide⟩)

private theorem h1048 (s : Reads G) : Core.Red G.1 G.2 e5339 e5350 :=
  baseFull (.red_app e5338 e5349 e522 (h1047 s) ⟨by decide, by decide⟩)

private theorem h1052 (s : Reads G) : Core.Red G.1 G.2 e5350 e5351 :=
  baseFull (.red_beta e5306 e276 e522 e5351 (by exact plugCorrect [e522] rfl e276 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1053 (s : Reads G) : Core.Red G.1 G.2 e5339 e5351 :=
  baseFull (.red_trans e5339 e5350 e5351 (h1048 s) (h1052 s) ⟨by decide, by decide⟩)

private theorem h1071 (s : Reads G) : Core.Red G.1 G.2 e323 e5367 :=
  baseFull (.red_delta 101 1 0 [Level.zero] e322 e292 e5367 rfl s.plain19 s.elim19 s.v19 s.c19 (by lv) ⟨by decide, by decide⟩)

private theorem h1072 (s : Reads G) : Core.Red G.1 G.2 e324 e5368 :=
  baseFull (.red_app e323 e5367 e1 (h1071 s) ⟨by decide, by decide⟩)

private theorem h1073 (s : Reads G) : Core.Red G.1 G.2 e522 e5369 :=
  baseFull (.red_app e324 e5368 e521 (h1072 s) ⟨by decide, by decide⟩)

private theorem h1090 (s : Reads G) : Core.Red G.1 G.2 e5368 e5380 :=
  baseFull (.red_beta e0 e5366 e1 e5380 (by exact plugCorrect [e1] rfl e5366 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1091 (s : Reads G) : Core.Red G.1 G.2 e5369 e5381 :=
  baseFull (.red_app e5368 e5380 e521 (h1090 s) ⟨by decide, by decide⟩)

private theorem h1106 (s : Reads G) : Core.Red G.1 G.2 e5381 e5387 :=
  baseFull (.red_beta e326 e5379 e521 e5387 (by exact plugCorrect [e521] rfl e5379 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1107 (s : Reads G) : Core.Red G.1 G.2 e5369 e5387 :=
  baseFull (.red_trans e5369 e5381 e5387 (h1091 s) (h1106 s) ⟨by decide, by decide⟩)

private theorem h1108 (s : Reads G) : Core.Red G.1 G.2 e522 e5387 :=
  baseFull (.red_trans e522 e5369 e5387 (h1073 s) (h1107 s) ⟨by decide, by decide⟩)

private theorem h1116 (s : Reads G) : Core.Red G.1 G.2 e5351 e5386 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 97 0 e522 e5387 e5386 (.inr (h1108 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨98,3,1,0,0,[Level.zero,Level.zero,Level.zero],[e1,e1,e1,e5386],s.hadd.fields,by decide,s.hadd.parent,IotaWitness.spine 98 [Level.zero,Level.zero,Level.zero] [e1,e1,e1,e5386],getOfLookup rfl,⟨rfl,⟨0,s.hadd.data⟩,rfl,s.hadd.universes.symm⟩⟩

private theorem h1134 (s : Reads G) : Core.Red G.1 G.2 e5358 e5395 :=
  baseFull (.red_delta 95 1 0 [Level.zero] e312 e309 e5395 rfl s.plain22 s.elim22 s.v22 s.c22 (by lv) ⟨by decide, by decide⟩)

private theorem h1135 (s : Reads G) : Core.Red G.1 G.2 e5373 e5396 :=
  baseFull (.red_app e5358 e5395 e1 (h1134 s) ⟨by decide, by decide⟩)

private theorem h1136 (s : Reads G) : Core.Red G.1 G.2 e5382 e5397 :=
  baseFull (.red_app e5373 e5396 e521 (h1135 s) ⟨by decide, by decide⟩)

private theorem h1141 (s : Reads G) : Core.Red G.1 G.2 e5396 e5400 :=
  baseFull (.red_beta e0 e5394 e1 e5400 (by exact plugCorrect [e1] rfl e5394 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1142 (s : Reads G) : Core.Red G.1 G.2 e5397 e5401 :=
  baseFull (.red_app e5396 e5400 e521 (h1141 s) ⟨by decide, by decide⟩)

private theorem h1145 (s : Reads G) : Core.Red G.1 G.2 e5401 e5402 :=
  baseFull (.red_beta e326 e310 e521 e5402 (by exact plugCorrect [e521] rfl e310 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1146 (s : Reads G) : Core.Red G.1 G.2 e5397 e5402 :=
  baseFull (.red_trans e5397 e5401 e5402 (h1142 s) (h1145 s) ⟨by decide, by decide⟩)

private theorem h1150 (s : Reads G) : Core.Red G.1 G.2 e521 e520 :=
  baseFull (.red_delta 96 0 0 [] e520 e326 e520 rfl s.plain23 s.elim23 s.v23 s.c23 (by lv) ⟨by decide, by decide⟩)

private theorem h1156 (s : Reads G) : Core.Red G.1 G.2 e5402 e519 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 92 0 e521 e520 e519 (.inr (h1150 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨93,1,1,0,0,[Level.zero],[e1,e519],s.add.fields,by decide,s.add.parent,IotaWitness.spine 93 [Level.zero] [e1,e519],getOfLookup rfl,⟨rfl,⟨0,s.add.data⟩,rfl,s.add.universes.symm⟩⟩

private theorem h1203 (s : Reads G) : Core.Red G.1 G.2 e433 e5427 :=
  baseFull (.red_delta 14 1 0 [(Level.succ Level.zero)] e432 e376 e5427 rfl s.plain26 s.elim26 s.v26 s.c26 (by lv) ⟨by decide, by decide⟩)

private theorem h1204 (s : Reads G) : Core.Red G.1 G.2 e435 e5428 :=
  baseFull (.red_app e433 e5427 e434 (h1203 s) ⟨by decide, by decide⟩)

private theorem h1205 (s : Reads G) : Core.Red G.1 G.2 e5412 e5429 :=
  baseFull (.red_app e435 e5428 e557 (h1204 s) ⟨by decide, by decide⟩)

private theorem h1206 (s : Reads G) : Core.Red G.1 G.2 e5413 e5430 :=
  baseFull (.red_app e5412 e5429 e514 (h1205 s) ⟨by decide, by decide⟩)

private theorem h1229 (s : Reads G) : Core.Red G.1 G.2 e5428 e5440 :=
  baseFull (.red_beta e5415 e5426 e434 e5440 (by exact plugCorrect [e434] rfl e5426 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1230 (s : Reads G) : Core.Red G.1 G.2 e5429 e5441 :=
  baseFull (.red_app e5428 e5440 e557 (h1229 s) ⟨by decide, by decide⟩)

private theorem h1239 (s : Reads G) : Core.Red G.1 G.2 e5441 e5445 :=
  baseFull (.red_beta e1 e5439 e557 e5445 (by exact plugCorrect [e557] rfl e5439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1240 (s : Reads G) : Core.Red G.1 G.2 e5429 e5445 :=
  baseFull (.red_trans e5429 e5441 e5445 (h1230 s) (h1239 s) ⟨by decide, by decide⟩)

private theorem h1241 (s : Reads G) : Core.Red G.1 G.2 e5430 e5446 :=
  baseFull (.red_app e5429 e5445 e514 (h1240 s) ⟨by decide, by decide⟩)

private theorem h1247 (s : Reads G) : Core.Red G.1 G.2 e5446 e5448 :=
  baseFull (.red_beta e5434 e5444 e514 e5448 (by exact plugCorrect [e514] rfl e5444 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1248 (s : Reads G) : Core.Red G.1 G.2 e5430 e5448 :=
  baseFull (.red_trans e5430 e5446 e5448 (h1241 s) (h1247 s) ⟨by decide, by decide⟩)

private theorem h1294 (s : Reads G) : Core.Red G.1 G.2 e5420 e5481 :=
  baseFull (.red_delta 13 1 0 [(Level.succ Level.zero)] e424 e382 e5481 rfl s.plain32 s.elim32 s.v32 s.c32 (by lv) ⟨by decide, by decide⟩)

private theorem h1295 (s : Reads G) : Core.Red G.1 G.2 e5435 e5482 :=
  baseFull (.red_app e5420 e5481 e434 (h1294 s) ⟨by decide, by decide⟩)

private theorem h1296 (s : Reads G) : Core.Red G.1 G.2 e5442 e5483 :=
  baseFull (.red_app e5435 e5482 e557 (h1295 s) ⟨by decide, by decide⟩)

private theorem h1297 (s : Reads G) : Core.Red G.1 G.2 e5447 e5484 :=
  baseFull (.red_app e5442 e5483 e514 (h1296 s) ⟨by decide, by decide⟩)

private theorem h1345 (s : Reads G) : Core.Red G.1 G.2 e5482 e5509 :=
  baseFull (.red_beta e5415 e5480 e434 e5509 (by exact plugCorrect [e434] rfl e5480 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1346 (s : Reads G) : Core.Red G.1 G.2 e5483 e5510 :=
  baseFull (.red_app e5482 e5509 e557 (h1345 s) ⟨by decide, by decide⟩)

private theorem h1350 (s : Reads G) : Core.Red G.1 G.2 e5510 e5512 :=
  baseFull (.red_beta e1 e5508 e557 e5512 (by exact plugCorrect [e557] rfl e5508 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1351 (s : Reads G) : Core.Red G.1 G.2 e5483 e5512 :=
  baseFull (.red_trans e5483 e5510 e5512 (h1346 s) (h1350 s) ⟨by decide, by decide⟩)

private theorem h1352 (s : Reads G) : Core.Red G.1 G.2 e5484 e5513 :=
  baseFull (.red_app e5483 e5512 e514 (h1351 s) ⟨by decide, by decide⟩)

private theorem h1377 (s : Reads G) : Core.Red G.1 G.2 e5513 e5526 :=
  baseFull (.red_beta e5434 e5511 e514 e5526 (by exact plugCorrect [e514] rfl e5511 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1382 (s : Reads G) : Core.Red G.1 G.2 e537 e5529 :=
  baseFull (.red_delta 31 1 0 [Level.zero] e536 e532 e5529 rfl s.plain38 s.elim38 s.v38 s.c38 (by lv) ⟨by decide, by decide⟩)

private theorem h1383 (s : Reads G) : Core.Red G.1 G.2 e538 e5530 :=
  baseFull (.red_app e537 e5529 e1 (h1382 s) ⟨by decide, by decide⟩)

private theorem h1384 (s : Reads G) : Core.Red G.1 G.2 e540 e5531 :=
  baseFull (.red_app e538 e5530 e539 (h1383 s) ⟨by decide, by decide⟩)

private theorem h1385 (s : Reads G) : Core.Red G.1 G.2 e557 e5532 :=
  baseFull (.red_app e540 e5531 e556 (h1384 s) ⟨by decide, by decide⟩)

private theorem h1389 (s : Reads G) : Core.Red G.1 G.2 e5530 e5534 :=
  baseFull (.red_beta e0 e5528 e1 e5534 (by exact plugCorrect [e1] rfl e5528 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1390 (s : Reads G) : Core.Red G.1 G.2 e5531 e5535 :=
  baseFull (.red_app e5530 e5534 e539 (h1389 s) ⟨by decide, by decide⟩)

private theorem h1393 (s : Reads G) : Core.Red G.1 G.2 e5535 e5536 :=
  baseFull (.red_beta e1 e5533 e539 e5536 (by exact plugCorrect [e539] rfl e5533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1394 (s : Reads G) : Core.Red G.1 G.2 e5531 e5536 :=
  baseFull (.red_trans e5531 e5535 e5536 (h1390 s) (h1393 s) ⟨by decide, by decide⟩)

private theorem h1395 (s : Reads G) : Core.Red G.1 G.2 e5532 e5537 :=
  baseFull (.red_app e5531 e5536 e556 (h1394 s) ⟨by decide, by decide⟩)

private theorem h1399 (s : Reads G) : Core.Red G.1 G.2 e5537 e5538 :=
  baseFull (.red_beta e5322 e533 e556 e5538 (by exact plugCorrect [e556] rfl e533 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1401 (s : Reads G) : Core.Red G.1 G.2 e555 e554 :=
  baseFull (.red_delta 32 0 0 [] e554 e544 e554 rfl s.plain40 s.elim40 s.v40 s.c40 (by lv) ⟨by decide, by decide⟩)

private theorem h1402 (s : Reads G) : Core.Red G.1 G.2 e556 e5539 :=
  baseFull (.red_app e555 e554 e539 (h1401 s) ⟨by decide, by decide⟩)

private theorem h1406 (s : Reads G) : Core.Red G.1 G.2 e5539 e5541 :=
  baseFull (.red_beta e1 e553 e539 e5541 (by exact plugCorrect [e539] rfl e553 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1407 (s : Reads G) : Core.Red G.1 G.2 e556 e5541 :=
  baseFull (.red_trans e556 e5539 e5541 (h1402 s) (h1406 s) ⟨by decide, by decide⟩)

private theorem h1414 (s : Reads G) : Core.Red G.1 G.2 e5538 e539 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 28 0 e556 e5541 e539 (.inr (h1407 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨29,2,1,0,0,[Level.zero],[e1,e539,e539],s.ofnat.fields,by decide,s.ofnat.parent,IotaWitness.spine 29 [Level.zero] [e1,e539,e539],getOfLookup rfl,⟨rfl,⟨0,s.ofnat.data⟩,rfl,s.ofnat.universes.symm⟩⟩

private theorem h1415 (s : Reads G) : Core.Red G.1 G.2 e5537 e539 :=
  baseFull (.red_trans e5537 e5538 e539 (h1399 s) (h1414 s) ⟨by decide, by decide⟩)

private theorem h1416 (s : Reads G) : Core.Red G.1 G.2 e5532 e539 :=
  baseFull (.red_trans e5532 e5537 e539 (h1395 s) (h1415 s) ⟨by decide, by decide⟩)

private theorem h1417 (s : Reads G) : Core.Red G.1 G.2 e557 e539 :=
  baseFull (.red_trans e557 e5532 e539 (h1385 s) (h1416 s) ⟨by decide, by decide⟩)

private theorem h1420 (s : Reads G) : Core.Red G.1 G.2 e539 e5542 :=
  NaturalLiteral.succLawOne s.literals

private theorem h1421 (s : Reads G) : Core.Red G.1 G.2 e557 e5542 :=
  baseFull (.red_trans e557 e539 e5542 (h1417 s) (h1420 s) ⟨by decide, by decide⟩)

private theorem h1452 (s : Reads G) : Core.Red G.1 G.2 e5542 e539 :=
  NaturalLiteral.packOne s.literals

private theorem h1453 (s : Reads G) : Core.Recursive.NatSafe (Core.Recursive.Full G.1 G.2) e5542 e539 :=
  baseFull (.nat_safe_red e5542 e539 (h1452 s) ⟨by decide, by decide⟩)

private theorem h1463 (s : Reads G) : Core.Red G.1 G.2 e5526 e5563 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e557) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1421 s)) (h1453 s)

private theorem h1491 (s : Reads G) : Core.Red G.1 G.2 e5560 e5575 :=
  baseFull (.red_beta e5415 e5557 e5488 e5575 (by exact plugCorrect [e5488] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1492 (s : Reads G) : Core.Red G.1 G.2 e5561 e5576 :=
  baseFull (.red_app e5560 e5575 e5517 (h1491 s) ⟨by decide, by decide⟩)

private theorem h1507 (s : Reads G) : Core.Red G.1 G.2 e5576 e5581 :=
  baseFull (.red_beta e5564 e5574 e5517 e5581 (by exact plugCorrect [e5517] rfl e5574 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1508 (s : Reads G) : Core.Red G.1 G.2 e5561 e5581 :=
  baseFull (.red_trans e5561 e5576 e5581 (h1492 s) (h1507 s) ⟨by decide, by decide⟩)

private theorem h1509 (s : Reads G) : Core.Red G.1 G.2 e5562 e5582 :=
  baseFull (.red_app e5561 e5581 e5524 (h1508 s) ⟨by decide, by decide⟩)

private theorem h1520 (s : Reads G) : Core.Red G.1 G.2 e5582 e5586 :=
  baseFull (.red_beta e5568 e5580 e5524 e5586 (by exact plugCorrect [e5524] rfl e5580 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1521 (s : Reads G) : Core.Red G.1 G.2 e5562 e5586 :=
  baseFull (.red_trans e5562 e5582 e5586 (h1509 s) (h1520 s) ⟨by decide, by decide⟩)

private theorem h1522 (s : Reads G) : Core.Red G.1 G.2 e5563 e5587 :=
  baseFull (.red_app e5562 e5586 e683 (h1521 s) ⟨by decide, by decide⟩)

private theorem h1530 (s : Reads G) : Core.Red G.1 G.2 e5587 e5590 :=
  baseFull (.red_beta e1 e5585 e683 e5590 (by exact plugCorrect [e683] rfl e5585 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1559 (s : Reads G) : Core.Red G.1 G.2 e5588 e5602 :=
  baseFull (.red_beta e1 e5523 e683 e5602 (by exact plugCorrect [e683] rfl e5523 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1560 (s : Reads G) : Core.Red G.1 G.2 e5590 e5603 :=
  baseFull (.red_app e5588 e5602 e5589 (h1559 s) ⟨by decide, by decide⟩)

private theorem h1568 (s : Reads G) : Core.Red G.1 G.2 e5603 e5606 :=
  baseFull (.red_beta e5594 e5601 e5589 e5606 (by exact plugCorrect [e5589] rfl e5601 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1569 (s : Reads G) : Core.Red G.1 G.2 e5590 e5606 :=
  baseFull (.red_trans e5590 e5603 e5606 (h1560 s) (h1568 s) ⟨by decide, by decide⟩)

private theorem h1570 (s : Reads G) : Core.Red G.1 G.2 e5587 e5606 :=
  baseFull (.red_trans e5587 e5590 e5606 (h1530 s) (h1569 s) ⟨by decide, by decide⟩)

private theorem h1571 (s : Reads G) : Core.Red G.1 G.2 e5563 e5606 :=
  baseFull (.red_trans e5563 e5587 e5606 (h1522 s) (h1570 s) ⟨by decide, by decide⟩)

private theorem h1572 (s : Reads G) : Core.Red G.1 G.2 e5526 e5606 :=
  baseFull (.red_trans e5526 e5563 e5606 (h1463 s) (h1571 s) ⟨by decide, by decide⟩)

private theorem h1573 (s : Reads G) : Core.Red G.1 G.2 e5513 e5606 :=
  baseFull (.red_trans e5513 e5526 e5606 (h1377 s) (h1572 s) ⟨by decide, by decide⟩)

private theorem h1574 (s : Reads G) : Core.Red G.1 G.2 e5484 e5606 :=
  baseFull (.red_trans e5484 e5513 e5606 (h1352 s) (h1573 s) ⟨by decide, by decide⟩)

private theorem h1575 (s : Reads G) : Core.Red G.1 G.2 e5447 e5606 :=
  baseFull (.red_trans e5447 e5484 e5606 (h1297 s) (h1574 s) ⟨by decide, by decide⟩)

private theorem h1584 (s : Reads G) : Core.Red G.1 G.2 e5448 e5604 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5447 e5606 e5604 (.inr (h1575 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5595,e5594,e5604,e5589],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5595,e5594,e5604,e5589],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1587 (s : Reads G) : Core.Red G.1 G.2 e514 e513 :=
  baseFull (.red_delta 49 0 0 [] e513 e441 e513 rfl s.plain35 s.elim35 s.v35 s.c35 (by lv) ⟨by decide, by decide⟩)

private theorem h1588 (s : Reads G) : Core.Red G.1 G.2 e5598 e5608 :=
  baseFull (.red_app e514 e513 e5542 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1589 (s : Reads G) : Core.Red G.1 G.2 e5604 e5609 :=
  baseFull (.red_app e5598 e5608 e5589 (h1588 s) ⟨by decide, by decide⟩)

private theorem h1607 (s : Reads G) : Core.Red G.1 G.2 e5608 e5617 :=
  baseFull (.red_beta e1 e512 e5542 e5617 (by exact plugCorrect [e5542] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1608 (s : Reads G) : Core.Red G.1 G.2 e5609 e5618 :=
  baseFull (.red_app e5608 e5617 e5589 (h1607 s) ⟨by decide, by decide⟩)

private theorem h1614 (s : Reads G) : Core.Red G.1 G.2 e5618 e5620 :=
  baseFull (.red_beta e5611 e5616 e5589 e5620 (by exact plugCorrect [e5589] rfl e5616 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1615 (s : Reads G) : Core.Red G.1 G.2 e5609 e5620 :=
  baseFull (.red_trans e5609 e5618 e5620 (h1608 s) (h1614 s) ⟨by decide, by decide⟩)

private theorem h1645 (s : Reads G) : Core.Red G.1 G.2 e491 e5636 :=
  baseFull (.red_delta 12 1 0 [(Level.succ Level.zero)] e490 e455 e5636 rfl s.plain36 s.elim36 s.v36 s.c36 (by lv) ⟨by decide, by decide⟩)

private theorem h1646 (s : Reads G) : Core.Red G.1 G.2 e495 e5637 :=
  baseFull (.red_app e491 e5636 e494 (h1645 s) ⟨by decide, by decide⟩)

private theorem h1688 (s : Reads G) : Core.Red G.1 G.2 e5637 e5660 :=
  baseFull (.red_beta e5627 e5635 e494 e5660 (by exact plugCorrect [e494] rfl e5635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1765 (s : Reads G) : Core.Red G.1 G.2 e1971 e5698 :=
  baseFull (.red_delta 11 1 0 [(Level.succ Level.zero)] e474 e462 e5698 rfl s.plain37 s.elim37 s.v37 s.c37 (by lv) ⟨by decide, by decide⟩)

private theorem h1948 (s : Reads G) : Core.Red G.1 G.2 e683 e339 :=
  NaturalLiteral.zeroLaw s.literals

private theorem h1960 (s : Reads G) : Core.Red G.1 G.2 e5589 e5782 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e5488) (z := e5517) (s := e5524) (mj := e683) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inr (h1948 s))

private theorem h1964 (s : Reads G) : Core.Red G.1 G.2 e5780 e5784 :=
  baseFull (.red_beta e5415 e5777 e5488 e5784 (by exact plugCorrect [e5488] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1965 (s : Reads G) : Core.Red G.1 G.2 e5781 e5785 :=
  baseFull (.red_app e5780 e5784 e5517 (h1964 s) ⟨by decide, by decide⟩)

private theorem h1968 (s : Reads G) : Core.Red G.1 G.2 e5785 e5786 :=
  baseFull (.red_beta e5564 e5783 e5517 e5786 (by exact plugCorrect [e5517] rfl e5783 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1969 (s : Reads G) : Core.Red G.1 G.2 e5781 e5786 :=
  baseFull (.red_trans e5781 e5785 e5786 (h1965 s) (h1968 s) ⟨by decide, by decide⟩)

private theorem h1970 (s : Reads G) : Core.Red G.1 G.2 e5782 e5787 :=
  baseFull (.red_app e5781 e5786 e5524 (h1969 s) ⟨by decide, by decide⟩)

private theorem h1972 (s : Reads G) : Core.Red G.1 G.2 e5787 e5517 :=
  baseFull (.red_beta e5568 e5517 e5524 e5517 (by exact plugCorrect [e5524] rfl e5517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h1973 (s : Reads G) : Core.Red G.1 G.2 e5782 e5517 :=
  baseFull (.red_trans e5782 e5787 e5517 (h1970 s) (h1972 s) ⟨by decide, by decide⟩)

private theorem h1974 (s : Reads G) : Core.Red G.1 G.2 e5589 e5517 :=
  baseFull (.red_trans e5589 e5782 e5517 (h1960 s) (h1973 s) ⟨by decide, by decide⟩)

private theorem h1981 (s : Reads G) : Core.Red G.1 G.2 e5773 e5515 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 7 0 e5589 e5517 e5515 (.inr (h1974 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨8,2,2,0,0,[(Level.succ Level.zero),(Level.succ Level.zero)],[e5490,e5460,e5515,e5462],s.pprod.fields,by decide,s.pprod.parent,IotaWitness.spine 8 [(Level.succ Level.zero),(Level.succ Level.zero)] [e5490,e5460,e5515,e5462],getOfLookup rfl,⟨rfl,⟨0,s.pprod.ind⟩,rfl,s.pprod.univs.symm⟩⟩

private theorem h1983 (s : Reads G) : Core.Red G.1 G.2 e5514 e5789 :=
  baseFull (.red_app e514 e513 e339 (h1587 s) ⟨by decide, by decide⟩)

private theorem h1984 (s : Reads G) : Core.Red G.1 G.2 e5515 e5790 :=
  baseFull (.red_app e5514 e5789 e5462 (h1983 s) ⟨by decide, by decide⟩)

private theorem h2002 (s : Reads G) : Core.Red G.1 G.2 e5789 e5797 :=
  baseFull (.red_beta e1 e512 e339 e5797 (by exact plugCorrect [e339] rfl e512 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2003 (s : Reads G) : Core.Red G.1 G.2 e5790 e5798 :=
  baseFull (.red_app e5789 e5797 e5462 (h2002 s) ⟨by decide, by decide⟩)

private theorem h2010 (s : Reads G) : Core.Red G.1 G.2 e5798 e5800 :=
  baseFull (.red_beta e498 e5796 e5462 e5800 (by exact plugCorrect [e5462] rfl e5796 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h2011 (s : Reads G) : Core.Red G.1 G.2 e5790 e5800 :=
  baseFull (.red_trans e5790 e5798 e5800 (h2003 s) (h2010 s) ⟨by decide, by decide⟩)

private theorem h16696 (s : Reads G) : Core.Check G.1 G.2 e1893 e11440 :=
  baseFull (.check_const 79 1 0 [Level.zero] e1889 e11440 rfl s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16700 (s : Reads G) : Core.Check G.1 G.2 e1894 e11441 :=
  baseFull (.check_app e1893 e1 e11440 e0 e11439 e0 e11441 (h16696 s) (.inl rfl) (h1 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1] rfl e11439 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16702 (s : Reads G) : Core.Check G.1 G.2 e1908 e1896 :=
  baseFull (.check_const 80 0 0 [] e1896 e1896 rfl s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16704 (s : Reads G) : Core.Check G.1 G.2 e1909 e29 :=
  baseFull (.check_app e1894 e1908 e11441 e1896 e29 e1896 e29 (h16700 s) (.inl rfl) (h16702 s) (fun h => (h rfl).elim) (by exact plugCorrect [e1908] rfl e29 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16705 (s : Reads G) : Core.Check G.1 G.2 e11432 e28 :=
  baseFull (.check_app e1909 e4964 e29 e1 e28 e1 e28 (h16704 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e28 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16747 (s : Reads G) : Core.Red G.1 G.2 e1893 e11457 :=
  baseFull (.red_delta 79 1 0 [Level.zero] e1892 e1889 e11457 rfl s.plain96 s.elim96 s.v96 s.c96 (by lv) ⟨by decide, by decide⟩)

private theorem h16748 (s : Reads G) : Core.Red G.1 G.2 e1894 e11458 :=
  baseFull (.red_app e1893 e11457 e1 (h16747 s) ⟨by decide, by decide⟩)

private theorem h16749 (s : Reads G) : Core.Red G.1 G.2 e1909 e11459 :=
  baseFull (.red_app e1894 e11458 e1908 (h16748 s) ⟨by decide, by decide⟩)

private theorem h16750 (s : Reads G) : Core.Red G.1 G.2 e11432 e11460 :=
  baseFull (.red_app e1909 e11459 e4964 (h16749 s) ⟨by decide, by decide⟩)

private theorem h16754 (s : Reads G) : Core.Red G.1 G.2 e11458 e11462 :=
  baseFull (.red_beta e0 e11456 e1 e11462 (by exact plugCorrect [e1] rfl e11456 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16755 (s : Reads G) : Core.Red G.1 G.2 e11459 e11463 :=
  baseFull (.red_app e11458 e11462 e1908 (h16754 s) ⟨by decide, by decide⟩)

private theorem h16759 (s : Reads G) : Core.Red G.1 G.2 e11463 e11464 :=
  baseFull (.red_beta e1896 e1890 e1908 e11464 (by exact plugCorrect [e1908] rfl e1890 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h16760 (s : Reads G) : Core.Red G.1 G.2 e11459 e11464 :=
  baseFull (.red_trans e11459 e11463 e11464 (h16755 s) (h16759 s) ⟨by decide, by decide⟩)

private theorem h16761 (s : Reads G) : Core.Red G.1 G.2 e11460 e11465 :=
  baseFull (.red_app e11459 e11464 e4964 (h16760 s) ⟨by decide, by decide⟩)

private theorem h16766 (s : Reads G) : Core.Red G.1 G.2 e1908 e1907 :=
  baseFull (.red_delta 80 0 0 [] e1907 e1896 e1907 rfl s.plain98 s.elim98 s.v98 s.c98 (by lv) ⟨by decide, by decide⟩)

private theorem h16772 (s : Reads G) : Core.Red G.1 G.2 e11464 e1906 := by
  refine Recursive.deriveFull (.core (.reduce (.red_proj 76 0 e1908 e1907 e1906 (.inr (h16766 s)) ?_ ⟨rfl,rfl⟩)))
  exact ⟨77,1,1,0,0,[Level.zero],[e1,e1906],s.lt.fields,by decide,s.lt.parent,IotaWitness.spine 77 [Level.zero] [e1,e1906],getOfLookup rfl,⟨rfl,⟨0,s.lt.data⟩,rfl,s.lt.universes.symm⟩⟩

private theorem h16773 (s : Reads G) : Core.Red G.1 G.2 e11465 e11469 :=
  baseFull (.red_app e11464 e1906 e4964 (h16772 s) ⟨by decide, by decide⟩)

private theorem h36233 (s : Reads G) : Core.Red G.1 G.2 e18582 e18629 :=
  baseFull (.red_app e523 e5339 e4964 (h1029 s) ⟨by decide, by decide⟩)

private theorem h36234 (s : Reads G) : Core.Red G.1 G.2 e18583 e18630 :=
  baseFull (.red_app e18582 e18629 e557 (h36233 s) ⟨by decide, by decide⟩)

private theorem h36235 (s : Reads G) : Core.Red G.1 G.2 e18629 e18631 :=
  baseFull (.red_app e5339 e5351 e4964 (h1053 s) ⟨by decide, by decide⟩)

private theorem h36236 (s : Reads G) : Core.Red G.1 G.2 e18630 e18632 :=
  baseFull (.red_app e18629 e18631 e557 (h36235 s) ⟨by decide, by decide⟩)

private theorem h36237 (s : Reads G) : Core.Red G.1 G.2 e18631 e18633 :=
  baseFull (.red_app e5351 e5386 e4964 (h1116 s) ⟨by decide, by decide⟩)

private theorem h36242 (s : Reads G) : Core.Red G.1 G.2 e18633 e18636 :=
  baseFull (.red_beta e1 e5385 e4964 e18636 (by exact plugCorrect [e4964] rfl e5385 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36243 (s : Reads G) : Core.Red G.1 G.2 e18631 e18636 :=
  baseFull (.red_trans e18631 e18633 e18636 (h36237 s) (h36242 s) ⟨by decide, by decide⟩)

private theorem h36244 (s : Reads G) : Core.Red G.1 G.2 e18632 e18637 :=
  baseFull (.red_app e18631 e18636 e557 (h36243 s) ⟨by decide, by decide⟩)

private theorem h36247 (s : Reads G) : Core.Red G.1 G.2 e18637 e18638 :=
  baseFull (.red_beta e1 e18635 e557 e18638 (by exact plugCorrect [e557] rfl e18635 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36248 (s : Reads G) : Core.Red G.1 G.2 e18632 e18638 :=
  baseFull (.red_trans e18632 e18637 e18638 (h36244 s) (h36247 s) ⟨by decide, by decide⟩)

private theorem h36249 (s : Reads G) : Core.Red G.1 G.2 e18634 e18639 :=
  baseFull (.red_app e5382 e5397 e4964 (h1136 s) ⟨by decide, by decide⟩)

private theorem h36250 (s : Reads G) : Core.Red G.1 G.2 e18638 e18640 :=
  baseFull (.red_app e18634 e18639 e557 (h36249 s) ⟨by decide, by decide⟩)

private theorem h36251 (s : Reads G) : Core.Red G.1 G.2 e18639 e18641 :=
  baseFull (.red_app e5397 e5402 e4964 (h1146 s) ⟨by decide, by decide⟩)

private theorem h36252 (s : Reads G) : Core.Red G.1 G.2 e18640 e18642 :=
  baseFull (.red_app e18639 e18641 e557 (h36251 s) ⟨by decide, by decide⟩)

private theorem h36253 (s : Reads G) : Core.Red G.1 G.2 e18641 e18643 :=
  baseFull (.red_app e5402 e519 e4964 (h1156 s) ⟨by decide, by decide⟩)

private theorem h36254 (s : Reads G) : Core.Red G.1 G.2 e18642 e18644 :=
  baseFull (.red_app e18641 e18643 e557 (h36253 s) ⟨by decide, by decide⟩)

private theorem h36262 (s : Reads G) : Core.Red G.1 G.2 e18645 e18648 :=
  baseFull (.red_beta e1 e517 e4964 e18648 (by exact plugCorrect [e4964] rfl e517 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36263 (s : Reads G) : Core.Red G.1 G.2 e18646 e18649 :=
  baseFull (.red_app e18645 e18648 e557 (h36262 s) ⟨by decide, by decide⟩)

private theorem h36266 (s : Reads G) : Core.Red G.1 G.2 e18649 e18650 :=
  baseFull (.red_beta e1 e18647 e557 e18650 (by exact plugCorrect [e557] rfl e18647 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36267 (s : Reads G) : Core.Red G.1 G.2 e18646 e18650 :=
  baseFull (.red_trans e18646 e18649 e18650 (h36263 s) (h36266 s) ⟨by decide, by decide⟩)

private theorem h36268 (s : Reads G) : Core.Red G.1 G.2 e18650 e18651 :=
  baseFull (.red_app e5413 e5430 e4964 (h1206 s) ⟨by decide, by decide⟩)

private theorem h36269 (s : Reads G) : Core.Red G.1 G.2 e18651 e18652 :=
  baseFull (.red_app e5430 e5448 e4964 (h1248 s) ⟨by decide, by decide⟩)

private theorem h36270 (s : Reads G) : Core.Red G.1 G.2 e18652 e18653 :=
  baseFull (.red_app e5448 e5604 e4964 (h1584 s) ⟨by decide, by decide⟩)

private theorem h36271 (s : Reads G) : Core.Red G.1 G.2 e18653 e18654 :=
  baseFull (.red_app e5604 e5609 e4964 (h1589 s) ⟨by decide, by decide⟩)

private theorem h36272 (s : Reads G) : Core.Red G.1 G.2 e18654 e18655 :=
  baseFull (.red_app e5609 e5620 e4964 (h1615 s) ⟨by decide, by decide⟩)

private theorem h36283 (s : Reads G) : Core.Red G.1 G.2 e18655 e18660 :=
  baseFull (.red_beta e1 e5619 e4964 e18660 (by exact plugCorrect [e4964] rfl e5619 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36284 (s : Reads G) : Core.Red G.1 G.2 e18654 e18660 :=
  baseFull (.red_trans e18654 e18655 e18660 (h36272 s) (h36283 s) ⟨by decide, by decide⟩)

private theorem h36285 (s : Reads G) : Core.Red G.1 G.2 e18656 e18661 :=
  baseFull (.red_app e495 e5637 e4964 (h1646 s) ⟨by decide, by decide⟩)

private theorem h36286 (s : Reads G) : Core.Red G.1 G.2 e18657 e18662 :=
  baseFull (.red_app e18656 e18661 e5542 (h36285 s) ⟨by decide, by decide⟩)

private theorem h36287 (s : Reads G) : Core.Red G.1 G.2 e18658 e18663 :=
  baseFull (.red_app e18657 e18662 e500 (h36286 s) ⟨by decide, by decide⟩)

private theorem h36288 (s : Reads G) : Core.Red G.1 G.2 e18659 e18664 :=
  baseFull (.red_app e18658 e18663 e508 (h36287 s) ⟨by decide, by decide⟩)

private theorem h36289 (s : Reads G) : Core.Red G.1 G.2 e18660 e18665 :=
  baseFull (.red_app e18659 e18664 e5589 (h36288 s) ⟨by decide, by decide⟩)

private theorem h36290 (s : Reads G) : Core.Red G.1 G.2 e18661 e18666 :=
  baseFull (.red_app e5637 e5660 e4964 (h1688 s) ⟨by decide, by decide⟩)

private theorem h36309 (s : Reads G) : Core.Red G.1 G.2 e18666 e18679 :=
  baseFull (.red_beta e1 e5659 e4964 e18679 (by exact plugCorrect [e4964] rfl e5659 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36310 (s : Reads G) : Core.Red G.1 G.2 e18661 e18679 :=
  baseFull (.red_trans e18661 e18666 e18679 (h36290 s) (h36309 s) ⟨by decide, by decide⟩)

private theorem h36311 (s : Reads G) : Core.Red G.1 G.2 e18662 e18680 :=
  baseFull (.red_app e18661 e18679 e5542 (h36310 s) ⟨by decide, by decide⟩)

private theorem h36320 (s : Reads G) : Core.Red G.1 G.2 e18680 e18685 :=
  baseFull (.red_beta e1 e18678 e5542 e18685 (by exact plugCorrect [e5542] rfl e18678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36321 (s : Reads G) : Core.Red G.1 G.2 e18662 e18685 :=
  baseFull (.red_trans e18662 e18680 e18685 (h36311 s) (h36320 s) ⟨by decide, by decide⟩)

private theorem h36322 (s : Reads G) : Core.Red G.1 G.2 e18663 e18686 :=
  baseFull (.red_app e18662 e18685 e500 (h36321 s) ⟨by decide, by decide⟩)

private theorem h36330 (s : Reads G) : Core.Red G.1 G.2 e18686 e18690 :=
  baseFull (.red_beta e5645 e18684 e500 e18690 (by exact plugCorrect [e500] rfl e18684 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36331 (s : Reads G) : Core.Red G.1 G.2 e18663 e18690 :=
  baseFull (.red_trans e18663 e18686 e18690 (h36322 s) (h36330 s) ⟨by decide, by decide⟩)

private theorem h36332 (s : Reads G) : Core.Red G.1 G.2 e18664 e18691 :=
  baseFull (.red_app e18663 e18690 e508 (h36331 s) ⟨by decide, by decide⟩)

private theorem h36339 (s : Reads G) : Core.Red G.1 G.2 e18691 e18695 :=
  baseFull (.red_beta e5649 e18689 e508 e18695 (by exact plugCorrect [e508] rfl e18689 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36340 (s : Reads G) : Core.Red G.1 G.2 e18664 e18695 :=
  baseFull (.red_trans e18664 e18691 e18695 (h36332 s) (h36339 s) ⟨by decide, by decide⟩)

private theorem h36341 (s : Reads G) : Core.Red G.1 G.2 e18665 e18696 :=
  baseFull (.red_app e18664 e18695 e5589 (h36340 s) ⟨by decide, by decide⟩)

private theorem h36342 (s : Reads G) : Core.Red G.1 G.2 e18670 e18697 :=
  baseFull (.red_app e1971 e5698 e18669 (h1765 s) ⟨by decide, by decide⟩)

private theorem h36343 (s : Reads G) : Core.Red G.1 G.2 e18681 e18698 :=
  baseFull (.red_app e18670 e18697 e5542 (h36342 s) ⟨by decide, by decide⟩)

private theorem h36344 (s : Reads G) : Core.Red G.1 G.2 e18688 e18699 :=
  baseFull (.red_app e18681 e18698 e18687 (h36343 s) ⟨by decide, by decide⟩)

private theorem h36345 (s : Reads G) : Core.Red G.1 G.2 e18695 e18700 :=
  baseFull (.red_app e18688 e18699 e18694 (h36344 s) ⟨by decide, by decide⟩)

private theorem h36346 (s : Reads G) : Core.Red G.1 G.2 e18696 e18701 :=
  baseFull (.red_app e18695 e18700 e5589 (h36345 s) ⟨by decide, by decide⟩)

private theorem h36374 (s : Reads G) : Core.Red G.1 G.2 e18697 e18714 :=
  baseFull (.red_beta e5415 e5697 e18669 e18714 (by exact plugCorrect [e18669] rfl e5697 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36375 (s : Reads G) : Core.Red G.1 G.2 e18698 e18715 :=
  baseFull (.red_app e18697 e18714 e5542 (h36374 s) ⟨by decide, by decide⟩)

private theorem h36382 (s : Reads G) : Core.Red G.1 G.2 e18715 e18718 :=
  baseFull (.red_beta e1 e18713 e5542 e18718 (by exact plugCorrect [e5542] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36383 (s : Reads G) : Core.Red G.1 G.2 e18698 e18718 :=
  baseFull (.red_trans e18698 e18715 e18718 (h36375 s) (h36382 s) ⟨by decide, by decide⟩)

private theorem h36384 (s : Reads G) : Core.Red G.1 G.2 e18699 e18719 :=
  baseFull (.red_app e18698 e18718 e18687 (h36383 s) ⟨by decide, by decide⟩)

private theorem h36395 (s : Reads G) : Core.Red G.1 G.2 e18719 e18723 :=
  baseFull (.red_beta e18702 e18717 e18687 e18723 (by exact plugCorrect [e18687] rfl e18717 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36396 (s : Reads G) : Core.Red G.1 G.2 e18699 e18723 :=
  baseFull (.red_trans e18699 e18719 e18723 (h36384 s) (h36395 s) ⟨by decide, by decide⟩)

private theorem h36397 (s : Reads G) : Core.Red G.1 G.2 e18700 e18724 :=
  baseFull (.red_app e18699 e18723 e18694 (h36396 s) ⟨by decide, by decide⟩)

private theorem h36410 (s : Reads G) : Core.Red G.1 G.2 e18724 e18729 :=
  baseFull (.red_beta e18704 e18722 e18694 e18729 (by exact plugCorrect [e18694] rfl e18722 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36423 (s : Reads G) : Core.Red G.1 G.2 e18729 e18733 :=
  NatAddOne.iotaSucc s.recf (Level.succ Level.zero) (m := e18669) (z := e18687) (s := e18727) (mj := e5542) (ts := []) (x := e683) (safe := e539) rfl rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl) (h1453 s)

private theorem h36444 (s : Reads G) : Core.Red G.1 G.2 e18730 e18743 :=
  baseFull (.red_beta e5415 e5557 e18669 e18743 (by exact plugCorrect [e18669] rfl e5557 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36445 (s : Reads G) : Core.Red G.1 G.2 e18731 e18744 :=
  baseFull (.red_app e18730 e18743 e18687 (h36444 s) ⟨by decide, by decide⟩)

private theorem h36459 (s : Reads G) : Core.Red G.1 G.2 e18744 e18749 :=
  baseFull (.red_beta e18702 e18742 e18687 e18749 (by exact plugCorrect [e18687] rfl e18742 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36460 (s : Reads G) : Core.Red G.1 G.2 e18731 e18749 :=
  baseFull (.red_trans e18731 e18744 e18749 (h36445 s) (h36459 s) ⟨by decide, by decide⟩)

private theorem h36461 (s : Reads G) : Core.Red G.1 G.2 e18732 e18750 :=
  baseFull (.red_app e18731 e18749 e18727 (h36460 s) ⟨by decide, by decide⟩)

private theorem h36472 (s : Reads G) : Core.Red G.1 G.2 e18750 e18754 :=
  baseFull (.red_beta e18736 e18748 e18727 e18754 (by exact plugCorrect [e18727] rfl e18748 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36473 (s : Reads G) : Core.Red G.1 G.2 e18732 e18754 :=
  baseFull (.red_trans e18732 e18750 e18754 (h36461 s) (h36472 s) ⟨by decide, by decide⟩)

private theorem h36474 (s : Reads G) : Core.Red G.1 G.2 e18733 e18755 :=
  baseFull (.red_app e18732 e18754 e683 (h36473 s) ⟨by decide, by decide⟩)

private theorem h36480 (s : Reads G) : Core.Red G.1 G.2 e18755 e18758 :=
  baseFull (.red_beta e1 e18753 e683 e18758 (by exact plugCorrect [e683] rfl e18753 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36486 (s : Reads G) : Core.Red G.1 G.2 e18756 e18761 :=
  baseFull (.red_beta e1 e18726 e683 e18761 (by exact plugCorrect [e683] rfl e18726 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36487 (s : Reads G) : Core.Red G.1 G.2 e18758 e18762 :=
  baseFull (.red_app e18756 e18761 e18757 (h36486 s) ⟨by decide, by decide⟩)

private theorem h36489 (s : Reads G) : Core.Red G.1 G.2 e18762 e18760 :=
  baseFull (.red_beta e18759 e18760 e18757 e18760 (by exact plugCorrect [e18757] rfl e18760 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36492 (s : Reads G) : Core.Red G.1 G.2 e18760 e18763 :=
  baseFull (.red_beta e1 e18693 e683 e18763 (by exact plugCorrect [e683] rfl e18693 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36499 (s : Reads G) : Core.Red G.1 G.2 e18692 e18766 :=
  baseFull (.red_beta e1 e507 e4964 e18766 (by exact plugCorrect [e4964] rfl e507 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36500 (s : Reads G) : Core.Red G.1 G.2 e18763 e18767 :=
  baseFull (.red_app e18692 e18766 e683 (h36499 s) ⟨by decide, by decide⟩)

private theorem h36503 (s : Reads G) : Core.Red G.1 G.2 e18767 e18768 :=
  baseFull (.red_beta e1 e18765 e683 e18768 (by exact plugCorrect [e683] rfl e18765 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36504 (s : Reads G) : Core.Red G.1 G.2 e18763 e18768 :=
  baseFull (.red_trans e18763 e18767 e18768 (h36500 s) (h36503 s) ⟨by decide, by decide⟩)

private theorem h36505 (s : Reads G) : Core.Red G.1 G.2 e18760 e18768 :=
  baseFull (.red_trans e18760 e18763 e18768 (h36492 s) (h36504 s) ⟨by decide, by decide⟩)

private theorem h36506 (s : Reads G) : Core.Red G.1 G.2 e18762 e18768 :=
  baseFull (.red_trans e18762 e18760 e18768 (h36489 s) (h36505 s) ⟨by decide, by decide⟩)

private theorem h36507 (s : Reads G) : Core.Red G.1 G.2 e18758 e18768 :=
  baseFull (.red_trans e18758 e18762 e18768 (h36487 s) (h36506 s) ⟨by decide, by decide⟩)

private theorem h36508 (s : Reads G) : Core.Red G.1 G.2 e18755 e18768 :=
  baseFull (.red_trans e18755 e18758 e18768 (h36480 s) (h36507 s) ⟨by decide, by decide⟩)

private theorem h36509 (s : Reads G) : Core.Red G.1 G.2 e18733 e18768 :=
  baseFull (.red_trans e18733 e18755 e18768 (h36474 s) (h36508 s) ⟨by decide, by decide⟩)

private theorem h36510 (s : Reads G) : Core.Red G.1 G.2 e18729 e18768 :=
  baseFull (.red_trans e18729 e18733 e18768 (h36423 s) (h36509 s) ⟨by decide, by decide⟩)

private theorem h36511 (s : Reads G) : Core.Red G.1 G.2 e18724 e18768 :=
  baseFull (.red_trans e18724 e18729 e18768 (h36410 s) (h36510 s) ⟨by decide, by decide⟩)

private theorem h36512 (s : Reads G) : Core.Red G.1 G.2 e18700 e18768 :=
  baseFull (.red_trans e18700 e18724 e18768 (h36397 s) (h36511 s) ⟨by decide, by decide⟩)

private theorem h36513 (s : Reads G) : Core.Red G.1 G.2 e18701 e18769 :=
  baseFull (.red_app e18700 e18768 e5589 (h36512 s) ⟨by decide, by decide⟩)

private theorem h36517 (s : Reads G) : Core.Red G.1 G.2 e18769 e18771 :=
  baseFull (.red_beta e5611 e18764 e5589 e18771 (by exact plugCorrect [e5589] rfl e18764 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36518 (s : Reads G) : Core.Red G.1 G.2 e18701 e18771 :=
  baseFull (.red_trans e18701 e18769 e18771 (h36513 s) (h36517 s) ⟨by decide, by decide⟩)

private theorem h36519 (s : Reads G) : Core.Red G.1 G.2 e18770 e18772 :=
  baseFull (.red_app e5773 e5515 e4964 (h1981 s) ⟨by decide, by decide⟩)

private theorem h36520 (s : Reads G) : Core.Red G.1 G.2 e18772 e18773 :=
  baseFull (.red_app e5515 e5790 e4964 (h1984 s) ⟨by decide, by decide⟩)

private theorem h36521 (s : Reads G) : Core.Red G.1 G.2 e18773 e18774 :=
  baseFull (.red_app e5790 e5800 e4964 (h2011 s) ⟨by decide, by decide⟩)

private theorem h36528 (s : Reads G) : Core.Red G.1 G.2 e18774 e18778 :=
  baseFull (.red_beta e1 e5799 e4964 e18778 (by exact plugCorrect [e4964] rfl e5799 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36529 (s : Reads G) : Core.Red G.1 G.2 e18773 e18778 :=
  baseFull (.red_trans e18773 e18774 e18778 (h36521 s) (h36528 s) ⟨by decide, by decide⟩)

private theorem h36530 (s : Reads G) : Core.Red G.1 G.2 e18775 e18779 :=
  baseFull (.red_app e18656 e18661 e339 (h36285 s) ⟨by decide, by decide⟩)

private theorem h36531 (s : Reads G) : Core.Red G.1 G.2 e18776 e18780 :=
  baseFull (.red_app e18775 e18779 e500 (h36530 s) ⟨by decide, by decide⟩)

private theorem h36532 (s : Reads G) : Core.Red G.1 G.2 e18777 e18781 :=
  baseFull (.red_app e18776 e18780 e508 (h36531 s) ⟨by decide, by decide⟩)

private theorem h36533 (s : Reads G) : Core.Red G.1 G.2 e18778 e18782 :=
  baseFull (.red_app e18777 e18781 e5462 (h36532 s) ⟨by decide, by decide⟩)

private theorem h36534 (s : Reads G) : Core.Red G.1 G.2 e18779 e18783 :=
  baseFull (.red_app e18661 e18679 e339 (h36310 s) ⟨by decide, by decide⟩)

private theorem h36543 (s : Reads G) : Core.Red G.1 G.2 e18783 e18788 :=
  baseFull (.red_beta e1 e18678 e339 e18788 (by exact plugCorrect [e339] rfl e18678 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36544 (s : Reads G) : Core.Red G.1 G.2 e18779 e18788 :=
  baseFull (.red_trans e18779 e18783 e18788 (h36534 s) (h36543 s) ⟨by decide, by decide⟩)

private theorem h36545 (s : Reads G) : Core.Red G.1 G.2 e18780 e18789 :=
  baseFull (.red_app e18779 e18788 e500 (h36544 s) ⟨by decide, by decide⟩)

private theorem h36550 (s : Reads G) : Core.Red G.1 G.2 e18789 e18792 :=
  baseFull (.red_beta e5645 e18787 e500 e18792 (by exact plugCorrect [e500] rfl e18787 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36551 (s : Reads G) : Core.Red G.1 G.2 e18780 e18792 :=
  baseFull (.red_trans e18780 e18789 e18792 (h36545 s) (h36550 s) ⟨by decide, by decide⟩)

private theorem h36552 (s : Reads G) : Core.Red G.1 G.2 e18781 e18793 :=
  baseFull (.red_app e18780 e18792 e508 (h36551 s) ⟨by decide, by decide⟩)

private theorem h36555 (s : Reads G) : Core.Red G.1 G.2 e18793 e18794 :=
  baseFull (.red_beta e5649 e18791 e508 e18794 (by exact plugCorrect [e508] rfl e18791 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36556 (s : Reads G) : Core.Red G.1 G.2 e18781 e18794 :=
  baseFull (.red_trans e18781 e18793 e18794 (h36552 s) (h36555 s) ⟨by decide, by decide⟩)

private theorem h36557 (s : Reads G) : Core.Red G.1 G.2 e18782 e18795 :=
  baseFull (.red_app e18781 e18794 e5462 (h36556 s) ⟨by decide, by decide⟩)

private theorem h36558 (s : Reads G) : Core.Red G.1 G.2 e18784 e18796 :=
  baseFull (.red_app e18670 e18697 e339 (h36342 s) ⟨by decide, by decide⟩)

private theorem h36559 (s : Reads G) : Core.Red G.1 G.2 e18790 e18797 :=
  baseFull (.red_app e18784 e18796 e18687 (h36558 s) ⟨by decide, by decide⟩)

private theorem h36560 (s : Reads G) : Core.Red G.1 G.2 e18794 e18798 :=
  baseFull (.red_app e18790 e18797 e18694 (h36559 s) ⟨by decide, by decide⟩)

private theorem h36561 (s : Reads G) : Core.Red G.1 G.2 e18795 e18799 :=
  baseFull (.red_app e18794 e18798 e5462 (h36560 s) ⟨by decide, by decide⟩)

private theorem h36562 (s : Reads G) : Core.Red G.1 G.2 e18796 e18800 :=
  baseFull (.red_app e18697 e18714 e339 (h36374 s) ⟨by decide, by decide⟩)

private theorem h36569 (s : Reads G) : Core.Red G.1 G.2 e18800 e18803 :=
  baseFull (.red_beta e1 e18713 e339 e18803 (by exact plugCorrect [e339] rfl e18713 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36570 (s : Reads G) : Core.Red G.1 G.2 e18796 e18803 :=
  baseFull (.red_trans e18796 e18800 e18803 (h36562 s) (h36569 s) ⟨by decide, by decide⟩)

private theorem h36571 (s : Reads G) : Core.Red G.1 G.2 e18797 e18804 :=
  baseFull (.red_app e18796 e18803 e18687 (h36570 s) ⟨by decide, by decide⟩)

private theorem h36575 (s : Reads G) : Core.Red G.1 G.2 e18804 e18806 :=
  baseFull (.red_beta e18702 e18802 e18687 e18806 (by exact plugCorrect [e18687] rfl e18802 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36576 (s : Reads G) : Core.Red G.1 G.2 e18797 e18806 :=
  baseFull (.red_trans e18797 e18804 e18806 (h36571 s) (h36575 s) ⟨by decide, by decide⟩)

private theorem h36577 (s : Reads G) : Core.Red G.1 G.2 e18798 e18807 :=
  baseFull (.red_app e18797 e18806 e18694 (h36576 s) ⟨by decide, by decide⟩)

private theorem h36580 (s : Reads G) : Core.Red G.1 G.2 e18807 e18808 :=
  baseFull (.red_beta e18704 e18805 e18694 e18808 (by exact plugCorrect [e18694] rfl e18805 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36587 (s : Reads G) : Core.Red G.1 G.2 e18808 e18811 :=
  NatAddOne.iotaZero s.recf s.zerof (Level.succ Level.zero) (m := e18669) (z := e18687) (s := e18727) (mj := e339) (ts := []) rfl rfl rfl rfl (by intro e h; simp at h) (.inl rfl)

private theorem h36591 (s : Reads G) : Core.Red G.1 G.2 e18809 e18813 :=
  baseFull (.red_beta e5415 e5777 e18669 e18813 (by exact plugCorrect [e18669] rfl e5777 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36592 (s : Reads G) : Core.Red G.1 G.2 e18810 e18814 :=
  baseFull (.red_app e18809 e18813 e18687 (h36591 s) ⟨by decide, by decide⟩)

private theorem h36594 (s : Reads G) : Core.Red G.1 G.2 e18814 e18815 :=
  baseFull (.red_beta e18702 e18812 e18687 e18815 (by exact plugCorrect [e18687] rfl e18812 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36595 (s : Reads G) : Core.Red G.1 G.2 e18810 e18815 :=
  baseFull (.red_trans e18810 e18814 e18815 (h36592 s) (h36594 s) ⟨by decide, by decide⟩)

private theorem h36596 (s : Reads G) : Core.Red G.1 G.2 e18811 e18816 :=
  baseFull (.red_app e18810 e18815 e18727 (h36595 s) ⟨by decide, by decide⟩)

private theorem h36598 (s : Reads G) : Core.Red G.1 G.2 e18816 e18687 :=
  baseFull (.red_beta e18736 e18687 e18727 e18687 (by exact plugCorrect [e18727] rfl e18687 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36601 (s : Reads G) : Core.Red G.1 G.2 e18687 e18817 :=
  baseFull (.red_beta e1 e499 e4964 e18817 (by exact plugCorrect [e4964] rfl e499 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36602 (s : Reads G) : Core.Red G.1 G.2 e18816 e18817 :=
  baseFull (.red_trans e18816 e18687 e18817 (h36598 s) (h36601 s) ⟨by decide, by decide⟩)

private theorem h36603 (s : Reads G) : Core.Red G.1 G.2 e18811 e18817 :=
  baseFull (.red_trans e18811 e18816 e18817 (h36596 s) (h36602 s) ⟨by decide, by decide⟩)

private theorem h36604 (s : Reads G) : Core.Red G.1 G.2 e18808 e18817 :=
  baseFull (.red_trans e18808 e18811 e18817 (h36587 s) (h36603 s) ⟨by decide, by decide⟩)

private theorem h36605 (s : Reads G) : Core.Red G.1 G.2 e18807 e18817 :=
  baseFull (.red_trans e18807 e18808 e18817 (h36580 s) (h36604 s) ⟨by decide, by decide⟩)

private theorem h36606 (s : Reads G) : Core.Red G.1 G.2 e18798 e18817 :=
  baseFull (.red_trans e18798 e18807 e18817 (h36577 s) (h36605 s) ⟨by decide, by decide⟩)

private theorem h36607 (s : Reads G) : Core.Red G.1 G.2 e18799 e18818 :=
  baseFull (.red_app e18798 e18817 e5462 (h36606 s) ⟨by decide, by decide⟩)

private theorem h36609 (s : Reads G) : Core.Red G.1 G.2 e18818 e4964 :=
  baseFull (.red_beta e498 e4964 e5462 e4964 (by exact plugCorrect [e5462] rfl e4964 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h36610 (s : Reads G) : Core.Red G.1 G.2 e18799 e4964 :=
  baseFull (.red_trans e18799 e18818 e4964 (h36607 s) (h36609 s) ⟨by decide, by decide⟩)

private theorem h36611 (s : Reads G) : Core.DefEq G.1 G.2 e18799 e4964 true :=
  baseFull (.defeq_red e18799 e4964 e4964 true true false (h36610 s) (fun h => nomatch h) (fun _ => rfl) (fun _ => .shape_other _ e4964 [] (Spine.spine_head e4964 (fun _ _ h => nomatch h)) (by trivial)) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36612 (s : Reads G) : Core.DefEq G.1 G.2 e18795 e4964 true :=
  baseFull (.defeq_red e18795 e18799 e4964 true true true (h36561 s) (fun _ => h36611 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36613 (s : Reads G) : Core.DefEq G.1 G.2 e18782 e4964 true :=
  baseFull (.defeq_red e18782 e18795 e4964 true true true (h36557 s) (fun _ => h36612 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36614 (s : Reads G) : Core.DefEq G.1 G.2 e18778 e4964 true :=
  baseFull (.defeq_red e18778 e18782 e4964 true true true (h36533 s) (fun _ => h36613 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36615 (s : Reads G) : Core.DefEq G.1 G.2 e18773 e4964 true :=
  baseFull (.defeq_red e18773 e18778 e4964 true true true (h36529 s) (fun _ => h36614 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36616 (s : Reads G) : Core.DefEq G.1 G.2 e18772 e4964 true :=
  baseFull (.defeq_red e18772 e18773 e4964 true true true (h36520 s) (fun _ => h36615 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36617 (s : Reads G) : Core.DefEq G.1 G.2 e18770 e4964 true :=
  baseFull (.defeq_red e18770 e18772 e4964 true true true (h36519 s) (fun _ => h36616 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36618 (s : Reads G) : Core.DefEq G.1 G.2 e18771 e4967 true :=
  baseFull (.defeq_app_ev e37 e18770 e37 e4964 e18771 e4967 true true (fun h => (h rfl).elim) (fun _ => h36617 s) ⟨.inr ⟨rfl,by simp [primitiveClass,s.class100, s.class7, s.class25,Expr.fvb]⟩, .inr ⟨rfl,by simp [primitiveClass,s.class100, s.class7, s.class25,Expr.fvb]⟩, (by simp [primitiveClass,s.class100, s.class7, s.class25]), (by simp [primitiveClass,s.class100, s.class7, s.class25])⟩ ⟨by decide,by decide,.inr rfl⟩)

private theorem h36619 (s : Reads G) : Core.DefEq G.1 G.2 e18701 e4967 true :=
  baseFull (.defeq_red e18701 e18771 e4967 true true true (h36518 s) (fun _ => h36618 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36620 (s : Reads G) : Core.DefEq G.1 G.2 e18696 e4967 true :=
  baseFull (.defeq_red e18696 e18701 e4967 true true true (h36346 s) (fun _ => h36619 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36621 (s : Reads G) : Core.DefEq G.1 G.2 e18665 e4967 true :=
  baseFull (.defeq_red e18665 e18696 e4967 true true true (h36341 s) (fun _ => h36620 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36622 (s : Reads G) : Core.DefEq G.1 G.2 e18660 e4967 true :=
  baseFull (.defeq_red e18660 e18665 e4967 true true true (h36289 s) (fun _ => h36621 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36623 (s : Reads G) : Core.DefEq G.1 G.2 e18654 e4967 true :=
  baseFull (.defeq_red e18654 e18660 e4967 true true true (h36284 s) (fun _ => h36622 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36624 (s : Reads G) : Core.DefEq G.1 G.2 e18653 e4967 true :=
  baseFull (.defeq_red e18653 e18654 e4967 true true true (h36271 s) (fun _ => h36623 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36625 (s : Reads G) : Core.DefEq G.1 G.2 e18652 e4967 true :=
  baseFull (.defeq_red e18652 e18653 e4967 true true true (h36270 s) (fun _ => h36624 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36626 (s : Reads G) : Core.DefEq G.1 G.2 e18651 e4967 true :=
  baseFull (.defeq_red e18651 e18652 e4967 true true true (h36269 s) (fun _ => h36625 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36627 (s : Reads G) : Core.DefEq G.1 G.2 e18650 e4967 true :=
  baseFull (.defeq_red e18650 e18651 e4967 true true true (h36268 s) (fun _ => h36626 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36628 (s : Reads G) : Core.DefEq G.1 G.2 e18646 e4967 true :=
  baseFull (.defeq_red e18646 e18650 e4967 true true true (h36267 s) (fun _ => h36627 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inr rfl⟩)

private theorem h36629 (s : Reads G) : Core.DefEq G.1 G.2 e18644 e4967 false :=
  baseFull (.defeq_delta_nat 50 0 e518 e334 e18644 e4967 e4967 e4967 [e4964,e557] false false (by rw [s.class25]; decide) (by rw [s.class25]; decide) s.v25 s.c25 (by lv) rfl (by decide) (fun _ => relax (h36628 s) (by decide) (by decide)) (.inl rfl) (by decide) (fun _ => rfl) (by simp [safePremise,primitiveClass,s.class100, s.class7, s.class25,Expr.fvb]) (by simp [primitiveClass,s.class100, s.class7, s.class25]) ⟨by decide,by decide,.inl rfl⟩)

private theorem h36630 (s : Reads G) : Core.DefEq G.1 G.2 e18642 e4967 false :=
  baseFull (.defeq_red e18642 e18644 e4967 false false true (h36254 s) (fun _ => h36629 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36631 (s : Reads G) : Core.DefEq G.1 G.2 e18640 e4967 false :=
  baseFull (.defeq_red e18640 e18642 e4967 false false true (h36252 s) (fun _ => h36630 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36632 (s : Reads G) : Core.DefEq G.1 G.2 e18638 e4967 false :=
  baseFull (.defeq_red e18638 e18640 e4967 false false true (h36250 s) (fun _ => h36631 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36633 (s : Reads G) : Core.DefEq G.1 G.2 e18632 e4967 false :=
  baseFull (.defeq_red e18632 e18638 e4967 false false true (h36248 s) (fun _ => h36632 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36634 (s : Reads G) : Core.DefEq G.1 G.2 e18630 e4967 false :=
  baseFull (.defeq_red e18630 e18632 e4967 false false true (h36236 s) (fun _ => h36633 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h36635 (s : Reads G) : Core.DefEq G.1 G.2 e18583 e4967 false :=
  baseFull (.defeq_red e18583 e18630 e4967 false false true (h36234 s) (fun _ => h36634 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43170 (s : Reads G) : Core.Red G.1 G.2 e21404 e21408 :=
  baseFull (.red_app e11432 e11460 e18583 (h16750 s) ⟨by decide, by decide⟩)

private theorem h43171 (s : Reads G) : Core.Red G.1 G.2 e21408 e21409 :=
  baseFull (.red_app e11460 e11465 e18583 (h16761 s) ⟨by decide, by decide⟩)

private theorem h43172 (s : Reads G) : Core.Red G.1 G.2 e21409 e21410 :=
  baseFull (.red_app e11465 e11469 e18583 (h16773 s) ⟨by decide, by decide⟩)

private theorem h43197 (s : Reads G) : Core.Check G.1 G.2 e21414 e9 :=
  baseFull (.check_app e11432 e4967 e28 e1 e9 e1 e9 (h16705 s) (.inl rfl) (h65 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4967] rfl e9 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43198 (s : Reads G) : Core.Check G.1 G.2 e3756 e9 :=
  baseFull (.check_pi e1 e3755 e21414 e0 e9 0 (Level.succ Level.zero) Level.zero Level.zero (by decide) (by exact plugCorrect [e4964] rfl e3755 0 (by decide)) (h1 s) (.inl rfl) (h43197 s) (.inl rfl) (by familyImaxFact) ⟨by decide, by decide⟩)

private theorem h43202 (s : Reads G) : Core.Check G.1 G.2 e3757 e3752 :=
  baseFull (.check_const 930 0 0 [] e3752 e3752 rfl s.c156 (by lv) ⟨by decide, by decide⟩)

private theorem h43203 (s : Reads G) : Core.Check G.1 G.2 e21415 e21404 :=
  baseFull (.check_app e3757 e4964 e3752 e1 e3751 e1 e21404 (h43202 s) (.inl rfl) (h56 s) (fun h => (h rfl).elim) (by exact plugCorrect [e4964] rfl e3751 0 (by decide)) ⟨by decide, by decide⟩)

private theorem h43211 (s : Reads G) : Core.Check G.1 G.2 e3759 e3752 :=
  baseFull (.check_lam e1 e3758 e21415 e21404 e3751 e0 0 (Level.succ Level.zero) (by decide) (by exact plugCorrect [e4964] rfl e3758 0 (by decide)) (h1 s) (.inl rfl) (h43203 s) (by exactAbs) (by decide) ⟨by decide, by decide⟩)

private theorem h43212 (s : Reads G) : Core.Red G.1 G.2 e21414 e21416 :=
  baseFull (.red_app e11432 e11460 e4967 (h16750 s) ⟨by decide, by decide⟩)

private theorem h43213 (s : Reads G) : Core.Red G.1 G.2 e21416 e21417 :=
  baseFull (.red_app e11460 e11465 e4967 (h16761 s) ⟨by decide, by decide⟩)

private theorem h43214 (s : Reads G) : Core.Red G.1 G.2 e21417 e21418 :=
  baseFull (.red_app e11465 e11469 e4967 (h16773 s) ⟨by decide, by decide⟩)

private theorem h43215 (s : Reads G) : Core.DefEq G.1 G.2 e4967 e18583 false :=
  baseFull (.defeq_symm e4967 e18583 false false (h36635 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43220 (s : Reads G) : Core.DefEq G.1 G.2 e21418 e21410 false :=
  baseFull (.defeq_app e11469 e4967 e11469 e18583 false false (fun h => (h rfl).elim) (fun _ => h43215 s) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e4964,e4967]) s.elim100 s.plain100) (NatAddGo.shapeConst (IotaWitness.spine 70 [] [e4964,e18583]) s.elim100 s.plain100) ⟨by decide,by decide,.inl rfl⟩)

private theorem h43221 (s : Reads G) : Core.DefEq G.1 G.2 e21417 e21410 false :=
  baseFull (.defeq_red e21417 e21418 e21410 false false true (h43214 s) (fun _ => h43220 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43222 (s : Reads G) : Core.DefEq G.1 G.2 e21410 e21417 false :=
  baseFull (.defeq_symm e21410 e21417 false false (h43221 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43223 (s : Reads G) : Core.DefEq G.1 G.2 e21409 e21417 false :=
  baseFull (.defeq_red e21409 e21410 e21417 false false true (h43172 s) (fun _ => h43222 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43224 (s : Reads G) : Core.DefEq G.1 G.2 e21408 e21417 false :=
  baseFull (.defeq_red e21408 e21409 e21417 false false true (h43171 s) (fun _ => h43223 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43225 (s : Reads G) : Core.DefEq G.1 G.2 e21417 e21408 false :=
  baseFull (.defeq_symm e21417 e21408 false false (h43224 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43226 (s : Reads G) : Core.DefEq G.1 G.2 e21416 e21408 false :=
  baseFull (.defeq_red e21416 e21417 e21408 false false true (h43213 s) (fun _ => h43225 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43227 (s : Reads G) : Core.DefEq G.1 G.2 e21414 e21408 false :=
  baseFull (.defeq_red e21414 e21416 e21408 false false true (h43212 s) (fun _ => h43226 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43228 (s : Reads G) : Core.DefEq G.1 G.2 e21408 e21414 false :=
  baseFull (.defeq_symm e21408 e21414 false false (h43227 s) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43229 (s : Reads G) : Core.DefEq G.1 G.2 e21404 e21414 false :=
  baseFull (.defeq_red e21404 e21408 e21414 false false true (h43170 s) (fun _ => h43228 s) (fun h => nomatch h) (fun h => nomatch h) ⟨by decide, by decide,.inl rfl⟩)

private theorem h43230 (s : Reads G) : Core.DefEq G.1 G.2 e3752 e3756 false :=
  baseFull (.defeq_pi e1 e1 e3751 e3755 e21404 e21414 0 false false (fun h => (h rfl).elim) (by decide) (by decide) (by exact plugCorrect [e4964] rfl e3751 0 (by decide)) (by exact plugCorrect [e4964] rfl e3755 0 (by decide)) (fun _ => h43229 s) ⟨by decide,by decide,.inl rfl⟩)

def declType : Expr := e3756
def declValue : Expr := e3759
def point (i : Nat) : Point := ⟨i,(ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_succ_self"),0,declType,.theoremDecl declValue⟩
theorem step {i : Nat} {auth : Point → Prop} (s : Reads G) (fresh : Fresh G i)
    (matched : auth (point i)) : PointStep auth G (point i) (publishPoint G (point i)) := by
  refine .admit fresh matched ⟨rfl,rfl,by change exprLpb declType ≤ 0; decide⟩ Level.zero
    ⟨_,h43198 s,(.inl rfl)⟩ ?_ (fun _ _ => rfl)
  intro body h
  obtain rfl := Option.some.inj h
  exact ⟨⟨rfl,rfl,by change exprLpb declValue ≤ 0; decide⟩,_,h43211 s,.inr (h43230 s)⟩


private def sourceNames : Names := ⟨fun i => match i with
  | 79 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "LT") "lt")
  | 0 => (ConLeche.Name.str .anonymous "Nat")
  | 930 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "lt_add_one")
  | 2 => (ConLeche.Name.str (ConLeche.Name.str .anonymous "Nat") "succ")
  | 80 => (ConLeche.Name.str .anonymous "instLTNat")
  | _ => .num .anonymous i,.num .anonymous⟩

private def signatureAndValue : ConLeche.Declaration → Option (ConLeche.ConstantVal × ConLeche.Expr)
  | .thmDecl cv v => some (cv,v)
  | _ => none

example :
    (ArithmeticCertificateData.declarations.find? (fun d => d.names.contains (point 188).name)).bind
        signatureAndValue = signatureAndValue (inputPoint sourceNames (point 188)) := by decide

end VLean.TermAdmission.NatProofNatlt_succ_self
