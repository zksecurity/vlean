/- `Nat.div.go.match_1` at slot 184: `Nat.casesOn` on the second argument, whose zero alternative
refutes `y < 0` through `Nat.le.casesOn` and `noConfusion_of_Nat`. Every step is generic over the
Nat, order, False, Eq, HEq and constructor-index slots it reads. -/
import Proof.TermAdmission.NatDecWitness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatDivMatch
open Core Core.Admission Core.Families CoreSoundness
open Core.Recursive (baseFull)
open Core.Families.Example (plug plugCorrect appCheck piCheck bind agrees)
open Core.Families.Example.Natural (N Z S L)
open EqualityElimination (lamCheck)
open NatAddWitnessCases (casesType)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatLeFamily (constAt fvarChecked sortChecked)
open NatAddWitness.PProdBlock (piAt)
open NatOrderUnfold (ltApp)

private abbrev u : Level := .param 0
private abbrev one : Level := .succ .zero
private def Pr : Expr := .sort .zero
private def FalseC : Expr := .const 153 []
def natLe (x y : Expr) : Expr := .app (.app (.const 65 []) x) y
def eqN (a b : Expr) : Expr := apps (.const 170 [one]) [N,a,b]
def heqE (A a B b : Expr) : Expr := apps (.const 173 [.zero]) [A,a,B,b]
def feE (l : Level) (C p : Expr) : Expr := apps (.const 156 [l]) [C,p]
def ncE (a b e : Expr) : Expr := apps (.const 192 [one]) [N,.const 179 [],a,b,e]
def casesE (m x z s : Expr) : Expr := apps (.const 11 [u]) [m,x,z,s]

/-- `Nat.div.go.match_1`'s type. -/
def matchType : Expr :=
  .pi N (.pi (.pi N (.pi (ltApp (.bvar 1) (.bvar 0)) (.sort u)))
    (.pi N (.pi (ltApp (.bvar 2) (.bvar 0))
      (.pi (.pi N (.pi (ltApp (.bvar 4) (.app S (.bvar 0))) (.app (.app (.bvar 4) (.app S (.bvar 1))) (.bvar 0))))
        (.app (.app (.bvar 3) (.bvar 2)) (.bvar 1))))))

/-- The motive `Nat.casesOn` is applied to. -/
def caseMotive : Expr := .lam N (.pi (ltApp (.bvar 5) (.bvar 0)) (.app (.app (.bvar 5) (.bvar 1)) (.bvar 0)))

def stepOf (y : Expr) : Expr := .app S y

def reflGoal : Expr :=
  .pi (heqE (ltApp (.bvar 6) Z) (.bvar 1) (natLe (stepOf (.bvar 6)) (stepOf (.bvar 6)))
    (.app (.const 66 []) (stepOf (.bvar 6)))) FalseC
def stepGoal : Expr :=
  .pi (heqE (ltApp (.bvar 8) Z) (.bvar 3) (natLe (stepOf (.bvar 8)) (stepOf (.bvar 2)))
    (apps (.const 67 []) [stepOf (.bvar 8),.bvar 2,.bvar 1])) FalseC
def refuteMotive : Expr :=
  .lam N (.lam (natLe (stepOf (.bvar 6)) (.bvar 0))
    (.pi (eqN Z (.bvar 1)) (.pi (heqE (ltApp (.bvar 8) Z) (.bvar 3) (natLe (stepOf (.bvar 8)) (.bvar 2)) (.bvar 1)) FalseC)))
def reflCase : Expr :=
  .lam (eqN Z (stepOf (.bvar 5))) (feE .zero reflGoal (ncE Z (stepOf (.bvar 6)) (.bvar 0)))
def stepCase : Expr :=
  .lam N (.lam (natLe (stepOf (.bvar 6)) (.bvar 0)) (.lam (eqN Z (stepOf (.bvar 1)))
    (feE .zero stepGoal (ncE Z (stepOf (.bvar 2)) (.bvar 0)))))

/-- The refutation of `y < 0`: `Nat.le.casesOn` on `succ y ≤ 0` with two `noConfusion` branches. -/
def refute : Expr :=
  apps (.const 69 []) [stepOf (.bvar 5),refuteMotive,Z,.bvar 0,reflCase,stepCase,
    apps (.const 171 [one]) [N,Z],apps (.const 174 [.zero]) [ltApp (.bvar 5) Z,.bvar 0]]

def zeroCase : Expr :=
  .lam (ltApp (.bvar 4) Z) (feE u (.app (.app (.bvar 4) Z) (.bvar 0)) refute)

def succCase : Expr :=
  .lam N (.lam (ltApp (.bvar 5) (.app S (.bvar 0))) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))

/-- `Nat.div.go.match_1`'s value. -/
def matchValue : Expr :=
  .lam N (.lam (.pi N (.pi (ltApp (.bvar 1) (.bvar 0)) (.sort u)))
    (.lam N (.lam (ltApp (.bvar 2) (.bvar 0))
      (.lam (.pi N (.pi (ltApp (.bvar 4) (.app S (.bvar 0))) (.app (.app (.bvar 4) (.app S (.bvar 1))) (.bvar 0))))
        (.app (casesE caseMotive (.bvar 2) zeroCase succCase) (.bvar 1))))))

def matchName : ConLeche.Name := (ConLeche.natName.str "div").str "go" |>.str "match_1"
def matchPoint : Point := ⟨184,matchName,1,matchType,.definition matchValue⟩


/-! ## The exported types of the constants the matcher applies -/

def eqType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))))
def eqReflType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.app (.app (.app (.const 170 [(.param 0)]) (.bvar 1)) (.bvar 0)) (.bvar 0))))
def heqType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.pi (.sort (.param 0)) (.pi (.bvar 0) (.sort .zero)))))
def heqReflType : Expr := (.pi (.sort (.param 0)) (.pi (.bvar 0) (.app (.app (.app (.app (.const 173 [(.param 0)]) (.bvar 1)) (.bvar 0)) (.bvar 1)) (.bvar 0))))
def feType : Expr := (.pi (.sort (.param 0)) (.pi (.const 153 []) (.bvar 1)))
/-- `noConfusion_of_Nat`'s type, with `True` at `tr` and `Nat.beq` at `bq`. -/
def ncType (tr bq : Nat) : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.bvar 1) (.pi (.bvar 2) (.pi (.app (.app (.app (.const 170 [(.param 0)]) (.bvar 3)) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.app (.const 18 [(.succ .zero)]) (.lam (.const 15 []) (.sort .zero))) (.const 153 [])) (.const tr [])) (.app (.app (.const bq []) (.app (.bvar 3) (.bvar 2))) (.app (.bvar 3) (.bvar 1)))))))))

/-- What the matcher reads from the history. -/
structure Slots (tr bq : Nat) (G : Context) : Prop where
  nat : G.1.constType 0 0 (.sort L) 0
  succTy : G.1.constType 2 0 (.pi N N) 0
  zeroTy : G.1.constType 1 0 N 0
  cases : G.1.constType 11 1 casesType 0
  ltFormer : G.1.constType 79 1 NatWitnessLT.projType 0
  ltInst : G.1.constType 80 0 NatWitnessLT.instType 0
  leFormer : G.1.constType 65 0 NatLeFamily.formerType 0
  leRefl : G.1.constType 66 0 NatLeFamily.reflType 0
  leStep : G.1.constType 67 0 NatLeFamily.stepType 0
  leCases : G.1.constType 69 0 NatLeFamily.casesType 0
  falseTy : G.1.constType 153 0 Pr 0
  falseElim : G.1.constType 156 1 feType 0
  eqF : G.1.constType 170 1 eqType 0
  eqR : G.1.constType 171 1 eqReflType 0
  heqF : G.1.constType 173 1 heqType 0
  heqR : G.1.constType 174 1 heqReflType 0
  heqClass : G.1.natOpClass 173 = 0
  heqElim : G.1.eliminator 173 = false
  ctorIdx : G.1.constType 179 0 NatDec.ctorIdxType 0
  noConf : G.1.constType 192 1 (ncType tr bq) 0
  ltUnfold : NatOrderUnfold.LtUnfold G
  natLtValue : G.1.constValue 70 NatLt.ltValue 0
  natLtType : G.1.constType 70 0 NatLt.ltType 0
  natLtClass : G.1.natOpClass 70 = 0
  natLtElim : G.1.eliminator 70 = false
  leClass : G.1.natOpClass 65 = 0
  leElim : G.1.eliminator 65 = false

section Identity
set_option maxRecDepth 100000
def dumpType : Expr := (.pi (.const 0 []) (.pi (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0)) (.sort (.param 0)))) (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 2)) (.bvar 0)) (.pi (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 4)) (.app (.const 2 []) (.bvar 0))) (.app (.app (.bvar 4) (.app (.const 2 []) (.bvar 1))) (.bvar 0)))) (.app (.app (.bvar 3) (.bvar 2)) (.bvar 1)))))))
def dumpValue : Expr := (.lam (.const 0 []) (.lam (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0)) (.sort (.param 0)))) (.lam (.const 0 []) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 2)) (.bvar 0)) (.lam (.pi (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 4)) (.app (.const 2 []) (.bvar 0))) (.app (.app (.bvar 4) (.app (.const 2 []) (.bvar 1))) (.bvar 0)))) (.app (.app (.app (.app (.app (.const 11 [(.param 0)]) (.lam (.const 0 []) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 5)) (.bvar 0)) (.app (.app (.bvar 5) (.bvar 1)) (.bvar 0))))) (.bvar 2)) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 4)) (.const 1 [])) (.app (.app (.const 156 [(.param 0)]) (.app (.app (.bvar 4) (.const 1 [])) (.bvar 0))) (.app (.app (.app (.app (.app (.app (.app (.app (.const 69 []) (.app (.const 2 []) (.bvar 5))) (.lam (.const 0 []) (.lam (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 6))) (.bvar 0)) (.pi (.app (.app (.app (.const 170 [(.succ .zero)]) (.const 0 [])) (.const 1 [])) (.bvar 1)) (.pi (.app (.app (.app (.app (.const 173 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 8)) (.const 1 []))) (.bvar 3)) (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 8))) (.bvar 2))) (.bvar 1)) (.const 153 [])))))) (.const 1 [])) (.bvar 0)) (.lam (.app (.app (.app (.const 170 [(.succ .zero)]) (.const 0 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 5))) (.app (.app (.const 156 [.zero]) (.pi (.app (.app (.app (.app (.const 173 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 6)) (.const 1 []))) (.bvar 1)) (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 6))) (.app (.const 2 []) (.bvar 6)))) (.app (.const 66 []) (.app (.const 2 []) (.bvar 6)))) (.const 153 []))) (.app (.app (.app (.app (.app (.const 192 [(.succ .zero)]) (.const 0 [])) (.const 179 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 6))) (.bvar 0))))) (.lam (.const 0 []) (.lam (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 6))) (.bvar 0)) (.lam (.app (.app (.app (.const 170 [(.succ .zero)]) (.const 0 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 1))) (.app (.app (.const 156 [.zero]) (.pi (.app (.app (.app (.app (.const 173 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 8)) (.const 1 []))) (.bvar 3)) (.app (.app (.const 65 []) (.app (.const 2 []) (.bvar 8))) (.app (.const 2 []) (.bvar 2)))) (.app (.app (.app (.const 67 []) (.app (.const 2 []) (.bvar 8))) (.bvar 2)) (.bvar 1))) (.const 153 []))) (.app (.app (.app (.app (.app (.const 192 [(.succ .zero)]) (.const 0 [])) (.const 179 [])) (.const 1 [])) (.app (.const 2 []) (.bvar 2))) (.bvar 0))))))) (.app (.app (.const 171 [(.succ .zero)]) (.const 0 [])) (.const 1 []))) (.app (.app (.const 174 [.zero]) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 5)) (.const 1 []))) (.bvar 0)))))) (.lam (.const 0 []) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 5)) (.app (.const 2 []) (.bvar 0))) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))) (.bvar 1)))))))

theorem typeIdentity : matchType = dumpType := rfl
theorem valueIdentity : matchValue = dumpValue := rfl
end Identity

end VLean.TermAdmission.NatDivMatch
