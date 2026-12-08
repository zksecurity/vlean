/- `WellFounded.Nat.fix.go` at slot 242: structural recursion on the fuel with `Nat.rec` at motive universe
`imax u v`. The zero minor eliminates the impossible `f x < 0` through the proof at 236 and the successor minor
discharges the recursive premise through the proof at 238. -/
import Proof.TermAdmission.NatWitnessFixProofs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessFixGo
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L S Z)
open NatAddWitness.PUnitBlock (piAt)
open NatAddWitnessCases (NatSlots checkN checkS checkZ fixedConst)
open NatWitnessFixTypes (measure result inv order workerBody worker goTypeAt)
open NatDec (ltApp)
open VLean.TermAdmission.EqualityElimination (lamCheck)

private abbrev P : Expr := .sort .zero
abbrev u0 : Level := .param 0
abbrev u1 : Level := .param 1

/-! ## The exported record -/

def dumpGoType : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.sort (.param 1))) (.pi (.pi (.bvar 1) (.const 0 [])) (.pi (.pi (.bvar 2) (.pi (.pi (.bvar 3) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 4)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 2)) (.bvar 0)) (.bvar 1)) (.app (.bvar 4) (.bvar 1)))) (.app (.bvar 3) (.bvar 1)))) (.pi (.const 0 []) (.pi (.bvar 4) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 3) (.bvar 0))) (.bvar 1)) (.app (.bvar 5) (.bvar 1)))))))))
def dumpGoValue : Expr := (.lam (.sort (.param 0)) (.lam (.pi (.bvar 0) (.sort (.param 1))) (.lam (.pi (.bvar 1) (.const 0 [])) (.lam (.pi (.bvar 2) (.pi (.pi (.bvar 3) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 4)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 2)) (.bvar 0)) (.bvar 1)) (.app (.bvar 4) (.bvar 1)))) (.app (.bvar 3) (.bvar 1)))) (.lam (.const 0 []) (.app (.app (.app (.app (.const 3 [.imax (.param 0) (.param 1)]) (.lam (.const 0 []) (.pi (.bvar 5) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 4) (.bvar 0))) (.bvar 1)) (.app (.bvar 6) (.bvar 1)))))) (.lam (.bvar 4) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 3) (.bvar 0))) (.const 1 [])) (.app (.app (.const 156 [.param 1]) (.app (.bvar 5) (.bvar 1))) (.app (.app (.app (.app (.const 236 [.param 0]) (.bvar 6)) (.bvar 4)) (.bvar 1)) (.bvar 0)))))) (.lam (.const 0 []) (.lam (.pi (.bvar 5) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 4) (.bvar 0))) (.bvar 1)) (.app (.bvar 6) (.bvar 1)))) (.lam (.bvar 6) (.lam (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 5) (.bvar 0))) (.app (.const 2 []) (.bvar 2))) (.app (.app (.bvar 5) (.bvar 1)) (.lam (.bvar 8) (.lam (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 9)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 7)) (.bvar 0)) (.bvar 2)) (.app (.app (.bvar 4) (.bvar 1)) (.app (.app (.app (.app (.app (.app (.app (.const 238 [.param 0]) (.bvar 10)) (.bvar 8)) (.bvar 5)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))))))) (.bvar 0)))))))
def dumpGoProofType : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.bvar 1) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 1) (.bvar 0))) (.const 1 [])) (.const 153 [])))))
def dumpFixProofType : Expr := (.pi (.sort (.param 0)) (.pi (.pi (.bvar 0) (.const 0 [])) (.pi (.const 0 []) (.pi (.bvar 2) (.pi (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 2) (.bvar 0))) (.app (.const 2 []) (.bvar 1))) (.pi (.bvar 4) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.param 0, .succ (.zero)]) (.bvar 5)) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.bvar 4)) (.bvar 0)) (.bvar 2)) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.app (.bvar 5) (.bvar 1))) (.bvar 4)))))))))

def goType : Expr := goTypeAt u0 u1
theorem typeIdentity : goType = dumpGoType := rfl

/-! ## The value, opened over its locals -/

def Tl : Expr := .fvar 0 (.sort u0)
def Ml : Expr := .fvar 1 (result Tl u1)
def fl : Expr := .fvar 2 (measure Tl)
def Fl : Expr := .fvar 3 (worker u0 Tl Ml fl)
def nl : Expr := .fvar 4 N

def motF : Expr :=
  .lam N (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1))))
def zeroF : Expr :=
  .lam Tl (.lam (ltApp (.app fl (.bvar 0)) Z)
    (apps (.const 156 [u1]) [.app Ml (.bvar 1),apps (.const 236 [u0]) [Tl,fl,.bvar 1,.bvar 0]]))
def succF : Expr :=
  .lam N (.lam (.pi Tl (.pi (ltApp (.app fl (.bvar 0)) (.bvar 1)) (.app Ml (.bvar 1))))
    (.lam Tl (.lam (ltApp (.app fl (.bvar 0)) (.app S (.bvar 2)))
      (.app (.app Fl (.bvar 1)) (.lam Tl (.lam (inv u0 Tl fl (.bvar 0) (.bvar 2))
        (.app (.app (.bvar 4) (.bvar 1))
          (apps (.const 238 [u0]) [Tl,fl,.bvar 5,.bvar 3,.bvar 2,.bvar 1,.bvar 0]))))))))
def body : Expr := apps (.const 3 [.imax u0 u1]) [motF,zeroF,succF,nl]

def v4 : Expr := .lam N (Example.bind 4 0 body)
def v3 : Expr := .lam (worker u0 Tl Ml fl) (Example.bind 3 0 v4)
def v2 : Expr := .lam (measure Tl) (Example.bind 2 0 v3)
def v1 : Expr := .lam (result Tl u1) (Example.bind 1 0 v2)
def goValue : Expr := .lam (.sort u0) (Example.bind 0 0 v1)
theorem valueIdentity : goValue = dumpGoValue := rfl

def goName : ConLeche.Name := ((((ConLeche.Name.str .anonymous "WellFounded").str "Nat").str "fix").str "go")
def goPoint : Point := ⟨242,goName,2,goType,.definition goValue⟩

end VLean.TermAdmission.NatWitnessFixGo
