/- `Nat.bitwise._unary` at slot 251. This module checks the exact branch of the decreasing worker: the tests on
the pair, the Boolean operator on the low bits, the five `let`s, the recursive call and its result. -/
import Proof.TermAdmission.NatWitnessPairRecursion

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VLean.TermAdmission.NatWitnessBitwise
open Core Core.Admission Core.Families Core.Families.Example
open Core.Recursive (baseFull)
open Core.Families.Example.Natural (N L)
open NatAddWitnessCases (checkN fixedConst)
open NatAddWitnessCases.MatchOne (appCheckC piDefEq)
open NatAddWitness.PUnitBlock (piAt)
open NatWitnessPSigmaNat (pair pairs cases)
open NatWitnessPairFix (M size fixCall)
open NatWitnessFixTypes (inv)
open NatWitnessPairRecursion (divide modulo zeroTerm twoTerm eqN neg dec dite typedDecNat typedDiteC typedDite notTyped eqTyped)
open VLean.TermAdmission.EqualityElimination (lamCheck)

private abbrev P : Expr := .sort .zero

/-! ## The exported record -/

def dumpUnaryType : Expr := (.pi (.pi (.const 15 []) (.pi (.const 15 []) (.const 15 []))) (.pi (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.const 0 [])))
def dumpUnaryValue : Expr := (.lam (.pi (.const 15 []) (.pi (.const 15 []) (.const 15 []))) (.app (.app (.app (.app (.const 243 [.succ (.zero), .succ (.zero)]) (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 [])))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.const 0 []))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.app (.app (.app (.app (.app (.const 233 [.succ (.zero), .succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.const 0 []))) (.bvar 0)) (.lam (.const 0 []) (.lam (.const 0 []) (.bvar 1)))))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.lam (.pi (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.succ (.zero), .succ (.zero)]) (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 [])))) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.app (.app (.app (.app (.app (.const 233 [.succ (.zero), .succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.const 0 []))) (.bvar 0)) (.lam (.const 0 []) (.lam (.const 0 []) (.bvar 1)))))) (.bvar 0)) (.bvar 1)) (.const 0 []))) (.app (.app (.app (.app (.app (.app (.const 233 [.succ (.zero), .succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.pi (.pi (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.succ (.zero), .succ (.zero)]) (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 [])))) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.app (.app (.app (.app (.app (.const 233 [.succ (.zero), .succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.const 0 []))) (.bvar 0)) (.lam (.const 0 []) (.lam (.const 0 []) (.bvar 1)))))) (.bvar 0)) (.bvar 1)) (.const 0 []))) (.const 0 [])))) (.bvar 1)) (.lam (.const 0 []) (.lam (.const 0 []) (.lam (.pi (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.pi (.app (.app (.app (.app (.app (.app (.const 234 [.succ (.zero), .succ (.zero)]) (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 [])))) (.const 0 [])) (.lam (.const 0 []) (.lam (.const 0 []) (.app (.app (.app (.app (.const 79 [.zero]) (.const 0 [])) (.const 80 [])) (.bvar 1)) (.bvar 0))))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.app (.app (.app (.app (.app (.const 233 [.succ (.zero), .succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.lam (.app (.app (.const 230 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.const 0 []))) (.bvar 0)) (.lam (.const 0 []) (.lam (.const 0 []) (.bvar 1)))))) (.bvar 0)) (.app (.app (.app (.app (.const 231 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.bvar 2)) (.bvar 1))) (.const 0 []))) (.app (.app (.app (.app (.app (.const 166 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))) (.app (.app (.const 194 []) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))) (.lam (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0)))) (.app (.app (.app (.app (.app (.const 166 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 6) (.const 16 [])) (.const 17 []))) (.const 17 []))) (.app (.app (.const 195 []) (.app (.app (.bvar 6) (.const 16 [])) (.const 17 []))) (.const 17 []))) (.lam (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 6) (.const 16 [])) (.const 17 []))) (.const 17 [])) (.bvar 3))) (.lam (.app (.const 155 []) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 6) (.const 16 [])) (.const 17 []))) (.const 17 []))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))))) (.lam (.app (.const 155 []) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))) (.app (.app (.app (.app (.app (.const 166 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))) (.app (.app (.const 194 []) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))) (.lam (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0)))) (.app (.app (.app (.app (.app (.const 166 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 7) (.const 17 [])) (.const 16 []))) (.const 17 []))) (.app (.app (.const 195 []) (.app (.app (.bvar 7) (.const 17 [])) (.const 16 []))) (.const 17 []))) (.lam (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 7) (.const 17 [])) (.const 16 []))) (.const 17 [])) (.bvar 5))) (.lam (.app (.const 155 []) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 7) (.const 17 [])) (.const 16 []))) (.const 17 []))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))))) (.lam (.app (.const 155 []) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.bvar 2)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 0)) (.app (.const 32 []) (.natLit 0))))) (.letE (.const 0 []) (.app (.app (.app (.app (.app (.app (.const 148 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 149 [.zero]) (.const 0 [])) (.const 144 []))) (.bvar 4)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2)))) (.letE (.const 0 []) (.app (.app (.app (.app (.app (.app (.const 148 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 149 [.zero]) (.const 0 [])) (.const 144 []))) (.bvar 4)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2)))) (.letE (.sort (.zero)) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 6)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))) (.letE (.sort (.zero)) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 6)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))) (.letE (.const 0 []) (.app (.app (.bvar 6) (.app (.app (.app (.app (.const 231 [.succ (.zero), .succ (.zero)]) (.const 0 [])) (.lam (.const 0 []) (.const 0 []))) (.bvar 3)) (.bvar 2))) (.app (.app (.app (.const 249 []) (.bvar 8)) (.bvar 7)) (.bvar 5))) (.app (.app (.app (.app (.app (.const 166 [.succ (.zero)]) (.const 0 [])) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 12) (.app (.app (.const 165 []) (.bvar 2)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 9)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))))) (.app (.app (.const 165 []) (.bvar 1)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 8)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1))))))) (.const 17 []))) (.app (.app (.const 195 []) (.app (.app (.bvar 12) (.app (.app (.const 165 []) (.bvar 2)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 9)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))))) (.app (.app (.const 165 []) (.bvar 1)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 8)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1))))))) (.const 17 []))) (.lam (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 12) (.app (.app (.const 165 []) (.bvar 2)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 9)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))))) (.app (.app (.const 165 []) (.bvar 1)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 8)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1))))))) (.const 17 [])) (.app (.app (.app (.app (.app (.app (.const 100 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 101 [.zero]) (.const 0 [])) (.const 96 []))) (.app (.app (.app (.app (.app (.app (.const 100 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 101 [.zero]) (.const 0 [])) (.const 96 []))) (.bvar 1)) (.bvar 1))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))))) (.lam (.app (.const 155 []) (.app (.app (.app (.const 170 [.succ (.zero)]) (.const 15 [])) (.app (.app (.bvar 12) (.app (.app (.const 165 []) (.bvar 2)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 9)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1)))))) (.app (.app (.const 165 []) (.bvar 1)) (.app (.app (.const 194 []) (.app (.app (.app (.app (.app (.app (.const 308 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 309 [.zero]) (.const 0 [])) (.const 304 []))) (.bvar 8)) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 2)) (.app (.const 32 []) (.natLit 2))))) (.app (.app (.app (.const 31 [.zero]) (.const 0 [])) (.natLit 1)) (.app (.const 32 []) (.natLit 1))))))) (.const 17 []))) (.app (.app (.app (.app (.app (.app (.const 100 [.zero, .zero, .zero]) (.const 0 [])) (.const 0 [])) (.const 0 [])) (.app (.app (.const 101 [.zero]) (.const 0 [])) (.const 96 []))) (.bvar 1)) (.bvar 1))))))))))))))))) (.bvar 0))))))

/-! ## The value, built from named pieces -/

def Bl : Expr := .const 15 []
def ff : Expr := .const 16 []
def tt : Expr := .const 17 []
def opT : Expr := .pi Bl (.pi Bl Bl)
def oneTerm : Expr := NatWitnessOfNat.numeral 1
def add (a b : Expr) := NatWitnessBinary.call NatDivFuel.addPin a b
def eqB (a b : Expr) := NatModuloNamedPattern.eq L Bl a b
def decB (a b : Expr) := apps (.const 195 []) [a,b]
def decN (a b : Expr) := apps (.const 194 []) [a,b]
def opAp (op a b : Expr) := Expr.app (.app op a) b
def decide (p d : Expr) := apps (.const 165 []) [p,d]
def lam (a b : Expr) := Expr.lam a b

def op : Expr := .fvar 0 opT
def ihTy (x y : Expr) : Expr := .pi pairs (.pi (inv L pairs size (.bvar 0) (pair x y)) N)

def T1 (o : Expr) := eqB (opAp o ff tt) tt
def T2 (o : Expr) := eqB (opAp o tt ff) tt

def branchX (o y : Expr) : Expr :=
  dite (T1 o) (decB (opAp o ff tt) tt) (lam (T1 o) y) (lam (neg (T1 o)) zeroTerm)
def branchY (o x : Expr) : Expr :=
  dite (T2 o) (decB (opAp o tt ff) tt) (lam (T2 o) x) (lam (neg (T2 o)) zeroTerm)

def P1 (x : Expr) := eqN (modulo x twoTerm) oneTerm
def P2 (y : Expr) := eqN (modulo y twoTerm) oneTerm
def bit (P a : Expr) := decide P (decN (modulo a twoTerm) oneTerm)
def both (o x y P1' P2' : Expr) := opAp o (bit P1' x) (bit P2' y)

/-- The tail after the five `let`s: the recursive result `#0` is `r`. -/
def finish (o x y : Expr) : Expr :=
  dite (eqB (both o x y (.bvar 2) (.bvar 1)) tt) (decB (both o x y (.bvar 2) (.bvar 1)) tt)
    (lam (eqB (both o x y (.bvar 2) (.bvar 1)) tt) (add (add (.bvar 1) (.bvar 1)) oneTerm))
    (lam (neg (eqB (both o x y (.bvar 2) (.bvar 1)) tt)) (add (.bvar 1) (.bvar 1)))

/-- The five `let`s; `hx` is the proof that `x ≠ 0` in the exported position (`#5`). -/
def lets (o x y ih hx : Expr) : Expr :=
  .letE N (divide x twoTerm) (.letE N (divide y twoTerm) (.letE P (P1 x) (.letE P (P2 y)
    (.letE N (.app (.app ih (pair (.bvar 3) (.bvar 2))) (apps (.const 249 []) [x,y,hx])) (finish o x y)))))

def xl : Expr := .fvar 1 N
def yl : Expr := .fvar 2 N
def hxl : Expr := .fvar 4 (neg (eqN xl zeroTerm))

def branch (o x y ih : Expr) : Expr :=
  dite (eqN x zeroTerm) (decN x zeroTerm) (lam (eqN x zeroTerm) (branchX o y))
    (lam (neg (eqN x zeroTerm)) (Example.bind 4 0
      (dite (eqN y zeroTerm) (decN y zeroTerm) (lam (eqN y zeroTerm) (branchY o x))
        (lam (neg (eqN y zeroTerm)) (lets o x y ih hxl)))))

def ihl : Expr := .fvar 3 (ihTy xl yl)

def minorE (o : Expr) : Expr :=
  .lam N (Example.bind 1 0 (.lam N (Example.bind 2 0 (.lam (ihTy xl yl) (Example.bind 3 0 (branch o xl yl ihl))))))

def recTy : Expr := .pi pairs (.pi (inv L pairs size (.bvar 0) (.bvar 1)) N)
def motive : Expr := .lam pairs (.pi recTy N)
def worker (o : Expr) : Expr :=
  .lam pairs (.lam recTy (.app (cases L motive (.bvar 1) (minorE o)) (.bvar 0)))

def unaryType : Expr := .pi opT (.pi pairs N)
def unaryValue : Expr := .lam opT (Example.bind 0 0 (fixCall (worker op)))

theorem typeIdentity : unaryType = dumpUnaryType := rfl
theorem valueIdentity : unaryValue = dumpUnaryValue := rfl

end VLean.TermAdmission.NatWitnessBitwise
