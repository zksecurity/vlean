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

def minorInferT : Expr :=
  .pi N (Example.bind 1 0 (.pi N (Example.bind 2 0 (.pi (ihTy xl yl) (Example.bind 3 0 N)))))

/-! ## Typing the branch -/

structure Slots (G : Context) : Prop where
  base : NatWitnessPairRecursion.Slots G
  add : NatWitnessBinary.Slots G NatDivFuel.addPin 92 97 81
  one : Core.Check G.1 G.2 oneTerm N
  bool : G.1.constType 15 0 (.sort L) 0
  falseTy : G.1.constType 16 0 Bl 0
  trueTy : G.1.constType 17 0 Bl 0
  decBool : G.1.constType 195 0 (NatWitnessDecEqAlias.instanceType true) 0
  decSlotsB : NatWitnessDecEqAlias.InstanceSlots true G
  decide : G.1.constType 165 0 DecidableClass.projType 0
  proof : G.1.constType 249 0 (NatWitnessPairRecursion.proofType true) 0

section Typing
variable {G : Context}

theorem typeBool (s : Slots G) : Core.Check G.1 G.2 Bl (.sort L) := fixedConst s.bool rfl rfl rfl
theorem typeFalse (s : Slots G) : Core.Check G.1 G.2 ff Bl := fixedConst s.falseTy rfl rfl rfl
theorem typeTrue (s : Slots G) : Core.Check G.1 G.2 tt Bl := fixedConst s.trueTy rfl rfl rfl
theorem typeOp : Core.Check G.1 G.2 op opT := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem typeLocal (i : Nat) : Core.Check G.1 G.2 (.fvar i N) N := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)

theorem typeOpAp (s : Slots G) {o a b : Expr} (to : Core.Check G.1 G.2 o opT) (ta : Core.Check G.1 G.2 a Bl)
    (tb : Core.Check G.1 G.2 b Bl) (lo : o.lbr = 0) (la : a.lbr = 0) (lb : b.lbr = 0) :
    Core.Check G.1 G.2 (opAp o a b) Bl := by
  have h1 := appCheck (Γ := G) (A := Bl) (B := .pi Bl Bl) to ta la (by decide) ⟨by simp [Expr.lbr,lo,la,opT,Bl],rfl⟩
  exact appCheck (Γ := G) (A := Bl) (B := Bl) h1 tb lb (by decide) ⟨by simp [Expr.lbr,lo,la,lb,opAp,Bl],rfl⟩

theorem typeEqB (s : Slots G) {a b : Expr} (ta : Core.Check G.1 G.2 a Bl) (tb : Core.Check G.1 G.2 b Bl)
    (la : a.lbr = 0) (lb : b.lbr = 0) : Core.Check G.1 G.2 (eqB a b) P :=
  NatModuloNamedPattern.typedEq s.base.eq L (typeBool s) ta tb rfl la lb

theorem typedDecB (s : Slots G) {a b : Expr} (ta : Core.Check G.1 G.2 a Bl) (tb : Core.Check G.1 G.2 b Bl)
    (ca : a.lbr = 0) (cb : b.lbr = 0) : Core.Check G.1 G.2 (decB a b) (dec (eqB a b)) := by
  have c := fixedConst s.decBool rfl rfl rfl
  have f := NatDivMatch.appCheckR (Γ := G) (A := Bl) (A' := Bl) (B := .pi Bl (dec (eqB (.bvar 1) (.bvar 0))))
    c (NatWitnessDecEqAlias.instanceRed s.decSlotsB) ta (fun h => (h rfl).elim) ca (by decide)
    ⟨ca,by simp [Expr.lbr,eqB,NatModuloNamedPattern.eq,apps,Bl,plug,ca,dec]⟩
  have f' : Core.Check G.1 G.2 (.app (.const 195 []) a) (.pi Bl (dec (eqB a (.bvar 0)))) := f
  have g := appCheck (Γ := G) (A := Bl) (B := dec (eqB a (.bvar 0))) f' tb cb
    (by simp [Expr.lbr,eqB,NatModuloNamedPattern.eq,apps,Bl,ca,dec])
    ⟨by simp [Expr.lbr,ca,cb],by
      simp [Expr.lbr,eqB,NatModuloNamedPattern.eq,apps,Bl,plug,ca,cb,dec,NatAddGo.plugClosed _ ca]⟩
  simpa [apps,decB,eqB,NatModuloNamedPattern.eq,dec,plug,Bl,NatAddGo.plugClosed _ ca] using g

/-- A closed hypothesis lambda over a closed natural body. -/
theorem lamConst (d : Nat) {D e : Expr} {l : Level} (dom : Core.Check G.1 G.2 D (.sort l))
    (val : Core.Check G.1 G.2 e N) (le : e.lbr = 0) (ld : D.lbr = 0) (hd : (Expr.lam D e).fvb ≤ d) :
    Core.Check G.1 G.2 (.lam D e) (.pi D N) := by
  have h := lamCheck (Γ := G) (d := d) (D := D) (b := e) (T := N) (l := l) dom
    (by rw [NatDivMatch.plugSelf _ e 0 (by omega)]; exact val) hd
    ⟨by simp [Expr.lbr,le,ld],by simp [Expr.lbr,ld,N,Example.bind]⟩ (by simp [agrees,N]) (by simp [Example.bind,N,Expr.fvb])
  exact h



theorem typeBranchX (s : Slots G) : Core.Check G.1 G.2 (branchX op yl) N := by
  have a1 : Core.Check G.1 G.2 (opAp op ff tt) Bl := typeOpAp s typeOp (typeFalse s) (typeTrue s) rfl rfl rfl
  have tp : Core.Check G.1 G.2 (T1 op) P := typeEqB s a1 (typeTrue s) (by decide) rfl
  have td : Core.Check G.1 G.2 (decB (opAp op ff tt) tt) (dec (T1 op)) := typedDecB s a1 (typeTrue s) (by decide) rfl
  have ta := lamConst 20 tp (typeLocal 2) rfl (by decide) (by decide)
  have tn := NatWitnessPairRecursion.notTyped s.base tp (by decide)
  have tb := lamConst 20 tn s.base.zero rfl (by decide) (by decide)
  exact typedDite s.base tp td ta tb (by decide) (by decide) (by decide) (by decide)

theorem typeBranchY (s : Slots G) : Core.Check G.1 G.2 (branchY op xl) N := by
  have a1 : Core.Check G.1 G.2 (opAp op tt ff) Bl := typeOpAp s typeOp (typeTrue s) (typeFalse s) rfl rfl rfl
  have tp : Core.Check G.1 G.2 (T2 op) P := typeEqB s a1 (typeTrue s) (by decide) rfl
  have td : Core.Check G.1 G.2 (decB (opAp op tt ff) tt) (dec (T2 op)) := typedDecB s a1 (typeTrue s) (by decide) rfl
  have ta := lamConst 20 tp (typeLocal 1) rfl (by decide) (by decide)
  have tn := NatWitnessPairRecursion.notTyped s.base tp (by decide)
  have tb := lamConst 20 tn s.base.zero rfl (by decide) (by decide)
  exact typedDite s.base tp td ta tb (by decide) (by decide) (by decide) (by decide)

/-- The rule for a `let` whose value has exactly the declared type. -/
theorem checkLet {a v b t s' : Expr} {u : Level} (da : Core.Check G.1 G.2 a s') (hs : s' = .sort u)
    (hv : Core.Check G.1 G.2 v a) (hb : Core.Check G.1 G.2 (plug [v] 0 b) t) (lv : v.lbr = 0) (bb : b.lbr ≤ 1)
    (cl : closedPair (.letE a v b) t) : Core.Check G.1 G.2 (.letE a v b) t :=
  baseFull (.check_let a v b (plug [v] 0 b) t s' a u (plugCorrect [v] (by simp [arrayLbr,lv]) b 0 bb) da (.inl hs)
    hv (fun h => (h rfl).elim) hb cl)

def qxv : Expr := divide xl twoTerm
def qyv : Expr := divide yl twoTerm
def rv : Expr := .app (.app ihl (pair qxv qyv)) (apps (.const 249 []) [xl,yl,hxl])
def finishC : Expr :=
  dite (eqB (both op xl yl (P1 xl) (P2 yl)) tt) (decB (both op xl yl (P1 xl) (P2 yl)) tt)
    (lam (eqB (both op xl yl (P1 xl) (P2 yl)) tt) (add (add rv rv) oneTerm))
    (lam (neg (eqB (both op xl yl (P1 xl) (P2 yl)) tt)) (add rv rv))

theorem typeModulo (s : Slots G) {a : Expr} (ta : Core.Check G.1 G.2 a N) (ca : a.lbr = 0) :
    Core.Check G.1 G.2 (modulo a twoTerm) N :=
  NatWitnessBinary.checked s.base.fix.pairs.nat s.base.mod ta s.base.two ca rfl

theorem typeDivide (s : Slots G) {a : Expr} (ta : Core.Check G.1 G.2 a N) (ca : a.lbr = 0) :
    Core.Check G.1 G.2 (divide a twoTerm) N :=
  NatWitnessBinary.checked s.base.fix.pairs.nat s.base.div ta s.base.two ca rfl

theorem lbrN : N.lbr = 0 := rfl
theorem lbrTwo : twoTerm.lbr = 0 := by decide
theorem lbrOne : oneTerm.lbr = 0 := by decide
theorem lbrZero : zeroTerm.lbr = 0 := by decide
theorem lbrEqN {a b : Expr} (ha : a.lbr = 0) (hb : b.lbr = 0) : (eqN a b).lbr = 0 := by
  simp [eqN,NatModuloNamedPattern.eq,apps,Expr.lbr,ha,hb,lbrN]
theorem lbrMod {a : Expr} (ha : a.lbr = 0) : (modulo a twoTerm).lbr = 0 := by
  simp [modulo,NatWitnessBinary.call,apps,Expr.lbr,ha,lbrTwo,lbrN]
theorem lbrDiv {a : Expr} (ha : a.lbr = 0) : (divide a twoTerm).lbr = 0 := by
  simp [divide,NatWitnessBinary.call,apps,Expr.lbr,ha,lbrTwo,lbrN]
theorem lbrDecN {a b : Expr} (ha : a.lbr = 0) (hb : b.lbr = 0) : (apps (.const 194 []) [a,b]).lbr = 0 := by
  simp [apps,Expr.lbr,ha,hb]
theorem lbrPair {a b : Expr} (ha : a.lbr = 0) (hb : b.lbr = 0) : (pair a b).lbr = 0 := by
  simp [pair,apps,Expr.lbr,ha,hb,lbrN,NatWitnessPSigmaNat.fibers]

theorem typeBit (s : Slots G) {a : Expr} (ta : Core.Check G.1 G.2 a N) (ca : a.lbr = 0) :
    Core.Check G.1 G.2 (bit (P1 a) a) Bl := by
  have m := typeModulo s ta ca
  have d := typedDecNat s.base m s.one (lbrMod ca) lbrOne
  have e := NatWitnessPairRecursion.eqTyped s.base m s.one (lbrMod ca) lbrOne
  have f := appCheck (Γ := G) (A := P) (B := .pi (.app (.const 162 []) (.bvar 0)) Bl)
    (fixedConst s.decide rfl rfl rfl) e (lbrEqN (lbrMod ca) lbrOne) (by decide)
    ⟨by simp [Expr.lbr,lbrEqN (lbrMod ca) lbrOne],by simp [Expr.lbr,plug,lbrEqN (lbrMod ca) lbrOne,Bl,dec]⟩
  have f' : Core.Check G.1 G.2 (.app (.const 165 []) (eqN (modulo a twoTerm) oneTerm))
      (.pi (dec (eqN (modulo a twoTerm) oneTerm)) Bl) := by
    simpa [plug,dec,Bl,NatAddGo.plugClosed _ (lbrEqN (lbrMod ca) lbrOne)] using f
  have g := appCheck (Γ := G) (A := dec (eqN (modulo a twoTerm) oneTerm)) (B := Bl) f' d
    (lbrDecN (lbrMod ca) lbrOne) (by decide)
    ⟨by simp [Expr.lbr,lbrEqN (lbrMod ca) lbrOne,lbrDecN (lbrMod ca) lbrOne],rfl⟩
  simpa [bit,P1,decide,decN,apps,plug,Bl] using g

theorem typeRv (s : Slots G) (hx : Core.Check G.1 G.2 hxl (neg (eqN xl zeroTerm))) :
    Core.Check G.1 G.2 rv N := by
  have ih : Core.Check G.1 G.2 ihl (ihTy xl yl) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have qx := typeDivide s (typeLocal (G := G) 1) rfl
  have qy := typeDivide s (typeLocal (G := G) 2) rfl
  have pq := NatWitnessPSigmaNat.typedPair s.base.fix.pairs qx qy (lbrDiv rfl) (lbrDiv rfl)
  have c1 := appCheck (Γ := G) (A := pairs) (B := .pi (inv L pairs size (.bvar 0) (pair xl yl)) N) ih pq
    (lbrPair (lbrDiv rfl) (lbrDiv rfl)) (by decide) ⟨by decide,by decide⟩
  have pc : Core.Check G.1 G.2 (.const 249 []) (NatWitnessPairRecursion.proofType true) := fixedConst s.proof rfl rfl rfl
  have pa := appCheck (Γ := G) (A := N) (B := _) pc (typeLocal 1) rfl (by decide) ⟨by decide,by decide⟩
  have pb := appCheck (Γ := G) (A := N) (B := _) pa (typeLocal 2) rfl (by decide) ⟨by decide,by decide⟩
  have pd := appCheck (Γ := G) (A := _) (B := _) pb hx rfl (by decide) ⟨by decide,by decide⟩
  exact appCheck (Γ := G) (A := inv L pairs size (pair qxv qyv) (pair xl yl)) (B := N) c1 pd (by decide)
    (by decide) ⟨by decide,by decide⟩

theorem typeFinish (s : Slots G) (hx : Core.Check G.1 G.2 hxl (neg (eqN xl zeroTerm))) :
    Core.Check G.1 G.2 finishC N := by
  have b1 := typeBit s (typeLocal (G := G) 1) rfl
  have b2 := typeBit s (typeLocal (G := G) 2) rfl
  have tb : Core.Check G.1 G.2 (both op xl yl (P1 xl) (P2 yl)) Bl :=
    typeOpAp s typeOp b1 b2 rfl (by decide) (by decide)
  have tp := typeEqB s tb (typeTrue s) (by decide) rfl
  have td := typedDecB s tb (typeTrue s) (by decide) rfl
  have r := typeRv s hx
  have r2 : Core.Check G.1 G.2 (add rv rv) N :=
    NatWitnessBinary.checked s.base.fix.pairs.nat s.add r r (by decide) (by decide)
  have r3 : Core.Check G.1 G.2 (add (add rv rv) oneTerm) N :=
    NatWitnessBinary.checked s.base.fix.pairs.nat s.add r2 s.one (by decide) lbrOne
  have ta := lamConst 20 tp r3 (by decide) (by decide) (by decide)
  have tn := NatWitnessPairRecursion.notTyped s.base tp (by decide)
  have tb' := lamConst 20 tn r2 (by decide) (by decide) (by decide)
  exact typedDite s.base tp td ta tb' (by decide) (by decide) (by decide) (by decide)

theorem typeP (s : Slots G) {a : Expr} (ta : Core.Check G.1 G.2 a N) (ca : a.lbr = 0) :
    Core.Check G.1 G.2 (P1 a) P :=
  NatWitnessPairRecursion.eqTyped s.base (typeModulo s ta ca) s.one (lbrMod ca) lbrOne

theorem typeLets (s : Slots G) (hx : Core.Check G.1 G.2 hxl (neg (eqN xl zeroTerm))) :
    Core.Check G.1 G.2 (lets op xl yl ihl hxl) N := by
  have sortP : Core.Check G.1 G.2 P (.sort (.succ .zero)) := baseFull (.check_sort _ ⟨rfl,rfl⟩)
  refine checkLet (a := N) (v := divide xl twoTerm) (t := N) (s' := .sort L) (u := L)
    (checkN s.base.fix.pairs.nat) rfl (typeDivide s (typeLocal 1) rfl) ?_ (lbrDiv rfl) (by decide) ⟨by decide,by decide⟩
  refine checkLet (a := N) (v := divide yl twoTerm) (t := N) (s' := .sort L) (u := L)
    (checkN s.base.fix.pairs.nat) rfl (typeDivide s (typeLocal 2) rfl) ?_ (lbrDiv rfl) (by decide) ⟨by decide,by decide⟩
  refine checkLet (a := P) (v := P1 xl) (t := N) (s' := .sort (.succ .zero)) (u := .succ .zero)
    sortP rfl (typeP s (typeLocal 1) rfl) ?_ (by decide) (by decide) ⟨by decide,by decide⟩
  refine checkLet (a := P) (v := P2 yl) (t := N) (s' := .sort (.succ .zero)) (u := .succ .zero)
    sortP rfl (typeP s (typeLocal 2) rfl) ?_ (by decide) (by decide) ⟨by decide,by decide⟩
  refine checkLet (a := N) (v := rv) (t := N) (s' := .sort L) (u := L)
    (checkN s.base.fix.pairs.nat) rfl (typeRv s hx) ?_ (by decide) (by decide) ⟨by decide,by decide⟩
  exact typeFinish s hx

theorem lamBind {d : Nat} {D e T : Expr} {k : Level}
    (dom : Core.Check G.1 G.2 D (.sort k)) (val : Core.Check G.1 G.2 e T)
    (fresh : (Expr.lam D (Example.bind d 0 e)).fvb ≤ d)
    (closed : closedPair (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)))
    (scope : agrees d D T) (small : (Example.bind d 0 T).fvb ≤ d)
    (opened : plug [.fvar d D] 0 (Example.bind d 0 e) = e) :
    Core.Check G.1 G.2 (.lam D (Example.bind d 0 e)) (.pi D (Example.bind d 0 T)) :=
  lamCheck (b := Example.bind d 0 e) dom (by rw [opened]; exact val) fresh closed scope small

/-- The exported branch, over the operator `op`, the pair `x y` and the induction hypothesis `ih`. -/
theorem typeBranch (s : Slots G) : Core.Check G.1 G.2 (branch op xl yl ihl) N := by
  have hx : Core.Check G.1 G.2 hxl (neg (eqN xl zeroTerm)) := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have px := NatWitnessPairRecursion.eqTyped s.base (typeLocal (G := G) 1) s.base.zero rfl lbrZero
  have py := NatWitnessPairRecursion.eqTyped s.base (typeLocal (G := G) 2) s.base.zero rfl lbrZero
  have dx := typedDecNat s.base (typeLocal (G := G) 1) s.base.zero rfl lbrZero
  have dy := typedDecNat s.base (typeLocal (G := G) 2) s.base.zero rfl lbrZero
  have nx := NatWitnessPairRecursion.notTyped s.base px (by decide)
  have ny := NatWitnessPairRecursion.notTyped s.base py (by decide)
  have inner : Core.Check G.1 G.2
      (dite (eqN yl zeroTerm) (decN yl zeroTerm) (lam (eqN yl zeroTerm) (branchY op xl))
        (lam (neg (eqN yl zeroTerm)) (lets op xl yl ihl hxl))) N :=
    typedDite s.base py dy (lamConst 20 py (typeBranchY s) (by decide) (by decide) (by decide))
      (lamConst 20 ny (typeLets s hx) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  have ta := lamConst 20 px (typeBranchX s) (by decide) (by decide) (by decide)
  have tb := lamBind (G := G) (d := 4) (D := neg (eqN xl zeroTerm)) (e := dite (eqN yl zeroTerm) (decN yl zeroTerm)
      (lam (eqN yl zeroTerm) (branchY op xl)) (lam (neg (eqN yl zeroTerm)) (lets op xl yl ihl hxl))) (T := N)
    (k := .zero) nx inner (by decide) ⟨by decide,by decide⟩ (by simp [agrees,N]) (by simp [Example.bind,N,Expr.fvb]) rfl
  exact typedDite s.base px dx ta tb (by decide) (by decide) (by decide) (by decide)

theorem ihSort (s : Slots G) : Core.Check G.1 G.2 (ihTy xl yl) (.sort L) := by
  have iv := NatWitnessFixTypes.invTypedC s.base.inv L (NatWitnessPSigmaNat.typePairs s.base.fix.pairs)
    (NatWitnessPairFix.sizeTyped s.base.fix) (fun _ => NatWitnessPairFix.sizeConv s.base.fix)
    (typeLocal (G := G) 5 |> fun _ => (baseFull (.check_fvar 5 pairs ⟨rfl,rfl⟩) : Core.Check G.1 G.2 (.fvar 5 pairs) pairs))
    (NatWitnessPSigmaNat.typedPair s.base.fix.pairs (typeLocal 1) (typeLocal 2) rfl rfl) rfl rfl (by decide) rfl
  have c := piAt (Γ := G) (d := 6) (A := inv L pairs size (.fvar 5 pairs) (pair xl yl)) (B := N) iv (checkN s.base.fix.pairs.nat)
    (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (A := pairs) (NatWitnessPSigmaNat.typePairs s.base.fix.pairs) c (.limax_same _)
    (by decide) (by decide) rfl rfl

theorem minorChecked (s : Slots G) : Core.Check G.1 G.2 (minorE op) minorInferT := by
  have b := typeBranch s
  have l3 := lamBind (G := G) (d := 3) (D := ihTy xl yl) (e := branch op xl yl ihl) (T := N) (ihSort s) b (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,xl,yl,ihl,hxl,ihTy,pairs,pair,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,branch,lets,lam,NatDec.ltApp]) (by simp [agrees,Example.bind,xl,yl,ihl,hxl,ihTy,pairs,pair,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,branch,lets,lam,NatDec.ltApp]) rfl
  have l2 := lamBind (G := G) (d := 2) (D := N) (e := .lam (ihTy xl yl) (Example.bind 3 0 (branch op xl yl ihl)))
    (T := .pi (ihTy xl yl) (Example.bind 3 0 N)) (checkN s.base.fix.pairs.nat) l3 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,xl,yl,ihl,hxl,ihTy,pairs,pair,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,branch,lets,lam,NatDec.ltApp]) (by simp [agrees,Example.bind,xl,yl,ihl,hxl,ihTy,pairs,pair,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,branch,lets,lam,NatDec.ltApp]) rfl
  have l1 := lamBind (G := G) (d := 1) (D := N)
    (e := .lam N (Example.bind 2 0 (.lam (ihTy xl yl) (Example.bind 3 0 (branch op xl yl ihl)))))
    (T := .pi N (Example.bind 2 0 (.pi (ihTy xl yl) (Example.bind 3 0 N)))) (checkN s.base.fix.pairs.nat) l2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,xl,yl,ihl,hxl,ihTy,pairs,pair,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,branch,lets,lam,NatDec.ltApp]) (by simp [agrees,Example.bind,xl,yl,ihl,hxl,ihTy,pairs,pair,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,branch,lets,lam,NatDec.ltApp]) rfl
  exact l1

theorem piOfRed' {e a b : Expr} {mode : Bool} (r : Core.Red G.1 G.2 e (.pi a b)) (le : e.lbr = 0)
    (lt : (Expr.pi a b).lbr = 0) : Core.DefEq G.1 G.2 (.pi a b) e mode :=
  baseFull (.defeq_symm _ _ true mode
    (baseFull (.defeq_red _ _ _ true true false r (fun h => nomatch h) (fun _ => rfl)
      (fun _ => .shape_other _ _ [] (.spine_head _ (fun _ _ h => nomatch h)) trivial) ⟨le,lt,.inr rfl⟩))
    ⟨lt,le,.inr rfl⟩)

theorem piDefEq2 {A A' S T : Expr} {d : Nat} {mode : Bool} (dom : Core.DefEq G.1 G.2 A A' true)
    (f1 : (Expr.pi A S).fvb ≤ d) (f2 : (Expr.pi A' T).fvb ≤ d) (b1 : S.lbr ≤ 1) (b2 : T.lbr ≤ 1)
    (cl1 : (Expr.pi A S).lbr = 0) (cl2 : (Expr.pi A' T).lbr = 0)
    (body : Core.DefEq G.1 G.2 (plug [.fvar d A] 0 S) (plug [.fvar d A] 0 T) true) :
    Core.DefEq G.1 G.2 (.pi A S) (.pi A' T) mode :=
  baseFull (.defeq_pi _ _ _ _ _ _ d true mode (fun _ => dom) f1 f2
    (plugCorrect [.fvar d A] rfl S 0 b1) (plugCorrect [.fvar d A] rfl T 0 b2) (fun _ => body) ⟨cl1,cl2,Or.inr rfl⟩)

theorem minorConv (s : Slots G) :
    Core.DefEq G.1 G.2 minorInferT (NatWitnessPSigmaNat.minorType motive) true := by
  apply NatAddWitnessCases.MatchOne.piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine piDefEq2 (d := 2) ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  · exact NatWitnessPSigmaNat.toFiber s.base.fix.pairs xl rfl
  · exact piOfRed' (e := .app motive (pair xl yl)) (a := ihTy xl yl)
      (b := N) (Recursive.betaChainRow (k := 0) rfl rfl) (by decide) (by decide)

def pl : Expr := .fvar 1 pairs
def recP : Expr := .pi pairs (.pi (inv L pairs size (.bvar 0) pl) N)
def ihW : Expr := .fvar 2 recP

theorem recSort (s : NatWitnessPairRecursion.Slots G) : Core.Check G.1 G.2 recP (.sort L) := by
  have pp : Core.Check G.1 G.2 pl pairs := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  have iv := NatWitnessFixTypes.invTypedC s.inv L (NatWitnessPSigmaNat.typePairs s.fix.pairs)
    (NatWitnessPairFix.sizeTyped s.fix) (fun _ => NatWitnessPairFix.sizeConv s.fix)
    (baseFull (.check_fvar 5 pairs ⟨rfl,rfl⟩) : Core.Check G.1 G.2 (.fvar 5 pairs) pairs) pp rfl rfl rfl rfl
  have c := piAt (Γ := G) (d := 6) (A := inv L pairs size (.fvar 5 pairs) pl) (B := N) iv (checkN s.fix.pairs.nat)
    (.limax_zero_l _) (by decide) (by decide) rfl rfl
  exact piAt (Γ := G) (d := 5) (A := pairs) (NatWitnessPSigmaNat.typePairs s.fix.pairs) c (.limax_same _)
    (by decide) (by decide) rfl rfl

theorem motiveChecked (s : NatWitnessPairRecursion.Slots G) : Core.Check G.1 G.2 motive (.pi pairs (.sort L)) := by
  have c := piAt (Γ := G) (d := 2) (A := recP) (B := N) (recSort s) (checkN s.fix.pairs.nat) (.limax_same _)
    (by decide) (by decide) rfl rfl
  exact lamCheck (Γ := G) (d := 1) (D := pairs) (b := .pi recTy N) (T := .sort L) (l := L)
    (NatWitnessPSigmaNat.typePairs s.fix.pairs) c (by decide) ⟨by decide,by decide⟩
    (by simp [agrees,Example.bind,N,recP,recTy,pairs,inv,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,pl]) (by decide)

theorem casesChecked (s : Slots G) :
    Core.Check G.1 G.2 (cases L motive pl (minorE op)) (.app motive pl) :=
  NatWitnessPSigmaNat.typedCasesC s.base.fix.pairs (motiveChecked s.base) (baseFull (.check_fvar _ _ ⟨rfl,rfl⟩))
    (minorChecked s) (fun _ => minorConv s) (by decide) (by decide) (by decide)

theorem bodyChecked (s : Slots G) : Core.Check G.1 G.2 (.app (cases L motive pl (minorE op)) ihW) N := by
  have ih : Core.Check G.1 G.2 ihW recP := baseFull (.check_fvar _ _ ⟨rfl,rfl⟩)
  exact NatDivMatch.appCheckR (Γ := G) (A := recP) (A' := recP) (B := N) (casesChecked s)
    (Recursive.betaChainRow (k := 0) (t := .pi recP N) rfl rfl) ih (fun h => (h rfl).elim) (by decide) (by decide)
    ⟨by decide,by decide⟩

def workerInferT : Expr := .pi pairs (Example.bind 1 0 (.pi recP (Example.bind 2 0 N)))

theorem workerChecked (s : Slots G) : Core.Check G.1 G.2 (worker op) workerInferT := by
  have l2 := lamBind (G := G) (d := 2) (D := recP) (e := .app (cases L motive pl (minorE op)) ihW) (T := N)
    (recSort s.base) (bodyChecked s) (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,xl,yl,pl,recP,ihW,pairs,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,motive,minorE,branch,lets,lam,NatDec.ltApp,recTy,NatWitnessPairFix.workerType,NatWitnessFixTypes.worker]) (by simp [agrees,Example.bind,xl,yl,pl,recP,ihW,pairs,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,motive,minorE,branch,lets,lam,NatDec.ltApp,recTy,NatWitnessPairFix.workerType,NatWitnessFixTypes.worker]) rfl
  exact lamBind (G := G) (d := 1) (D := pairs)
    (e := .lam recP (Example.bind 2 0 (.app (cases L motive pl (minorE op)) ihW)))
    (T := .pi recP (Example.bind 2 0 N)) (NatWitnessPSigmaNat.typePairs s.base.fix.pairs) l2 (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,xl,yl,pl,recP,ihW,pairs,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,motive,minorE,branch,lets,lam,NatDec.ltApp,recTy,NatWitnessPairFix.workerType,NatWitnessFixTypes.worker]) (by simp [agrees,Example.bind,xl,yl,pl,recP,ihW,pairs,inv,size,N,apps,NatWitnessFixTypes.inv,NatWitnessFixTypes.order,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPSigmaNat.pair,NatWitnessPairFix.size,NatWitnessPairFix.M,NatWitnessPairFix.pick,NatWitnessPSigmaNat.cases,Expr.fvb,Expr.lbr,motive,minorE,branch,lets,lam,NatDec.ltApp,recTy,NatWitnessPairFix.workerType,NatWitnessFixTypes.worker]) rfl

theorem workerConv (s : NatWitnessPairRecursion.Slots G) :
    Core.DefEq G.1 G.2 workerInferT NatWitnessPairFix.workerType true := by
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine piDefEq2 (d := 2) ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  · apply piDefEq (d := 3) (by decide) (by decide) (by decide) (by decide) rfl rfl
    apply piDefEq (d := 4) (by decide) (by decide) (by decide) (by decide) rfl rfl
    exact NatWitnessPairFix.toM s.fix (.fvar 3 pairs) rfl
  · exact NatWitnessPairFix.toM s.fix pl rfl

private theorem fixLevels : LInstS (NatWitnessFixTypes.fixTypeAt (.param 0) (.param 1)) [L,L]
    (NatWitnessFixTypes.fixTypeAt L L) := by
  unfold NatWitnessFixTypes.fixTypeAt NatWitnessFixTypes.result NatWitnessFixTypes.measure
    NatWitnessFixTypes.workerBody NatWitnessFixTypes.inv apps
  repeat' first
  | exact .linsts_skip _ _ rfl rfl
  | exact .lget_prev [_] _ _ 0 (by decide) (.lget_last [] _ _ rfl)
  | exact .lget_last [_] _ _ rfl
  | exact .linstls_skip _ _ rfl
  | refine LInstAS.linstas_snoc [] [] _ _ _ (.linstas_nil _) ?_
  | refine LInstAS.linstas_snoc [_] [_] _ _ _ ?_ ?_
  | apply LInstS.linsts_pi <;> try rfl
  | apply LInstS.linsts_app <;> try rfl
  | apply LInstS.linsts_sort <;> try rfl
  | apply LInstS.linsts_const <;> try rfl
  | apply LInstLS.linstls_param

/-- The fixpoint applied to a worker whose binders mention `Nat` instead of the measure's fibre. -/
theorem typedFixC (s : NatWitnessPairRecursion.Slots G) {f Tf : Expr} (tf : Core.Check G.1 G.2 f Tf)
    (conv : Tf ≠ NatWitnessPairFix.workerType → Core.DefEq G.1 G.2 Tf NatWitnessPairFix.workerType true)
    (cf : f.lbr = 0) :
    Core.Check G.1 G.2 (fixCall f) (.pi pairs (NatWitnessPairFix.namedM (.bvar 0))) := by
  have c : Core.Check G.1 G.2 (.const 243 [L,L]) (NatWitnessFixTypes.fixTypeAt L L) :=
    baseFull (.check_const _ _ 0 _ _ _ rfl s.fix.fix fixLevels ⟨rfl,rfl⟩)
  have p := appCheck (Γ := G) (A := .sort L) (B := _) c (NatWitnessPSigmaNat.typePairs s.fix.pairs)
    rfl (by decide) ⟨rfl,rfl⟩
  have q := appCheck (Γ := G) (A := NatWitnessFixTypes.result pairs L) (B := _) p (NatWitnessPairFix.typedMI s.fix)
    rfl (by decide) ⟨rfl,rfl⟩
  have r := appCheckC (Γ := G) (A := NatWitnessFixTypes.measure pairs) (A' := .pi pairs (NatWitnessPairFix.namedM (.bvar 0)))
    (B := .pi (NatWitnessFixTypes.worker L pairs M (.bvar 2)) (.pi pairs (NatWitnessPairFix.namedM (.bvar 0)))) q
    (NatWitnessPairFix.sizeTyped s.fix) (fun _ => NatWitnessPairFix.sizeConv s.fix) rfl (by decide) ⟨rfl,rfl⟩
  exact appCheckC (Γ := G) (A := NatWitnessPairFix.workerType) (A' := Tf) (B := .pi pairs (NatWitnessPairFix.namedM (.bvar 0)))
    r tf conv cf (by decide)
    ⟨by simp [Expr.lbr,cf,pairs,M,size,apps,N,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.cases,NatWitnessPairFix.pick],
     by simp [Expr.lbr,plug,pairs,NatWitnessPSigmaNat.fibers,apps,N,M,NatWitnessPairFix.namedM,cf]⟩

def inferT : Expr := .pi opT (Example.bind 0 0 (.pi pairs (NatWitnessPairFix.namedM (.bvar 0))))

theorem valueChecked (s : Slots G) : Core.Check G.1 G.2 unaryValue inferT := by
  have fx := typedFixC s.base (workerChecked s) (fun _ => workerConv s.base) (by decide)
  have opS' : Core.Check G.1 G.2 opT (.sort L) := by
    have c := piAt (Γ := G) (d := 2) (A := Bl) (B := Bl) (typeBool s) (typeBool s) (.limax_same _) (by decide) (by decide) rfl rfl
    exact piAt (Γ := G) (d := 1) (A := Bl) (B := .pi Bl Bl) (typeBool s) c (.limax_same _) (by decide) (by decide) rfl rfl
  exact lamBind (G := G) (d := 0) (D := opT) (e := fixCall (worker op)) (T := .pi pairs (NatWitnessPairFix.namedM (.bvar 0)))
    opS' fx (by decide) ⟨by decide,by decide⟩ (by simp [agrees,Example.bind,pairs,N,apps,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPairFix.namedM,NatWitnessPairFix.M,NatWitnessPairFix.size,NatWitnessPairFix.pick,NatWitnessPairFix.fixCall,worker,opT,Bl,op,recP,pl,motive,recTy,Expr.fvb,Expr.lbr,inv,size]) (by simp [agrees,Example.bind,pairs,N,apps,NatWitnessPSigmaNat.fibers,NatWitnessPSigmaNat.pairs,NatWitnessPairFix.namedM,NatWitnessPairFix.M,NatWitnessPairFix.size,NatWitnessPairFix.pick,NatWitnessPairFix.fixCall,worker,opT,Bl,op,recP,pl,motive,recTy,Expr.fvb,Expr.lbr,inv,size]) rfl

theorem inferConv (s : Slots G) : Core.DefEq G.1 G.2 inferT unaryType false := by
  apply piDefEq (d := 0) (by decide) (by decide) (by decide) (by decide) rfl rfl
  apply piDefEq (d := 1) (by decide) (by decide) (by decide) (by decide) rfl rfl
  exact NatWitnessPairFix.fromM s.base.fix (.fvar 1 pairs) rfl

theorem unaryFormed (s : Slots G) : ∃ k, HasSort G unaryType k := by
  have c := piAt (Γ := G) (d := 2) (A := Bl) (B := Bl) (typeBool s) (typeBool s) (.limax_same _) (by decide) (by decide) rfl rfl
  have opS : Core.Check G.1 G.2 opT (.sort L) :=
    piAt (Γ := G) (d := 1) (A := Bl) (B := .pi Bl Bl) (typeBool s) c (.limax_same _) (by decide) (by decide) rfl rfl
  have d := piAt (Γ := G) (d := 1) (A := pairs) (NatWitnessPSigmaNat.typePairs s.base.fix.pairs)
    (checkN s.base.fix.pairs.nat) (.limax_same _) (by decide) (by decide) rfl rfl
  exact ⟨_,_,piAt (Γ := G) (d := 0) (A := opT) opS d (.limax_same _) (by decide) (by decide) rfl rfl,.inl rfl⟩

end Typing

def unaryName : ConLeche.Name := (ConLeche.natName.str "bitwise").str "_unary"
def unaryPoint : Point := ⟨251,unaryName,0,unaryType,.definition unaryValue⟩

theorem unaryClosedType : Closed 0 unaryType := ⟨rfl,rfl,by decide⟩
theorem unaryClosedValue : Closed 0 unaryValue := ⟨rfl,rfl,by decide⟩

theorem unaryStep {G : Context} {auth : Point → Prop} (s : Slots G) (fresh : Fresh G 251)
    (authentic : auth unaryPoint) : PointStep auth G unaryPoint (publishPoint G unaryPoint) := by
  obtain ⟨k,hk⟩ := unaryFormed s
  refine .admit fresh authentic unaryClosedType k hk ?_ (fun _ h => nomatch h)
  intro v h
  obtain rfl := Option.some.inj h
  exact ⟨unaryClosedValue,inferT,valueChecked s,.inr (inferConv s)⟩

private def hist : Reserved.History := fun i =>
  match i with
  | 0 => some ConLeche.natName
  | 15 => some ConLeche.boolName
  | 16 => some ConLeche.boolFalseName
  | 17 => some ConLeche.boolTrueName
  | 31 => some (.str (.str .anonymous "OfNat") "ofNat")
  | 32 => some (.str .anonymous "instOfNatNat")
  | 79 => some (.str (.str .anonymous "LT") "lt")
  | 80 => some (.str .anonymous "instLTNat")
  | 96 => some (.str .anonymous "instAddNat")
  | 100 => some (.str (.str .anonymous "HAdd") "hAdd")
  | 101 => some (.str .anonymous "instHAdd")
  | 144 => some (ConLeche.natName.str "instDiv")
  | 148 => some (.str (.str .anonymous "HDiv") "hDiv")
  | 149 => some (.str .anonymous "instHDiv")
  | 155 => some (.str .anonymous "Not")
  | 165 => some ((ConLeche.Name.str .anonymous "Decidable").str "decide")
  | 166 => some (.str .anonymous "dite")
  | 170 => some ConLeche.eqName
  | 194 => some (.str .anonymous "instDecidableEqNat")
  | 195 => some (.str .anonymous "instDecidableEqBool")
  | 230 => some PSigmaBlock.name
  | 231 => some (PSigmaBlock.name.str "mk")
  | 233 => some PSigmaCasesOn.casesName
  | 234 => some (.str .anonymous "InvImage")
  | 243 => some (.str (.str (.str .anonymous "WellFounded") "Nat") "fix")
  | 249 => some (NatWitnessPairRecursion.proofKey true)
  | 304 => some (ConLeche.natName.str "instMod")
  | 308 => some (.str (.str .anonymous "HMod") "hMod")
  | 309 => some (.str .anonymous "instHMod")
  | _ => none

set_option maxRecDepth 100000 in
theorem authenticated : Reserved.pointMatches hist unaryPoint = true := by decide

end VLean.TermAdmission.NatWitnessBitwise
