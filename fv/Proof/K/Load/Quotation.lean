import Lean

/-! Constructors for the closed terms that the commands of this directory
state and prove, and the two ways of adding them to the environment. -/

set_option autoImplicit false

namespace VLean.K.Load.Quotation
open Lean

def nat (n : Nat) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
def boolT : Expr := mkConst ``Bool
def stringT : Expr := mkConst ``String

def listT (ty : Expr) : Expr := mkApp (mkConst ``List [0]) ty
def optionT (ty : Expr) : Expr := mkApp (mkConst ``Option [0]) ty
def pairT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
def some' (ty x : Expr) : Expr := mkApp2 (mkConst ``some [0]) ty x
def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
def refl (ty x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty x
def eq (ty x y : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty x y
def yes : Expr := refl boolT (mkConst ``true)

def listOf (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) ty x t) (mkApp (mkConst ``List.nil [0]) ty)

/-- Add a theorem and return its constant. -/
def proof (name : Name) (type value : Expr) : CoreM Expr := do
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- Add a reducible definition and return its constant. -/
def define (name : Name) (type value : Expr) : CoreM Expr := do
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  return mkConst name

end VLean.K.Load.Quotation
