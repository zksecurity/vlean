import Lean
open Lean Elab Command Meta

/-! Declarations that Lean 4.36.0 accepts although they contain a power it would refuse to
evaluate: the kernel never evaluates it, because the comparison has free variables or the
term is only type checked. -/

def nat := mkConst ``Nat
def lit (n : Nat) : Expr := mkRawNatLit n
def eqN (a b : Expr) := mkApp3 (mkConst ``Eq [Level.one]) nat a b
def reflN (a : Expr) := mkApp2 (mkConst ``Eq.refl [Level.one]) nat a
def add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
def succ (a : Expr) := mkApp (mkConst ``Nat.succ) a
def big := mkApp2 (mkConst ``Nat.pow) (lit 2) (lit 4294967296)

run_cmd liftCoreM do
  -- fun n => rfl : ∀ n, Nat.add big (Nat.succ n) = Nat.succ (Nat.add big n)
  let lhs := add big (succ (.bvar 0))
  let rhs := succ (add big (.bvar 0))
  addDecl <| .thmDecl
    { name := `revFreeVar, levelParams := [], type := .forallE `n nat (eqN lhs rhs) .default,
      value := .lam `n nat (reflN lhs) .default }
  -- fun n => rfl : ∀ n, Nat.mul (Nat.add big n) 0 = 0
  addDecl <| .thmDecl
    { name := `revFreeVarMul, levelParams := [],
      type := .forallE `n nat (eqN (mkApp2 (mkConst ``Nat.mul) (add big (.bvar 0)) (lit 0)) (lit 0)) .default,
      value := .lam `n nat (reflN (lit 0)) .default }
  -- ∀ x y, Nat.add (Nat.add x k) y = Nat.add (Nat.add x k) (revId2 y): the kernel compares the
  -- arguments of the two additions and never puts `Nat.add x k` in whnf.
  addDecl <| .defnDecl
    { name := `revId2, levelParams := [], type := .forallE `n nat nat .default,
      value := .lam `n nat (.bvar 0) .default, hints := .regular 1, safety := .safe }
  for k in [10, 100, 1000] do
    let inner := add (.bvar 1) (lit k)
    let lhs := add inner (.bvar 0)
    let rhs := add inner (mkApp (mkConst `revId2) (.bvar 0))
    addDecl <| .thmDecl
      { name := Name.mkSimple s!"revOpenAdd{k}", levelParams := [],
        type := .forallE `x nat (.forallE `y nat (eqN lhs rhs) .default) .default,
        value := .lam `x nat (.lam `y nat (reflN lhs) .default) .default }

