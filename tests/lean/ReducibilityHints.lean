import Lean
open Lean Elab Command

elab "#checkHintSearch" : command => do
  let base := (← getEnv).toKernelEnv
  let lit (n : Nat) : Expr := .lit (.natVal n)
  let nat := mkConst `Nat
  let f := mkConst `hintSearch
  let term (k : Expr) := mkApp f (mkApp2 (mkConst `Nat.pow) (lit 2) k)
  let lhs := term (lit 4294967296)
  let rhs := term (mkApp (mkConst `Nat.succ) (lit 4294967295))
  for (hints, accepted) in [(ReducibilityHints.abbrev, true), (.regular 1, false)] do
    let defn := Declaration.defnDecl {
      name := `hintSearch, levelParams := [], type := .forallE `n nat nat .default,
      value := .lam `n nat (lit 0) .default, hints, safety := .safe }
    let .ok env := base.addDecl {} defn none | throwError "definition refused"
    let decl := Declaration.thmDecl {
      name := `hintEquation, levelParams := [],
      type := mkApp3 (mkConst `Eq [.succ .zero]) nat lhs rhs,
      value := mkApp2 (mkConst `Eq.refl [.succ .zero]) nat lhs }
    unless (env.addDecl {} decl none).isOk == accepted do
      throwError "unexpected verdict for reducibility hints"
#checkHintSearch
