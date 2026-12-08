import Lean

/-!
Direct kernel tests, without the frontend's inductive elaborator. These
are parity diagnostics only and are not imported by any proof module.
-/

namespace NestedKernelControls
def Container (X : Type) : Type := List X

open Lean

def block (name : Name) (field : Expr → Expr) : Declaration :=
  let T := mkConst name
  let ctor : Constructor := {name := name.str "mk", type := .forallE .anonymous (field T) T .default}
  let ind : InductiveType := {name := name, type := mkSort (.succ .zero), ctors := [ctor]}
  .inductDecl [] 0 [ind] false

def beta (T : Expr) : Expr :=
  mkApp (.lam `X (mkSort (.succ .zero)) (mkApp (mkConst `List [.zero]) (.bvar 0)) .default) T

def zeta (T : Expr) : Expr :=
  .letE `X (mkSort (.succ .zero)) T (mkApp (mkConst `List [.zero]) (.bvar 0)) false

def delta (T : Expr) : Expr := mkApp (mkConst ``Container) T

def direct (T : Expr) : Expr := mkApp (mkConst `List [.zero]) T

end NestedKernelControls

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for (label, field) in [("direct", NestedKernelControls.direct), ("beta", NestedKernelControls.beta),
      ("zeta", NestedKernelControls.zeta), ("delta", NestedKernelControls.delta)] do
    let name := Name.str `NestedKernelControls.Raw label
    let result := Lean.Environment.addDeclCore env 2000000 10000 (NestedKernelControls.block name field) none
    match result with
    | .ok after =>
      match after.find? name with
      | some (.inductInfo info) =>
        IO.println s!"{label}: kernel ACCEPT, numNested={info.numNested}"
      | _ => throwError "kernel did not store an inductive"
    | .error error => logInfo m!"{label}: kernel REJECT {error.toMessageData (← getOptions)}"
