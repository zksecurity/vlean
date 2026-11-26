import Lean
open Lean Elab Command
elab "#checkFieldAnnotation" : command => do
  let env := (← getEnv).toKernelEnv
  let n := `FieldAnnotationTest
  let ann := mkApp (mkConst `outParam [.succ .zero]) (mkConst `Nat)
  for wrap in [false, true] do
    let domain := if wrap then Expr.mdata {} ann else ann
    let ctor : Constructor := ⟨n ++ `mk, .forallE `field domain (mkConst n) .default⟩
    let decl := Declaration.inductDecl [] 0 [⟨n, .sort (.succ .zero), [ctor]⟩] false
    match env.addDecl {} decl none with
    | .error e => throwError (e.toMessageData {})
    | .ok result =>
      let some recInfo := result.find? (n ++ `rec) | throwError "missing recursor"
      let retained := (recInfo.type.find? (·.isConstOf `outParam)).isSome
      unless retained == wrap do throwError "unexpected generated domain"
      logInfo m!"wrapped={wrap}, generated recursor retains outParam={retained}"
#checkFieldAnnotation
