import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl

open ConLeche

/-- Run the verified pure checker from the empty environment, with no
pins, stopping at its first error. No prefix is loaded without checking. -/
def inspectControl (path : String) : IO Unit := do
  let .ok parsed := Frontend.parseExportD (← IO.FS.readFile path)
    | throw <| IO.userError s!"could not parse {path}"
  IO.println s!"FILE {path} declarations={parsed.decls.size}"
  let mut env := Env.empty
  for d in parsed.decls do
    match checkDecl .verified (pureOps .verified) [] env d with
    | .ok next => env := next
    | .error e =>
      IO.println s!"REJECT {d.names.head?}: {repr e}"
      return
  IO.println "ACCEPT"

def main (paths : List String) : IO Unit := paths.forM inspectControl
