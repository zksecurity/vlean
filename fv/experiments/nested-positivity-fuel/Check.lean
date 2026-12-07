import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl

open ConLeche

def check (path : String) (shouldExhaustFuel : Bool) : IO Unit := do
  let .ok parsed := Frontend.parseExportD (← IO.FS.readFile path)
    | throw (IO.userError s!"could not parse {path}")
  let [a,c,t] := parsed.decls.toList
    | throw (IO.userError s!"expected exactly three records in {path}")
  unless [a.names.head?, c.names.head?, t.names.head?] =
      [some (.str .anonymous "A"),some (.str .anonymous "C"),some (.str .anonymous "T")] do
    throw (IO.userError s!"expected A, C and T in {path}")
  let .ok env := checkDeclsPure .verified (pureOps .verified) [] [a,c]
    | throw (IO.userError s!"A and C did not check in {path}")
  match checkDecl .verified (pureOps .verified) [] env t with
  | .ok _ =>
    if shouldExhaustFuel then throw (IO.userError s!"T unexpectedly accepted in {path}")
    IO.println s!"{path}: A, C and T accepted"
  | .error (.notImplemented "nested positivity: fuel") =>
    unless shouldExhaustFuel do throw (IO.userError s!"T unexpectedly exhausted fuel in {path}")
    IO.println s!"{path}: A and C accepted, T exhausted positivity fuel"
  | .error e => throw (IO.userError s!"unexpected T result in {path}: {repr e}")

def main (paths : List String) : IO Unit := do
  let [control, deep, padded] := paths
    | throw (IO.userError "expected CONTROL.ndjson DEEP.ndjson PADDED.ndjson")
  check control false
  check deep true
  check padded false
