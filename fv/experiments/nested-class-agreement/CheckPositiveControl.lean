import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl

open ConLeche

def main : IO Unit := do
  let text ← IO.FS.readFile "experiments/nested-class-agreement/PositiveControl.ndjson"
  let .ok parsed := Frontend.parseExportD text
    | throw <| IO.userError "could not read positive control"
  let .ok installed := checkDeclsPure .verified (pureOps .verified) [] parsed.decls.toList
    | throw <| IO.userError "the public checker rejected the positive control"
  for suffix in ["rec", "rec_1", "rec_2"] do
    let name : Name := .str (.str .anonymous "T") suffix
    unless (installed.find? name).isSome do
      throw <| IO.userError s!"missing installed recursor {name}"
  IO.println "positive control accepted with all three public recursors"
