/- Compare the consumer's declaration records and all their statement dependencies
against the original kernel exports, independently of the prelude generator. -/
import Proof.EndToEnd.Encoder
import ConLeche.Frontend.ExportC
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
open ConLeche VLean.EndToEnd.Encoder
open private indexContext arithmeticPins interfacePins annotationPins checkPins
  from Proof.EndToEnd.Encoder

private def checkFixture (file : String) (roots : List Name) : IO Unit := do
  let parsed ← IO.ofExcept (Frontend.parseExportD (← IO.FS.readFile file))
  let some (owners, entries) := indexContext parsed.decls.toList .anonymous
    | throw (IO.userError s!"Cannot index {file}")
  for root in roots do
    unless owners.contains root do throw (IO.userError s!"Missing {root} in {file}")
    unless (checkPins owners entries [root]).isSome do
      throw (IO.userError s!"Consumer records differ from {file} at {root} or a dependency")
  IO.println s!"Matched {roots.length} consumer pins and their dependencies in {file}"

def main (args : List String) : IO Unit := do
  let [arithmetic, strings, annotations] := args
    | throw (IO.userError "Expected arithmetic, string and annotation exports")
  checkFixture arithmetic arithmeticPins
  checkFixture strings interfacePins
  checkFixture annotations annotationPins
