/- Produce optional display metadata for vlean inspect from local .olean files.
   Run in the same project and toolchain used for the export, for example
     lake env lean --run /path/to/scripts/inspect-modules.lean MyModule > modules.json
   The publication itself does not attest to any module names. -/
import Lean

open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "usage: lean --run scripts/inspect-modules.lean MODULE [MODULE ...]"
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun arg => { module := arg.toName : Import }
  let env ← importModules imports {} (loadExts := false)
  -- VLean joins name components with dots. Two distinct Lean names can have the
  -- same display spelling. Omit a spelling if its defining module is ambiguous.
  let mut modules : Std.HashMap String (Option Name) := {}
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let origin := env.header.moduleNames[idx.toNat]!
      let key := decl.toString (escape := false)
      let value := modules.getD key (some origin)
      modules := modules.insert key (if value == some origin then value else none)
  let entries := modules.toList.filterMap fun (key, origin) =>
    origin.map fun mod => (key, Json.str mod.toString)
  IO.println (Json.mkObj entries).compress
