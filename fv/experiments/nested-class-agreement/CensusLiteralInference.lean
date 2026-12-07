import Proof.Families.NestedLiteralInference
import ConLeche.Frontend.ExportC
import ConLeche.Kernel.Install

/- This measures the proof-side literal-inference candidate on exported
   public types and rule bodies. Prefix records are loaded as data, not
   checked. It does not construct private certificates or certify the
   other stages of nested admission. -/

open ConLeche VLean.FamilySoundness.NestedLiteralInference

def inspectLiteral (path : String) : IO Unit := do
  let contents ← IO.FS.readFile path
  let .ok parsed := Frontend.parseExportD contents
    | throw <| IO.userError s!"could not parse {path}"
  IO.println s!"FILE {path} {parsed.decls.size}"
  let mut env := Env.empty
  for d in parsed.decls do
    if let .indDecl records nP := d then
      if let .ok p := readBlock nP records then
        if p.recs.any (fun r => p.k ≤ r.tgt) then
          let staged := env.pushDelta records (declTables d)
          let mut types : List Name := []
          let mut bodies : List (Name × Nat) := []
          let mut typeCount := 0
          let mut bodyCount := 0
          for ci in records do
            typeCount := typeCount + 1
            match literalType staged 2048 0 ci.toConstantVal.type with
            | some (.sort _) => pure ()
            | _ => types := types ++ [ci.name]
            if let .recInfo cv _ _ _ rules := ci then
              for (rule,i) in rules.zipIdx do
                bodyCount := bodyCount + 1
                if (literalType staged 2048 0 rule.rhs).isNone then
                  bodies := bodies ++ [(cv.name,i)]
          IO.println s!"LITERAL {p.memberNames} types={typeCount} bodies={bodyCount} type-failures={types} body-failures={bodies}"
    env := env.pushDelta (declConstants d) (declTables d)

def main (paths : List String) : IO Unit := paths.forM inspectLiteral
