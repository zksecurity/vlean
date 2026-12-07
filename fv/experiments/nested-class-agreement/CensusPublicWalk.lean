import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl
import ConLeche.Kernel.Install

open ConLeche

-- Compare all entries of the same constructor, not just entries a class
-- matcher identifies as definitionally equal. Ignore leaf parameters, as
-- these are checked at the target class separately.
structure FieldSignature where
  tele : List Expr
  head : Name
  arity : Nat
  indices : List Expr
  deriving BEq

def getSignature (p : BlockShape) (fe : FEnv) (f : Expr) : Option FieldSignature := do
  let (ds, leaf) := f.piBinders
  let .const head _ := leaf.getAppFn | none
  let nP ← if p.memberNames.contains head then some p.nP else do
    let some (.indInfo _ caps) := fe.find? head | none
    some caps.nparams
  return ⟨ds.map Expr.eraseFVarTys, head, leaf.getAppArgs.length,
    (leaf.getAppArgs.drop nP).map Expr.eraseFVarTys⟩

def rowSignatures (p : BlockShape) (fe : FEnv) (row : NestCtorNf) :
    Option (List (Option FieldSignature)) := do
  let some (.ctorInfo _ _ nFields _) := fe.find? row.ctor | none
  let (ds, _) ← row.ty.stripPis nFields
  ds.mapM fun f =>
    if f.nestOcc p.memberNames 0 0 then some <$> getSignature p fe f
    else some none

def differing (q : BlockPass Env) : List Name := Id.run do
  let fe := mkFEnv (consBlockCtors q.p.nP q.p.ctorGroups q.env₁)
  let mut signatures : List (Name × List (Option FieldSignature)) := []
  let mut bad := []
  for row in q.tbl do
    let sig := rowSignatures q.p fe row
    if let some sig := sig then
      if let some before := signatures.lookup row.ctor then
        if before != sig then bad := row.ctor :: bad
      else signatures := (row.ctor, sig) :: signatures
    else bad := row.ctor :: bad
  return bad.eraseDups.reverse

-- An independently testable sufficient condition for Q1, measured on the
-- public read-out sorts, rather than a claim about the private openings.
def differingSorts (q : BlockPass Env) : List Name := Id.run do
  let fe := mkFEnv q.env₁
  let mut bad := []
  for cls in q.cls do
    if cls.member.isNone then
      match targetOutsideInst (pureOps .verified) fe cls.ind cls.lvls cls.ds with
      | .ok (nIdx,s) =>
        if nIdx != cls.nIdx || s != q.p.resSort then bad := cls.ind :: bad
      | .error _ => bad := cls.ind :: bad
  return bad.eraseDups.reverse

def pass (env : Env) (p : BlockShape) : CheckM (BlockPass Env) := do
  let members ← reduceMembers (pureOps .verified) env p.nP p.members
  checkBlockPass (pureOps .verified) env { p with members } (blockIsRec p)

def inspect (path : String) : IO Unit := do
  let contents ← IO.FS.readFile path
  let .ok parsed := Frontend.parseExportD contents
    | throw <| IO.userError s!"could not parse {path}"
  IO.println s!"FILE {path} {parsed.decls.size}"
  let mut env := Env.empty
  for d in parsed.decls do
    if let .indDecl records nP := d then
      let .ok p := readBlock nP records | do
        if records.any fun c => ((toString c.name).splitOn "rec_").length > 1 then
          IO.println s!"READ_FAIL {d.names.head?}"
        continue
      if p.recs.any (fun r => p.k ≤ r.tgt) then
        match pass env p with
        | .error e => IO.println s!"PASS_FAIL {p.memberNames} {repr e}"
        | .ok q =>
          let result := differing q
          IO.println s!"WALK {p.memberNames} classes={q.cls.length} table={q.tbl.size} diverging={result} literal-sort-differences={differingSorts q}"
    env := env.pushDelta (declConstants d) (declTables d)

def main (paths : List String) : IO Unit := paths.forM inspect
