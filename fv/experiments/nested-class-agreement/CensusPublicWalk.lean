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

-- Public projection of the additional literal-walk restriction: compare
-- the specialized declared field domains with their walked forms, only
-- for constructors with more than one table entry. This does not build
-- the private layouts or test the separate LiteralCopy requirement.
def changedPairWalks (q : BlockPass Env) : List Name := Id.run do
  let fe := mkFEnv (consBlockCtors q.p.nP q.p.ctorGroups q.env₁)
  let rows := q.tbl.toList
  let mut changed := []
  for row in rows do
    if 1 < (rows.filter (·.ctor == row.ctor)).length then
      let same := do
        let some (.ctorInfo cv _ nf _) := fe.find? row.ctor | none
        let declared ← instPisWith row.ds
          (cv.type.instantiateLevelParams cv.levelParams row.lvls)
        let (before,_) ← declared.stripPis nf
        let (after,_) ← row.ty.stripPis nf
        return before.map Expr.eraseFVarTys == after.map Expr.eraseFVarTys
      unless same == some true do changed := row.ctor :: changed
  return changed.eraseDups.reverse

/-- Narrow, positive apartness witness. One key has a nullary member at a
parameter position, the other applies an outside unary type former to
that member. The outside former has a parameter-only constructor.
This only looks at the two terms and stored declaration syntax. -/
def unitContainerApart (p : BlockShape) (fe : FEnv) (a b : Expr) : Bool := Id.run do
  let .const T ts := a | return false
  let .app (.const C us) arg := b | return false
  unless arg == a && ts == p.lps.map Level.param && !p.memberNames.contains C do return false
  unless p.members.any (fun m => m.cvT.name == T && match m.cvT.type with
      | .sort _ => true
      | _ => false) do return false
  let some (.indInfo former caps) := fe.find? C | return false
  unless caps.nparams == 1 && caps.nIdx == 0 && us.length == former.levelParams.length do return false
  let .forallE (.sort s) (.sort _) := former.type.instantiateLevelParams former.levelParams us
    | return false
  return caps.ctors.any fun ctor =>
    match fe.find? ctor with
    | some (.ctorInfo cv 1 0 parent) =>
      parent == C && cv.levelParams.length == us.length &&
        cv.type.instantiateLevelParams cv.levelParams us ==
          .forallE (.sort s) (.app (.const C us) (.bvar 0))
    | _ => false

def apartnessCensus (q : BlockPass Env) : Nat × List Name := Id.run do
  let fe := mkFEnv (consBlockCtors q.p.nP q.p.ctorGroups q.env₁)
  let mut separated := 0
  let mut incompatible := []
  for (left,i) in q.tbl.toList.zipIdx do
    for right in q.tbl.toList.drop (i+1) do
      if left.ctor == right.ctor then
        let accept := (left.ds.zip right.ds).any (fun (a,b) =>
          unitContainerApart q.p fe a b || unitContainerApart q.p fe b a)
        match rowSignatures q.p fe left, rowSignatures q.p fe right with
        | some a, some b =>
          if a != b then
            if accept then separated := separated + 1
            else incompatible := left.ctor :: incompatible
        | _, _ => incompatible := left.ctor :: incompatible
  return (separated,incompatible.eraseDups.reverse)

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
          IO.println s!"WALK {p.memberNames} classes={q.cls.length} table={q.tbl.size} diverging={result} literal-sort-differences={differingSorts q} paired-walk-changes={changedPairWalks q}"
          let (separated,incompatible) := apartnessCensus q
          IO.println s!"APART {p.memberNames} separated={separated} incompatible={incompatible}"
    env := env.pushDelta (declConstants d) (declTables d)

def main (paths : List String) : IO Unit := paths.forM inspect
