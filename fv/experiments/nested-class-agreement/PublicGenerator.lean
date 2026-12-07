import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl
import Proof.Families.NestedPublicGenerator

/-!
Measure the public generator certificate (`NestedPublicGenerator`) on saved
exports. At each nested block, the verified pure checker's pass supplies the
parsed block, its constructors' environment and the class reading only as the
place to evaluate the certificate. The certificate's own conditions are
computed independently of the pass, and then compared with the actual
recursor stage's output and the actual walked data.
-/

open ConLeche
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedLiteralInference

def ok (b : Bool) : String := if b then "ok" else "FAIL"

def countOk (bs : List Bool) : String :=
  s!"{(bs.filter id).length}/{bs.length}"

def literalSort (env : Env) (e : Expr) : Bool :=
  match literalType env 100000 0 e with
  | some (.sort _) => true
  | _ => false

def literalTyped (env : Env) (e : Expr) : Bool := (literalType env 100000 0 e).isSome

def guardsB (env : Env) (cv : ConstantVal) : Bool :=
  (env.find? cv.name).isNone && litShapeOk (.axiomInfo cv) && Name.nodup cv.levelParams &&
    cv.type.looseBVarsBounded 0 && !cv.type.hasFvar &&
    cv.type.allLevelParamsDefined cv.levelParams && cv.type.constsResolve env

def measureBlock (env : Env) (block : List ConstantInfo) (p0 : BlockShape) : IO Unit := do
  let ops := pureOps .verified
  let .ok ms := reduceMembers ops env p0.nP p0.members | IO.println "  pass: reduce failed"
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0)
    | IO.println "  pass: failed"
  let p := q.p
  let env₂ := consBlockCtors p.nP p.ctorGroups q.env₁
  let fe := mkFEnv env₂
  IO.println s!"  members={p.k} recursors={p.recs.length} params={p.nP}"
  -- the certificate's inputs, computed
  let paramsOk := pubParams p == some q.params
  IO.println s!"  params = pass params: {ok paramsOk}"
  let some rd := classRead p.nP (classNPcOf p fe) p.recs | IO.println "  classRead: none"
  IO.println s!"  classes={rd.classes.length} slots={rd.slots.length} recCls={rd.recCls}"
  let some g := pubGen fe p q.params rd | IO.println "  pubGen: none"
  let d₀ := p.nP + p.k
  -- the gate
  let recs := p.recs.zip rd.recCls
  let shapes := recs.map fun (rc, c) =>
    rc.tgt == (g.cls.getD c default).member.getD p.k && rc.rP == g.nP + g.slots.length &&
      rc.mI == rc.rP + (g.cls.getD c default).nIdx
  let types := recs.map fun (rc, c) => classGenRecTy g c == some rc.cvR.type
  let rules := recs.flatMap fun (rc, c) =>
    let xs := g.ctors.getD c []
    if xs.length != rc.rules.length then [false] else
    (xs.zip rc.rules).map fun (x, rule) =>
      classGenRule g (pubRecOf p rd) (rc.cvR.levelParams.map .param) c x == some rule.rhs
  IO.println s!"  recCount: {ok (rd.recCls.length == p.recs.length)}"
  IO.println s!"  shape: {countOk shapes}"
  IO.println s!"  types = classGenRecTy (syntactic): {countOk types}"
  IO.println s!"  rules = classGenRule (syntactic): {countOk rules}"
  IO.println s!"  own landing: {ok (ownLandingB g d₀)}"
  IO.println s!"  uniform family shapes: {ok (uniformB g d₀)}"
  IO.println s!"  self-or-refl landing: {ok (selfOrReflB g d₀)}"
  -- literal typing and guards, at the constructors' and the rule-less recursors' environments
  let tyGuards := p.recs.map fun rc => guardsB env₂ rc.cvR
  let tyLit := p.recs.map fun rc => literalSort env₂ rc.cvR.type
  IO.println s!"  type guards: {countOk tyGuards}  literal type typing: {countOk tyLit}"
  let feR := classFeR p g.cls (p.recs.map (·.cvR)) rd.recCls fe
  let ruleLit := p.recs.flatMap fun rc => rc.rules.map fun r => literalTyped feR.env r.rhs
  IO.println s!"  literal rule typing: {countOk ruleLit}"
  -- the actual walked datum against the literal specialization
  let formerTys := p.formers.map (·.type)
  match classesNfs ops env₂ p formerTys q.tbl.toList q.cls with
  | .error e => IO.println s!"  classesNfs: {repr e}"
  | .ok Ms =>
    let pairs := (List.range Ms.length).flatMap fun c =>
      ((Ms.getD c default).ctors.map fun ctor =>
        let E := (Ms.getD c default).nfs.filter (·.ctor == ctor.1.name)
        let x := (g.ctors.getD c []).find? (·.cv.name == ctor.1.name)
        match E.head?, x with
        | some e0, some x => (e0.ty == x.tyN, e0.ty.eraseFVarTys == x.tyN.eraseFVarTys, E.length)
        | _, _ => (false, false, 0))
    IO.println s!"  datum = literal tyN: {countOk (pairs.map (·.1))}  erased: {countOk (pairs.map (·.2.1))}  candidates per (class,ctor): {pairs.map (·.2.2)}"
  -- the actual recursor stage's output against the certified generator's
  match checkBlockRec ops env₂ p (blockNestedBit p q.kinds) q.params q.tbl.toList q.rd q.cls block with
  | .error e => IO.println s!"  actual checkBlockRec: REJECT {repr e}"
  | .ok out =>
    let sameTy := (out.zip recs).map fun ((cv, _, _), (_, c)) => classGenRecTy g c == some cv.type
    let sameRules := (out.zip recs).map fun ((cv, _, rhss), (_, c)) =>
      ((g.ctors.getD c []).mapM fun x =>
        classGenRule g (pubRecOf p rd) (cv.levelParams.map .param) c x) == some rhss
    IO.println s!"  actual generated types = certified: {countOk sameTy}  rules: {countOk sameRules}"
  let _ := d₀

def measureFile (path : String) : IO Unit := do
  let .ok parsed := Frontend.parseExportD (← IO.FS.readFile path)
    | throw <| IO.userError s!"could not parse {path}"
  IO.println s!"FILE {path}"
  let mut env := Env.empty
  for d in parsed.decls do
    if let .indDecl block nP := d then
      if let .ok p := readBlock nP block then
        if p.recs.any (·.tgt == p.k) then
          IO.println s!"BLOCK {p.memberNames}"
          measureBlock env block p
    match checkDecl .verified (pureOps .verified) [] env d with
    | .ok next => env := next
    | .error e =>
      IO.println s!"CHECKER REJECT {d.names.head?}: {repr e}"
      return
  IO.println "CHECKER ACCEPT"

def main (paths : List String) : IO Unit := paths.forM measureFile
