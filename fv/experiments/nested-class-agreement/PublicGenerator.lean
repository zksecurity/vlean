import ConLeche.Frontend.ExportC
import ConLeche.Kernel.CheckDecl
import Proof.Families.NestedPublicGenerator
import Proof.Families.NestedPublicRows

/-!
Measure the public generator certificate (`NestedPublicGenerator`) on saved
exports. At each nested block, the verified pure checker's pass supplies the
parsed block, its constructors' environment and the class reading only as the
place to evaluate the certificate. The certificate's own conditions are
computed independently of the pass. The default control mode also compares
them with the actual recursor stage's output and walked data. In
`--prefix-data` mode the prefix is loaded as data and only the candidate
gates are measured; it does not claim that the prefix or recursor stage
was accepted.
-/

open ConLeche
open VLean.FamilySoundness.NestedPublicGenerator
open VLean.FamilySoundness.NestedLiteralInference
open VLean.FamilySoundness.NestedPublicRows

def ok (b : Bool) : String := if b then "ok" else "FAIL"

def countOk (bs : List Bool) : String :=
  s!"{(bs.filter id).length}/{bs.length}"

def literalSort (env : Env) (e : Expr) : Bool :=
  match literalType env 2048 0 e with
  | some (.sort _) => true
  | _ => false

def literalTyped (env : Env) (e : Expr) : Bool := (literalType env 2048 0 e).isSome

def guardsB (env : Env) (cv : ConstantVal) : Bool :=
  (env.find? cv.name).isNone && litShapeOk (.axiomInfo cv) && Name.nodup cv.levelParams &&
    cv.type.looseBVarsBounded 0 && !cv.type.hasFvar &&
    cv.type.allLevelParamsDefined cv.levelParams && cv.type.constsResolve env

/-- The finite nullary alias case in `AliasPair`, in either orientation. -/
def aliasPairB (env : Env) (N C : Name) : Bool :=
  N != C && C != natZeroName && match env.find? N, env.find? C with
  | some (.defnInfo cvN (.const C' []) _), some (.indInfo cvC _) =>
    C' == C && cvN.levelParams.isEmpty && cvC.levelParams.isEmpty &&
      match cvN.type, cvC.type with
      | .sort s, .sort t => s == t
      | _, _ => false
  | _, _ => false

def paramPairB (env : Env) (absM : Expr → Expr) (pfvs : List Expr) (a b : Expr) : Bool :=
  a.bvarB == 0 && b.bvarB == 0 && a.fvarB ≤ pfvs.length && b.fvarB ≤ pfvs.length &&
    let a' := absM (targetCanonParams pfvs a)
    let b' := absM (targetCanonParams pfvs b)
    a' == b' || match a', b' with
    | .const N [], .const C [] => aliasPairB env N C || aliasPairB env C N
    | _, _ => false

def keyMatchB (env : Env) (p : BlockShape) (M : TargetMajor)
    (us : List Level) (ds : List Expr) : Bool :=
  Level.isEquivList M.lvls us == some true && M.ds.length == ds.length &&
    let absM := targetAbs p.memberNames (p.lps.map .param)
      (targetHoles (p.formers.map (·.type)) M.pfvs.length)
    (M.ds.zip ds).all fun (a,b) => paramPairB env absM M.pfvs a b

/-- The complete `RowP` readings, with the constructor name checked. -/
def rowPB (p : BlockShape) (g : ClassGen) (rd : ClassRead) (c : Nat) (x : ClassCtor)
    (e : NestCtorNf) : Bool × Bool × Bool :=
  let d₀ := p.nP + p.k
  let tele := teleRelB (specsOf g x) x.tyD.eraseFVarTys e.ty.eraseFVarTys
  let kinds := match classMinorSlot (m := CheckM) rd c x.cv.name with
    | .ok (_, ihs) => match openPisAtFvars x.nF e.ty d₀ with
      | some (fvs, _) => match classFieldsOf (m := CheckM) p x.cv.name ihs 0 fvs with
        | .ok ks => ks == x.kinds
        | .error _ => false
      | none => false
    | .error _ => false
  let leaf := (List.range x.kinds.length).all fun i =>
    match x.kinds.getD i .ordinary with
    | .ordinary => true
    | .recursive t tele => match canonLeaf d₀ x.nF e.ty i tele with
      | some (_, l) => match l.getAppFn with
        | .const I us => I == (g.cls.getD t default).ind &&
            (Expr.mkAppN (.const I us) (l.getAppArgs.take (g.cls.getD t default).nPc)).nestOcc
              p.memberNames 0 0
        | _ => false
      | none => false
  (e.ctor == x.cv.name && tele, kinds, leaf)

def rowMatchB (env : Env) (p : BlockShape) (g : ClassGen) (x : ClassCtor) (e : NestCtorNf) : Bool :=
  (List.range x.kinds.length).all fun i => match x.kinds.getD i .ordinary with
  | .ordinary => true
  | .recursive t tele => match canonLeaf (p.nP+p.k) x.nF e.ty i tele with
    | some (_,leaf) => match leaf.getAppFn with
      | .const I us =>
        let M := g.cls.getD t default
        I == M.ind && keyMatchB env p M us (leaf.getAppArgs.take M.nPc)
      | _ => false
    | none => false

def measureBlock (env : Env) (block : List ConstantInfo) (p0 : BlockShape)
    (compareActual : Bool := true) : IO Unit := do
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
  let allKeyMatches := q.cls.flatMap fun M => q.tbl.toList.filterMap fun e =>
    if M.ctors.any (·.1.name == e.ctor) then some (keyMatchB env₂ p M e.lvls e.ds) else none
  let allRows := (List.range g.cls.length).flatMap fun c =>
    (g.ctors.getD c []).flatMap fun x => q.tbl.toList.filterMap fun e =>
      if e.ctor == x.cv.name then
        let (tele,kinds,leaf) := rowPB p g rd c x e
        some (tele,kinds,leaf,rowMatchB env₂ p g x e)
      else none
  IO.println s!"  all same-constructor key matches (literal pairs): {countOk allKeyMatches}"
  IO.println s!"  all same-constructor RowP: tele {countOk (allRows.map (·.1))} kinds {countOk (allRows.map (·.2.1))} leaf {countOk (allRows.map (·.2.2.1))}"
  IO.println s!"  all same-constructor RowMatchLiteral: {countOk (allRows.map (·.2.2.2))}"
  let ownRows := (List.range g.cls.length).all fun c =>
    (g.ctors.getD c []).all fun x => q.tbl.toList.any (·.ctor == x.cv.name)
  IO.println s!"  every public constructor has a row: {ok ownRows}"
  (← IO.getStdout).flush
  if !compareActual then return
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

def measureFile (path : String) (prefixData : Bool := false) : IO Unit := do
  let .ok parsed := Frontend.parseExportD (← IO.FS.readFile path)
    | throw <| IO.userError s!"could not parse {path}"
  IO.println s!"FILE {path} prefix-as-data={prefixData}"
  let mut env := Env.empty
  for d in parsed.decls do
    if let .indDecl block nP := d then
      if let .ok p := readBlock nP block then
        if p.recs.any (·.tgt == p.k) then
          IO.println s!"BLOCK {p.memberNames}"
          measureBlock env block p (!prefixData)
    if prefixData then
      env := env.pushDelta (declConstants d) (declTables d)
      continue
    match checkDecl .verified (pureOps .verified) [] env d with
    | .ok next => env := next
    | .error e =>
      IO.println s!"CHECKER REJECT {d.names.head?}: {repr e}"
      return
  IO.println (if prefixData then "CENSUS COMPLETE (prefix loaded as data)" else "CHECKER ACCEPT")

def main (paths : List String) : IO Unit := do
  match paths with
  | "--prefix-data" :: rest => rest.forM (fun p => measureFile p true)
  | _ => paths.forM (fun p => measureFile p false)
