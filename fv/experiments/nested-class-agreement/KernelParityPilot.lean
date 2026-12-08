/-
Kernel parity pilot for copied container fields. Experiments only; no proof module imports this file.

Phase `kernel`: raw Lean kernel declarations (not elaborated, so the frontend cannot normalize the
field) of a container `C α` whose constructor field hides `List α` behind a beta redex, a `let` or a
definition, and a type `T` nested through `C T`. The kernel verdict is compared with con-leche's
`readBlock`, `checkBlockPass` (the positivity walk) and `checkDecl` on the same block.

Phase `audit` (target root from `VLEAN_NESTED_DIAGNOSTIC_TARGET`): the actual `checkDecl` run with an
audited `whnf` recording the calls whose input head is not a constant and whose normal form head is a
constant (possible container exposures), with the normal form's head looked up as a family.
-/
import Lean
import Lake
import Mathlib.Tactic.Primality.Cert
import Mathlib.Tactic.Translate.Reorder
import ProofWidgets.Data.Html.Basic
import Aesop.Index.Basic
import Aesop.Frontend.RuleExpr
import Aesop.Script.UScriptToSScript
import ConLeche.Kernel.CheckDecl
import ConLeche.Kernel.Inductives.BlockTail

namespace Scratch
open Lean

def tlName (n : Lean.Name) : ConLeche.Name := ConLeche.Name.ofLeanName n

partial def tlLevel : Lean.Level → ConLeche.Level
  | .zero => .zero
  | .succ l => .succ (tlLevel l)
  | .max a b => .max (tlLevel a) (tlLevel b)
  | .imax a b => .imax (tlLevel a) (tlLevel b)
  | .param n => .param (tlName n)
  | .mvar _ => panic! "unexpected universe metavariable"

partial def tlExpr : Lean.Expr → ConLeche.Expr
  | .bvar i => .bvar i
  | .fvar _ => panic! "unexpected free variable"
  | .mvar _ => panic! "unexpected expression metavariable"
  | .sort u => .sort (tlLevel u)
  | .const n us => .const (tlName n) (us.map tlLevel)
  | .app f a => .app (tlExpr f) (tlExpr a)
  | .lam _ t b _ => .lam (tlExpr t) (tlExpr b)
  | .forallE _ t b _ => .forallE (tlExpr t) (tlExpr b)
  | .letE _ t v b _ => .letE (tlExpr t) (tlExpr v) (tlExpr b)
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => .lit (.strVal s)
  | .mdata _ e => tlExpr e
  | .proj s i e => .proj (tlName s) i (tlExpr e)

def tlCV (c : Lean.ConstantVal) : ConLeche.ConstantVal :=
  ⟨tlName c.name, c.levelParams.map tlName, tlExpr c.type⟩

def tlHint : Lean.ReducibilityHints → ConLeche.ReducibilityHint
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

/-- Literals implicitly reference their support declarations. -/
def literalDeps : Lean.Expr → Array Lean.Name
  | .lit (.natVal _) => #[`Nat, `Nat.zero, `Nat.succ]
  | .lit (.strVal _) => #[`Nat, `Nat.zero, `Nat.succ, `String, `String.ofList,
      `List, `List.nil, `List.cons, `Char, `Char.ofNat]
  | .app f a => literalDeps f ++ literalDeps a
  | .lam _ t b _ | .forallE _ t b _ => literalDeps t ++ literalDeps b
  | .letE _ t v b _ => literalDeps t ++ literalDeps v ++ literalDeps b
  | .mdata _ e | .proj _ _ e => literalDeps e
  | _ => #[]

def exprDeps (e : Lean.Expr) : Array Lean.Name := e.getUsedConstants ++ literalDeps e

/-- Constants a constant refers to, including the implicit literal basis. -/
def deps (ci : Lean.ConstantInfo) : Array Lean.Name :=
  let t := exprDeps ci.type
  match ci with
  | .defnInfo v => t ++ exprDeps v.value
  | .recInfo v => t ++ v.rules.foldl (fun acc r => acc ++ exprDeps r.rhs) #[]
  | _ => t

/-- The unit a constant belongs to: an inductive block is keyed by its first member. -/
def unitKey (env : Lean.Environment) (n : Lean.Name) : Lean.Name :=
  match env.find? n with
  | some (.inductInfo v) => v.all.head!
  | some (.ctorInfo v) => match env.find? v.induct with
    | some (.inductInfo w) => w.all.head!
    | _ => n
  | some (.recInfo v) => v.all.head!
  | _ => n

/-- The constants of a unit. -/
def unitMembers (env : Lean.Environment) (k : Lean.Name) : List Lean.Name :=
  match env.find? k with
  | some (.inductInfo v) =>
    let ctors := v.all.flatMap fun T => match env.find? T with
      | some (.inductInfo w) => w.ctors
      | _ => []
    let recs := v.all.map (· ++ `rec) ++
      (List.range v.numNested).map fun i => k.str s!"rec_{i+1}"
    v.all ++ ctors ++ recs
  | _ => [k]

def tlUnit (env : Lean.Environment) (k : Lean.Name) : Option ConLeche.Declaration := do
  match env.find? k with
  | some (.inductInfo v) =>
    let types := v.all.map fun T => match env.find? T with
      | some ci => ConLeche.ConstantInfo.indInfo (tlCV ci.toConstantVal) {}
      | none => panic! "missing"
    let ctors := v.all.flatMap fun T => match env.find? T with
      | some (.inductInfo w) => w.ctors.map fun c => match env.find? c with
        | some (.ctorInfo cv) => ConLeche.ConstantInfo.ctorInfo (tlCV cv.toConstantVal) cv.numParams cv.numFields (tlName cv.induct)
        | _ => panic! "ctor"
      | _ => []
    let recNames := v.all.map (· ++ `rec) ++
      (List.range v.numNested).map fun i => k.str s!"rec_{i+1}"
    let recs := recNames.map fun r => match env.find? r with
      | some (.recInfo rv) =>
        ConLeche.ConstantInfo.recInfo (tlCV rv.toConstantVal)
          (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
          (rv.numParams + rv.numMotives + rv.numMinors) rv.k
          (rv.rules.map fun r => { ctor := tlName r.ctor, nfields := r.nfields, fire := .plain, rhs := tlExpr r.rhs })
      | _ => panic! s!"rec {r}"
    some (.indDecl (types ++ ctors ++ recs) v.numParams)
  | some (.defnInfo v) =>
    if v.safety == .safe then some (.defnDecl (tlCV v.toConstantVal) (tlExpr v.value) (tlHint v.hints)) else none
  | some (.thmInfo v) => some (.thmDecl (tlCV v.toConstantVal) (tlExpr v.value))
  | some (.opaqueInfo v) => if v.isUnsafe then none else some (.opaqueDecl (tlCV v.toConstantVal) (tlExpr v.value))
  | some (.axiomInfo v) => some (.axiomDecl (tlCV v.toConstantVal))
  | some (.quotInfo v) =>
    let kind : ConLeche.QuotKind := match v.kind with
      | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind
    some (.quotDecl kind (tlCV v.toConstantVal))
  | _ => none

/-- Dependency-ordered units of the closure of `roots` (post order). -/
partial def closure (env : Lean.Environment) (roots : List Lean.Name) : Array Lean.Name := Id.run do
  let mut visited : Std.HashSet Lean.Name := {}
  let mut out : Array Lean.Name := #[]
  -- iterative DFS with explicit stack: (unit, expanded?)
  let mut stack : List (Lean.Name × Bool) := roots.map fun r => (unitKey env r, false)
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | (k, true) :: rest =>
      stack := rest
      out := out.push k
    | (k, false) :: rest =>
      if visited.contains k then
        stack := rest
      else
        visited := visited.insert k
        let ms := unitMembers env k
        let ds := ms.foldl (fun acc m => match env.find? m with
          | some ci => acc ++ deps ci
          | none => acc) #[]
        let kids := ds.toList.map (unitKey env) |>.filter (fun d => d != k && !visited.contains d)
        stack := kids.map (·, false) ++ (k, true) :: rest
  return out

end Scratch

namespace Scratch
open ConLeche

partial def showLevel : ConLeche.Level → String
  | .zero => "0"
  | .succ l => s!"({showLevel l}+1)"
  | .max a b => s!"max({showLevel a},{showLevel b})"
  | .imax a b => s!"imax({showLevel a},{showLevel b})"
  | .param n => toString n

partial def showE : ConLeche.Expr → String
  | .bvar i => s!"#{i}"
  | .fvar i _ => s!"x{i}"
  | .sort u => s!"Sort {showLevel u}"
  | .const n us => s!"{n}.\{{", ".intercalate (us.map showLevel)}}"
  | .app f a => s!"({showE f} {showE a})"
  | .lam t b => s!"(fun _:{showE t} => {showE b})"
  | .forallE t b => s!"(Π _:{showE t}, {showE b})"
  | .letE t v b => s!"(let _:{showE t} := {showE v}; {showE b})"
  | .lit (.natVal n) => s!"{n}"
  | .lit (.strVal s) => s!"\"{s}\""
  | .proj s i e => s!"{showE e}.{s}#{i}"

def short (s : String) (n : Nat := 600) : String := if s.length > n then (s.take n).toString ++ "…" else s


/-- Build the data environment for the prerequisites of the unit of `root`, and return it with the
target block declaration. -/
def prepare (lenv : Lean.Environment) (root : Lean.Name) : IO (Env × ConLeche.Declaration) := do
  let key := unitKey lenv root
  let order := closure lenv [root]
  let mut env := Env.empty
  let mut n := 0
  for k in order do
    if k == key then continue
    if let some d := tlUnit lenv k then
      env := env.pushDelta (declConstants d) (declTables d)
      n := n + 1
  IO.println s!"prereq units loaded as data: {n}"
  let some d := tlUnit lenv key | throw (IO.userError "no target")
  return (env, d)

end Scratch

/-! ## Phase `kernel` -/

namespace KernelPilot
open Lean

def listApp (T : Expr) : Expr := mkApp (mkConst `List [.zero]) T

def deltaName : Name := `KernelPilot.Wrap

def fieldPlain (α : Expr) : Expr := listApp α
def fieldBeta (α : Expr) : Expr := mkApp (.lam `X (mkSort (.succ .zero)) (listApp (.bvar 0)) .default) α
def fieldZeta (α : Expr) : Expr := .letE `X (mkSort (.succ .zero)) α (listApp (.bvar 0)) false
def fieldDelta (α : Expr) : Expr := mkApp (mkConst deltaName) α

/-- `inductive C (α : Type) | mk : field α → C α`, raw. -/
def mkC (name : Name) (field : Expr → Expr) : Declaration :=
  let ty := Expr.forallE `α (mkSort (.succ .zero)) (mkSort (.succ .zero)) .default
  let ctorTy := Expr.forallE `α (mkSort (.succ .zero))
    (.forallE `a (field (.bvar 0)) (mkApp (mkConst name) (.bvar 1)) .default) .default
  let ctor : Constructor := { name := Name.str name "mk", type := ctorTy }
  let ind : InductiveType := { name := name, type := ty, ctors := [ctor] }
  .inductDecl [] 1 [ind] false

/-- `inductive T | mk : C T → T`, raw. -/
def mkT (name C : Name) : Declaration :=
  let ctor : Constructor :=
    { name := Name.str name "mk",
      type := .forallE `a (mkApp (mkConst C) (mkConst name)) (mkConst name) .default }
  let ind : InductiveType := { name := name, type := mkSort (.succ .zero), ctors := [ctor] }
  .inductDecl [] 0 [ind] false

def wrapDecl : Declaration :=
  let val : DefinitionVal :=
    { name := deltaName, levelParams := [],
      type := .forallE `α (mkSort (.succ .zero)) (mkSort (.succ .zero)) .default,
      value := .lam `α (mkSort (.succ .zero)) (listApp (.bvar 0)) .default,
      hints := .abbrev, safety := .safe }
  .defnDecl val

def tlDeclBlock (d : Declaration) : Option (List ConLeche.ConstantInfo × Nat) :=
  match d with
  | .inductDecl _ np [ind] _ =>
    let types := [ConLeche.ConstantInfo.indInfo (Scratch.tlCV ⟨ind.name, [], ind.type⟩) {}]
    let ctors := ind.ctors.map fun c =>
      ConLeche.ConstantInfo.ctorInfo (Scratch.tlCV ⟨c.name, [], c.type⟩) np 1 (Scratch.tlName ind.name)
    some (types ++ ctors, np)
  | _ => none

def add (env : Environment) (d : Declaration) : Except Kernel.Exception Environment :=
  Lean.Environment.addDeclCore env 2000000 10000 d none

end KernelPilot

/-! ## Phase `audit` -/

structure AuditSt where
  total : Nat := 0
  changed : Nat := 0
  exposures : Nat := 0
  events : List String := []

abbrev AuditM := StateT AuditSt ConLeche.CheckM

open ConLeche in
def auditOps (members : List ConLeche.Name) : CheckerOps AuditM where
  inferType env d e := liftM ((pureOps .verified).inferType env d e)
  whnf env d e := do
    let nf ← liftM ((pureOps .verified).whnf env d e)
    let ih := e.getAppFn
    let nh := nf.getAppFn
    let chg := !(e == nf)
    let inConst := match ih with | .const .. => true | _ => false
    let exposed := match nh with
      | .const c _ => chg && (!inConst || (match ih with | .const c0 _ => c0 != c | _ => false))
      | _ => false
    modify fun st => { st with total := st.total + 1, changed := st.changed + chg.toNat, exposures := st.exposures + exposed.toNat }
    if chg then
      let hk := match nh with
        | .const c _ =>
          let kind := match env.find? c with
            | some (.indInfo ..) => "family"
            | some (.ctorInfo ..) => "constructor"
            | some (.defnInfo ..) => "definition"
            | some _ => "other"
            | none => "unknown"
          s!"nf head {c} ({kind}; block member: {members.contains c})"
        | .fvar .. => "nf head fvar"
        | .sort .. => "nf head sort"
        | .forallE .. => "nf head forall"
        | _ => "nf head other"
      let ikind := match ih with
        | .lam .. => "lambda" | .letE .. => "let" | .const c _ => s!"const {c}" | .fvar .. => "fvar"
        | .proj .. => "proj" | .app .. => "app" | .sort .. => "sort" | .forallE .. => "forall" | _ => "other"
      let line := s!"{if exposed then "EXPOSURE " else ""}depth {d}; input head {ikind}; {hk}; input {Scratch.short (Scratch.showE e) 240} => {Scratch.short (Scratch.showE nf) 200}"
      modify fun st => if st.events.contains line || st.events.length ≥ 40 then st else { st with events := st.events ++ [line] }
    pure nf
  ensureSort env d e := liftM ((pureOps .verified).ensureSort env d e)
  isDefEq env d a b := liftM ((pureOps .verified).isDefEq env d a b)

open ConLeche in
def auditPilot (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block _ := declaration | throw (IO.userError "not an inductive block")
  let members := block.filterMap fun ci => match ci with
    | .indInfo cv _ => some cv.name
    | _ => none
  match (checkDecl .verified (auditOps members) [] env declaration).run {} with
  | .error e => throw (IO.userError s!"audited checker failed: {repr e}")
  | .ok (_, st) =>
    IO.println s!"## {root}: whnf calls {st.total}; changed {st.changed}; exposures (input head not that constant, nf head constant) {st.exposures}; distinct changed pairs shown {st.events.length}"
    for line in st.events do IO.println s!"   {line}"

open Lean in
/-- The block of an accepted raw declaration, with the auxiliary recursors found by name text: the
kernel's `T.rec_i` names do not hash like the frontend's, so `Environment.find?` misses them. -/
def controlBlock (env : Lean.Environment) (T : Lean.Name) : Option ConLeche.Declaration := do
  let some (.inductInfo v) := env.find? T | none
  let findStr (s : String) : Option Lean.ConstantInfo :=
    (env.constants.toList.find? fun (n, _) => n.toString == s).map (·.2)
  let types := v.all.map fun X => match env.find? X with
    | some ci => ConLeche.ConstantInfo.indInfo (Scratch.tlCV ci.toConstantVal) {}
    | none => panic! "missing"
  let ctors := v.all.flatMap fun X => match env.find? X with
    | some (.inductInfo w) => w.ctors.map fun c => match env.find? c with
      | some (.ctorInfo cv) => ConLeche.ConstantInfo.ctorInfo (Scratch.tlCV cv.toConstantVal) cv.numParams cv.numFields (Scratch.tlName cv.induct)
      | _ => panic! "ctor"
    | _ => []
  let recNames := v.all.map (fun X => s!"{X}.rec") ++ (List.range v.numNested).map fun i => s!"{T}.rec_{i+1}"
  let recs := recNames.map fun r => match findStr r with
    | some (.recInfo rv) =>
      ConLeche.ConstantInfo.recInfo (Scratch.tlCV rv.toConstantVal)
        (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices)
        (rv.numParams + rv.numMotives + rv.numMinors) rv.k
        (rv.rules.map fun r => { ctor := Scratch.tlName r.ctor, nfields := r.nfields, fire := .plain, rhs := Scratch.tlExpr r.rhs })
    | _ => panic! s!"rec {r}"
  some (.indDecl (types ++ ctors ++ recs) v.numParams)

open Lean in
def kernelPilot (lenv : Lean.Environment) : IO Unit := do
  let some lenv ← pure (KernelPilot.add lenv KernelPilot.wrapDecl |>.toOption)
    | throw (IO.userError "wrapper definition rejected")
  let cName := `KernelPilot.C
  let tName := `KernelPilot.T
  let tDecl := KernelPilot.mkT tName cName
  -- The accepted control supplies the recursor records of the block (names are shared by all variants,
  -- and the walk's container classes `C T` and `List T` are the same), so con-leche's reader can
  -- parse the hand-built block; only its positivity pass is the measured verdict.
  let some afterPlainC := (KernelPilot.add lenv (KernelPilot.mkC cName KernelPilot.fieldPlain)).toOption
    | throw (IO.userError "plain C rejected")
  let some afterPlainT := (KernelPilot.add afterPlainC tDecl).toOption
    | throw (IO.userError "plain T rejected")
  let some (.indDecl block np) := controlBlock afterPlainT tName
    | throw (IO.userError "control block")
  IO.println s!"control block: {block.length} records, numParams {np}: {block.map fun ci => ci.toConstantVal.name}"
  match afterPlainT.find? tName with
  | some (.inductInfo v) => IO.println s!"control numNested {v.numNested}, all {v.all}"
  | _ => pure ()
  for (label, field) in [("plain List (control)", KernelPilot.fieldPlain),
      ("beta redex", KernelPilot.fieldBeta), ("let", KernelPilot.fieldZeta),
      ("definition", KernelPilot.fieldDelta)] do
    IO.println s!"### container field: {label}"
    match KernelPilot.add lenv (KernelPilot.mkC cName field) with
    | .error e => IO.println s!"  kernel on C: REJECT {← (Kernel.Exception.toMessageData e {}).toString}"
    | .ok afterC =>
      IO.println "  kernel on C: ACCEPT"
      match KernelPilot.add afterC tDecl with
      | .ok _ => IO.println "  kernel on T (nested through C T): ACCEPT"
      | .error e => IO.println s!"  kernel on T (nested through C T): REJECT {← (Kernel.Exception.toMessageData e {}).toString}"
      let order := Scratch.closure afterC [cName]
      let mut env := ConLeche.Env.empty
      for k in order do
        if let some d := Scratch.tlUnit afterC k then
          env := env.pushDelta (ConLeche.declConstants d) (ConLeche.declTables d)
      let ops := ConLeche.pureOps .verified
      match ConLeche.readBlock np block with
      | .error e => IO.println s!"  con-leche readBlock: REJECT {repr e}"
      | .ok p0 =>
        match ConLeche.reduceMembers ops env p0.nP p0.members with
        | .error e => IO.println s!"  con-leche reduceMembers: REJECT {repr e}"
        | .ok ms =>
          match ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0) with
          | .ok _ => IO.println "  con-leche positivity pass (checkBlockPass): ACCEPT"
          | .error e => IO.println s!"  con-leche positivity pass (checkBlockPass): REJECT {repr e}"
      match ConLeche.checkDecl .verified ops [] env (.indDecl block np) with
      | .ok _ => IO.println "  con-leche checkDecl (borrowed recursor records): ACCEPT"
      | .error e => IO.println s!"  con-leche checkDecl (borrowed recursor records): REJECT {repr e}"
      -- the same block with con-leche's own generated recursor records (what `consBlockRecsT` pushes)
      match ConLeche.readBlock np block with
      | .error _ => pure ()
      | .ok p0 =>
        match ConLeche.reduceMembers ops env p0.nP p0.members with
        | .error _ => pure ()
        | .ok ms =>
          match ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0) with
          | .error _ => pure ()
          | .ok q =>
            let p := q.p
            let envC := ConLeche.consBlockCtors p.nP p.ctorGroups q.env₁
            match ConLeche.checkBlockRec ops envC p (ConLeche.blockNestedBit p q.kinds) q.params q.tbl.toList q.rd q.cls block with
            | .error e => IO.println s!"  con-leche generator (checkBlockRec): REJECT {repr e}"
            | .ok out =>
              let recs := (out.zipIdx).map fun ((cv, M, rhss), m) =>
                ConLeche.ConstantInfo.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
                  (ConLeche.recKExpected p M) (ConLeche.generatedRules (p.rulePrefixAt m) M rhss)
              let honest := block.filter (fun ci => match ci with | .recInfo .. => false | _ => true) ++ recs
              match ConLeche.checkDecl .verified ops [] env (.indDecl honest np) with
              | .ok _ => IO.println s!"  con-leche checkDecl (its own generated recursors, {recs.length} records): ACCEPT"
              | .error e => IO.println s!"  con-leche checkDecl (its own generated recursors, {recs.length} records): REJECT {repr e}"
              let members := honest.filterMap fun ci => match ci with | .indInfo cv _ => some cv.name | _ => none
              match (ConLeche.checkDecl .verified (auditOps members) [] env (.indDecl honest np)).run {} with
              | .error _ => pure ()
              | .ok (_, st) =>
                IO.println s!"  audited whnf: calls {st.total}; changed {st.changed}; exposures {st.exposures}"
                for line in st.events do IO.println s!"     {line}"

/-! ## Phase `audit42`: a classified census of the changed `whnf` pairs -/

structure ClassSt where
  total : Nat := 0
  changed : Nat := 0
  /-- (input tag, normal-form tag, count, first example) -/
  keys : List (String × String × Nat × String) := []

abbrev ClassM := StateT ClassSt ConLeche.CheckM

open ConLeche in
def headKind (env : Env) (c : ConLeche.Name) : String :=
  match env.find? c with
  | some (.indInfo ..) => "family"
  | some (.ctorInfo ..) => "ctor"
  | some (.defnInfo ..) => "def"
  | some (.recInfo ..) => "rec"
  | some _ => "other"
  | none => "unknown"

open ConLeche in
/-- Does the term mention one of the block's members anywhere (a recursive occurrence candidate)? -/
def mentionsMember (members : List ConLeche.Name) : ConLeche.Expr → Bool
  | .const c _ => members.contains c
  | .app f a => mentionsMember members f || mentionsMember members a
  | .lam t b | .forallE t b => mentionsMember members t || mentionsMember members b
  | .letE t v b => mentionsMember members t || mentionsMember members v || mentionsMember members b
  | .proj c _ e => members.contains c || mentionsMember members e
  | .fvar _ t => mentionsMember members t
  | _ => false

open ConLeche in
/-- Does the term mention a hole variable (the walk replaces the block's members by the free variables
`lo ≤ i < hi`)? -/
def mentionsHole (lo hi : Nat) : ConLeche.Expr → Bool
  | .fvar i t => (lo ≤ i && i < hi) || mentionsHole lo hi t
  | .app f a => mentionsHole lo hi f || mentionsHole lo hi a
  | .lam t b | .forallE t b => mentionsHole lo hi t || mentionsHole lo hi b
  | .letE t v b => mentionsHole lo hi t || mentionsHole lo hi v || mentionsHole lo hi b
  | .proj _ _ e => mentionsHole lo hi e
  | _ => false

open ConLeche in
def inTag (env : Env) (e : ConLeche.Expr) : String :=
  match e with
  | .forallE .. => "forall"
  | _ =>
    match e.getAppFn with
    | .lam .. => "lambda"
    | .letE .. => "let"
    | .const c _ => s!"const-{headKind env c}"
    | .fvar .. => "fvar"
    | .proj .. => "proj"
    | .sort .. => "sort"
    | .lit .. => "lit"
    | .forallE .. => "forall"
    | _ => "other"

open ConLeche in
def nfTag (env : Env) (members : List ConLeche.Name) (e : ConLeche.Expr) : String :=
  match e with
  | .forallE .. => "forall"
  | _ =>
    match e.getAppFn with
    | .const c _ => s!"const-{headKind env c}{if members.contains c then "-member" else ""}"
    | .fvar .. => "fvar"
    | .lam .. => "lambda"
    | .sort .. => "sort"
    | .lit .. => "lit"
    | .proj .. => "proj"
    | _ => "other"

open ConLeche in
def classOps (members : List ConLeche.Name) (lo hi : Nat) : CheckerOps ClassM where
  inferType env d e := liftM ((pureOps .verified).inferType env d e)
  whnf env d e := do
    let nf ← liftM ((pureOps .verified).whnf env d e)
    let chg := !(e == nf)
    modify fun st => { st with total := st.total + 1, changed := st.changed + chg.toNat }
    if chg then
      let a := inTag env e ++ (if mentionsMember members e then "+member" else "") ++
        (if mentionsHole lo hi e then "+hole" else "")
      let b := nfTag env members nf ++ (if mentionsMember members nf then "+member" else "") ++
        (if mentionsHole lo hi nf then "+hole" else "")
      let ex := s!"depth {d}: {Scratch.short (Scratch.showE e) 200} => {Scratch.short (Scratch.showE nf) 160}"
      modify fun st =>
        match st.keys.find? (fun k => k.1 == a && k.2.1 == b) with
        | some _ => { st with keys := st.keys.map fun k => if k.1 == a && k.2.1 == b then (k.1, k.2.1, k.2.2.1 + 1, k.2.2.2) else k }
        | none => { st with keys := st.keys ++ [(a, b, 1, ex)] }
    pure nf
  ensureSort env d e := liftM ((pureOps .verified).ensureSort env d e)
  isDefEq env d a b := liftM ((pureOps .verified).isDefEq env d a b)

open ConLeche in
def audit42 (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block _ := declaration | throw (IO.userError "not an inductive block")
  let members := block.filterMap fun ci => match ci with
    | .indInfo cv _ => some cv.name
    | _ => none
  let verdict := match checkDecl .verified (pureOps .verified) [] env declaration with
    | .ok _ => "accept"
    | .error _ => "reject"
  let .indDecl _ nP := declaration | throw (IO.userError "not an inductive block")
  -- hole variables of the root walk: the block's members are the free variables nP ≤ i < nP + members
  match (checkDecl .verified (classOps members nP (nP + members.length)) [] env declaration).run {} with
  | .error e => IO.println s!"FAILED\t{root}\t{repr e}"
  | .ok (_, st) =>
    IO.println s!"SUMMARY\t{root}\t{verdict}\t{st.total}\t{st.changed}"
    for (a, b, n, ex) in st.keys do
      IO.println s!"KEY\t{root}\t{a}\t{b}\t{n}\t{ex}"

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  match (← IO.getEnv "VLEAN_PILOT_PHASE") with
  | some "kernel" => kernelPilot lenv
  | some "audit42" =>
    let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
      | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
    let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
      | throwError "target {rootText} was not imported"
    audit42 lenv root
  | _ =>
    let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
      | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
    let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
      | throwError "target {rootText} was not imported"
    auditPilot lenv root
