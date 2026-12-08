/-
Exact finite tail-component pilot. The stream openings, rule agreements,
projections and annotation-aware iota readings are the proven raw producers.
Recursors use motiveName :: formals numUniverses when large, as the Spec
requires; firing levels and parameters are renamed along with rule bodies.

This is NOT a complete certificate. Its contexts, literal slots and annotation
roles are metadata proposals, without Source.valid or an admitted-history
proof. Its generated terms are proposed by checkBlockRec. The final gate must
validate these inputs and the remaining certificate fields independently.
No proof module imports this experiment.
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
import Proof.Families.NestedPublicInferCertificate
import Spec.TermAdmission.PointDeclarations
import Proof.Families.NestedPublicStreamCertificate
import Proof.Families.NestedPublicTailCertificate
import Proof.Families.NestedPublicIotaCertificate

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


/-! ## The numeric view -/

namespace NumPilot
open VLean.Core VLean.Core.Families VLean.Core.Families.Nested.PublicCheck

def mapConst (f : ConLeche.Name → ConLeche.Name) : ConLeche.Expr → ConLeche.Expr
  | .const n us => .const (f n) us
  | .app a b => .app (mapConst f a) (mapConst f b)
  | .lam t b => .lam (mapConst f t) (mapConst f b)
  | .forallE t b => .forallE (mapConst f t) (mapConst f b)
  | .letE t v b => .letE (mapConst f t) (mapConst f v) (mapConst f b)
  | .proj s i e => .proj (f s) i (mapConst f e)
  | .fvar i t => .fvar i (mapConst f t)
  | e => e

def renameCV (f : ConLeche.Name → ConLeche.Name) (cv : ConLeche.ConstantVal) : ConLeche.ConstantVal :=
  let fs := formals cv.levelParams.length
  { name := f cv.name, levelParams := fs,
    type := mapConst f (cv.type.instantiateLevelParams cv.levelParams (fs.map .param)) }

def renameValue (f : ConLeche.Name → ConLeche.Name) (cv : ConLeche.ConstantVal) (v : ConLeche.Expr) :
    ConLeche.Expr :=
  mapConst f (v.instantiateLevelParams cv.levelParams ((formals cv.levelParams.length).map .param))

/-- A constant of the numeric view; recursors are not part of a view. -/
def renameCI (f : ConLeche.Name → ConLeche.Name) : ConLeche.ConstantInfo → Option ConLeche.ConstantInfo
  | .axiomInfo cv => some (.axiomInfo (renameCV f cv))
  | .defnInfo cv v h => some (.defnInfo (renameCV f cv) (renameValue f cv v) h)
  | .thmInfo cv => some (.thmInfo (renameCV f cv))
  | .indInfo cv caps => some (.indInfo (renameCV f cv) caps)
  | .ctorInfo cv np nf ind => some (.ctorInfo (renameCV f cv) np nf (f ind))
  | .recInfo .. => none

structure Run where
  total : Nat := 0
  ok : Nat := 0
  fails : List String := []

def Run.record (r : Run) (good : Bool) (msg : Unit → String) : Run :=
  { total := r.total + 1, ok := r.ok + good.toNat,
    fails := if good || r.fails.length ≥ 3 then r.fails else r.fails ++ [msg ()] }

def isSort : Option ConLeche.Expr → Bool
  | some (.sort _) => true
  | _ => false

def fullCI (rn : ConLeche.Name → ConLeche.Name) : ConLeche.ConstantInfo → ConLeche.ConstantInfo
  | .recInfo cv mI rP ik rules =>
    .recInfo (renameCV rn cv) mI rP ik (rules.map fun rl => { rl with
      ctor := rn rl.ctor
      rhs := renameValue rn cv rl.rhs })
  | ci => (renameCI rn ci).getD ci

def projection (rn : ConLeche.Name → ConLeche.Name) (t : ConLeche.ProjTable) : ConLeche.ProjTable :=
  let fs := formals t.levelParams.length
  { t with
    structName := rn t.structName
    levelParams := fs
    bodies := t.bodies.map fun b => mapConst rn (b.instantiateLevelParams t.levelParams (fs.map .param)) }

/-- Component validation of the exact raw tail judgments. This is not a full certificate:
source tables, stages and literal basis remain the metadata proposals of the leaf pilot,
and generated terms are proposed by checkBlockRec. Annotation slots are identified by their
native declaration names here; canonical admission of those slots is not proved by this harness. -/
def pilot (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let names := env.consts.map (·.name) ++ block.map (·.toConstantVal.name)
  let mut slots : Std.HashMap String Nat := {}
  let mut count := 0
  for nm in names do
    unless slots.contains (toString nm) do
      slots := slots.insert (toString nm) count
      count := count + 1
  let slot (nm : ConLeche.Name) : Nat :=
    match slots.get? (toString nm) with
    | some i => i
    | none => panic! s!"unresolved numeric slot for {nm}"
  let rn (nm : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot nm)
  let formers := block.filterMap fun ci => match ci with | .indInfo cv _ => some cv | _ => none
  let ctorCVs := block.filterMap fun ci => match ci with | .ctorInfo cv .. => some cv | _ => none
  let view : ConLeche.Env := ⟨env.consts.filterMap (renameCI rn) ++
    (formers ++ ctorCVs).map (fun cv => ConLeche.ConstantInfo.thmInfo (renameCV rn cv)), []⟩
  let inds := env.consts.filterMap (fun ci => match ci with | .indInfo cv _ => some (slot cv.name) | _ => none)
    ++ formers.map (fun cv => slot cv.name)
  let stage : Context :=
    (Admission.empty.1, { RecursorRows.emptyDeclarations with isInd := fun i => inds.contains i })
  let natSlot := slots.get? "Nat"
  let strSlot := slots.get? "String"
  let ann := fun i =>
    if (["outParam", "semiOutParam"].any fun n => slots.get? n == some i) then some 1
    else if (["optParam", "autoParam"].any fun n => slots.get? n == some i) then some 2 else none
  let ops := ConLeche.pureOps .verified
  let .ok p0 := ConLeche.readBlock nP block | throw (IO.userError "readBlock proposal failed")
  let recPs := if p0.large then motiveName :: formals p0.lps.length else formals p0.lps.length
  let recCV (cv : ConLeche.ConstantVal) : ConLeche.ConstantVal :=
    { name := rn cv.name, levelParams := recPs,
      type := mapConst rn (cv.type.instantiateLevelParams cv.levelParams (recPs.map .param)) }
  let recExpr (cv : ConLeche.ConstantVal) (e : ConLeche.Expr) :=
    mapConst rn (e.instantiateLevelParams cv.levelParams (recPs.map .param))
  let recFire (cv : ConLeche.ConstantVal) : ConLeche.RecRuleFire → ConLeche.RecRuleFire
    | .plain => .plain
    | .levels us => .levels (us.map (ConLeche.Level.subst cv.levelParams (recPs.map .param)))
    | .nested us ds => .nested (us.map (ConLeche.Level.subst cv.levelParams (recPs.map .param)))
        (ds.map (recExpr cv))
  let .ok ms := ConLeche.reduceMembers ops env p0.nP p0.members | throw (IO.userError "member proposal failed")
  let .ok q := ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0)
    | throw (IO.userError "pass proposal failed")
  let p := q.p
  let envC := ConLeche.consBlockCtors p.nP p.ctorGroups q.env₁
  let .ok out := ConLeche.checkBlockRec ops envC p (ConLeche.blockNestedBit p q.kinds)
    q.params q.tbl.toList q.rd q.cls block | throw (IO.userError "generated proposal failed")
  let viewR : ConLeche.Env := ⟨view.consts ++ out.map (fun g =>
    ConLeche.ConstantInfo.thmInfo (recCV g.1)), []⟩
  let mut types : Run := {}
  let mut rules : Run := {}
  for (rc, g) in p.recs.zip out do
    let cv := recCV rc.cvR
    let gc := recCV g.1
    let bundle : StageBundle := ⟨stage, cv.levelParams, viewR⟩
    unless rc.cvR.type == g.1.type do
      types := types.record
        (VLean.FamilySoundness.NestedPublicTailCertificate.recTypeAtB natSlot strSlot bundle
          4096 4096 cv.levelParams (rc.mI + 1) cv.type gc.type)
        fun _ => s!"RecTypeAt {rc.cvR.name}"
    for (rl, gen) in rc.rules.zip g.2.2 do
      unless rl.rhs == gen do
        rules := rules.record
          (VLean.FamilySoundness.NestedPublicTailCertificate.ruleAgreeAtB natSlot strSlot bundle
            4096 4096 cv.levelParams (recExpr rc.cvR rl.rhs) (recExpr g.1 gen))
          fun _ => s!"RuleAgreeAt {rc.cvR.name}/{rl.ctor}"
  let some tables := ConLeche.blockTables p0 p0.members | throw (IO.userError "table reading failed")
  let mut projections : Run := {}
  for t in tables do
    projections := projections.record
      (VLean.FamilySoundness.NestedPublicTailCertificate.projectionAtB natSlot strSlot view (projection rn t))
      fun _ => s!"ProjectionAt {t.structName}"
  let installed := env.pushDelta (ConLeche.blockConstants p0) tables
  let numeric : ConLeche.Env := ⟨installed.consts.map (fullCI rn), []⟩
  let mut iota : Run := {}
  for rc in p0.recs do
    let cv := recCV rc.cvR
    for (rl, i) in rc.rules.zipIdx do
      let rr := { rl with
        ctor := rn rl.ctor
        rhs := recExpr rc.cvR rl.rhs
        fire := recFire rc.cvR (ConLeche.recFire p0 rc) }
      iota := iota.record
        (VLean.FamilySoundness.NestedPublicIotaCertificate.rulePartsAtB ann 4096 numeric.find? cv
          rc.mI rc.rP i rr) fun _ => s!"RulePartsAt {rc.cvR.name}/{rl.ctor}"
  IO.println s!"## {root}: exact raw tail components; source/stage/basis/authentication conditional"
  IO.println s!"  RecTypeAt {types.ok}/{types.total}; RuleAgreeAt {rules.ok}/{rules.total}; ProjectionAt {projections.ok}/{projections.total}; RulePartsAt {iota.ok}/{iota.total}"
  for e in types.fails ++ rules.fails ++ projections.fails ++ iota.fails do IO.println s!"  FAIL {e}"
  unless [types, rules, projections, iota].all (fun r => r.ok == r.total) do
    throw (IO.userError "raw tail component rejected")

end NumPilot

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
    | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
  let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
    | throwError "target {rootText} was not imported"
  NumPilot.pilot lenv root
