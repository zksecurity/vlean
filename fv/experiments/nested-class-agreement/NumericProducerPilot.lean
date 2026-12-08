/-
Numeric producer pilot. Experiments only; no proof module imports this file.

The actual translated environment of a block's prerequisites is renamed to the numeric view of the
public rule: every constant (prerequisite or block member) gets a global slot `i` and the name
`.num .anonymous i`, level parameters become the positional formals, and the stage's `isInd` column is
read from the metadata (an inductive former of the prerequisites, or a former of the block, which is
stored in the view as a type-only entry). The exact finite producers of the public rule then run on
the block's former types, constructor types and constructor field types: `inferAtTypeG` (the data-only
form of `inferAtType`, `NestedPublicInferCertificate`), `normAt` and `compareAtB`.

This measures that the producers *run*. It is not a certificate: the facts `HeadSupport`, the literal
basis entries and the stage columns of an `Admits` history are not validated here.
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

def pilot (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  -- global slot enumeration of every constant
  let names := env.consts.map (·.name) ++ block.map (·.toConstantVal.name)
  let mut slots : Std.HashMap String Nat := {}
  let mut n := 0
  for nm in names do
    unless slots.contains (toString nm) do
      slots := slots.insert (toString nm) n
      n := n + 1
  let slot (nm : ConLeche.Name) : Nat := (slots.get? (toString nm)).getD 0
  let rn (nm : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot nm)
  -- the view: the prerequisites (no recursors) and the block's formers and constructors, type-only
  let prior := env.consts.filterMap (renameCI rn)
  let formers := block.filterMap fun ci => match ci with | .indInfo cv _ => some cv | _ => none
  let ctorCVs := block.filterMap fun ci => match ci with | .ctorInfo cv .. => some cv | _ => none
  let typeOnly := (formers ++ ctorCVs).map fun cv => ConLeche.ConstantInfo.thmInfo (renameCV rn cv)
  let view : ConLeche.Env := ⟨prior ++ typeOnly, env.tables⟩
  let inds := env.consts.filterMap (fun ci => match ci with | .indInfo cv _ => some (slot cv.name) | _ => none)
    ++ formers.map (fun cv => slot cv.name)
  let stage : Context :=
    (Admission.empty.1, { RecursorRows.emptyDeclarations with isInd := fun i => inds.contains i })
  let natSlot := (slots.get? "Nat")
  let strSlot := (slots.get? "String")
  let ps := formals ((formers.head?.map fun cv => cv.levelParams.length).getD 0)
  let inferG := fun (d : Nat) (e : ConLeche.Expr) =>
    VLean.FamilySoundness.NestedPublicInferCertificate.inferAtTypeG natSlot strSlot stage view ps 4096 4096 d e
  let norm := fun (e : ConLeche.Expr) => VLean.FamilySoundness.NestedPublicNormalCertificate.normAt stage view ps 4096 e
  let mut fRun : Run := {}
  let mut cRun : Run := {}
  let mut nRun : Run := {}
  for cv in formers do
    let ty := mapConst rn (cv.type.instantiateLevelParams cv.levelParams ((formals cv.levelParams.length).map .param))
    fRun := fRun.record (isSort (inferG 0 ty)) fun _ => s!"former {cv.name}: {Scratch.short (Scratch.showE ty) 300}"
  for cv in ctorCVs do
    let ty := mapConst rn (cv.type.instantiateLevelParams cv.levelParams ((formals cv.levelParams.length).map .param))
    cRun := cRun.record (isSort (inferG 0 ty)) fun _ => s!"ctor {cv.name}: {Scratch.short (Scratch.showE ty) 300}"
    -- the constructor's field types, opened at the parameters and previous fields
    let nF := (block.filterMap fun ci => match ci with | .ctorInfo c _ nf _ => if c.name == cv.name then some nf else none | _ => none).headD 0
    match ConLeche.openPisAtFvars (nP + nF) ty 0 with
    | none => nRun := nRun.record false fun _ => s!"ctor {cv.name}: not opened"
    | some (fvs, _) =>
      for (fv, j) in fvs.zipIdx do
        if j ≥ nP then
          let fty := fv.fvarTypeD
          nRun := nRun.record (norm fty).isSome fun _ =>
            s!"field {j - nP} of {cv.name}: {Scratch.short (Scratch.showE fty) 300}"
  -- the recursor stage: stream recursors type-only in the view, their types and rules, and the generated
  -- family against them (the recursors' own level parameters are their positional formals)
  let streamRecs := block.filterMap fun ci => match ci with
    | .recInfo cv _ _ _ rules => some (cv, rules)
    | _ => none
  let view2 : ConLeche.Env :=
    ⟨view.consts ++ streamRecs.map (fun (cv, _) => ConLeche.ConstantInfo.thmInfo (renameCV rn cv)), view.tables⟩
  let inferR := fun (ps' : List ConLeche.Name) (d : Nat) (e : ConLeche.Expr) =>
    VLean.FamilySoundness.NestedPublicInferCertificate.inferAtTypeG natSlot strSlot stage view2 ps' 4096 4096 d e
  let ren (cv : ConLeche.ConstantVal) (e : ConLeche.Expr) : ConLeche.Expr :=
    mapConst rn (e.instantiateLevelParams cv.levelParams ((formals cv.levelParams.length).map .param))
  let mut rtRun : Run := {}
  let mut ruRun : Run := {}
  for (cv, rules) in streamRecs do
    let ps' := formals cv.levelParams.length
    rtRun := rtRun.record (isSort (inferR ps' 0 (ren cv cv.type))) fun _ => s!"recursor type {cv.name}: {Scratch.short (Scratch.showE (ren cv cv.type)) 300}"
    for r in rules do
      ruRun := ruRun.record (inferR ps' 0 (ren cv r.rhs)).isSome fun _ => s!"rule {r.ctor} of {cv.name}: {Scratch.short (Scratch.showE (ren cv r.rhs)) 300}"
  -- the generated family
  let ops := ConLeche.pureOps .verified
  let mut gtRun : Run := {}   -- unequal generated type: compareAtB (stream type) (generated type)
  let mut guRun : Run := {}   -- unequal rules: the inferred types compared
  let mut gwRun : Run := {}   -- unequal rules: the right-hand sides compared (public compare: no λ case)
  let mut gsRun : Run := {}   -- the same by `streamCompareAtB` (the finite producer of the public `StreamCompareAt`)
  let mut genNote := ""
  match ConLeche.readBlock nP block with
  | .error _ => genNote := "readBlock failed"
  | .ok p0 =>
    match ConLeche.reduceMembers ops env p0.nP p0.members with
    | .error _ => genNote := "reduceMembers failed"
    | .ok ms =>
      match ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0) with
      | .error _ => genNote := "checkBlockPass failed"
      | .ok q =>
        let p := q.p
        let envC := ConLeche.consBlockCtors p.nP p.ctorGroups q.env₁
        match ConLeche.checkBlockRec ops envC p (ConLeche.blockNestedBit p q.kinds) q.params q.tbl.toList q.rd q.cls block with
        | .error _ => genNote := "checkBlockRec failed"
        | .ok out =>
          -- the stage's view: the recursors typed by the GENERATED (computed) types, type-only
          let view3 : ConLeche.Env :=
            ⟨view.consts ++ out.map (fun g => ConLeche.ConstantInfo.thmInfo (renameCV rn g.1)), view.tables⟩
          let inferR3 := fun (ps' : List ConLeche.Name) (d : Nat) (e : ConLeche.Expr) =>
            VLean.FamilySoundness.NestedPublicInferCertificate.inferAtTypeG natSlot strSlot stage view3 ps' 4096 4096 d e
          for (rc, g) in p.recs.zip out do
            let ps' := formals g.1.levelParams.length
            if rc.cvR.type == g.1.type then pure () else
              let st := ren rc.cvR rc.cvR.type
              let gt := ren g.1 g.1.type
              gtRun := gtRun.record
                (VLean.FamilySoundness.NestedPublicCompareCertificate.compareAtB stage view3 ps' 0 st gt)
                fun _ => s!"recursor {rc.cvR.name}: {Scratch.short (Scratch.showE st) 200} VS {Scratch.short (Scratch.showE gt) 200}"
            for (rule, gen) in rc.rules.zip g.2.2 do
              if rule.rhs == gen then pure () else
                let sr := ren rc.cvR rule.rhs
                let gr := ren g.1 gen
                let ts := inferR3 ps' 0 sr
                let tg := inferR3 ps' 0 gr
                guRun := guRun.record
                  (match ts, tg with
                    | some a, some b => VLean.FamilySoundness.NestedPublicCompareCertificate.compareAtB stage view3 ps' 0 a b
                    | _, _ => false)
                  fun _ => s!"rule {rule.ctor}: types {ts.isSome} {tg.isSome}"
                gsRun := gsRun.record
                  (VLean.FamilySoundness.NestedPublicStreamCertificate.streamCompareAtB natSlot strSlot stage view3 ps' 4096 4096 0 sr gr)
                  fun _ => s!"rule {rule.ctor} (streamCompareAtB)"
                gwRun := gwRun.record
                  (VLean.FamilySoundness.NestedPublicCompareCertificate.compareAtB stage view3 ps' 0 sr gr)
                  fun _ => s!"rule {rule.ctor}: {Scratch.short (Scratch.showE sr) 160} VS {Scratch.short (Scratch.showE gr) 160}"
  IO.println s!"## {root}: slots {n}; view {view.consts.length} constants; inductive slots {inds.length}"
  IO.println s!"   stream recursor types inferred as sorts {rtRun.ok}/{rtRun.total}; stream rule right-hand sides inferred {ruRun.ok}/{ruRun.total}"
  IO.println s!"   generated vs stream (unequal only): recursor types compared {gtRun.ok}/{gtRun.total}; rule types compared {guRun.ok}/{guRun.total}; rule right-hand sides compared {gwRun.ok}/{gwRun.total}; same by streamCompareAtB {gsRun.ok}/{gsRun.total} {genNote}"
  for l in rtRun.fails ++ ruRun.fails ++ gtRun.fails ++ guRun.fails ++ gwRun.fails do IO.println s!"   FAIL {l}"
  IO.println s!"   former types inferred as sorts {fRun.ok}/{fRun.total}; constructor types {cRun.ok}/{cRun.total}; constructor field normalizations {nRun.ok}/{nRun.total}"
  for l in fRun.fails ++ cRun.fails ++ nRun.fails do IO.println s!"   FAIL {l}"

end NumPilot

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
    | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
  let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
    | throwError "target {rootText} was not imported"
  NumPilot.pilot lenv root
