/-
Numeric apartness pilot (class-row selection census). Experiments only; no proof module imports this file.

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
import Proof.Families.NestedPublicApartCertificate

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

/-- A toy view: two families `A B : Type` (slots 0, 1) and `F : Type → Type` (slot 2). -/
def toyApart : IO Unit := do
  let tp : ConLeche.Expr := .sort (.succ .zero)
  let nm (i : Nat) : ConLeche.Name := .num .anonymous i
  let view : ConLeche.Env := ⟨[.indInfo ⟨nm 0, [], tp⟩ {}, .indInfo ⟨nm 1, [], tp⟩ {},
    .indInfo ⟨nm 2, [], .forallE tp tp⟩ {}], []⟩
  let stage : Context := (Admission.empty.1, { RecursorRows.emptyDeclarations with isInd := fun i => i < 3 })
  let A : ConLeche.Expr := .const (nm 0) []
  let B : ConLeche.Expr := .const (nm 1) []
  let FA : ConLeche.Expr := .app (.const (nm 2) []) A
  let FB : ConLeche.Expr := .app (.const (nm 2) []) B
  let ap := fun (n : Nat) (x y : ConLeche.Expr) =>
    VLean.FamilySoundness.NestedPublicApartCertificate.apartAtB none none stage view [] 64 64 0 n x y
  IO.println s!"toy: A vs B {ap 2 A B}; A vs A {ap 2 A A}; F A vs F B (spine, args apart) {ap 3 FA FB}; F A vs F A {ap 3 FA FA}; A vs F A {ap 2 A FA}"

def apartPilot (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  toyApart
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let names := env.consts.map (·.name) ++ block.map (·.toConstantVal.name)
  let mut slots : Std.HashMap String Nat := {}
  let mut n := 0
  for nm in names do
    unless slots.contains (toString nm) do
      slots := slots.insert (toString nm) n
      n := n + 1
  let slot (nm : ConLeche.Name) : Nat := (slots.get? (toString nm)).getD 0
  let rn (nm : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot nm)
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
  -- the actual selection data
  let ops := ConLeche.pureOps .verified
  let .ok p0 := ConLeche.readBlock nP block | throw (IO.userError "readBlock failed")
  let .ok ms := ConLeche.reduceMembers ops env p0.nP p0.members | throw (IO.userError "reduceMembers failed")
  let .ok q := ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0)
    | throw (IO.userError "checkBlockPass failed")
  let p := q.p
  let fs := formals p.lps.length
  let rl (l : ConLeche.Level) : ConLeche.Level := ConLeche.Level.subst p.lps (fs.map .param) l
  let r0 (e : ConLeche.Expr) : ConLeche.Expr := mapConst rn (e.instantiateLevelParams p.lps (fs.map .param))
  let renMember (m : ConLeche.MemberShape) : ConLeche.MemberShape :=
    { m with cvT := renameCV rn m.cvT, ctors := m.ctors.map fun c => (renameCV rn c.1, c.2) }
  let p' : ConLeche.BlockShape := { p with members := p.members.map renMember }
  let formerTys' := p'.formers.map (·.type)
  let renM (M : ConLeche.TargetMajor) : ConLeche.TargetMajor :=
    { M with ind := rn M.ind, lvls := M.lvls.map rl, ds := M.ds.map r0, ctors := M.ctors.map (fun c => (renameCV rn c.1, c.2)), pfvs := M.pfvs.map r0, nfs := [] }
  let mut pairs := 0
  let mut matched := 0
  let mut apart := 0
  let mut legacy := 0
  let mut missing : List String := []
  let mut lvlApart := 0
  for M in q.cls do
    let M' := renM M
    for e in q.tbl.toList do
      if M.ctors.any (·.1.name == e.ctor) then
        pairs := pairs + 1
        let us := e.lvls.map rl
        let ds := e.ds.map r0
        if VLean.FamilySoundness.NestedKeySelectionCertificate.keyMatchLiteralB view p' formerTys' M' us ds then
          matched := matched + 1
        else
          let a := VLean.FamilySoundness.NestedPublicApartCertificate.keyApartAtB natSlot strSlot stage view
            (formals p.lps.length) 4096 4096 128 p' formerTys' M' us ds
          if VLean.FamilySoundness.NestedKeySelectionCertificate.keyApartB view p' formerTys' M' 4096 128 us ds then
            legacy := legacy + 1
          if a then
            apart := apart + 1
            if ConLeche.Level.isEquivList M'.lvls us == some false then lvlApart := lvlApart + 1
          else
            missing := missing ++ [s!"{e.ctor} / class {M.ind}: {M'.ds.map fun x => Scratch.short (Scratch.showE x) 120} versus {ds.map fun x => Scratch.short (Scratch.showE x) 120}"]
  IO.println s!"## {root}: classes {q.cls.length}; rows {q.tbl.size}; class-row pairs {pairs}; literal match {matched}; apart by keyApartAtB {apart} (universe-apart {lvlApart}); legacy keyApartB on the numeric view {legacy}; missing {missing.length}"
  for l in missing.take 4 do IO.println s!"   MISSING {l}"

end NumPilot

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
    | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
  let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
    | throwError "target {rootText} was not imported"
  NumPilot.apartPilot lenv root
