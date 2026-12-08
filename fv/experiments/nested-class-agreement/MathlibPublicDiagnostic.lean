/-
Diagnostic harness copied from the independent nested-rule investigation.
It translates the running Lean 4.36 environment, loads dependencies as data,
then calls the actual public checker and measures sufficient typing and row
conditions. It does not construct an admission-history or certificate proof.
No solution imports this experiment. The selected root is a runtime setting.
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
import Proof.Families.NestedLevelCompare
import Proof.Families.NestedKeySelectionCertificate
import Proof.Families.NestedTermCertificate
import Proof.Families.NestedExtendedComparison
import Proof.Families.NestedValueAliasComparison
import Proof.Families.NestedDefinitionNormalization
import Proof.Families.NestedDefinitionChain
import Proof.Families.NestedRowCertificate
import Spec.Rules.Families.NestedPublicSites
import Proof.Families.NestedWalkedGenerator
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

/-- `literalType` of NestedLiteralInference, reporting the first failing node. -/
def litTy (env : Env) : Nat → Nat → ConLeche.Expr → Except String ConLeche.Expr
  | 0, _, _ => .error "fuel"
  | fuel+1, d, e => match e with
    | .sort u => pure (.sort (.succ u))
    | .fvar i ty => if i < d then pure ty else .error "fvar scope"
    | .const n us => do
      let some ci := env.find? n | .error s!"unknown constant {n}"
      if us.length = ci.toConstantVal.levelParams.length then
        pure (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else .error s!"level arity {n}"
    | .app f a => do
      let tf ← litTy env fuel d f
      let .forallE dom body := tf
        | .error s!"APP-FN-NOT-PI: fn {short (showE f)}\n   has literal type {short (showE tf)}"
      let ta ← litTy env fuel d a
      if ta = dom then pure (body.instantiate1 a)
      else .error s!"APP-ARG-MISMATCH in {short (showE (.app f a))}\n   arg {short (showE a)}\n   arg type {short (showE ta)}\n   expected {short (showE dom)}"
    | .forallE dom body => do
      let td ← litTy env fuel d dom
      let .sort u := td | .error s!"PI-DOM-NOT-SORT: {short (showE dom)} : {short (showE td)}"
      let tb ← litTy env fuel (d+1) (body.instantiate1 (.fvar d dom))
      let .sort v := tb | .error s!"PI-BODY-NOT-SORT: {short (showE tb)}"
      pure (.sort (.imax u v))
    | .lam dom body => do
      let td ← litTy env fuel d dom
      let .sort _ := td | .error s!"LAM-DOM-NOT-SORT: {short (showE dom)} : {short (showE td)}"
      let ty ← litTy env fuel (d+1) (body.instantiate1 (.fvar d dom))
      pure (.forallE dom (ty.abstract1 d))
    | .letE .. => .error "LET node"
    | .proj .. => .error "PROJ node"
    | .lit .. => .error "LIT node"
    | .bvar _ => .error "loose bvar"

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



namespace Scratch
open ConLeche

structure Flags where
  extended : Bool := false
  lvl : Bool := false    -- sorts/const levels up to Level.isEquiv
  skel : Bool := false   -- proved comparison: equality, sort levels, and Pi telescopes
  certified : Bool := false -- diagnostic trace using the concrete proved term leaves
  wrap : Bool := false   -- strip optParam/autoParam/outParam/semiOutParam heads
  beta : Bool := false
  zeta : Bool := false
  full : Bool := false   -- con-leche isDefEq / whnf as a reference
deriving Repr

def wrappers : List ConLeche.Name :=
  [`optParam, `autoParam, `outParam, `semiOutParam].map Name.ofLeanName

def mkApps (f : ConLeche.Expr) : List ConLeche.Expr → ConLeche.Expr
  | [] => f
  | a :: as => mkApps (.app f a) as

partial def headNorm (fl : Flags) (e : ConLeche.Expr) : ConLeche.Expr :=
  match e with
  | .letE _ v b => if fl.zeta then headNorm fl (b.instantiate1 v) else e
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn, args with
    | .const n _, t :: _ => if fl.wrap && wrappers.contains n then headNorm fl t else e
    | .lam _ b, a :: rest => if fl.beta then headNorm fl (mkApps (b.instantiate1 a) rest) else e
    | _, _ => e

partial def eqX (fl : Flags) (a b : ConLeche.Expr) : Bool :=
  if a == b then true else
  let a := headNorm fl a
  let b := headNorm fl b
  match a, b with
  | .sort u, .sort v => if fl.lvl then Level.isEquiv u v == some true else u == v
  | .const n us, .const m vs => n == m && (if fl.lvl then Level.isEquivList us vs == some true else us == vs)
  | .app f x, .app g y => eqX fl f g && eqX fl x y
  | .lam t b, .lam s c => eqX fl t s && eqX fl b c
  | .forallE t b, .forallE s c => eqX fl t s && eqX fl b c
  | .letE t v b, .letE s w c => eqX fl t s && eqX fl v w && eqX fl b c
  | .proj s i e, .proj t j f => s == t && i == j && eqX fl e f
  | .fvar i _, .fvar j _ => i == j
  | x, y => x == y

def conv (fl : Flags) (env : Env) (d : Nat) (a b : ConLeche.Expr) : Bool :=
  if fl.full then
    match isDefEqCore .verified false env d a b with
    | .ok r => r
    | .error _ => false
  else if fl.extended then VLean.FamilySoundness.NestedExtendedComparison.cmpExtendedB env d a b
  else if fl.certified then VLean.FamilySoundness.NestedTermCertificate.cmpB env a b
  else if fl.skel then VLean.FamilySoundness.NestedLevelCompare.skelCheck a b
  else eqX fl a b

def toPi (fl : Flags) (env : Env) (d : Nat) (t : ConLeche.Expr) : ConLeche.Expr :=
  if fl.certified then (VLean.FamilySoundness.NestedTermCertificate.headNorm env 4096 t).getD t
  else if fl.full then
    match ConLeche.whnf .verified false env d t with
    | .ok r => r
    | .error _ => t
  else headNorm fl t

def toSort (fl : Flags) (env : Env) (d : Nat) (t : ConLeche.Expr) : ConLeche.Expr := toPi fl env d t

def litTyX (fl : Flags) (env : Env) : Nat → Nat → ConLeche.Expr → Except String ConLeche.Expr
  | 0, _, _ => .error "fuel"
  | fuel+1, d, e => match e with
    | .sort u => pure (.sort (.succ u))
    | .fvar i ty => if i < d then pure ty else .error "fvar scope"
    | .const n us => do
      let some ci := env.find? n | .error s!"unknown constant {n}"
      if us.length = ci.toConstantVal.levelParams.length then
        pure (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us)
      else .error s!"level arity {n}"
    | .app f a => do
      let tf ← litTyX fl env fuel d f
      let .forallE dom body := toPi fl env d tf
        | .error s!"APP-FN-NOT-PI: fn {short (showE f)}\n   has type {short (showE tf)}"
      let ta ← litTyX fl env fuel d a
      if conv fl env d ta dom then pure (body.instantiate1 a)
      else .error s!"APP-ARG-MISMATCH in {short (showE (.app f a))}\n   arg {short (showE a)}\n   arg type {short (showE ta)}\n   expected {short (showE dom)}"
    | .forallE dom body => do
      let td ← litTyX fl env fuel d dom
      let .sort u := toSort fl env d td | .error s!"PI-DOM-NOT-SORT: {short (showE dom)} : {short (showE td)}"
      let tb ← litTyX fl env fuel (d+1) (body.instantiate1 (.fvar d dom))
      let .sort v := toSort fl env (d+1) tb | .error s!"PI-BODY-NOT-SORT: {short (showE tb)}"
      pure (.sort (.imax u v))
    | .lam dom body => do
      let td ← litTyX fl env fuel d dom
      let .sort _ := toSort fl env d td | .error s!"LAM-DOM-NOT-SORT: {short (showE dom)} : {short (showE td)}"
      let ty ← litTyX fl env fuel (d+1) (body.instantiate1 (.fvar d dom))
      pure (.forallE dom (ty.abstract1 d))
    | .letE t v b =>
      if fl.zeta || fl.full then do
        let _ ← litTyX fl env fuel d t
        let tv ← litTyX fl env fuel d v
        unless conv fl env d tv t do .error s!"LET-VALUE-MISMATCH {short (showE v)}"
        litTyX fl env fuel d (b.instantiate1 v)
      else .error s!"LET node: {short (showE e) 200}"
    | .proj .. => .error "PROJ node"
    | .lit (.natVal _) =>
      if fl.certified && natLitStored env then pure (.const natName []) else .error "LIT node"
    | .lit (.strVal _) =>
      if fl.certified && strLitStored env then pure (.const stringName []) else .error "LIT node"
    | .bvar _ => .error "loose bvar"

end Scratch

open ConLeche in
def Scratch.diagnose (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  IO.println s!"===== {root}"
  let (env, d) ← Scratch.prepare lenv root
  let .indDecl block nP := d | return
  match ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] env d with
  | .ok _ => IO.println "CON-LECHE: ACCEPT"
  | .error e => IO.println s!"CON-LECHE: REJECT {repr e}"
  let .ok p := readBlock nP block | IO.println "readBlock failed"
  let envB := env.pushDelta (blockConstants p) []
  let modes : List (String × Scratch.Flags) :=
    [("literal", {}), ("lvl", {lvl := true}), ("wrap", {wrap := true}), ("beta", {beta := true}), ("zeta", {zeta := true}),
     ("wrap+beta", {wrap := true, beta := true}), ("lvl+wrap+beta+zeta", {lvl := true, wrap := true, beta := true, zeta := true}), ("full-defeq", {full := true})]
  for (mn, fl) in modes do
    let mut ok := 0
    let mut tot := 0
    let mut first : Option String := none
    for ci in block do
      if let .recInfo cv _ _ _ rules := ci then
        let items := (s!"{cv.name} type", cv.type, true) ::
          rules.zipIdx.map fun (r, i) => (s!"{cv.name} rule {i}", r.rhs, false)
        for (lbl, e, isTy) in items do
          tot := tot + 1
          match Scratch.litTyX fl envB 4096 0 e with
          | .ok t =>
            let isSort := match Scratch.toSort fl envB 0 t with | .sort _ => true | _ => false
            if !isTy || isSort then ok := ok + 1
            else if first.isNone then first := some s!"{lbl}: type not a sort"
          | .error err => if first.isNone then first := some s!"{lbl}: {err}"
    IO.println s!"[{mn}] {ok}/{tot} typed"
    if let some f := first then IO.println s!"   first failure: {f}"

namespace Scratch
open ConLeche
partial def firstDiff (a b : ConLeche.Expr) : Option (ConLeche.Expr × ConLeche.Expr) :=
  if a == b then none else
  match a, b with
  | .app f x, .app g y => (firstDiff f g).orElse fun _ => firstDiff x y
  | .lam t c, .lam s e => (firstDiff t s).orElse fun _ => firstDiff c e
  | .forallE t c, .forallE s e => (firstDiff t s).orElse fun _ => firstDiff c e
  | .letE t v c, .letE s w e => ((firstDiff t s).orElse fun _ => firstDiff v w).orElse fun _ => firstDiff c e
  | _, _ => some (a, b)

def genCompare (env : Env) (block : List ConstantInfo) (nP : Nat) : IO Unit := do
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | IO.println "readBlock failed"
  let .ok ms := reduceMembers ops env p0.nP p0.members | IO.println "reduce failed"
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0)
    | IO.println "pass failed"
  let p := q.p
  let env₂ := consBlockCtors p.nP p.ctorGroups q.env₁
  match checkBlockRec ops env₂ p (blockNestedBit p q.kinds) q.params q.tbl.toList q.rd q.cls block with
  | .error e => IO.println s!"checkBlockRec: REJECT {repr e}"
  | .ok out =>
    for ((cv, _, rhss), rc) in out.zip p.recs do
      match firstDiff rc.cvR.type cv.type with
      | none => IO.println s!"gen type {rc.cvR.name}: syntactically equal to stored"
      | some (s, g) => IO.println s!"gen type {rc.cvR.name}: DIFFERS\n   stored    {short (showE s) 400}\n   generated {short (showE g) 400}"
      for (r, (g, i)) in rc.rules.zip rhss.zipIdx do
        match firstDiff r.rhs g with
        | none => pure ()
        | some (s, g) => IO.println s!"   rule {i}: DIFFERS stored {short (showE s) 300}\n      generated {short (showE g) 300}"
end Scratch

open ConLeche in
def Scratch.genDiag (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  IO.println s!"===== {root}"
  let (env, d) ← Scratch.prepare lenv root
  let .indDecl block nP := d | return
  Scratch.genCompare env block nP


namespace PubCopy
open ConLeche
/-- The block's canonical parameter variables, as `blockNestCtx` opens them:
the first former's leading binders at depth zero. -/
def pubParams (p : BlockShape) : Option (List Expr) := do
  let cv ← p.formers.head?
  let (fvs, _) ← openPisAtFvars p.nP cv.type 0
  pure fvs

/-- An outside former's type at a class's levels, literally (the
`familyTelescope` of a former that is not headed by a definition). -/
def pubOutsideFormer (fe : FEnv) (I : Name) (us : List Level) : Option (ConstantVal × Expr) :=
  match fe.find? I with
  | some (.indInfo cv _) =>
    if formerDefHeaded cv then none else some (cv, cv.type.instantiateLevelParams cv.levelParams us)
  | _ => none

/-- An outside class's index count, read off its literal former at its parameters. -/
def pubOutsideIdx (fe : FEnv) (I : Name) (us : List Level) (ds : List Expr) : Option Nat := do
  let (_, ty) ← pubOutsideFormer fe I us
  let inst ← instPisWith ds ty
  match inst.piBinders with
  | (ibs, .sort _) => pure ibs.length
  | _ => none

/-- **A class key, resolved without checker operations** (the pure part of
`targetMajorOf`): a member at the block's levels and parameters, or a stored
outside inductive at parameters over the block's parameters that mention a member. -/
def pubMajor (fe : FEnv) (p : BlockShape) (pfvs : List Expr) (key : ClassKey) :
    Option TargetMajor :=
  match p.memberNames.findIdx? (· == key.ind) with
  | some t => do
    let ms ← p.members[t]?
    if key.lvls == p.lps.map .param && key.ds.take p.nP == pfvs.take p.nP then
      pure { ind := key.ind, lvls := key.lvls, ds := pfvs.take p.nP, nPc := p.nP,
             nIdx := ms.nIdx, ctors := ms.ctors, member := some t, pfvs := pfvs }
    else none
  | none => do
    if key.ind == quotName then none else
    let (nPc, ctors) ← targetCtorsOf fe key.ind
    let ds := key.ds.take nPc
    if ds.length == nPc && ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) &&
        ds.any (fun x => x.nestOcc p.memberNames 0 0) then
      let nIdx ← pubOutsideIdx fe key.ind key.lvls ds
      pure { ind := key.ind, lvls := key.lvls, ds := ds, nPc := nPc, nIdx := nIdx,
             ctors := ctors, member := none, pfvs := pfvs }
    else none

/-- A class's former type (`classFormerTy`), literally. -/
def pubFormerTy (fe : FEnv) (p : BlockShape) (M : TargetMajor) : Option Expr :=
  match M.member with
  | some t => some (p.formers.getD t default).type
  | none => (pubOutsideFormer fe M.ind M.lvls).map (·.2)

/-- **A class's constructor, as the generator reads it**, with the class's
own literal specialization as both the declared and the walked telescope.
The field kinds are `classFieldsOf` on the opened specialization, with the
inductive hypotheses of the constructor's unique minor premise. -/
def pubCtor (p : BlockShape) (rd : ClassRead) (M : TargetMajor) (c : Nat)
    (ctor : ConstantVal × Nat) : Option ClassCtor := do
  let tyD ← instPisWith M.ds (targetCtorAt M ctor.1)
  let (_, ihs) ← (classMinorSlot (m := Except CheckError) rd c ctor.1.name).toOption
  let (fvs, _) ← openPisAtFvars ctor.2 tyD (p.nP + p.k)
  let kinds ← (classFieldsOf (m := Except CheckError) p ctor.1.name ihs 0 fvs).toOption
  pure ⟨ctor.1, ctor.2, kinds, tyD, tyD⟩

/-- The classes, resolved (`classKeyOf`, then `pubMajor`). -/
def pubMajors (fe : FEnv) (p : BlockShape) (params : List Expr) (rd : ClassRead) :
    Option (List TargetMajor) :=
  rd.classes.mapM fun k => do
    let key ← (classKeyOf (m := Except CheckError) p.nP params k).toOption
    pubMajor fe p params key

/-- Every class's constructors (`pubCtor`), in class order. -/
def pubCtors (p : BlockShape) (rd : ClassRead) (Ms : List TargetMajor) :
    Option (List (List ClassCtor)) :=
  (List.range Ms.length).mapM fun c =>
    (Ms.getD c default).ctors.mapM (pubCtor p rd (Ms.getD c default) c)

/-- **The public generator input.** A function of the parsed public block, its
canonical parameters, the stored environment and the class reading. -/
def pubGen (fe : FEnv) (p : BlockShape) (params : List Expr) (rd : ClassRead) :
    Option ClassGen := do
  let Ms ← pubMajors fe p params rd
  let ctors ← pubCtors p rd Ms
  let formerTys ← Ms.mapM (pubFormerTy fe p)
  let g0 : ClassGen := ⟨p.nP, params, Ms, formerTys, rd.slots, ctors,
    structElimLevel p.elim p.large, []⟩
  let pre ← g0.prefixBinders
  pure { g0 with pre := pre }

def pubRecOf (p : BlockShape) (rd : ClassRead) : Nat → Option Name :=
  classRecOf rd.recCls (p.recs.map (·.cvR))
end PubCopy

open ConLeche in
def Scratch.pubDiag (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  IO.println s!"===== {root}"
  let (env, d) ← Scratch.prepare lenv root
  let .indDecl block nP := d | return
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | IO.println "readBlock failed"
  let .ok ms := reduceMembers ops env p0.nP p0.members | IO.println "reduce failed"
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0) | IO.println "pass failed"
  let p := q.p
  let env₂ := consBlockCtors p.nP p.ctorGroups q.env₁
  let fe := mkFEnv env₂
  let some rd := classRead p.nP (classNPcOf p fe) p.recs | IO.println "classRead none"
  let some g := PubCopy.pubGen fe p q.params rd | IO.println "pubGen none"
  for (rc, c) in p.recs.zip rd.recCls do
    match classGenRecTy g c with
    | none => IO.println s!"pubGen type {rc.cvR.name}: none"
    | some gt => match Scratch.firstDiff rc.cvR.type gt with
      | none => IO.println s!"pubGen type {rc.cvR.name}: equal"
      | some (s, t) => IO.println s!"pubGen type {rc.cvR.name}: DIFFERS\n   stored    {Scratch.short (Scratch.showE s) 300}\n   pubGen    {Scratch.short (Scratch.showE t) 300}"
  -- walked datum vs literal specialization, per (class, ctor)
  match classesNfs ops env₂ p (p.formers.map (·.type)) q.tbl.toList q.cls with
  | .error e => IO.println s!"classesNfs error {repr e}"
  | .ok Ms =>
    for c in List.range Ms.length do
      for ctor in (Ms.getD c default).ctors do
        let E := (Ms.getD c default).nfs.filter (·.ctor == ctor.1.name)
        let x := (g.ctors.getD c []).find? (·.cv.name == ctor.1.name)
        match E.head?, x with
        | some e0, some x =>
          match Scratch.firstDiff x.tyN e0.ty with
          | none => pure ()
          | some (a, b) => IO.println s!"class {c} ctor {ctor.1.name}: literal tyD vs walked datum differ ({E.length} rows)\n   literal {Scratch.short (Scratch.showE a) 300}\n   walked  {Scratch.short (Scratch.showE b) 300}"
        | _, _ => IO.println s!"class {c} ctor {ctor.1.name}: missing"


open ConLeche in
def Scratch.rowDiag (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  IO.println s!"===== rows {root}"
  let (env, d) ← Scratch.prepare lenv root
  let .indDecl block nP := d | return
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | IO.println "readBlock failed"
  let .ok ms := reduceMembers ops env p0.nP p0.members | IO.println "reduce failed"
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0) | IO.println "pass failed"
  let p := q.p
  let env₂ := consBlockCtors p.nP p.ctorGroups q.env₁
  let formerTys := p.formers.map (·.type)
  for (M, c) in q.cls.zipIdx do
    IO.println s!"class {c}: {M.ind} lvls={M.lvls.map Scratch.showLevel} ds={M.ds.map Scratch.showE}"
  for e in q.tbl.toList do
    let hits := q.cls.zipIdx.filterMap fun (M, c) =>
      if M.ctors.any (·.1.name == e.ctor) then
        let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length)
        let lit := Level.isEquivList M.lvls e.lvls == some true && M.ds.length == e.ds.length &&
          (M.ds.zip e.ds).all fun (a, b) => absM (targetCanonParams M.pfvs a) == absM (targetCanonParams M.pfvs b)
        let conleche := match targetClassMatch ops env₂ p formerTys M.pfvs M.lvls M.ds e.lvls e.ds with
          | .ok b => b | .error _ => false
        some s!"c{c}:lit={lit},cl={conleche}"
      else none
    IO.println s!"row {e.ctor} ds={e.ds.map (fun x => Scratch.short (Scratch.showE x) 80)}  {hits}"


namespace Fx
set_option genSizeOf false

inductive Rose (α : Type u) where
  | leaf (value : α)
  | node (children : List (Rose α))

inductive ArrayRose where
  | node (children : Array ArrayRose)

inductive Layers where
  | node (children : List (List Layers))

inductive Repeated where
  | node (left right : List Repeated)

inductive NestedVector (α : Type u) : Nat → Type u where
  | nil : NestedVector α Nat.zero
  | cons (a : α) (n : Nat) (rest : NestedVector α n) : NestedVector α (Nat.succ n)

inductive RankedRose where
  | node (n : Nat) (children : NestedVector RankedRose n)

mutual
  inductive LeftContainer (α : Type u) where
    | node (next : RightContainer α)
  inductive RightContainer (α : Type u) where
    | leaf (value : α)
    | node (next : LeftContainer α)
end

mutual
  inductive LeftNested where
    | node (children : LeftContainer RightNested)
  inductive RightNested where
    | node (children : List LeftNested)
end

inductive ReflexiveRose where
  | node (children : Nat → List ReflexiveRose)

inductive PropContainer (p : Prop) : Prop where
  | intro (proof : p)

inductive NestedProp : Prop where
  | intro (proof : PropContainer NestedProp)

inductive TwoParameters (A : Type u) (B : Type v) : Type (max u v) where
  | node (children : Prod (TwoParameters A B) A) (value : B)

axiom Element : Type

inductive NestedAxiom where
  | node (children : Prod Element NestedAxiom)

-- Specializing `LevelBox` makes the kernel's `instantiate_lparams` simplify `max` and `imax`
-- (`docs/rules.md` section 3.10): numerals, equal levels, zero arguments, absorption on both
-- sides, equal bases with different offsets, and `imax` with a nonzero or zero right argument.
inductive LevelBox (α : Sort u) (β : Sort v) : Sort (max (max 1 (max u v)) (imax u v)) where
  | mk (a : α) (b : β)

inductive LevelZero : Type where
  | node (c : LevelBox True LevelZero)

inductive LevelSame : Type w where
  | node (c : LevelBox LevelSame LevelSame)

inductive LevelUnit : Type where
  | node (c : LevelBox LevelUnit True)

inductive LevelAbsorb (γ : Sort w) : Sort (max 1 w) where
  | node (c : LevelBox γ (LevelAbsorb γ))

inductive LevelOffset : Type (w + 1) where
  | node (c : LevelBox PUnit.{w + 1} LevelOffset)

inductive LevelZeroMax : Type w where
  | node (c : LevelBox True LevelZeroMax)

inductive LevelZeroRight : Type w where
  | node (c : LevelBox LevelZeroRight True)


structure Wrap (F : Type → Type) where
  val : F Nat


-- Application sites that are not nested occurrences: `Wrap (Prod Nat)` and `List Nat` have
-- block-free parameters, `Prod Nat` lacks a parameter, and `F Nat` has a variable head. The
-- `Subtype` predicate is a lambda inside a constructor field.
inductive SiteRose (F : Type → Type) where
  | node (w : Wrap (Prod Nat)) (x : F Nat) (tags : List Nat) (children : List (SiteRose F))
    (p : Subtype (fun n : Nat => n = n))

-- A `let` around a nested occurrence, kept in the recursor's minor premise.
inductive LetRose where
  | node (children : let T := List LetRose; T)

-- A container whose constructor has a lambda and a `let` that its universe instantiation
-- walks when it is specialized.
inductive SpecialBox (α : Type u) where
  | mk (val : α) (p : Subtype (fun _ : Nat => PUnit.{u+1} = PUnit.{u+1})) (q : let T := α; T)

inductive SpecialRose where
  | node (c : SpecialBox SpecialRose)

end Fx



open ConLeche in
def Scratch.summary (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, d) ← Scratch.prepare lenv root
  let .indDecl block nP := d | return
  let verdict := match ConLeche.checkDecl .verified (ConLeche.pureOps .verified) [] env d with
    | .ok _ => "ACCEPT" | .error e => s!"REJECT {(repr e).pretty.take 150}"
  IO.println s!"## {root}: con-leche {verdict}"
  (← IO.getStdout).flush
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | IO.println "readBlock failed"
  let .ok ms := reduceMembers ops env p0.nP p0.members | IO.println "reduce failed"
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0) | IO.println "pass failed"
  let p := q.p
  let envB := env.pushDelta (blockConstants p0) []
  let envF := env.pushDelta (blockConstants p0 |>.filter fun ci => match ci with | .indInfo .. => true | _ => false) []
  let items : List (String × Env × Nat × Expr × Bool) :=
    block.flatMap (fun ci => match ci with
      | .recInfo cv _ _ _ rules => (s!"{cv.name} type", envB, 0, cv.type, true) :: rules.zipIdx.map fun (r, i) => (s!"{cv.name} rule {i}", envB, 0, r.rhs, false)
      | .ctorInfo cv _ _ _ => [(s!"{cv.name} ctor type", envF, 0, cv.type, true)]
      | _ => []) ++
    (q.cls.filter (·.member.isNone)).map fun M => (s!"key {M.ind}", envF, p0.nP, Expr.mkAppN (.const M.ind M.lvls) M.ds, false)
  let modes : List (String × Scratch.Flags) :=
    [("literal", {}), ("proved-level", {skel := true}), ("lvl", {lvl := true}), ("wrap+beta", {wrap := true, beta := true}), ("zeta", {zeta := true}),
     ("all4", {lvl := true, wrap := true, beta := true, zeta := true})]
  let mut line := "  typing:"
  let mut firsts : List String := []
  for (mn, fl) in modes do
    let mut ok := 0
    let mut first := ""
    for (lbl, en, dd, e, _) in items do
      match Scratch.litTyX fl en 4096 dd e with
      | .ok _ => ok := ok + 1
      | .error err => if first == "" then first := s!"{lbl}: {err.take 220}"
    line := line ++ s!" {mn} {ok}/{items.length};"
    if mn == "literal" && first != "" then firsts := firsts ++ [s!"   literal first: {first}"]
    if mn == "proved-level" && first != "" then firsts := firsts ++ [s!"   proved-level first: {first}"]
    if mn == "all4" && first != "" then firsts := firsts ++ [s!"   all4 first: {first}"]
  IO.println line
  for f in firsts do IO.println f
  -- generator and walked data
  let env₂ := consBlockCtors p.nP p.ctorGroups q.env₁
  let fe := mkFEnv env₂
  match classRead p.nP (classNPcOf p fe) p.recs with
  | none => IO.println "  classRead none"
  | some rd =>
    match PubCopy.pubGen fe p q.params rd with
    | none => IO.println "  pubGen none"
    | some g =>
      let eqs := (p.recs.zip rd.recCls).map fun (rc, c) => classGenRecTy g c == some rc.cvR.type
      let mut diffs : List String := []
      match classesNfs ops env₂ p (p.formers.map (·.type)) q.tbl.toList q.cls with
      | .error _ => diffs := ["classesNfs error"]
      | .ok Ms =>
        for c in List.range Ms.length do
          for ctor in (Ms.getD c default).ctors do
            let E := (Ms.getD c default).nfs.filter (·.ctor == ctor.1.name)
            let x := (g.ctors.getD c []).find? (·.cv.name == ctor.1.name)
            match E.head?, x with
            | some e0, some x =>
              if x.tyN.eraseFVarTys != e0.ty.eraseFVarTys then
                match Scratch.firstDiff x.tyN.eraseFVarTys e0.ty.eraseFVarTys with
                | some (a, b) => diffs := diffs ++ [s!"{ctor.1.name}: literal {Scratch.short (Scratch.showE a) 120} / walked {Scratch.short (Scratch.showE b) 120}"]
                | none => pure ()
            | _, _ => pure ()
      IO.println s!"  pubGen types equal: {(eqs.filter id).length}/{eqs.length}; literal-vs-walked datum diffs: {diffs.length}"
      for x in diffs.take 3 do IO.println s!"   {x}"
  -- cross-class rows
  let formerTys := p.formers.map (·.type)
  let mut litOk := 0
  let mut tot := 0
  let mut apartCl := 0
  let mut posDefeq := 0
  let mut rigid := 0
  for e in q.tbl.toList do
    for M in q.cls do
      if M.ctors.any (·.1.name == e.ctor) then
        tot := tot + 1
        let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length)
        let lit := Level.isEquivList M.lvls e.lvls == some true && M.ds.length == e.ds.length &&
          (M.ds.zip e.ds).all fun (a, b) => absM (targetCanonParams M.pfvs a) == absM (targetCanonParams M.pfvs b)
        let cl := match targetClassMatch ops env₂ p formerTys M.pfvs M.lvls M.ds e.lvls e.ds with
          | .ok b => b | .error _ => false
        if lit then litOk := litOk + 1
        else if cl then posDefeq := posDefeq + 1
        else
          apartCl := apartCl + 1
          -- rigid shape: some component pair is (fvar x, C .. x ..)/(C.., fvar) after abstraction, or distinct const heads
          let pairs := (M.ds.zip e.ds).map fun (a, b) => (absM (targetCanonParams M.pfvs a), absM (targetCanonParams M.pfvs b))
          if pairs.any (fun (a, b) => match a.getAppFn, b.getAppFn with
              | .fvar i _, .const _ _ => b.getAppArgs.length == 1 && (match b.getAppArgs.head? with | some (.fvar j _) => i == j | _ => false)
              | .const _ _, .fvar i _ => a.getAppArgs.length == 1 && (match a.getAppArgs.head? with | some (.fvar j _) => i == j | _ => false)
              | _, _ => false) then rigid := rigid + 1
  IO.println s!"  same-ctor (row,class) pairs: {tot}; literal match {litOk}; con-leche match needing defeq {posDefeq}; con-leche apart {apartCl} (of which unary fvar-vs-C(fvar) shape {rigid})"


open ConLeche VLean.FamilySoundness.NestedKeySelectionCertificate in
def Scratch.selectionSummary (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | throw (IO.userError "readBlock failed")
  let .ok ms := reduceMembers ops env p0.nP p0.members | throw (IO.userError "reduceMembers failed")
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0)
    | throw (IO.userError "checkBlockPass failed")
  let p := q.p
  let env₂ := consBlockCtors p.nP p.ctorGroups q.env₁
  let formerTys := p.formers.map (·.type)
  let certified := selectionCheck env₂ p formerTys 4096 128 q.tbl.toList q.cls
  let actual := (classesNfs ops env₂ p formerTys q.tbl.toList q.cls).toOption
  let rowsOf := fun (Ms : List TargetMajor) => Ms.map fun M =>
    M.nfs.map fun e => (e.ctor, e.lvls, e.ds, e.ty)
  IO.println s!"## {root}: selection certificate {certified.isSome}; agrees with actual {certified.isSome && certified.map rowsOf == actual.map rowsOf}"
  let mut pairs := 0
  let mut matched := 0
  let mut apart := 0
  let mut missing : List String := []
  for M in q.cls do
    for e in q.tbl.toList do
      if M.ctors.any (·.1.name == e.ctor) then
        pairs := pairs + 1
        if keyMatchLiteralB env₂ p formerTys M e.lvls e.ds then
          matched := matched + 1
        else if keyApartB env₂ p formerTys M 4096 128 e.lvls e.ds then
          apart := apart + 1
        else
          missing := missing ++ [s!"{e.ctor} / class {M.ind}: {M.ds.map Scratch.showE} versus {e.ds.map Scratch.showE}"]
  IO.println s!"  certified key pairs: {pairs}; match {matched}; apart {apart}; missing {missing.length}"
  for line in missing.take 4 do IO.println s!"   {line}"

open ConLeche VLean.FamilySoundness.NestedTermCertificate
  VLean.FamilySoundness.NestedWalkedGenerator in
def Scratch.termSummary (lenv : Lean.Environment) (root : Lean.Name) (extended : Bool := false) : IO Unit := do
  let produce := if extended then VLean.FamilySoundness.NestedExtendedComparison.termTypeExtended else termType
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | throw (IO.userError "readBlock failed")
  let .ok ms := reduceMembers ops env p0.nP p0.members | throw (IO.userError "reduceMembers failed")
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0)
    | throw (IO.userError "checkBlockPass failed")
  let p := q.p
  let envF := q.env₁
  let envC := consBlockCtors p.nP p.ctorGroups envF
  let .ok Ms := classesNfs ops envC p (p.formers.map (·.type)) q.tbl.toList q.cls
    | throw (IO.userError "classesNfs failed")
  let some data := walkedData Ms | throw (IO.userError "walked data missing")
  let some g := pubGenWithData (mkFEnv envC) p q.params q.rd data
    | throw (IO.userError "walked public generator missing")
  let cvGs := (p.recs.zip q.rd.recCls).map fun (rc, c) =>
    { rc.cvR with type := (classGenRecTy g c).getD rc.cvR.type }
  let envR := (classFeR p g.cls cvGs q.rd.recCls (mkFEnv envC)).env
  let items : List (String × Env × Nat × Expr × Bool) :=
    (p.formers.map fun cv => (s!"{cv.name} former", env, 0, cv.type, true)) ++
    (p.members.flatMap fun m => m.ctors.map fun (cv, _) => (s!"{cv.name} constructor", envF, 0, cv.type, true)) ++
    (p.recs.flatMap fun rc => (s!"{rc.cvR.name} recursor", envC, 0, rc.cvR.type, true) ::
      rc.rules.map fun rule => (s!"{rc.cvR.name} rule for {rule.ctor}", envR, 0, rule.rhs, false)) ++
    ((q.cls.filter (·.member.isNone)).map fun M =>
      (s!"{M.ind} key", envF, p.nP, Expr.mkAppN (.const M.ind M.lvls) M.ds, false))
  let mut typed := 0
  let mut missing : List String := []
  for (label, stage, depth, expression, isType) in items do
    match produce stage 4096 depth expression with
    | some inferred =>
      let good := !isType || (match inferred with | .sort _ => true | _ => false)
      if good then typed := typed + 1
      else missing := missing ++ [s!"{label}: inferred result is not a literal sort"]
    | none =>
      let trace := match Scratch.litTyX {certified := true, zeta := true, extended := extended} stage 4096 depth expression with
        | .error message => message
        | .ok _ => "certificate producer rejected; diagnostic trace found no typing mismatch"
      missing := missing ++ [s!"{label}: {trace}"]
  let mut genTypes := 0
  let mut genTyped := 0
  let mut genRules := 0
  let mut ruleTotal := 0
  for (rc, c) in p.recs.zip q.rd.recCls do
    if classGenRecTy g c == some rc.cvR.type then genTypes := genTypes + 1
    if (produce envC 4096 0 ((classGenRecTy g c).getD rc.cvR.type)).isSome then
      genTyped := genTyped + 1
    for (rule, j) in rc.rules.zipIdx do
      ruleTotal := ruleTotal + 1
      if let some x := (g.ctors.getD c [])[j]? then
        if x.cv.name == rule.ctor &&
            classGenRule g (classRecOf q.rd.recCls cvGs) (rc.cvR.levelParams.map .param) c x == some rule.rhs then
          genRules := genRules + 1
  IO.println s!"## {root}: finite term certificate {typed}/{items.length}"
  IO.println s!"  walked generator: types {genTypes}/{p.recs.length}; rules {genRules}/{ruleTotal}; generated types typed {genTyped}/{p.recs.length}"
  for line in missing.take 5 do IO.println s!"   {line}"

open ConLeche in
def Scratch.siteSummary (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | throw (IO.userError "readBlock failed")
  let .ok ms := reduceMembers ops env p0.nP p0.members | throw (IO.userError "reduceMembers failed")
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0)
    | throw (IO.userError "checkBlockPass failed")
  let ctx := q.p.nestCtx q.params q.env₁.find?
  let some holes := nestHoles ctx | throw (IO.userError "holes missing")
  let mut total := 0
  let mut accepted := 0
  let mut failures : List String := []
  for cs in q.p.memberCtors do
    for (cv, nF) in cs do
      let some crest := nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param))
        | throw (IO.userError "constructor crest missing")
      let some (fields, _) := openPisAtFvars nF crest (ctx.hiAt 0)
        | throw (IO.userError "constructor fields missing")
      for (field, i) in fields.zipIdx do
        total := total + 1
        if VLean.Core.Families.Nested.PublicCheck.literalSite ctx 4096 (ctx.hiAt 0 + i) field.fvarTypeD then
          accepted := accepted + 1
        else failures := failures ++ [s!"{cv.name} field {i}: {Scratch.showE field.fvarTypeD}"]
  IO.println s!"## {root}: literal root sites {accepted}/{total}"
  for failure in failures do IO.println s!"   {failure}"

structure Scratch.LeafStats where
  inferOk : Nat := 0
  inferTotal : Nat := 0
  normOk : Nat := 0
  normTotal : Nat := 0
  sortOk : Nat := 0
  sortTotal : Nat := 0
  missing : List String := []

abbrev Scratch.LeafM := StateT Scratch.LeafStats ConLeche.CheckM

open ConLeche VLean.FamilySoundness.NestedExtendedComparison
  VLean.FamilySoundness.NestedTermCertificate in
def Scratch.leafOps : CheckerOps Scratch.LeafM where
  inferType env d e := do
    let ty ← liftM ((pureOps .verified).inferType env d e)
    let good := VLean.FamilySoundness.NestedValueAliasComparison.termTypeExtendedV env 4096 d e == some ty
    modify fun st => { st with
      inferOk := st.inferOk + good.toNat
      inferTotal := st.inferTotal + 1
      missing := if good || st.missing.length ≥ 8 then st.missing
        else st.missing ++ [s!"infer depth {d}: {Scratch.short (Scratch.showE e) 500}"] }
    pure ty
  whnf env d e := do
    let nf ← liftM ((pureOps .verified).whnf env d e)
    let produced := (VLean.FamilySoundness.NestedTermCertificate.headNorm env 4096 e).orElse
      (fun _ => VLean.FamilySoundness.NestedDefinitionNormalization.headNormD env 4096 e)
      |>.orElse (fun _ => VLean.FamilySoundness.NestedDefinitionChain.chainNorm env 4096 e)
    let good := produced == some nf
    modify fun st => { st with
      normOk := st.normOk + good.toNat
      normTotal := st.normTotal + 1
      missing := if good || st.missing.length ≥ 8 then st.missing
        else st.missing ++ [s!"normal depth {d}: {Scratch.short (Scratch.showE e) 500} => {Scratch.short (Scratch.showE nf) 300}"] }
    pure nf
  ensureSort env d e := do
    let u ← liftM ((pureOps .verified).ensureSort env d e)
    let produced := (VLean.FamilySoundness.NestedTermCertificate.headNorm env 4096 e).orElse
      (fun _ => VLean.FamilySoundness.NestedDefinitionNormalization.headNormD env 4096 e)
      |>.orElse (fun _ => VLean.FamilySoundness.NestedDefinitionChain.chainNorm env 4096 e)
    let good := produced == some (.sort u)
    modify fun st => { st with
      sortOk := st.sortOk + good.toNat
      sortTotal := st.sortTotal + 1
      missing := if good || st.missing.length ≥ 8 then st.missing
        else st.missing ++ [s!"sort depth {d}: {Scratch.short (Scratch.showE e) 500}"] }
    pure u
  isDefEq env d a b := liftM ((pureOps .verified).isDefEq env d a b)

open ConLeche in
def Scratch.leafSummary (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  match (checkDecl .verified Scratch.leafOps [] env declaration).run {} with
  | .error error => throw (IO.userError s!"audited checker failed: {error}")
  | .ok (_, st) =>
    IO.println s!"## {root}: checker-leaf certificate infer {st.inferOk}/{st.inferTotal}; normal {st.normOk}/{st.normTotal}; sort {st.sortOk}/{st.sortTotal}"
    for line in st.missing do IO.println s!"   {line}"

open ConLeche VLean.FamilySoundness.NestedWalkedGenerator
  VLean.FamilySoundness.NestedRowCertificate in
def Scratch.rowSummary (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let ops := pureOps .verified
  let .ok p0 := readBlock nP block | throw (IO.userError "readBlock failed")
  let .ok ms := reduceMembers ops env p0.nP p0.members | throw (IO.userError "reduceMembers failed")
  let .ok q := checkBlockPass ops env { p0 with members := ms } (blockIsRec p0)
    | throw (IO.userError "checkBlockPass failed")
  let p := q.p
  let envC := consBlockCtors p.nP p.ctorGroups q.env₁
  let .ok Ms := classesNfs ops envC p (p.formers.map (·.type)) q.tbl.toList q.cls
    | throw (IO.userError "classesNfs failed")
  let some data := walkedData Ms | throw (IO.userError "walked data missing")
  let some g := pubGenWithData (mkFEnv envC) p q.params q.rd data
    | throw (IO.userError "walked public generator missing")
  let mut accepted := 0
  let mut total := 0
  let mut own := 0
  let mut ctors := 0
  let mut missing : List String := []
  for (xs, c) in g.ctors.zipIdx do
    let M := Ms.getD c default
    for x in xs do
      ctors := ctors + 1
      let es := M.nfs.filter (·.ctor == x.cv.name)
      if !es.isEmpty then own := own + 1
      for e in es do
        total := total + 1
        if rowCertB envC p (p.formers.map (·.type)) g q.rd c x x.tyN e then
          accepted := accepted + 1
        else
          let d := VLean.FamilySoundness.NestedRowCertificate.rowDiag envC p (p.formers.map (·.type)) g q.rd c x x.tyN e
          missing := missing ++ [s!"{x.cv.name} class {c}: ctor {d.1}, tele {d.2.1}, kinds {d.2.2.1}, leaf {d.2.2.2}"]
  IO.println s!"## {root}: row certificate {accepted}/{total}; constructors with own rows {own}/{ctors}"
  for line in missing.take 8 do IO.println s!"   {line}"

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
    | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET to an inventoried name"
  let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
    | throwError "target {rootText} was not imported"
  if (← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_PHASE") == some "selection" then
    Scratch.selectionSummary lenv root
  else if (← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_PHASE") == some "terms" then
    Scratch.termSummary lenv root
  else if (← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_PHASE") == some "extended" then
    Scratch.termSummary lenv root true
    Scratch.siteSummary lenv root
  else if (← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_PHASE") == some "sites" then
    Scratch.siteSummary lenv root
  else if (← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_PHASE") == some "leaves" then
    Scratch.leafSummary lenv root
  else if (← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_PHASE") == some "rows" then
    Scratch.rowSummary lenv root
  else Scratch.summary lenv root
