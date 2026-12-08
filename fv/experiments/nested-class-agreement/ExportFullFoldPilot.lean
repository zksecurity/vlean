/- Full raw validator over a constructed fact context. It decodes the target
block from metadata and calls factsCheck. Sources, optional literal
entries and fixed bundles are actual objects; this does not establish that the
constructed preceding context equals an admitted publication history. That final
compatibility check remains separate. No checker proposes the witness. -/
import Proof.Families.NestedRelaxedBuild
import Proof.Families.NestedRelaxedFactsCheck
import Spec.TermAdmission.ReservedPointMatches
import Lean
import Lake
import Mathlib.Tactic.Primality.Cert
import Mathlib.Tactic.Translate.Reorder
import ProofWidgets.Data.Html.Basic
import Aesop.Index.Basic
import Aesop.Frontend.RuleExpr
import Aesop.Script.UScriptToSScript
import ConLeche.Kernel.CheckDecl
import ConLeche.Frontend.ExportC
import ConLeche.Kernel.Inductives.BlockTail
import Proof.Families.NestedPublicInferCertificate
import Spec.TermAdmission.PointDeclarations
import Proof.Families.NestedPublicStreamCertificate
import Proof.Families.NestedPublicApartCertificate
import Proof.Families.NestedPublicRowCertificate
import Proof.Families.NestedPublicSourceCertificate
import Proof.Families.NestedPublicContextFold
import Proof.Families.NestedWalkedGenerator
import Proof.Families.NestedGeneratorRename
import Proof.Families.NestedPublicRowsRename

set_option stderrAsMessages false

#eval do
  IO.eprintln "full pilot: imports loaded"
  (← IO.getStderr).flush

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

open VLean.FamilySoundness.NestedPublicSourceCertificate VLean.FamilySoundness.NestedDecodeView in
def toLeanName : ConLeche.Name → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (toLeanName p) s
  | .num p n => .num (toLeanName p) n


/-! ## The folded history of an exported declaration list -/

section Fold
open VLean.Core VLean.Core.Admission VLean.Core.Families VLean.Core.Families.Nested
  VLean.Core.Families.Nested.PublicCheck VLean.FamilySoundness.NestedDecodeView
  VLean.FamilySoundness.NestedPublicSourceCertificate VLean.FamilySoundness.NestedPublicContextFold

structure FoldInput where
  hist : List Declaration
  groups : List SourceGroup
  entries : List SourceEntry
  facts : List VLean.FamilySoundness.NestedPublicSourceCertificate.Fact
  nested : List PublicBlock
  undecodable : List String
  authPoints : Nat × Nat
  authFamilies : Nat × Nat
  authAutoParam : Nat × Nat
  unhandled : List String
  canon : VLean.Core.Admission.Reserved.History

/-- Fold a declaration list, oldest first: the Spec publications (`foldFactsTab`, `sourceGroups`), the
source entries, and the authentication of every protected record. -/
def foldFromDecls (decls : List Declaration) (quotTypes : List (Nat × Nat × VLean.Expr))
    (undecodable : List String) : FoldInput := Id.run do
  let hist : List Declaration := decls.reverse   -- newest first, as `Admits` reads it
  let groups := sourceGroups hist
  let shared := foldFactsTab hist
  let facts := shared.2.1
  -- entries, from the declarations
  let primitives := binaryNames
  let mut entries : List SourceEntry := []
  for d in decls do
    match d with
    | .point p =>
      match p.value with
      | .definition body =>
        if primitives.contains p.name then entries := entries ++ [SourceEntry.typeOnly p.index p.universes p.type]
        else
          match p.type, body with
          | .sort s, .const C [] =>
            if p.universes == 0 then entries := entries ++ [SourceEntry.alias p.index C s]
            else entries := entries ++ [SourceEntry.definition p.index p.universes p.type body]
          | _, _ => entries := entries ++ [SourceEntry.definition p.index p.universes p.type body]
      | _ => entries := entries ++ [SourceEntry.typeOnly p.index p.universes p.type]
    | .quotient q =>
      match quotTypes.find? (·.1 == q.index) with
      | some (i, a, t) => entries := entries ++ [SourceEntry.typeOnly i a t]
      | none => pure ()
    | .family b | .nested ⟨b, _⟩ =>
      let g := SourceGroup.ofBlock b
      for m in b.members do
        let sm : SourceMember := ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩
        entries := entries ++ [SourceEntry.former g sm]
        for (c, j) in m.ctors.zipIdx do
          entries := entries ++ [SourceEntry.ctor g sm c.toConstant j c.numFields]
  -- the `authentic` premises of the protected names, evaluated finitely
  let mut protectedPoints := 0
  let mut protectedPointsOk := 0
  let mut protectedBlocks := 0
  let mut protectedBlocksOk := 0
  let mut unhandled : List String := []
  let mut autoParams := 0
  let mut autoParamsOk := 0
  let nestedBlocks := decls.filterMap fun d => match d with | .nested p => some p | _ => none
  let mut prior : List Declaration := []
  for (d, m) in decls.zip shared.2.2.reverse do
    match d with
    | .point p =>
      let viaHelper := Reserved.autoParamMatches (prior.filterMap fun d => match d with | .nested q => some q | _ => none) p
      if Reserved.protectedNames.contains p.name then
        protectedPoints := protectedPoints + 1
        if m || viaHelper then protectedPointsOk := protectedPointsOk + 1
        else unhandled := unhandled ++ [s!"point {p.name}"]
      if p.name == Reserved.autoParamName then
        autoParams := autoParams + 1
        if viaHelper then autoParamsOk := autoParamsOk + 1
    | .family b =>
      if b.entries.any (fun e => Reserved.protectedNames.contains e.constant.name) then
        protectedBlocks := protectedBlocks + 1
        if m then protectedBlocksOk := protectedBlocksOk + 1
        else unhandled := unhandled ++ [s!"family {b.members.map (·.former.name)}"]
    | _ => pure ()
    prior := d :: prior
  return { hist := hist, groups := groups, entries := entries, facts := facts, nested := nestedBlocks,
           undecodable := undecodable, authPoints := (protectedPointsOk, protectedPoints),
           authFamilies := (protectedBlocksOk, protectedBlocks), authAutoParam := (autoParamsOk, autoParams),
           unhandled := unhandled, canon := shared.1.hist }


end Fold

open VLean.FamilySoundness.NestedPublicSourceCertificate
open VLean.FamilySoundness.NestedDecodeView VLean.FamilySoundness.NestedRelaxedGate
open VLean.FamilySoundness.NestedRelaxedBuild VLean.FamilySoundness.NestedRelaxedValidator
open VLean.FamilySoundness.NestedRelaxedGeometry VLean.FamilySoundness.NestedRelaxedPure
open VLean.FamilySoundness.NestedPublicSourceFresh VLean.FamilySoundness.NestedRelaxedFactsCheck
open VLean.Core.Families.Nested

def rawConstant (slot : ConLeche.Name → Nat) (ps : List ConLeche.Name)
    (cv : ConLeche.ConstantVal) : Option VLean.Core.Families.Constant := do
  let ty := mapConst (fun n => .num .anonymous (slot n))
    (cv.type.instantiateLevelParams cv.levelParams (ps.map .param))
  pure ⟨slot cv.name, cv.name, ← decodeExpr ps ty⟩

def rawBlock (slot : ConLeche.Name → Nat) (recursive : Bool)
    (records : List ConLeche.ConstantInfo) (np : Nat) : Option PublicBlock := do
  let .ok sh := ConLeche.readBlock np records | none
  let ps := formals sh.lps.length
  let rs := if sh.large then motiveName :: ps else ps
  let rn (n : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot n)
  let body (cv : ConLeche.ConstantVal) (e : ConLeche.Expr) :=
    decodeExpr rs (mapConst rn (e.instantiateLevelParams cv.levelParams (rs.map .param)))
  let members ← sh.members.zipIdx.mapM fun (m, i) => do
    let rc ← sh.recs[i]?
    let former ← rawConstant slot ps m.declared
    let recursor ← rawConstant slot rs rc.cvR
    let ctors ← m.ctors.mapM fun c => do
      let cc ← rawConstant slot ps c.1
      let rl ← rc.rules.find? (fun r => r.ctor == c.1.name)
      let rhs ← body rc.cvR rl.rhs
      pure ({ index := cc.index, name := cc.name, type := cc.type,
              numFields := c.2, rhs := rhs } : VLean.Core.Families.Constructor)
    pure ({ former := former, numIndices := m.nIdx, ctors := ctors,
            recursor := recursor, isK := rc.isK } : VLean.Core.Families.Member)
  let auxiliary ← (sh.recs.drop sh.k).mapM fun rc => do
    let constant ← rawConstant slot rs rc.cvR
    let rules ← rc.rules.mapM fun rl => do
      let rhs ← body rc.cvR rl.rhs
      pure ({ ctor := slot rl.ctor, numFields := rl.nfields, rhs := rhs } : RuleRecord)
    pure ({ constant := constant, numIndices := rc.mI - rc.rP, rules := rules } : RecursorRecord)
  pure ⟨⟨sh.lps.length, np, members, recursive, sh.large⟩, auxiliary⟩

def sourceSnapshot (F : List Fact) (groups : List SourceGroup) (entries : List SourceEntry) :
    Option (Sources (Fact.context F) groups) :=
  if hf : functionalB F = true then
    if hs : sourcesB F groups entries = true then
      some (sourcesOf (holds_context (functionalB_sound hf)) hs)
    else none
  else none

#eval do
  IO.eprintln "full pilot: decoding and source helpers elaborated"
  (← IO.getStderr).flush


/-- `rawBlock`, naming the first step that fails. -/
def rawBlockWhy (slot : ConLeche.Name → Nat) (records : List ConLeche.ConstantInfo) (np : Nat) : String := Id.run do
  let .ok sh := ConLeche.readBlock np records | return "readBlock failed"
  let ps := formals sh.lps.length
  let rs := if sh.large then motiveName :: ps else ps
  let rn (n : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot n)
  let ok (o : Option VLean.Expr) : Bool := o.isSome
  for (m, i) in sh.members.zipIdx do
    let some rc := sh.recs[i]? | return s!"member {i}: no recursor shape"
    unless (rawConstant slot ps m.declared).isSome do return s!"member {i}: former type {m.declared.name}"
    unless (rawConstant slot rs rc.cvR).isSome do return s!"member {i}: recursor type {rc.cvR.name}"
    for c in m.ctors do
      unless (rawConstant slot ps c.1).isSome do return s!"ctor type {c.1.name}"
      let some rl := rc.rules.find? (fun r => r.ctor == c.1.name) | return s!"ctor {c.1.name}: no rule"
      unless ok (decodeExpr rs (mapConst rn (rl.rhs.instantiateLevelParams rc.cvR.levelParams (rs.map .param)))) do
        return s!"ctor {c.1.name}: rule rhs"
  for rc in sh.recs.drop sh.k do
    unless (rawConstant slot rs rc.cvR).isSome do return s!"aux recursor type {rc.cvR.name}"
    for rl in rc.rules do
      unless ok (decodeExpr rs (mapConst rn (rl.rhs.instantiateLevelParams rc.cvR.levelParams (rs.map .param)))) do
        return s!"aux rule {rl.ctor}"
  return "decodes"


/-- An export lists a block's recursors in name order (`T.rec_1` can precede `T.rec`). The public record
order is the members' recursors, then the auxiliaries by index. -/
def normalizeRecords (rs : List ConLeche.ConstantInfo) : List ConLeche.ConstantInfo :=
  let isRec (ci : ConLeche.ConstantInfo) : Bool := match ci with | .recInfo .. => true | _ => false
  let others := rs.filter fun ci => !isRec ci
  let recs := rs.filter isRec
  let formers := rs.filterMap fun ci => match ci with | .indInfo cv _ => some cv.name | _ => none
  let main := formers.filterMap fun f => recs.find? fun ci => ci.name == f.str "rec"
  let aux := recs.filter fun ci => !main.any (·.name == ci.name)
  let key (ci : ConLeche.ConstantInfo) : Nat := match ci.name with
    | .str _ s => ((s.drop 4).toString.toNat?).getD 0
    | _ => 0
  let sorted := aux.toArray.qsort (fun a b => key a < key b) |>.toList
  others ++ main ++ sorted

abbrev SDecl := VLean.Core.Admission.Declaration

structure ExportHistory where
  decls : List SDecl
  quotTypes : List (Nat × Nat × VLean.Expr)
  targets : List (Nat × String)
  undecodable : List String

/-- The exported declarations as a Spec declaration history, oldest first. A declaration that cannot be
decoded is recorded, never dropped silently. -/
def exportHistory (slot : ConLeche.Name → Nat) (ds : Array ConLeche.Declaration) : ExportHistory := Id.run do
  let rn (nm : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot nm)
  let numTy (cv : ConLeche.ConstantVal) : Option VLean.Expr :=
    decodeExpr (formals cv.levelParams.length) (renameCV rn cv).type
  let numBody (cv : ConLeche.ConstantVal) (v : ConLeche.Expr) : Option VLean.Expr :=
    decodeExpr (formals cv.levelParams.length) (renameValue rn cv v)
  let mut decls : List SDecl := []
  let mut quotTypes : List (Nat × Nat × VLean.Expr) := []
  let mut targets : List (Nat × String) := []
  let mut undec : List String := []
  for d in ds do
    match d with
    | .axiomDecl cv =>
      match numTy cv with
      | some ty => decls := decls ++ [.point ⟨slot cv.name, cv.name, cv.levelParams.length, ty, .axiomDecl⟩]
      | none => undec := undec ++ [s!"type of {cv.name}"]
    | .defnDecl cv v _ =>
      match numTy cv, numBody cv v with
      | some ty, some b => decls := decls ++ [.point ⟨slot cv.name, cv.name, cv.levelParams.length, ty, .definition b⟩]
      | _, _ => undec := undec ++ [s!"definition {cv.name}"]
    | .thmDecl cv v =>
      match numTy cv, numBody cv v with
      | some ty, some b => decls := decls ++ [.point ⟨slot cv.name, cv.name, cv.levelParams.length, ty, .theoremDecl b⟩]
      | _, _ => undec := undec ++ [s!"theorem {cv.name}"]
    | .opaqueDecl cv v =>
      match numTy cv, numBody cv v with
      | some ty, some b => decls := decls ++ [.point ⟨slot cv.name, cv.name, cv.levelParams.length, ty, .opaqueDecl b⟩]
      | _, _ => undec := undec ++ [s!"opaque {cv.name}"]
    | .quotDecl kind cv =>
      match numTy cv with
      | some ty =>
        match kind with
        | .sound => decls := decls ++ [.point ⟨slot cv.name, cv.name, cv.levelParams.length, ty, .axiomDecl⟩]
        | _ =>
          let part : VLean.Core.Admission.QuotientPackage.Part := match kind with
            | .type => .former | .ctor => .ctor | .lift => .lift | _ => .ind
          quotTypes := quotTypes ++ [(slot cv.name, cv.levelParams.length, ty)]
          decls := decls ++ [.quotient ⟨slot cv.name, part, slot ConLeche.eqName, slot ConLeche.quotName,
            slot ConLeche.quotMkName⟩]
      | none => undec := undec ++ [s!"quotient {cv.name}"]
    | .indDecl rs0 nP =>
      let rs := normalizeRecords rs0
      let recursive := match ConLeche.readBlock nP rs with
        | .ok sh => ConLeche.blockIsRec sh
        | .error _ => false
      match rawBlock slot recursive rs nP with
      | some pb =>
        if pb.auxiliary.isEmpty then decls := decls ++ [.family pb.original]
        else
          let nm := (pb.original.members.head?.map (fun m => toString m.former.name)).getD "?"
          targets := targets ++ [(decls.length, nm)]
          decls := decls ++ [.nested pb]
      | none => undec := undec ++ [s!"block {(rs.head?.map (·.name))}: {rawBlockWhy slot rs nP}"]
  return ⟨decls, quotTypes, targets, undec⟩


open VLean.FamilySoundness.NestedPublicWalkProducer VLean.FamilySoundness.NestedPublicRootProducer
  VLean.FamilySoundness.NestedRelaxedBuild VLean.FamilySoundness.NestedPublicRowCertificate in
/-- Which stage of `relaxedBuild` returns `none` (the same chain, naming the first failure). -/
def buildWhy {before : VLean.Core.Families.Context} {groups : List SourceGroup}
    (p : PublicBlock) (src : Sources before groups) (G : GateCfg) : String :=
  match (shape p .zero).members.head? with
  | none => "no member"
  | some m0 =>
  match m0.cvT.type.stripPis ((shape p .zero).nP + m0.nIdx) with
  | some (_, .sort sort) =>
    match ConLeche.openPisAtFvars (shape p sort).nP m0.cvT.type 0 with
    | some (params, _) =>
      match ConLeche.classRead (shape p sort).nP
          (ConLeche.classNPcOf (shape p sort) (ConLeche.mkFEnv src.environment)) (shape p sort).recs with
      | some read =>
        match pubMajors (ConLeche.mkFEnv src.environment) (shape p sort) params read with
        | some Ms =>
          match ConLeche.nestHoles ((shape p sort).nestCtx params src.environment.find?) with
          | some holes =>
            let C : Cfg := ⟨G.natSlot, G.strSlot, (formerBundle (fun _ _ => none) src p).stage,
              (formerBundle (fun _ _ => none) src p).view, (formerBundle (fun _ _ => none) src p).formals, G.nfuel, G.ifuel, G.wfuel,
              (shape p sort).nestCtx params src.environment.find?⟩
            match rootCertB C G.gas G.mfuel (nselOf (shape p sort) params holes) (shape p sort) params holes with
            | none => s!"root walk (rootCertB) rejects; classes {Ms.length}"
            | some r1 =>
              match ((ConLeche.classSeeds C.ctx holes Ms).mapM fun s => seedB C G.gas (seedFuelOf s) s) with
              | none => s!"seed walk rejects ({(ConLeche.classSeeds C.ctx holes Ms).length} seeds); root rows {r1.length}"
              | some r2 =>
                match dataOf (shape p sort) (ctorView src p) (r1 ++ r2.flatten) Ms with
                | none => "walked datum missing for a class constructor"
                | some data =>
                  match pubGenWithData (ConLeche.mkFEnv src.environment) (shape p sort) params read data with
                  | none => "public generator (pubGenWithData) rejects"
                  | some gen =>
                    match ConLeche.blockTables (shape p sort) (shape p sort).members with
                    | none => "block tables missing"
                    | some _ => "generated types or rules missing"
          | none => "nestHoles rejects"
        | none => "pubMajors rejects"
      | none => "classRead rejects"
    | none => "former does not open at the parameters"
  | _ => "first former is not a telescope to a sort"

/-- One nested declaration of an export against the history before it: the whole certificate, or the
failed gates. Returns whether it passed. -/
def exportTarget (slots : Std.HashMap String Nat) (h : ExportHistory) (ti : Nat) (name : String) :
    IO Bool := do
  let prior := h.decls.take ti
  let some (.nested p) := h.decls[ti]? | do
    IO.println s!"TARGET {name} RESULT FAIL not a nested declaration"; return false
  let fi := foldFromDecls prior h.quotTypes []
  let allFacts := fi.facts
  let groups := fi.groups
  let entries := fi.entries
  let some src := sourceSnapshot allFacts groups entries
    | do IO.println s!"TARGET {name} RESULT FAIL source snapshot rejected"; return false
  let nslot := (slots.get? "Nat").bind fun i => if natEntryB allFacts i then some i else none
  let sslot := (slots.get? "String").bind fun i => if stringEntryB allFacts i then some i else none
  let G : GateCfg := ⟨nslot, sslot, 4096, 4096, 4096, 4096, 128, 2000, 100000, 4096, 4096⟩
  let roles : VLean.Core.Families.Roles := fun _ _ => none
  let authenticate (nm : ConLeche.Name) : Bool :=
    prior.any fun d => match d with
      | .point pt => match pt.value with
        | .definition _ => pt.name == nm &&
            VLean.Core.Admission.Reserved.pointMatchesWithAutoParam fi.nested fi.canon pt
        | _ => false
      | _ => false
  let annotationNames : List (ConLeche.Name × Nat) :=
    [(.str .anonymous "outParam", 1), (.str .anonymous "semiOutParam", 1),
     (.str .anonymous "optParam", 2), (.str .anonymous "autoParam", 2)]
  let annotationSlots := annotationNames.filterMap fun (nm, arity) =>
    (slots.get? (toString nm)).bind fun i => if authenticate nm then some (i, arity) else none
  let ann := fun i => annotationSlots.lookup i
  let unprotected := p.constants.all fun c => !VLean.Core.Admission.Reserved.protectedNames.contains c.name
  let authOk := fi.unhandled.isEmpty
  let start ← IO.monoMsNow
  let complete := factsCheck allFacts roles ann p src G
  let elapsed ← IO.monoMsNow
  let preface := s!"TARGET {name}: prior declarations {prior.length}; entries {entries.length}; facts {allFacts.length}; Nat {nslot}; String {sslot}; annotation slots {annotationSlots}; protected points {fi.authPoints.1}/{fi.authPoints.2}, families {fi.authFamilies.1}/{fi.authFamilies.2}, failed authentication {fi.unhandled}; unprotected {unprotected}"
  IO.println preface
  if let some certified := complete then
    let w := certified.1
    let pass := unprotected && authOk
    IO.println s!"TARGET {name} RESULT {if pass then "PASS" else "FAIL"} full certificate produced in {elapsed - start} ms; classes {w.classes.length}; data {(w.data.map List.length).sum}; types {w.gtys.length}; rules {(w.gens.map List.length).sum}; prefix Admits and term typing PENDING"
    return pass
  let some built := relaxedBuild roles p src G
    | do IO.println s!"TARGET {name} RESULT FAIL witness builder rejected ({elapsed - start} ms): {buildWhy p src G}"
         return false
  let w := built.1
  let checks : List (String × (Unit → Bool)) :=
    [("structure", fun _ : Unit => structureB p), ("indexNodup", fun _ : Unit => indexNodupB p), ("names", fun _ : Unit => namesB p),
     ("originalNames", fun _ : Unit => originalNamesB p), ("auxNames", fun _ : Unit => auxNamesB p), ("bounds", fun _ : Unit => boundsB p),
     ("formerTelescopes", fun _ : Unit => formerTelescopesB p), ("recursiveFlag", fun _ : Unit => recursiveFlagB p),
     ("ctorHeads", fun _ : Unit => ctorHeadsB p), ("originalMajors", fun _ : Unit => originalMajorsB p),
     ("auxRules", fun _ : Unit => auxRulesB p groups (hasCtorData allFacts)), ("ruleKeys", fun _ : Unit => ruleKeysB p),
     ("formersTyped", fun _ : Unit => formersTypedB p src w G), ("formersSort", fun _ : Unit => formersSortB p w),
     ("parameters", fun _ : Unit => parametersB p w), ("opened", fun _ : Unit => openedB p w), ("indices", fun _ : Unit => indicesB roles p src w G),
     ("ctors", fun _ : Unit => ctorsB roles p src w G), ("classScopes", fun _ : Unit => classScopesB p w),
     ("classCount", fun _ : Unit => classCountB w), ("classes", fun _ : Unit => classesB roles p src w G),
     ("memberClasses", fun _ : Unit => memberClassesB p w), ("rootSites", fun _ : Unit => rootSitesB p src w G),
     ("root", fun _ : Unit => rootB roles p src w G), ("seeds", fun _ : Unit => seedsB roles p src w G),
     ("nestedClass", fun _ : Unit => nestedClassB p w), ("largeAllowed", fun _ : Unit => largeAllowedB p w),
     ("slots", fun _ : Unit => slotsB w), ("kinds", fun _ : Unit => kindsB w), ("minors", fun _ : Unit => minorsB w),
     ("records", fun _ : Unit => recordsB p w), ("generatedLengths", fun _ : Unit => generatedLengthsB p w),
     ("streamTyped", fun _ : Unit => streamTypedB roles p src w G), ("generatedTypes", fun _ : Unit => generatedTypesB roles p src w G),
     ("generatedRules", fun _ : Unit => generatedRulesB roles p src w G), ("recursorK", fun _ : Unit => recursorKB p w),
     ("ruleShapes", fun _ : Unit => ruleShapesB p w), ("majorsFire", fun _ : Unit => majorsFireB p w), ("ruleBinders", fun _ : Unit => ruleBindersB p w),
     ("streamTypes", fun _ : Unit => streamTypesB roles p src w G), ("streamRules", fun _ : Unit => streamRulesB roles p src w G),
     ("projections", fun _ : Unit => projectionsB p src w G), ("iota", fun _ : Unit => iotaB p src w G ann)]
  let failed := checks.filter fun c => !(c.2 ())
  IO.println s!"TARGET {name} RESULT FAIL full certificate rejected; failed field gates {failed.map (·.1)}"
  return false


/-- The repository control presentations, built from the prefix of the nested export. `natSurplus` is a
literal `Nat` original with a surplus auxiliary class (guard-level control: the auxiliary record is a
placeholder, so it tests the protected-name and unprotected-constant requirement, not satisfiability).
`direct`, `beta`, `zeta` and `delta` are a block `Raw` with `mk : F Raw → Raw`, `F Raw` being `List Raw`
written directly, behind a β-redex, behind a `let`, or behind a stored definition; the recursor records
are placeholders for the public generator. -/
def runControl (ctl : String) (ds : Array ConLeche.Declaration) (slots0 : Std.HashMap String Nat) : IO Unit := do
  let nm (s : String) : ConLeche.Name := .str .anonymous s
  let extra : List ConLeche.Name :=
    [nm "Raw", (nm "Raw").str "mk", (nm "Raw").str "rec", (nm "Raw").str "rec_1", nm "Container", (nm "Nat").str "rec_1"]
  let mut slots := slots0
  let mut n := slots.size
  for e in extra do
    unless slots.contains (toString e) do
      slots := slots.insert (toString e) n
      n := n + 1
  let slot (x : ConLeche.Name) : Nat := match slots.get? (toString x) with
    | some i => i
    | none => panic! s!"unresolved numeric slot for {x}"
  let one : ConLeche.Expr := .sort (.succ .zero)
  let ph : ConLeche.Expr := .sort .zero
  let listC : ConLeche.Expr := .const (nm "List") [.zero]
  let raw : ConLeche.Expr := .const (nm "Raw") []
  let u := nm "u"
  let named (d : ConLeche.Declaration) (s : String) : Bool := match d with
    | .indDecl rs _ => (rs.head?.map (·.name)) == some (nm s)
    | _ => false
  let prefixDs := ds.toList.filter fun d => named d "List" || named d "Nat"
  let auxRules : List ConLeche.RecRule :=
    [⟨nm "List" |>.str "nil", 0, .plain, ph⟩, ⟨nm "List" |>.str "cons", 2, .plain, ph⟩]
  let mkRec (name : ConLeche.Name) (rules : List ConLeche.RecRule) : ConLeche.ConstantInfo :=
    .recInfo ⟨name, [u], ph⟩ 5 5 false rules
  let (control, extraDecls) : (Option ConLeche.Declaration) × List ConLeche.Declaration :=
    if ctl == "natSurplus" then
      let natRecords := (ds.toList.find? (named · "Nat")).bind fun d => match d with
        | .indDecl rs _ => some rs | _ => none
      match natRecords with
      | some rs => (some (.indDecl (rs ++ [mkRec ((nm "Nat").str "rec_1") auxRules]) 0), [])
      | none => (none, [])
    else
      let field : ConLeche.Expr := match ctl with
        | "direct" => .app listC raw
        | "beta" => .app (.lam one (.app listC (.bvar 0))) raw
        | "zeta" => .letE one raw (.app listC (.bvar 0))
        | _ => .app (.const (nm "Container") []) raw
      let container : List ConLeche.Declaration :=
        if ctl == "delta" then
          [.defnDecl ⟨nm "Container", [], .forallE one one⟩ (.lam one (.app listC (.bvar 0))) (.regular 1)]
        else []
      let records : List ConLeche.ConstantInfo :=
        [.indInfo ⟨nm "Raw", [], one⟩ {},
         .ctorInfo ⟨(nm "Raw").str "mk", [], .forallE field raw⟩ 0 1 (nm "Raw"),
         mkRec ((nm "Raw").str "rec") [⟨(nm "Raw").str "mk", 1, .plain, ph⟩],
         mkRec ((nm "Raw").str "rec_1") auxRules]
      (some (.indDecl records 0), container)
  let some c := control | IO.println s!"CONTROL {ctl}: could not be built"; return
  let all := (prefixDs ++ extraDecls ++ [c]).toArray
  let slot' := slot
  let h := exportHistory slot' all
  IO.println s!"CONTROL {ctl}: prefix declarations {h.decls.length - 1}; undecodable {h.undecodable}; nested targets {h.targets.length}"
  for (ti, name) in h.targets.reverse.take 1 do
    let ok ← exportTarget slots h ti name
    IO.println s!"CONTROL {ctl} OUTCOME {if ok then "ACCEPTED" else "REJECTED"}"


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
  let ctor : Lean.Constructor := { name := Name.str name "mk", type := ctorTy }
  let ind : InductiveType := { name := name, type := ty, ctors := [ctor] }
  .inductDecl [] 1 [ind] false

/-- `inductive T | mk : C T → T`, raw. -/
def mkT (name C : Name) : Declaration :=
  let ctor : Lean.Constructor :=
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

def add (env : Lean.Environment) (d : Lean.Declaration) : Except Lean.Kernel.Exception Lean.Environment :=
  Lean.Environment.addDeclCore env 2000000 10000 d none

end KernelPilot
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


/-- The hidden-container controls: a container `C α` whose constructor field is `List α` written directly,
behind a β-redex, a `let` or a stored definition (the Lean kernel accepts `C` in every form), and the type
`T` with `mk : C T → T`. The kernel accepts `T` for the plain form and rejects it for the other three. The
block's recursor records are con-leche's own generated records (as in `KernelParityPilot`), so the full
factory reads a consistent presentation. -/
def hiddenControl (lenv0 : Lean.Environment) (label : String) : IO Unit := do
  let some lenv := (KernelPilot.add lenv0 KernelPilot.wrapDecl).toOption
    | throw (IO.userError "wrapper definition rejected")
  let cName := `KernelPilot.C
  let tName := `KernelPilot.T
  let tDecl := KernelPilot.mkT tName cName
  let some afterPlainC := (KernelPilot.add lenv (KernelPilot.mkC cName KernelPilot.fieldPlain)).toOption
    | throw (IO.userError "plain C rejected")
  let some afterPlainT := (KernelPilot.add afterPlainC tDecl).toOption
    | throw (IO.userError "plain T rejected")
  let some (.indDecl block np) := controlBlock afterPlainT tName | throw (IO.userError "control block")
  let field : Lean.Expr → Lean.Expr := match label with
    | "beta" => KernelPilot.fieldBeta
    | "zeta" => KernelPilot.fieldZeta
    | "delta" => KernelPilot.fieldDelta
    | _ => KernelPilot.fieldPlain
  let some afterC := (KernelPilot.add lenv (KernelPilot.mkC cName field)).toOption
    | throw (IO.userError s!"{label}: the kernel rejects the container itself")
  let kernelVerdict ← match KernelPilot.add afterC tDecl with
    | .ok _ => pure "ACCEPT"
    | .error _ => pure "REJECT"
  let order := Scratch.closure afterC [cName]
  let prefixDecls := (order.toList.filterMap fun k => Scratch.tlUnit afterC k)
  let mut env := ConLeche.Env.empty
  for d in prefixDecls do
    env := env.pushDelta (ConLeche.declConstants d) (ConLeche.declTables d)
  let ops := ConLeche.pureOps .verified
  let some honest := (match ConLeche.readBlock np block with
    | .error _ => none
    | .ok p0 =>
      match ConLeche.reduceMembers ops env p0.nP p0.members with
      | .error _ => none
      | .ok ms =>
        match ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0) with
        | .error _ => none
        | .ok q =>
          let p := q.p
          let envC := ConLeche.consBlockCtors p.nP p.ctorGroups q.env₁
          match ConLeche.checkBlockRec ops envC p (ConLeche.blockNestedBit p q.kinds) q.params q.tbl.toList q.rd q.cls block with
          | .error _ => none
          | .ok out =>
            let recs := (out.zipIdx).map fun ((cv, M, rhss), m) =>
              ConLeche.ConstantInfo.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
                (ConLeche.recKExpected p M) (ConLeche.generatedRules (p.rulePrefixAt m) M rhss)
            some (block.filter (fun ci => match ci with | .recInfo .. => false | _ => true) ++ recs))
    | do IO.println s!"CONTROL {label}: con-leche could not generate the block's records"; return
  -- the C block of this variant, with the block of T after it
  let ds : Array ConLeche.Declaration := (prefixDecls ++ [ConLeche.Declaration.indDecl honest np]).toArray
  let mut slots : Std.HashMap String Nat := {}
  let mut n := 0
  for d in ds do
    for ci in ConLeche.declConstants d do
      unless slots.contains (toString ci.name) do
        slots := slots.insert (toString ci.name) n
        n := n + 1
  let slot (nm : ConLeche.Name) : Nat := match slots.get? (toString nm) with
    | some i => i
    | none => panic! s!"unresolved numeric slot for {nm}"
  let h := exportHistory slot ds
  IO.println s!"CONTROL {label}: kernel on T {kernelVerdict}; prefix declarations {h.decls.length - 1}; undecodable {h.undecodable}; nested targets {h.targets.length}"
  for (ti, name) in h.targets.reverse.take 1 do
    let ok ← exportTarget slots h ti name
    IO.println s!"CONTROL {label} OUTCOME {if ok then "ACCEPTED" else "REJECTED"} (kernel {kernelVerdict})"


/-- The `NestedAxiom` shape with the outside class parameter `Element` an axiom (`axiomElem`) or an
inductive family with one constructor (`familyElem`): the kernel accepts both, and the kernel's own
records are used. This separates what rejects `NestedAxiom`. -/
def elementControl (lenv0 : Lean.Environment) (label : String) : IO Unit := do
  let eName := `KernelPilot.Element
  let tName := `KernelPilot.NA
  let eCtor : Lean.Constructor := { name := Lean.Name.str eName "mk", type := Lean.mkConst eName }
  let eInd : Lean.InductiveType := { name := eName, type := Lean.mkSort (.succ .zero), ctors := [eCtor] }
  let eAxiom : Lean.AxiomVal :=
    { name := eName, levelParams := [], type := Lean.mkSort (.succ .zero), isUnsafe := false }
  let eDecl : Lean.Declaration :=
    if label == "familyElem" then .inductDecl [] 0 [eInd] false else .axiomDecl eAxiom
  let prod := Lean.mkApp2 (Lean.mkConst `Prod [.zero, .zero]) (Lean.mkConst eName) (Lean.mkConst tName)
  let tCtor : Lean.Constructor :=
    { name := Lean.Name.str tName "node", type := .forallE `c prod (Lean.mkConst tName) .default }
  let tInd : Lean.InductiveType := { name := tName, type := Lean.mkSort (.succ .zero), ctors := [tCtor] }
  let tDecl : Lean.Declaration := .inductDecl [] 0 [tInd] false
  let some afterE := (KernelPilot.add lenv0 eDecl).toOption | throw (IO.userError "Element rejected")
  let kernelVerdict ← match KernelPilot.add afterE tDecl with
    | .ok _ => pure "ACCEPT"
    | .error _ => pure "REJECT"
  let some afterT := (KernelPilot.add afterE tDecl).toOption | throw (IO.userError "the kernel rejects NA")
  let some (.indDecl block np) := controlBlock afterT tName | throw (IO.userError "control block")
  let order := Scratch.closure afterE [eName, `Prod]
  let prefixDecls := (order.toList.filterMap fun k => Scratch.tlUnit afterE k)
  let ds : Array ConLeche.Declaration := (prefixDecls ++ [ConLeche.Declaration.indDecl block np]).toArray
  let mut slots : Std.HashMap String Nat := {}
  let mut n := 0
  for d in ds do
    for ci in ConLeche.declConstants d do
      unless slots.contains (toString ci.name) do
        slots := slots.insert (toString ci.name) n
        n := n + 1
  let slot (nm : ConLeche.Name) : Nat := match slots.get? (toString nm) with
    | some i => i
    | none => panic! s!"unresolved numeric slot for {nm}"
  let h := exportHistory slot ds
  IO.println s!"CONTROL {label}: kernel {kernelVerdict}; prefix declarations {h.decls.length - 1}; undecodable {h.undecodable}; nested targets {h.targets.length}"
  for (ti, name) in h.targets.reverse.take 1 do
    let ok ← exportTarget slots h ti name
    IO.println s!"CONTROL {label} OUTCOME {if ok then "ACCEPTED" else "REJECTED"} (kernel {kernelVerdict})"

def exportMain : IO Unit := do
  let some path ← IO.getEnv "VLEAN_EXPORT_PATH" | throw (IO.userError "set VLEAN_EXPORT_PATH")
  let from' := ((← IO.getEnv "VLEAN_EXPORT_FROM").bind String.toNat?).getD 0
  let count := ((← IO.getEnv "VLEAN_EXPORT_COUNT").bind String.toNat?).getD 1000
  let .ok parsed := ConLeche.Frontend.parseExportD (← IO.FS.readFile path)
    | throw (IO.userError s!"could not parse {path}")
  let mut slots : Std.HashMap String Nat := {}
  let mut n := 0
  for d in parsed.decls do
    for ci in ConLeche.declConstants d do
      unless slots.contains (toString ci.name) do
        slots := slots.insert (toString ci.name) n
        n := n + 1
  let slot (nm : ConLeche.Name) : Nat := match slots.get? (toString nm) with
    | some i => i
    | none => panic! s!"unresolved numeric slot for {nm}"
  if let some ctl ← IO.getEnv "VLEAN_CONTROL" then
    if ctl == "natSurplus" then runControl ctl parsed.decls slots
    return ()
  let h := exportHistory slot parsed.decls
  IO.println s!"FILE {path}: declarations {parsed.decls.size}; decoded {h.decls.length}; undecodable {h.undecodable}; nested targets {h.targets.length}"
  let mut passed := 0
  let mut total := 0
  for (ti, name) in (h.targets.drop from').take count do
    total := total + 1
    if ← exportTarget slots h ti name then passed := passed + 1
  IO.println s!"SUMMARY {path}: {passed}/{total} nested targets passed (targets {from'}..{from' + total})"

end NumPilot

#eval NumPilot.exportMain

open Lean Elab Command in
#eval show CommandElabM Unit from do
  match ← IO.getEnv "VLEAN_CONTROL" with
  | some ctl =>
    if ["plain", "beta", "zeta", "delta"].contains ctl then
      NumPilot.hiddenControl (← getEnv) ctl
    if ["axiomElem", "familyElem"].contains ctl then
      NumPilot.elementControl (← getEnv) ctl
  | none => pure ()
