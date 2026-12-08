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
import ConLeche.Kernel.Inductives.BlockTail
import Proof.Families.NestedPublicInferCertificate
import Spec.TermAdmission.PointDeclarations
import Proof.Families.NestedPublicStreamCertificate
import Proof.Families.NestedPublicApartCertificate
import Proof.Families.NestedPublicRowCertificate
import Proof.Families.NestedPublicSourceCertificate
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

def fullPilot (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
  IO.eprintln s!"full pilot: preparing {root}"
  (← IO.getStderr).flush
  let (env, declaration) ← Scratch.prepare lenv root
  let .indDecl block nP := declaration | throw (IO.userError "not an inductive block")
  let names := env.consts.map (·.name) ++ block.map (·.toConstantVal.name)
  let mut slots : Std.HashMap String Nat := {}
  let mut n := 0
  for nm in names do
    unless slots.contains (toString nm) do
      slots := slots.insert (toString nm) n
      n := n + 1
  let slot (nm : ConLeche.Name) : Nat := match slots.get? (toString nm) with
    | some i => i
    | none => panic! s!"unresolved numeric slot for {nm}"
  let rn (nm : ConLeche.Name) : ConLeche.Name := .num .anonymous (slot nm)
  let mut undecodable : List String := []
  -- the numeric type of a prerequisite or block constant, decoded
  let numTy (cv : ConLeche.ConstantVal) : Option VLean.Expr :=
    decodeExpr (formals cv.levelParams.length) (renameCV rn cv).type
  let cvOf (nm : ConLeche.Name) : Option ConLeche.ConstantVal :=
    (env.find? nm).map (·.toConstantVal)
  let constantOf (nm : ConLeche.Name) : Option VLean.Core.Families.Constant := do
    let cv ← cvOf nm
    pure ⟨slot nm, nm, ← numTy cv⟩
  -- the public group of an inductive prerequisite, restored from the original (never auxiliary) members
  let groupOf (nm : ConLeche.Name) : Option SourceGroup := do
    let some (.inductInfo v) := lenv.find? (toLeanName nm) | none
    let members ← v.all.mapM fun T => do
      let some (.inductInfo w) := lenv.find? T | none
      let former ← constantOf (Scratch.tlName T)
      let ctors ← w.ctors.mapM fun c => constantOf (Scratch.tlName c)
      pure ({ former := former, numIndices := w.numIndices, ctors := ctors } : SourceMember)
    pure ⟨v.numParams, v.levelParams.length, members, v.isRec⟩
  let primitives : List ConLeche.Name :=
    [ConLeche.natAddName, ConLeche.natSubName, ConLeche.natMulName, ConLeche.natDivName, ConLeche.natModName,
     ConLeche.natGcdName, ConLeche.natPowName, ConLeche.natBeqName, ConLeche.natBleName, ConLeche.natLandName,
     ConLeche.natLorName, ConLeche.natXorName, ConLeche.natShiftLeftName, ConLeche.natShiftRightName]
  let mut entries : List SourceEntry := []
  let mut groups : List SourceGroup := []
  let mut facts : List VLean.FamilySoundness.NestedPublicSourceCertificate.Fact := []
  let mut kinds : Std.HashMap String Nat := {}
  let bump (k : String) (m : Std.HashMap String Nat) : Std.HashMap String Nat := m.insert k ((m.getD k 0) + 1)
  for ci in env.consts do
    let cv := ci.toConstantVal
    let i := slot cv.name
    let ar := cv.levelParams.length
    let tyD := numTy cv
    let some ty := tyD | undecodable := undecodable ++ [s!"type of {cv.name}"]; continue
    facts := facts ++ [VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.type i ar ty i]
    match ci with
    | .indInfo _ _ =>
      let some g := groupOf cv.name | undecodable := undecodable ++ [s!"group of {cv.name}"]; continue
      let some m := g.members.find? (·.former.index == i) | undecodable := undecodable ++ [s!"member {cv.name}"]; continue
      unless groups.contains g do groups := groups ++ [g]
      entries := entries ++ [SourceEntry.former g m]
      facts := facts ++ [VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.indData i g.numParams m.numIndices m.ctors.length g.recursive.toNat, VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.isInd i]
      kinds := bump "former" kinds
    | .ctorInfo _ _ nf induct =>
      let some g := groupOf induct | undecodable := undecodable ++ [s!"group of ctor {cv.name}"]; continue
      let some m := g.members.find? (·.former.index == slot induct) | undecodable := undecodable ++ [s!"member of {cv.name}"]; continue
      let some j := m.ctors.findIdx? (·.index == i) | undecodable := undecodable ++ [s!"index of {cv.name}"]; continue
      let some c := m.ctors[j]? | continue
      entries := entries ++ [SourceEntry.ctor g m c j nf]
      facts := facts ++ [VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.ctorOf i m.former.index j, VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.ctorData i g.numParams nf i]
      kinds := bump "ctor" kinds
    | .defnInfo _ value _ =>
      let some body := decodeExpr (formals ar) (renameValue rn cv value)
        | undecodable := undecodable ++ [s!"body of {cv.name}"]; continue
      if primitives.contains cv.name then
        entries := entries ++ [SourceEntry.typeOnly i ar ty]
        kinds := bump "typeOnly (nat-op definition)" kinds
      else
        facts := facts ++ [VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.kind i .definition, VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.natOp i 0, VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.elim i false, VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.value i body i]
        match value, ty with
        | .const C [], .sort s =>
          if ar == 0 then
            entries := entries ++ [SourceEntry.alias i (slot C) s]
            kinds := bump "alias" kinds
          else
            entries := entries ++ [SourceEntry.definition i ar ty body]
            kinds := bump "definition" kinds
        | _, _ =>
          entries := entries ++ [SourceEntry.definition i ar ty body]
          kinds := bump "definition" kinds
    | _ =>
      entries := entries ++ [SourceEntry.typeOnly i ar ty]
      kinds := bump "typeOnly" kinds
  -- the literal basis facts, from the protected names
  let tyOf (nm : ConLeche.Name) : Option VLean.Expr := (cvOf nm).bind numTy
  let mut basis : List VLean.FamilySoundness.NestedPublicSourceCertificate.Fact := []
  let mut basisMissing : List String := []
  for (nm, mk) in [(ConLeche.natName, fun (i : Nat) => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.natAddr i),
      (ConLeche.natZeroName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.natCtor i false), (ConLeche.natSuccName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.natCtor i true),
      (ConLeche.stringName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.strAddr i .stringType),
      (ConLeche.stringOfListName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.strAddr i .ofList),
      (ConLeche.listNilName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.strAddr i .listNil),
      (ConLeche.listConsName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.strAddr i .listCons),
      (ConLeche.charOfNatName, fun i => VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.strAddr i .charOfNat)] do
    match tyOf nm with
    | some t => basis := basis ++ [mk (slot nm), VLean.FamilySoundness.NestedPublicSourceCertificate.Fact.slotType (slot nm) t]
    | none => basisMissing := basisMissing ++ [toString nm]
  let allFacts := (facts ++ basis).map fun f => match f with
    | .type i a t _ => .type i a t 0
    | .value i b _ => .value i b 0
    | .ctorData i np nf _ => .ctorData i np nf 0
    | other => other
  IO.eprintln s!"  source input: entries {entries.length}; groups {groups.length}; facts {allFacts.length}"
  (← IO.getStderr).flush
  unless undecodable.isEmpty do throw (IO.userError s!"undecodable {undecodable.take 3}")
  let some src := sourceSnapshot allFacts groups entries
    | throw (IO.userError "source snapshot rejected")
  let some (.inductInfo v) := lenv.find? root | throw (IO.userError "root is not an inductive")
  let some p := rawBlock slot v.isRec block nP | throw (IO.userError "raw block decoding failed")
  let nslot := (slots.get? "Nat").bind fun i => if natEntryB allFacts i then some i else none
  let sslot := (slots.get? "String").bind fun i => if stringEntryB allFacts i then some i else none
  let G : GateCfg := ⟨nslot, sslot, 4096, 4096, 4096, 4096, 128, 2000, 100000, 4096, 4096⟩
  let roles : VLean.Core.Families.Roles := fun _ _ => none
  let syntaxBlocks : List PublicBlock := (do
    let _ ← env.find? (.str (.str .anonymous "Lean") "Syntax")
    let some (.inductInfo sv) := lenv.find? `Lean.Syntax | none
    if sv.numNested == 0 then none else do
      let some (.indDecl rs np) := Scratch.tlUnit lenv `Lean.Syntax | none
      rawBlock slot sv.isRec rs np).toList
  let authenticate (name : ConLeche.Name) : Bool := Id.run do
    let some (.defnInfo cv value _) := env.find? name | return false
    let some ty := decodeExpr (formals cv.levelParams.length) (renameCV rn cv).type | return false
    let some val := decodeExpr (formals cv.levelParams.length) (renameValue rn cv value) | return false
    let point : VLean.Core.Admission.Point := ⟨slot name, name, cv.levelParams.length, ty, .definition val⟩
    return VLean.Core.Admission.Reserved.pointMatchesWithAutoParam syntaxBlocks (fun _ => none) point
  let annotationNames : List (ConLeche.Name × Nat) :=
    [(.str .anonymous "outParam", 1), (.str .anonymous "semiOutParam", 1),
     (.str .anonymous "optParam", 2), (.str .anonymous "autoParam", 2)]
  let annotationSlots := annotationNames.filterMap fun (name, arity) =>
    (slots.get? (toString name)).bind fun i => if authenticate name then some (i, arity) else none
  let ann := fun i => annotationSlots.lookup i
  let unprotected := p.constants.all fun c => !VLean.Core.Admission.Reserved.protectedNames.contains c.name
  IO.eprintln s!"## {root}: constructed context; entries {entries.length}; facts {allFacts.length}; Nat {nslot}; String {sslot}; authenticated annotation slots {annotationSlots}; unprotected {unprotected}"
  (← IO.getStderr).flush
  let start ← IO.monoMsNow
  let fieldsOnly := (← IO.getEnv "VLEAN_NESTED_FULL_FIELDS_ONLY").isSome
  let complete := if fieldsOnly then none else factsCheck allFacts roles ann p src G
  let elapsed ← IO.monoMsNow
  if let some certified := complete then
    let w := certified.1
    IO.println s!"  full certificate produced true in {elapsed - start} ms; classes {w.classes.length}; data {(w.data.map List.length).sum}; types {w.gtys.length}; rules {(w.gens.map List.length).sum}; preceding-publication compatibility PENDING"
    (← IO.getStderr).flush
    unless unprotected do throw (IO.userError "nested constants include a protected name")
    -- The returned object carries all certificate fields. Re-evaluating the
    -- individual gates is useful for diagnostics, but is unnecessary on success.
    unless (← IO.getEnv "VLEAN_NESTED_FULL_DIAGNOSTICS").isSome do return ()
  let some built := relaxedBuild roles p src G | throw (IO.userError "full witness builder rejected")
  let w := built.1
  let elapsed ← IO.monoMsNow
  IO.eprintln s!"  witness built in {elapsed - start} ms; classes {w.classes.length}; data {(w.data.map List.length).sum}; types {w.gtys.length}; rules {(w.gens.map List.length).sum}"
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
  let mut results : List (String × Bool) := []
  for (name, check) in checks do
    let t0 ← IO.monoMsNow
    IO.eprintln s!"  checking {name}"
    (← IO.getStderr).flush
    let good := check ()
    let t1 ← IO.monoMsNow
    IO.eprintln s!"  {name}: {good} ({t1 - t0} ms)"
    (← IO.getStderr).flush
    results := results ++ [(name, good)]
  let failed := results.filter (fun c => !c.2)
  IO.println s!"  field gates {checks.length - failed.length}/{checks.length}; failed {failed.map (·.1)}"
  if fieldsOnly then
    unless failed.isEmpty do throw (IO.userError "field diagnostics rejected")
    IO.println "  field diagnostics complete; full certificate was not evaluated in this mode"
    return ()
  let actual := relaxedGateB roles ann p src w G (hasCtorData allFacts)
  let fresh := freshB allFacts p
  let validSlots := slotsValidB allFacts G
  let certified := complete.isSome
  IO.println s!"  actual relaxedGateB {actual}; fresh {fresh}; validated slots {validSlots}; full certificate produced {certified}; preceding-publication compatibility PENDING"
  unless actual && unprotected && fresh && validSlots && certified do
    throw (IO.userError "full constructed-context gate rejected")

end NumPilot

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
    | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
  let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
    | throwError "target {rootText} was not imported"
  NumPilot.fullPilot lenv root
