/-
Numeric source validation pilot: the sources are SourceEntry values built from prerequisite metadata,
the facts of the preceding context are listed, and the finite validation (sourcesB, natEntryB, stringEntryB)
runs; the producers then run on the view `entries.map SourceEntry.record` extended by the block. Experiments only; no proof module imports this file.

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
import Proof.Families.NestedPublicRowCertificate
import Proof.Families.NestedPublicSourceCertificate
import Proof.Families.NestedWalkedGenerator
import Proof.Families.NestedGeneratorRename
import Proof.Families.NestedPublicRowsRename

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

open VLean.FamilySoundness.NestedPublicSourceCertificate VLean.FamilySoundness.NestedDecodeView
  VLean.Core.Families.Nested in
def sourcePilot (lenv : Lean.Environment) (root : Lean.Name) : IO Unit := do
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
  let allFacts := facts ++ basis
  let valid := entries.filter (fun e => !entryValidB allFacts groups e)
  let ok := sourcesB allFacts groups entries
  let natOk := (slots.get? "Nat").map (natEntryB allFacts) 
  let strOk := (slots.get? "String").map (stringEntryB allFacts)
  let kindsText := ", ".intercalate (kinds.toList.map fun (k, c) => s!"{k} {c}")
  IO.println s!"## {root}: entries {entries.length} ({kindsText}); public groups {groups.length}; facts {allFacts.length} (isInd {(allFacts.filter fun | .isInd _ => true | _ => false).length}); sourcesB {ok}; functional columns {functionalB allFacts}; invalid entries {valid.length}; undecodable {undecodable.length}; NatEntry {natOk}; StringEntry {strOk}; basis missing {basisMissing}"
  for e in valid.take 4 do
    IO.println s!"   INVALID entry slot {e.index}"
  for u in undecodable.take 4 do IO.println s!"   UNDECODABLE {u}"
  -- the numeric view of the rule: the source environment of the entries, extended by the block's typed
  -- former and constructor constants (the Spec's `ctorView`), with the stage's `isInd` column from the facts
  let blockCVs := block.map (·.toConstantVal)
  let formerCVs := block.filterMap fun ci => match ci with | .indInfo cv _ => some cv | _ => none
  let ctorCVs := block.filterMap fun ci => match ci with | .ctorInfo cv .. => some cv | _ => none
  let constOfCV (cv : ConLeche.ConstantVal) : Option VLean.Core.Families.Constant := do
    pure ⟨slot cv.name, cv.name, ← numTy cv⟩
  let some blockConsts := (formerCVs ++ ctorCVs).mapM constOfCV
    | throw (IO.userError "block constants not decodable")
  let nU := (formerCVs.head?.map (·.levelParams.length)).getD 0
  let srcView : ConLeche.Env := ⟨entries.map SourceEntry.record, []⟩
  let view : ConLeche.Env := extendView srcView (formals nU) blockConsts
  let inds := allFacts.filterMap (fun f => match f with | .isInd i => some i | _ => none) ++
    formerCVs.map (fun cv => slot cv.name)
  let stage : Context :=
    (Admission.empty.1, { RecursorRows.emptyDeclarations with isInd := fun i => inds.contains i })
  let natSlot := (slots.get? "Nat")
  let strSlot := (slots.get? "String")
  let ops := ConLeche.pureOps .verified
  let .ok p0 := ConLeche.readBlock nP block | throw (IO.userError "readBlock failed")
  let .ok ms := ConLeche.reduceMembers ops env p0.nP p0.members | throw (IO.userError "reduceMembers failed")
  let .ok q := ConLeche.checkBlockPass ops env { p0 with members := ms } (ConLeche.blockIsRec p0)
    | throw (IO.userError "checkBlockPass failed")
  let p := q.p
  let envC := ConLeche.consBlockCtors p.nP p.ctorGroups q.env₁
  let .ok Ms := ConLeche.classesNfs ops envC p (p.formers.map (·.type)) q.tbl.toList q.cls
    | throw (IO.userError "classesNfs failed")
  let some data := VLean.FamilySoundness.NestedWalkedGenerator.walkedData Ms
    | throw (IO.userError "walked data missing")
  let some g := VLean.FamilySoundness.NestedWalkedGenerator.pubGenWithData (ConLeche.mkFEnv envC) p q.params q.rd data
    | throw (IO.userError "walked public generator missing")
  -- the renaming of the checker's data to the numeric view: constants by slot, level parameters positional
  let fs := formals p.lps.length
  let u (n : ConLeche.Name) : ConLeche.Name :=
    match p.lps.findIdx? (· == n) with
    | some i => fs.getD i n
    | none => n
  let renMember (m : ConLeche.MemberShape) : ConLeche.MemberShape :=
    { m with cvT := renameCV rn m.cvT, ctors := m.ctors.map fun c => (renameCV rn c.1, c.2) }
  let p' : ConLeche.BlockShape := { p with members := p.members.map renMember }
  let formerTys' := p'.formers.map (·.type)
  let g' := VLean.FamilySoundness.NestedGeneratorRename.renameClassGen rn u g
  let rd' : ConLeche.ClassRead :=
    ⟨q.rd.slots.map (VLean.FamilySoundness.NestedGeneratorRename.renameClassSlot rn u), q.rd.recCls⟩
  let Ms' := Ms.map (VLean.FamilySoundness.NestedGeneratorRename.renameTargetMajor rn u)
  let es' := q.tbl.toList.map (VLean.FamilySoundness.NestedGeneratorRename.renameNestCtorNf rn u)
  let sel := VLean.FamilySoundness.NestedPublicRowCertificate.rowSelectB natSlot strSlot stage view
    (formals p.lps.length) 4096 4096 128 p'
  let mut rows := 0
  let mut rowsOk := 0
  let mut triples := 0
  let mut triplesOk := 0
  let mut firstOk := 0
  let mut firstTotal := 0
  let mut selected := 0
  let mut checkerSelected := 0
  let mut missing : List String := []
  for M in Ms' do
    checkerSelected := checkerSelected + M.nfs.length
  for e in es' do
    rows := rows + 1
    if sel g' rd' Ms' e then rowsOk := rowsOk + 1
    for M in Ms' do
      if M.ctors.any (·.1.name == e.ctor) then
        firstTotal := firstTotal + 1
        if VLean.FamilySoundness.NestedPublicRowCertificate.keyMatchAtB view p' formerTys' M e.lvls e.ds ||
            VLean.FamilySoundness.NestedPublicApartCertificate.keyApartAtB natSlot strSlot stage view
              (formals p.lps.length) 4096 4096 128 p' formerTys' M e.lvls e.ds then firstOk := firstOk + 1
        if VLean.FamilySoundness.NestedPublicRowCertificate.keyMatchAtB view p' formerTys' M e.lvls e.ds then
          selected := selected + 1
    for (xs, c) in g'.ctors.zipIdx do
      for x in xs do
        if e.ctor == x.cv.name && VLean.FamilySoundness.NestedPublicRowCertificate.keyMatchAtB view p' formerTys'
            (Ms'.getD c default) e.lvls e.ds then
          triples := triples + 1
          if VLean.FamilySoundness.NestedPublicRowCertificate.rowAtB view p' formerTys' g' rd' c x x.tyN e then
            triplesOk := triplesOk + 1
          else
            let d := VLean.FamilySoundness.NestedRowCertificate.rowDiag view p' formerTys' g' rd' c x x.tyN e
            missing := missing ++ [s!"{x.cv.name} class {c}: ctor {d.1}, tele {d.2.1}, kinds {d.2.2.1}, leaf {d.2.2.2}"]
  IO.println s!"## {root}: rows {rows}; RowSelectAt certified {rowsOk}/{rows}; class-row first clause {firstOk}/{firstTotal}; matching class-row pairs {selected} (checker-selected rows {checkerSelected}); public-constructor rows on matching classes {triplesOk}/{triples}"
  for l in missing.take 4 do IO.println s!"   MISSING {l}"


end NumPilot

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let lenv ← getEnv
  let some rootText ← IO.getEnv "VLEAN_NESTED_DIAGNOSTIC_TARGET"
    | throwError "set VLEAN_NESTED_DIAGNOSTIC_TARGET"
  let some (root, _) := lenv.constants.toList.find? (fun entry => entry.1.toString == rootText)
    | throwError "target {rootText} was not imported"
  NumPilot.sourcePilot lenv root
