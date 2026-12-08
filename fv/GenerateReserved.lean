/- Generate the arithmetic and string address cones from the Lean reference
exports. This file is run by verify.py, not imported by the specification. -/
import ConLeche.Frontend.ExportC
import ConLeche.Frontend.NatOpGround
import Spec.Rules.ReservedNames
import Spec.TermAdmission.ReservedFamilies

set_option autoImplicit false
open ConLeche VLean.Core.Admission.Reserved

private def roots : List Name := (List.range 14).map (fun i => VLean.Core.primitiveName (i+1))

-- vlean-hash/src/lib.rs:334–404. Address dependencies do not include a
-- theorem's proof or an inductive's generated recursor type or equations.
private def addressTerms : Declaration → List Expr
  | .axiomDecl cv | .thmDecl cv _ | .quotDecl _ cv => [cv.type]
  | .defnDecl cv v _ | .opaqueDecl cv v => [cv.type, v]
  | .indDecl cs _ => cs.filterMap (fun ci => match ci with
      | .indInfo cv _ | .ctorInfo cv .. => some cv.type
      | _ => none)

private def cone (ds : Array Declaration) (start : List Name) : Except String (List Declaration) := do
  let mut owners : Std.HashMap Name Nat := {}
  for i in [:ds.size] do
    for n in ds[i]!.names do
      if owners.contains n then throw s!"duplicate export name {n}"
      owners := owners.insert n i
  let mut todo := start.toArray
  let mut seen : Std.HashSet Nat := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    let some i := owners[n]? | throw s!"unresolved address dependency {n}"
    unless seen.contains i do
      seen := seen.insert i
      let refs := (addressTerms ds[i]!).foldl (init := (({} : Std.HashSet Expr), #[]))
        (fun (keys, names) e => Frontend.usedConstsGo keys names e)
      todo := todo ++ refs.2
  return ((ds.toList.zipIdx).filter (fun (_, i) => seen.contains i)).map Prod.fst

private def list (items : List String) : String := "[" ++ String.intercalate ", " items ++ "]"

private def emitName : Name → String
  | .anonymous => ".anonymous"
  | .str p s => s!"(.str {emitName p} {reprStr s})"
  | .num p n => s!"(.num {emitName p} {n})"

private def emitLevel : Level → String
  | .zero => ".zero"
  | .succ u => s!"(.succ {emitLevel u})"
  | .max u v => s!"(.max {emitLevel u} {emitLevel v})"
  | .imax u v => s!"(.imax {emitLevel u} {emitLevel v})"
  | .param n => s!"(.param {emitName n})"

private structure Expressions where
  names : Std.HashMap Expr Nat := {}
  definitions : Array String := #[]

private def emitExpr (e : Expr) : StateM Expressions String := do
  if let some i := (← get).names[e]? then return s!"e{i}"
  let term ← match e with
    | .bvar i => pure s!".bvar {i}"
    | .fvar i t => pure s!".fvar {i} {← emitExpr t}"
    | .sort u => pure s!".sort {emitLevel u}"
    | .const n us => pure s!".const {emitName n} {list (us.map emitLevel)}"
    | .app f a => pure s!".app {← emitExpr f} {← emitExpr a}"
    | .lam t b => pure s!".lam {← emitExpr t} {← emitExpr b}"
    | .forallE t b => pure s!".forallE {← emitExpr t} {← emitExpr b}"
    | .letE t v b => pure s!".letE {← emitExpr t} {← emitExpr v} {← emitExpr b}"
    | .lit (.natVal n) => pure s!".lit (.natVal {n})"
    | .lit (.strVal s) => pure s!".lit (.strVal {reprStr s})"
    | .proj n i t => pure s!".proj {emitName n} {i} {← emitExpr t}"
  let i := (← get).definitions.size
  modify fun s => ⟨s.names.insert e i, s.definitions.push s!"private def e{i} : ConLeche.Expr := {term}"⟩
  return s!"e{i}"

private def positional (cv : ConstantVal) : List Name :=
  (List.range cv.levelParams.length).map (.num .anonymous)

private def emitTerm (cv : ConstantVal) (e : Expr) : StateM Expressions String :=
  emitExpr (e.instantiateLevelParams cv.levelParams ((positional cv).map .param))

private def emitCV (cv : ConstantVal) : StateM Expressions String := do
  return s!"⟨{emitName cv.name}, {list ((positional cv).map emitName)}, {← emitTerm cv cv.type}⟩"

-- vlean-hash does not hash the reducibility hint or theorem proof.
private def emitPoint : Declaration → StateM Expressions (Option (Name × String))
  | .axiomDecl cv => do return some (cv.name, s!".axiomRecord {← emitCV cv}")
  | .thmDecl cv _ => do return some (cv.name, s!".theoremRecord {← emitCV cv}")
  | .defnDecl cv v _ => do return some (cv.name, s!".definitionRecord {← emitCV cv} {← emitTerm cv v}")
  | .opaqueDecl cv v => do return some (cv.name, s!".opaqueRecord {← emitCV cv} {← emitTerm cv v}")
  | _ => pure none

private def emitFamily (np : Nat) (members : List ConstantInfo) :
    ExceptT String (StateM Expressions) (Name × String) := do
  let [cv] := members.filterMap (fun ci => match ci with | .indInfo cv _ => some cv | _ => none)
    | throw "the arithmetic cone contains a nonsingleton family"
  let params := positional cv
  let val (entry : ConstantVal) : StateM Expressions String := do
    return s!"({emitName entry.name}, {← emitTerm cv entry.type})"
  let ctors ← members.filterMapM fun ci => match ci with
    | .ctorInfo c n _ owner => do
      unless n == np && owner == cv.name && c.levelParams == cv.levelParams do
        throw s!"invalid constructor record for {c.name}"
      return some (← val c)
    | _ => pure none
  return (cv.name, s!"⟨{list (params.map emitName)}, {np}, {← val cv}, {list ctors}⟩")

private def emitRecords (declarations : List Declaration) :
    ExceptT String (StateM Expressions) (List String × List String) := do
  let ordered := declarations.mergeSort (fun a b =>
    reprStr a.names.head! ≤ reprStr b.names.head!)
  let mut points := []
  let mut families := []
  for d in ordered do
    if let .indDecl cs np := d then
      let (name, entry) ← emitFamily np cs
      unless d.names.head? == some name do
        throw s!"export family {name} is not headed by its former"
      families := s!"  ({emitName name}, {entry})" :: families
    else
      let some (name, entry) ← emitPoint d | throw "unsupported quotient in the arithmetic cone"
      points := s!"  ({emitName name}, {entry})" :: points
  return (points.reverse, families.reverse)

private def render (declarations : List Declaration) (fixture := "NatArithmetic")
    (namespaceSuffix := "NatData") : Except String String := do
  let ns := "VLean.Core.Admission.Reserved." ++ namespaceSuffix
  let (result, terms) := ((emitRecords declarations).run).run {}
  let (points, families) ← result
  let rows (xs : List String) := "[\n" ++ String.intercalate ",\n" xs ++ "\n]\n"
  return String.intercalate "\n" ([
    s!"/- Generated by fv/GenerateReserved.lean from tests/lean/{fixture}.ndjson.",
    "Do not edit. fv/verify.py checks regeneration. -/",
    "import Spec.TermAdmission.ReservedFamilies",
    "import Spec.TermAdmission.ReservedPointIdentity",
    "",
    "set_option autoImplicit false",
    "namespace " ++ ns,
    ""] ++ terms.definitions.toList ++ ["",
    "def points : List (ConLeche.Name × PointIdentity) := " ++ (rows points),
    "def families : List (ConLeche.Name × FamilyIdentity) := " ++ (rows families),
    "end " ++ ns, ""])

private def readExport (path : String) : IO (Array Declaration) := do
  let .ok parsed := Frontend.parseExportD (← IO.FS.readFile path)
    | throw (IO.userError s!"could not parse {path}")
  return parsed.decls

def main (args : List String) : IO Unit := do
  let strings := args.head? == some "--strings"
  let [natPath, literalPath] := if strings then args.drop 1 else args
    | throw (IO.userError "expected NatArithmetic and LiteralAdmission exports")
  let nat ← readExport natPath
  let literal ← readExport literalPath
  -- vlean-cli/tests/workflow.rs:1918–1934 and 2343–2360 select
  -- LiteralAdmission first when present, otherwise NatArithmetic.
  let overlap := roots.filter (fun n => literal.any (fun d => d.names.contains n))
  let reference ← IO.ofExcept (cone nat overlap >>= fun ds => render ds)
  let rustInput ← IO.ofExcept (cone literal overlap >>= fun ds => render ds)
  unless reference == rustInput do
    throw (IO.userError "the NatArithmetic address cone differs from LiteralAdmission on shared pins")
  let declarations ← IO.ofExcept (cone nat roots)
  if strings then
    let stringDecls ← IO.ofExcept (cone literal [stringName, stringOfListName, charName, charOfNatName])
    let natKeys := declarations.map (·.names.head!)
    let common := (stringDecls.filter (fun d => natKeys.contains d.names.head!)).map (·.names.head!)
    let a ← IO.ofExcept (render (declarations.filter (fun d => common.contains d.names.head!)))
    let b ← IO.ofExcept (render (stringDecls.filter (fun d => common.contains d.names.head!)))
    unless a == b do
      throw (IO.userError "the string and arithmetic address cones disagree on shared records")
    -- The handwritten basis is independently checked by verify.py, so do
    -- not emit a second copy of its singleton family records.
    let extra := stringDecls.filter (fun d =>
      !natKeys.contains d.names.head! && (familyRecord d.names.head!).isNone)
    let out ← IO.ofExcept (render extra "LiteralAdmission" "StringData")
    IO.print (out.replace "Do not edit." "Shared arithmetic records are supplied by NatArithmetic.ndjson. Do not edit.")
  else
    IO.print (← IO.ofExcept (render declarations))
