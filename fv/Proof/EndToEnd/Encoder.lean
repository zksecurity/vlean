/- The consumer's statement-only resolver. Start at the fresh target type,
   follow addressed declaration edges and required pins, and consume exactly
   the declarations the claim supplies. -/
import Proof.EndToEnd.Encoder.Permissions
import ConLeche.Frontend.ExportC

set_option autoImplicit false
namespace VLean.EndToEnd.Encoder
open ConLeche

private def declNames : Declaration → List Name
  | .indDecl cs _ => cs.map (·.name)
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv _ | .opaqueDecl cv _ | .quotDecl _ cv => [cv.name]

private def insertName (names : List Name) (name : Name) : List Name :=
  if names.contains name then names else name :: names

private def stringPins : List Name :=
  [stringName, stringOfListName, listNilName, listConsName, charName, charOfNatName, natName]

private def exprDeps (names : List Name) : Expr → List Name
  | .const n _ => insertName names n
  | .proj n _ e => exprDeps (insertName names n) e
  | .app a b | .lam a b | .forallE a b => exprDeps (exprDeps names a) b
  | .letE t v b => exprDeps (exprDeps (exprDeps names t) v) b
  | .lit (.natVal _) => insertName names natName
  | .lit (.strVal _) => stringPins.foldl insertName names
  | _ => names

private def infoDeps (names : List Name) (c : ConstantInfo) : List Name :=
  let names := exprDeps names c.toConstantVal.type
  match c with
  | .recInfo _ _ _ _ rules =>
    rules.foldl (fun deps r => exprDeps (insertName deps r.ctor) r.rhs) names
  | _ => names

private def declDeps : Declaration → List Name
  | .axiomDecl cv | .thmDecl cv _ => exprDeps [] cv.type
  | .defnDecl cv value _ | .opaqueDecl cv value => exprDeps (exprDeps [] cv.type) value
  | .quotDecl .lift cv => exprDeps [eqName, quotMkName] cv.type
  | .quotDecl _ cv => exprDeps [eqName] cv.type
  | .indDecl cs _ =>
    let localNames := cs.map (·.name)
    (cs.foldl infoDeps []).filter fun n => !localNames.contains n

private structure Entry where
  decl : Declaration
  deps : List Name

private abbrev Owners := Std.HashMap Name Nat

private def indexContext (context : List Declaration) (target : Name) :
    Option (Owners × Array Entry) := do
  let mut owners : Owners := {}
  let mut entries := #[]
  for decl in context do
    for name in declNames decl do
      guard (name != .anonymous && name != target && name != sorryAxName && !owners.contains name)
      owners := owners.insert name entries.size
    entries := entries.push ⟨decl, declDeps decl⟩
  return (owners, entries)

private def lookupDecl (owners : Owners) (entries : Array Entry) (n : Name) : Option Declaration := do
  return (← entries[← owners[n]?]?).decl

private def checkPrerequisite (owners : Owners) (entries : Array Entry) :
    Declaration → Option Unit
  | .indDecl expected np => do
    let first ← expected.head?
    let .indDecl actual ap ← lookupDecl owners entries first.name | none
    guard (np == ap && matchesFamily actual expected)
  | .quotDecl kind cv => do
    let .quotDecl actualKind actual ← lookupDecl owners entries cv.name | none
    guard (actualKind == kind && actual = cv)
  | _ => none

private def checkDeclaration (claim : Claim) (owners : Owners) (entries : Array Entry)
    (decl : Declaration) : Option Unit := do
  guard (basisNamesOk decl)
  match decl with
  | .axiomDecl cv =>
    let permission ← claim.allowed.find? fun p => matchesConstant cv (permissionRecord p)
    (permissionDeps permission).forM (checkPrerequisite owners entries)
  | .quotDecl kind cv =>
    guard (kind != .sound && cv = (quotPin kind).toConstantVal)
    checkPrerequisite owners entries (.indDecl eqBasis 2)
  | _ => pure ()

private structure Visit where
  seen : Std.HashSet Nat := {}
  order : List Declaration := []

/-- A new recursive visit consumes one declaration on the active path.
A call reaching an already scheduled declaration shares that result. -/
private def visit (owners : Owners) (entries : Array Entry) :
    Nat → List Nat → Visit → Name → Option Visit
  | 0, _, _, _ => none
  | fuel + 1, active, done, name => do
    let id ← owners[name]?
    if done.seen.contains id then return done
    guard (!active.contains id)
    let e ← entries[id]?
    let done ← e.deps.foldlM (visit owners entries fuel (id :: active)) done
    return ⟨done.seen.insert id, e.decl :: done.order⟩

private def matchesDeclaration (actual expected : Declaration) : Bool :=
  let value := fun (cv pin : ConstantVal) (e rhs : Expr) =>
    matchesConstant cv pin &&
      e == rhs.instantiateLevelParams pin.levelParams (cv.levelParams.map .param)
  match actual, expected with
  | .indDecl cs np, .indDecl pins pp => np == pp && matchesFamily cs pins
  | .axiomDecl cv, .axiomDecl pin | .thmDecl cv _, .thmDecl pin _ => matchesConstant cv pin
  | .defnDecl cv a _, .defnDecl pin b _ | .opaqueDecl cv a, .opaqueDecl pin b => value cv pin a b
  | .quotDecl k cv, .quotDecl j pin => k == j && cv = pin
  | _, _ => false

private def rootName (s : String) : Name := .str .anonymous s

private def arithmeticPins : List Name :=
  ["add", "ble", "beq", "sub", "mul", "div", "mod", "gcd", "pow", "land", "lor", "xor",
    "shiftLeft", "shiftRight"].map natName.str ++ [(rootName "Bool").str "true", (rootName "Bool").str "false"]

private def interfacePins : List Name :=
  [stringName, stringOfListName, charName, charOfNatName, listNilName, listConsName]

private def annotationPins : List Name :=
  ["outParam", "optParam", "semiOutParam", "autoParam", "eagerReduce"].map rootName

private def reservedTarget (n : Name) : Bool :=
  (reservedBasisNames ++ arithmeticPins ++ interfacePins ++ annotationPins).contains n

/-- The checked-in kernel exports supply the syntax behind the reserved
addresses in vlean-hash/src/reserved_pins.rs. Match the reached slice rather
than comparing concrete Poseidon outputs to ideal-oracle digests. -/
private def checkPins (owners : Owners) (entries : Array Entry)
    (names : List Name) (fixture : String) : Option Unit := do
  let required := names.filter owners.contains
  unless required.isEmpty do
    let canonical ← (ConLeche.Frontend.parseExportD fixture).toOption
    let (pins, records) ← indexContext canonical.decls.toList .anonymous
    let closure ← required.foldlM (visit pins records (records.size + 1) []) {}
    for expected in closure.order do
      let n ← (declNames expected).head?
      let found ← lookupDecl owners entries n
      guard (matchesDeclaration found expected)

private def resolveClaim (claim : Claim) : Option (List Declaration) := do
  guard (claim.target.name != .anonymous && claim.target.name != sorryAxName &&
    !reservedTarget claim.target.name)
  let (owners, entries) ← indexContext claim.context claim.target.name
  let done ← (exprDeps [] claim.target.type).foldlM
    (visit owners entries (entries.size + 1) []) {}
  guard (done.seen.size == entries.size)
  done.order.forM (checkDeclaration claim owners entries)
  checkPins owners entries arithmeticPins (include_str "../../../tests/lean/NatArithmetic.ndjson")
  checkPins owners entries interfacePins (include_str "../../../tests/lean/Step6String.ndjson")
  checkPins owners entries annotationPins (include_str "../../../tests/lean/KernelNames.ndjson")
  return done.order.reverse

private def encodeDeclaration (addresses : Addresses) (decl : Declaration) : Build Addresses := do
  match decl with
  | .indDecl records np =>
    let b ← liftOption (inspectBlock records np)
    return (← blockAddresses addresses b) ++ addresses
  | .axiomDecl cv | .defnDecl cv .. | .thmDecl cv _ | .opaqueDecl cv _ | .quotDecl _ cv =>
    let (a, _) ← simpleHashes addresses decl
    return (cv.name, ⟨a, cv.levelParams.length, none, none⟩) :: addresses

def claimProgram (claim : Claim) : Option ((Ref × Ref) × Schedule) := do
  let order ← resolveClaim claim
  (do
    let addresses ← order.foldlM encodeDeclaration []
    theoremHashes addresses claim.target).run {}

/-- Compute the consumer's theorem address and interface under the shared
forward oracle. Dependency resolution operates on structural names, before
any hash query, so a failed preflight cannot be rescued by a digest collision. -/
def encode (claim : Claim) : OracleComp forwardSpec (Option (Digest × Digest)) := do
  let some ((a, i), schedule) := claimProgram claim | return none
  let digests ← execute schedule
  return (do return (← digests[a]?, ← digests[i]?))

end VLean.EndToEnd.Encoder
