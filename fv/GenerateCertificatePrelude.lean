/- Generate checked arithmetic prelude data from the reference exports.
The acceptance check is run separately by verify.py. -/
import Spec.TermAdmission.Reserved
import ConLeche.Frontend.ExportC
import ConLeche.Frontend.NatOpGround
import ConLeche.Cached.Decls

set_option autoImplicit false
open ConLeche ConLeche.Frontend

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

private def baseRoots : List Name := [eqName,boolName,natName,listName]

private def structuralRoots : List Name :=
  [natPredName,natAddName,natSubName,natMulName,natPowName,natBeqName,natBleName,boolTrueName,boolFalseName]

private def formals (n : Nat) : List Name := (List.range n).map (.num .anonymous)

private def positional (d : Declaration) : Declaration :=
  let names (cv : ConstantVal) := formals cv.levelParams.length
  let body (cv : ConstantVal) (e : Expr) := e.instantiateLevelParams cv.levelParams ((names cv).map .param)
  if d.names.contains iffName then d else
  match d with
  | .defnDecl cv value hint =>
    match VLean.Core.Admission.Reserved.record cv.name with
    | some (.defnDecl pin _ ph) => .defnDecl (cv.atLps pin.levelParams)
        (value.instantiateLevelParams cv.levelParams (pin.levelParams.map .param)) ph
    | _ => .defnDecl (cv.atLps (names cv)) (body cv value) hint
  | .thmDecl cv value => .thmDecl (cv.atLps (names cv)) (body cv value)
  | .axiomDecl cv => .axiomDecl (cv.atLps (names cv))
  | .opaqueDecl cv value => .opaqueDecl (cv.atLps (names cv)) (body cv value)
  | .indDecl cs np =>
    let n := cs.head!.toConstantVal.levelParams.length
    .indDecl (cs.map fun ci => ci.atLps (if ci.toConstantVal.levelParams.length = n + 1
      then .str .anonymous "motive" :: formals n else formals n)) np
  | .quotDecl _ _ => d

private def certificateRoots (c : Name) : List Name :=
  let consts (e : Expr) := (usedConstsGo {} #[] e).2
  let pin := natOpPinSet_v1
  let stmts := (divModCertStmts c).foldl
    (fun acc (hs, e) => hs.foldl (fun a h => a ++ consts h) acc ++ consts e) #[]
  (#[c] ++ (divModCertProofs pin c).foldl (fun a p => a ++ consts p) #[] ++ stmts ++
    (natOpDeps c).toArray ++ consts (divModDeclPin pin c) ++
    ((divModTypePins pin c).map (·.1)).toArray).toList

private def addClosure (raw : Array Declaration) (start : List Name) (prior : List Declaration) :
    List Declaration := Id.run do
  let covered := prior.flatMap Declaration.names
  let mut wanted := start
  let mut selected := #[]
  for d in raw.reverse do
    if d.names.any wanted.contains && !(d.names.any covered.contains) then
      selected := selected.push d
      wanted := d.usedConsts.toList ++ wanted
  return prior ++ selected.reverse.toList.map positional

private def declarations (arithmetic literal : Array Declaration) : Except String (List Declaration) := do
  let basis ← baseRoots.mapM fun k =>
    match (arithmetic ++ literal).find? (fun d => d.names.contains k) with
    | none => throw s!"missing arithmetic basis declaration {k}"
    | some d => pure (positional d)
  let small := addClosure arithmetic structuralRoots basis
  let shift := addClosure arithmetic (certificateRoots natShiftLeftName) small
  return addClosure arithmetic (natDivModNames.flatMap certificateRoots) shift

private def alignedTypePins (raw target : List ConstantInfo) (ps : List (Name × Expr)) : List (Name × Expr) :=
  ps.map fun (n,t) =>
    match raw.find? (fun ci => ci.name == n), target.find? (fun ci => ci.name == n) with
    | some original, some stored =>
      let o := original.toConstantVal
      let v := stored.toConstantVal
      (n,t.instantiateLevelParams o.levelParams (v.levelParams.map .param))
    | _, _ => (n,t)

private def withTypes (pin : NatOpPinSet) (align : List (Name × Expr) → List (Name × Expr)) : NatOpPinSet :=
  { pin with
    divTypePins := align pin.divTypePins
    modTypePins := align pin.modTypePins
    gcdTypePins := align pin.gcdTypePins
    landTypePins := align pin.landTypePins
    lorTypePins := align pin.lorTypePins
    xorTypePins := align pin.xorTypePins
    shiftLeftTypePins := align pin.shiftLeftTypePins
    shiftRightTypePins := align pin.shiftRightTypePins }

private def emitNames (ns : List Name) : String := list (ns.map emitName)
private def emitLevels (us : List Level) : String := list (us.map emitLevel)

private def emitCV (c : ConstantVal) : StateM Expressions String := do
  return s!"⟨{emitName c.name}, {emitNames c.levelParams}, {← emitExpr c.type}⟩"

private def emitHint : ReducibilityHint → String
  | .abbrev => ".abbrev"
  | .opaque => ".opaque"
  | .regular h => s!"(.regular {h})"

private def emitFire : RecRuleFire → StateM Expressions String
  | .plain => pure ".plain"
  | .levels us => pure s!"(.levels {emitLevels us})"
  | .nested us es => do return s!"(.nested {emitLevels us} {list (← es.mapM emitExpr)})"

private def emitRule (r : RecRule) : StateM Expressions String := do
  return s!"⟨{emitName r.ctor}, {r.nfields}, {← emitFire r.fire}, {← emitExpr r.rhs}⟩"

private def emitCaps (c : IndCaps) : String :=
  s!"⟨{c.eta}, {emitNames c.all}, {c.nparams}, {c.nIdx}, {emitNames c.ctors}, {c.neverZero}⟩"

private def emitInfo : ConstantInfo → StateM Expressions String
  | .axiomInfo c => do return s!".axiomInfo {← emitCV c}"
  | .defnInfo c v h => do return s!".defnInfo {← emitCV c} {← emitExpr v} {emitHint h}"
  | .thmInfo c => do return s!".thmInfo {← emitCV c}"
  | .indInfo c cap => do return s!".indInfo {← emitCV c} {emitCaps cap}"
  | .ctorInfo c np nf n => do return s!".ctorInfo {← emitCV c} {np} {nf} {emitName n}"
  | .recInfo c major pre k rs => do
    return s!".recInfo {← emitCV c} {major} {pre} {k} {list (← rs.mapM emitRule)}"

private def emitDecl : Declaration → StateM Expressions String
  | .axiomDecl c => do return s!".axiomDecl {← emitCV c}"
  | .defnDecl c v h => do return s!".defnDecl {← emitCV c} {← emitExpr v} {emitHint h}"
  | .thmDecl c v => do return s!".thmDecl {← emitCV c} {← emitExpr v}"
  | .opaqueDecl c v => do return s!".opaqueDecl {← emitCV c} {← emitExpr v}"
  | .indDecl cs np => do return s!".indDecl {list (← cs.mapM emitInfo)} {np}"
  | .quotDecl k c => do
    let label := match k with
      | .type => ".type" | .ctor => ".ctor" | .lift => ".lift" | .ind => ".ind" | .sound => ".sound"
    return s!".quotDecl {label} {← emitCV c}"

private def rows (xs : List String) : String :=
  "[\n" ++ String.intercalate ",\n" (xs.map ("  " ++ ·)) ++ "\n]"

private def emitTypePins (old new : NatOpPinSet) : StateM Expressions String := do
  let pairs := [
    ("divTypePins",old.divTypePins,new.divTypePins),
    ("modTypePins",old.modTypePins,new.modTypePins),
    ("gcdTypePins",old.gcdTypePins,new.gcdTypePins),
    ("landTypePins",old.landTypePins,new.landTypePins),
    ("lorTypePins",old.lorTypePins,new.lorTypePins),
    ("xorTypePins",old.xorTypePins,new.xorTypePins),
    ("shiftLeftTypePins",old.shiftLeftTypePins,new.shiftLeftTypePins),
    ("shiftRightTypePins",old.shiftRightTypePins,new.shiftRightTypePins)]
  let fields ← pairs.filterMapM fun (label, before, after) => do
    if before == after then return none
    let vals ← after.mapM fun (n,e) => do return s!"({emitName n}, {← emitExpr e})"
    return some s!"  {label} := {rows vals}"
  return if fields.isEmpty then "ConLeche.natOpPinSet_v1"
    else "{ ConLeche.natOpPinSet_v1 with\n" ++ String.intercalate "\n" fields ++ " }"

private def render (ds : List Declaration) (pins : NatOpPinSet) : String :=
  let emit : StateM Expressions (List String) := do
    let ins ← ds.mapM emitDecl
    let pin ← emitTypePins natOpPinSet_v1 pins
    return [
      "def declarations : Array ConLeche.Declaration := #" ++ rows ins,
      "def pin : ConLeche.NatOpPinSet := " ++ pin]
  let (tail,state) := emit.run {}
  String.intercalate "\n" ([
    "/- Generated from NatArithmetic.ndjson and LiteralAdmission.ndjson.",
    "Do not edit. The arithmetic checker result is a separate proof obligation. -/",
    "import ConLeche.Cached.Decls",
    "",
    "set_option autoImplicit false",
    "set_option maxRecDepth 100000",
    "namespace VLean.TermAdmission.ArithmeticCertificateData",
    ""] ++ state.definitions.toList ++ [""] ++ tail ++ ["", "end VLean.TermAdmission.ArithmeticCertificateData", ""])

private def stringDeclarations (literal : Array Declaration) (basis : List Declaration) :
    Except String (List Declaration) := do
  let roots := [stringName, stringOfListName, charName, charOfNatName]
  let selected := addClosure literal roots basis
  let keys := selected.flatMap Declaration.names
  for k in roots do
    unless keys.contains k do throw s!"missing string certificate root {k}"
  return selected.drop basis.length

private def renderStrings (ds : List Declaration) : String :=
  let (records,state) := (ds.mapM emitDecl).run {}
  String.intercalate "\n" ([
    "/- Generated from LiteralAdmission.ndjson above the arithmetic prelude.",
    "Do not edit. fv/verify.py checks regeneration. -/",
    "import ConLeche.Cached.Decls",
    "",
    "set_option autoImplicit false",
    "set_option maxRecDepth 100000",
    "namespace VLean.TermAdmission.StringCertificateData",
    ""] ++ state.definitions.toList ++ ["",
    "def declarations : Array ConLeche.Declaration := #" ++ rows records,
    "", "end VLean.TermAdmission.StringCertificateData", ""])

private def readExport (path : String) : IO (Array Declaration) := do
  let .ok parsed := parseExportD (← IO.FS.readFile path) | throw (IO.userError s!"could not parse {path}")
  return parsed.decls

-- Supply the consumer's remaining pins, sharing the declaration records
-- that are already generated for the two certificate preludes.
private def renderAnnotations (raw : Array Declaration) (basis : List Declaration) :
    Except String String := do
  let names := ["outParam", "optParam", "semiOutParam", "autoParam", "eagerReduce"].map
    (Name.str .anonymous)
  let selected := addClosure raw names basis
  for name in names do
    unless (selected.flatMap Declaration.names).contains name do
      throw s!"missing annotation pin {name}"
  let (records, state) := ((selected.drop basis.length).mapM emitDecl).run {}
  return String.intercalate "\n" ([
    "/- Generated from KernelNames.ndjson above the arithmetic and string preludes.",
    "Do not edit. fv/verify.py checks regeneration. -/",
    "import ConLeche.Cached.Decls",
    "",
    "set_option autoImplicit false",
    "namespace VLean.EndToEnd.Encoder.Annotations",
    ""] ++ state.definitions.toList ++ ["",
    "def declarations : Array ConLeche.Declaration := #" ++ rows records,
    "", "end VLean.EndToEnd.Encoder.Annotations", ""])

def main (args : List String) : IO Unit := do
  if let ["--annotations", arithPath, litPath, namesPath] := args then
    let literal ← readExport litPath
    let arithmetic ← IO.ofExcept (declarations (← readExport arithPath) literal)
    let strings ← IO.ofExcept (stringDeclarations literal arithmetic)
    IO.print (← IO.ofExcept (renderAnnotations (← readExport namesPath) (arithmetic ++ strings)))
    return
  let strings := args.head? == some "--strings"
  let [arithPath,litPath] := if strings then args.drop 1 else args
    | throw (IO.userError "expected the arithmetic and literal exports")
  let arithmetic ← readExport arithPath
  let literal ← readExport litPath
  let ds ← IO.ofExcept (declarations arithmetic literal)
  if strings then
    IO.print (renderStrings (← IO.ofExcept (stringDeclarations literal ds)))
    return
  let pin := withTypes natOpPinSet_v1
    (alignedTypePins (arithmetic.toList.flatMap declConstants) (ds.flatMap declConstants))
  IO.print (render ds pin)
