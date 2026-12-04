/- Reserved declarations for Lean 4.36.0. The four existing kernel exports
supply the original types, definition bodies and recursor equations. The
con-leche parser erases display names of binders. Universe parameters are compared by position. The canonical bodies
here retain the helpers unfolded by ConLeche.Kernel.NatOpPins in its
conversion tests.

A prior index has a canonical name only after its whole declaration matched.
Inside a block, local references resolve to the selected block member. -/
import Spec.Rules.QuotientAdmission
import ConLeche.Frontend.ExportC

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved
open CoreSoundness Families
abbrev History := Nat → Option ConLeche.Name

private def spelling (s : String) : ConLeche.Name :=
  (s.splitOn ".").foldl .str .anonymous

def protectedNames : List ConLeche.Name :=
  let root := ConLeche.Name.str .anonymous
  (List.range 14).map (fun i => primitiveName (i+1)) ++
    [ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName,
     ConLeche.boolTrueName, ConLeche.boolFalseName, ConLeche.stringName, ConLeche.stringOfListName,
     ConLeche.charName, ConLeche.charOfNatName, ConLeche.listNilName, ConLeche.listConsName,
     ConLeche.eqName, ConLeche.eagerReduceName, root "optParam", root "autoParam",
     root "outParam", root "semiOutParam", ConLeche.quotName, ConLeche.quotMkName,
     ConLeche.quotLiftName, ConLeche.quotIndName]

private def records (s : String) : List ConLeche.Declaration :=
  match ConLeche.Frontend.parseExportD s with
  | .ok r => r.decls.toList
  | .error _ => []

private def library : List ConLeche.Declaration :=
  records (include_str "../../../tests/lean/NatArithmetic.ndjson") ++
  records (include_str "../../../tests/lean/Step6String.ndjson") ++
  records (include_str "../../../tests/lean/KernelNames.ndjson") ++
  records (include_str "../../../tests/lean/QuotBase.ndjson")

def record (name : ConLeche.Name) := library.find? fun d => d.names.contains name

private def namedTerm (h : History) (ps : List ConLeche.Name) (e : Expr) :=
  term ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩ id e

private def matchesType (h : History) (d : Constant) (u : Nat) (cv : ConLeche.ConstantVal) :=
  d.name == cv.name && u == cv.levelParams.length && namedTerm h cv.levelParams d.type == cv.type

def pointMatches (h : History) (d : Point) : Bool :=
  let ty := matchesType h ⟨d.index,d.name,d.type⟩ d.universes
  match record d.name, d.value with
  | some (.axiomDecl cv), .axiomDecl | some (.thmDecl cv _), .theoremDecl _ => ty cv
  | some (.defnDecl cv rhs _), .definition v | some (.opaqueDecl cv rhs), .opaqueDecl v =>
    ty cv && namedTerm h cv.levelParams v == rhs
  | _, _ => false

private def recursiveFormers := ["Acc","Lean.Name","Lean.Syntax","List","Nat","Nat.le","Nat.le.below"].map spelling

private def entryMatches (h : History) (b : Block) (e : Entry) (ci : ConLeche.ConstantInfo) : Bool := Id.run do
  unless matchesType h e.constant e.universes ci.toConstantVal do return false
  let i := match e.position with | .former i | .ctor i _ | .recursor i => i
  let some m := b.members[i]? | return false
  match e.position, ci with
  | .former _, .indInfo .. => return b.recursive == recursiveFormers.contains m.former.name
  | .ctor _ j, .ctorInfo _ np nf parent =>
    let some c := m.ctors[j]? | return false
    return parent == m.former.name && np == b.numParams && nf == c.numFields
  | .recursor _, .recInfo cv major pre k rs =>
    return pre == b.recPrefix && major == pre + m.numIndices && k == m.isK &&
      rs.length == m.ctors.length && (rs.zip m.ctors).all (fun (r,c) =>
        r.ctor == c.name && r.nfields == c.numFields && r.rhs == namedTerm h cv.levelParams c.rhs)
  | _, _ => return false

def blockMatches (h : History) (b : Block) : Bool := Id.run do
  let some first := b.members.head? | return false
  let some (.indDecl cs np) := record first.former.name | return false
  let localNames := fun i => ((b.entries.find? fun e => e.constant.index == i).map
    (·.constant.name)).orElse fun _ => h i
  return np == b.numParams && cs.length == b.entries.length &&
    (b.entries.zip cs).all (fun (e,ci) => entryMatches localNames b e ci)

def roles (h : History) : Roles := fun b pos => do
  let e ← match pos with
    | .former i => b.members[i]?.map (·.former)
    | .ctor i j => (← b.members[i]?).ctors[j]?.map (·.toConstant)
    | .recursor i => b.members[i]?.map (·.recursor)
  if !blockMatches h b || !protectedNames.contains e.name then none else
    let n := e.name
    let pins := [StringPin.stringType, .listNil, .listCons, .charType]
    some { name := n, natAddress := n == ConLeche.natName,
           natCtorAddress := if n == ConLeche.natZeroName then some false else
             if n == ConLeche.natSuccName then some true else none,
           natOpClass := if n == ConLeche.natSuccName then 15 else 0,
           boolCtorAddress := if n == ConLeche.boolTrueName then some true else
             if n == ConLeche.boolFalseName then some false else none,
           stringAddress := pins.find? fun p => n == stringName p }

end VLean.Core.Admission.Reserved
