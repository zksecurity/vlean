/- Reserved declarations for Lean 4.36.0. The four existing kernel exports
supply the original types, definition bodies and recursor equations. The
con-leche parser erases display names of binders. Universe parameters are compared by position. The canonical bodies
here retain the helpers unfolded by ConLeche.Kernel.NatOpPins in its
conversion tests.

A prior index has a canonical name only after its declaration identity matched.
Inside a block, local references resolve to the selected block member. -/
import Spec.Rules.QuotientAdmission
import ConLeche.Frontend.ExportC

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved
open CoreSoundness Families
abbrev History := Nat → Option ConLeche.Name

def protectedNames : List ConLeche.Name :=
  let root := ConLeche.Name.str .anonymous
  (List.range 14).map (fun i => primitiveName (i+1)) ++
    [ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName,
     ConLeche.boolTrueName, ConLeche.boolFalseName, ConLeche.stringName, ConLeche.stringOfListName,
     ConLeche.charName, ConLeche.charOfNatName, ConLeche.listNilName, ConLeche.listConsName,
     ConLeche.eqName, ConLeche.eagerReduceName, root "optParam", root "autoParam",
     root "outParam", root "semiOutParam", ConLeche.quotName, ConLeche.quotMkName,
     ConLeche.quotLiftName, ConLeche.quotIndName]

/-- The wrapper identity selects the arity in reserved.rs::binder_annotations.
The telescope strips argument zero only at that exact arity (rule/family.rs:78–112). -/
def annotations (h : History) (i : Nat) : Option Nat := do
  let n ← h i
  let root := ConLeche.Name.str .anonymous
  if n = root "optParam" ∨ n = root "autoParam" then some 2
  else if n = root "outParam" ∨ n = root "semiOutParam" then some 1
  else none

private def records (s : String) : List ConLeche.Declaration :=
  match ConLeche.Frontend.parseExportD s with
  | .ok r => r.decls.toList
  | .error _ => []

def library : List ConLeche.Declaration :=
  records (include_str "../../fixtures/NatArithmetic.ndjson") ++
  records (include_str "../../fixtures/Step6String.ndjson") ++
  records (include_str "../../fixtures/KernelNames.ndjson") ++
  records (include_str "../../fixtures/QuotBase.ndjson")

/-- This closed record lets the kernel check a protected admission from empty.
The verifier compares it with the first matching declaration in the exports. -/
def record (name : ConLeche.Name) : Option ConLeche.Declaration :=
  if name = .str .anonymous "outParam" then
    let u := ConLeche.Name.str .anonymous "u"
    let A := ConLeche.Expr.sort (.param u)
    some (.defnDecl ⟨name,[u],.forallE A A⟩ (.lam A (.bvar 0)) (.regular 1))
  else library.find? fun d => d.names.contains name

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

/-- The block identity in vlean-hash/src/lib.rs:368–403 consists of its
universe and parameter counts, ordered formers, and each former's ordered
constructors. Former and constructor records supply their names and terms.
A member's position selects its role and ordinals. Admission checks the
recursor type and its equations separately. -/
def blockMatches (h : History) (b : Block) : Bool := Id.run do
  let some first := b.members.head? | return false
  let some (.indDecl cs np) := record first.former.name | return false
  let formers := cs.filterMap fun ci => match ci with
    | .indInfo cv _ => some cv
    | _ => none
  let ctors := cs.filterMap fun ci => match ci with
    | .ctorInfo cv _ _ parent => some (parent, cv)
    | _ => none
  let localNames := fun i => ((b.formers.find? fun e => e.constant.index == i).map
    (·.constant.name)).orElse fun _ => h i
  return np == b.numParams && formers.length == b.members.length &&
    (b.members.zip formers).all (fun (m,cv) =>
      let ks := ctors.filter fun c => c.1 == cv.name
      matchesType localNames m.former b.numUniverses cv &&
        ks.length == m.ctors.length && (m.ctors.zip ks).all (fun (c,entry) =>
          matchesType localNames c.toConstant b.numUniverses entry.2))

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
