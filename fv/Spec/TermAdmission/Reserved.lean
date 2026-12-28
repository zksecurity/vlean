/- The protected point records are four wrapper definitions and the
canonical quotient axiom. verify.py checks the wrappers against the reference
exports and the axiom against con-leche's prelude and pin. Universe parameters are positional.
Arithmetic and string addresses cover the declarations referenced by their
types and bodies. Theorems commit only to their types, not their proofs.
The generator follows those edges (vlean-import/src/digest.rs:430–500,548–587)
and stores the full identity fields instead of hashes. A reference can match
only through a prior index whose declaration identity already matched.
The reserved slot gate is vlean-circuit/src/store.rs:513–526. -/
import Spec.TermAdmission.QuotientAdmission
import Spec.CoreSoundness.Translation
import Spec.TermAdmission.ReservedNatData
import Spec.TermAdmission.ReservedStringData
import ConLeche.Kernel.Basis.Quot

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
     ConLeche.quotLiftName, ConLeche.quotIndName,
     -- added: the public model reader interprets this name only at its quotient pin.
     -- Rust pins its address (store.rs:513–527, vlean-hash/src/reserved_pins.rs:220–226).
     ConLeche.quotSoundName]

/-- The wrapper identity selects the arity in reserved.rs::binder_annotations.
The telescope strips argument zero only at that exact arity (rule/family.rs::Rule::annotation).
The autoParam arity mirrors Rust. Its identity, which mentions Lean.Syntax, is matched in
ReservedAutoParam.lean over the preceding nested blocks. -/
def annotations (h : History) (i : Nat) : Option Nat := do
  let n ← h i
  let root := ConLeche.Name.str .anonymous
  if n = root "optParam" ∨ n = root "autoParam" then some 2
  else if n = root "outParam" ∨ n = root "semiOutParam" then some 1
  else none

/-- The declarations whose complete reserved values are available here. -/
def record (name : ConLeche.Name) : Option ConLeche.Declaration :=
  let root := ConLeche.Name.str .anonymous
  let u := root "u"
  let A := ConLeche.Expr.sort (.param u)
  let x := ConLeche.Expr.bvar 0
  let y := ConLeche.Expr.bvar 1
  let definition (type body : ConLeche.Expr) :=
    some (ConLeche.Declaration.defnDecl ⟨name,[u],type⟩ body (.regular 1))
  if name = root "optParam" then
    definition (.forallE A (.forallE x A)) (.lam A (.lam x y))
  else if name = root "outParam" ∨ name = root "semiOutParam" then
    definition (.forallE A A) (.lam A x)
  else if name = ConLeche.eagerReduceName then
    definition (.forallE A (.forallE x y)) (.lam A (.lam x x))
  else if name = ConLeche.quotSoundName then
    some (.axiomDecl ConLeche.quotSoundA.toConstantVal)
  else none

-- Unknown indices and out-of-range universe parameters translate to .anonymous.
-- Such a reference cannot match a reference in the exported identity records.
def namedTerm (h : History) (ps : List ConLeche.Name) (e : Expr) :=
  term ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩ id e

-- Compare the declared name, the arity and the type with positional universe parameters.
def matchesType (h : History) (d : Constant) (u : Nat) (cv : ConLeche.ConstantVal) :=
  d.name == cv.name && u == cv.levelParams.length && namedTerm h cv.levelParams d.type == cv.type

def generatedPoints : List (ConLeche.Name × PointIdentity) :=
  NatData.points ++ StringData.points

def generatedFamilies : List (ConLeche.Name × FamilyIdentity) :=
  NatData.families ++ StringData.families

def generatedPointMatches (d : Point) (ty : ConLeche.ConstantVal → Bool)
    (h : History) : Bool :=
  match generatedPoints.lookup d.name, d.value with
  | some (.axiomRecord cv), .axiomDecl | some (.theoremRecord cv), .theoremDecl _ => ty cv
  | some (.definitionRecord cv rhs), .definition v | some (.opaqueRecord cv rhs), .opaqueDecl v =>
    ty cv && namedTerm h cv.levelParams v == rhs
  | _, _ => false

def pointMatches (h : History) (d : Point) : Bool :=
  let ty := matchesType h ⟨d.index,d.name,d.type⟩ d.universes
  match record d.name, d.value with
  | some (.axiomDecl cv), .axiomDecl | some (.thmDecl cv _), .theoremDecl _ => ty cv
  | some (.defnDecl cv rhs _), .definition v | some (.opaqueDecl cv rhs), .opaqueDecl v =>
    ty cv && namedTerm h cv.levelParams v == rhs
  | none, _ => generatedPointMatches d ty h
  | _, _ => false

/-- The block identity in vlean-hash/src/lib.rs::block_address consists of its
universe and parameter counts, ordered formers, and each former's ordered
constructors. Former and constructor records supply their names and terms.
A member's position selects its role and ordinals. Admission checks the
recursor type and its equations separately. The circuit's address of a public
member also binds the block's interfaces, including recursor types, equations,
field counts and elimination flags (rule/inductive.rs:362–378,
vlean-hash/src/inductive.rs:35–38); this identity does not. -/
def blockMatches (h : History) (b : Block) : Bool := Id.run do
  let [m] := b.members | return false
  let some id := (familyRecord m.former.name).orElse (fun _ => generatedFamilies.lookup m.former.name)
    | return false
  -- Only the former is a block-local reference. Dependencies outside the
  -- block must already have authenticated names, including non-role entries.
  let localNames := fun i => if i = m.former.index then some m.former.name else h i
  let matchesEntry := fun c (n,t) => matchesType localNames c b.numUniverses ⟨n,id.levelParams,t⟩
  return id.numParams == b.numParams && matchesEntry m.former id.former &&
    id.constructors.length == m.ctors.length &&
    (m.ctors.zip id.constructors).all (fun (c,entry) => matchesEntry c.toConstant entry)

def roles (h : History) : Roles := fun b pos => do
  let e ← match pos with
    | .former i => b.members[i]?.map (·.former)
    | .ctor i j => (← b.members[i]?).ctors[j]?.map (·.toConstant)
    | .recursor i => b.members[i]?.map (·.recursor)
  if !blockMatches h b || !protectedNames.contains e.name then none else
    let n := e.name
    let pins := [StringPin.stringType, .listNil, .listCons, .charType]
    some { natAddress := n == ConLeche.natName,
           natCtorAddress := if n == ConLeche.natZeroName then some false else
             if n == ConLeche.natSuccName then some true else none,
           natOpClass := if n == ConLeche.natSuccName then 15 else 0,
           boolCtorAddress := if n == ConLeche.boolTrueName then some true else
             if n == ConLeche.boolFalseName then some false else none,
           stringAddress := pins.find? fun p => n == stringName p }

end VLean.Core.Admission.Reserved
