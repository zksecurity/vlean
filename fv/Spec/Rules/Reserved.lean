/- The four protected point definitions covered by term admission soundness have closed
signatures in Lean 4.36.0. verify.py compares each complete record with every
occurrence in the reference exports under tests/lean. Universe parameters are positional.
A prior index receives a canonical name after its declaration identity matches. -/
import Spec.Rules.PointDeclarations
import Spec.Rules.NamedSyntax

set_option autoImplicit false
namespace VLean.Core.Admission.Reserved
open CoreSoundness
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
  else none

-- Unknown indices and out-of-range universe parameters translate to .anonymous.
-- Such a reference cannot match the type or body of any reserved record above.
private def namedTerm (h : History) (ps : List ConLeche.Name) (e : Expr) :=
  term ⟨fun i => (h i).getD .anonymous,fun i => ps[i]?.getD .anonymous⟩ id e

-- Compare the declared name, the arity and the type with positional universe parameters.
private def matchesType (h : History) (d : Point) (cv : ConLeche.ConstantVal) :=
  d.name == cv.name && d.universes == cv.levelParams.length && namedTerm h cv.levelParams d.type == cv.type

def pointMatches (h : History) (d : Point) : Bool :=
  let ty := matchesType h d
  match record d.name, d.value with
  | some (.axiomDecl cv), .axiomDecl | some (.thmDecl cv _), .theoremDecl _ => ty cv
  | some (.defnDecl cv rhs _), .definition v | some (.opaqueDecl cv rhs), .opaqueDecl v =>
    ty cv && namedTerm h cv.levelParams v == rhs
  | _, _ => false

end VLean.Core.Admission.Reserved
