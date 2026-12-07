/- The public input uses the declared constant names and positional universe
names. For a total index lookup, an undeclared index gets a numeric name
above the history's declared numeric names. -/
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

def universeNames (arity : Nat) : List ConLeche.Name :=
  (List.range arity).map (ConLeche.Name.num .anonymous)

def inputNameBase (history : List Declaration) : Nat :=
  let entries := history.flatMap Declaration.constants
  1 + (entries.map fun e => match e.2 with
    | .num .anonymous j => j
    | _ => 0).sum

def inputNames (history : List Declaration) : Names :=
  let entries := history.flatMap Declaration.constants
  ⟨fun i => (entries.lookup i).getD (.num .anonymous (inputNameBase history + i)),
    ConLeche.Name.num .anonymous⟩

def inputValue (names : Names) (name : ConLeche.Name) (arity : Nat)
    (type : Expr) : ConLeche.ConstantVal :=
  let ps := universeNames arity
  ⟨name, ps, term (declarationNames names ps) id type⟩

def inputPoint (names : Names) (p : Point) : ConLeche.Declaration :=
  let cv := inputValue names p.name p.universes p.type
  let tr := term (declarationNames names cv.levelParams) id
  match p.value with
  | .axiomDecl => .axiomDecl cv
  | .definition value => .defnDecl cv (tr value) .abbrev
  | .theoremDecl proof => .thmDecl cv (tr proof)
  | .opaqueDecl value => .opaqueDecl cv (tr value)

def inputQuotient (names : Names) (q : QuotientEntry) : ConLeche.Declaration :=
  let arity := if q.part = .lift then 2 else 1
  let type := QuotientPackage.template q.eqIndex q.former q.ctor q.part
  .quotDecl q.quotKind (inputValue names (QuotientPackage.memberName q.part) arity type)

def inputFamily (names : Names) (b : Families.Block) : ConLeche.Declaration :=
  let val (arity : Nat) (c : Families.Constant) := inputValue names c.name arity c.type
  let all := b.members.map (·.former.name)
  let formers := b.members.map fun m =>
    ConLeche.ConstantInfo.indInfo (val b.numUniverses m.former)
      { all, nparams := b.numParams, nIdx := m.numIndices, eta := m.eta b,
        ctors := m.ctors.map (·.name) }
  let ctors := b.members.flatMap fun m =>
    m.ctors.map fun c =>
      ConLeche.ConstantInfo.ctorInfo (val b.numUniverses c.toConstant)
        b.numParams c.numFields m.former.name
  let recs := b.members.map fun m =>
    let cv := val (b.numUniverses + b.large.toNat) m.recursor
    let rules := m.ctors.map fun c =>
      { ctor := c.name, nfields := c.numFields, fire := .plain,
        rhs := term (declarationNames names cv.levelParams) id c.rhs : ConLeche.RecRule }
    ConLeche.ConstantInfo.recInfo cv (b.recPrefix + m.numIndices) b.recPrefix m.isK rules
  .indDecl (formers ++ ctors ++ recs) b.numParams

/-- The nested public stream omits the private mutual block. An auxiliary
rule names the constructor it reuses from the earlier container. -/
def inputNested (names : Names) (p : Families.Nested.PublicBlock) : ConLeche.Declaration :=
  let b := p.original
  let val (arity : Nat) (c : Families.Constant) := inputValue names c.name arity c.type
  let all := b.members.map (·.former.name)
  let formers := b.members.map fun m =>
    ConLeche.ConstantInfo.indInfo (val b.numUniverses m.former)
      { all, nparams := b.numParams, nIdx := m.numIndices, eta := m.eta b,
        ctors := m.ctors.map (·.name) }
  let ctors := b.members.flatMap fun m =>
    m.ctors.map fun c =>
      ConLeche.ConstantInfo.ctorInfo (val b.numUniverses c.toConstant)
        b.numParams c.numFields m.former.name
  let recs := p.recursors.map fun r =>
    let cv := val (b.numUniverses + b.large.toNat) r.constant
    let rules := r.rules.map fun row =>
      { ctor := names.constant row.ctor, nfields := row.numFields, fire := .plain,
        rhs := term (declarationNames names cv.levelParams) id row.rhs : ConLeche.RecRule }
    ConLeche.ConstantInfo.recInfo cv (p.recPrefix + r.numIndices) p.recPrefix false rules
  .indDecl (formers ++ ctors ++ recs) b.numParams

/-- The declaration stream in admission order, oldest first. -/
def translate (history : List Declaration) : List ConLeche.Declaration :=
  let names := inputNames history
  history.reverse.map fun d => match d with
    | .point p => inputPoint names p
    | .quotient q => inputQuotient names q
    | .family b => inputFamily names b
    | .nested p => inputNested names p

end VLean.TermAdmission
