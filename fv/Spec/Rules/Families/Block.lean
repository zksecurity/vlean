/-
A direct inductive declaration, in the order used by rule/family.rs and
rule/inductive.rs at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845. Constant occurrences in Expr use the index.
The declared name is part of the declaration's identity. Constructor order
also orders the recursor equations, one equation per constructor.
-/
import Spec.Rules.Judgments
import ConLeche.Kernel.Name

set_option autoImplicit false
namespace VLean.Core.Families

structure Constant where
  index : Nat
  name : ConLeche.Name
  type : Expr

structure Constructor extends Constant where
  numFields : Nat
  rhs : Expr

structure Member where
  former : Constant
  numIndices : Nat
  ctors : List Constructor
  recursor : Constant
  isK : Bool

structure Block where
  numUniverses : Nat
  numParams : Nat
  members : List Member
  recursive : Bool
  large : Bool

def Member.eta (m : Member) (b : Block) : Bool :=
  m.numIndices == 0 && m.ctors.length == 1 && !b.recursive

inductive Position where
  | former (member : Nat)
  | ctor (member ordinal : Nat)
  | recursor (member : Nat)

-- The reserved declaration module supplies this assignment by comparing
-- the full block and selecting a member of it. Eq is identified by its name.
structure ReservedRole where
  name : ConLeche.Name
  natAddress : Bool := false
  natCtorAddress : Option Bool := none
  boolCtorAddress : Option Bool := none
  stringAddress : Option StringPin := none
  natOpClass : Nat := 0

abbrev Roles := Block → Position → Option ReservedRole
abbrev Context := Environment × RecursorRows.Declarations

structure Entry where
  constant : Constant
  position : Position
  universes : Nat

def Block.formers (b : Block) : List Entry :=
  b.members.zipIdx.map fun (m,i) => ⟨m.former,.former i,b.numUniverses⟩

def Block.constructors (b : Block) : List Entry :=
  b.members.zipIdx.flatMap fun (m,i) =>
    m.ctors.zipIdx.map fun (c,k) => ⟨c.toConstant,.ctor i k,b.numUniverses⟩

def Block.recursors (b : Block) : List Entry :=
  b.members.zipIdx.map fun (m,i) => ⟨m.recursor,.recursor i,b.numUniverses+b.large.toNat⟩

def Block.entries (b : Block) := b.formers ++ b.constructors ++ b.recursors

def Block.recPrefix (b : Block) := b.numParams + b.members.length + b.constructors.length

private def Entry.kind (e : Entry) : SlotKind :=
  match e.position with
  | .former _ => .other
  | .ctor .. => .ctorSlot
  | .recursor _ => .recursorSlot

-- Slot classifications and address observations exist throughout the
-- declaration. Only a stage's typed entries are available as premises.
def withTypes (base : Context) (b : Block) (roles : Roles) (entries : List Entry) : Context :=
  let atKey (c : Nat) := b.entries.find? fun e => e.constant.index == c
  let column {α : Type} (old : Nat → α) (value : Entry → α) (c : Nat) :=
    ((atKey c).map value).getD (old c)
  let role (e : Entry) := roles b e.position
  let s := base.1
  let ds := base.2
  ({ s with
    kind := column s.kind Entry.kind
    constType := fun c n t q => s.constType c n t q ∨
      ∃ e ∈ entries, e.constant.index = c ∧ e.universes = n ∧ e.constant.type = t
    slotType := column s.slotType (·.constant.type)
    slotPrivate := column s.slotPrivate fun _ => false
    eliminator := column s.eliminator fun e => match e.position with | .recursor _ => true | _ => false
    natOpClass := column s.natOpClass fun e => ((role e).map (·.natOpClass)).getD 0
    natAddress := column s.natAddress fun e => ((role e).map (·.natAddress)).getD false
    natCtorAddress := column s.natCtorAddress fun e => (role e).bind (·.natCtorAddress)
    boolCtorAddress := column s.boolCtorAddress fun e => (role e).bind (·.boolCtorAddress)
    stringAddress := column s.stringAddress fun e => (role e).bind (·.stringAddress)
    eagerReduce := column s.eagerReduce fun _ => false
    quotAddress := column s.quotAddress fun _ => none },
   { ds with
    universeCount := column ds.universeCount (·.universes)
    isInd := column ds.isInd fun e => match e.position with | .former _ => true | _ => false })

-- Formation sees the block's fixed observations but keeps the prefix's
-- type facts until the staged checks publish the new ones.
def withColumns (base : Context) (b : Block) (roles : Roles) : Context :=
  let fixed := withTypes base b roles []
  ({ fixed.1 with constType := base.1.constType },fixed.2)

def published (roles : Roles) (base : Context) (b : Block) : Context :=
  let (s, ds) := withTypes base b roles b.entries
  ({ s with recData := fun c p i q => s.recData c p i q ∨
      ∃ m ∈ b.members, m.recursor.index = c ∧ p = b.recPrefix ∧ i = m.numIndices },
   { ds with
     indData := fun c p i nc r => ds.indData c p i nc r ∨
       ∃ m ∈ b.members, m.former.index = c ∧ p = b.numParams ∧ i = m.numIndices ∧
         nc = m.ctors.length ∧ r = b.recursive.toNat
     ctorOf := fun k c j => ds.ctorOf k c j ∨
       ∃ m ∈ b.members, ∃ d, m.ctors[j]? = some d ∧ m.former.index = c ∧ d.index = k
     ctorData := fun k p nf q => ds.ctorData k p nf q ∨
       ∃ m ∈ b.members, ∃ d ∈ m.ctors, d.index = k ∧ p = b.numParams ∧ nf = d.numFields
     recK := fun c p q => ds.recK c p q ∨
       ∃ m ∈ b.members, m.recursor.index = c ∧ m.isK = true ∧ p = b.numParams
     recItem := fun c j nf k rhs => ds.recItem c j nf k rhs ∨
       ∃ m ∈ b.members, ∃ d, m.ctors[j]? = some d ∧ m.recursor.index = c ∧
         d.index = k ∧ nf = d.numFields ∧ rhs = d.rhs })

end VLean.Core.Families
