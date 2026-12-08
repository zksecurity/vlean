/-
The public records and publication of a nested block. The planned public
certificate validates these records directly. The current Rust nested
implementation reaches the same interface through a private mutual block;
that private compilation is not part of this data definition.
-/
import Spec.Rules.Families.Block

set_option autoImplicit false
namespace VLean.Core.Families.Nested

structure SourceMember where
  former : Constant
  numIndices : Nat
  ctors : List Constant

structure SourceGroup where
  numParams : Nat
  numUniverses : Nat
  members : List SourceMember
  recursive : Bool

def SourceGroup.ofBlock (b : Block) : SourceGroup :=
  ⟨b.numParams, b.numUniverses,
    b.members.map fun m => ⟨m.former, m.numIndices, m.ctors.map (·.toConstant)⟩,
    b.recursive⟩

structure RuleRecord where
  ctor : Nat
  numFields : Nat
  rhs : Expr

structure RecursorRecord where
  constant : Constant
  numIndices : Nat
  rules : List RuleRecord

structure PublicBlock where
  original : Block
  auxiliary : List RecursorRecord

def PublicBlock.recursors (p : PublicBlock) : List RecursorRecord :=
  (p.original.members.map fun m =>
    ⟨m.recursor, m.numIndices, m.ctors.map fun k => ⟨k.index,k.numFields,k.rhs⟩⟩) ++ p.auxiliary

def PublicBlock.recPrefix (p : PublicBlock) : Nat :=
  p.original.numParams + p.recursors.length + (p.recursors.map (·.rules.length)).sum

def PublicBlock.constants (p : PublicBlock) : List Constant :=
  p.original.entries.map (·.constant) ++ p.auxiliary.map (·.constant)

-- rule/nested/publish.rs:251–264,330–416. Auxiliaries contribute only
-- recursors. The earlier stage sets their slot observations but gives no type.
def PublicBlock.auxTypes (p : PublicBlock) (Γ : Context) (typed : Bool) : Context :=
  let find (i : Nat) := p.auxiliary.find? fun r => r.constant.index == i
  let column {A : Type} (old : Nat → A) (field : RecursorRecord → A) (i : Nat) :=
    ((find i).map field).getD (old i)
  let u := p.original.numUniverses + p.original.large.toNat
  ({ Γ.1 with
     kind := column Γ.1.kind fun _ => .recursorSlot
     slotType := column Γ.1.slotType (·.constant.type)
     slotPrivate := column Γ.1.slotPrivate fun _ => false
     eliminator := column Γ.1.eliminator fun _ => true
     natOpClass := column Γ.1.natOpClass fun _ => 0
     natAddress := column Γ.1.natAddress fun _ => false
     natCtorAddress := column Γ.1.natCtorAddress fun _ => none
     boolCtorAddress := column Γ.1.boolCtorAddress fun _ => none
     stringAddress := column Γ.1.stringAddress fun _ => none
     eagerReduce := column Γ.1.eagerReduce fun _ => false
     quotAddress := column Γ.1.quotAddress fun _ => none
     constType := fun i n t q => Γ.1.constType i n t q ∨
       typed = true ∧ ∃ a ∈ p.auxiliary, a.constant.index = i ∧ n = u ∧ t = a.constant.type },
   { Γ.2 with
     universeCount := column Γ.2.universeCount fun _ => u
     isInd := column Γ.2.isInd fun _ => false })

def PublicBlock.columns (p : PublicBlock) (before : Context) (roles : Roles) : Context :=
  p.auxTypes (withColumns before p.original roles) false

def PublicBlock.staged (p : PublicBlock) (before : Context) (roles : Roles) : Context :=
  p.auxTypes (withTypes before p.original roles p.original.entries) true

-- rule/nested/publish.rs:265–521. Keep the ordinary public former and
-- constructor facts, but replace the ordinary block's recursor prefix.
def PublicBlock.published (p : PublicBlock) (before : Context) (roles : Roles) : Context :=
  let Γ := p.auxTypes (Families.published roles before p.original) true
  ({ Γ.1 with recData := fun i pre ni q => before.1.recData i pre ni q ∨
      ∃ r ∈ p.recursors, r.constant.index = i ∧ pre = p.recPrefix ∧ ni = r.numIndices },
   { Γ.2 with recItem := fun i j nf k rhs => before.2.recItem i j nf k rhs ∨
      ∃ r ∈ p.recursors, ∃ item, r.rules[j]? = some item ∧
        r.constant.index = i ∧ nf = item.numFields ∧ k = item.ctor ∧ rhs = item.rhs })

def fieldPiSpine : Expr → List Expr × Expr
  | .pi A body => let (ds,result) := fieldPiSpine body; (A :: ds,result)
  | e => ([],e)

end VLean.Core.Families.Nested
