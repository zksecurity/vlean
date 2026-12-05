/- Ordinary admission compares the type and, when present, the body in the
preceding context. Only a transparent definition publishes its body.
These are the term premises of Rule::admission in rule.rs at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845. -/
import Spec.Rules.Judgments
import Spec.Rules.ReservedNames

set_option autoImplicit false
namespace VLean.Core.Admission
abbrev Context := Environment × RecursorRows.Declarations

def Closed (n : Nat) (t : Expr) : Prop := t.fvb = 0 ∧ t.lbr = 0 ∧ exprLpb t ≤ n

def Converts (Γ : Context) (a b : Expr) : Prop :=
  a = b ∨ DefEq Γ.1 Γ.2 a b false

def HasSort (Γ : Context) (t : Expr) (u : Level) : Prop :=
  ∃ a, Check Γ.1 Γ.2 t a ∧ (a = .sort u ∨ Red Γ.1 Γ.2 a (.sort u))

inductive PointValue where
  | axiomDecl
  | definition (body : Expr)
  | theoremDecl (proof : Expr)
  | opaqueDecl (body : Expr)

structure Point where
  index : Nat
  name : ConLeche.Name
  universes : Nat
  type : Expr
  value : PointValue

def PointValue.body? : PointValue → Option Expr
  | .axiomDecl => none
  | .definition e | .theoremDecl e | .opaqueDecl e => some e

def PointValue.published? : PointValue → Option Expr
  | .definition e => some e
  | _ => none

def PointValue.kind : PointValue → SlotKind
  | .axiomDecl => .axiomSlot
  | .definition _ => .definition
  | .theoremDecl _ => .theoremSlot
  | .opaqueDecl _ => .opaqueSlot

/-- Each admission step publishes a type for every index whose observations it sets.
Starting from the empty context, absence of that type makes the index fresh. -/
def Fresh (Γ : Context) (i : Nat) : Prop := ∀ n t q, ¬Γ.1.constType i n t q

def empty : Context := ({
  kind := fun _ => .other
  natOpClass := fun _ => 0
  eliminator := fun _ => false
  eagerReduce := fun _ => false
  constType := fun _ _ _ _ => False
  constValue := fun _ _ _ => False
  natAddress := fun _ => false
  natCtorAddress := fun _ => none
  boolCtorAddress := fun _ => none
  stringAddress := fun _ => none
  quotAddress := fun _ => none
  slotType := fun _ => .sort .zero
  slotPrivate := fun _ => false
  recData := fun _ _ _ _ => False }, RecursorRows.emptyDeclarations)

/-- The core interfaces accept every provider argument for a published term. -/
def publish (Γ : Context) (i n : Nat) (type : Expr) (value : Option Expr) (kind : SlotKind)
    (primitive : Nat) (eager elim : Bool) (stringPin : Option StringPin) (quotPin : Option QuotPin) : Context :=
  let update {α : Type} (x : α) (old : Nat → α) := fun c => if c = i then x else old c
  ({ Γ.1 with
    kind := update kind Γ.1.kind
    natOpClass := update primitive Γ.1.natOpClass
    eagerReduce := update eager Γ.1.eagerReduce
    eliminator := update elim Γ.1.eliminator
    stringAddress := update stringPin Γ.1.stringAddress
    quotAddress := update quotPin Γ.1.quotAddress
    slotType := update type Γ.1.slotType
    constType := fun c ar t p => Γ.1.constType c ar t p ∨ (c = i ∧ ar = n ∧ t = type)
    constValue := fun c v p => Γ.1.constValue c v p ∨ (c = i ∧ value = some v) },
   { Γ.2 with universeCount := update n Γ.2.universeCount })

-- The reserved binary primitive names in class order, starting at class 1.
def binaryNames : List ConLeche.Name := (List.range 14).map fun i => primitiveName (i+1)

def publishPoint (Γ : Context) (d : Point) : Context :=
  let primitive := (binaryNames.idxOf? d.name).map (·+1)
  let pin := if d.name = ConLeche.stringOfListName then some StringPin.ofList
    else if d.name = ConLeche.charOfNatName then some StringPin.charOfNat else none
  publish Γ d.index d.universes d.type d.value.published? d.value.kind
    (primitive.getD 0) (d.name == ConLeche.eagerReduceName) false pin none

/-- The caller resolves the complete reserved declaration against the history. -/
inductive PointStep (reserved : Point → Prop) (before : Context) (d : Point) : Context → Prop
  | admit (fresh : Fresh before d.index) (authentic : reserved d) (closed : Closed d.universes d.type)
      (u : Level) (formation : HasSort before d.type u)
      (body : ∀ v, d.value.body? = some v → Closed d.universes v ∧
        ∃ inferred, Check before.1 before.2 v inferred ∧ Converts before inferred d.type)
      (prop : ∀ proof, d.value = .theoremDecl proof → u.isZero = true) :
      PointStep reserved before d (publishPoint before d)

end VLean.Core.Admission
