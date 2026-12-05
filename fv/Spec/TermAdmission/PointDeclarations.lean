/- Ordinary admission compares the type and, when present, the body in the
preceding context. Only a transparent definition publishes its body.
The adm-axiom, adm-def, adm-thm and adm-opaque cases mirror the term
premises of Rule::admission in rule.rs at e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845. -/
import Spec.Rules.Judgments
import Spec.CoreSoundness.ReservedNames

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

/-- Each admission step publishes a type for every index whose slot fields it sets.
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

/-- Publish the type at every provider and the body only for a definition.
No admitted point sets an arithmetic class, string pin or eliminator flag.
The reserved-name premise rejects all spellings that would set those fields. -/
def publishPoint (Γ : Context) (d : Point) : Context :=
  let update {α : Type} (x : α) (old : Nat → α) := fun c => if c = d.index then x else old c
  ({ Γ.1 with
    kind := update d.value.kind Γ.1.kind
    natOpClass := update 0 Γ.1.natOpClass
    eagerReduce := update (d.name == ConLeche.eagerReduceName) Γ.1.eagerReduce
    eliminator := update false Γ.1.eliminator
    stringAddress := update none Γ.1.stringAddress
    quotAddress := update none Γ.1.quotAddress
    slotType := update d.type Γ.1.slotType
    constType := fun c ar t p => Γ.1.constType c ar t p ∨ (c = d.index ∧ ar = d.universes ∧ t = d.type)
    constValue := fun c v p => Γ.1.constValue c v p ∨ (c = d.index ∧ d.value.published? = some v) },
   { Γ.2 with universeCount := update d.universes Γ.2.universeCount })

end VLean.Core.Admission
