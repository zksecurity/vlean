import Spec.CoreSoundness.RecursiveRecursor

set_option autoImplicit false

namespace VLean.CoreSoundness.Locality
open VLean.Core
open VLean.Core.Recursive (Fact)

-- store.rs expression_air and composite: a projection inherits only its target's set.
def Kept (keep : Nat → Prop) : Expr → Prop
  | .const c _ => keep c
  | .fvar _ t | .proj _ _ t => Kept keep t
  | .app a b | .lam a b | .pi a b => Kept keep a ∧ Kept keep b
  | .letE t v b => Kept keep t ∧ Kept keep v ∧ Kept keep b
  | .bvar _ | .sort _ | .natLit _ | .strLit _ => True

def Subjects (keep : Nat → Prop) : Fact → Prop
  | .red a _ | .check a _ | .infer a _ | .natSafe a _ | .normal a _ | .stuck a _ => Kept keep a
  | .defeq a b _ => Kept keep a ∧ Kept keep b
  | .expansion _ _ => True

def Output (keep : Nat → Prop) : Fact → Prop
  | .red _ b | .check _ b | .infer _ b | .natSafe _ b | .expansion _ b => Kept keep b
  | .defeq .. | .normal .. | .stuck .. => True

-- Restriction of the available declaration buses within a fixed validated store.
-- Total observations such as Slot.kind, Slot.u and ExprPrivate are store columns,
-- not publications. This is the same distinction made by admission's source s prior.
def source (s : Environment) (available : Nat → Prop) : Environment :=
  { s with
    constType := fun c n t p => available c ∧ s.constType c n t p
    constValue := fun c v p => available c ∧ s.constValue c v p
    recData := fun c np ni p => available c ∧ s.recData c np ni p }

def tables (ds : RecursorRows.Declarations) (available : Nat → Prop) : RecursorRows.Declarations :=
  { ds with
    ctorOf := fun k c j => available k ∧ available c ∧ ds.ctorOf k c j
    indData := fun c np ni nc rf => available c ∧ ds.indData c np ni nc rf
    ctorData := fun k np nf q => available k ∧ ds.ctorData k np nf q
    recK := fun r n p => available r ∧ ds.recK r n p
    recItem := fun r j nf k rhs => available r ∧ available k ∧ ds.recItem r j nf k rhs }

-- A literal or a comparison result can name these slots without a constant in its input.
-- added: at an implicit pinned ConstType read, compare the pinned slot's axiom
-- set to the empty set, as quotient admission does. Purely explicit constant
-- reads, including a binary primitive's own head, need no such check.
def ImplicitPin (s : Environment) (c n : Nat) : Prop :=
  (n = 0 ∧ (s.natAddress c = true ∨ (∃ b, s.natCtorAddress c = some b) ∨
    (∃ b, s.boolCtorAddress c = some b) ∨ s.stringAddress c = some .stringType ∨
    s.stringAddress c = some .ofList ∨ s.stringAddress c = some .charType ∨
    s.stringAddress c = some .charOfNat)) ∨
  (n = 1 ∧ (s.stringAddress c = some .listNil ∨ s.stringAddress c = some .listCons))

-- An eligible slot exposes its literal address. The mask preserves all ranked
-- publications and all other store fields. rowSource also exposes the two
-- address-tested operands already present in the node's subject.
def pinSource (s : Environment) (eligible : Nat → Bool) : Environment :=
  { s with
    natAddress := fun c => eligible c && s.natAddress c
    natCtorAddress := fun c => if eligible c then s.natCtorAddress c else none
    boolCtorAddress := fun c => if eligible c then s.boolCtorAddress c else none
    stringAddress := fun c => if eligible c then s.stringAddress c else none }

structure ClosedBase (s : Environment) (keep : Nat → Prop) : Prop where
  -- Point admission includes the type and the published value in the declaration set.
  type : ∀ c n t p, keep c → s.constType c n t p → Kept keep t
  value : ∀ c v p, keep c → s.constValue c v p → Kept keep v
  -- Source-wide, including unused typed pins. Per-read checks give this property
  -- on pinSource for pinLocality when eligibility means the actual set is empty.
  pinned : ∀ c n t p, ImplicitPin s c n → s.constType c n t p → keep c

structure Closed (s : Environment) (ds : RecursorRows.Declarations) (keep : Nat → Prop) : Prop
    extends ClosedBase s keep where
  -- Members published within one block share its set. A cross-layer constructor
  -- link also needs agreement of the two sets for the set-inclusion slice.
  family : ∀ k c j, ds.ctorOf k c j → (keep k ↔ keep c)
  -- A family block checks each rule body against its block set. The current
  -- import opening leaves containment of the imported body as an obligation.
  rhs : ∀ r j nf k body, keep r → ds.recItem r j nf k body → Kept keep body

-- These two address tests recognize an explicit operand. The source expression of
-- successor packing contains Nat.succ, and the right operand of string comparison
-- contains String.ofList. Their presence already follows from the subjects.
def explicitPin : Fact → Option Nat
  | .red (.app (.const c []) _) (.natLit _) => some c
  | .defeq (.strLit _) (.app (.const c []) _) _ => some c
  | _ => none

def rowSource (s : Environment) (eligible : Nat → Bool) (f : Fact) : Environment :=
  pinSource s (fun c => eligible c || explicitPin f == some c)

-- Reuse the full shared circuit schema, checking emptiness only for the implicitly
-- selected pins. The rank, the constant's ordinary type/value and the output
-- comparison mode still come from the original row.
abbrev PinTree (checked : Bool) (s : Environment) (ds : RecursorRows.Declarations)
    (eligible : Nat → Bool) : Fact → Prop :=
  Core.Recursive.Derivation fun inputs f =>
    let localSource := rowSource s eligible f
    let conditions := if checked then Recursive.checkedFull localSource ds inputs else Core.Recursive.transcribedFull
    Core.Recursive.FullRowWith conditions localSource ds inputs f

end VLean.CoreSoundness.Locality
