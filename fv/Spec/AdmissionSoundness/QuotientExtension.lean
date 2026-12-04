/-
Quotient slot columns mirror store.rs:26–28,316–347 and rule/quotient.rs:20–42
at c192d6dd. The earlier slots and expression privacy observations are supplied
by the incoming prefix. ExprPrivate is a property of a stored expression, and
a package admission only publishes slot facts.
-/
import Spec.AdmissionSoundness.Quotient
import Spec.AdmissionSoundness.ModelledPrefix

set_option autoImplicit false
namespace VLean.AdmissionSoundness.QuotientPackage
open VLean.AdmissionRules VLean.Core

-- The four new slot identifiers are distinct because their stored kinds differ.
def memberAt (slot : Part → Cell) (c : Nat) : Option Part :=
  [Part.former,.ctor,.lift,.ind].find? (fun k => (slot k).val == c)

def memberKind : Part → SlotKind
  | .former => .other | .ctor => .quotMkSlot | .lift => .quotLiftSlot | .ind => .quotIndSlot

def memberPin : Part → Option QuotPin
  | .former => none | .ctor => some .mk | .lift => some .lift | .ind => some .ind

-- The address and kind columns at a new slot describe the real package member.
-- Each admission adds one type publication. The rows publish no ConstValue or RecData.
def extendSource (base : Environment) (s : Store) (slot : Part → Cell) : Environment :=
  let atSlot := memberAt slot
  { base with
    kind := fun c => (atSlot c).elim (base.kind c) memberKind
    natOpClass := fun c => (atSlot c).elim (base.natOpClass c) (fun _ => 0)
    eliminator := fun c => (atSlot c).elim (base.eliminator c) (fun k => k == .lift || k == .ind)
    eagerReduce := fun c => (atSlot c).elim (base.eagerReduce c) (fun _ => false)
    natAddress := fun c => (atSlot c).elim (base.natAddress c) (fun _ => false)
    natCtorAddress := fun c => (atSlot c).elim (base.natCtorAddress c) (fun _ => none)
    boolCtorAddress := fun c => (atSlot c).elim (base.boolCtorAddress c) (fun _ => none)
    stringAddress := fun c => (atSlot c).elim (base.stringAddress c) (fun _ => none)
    quotAddress := fun c => (atSlot c).elim (base.quotAddress c) memberPin
    slotType := fun c => (atSlot c).elim (base.slotType c) (fun k => s.term (s.slot (slot k)).ty)
    slotPrivate := fun c => (atSlot c).elim (base.slotPrivate c) (fun _ => false)
    constType := fun c u t r => base.constType c u t r ∨
      ∃ k, (slot k).val = c ∧ (s.slot (slot k)).u.val = u ∧
        s.term (s.slot (slot k)).ty = t ∧ (s.slot (slot k)).rank.val = r }

-- Quotient rows have no family-table publications. Slot.u and the IND kind test
-- are total store observations, including at the four new slots.
def extendTables (ds : RecursorRows.Declarations) (s : Store) (slot : Part → Cell) :
    RecursorRows.Declarations :=
  { ds with
    universeCount := fun c => (memberAt slot c).elim (ds.universeCount c) (fun k => (s.slot (slot k)).u.val)
    isInd := fun c => (memberAt slot c).elim (ds.isInd c) (fun _ => false) }

end VLean.AdmissionSoundness.QuotientPackage
