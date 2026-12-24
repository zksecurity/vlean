import Proof.K.Slot.Bounds
import Proof.K.Slot.Closure
import Proof.K.Point.Admission
import Proof.K.Derivation

/-! Closure of the type and proof of a theorem admission. AIR 203 reads its
slot at columns 30–53: the universe count is column 32, the type index 33,
the proof index 34 and the value flag 35. -/

set_option autoImplicit false
namespace VLean.K.Slot

open Swirl

/-- The type and the proof of the slot read by a theorem row have closed
unit Expr records. The row's own constraint gives the value flag. -/
theorem theorem_slot_closure {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {r : Frame} {events boundary : List Event}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (bounds : Range.LookupBounds events)
    (slot : ((7, L.cols r.cur 30 24), (1 : F)) ∈ events) (hasValue : cell r.cur 35 = 1) :
    ClosedRecord events (cell r.cur 33) (cell r.cur 32) ∧
    ClosedRecord events (cell r.cur 34) (cell r.cur 32) := by
  have sent : ((7, cell r.cur 30 :: cell r.cur 31 :: cell r.cur 32 :: cell r.cur 33 ::
      cell r.cur 34 :: cell r.cur 35 :: L.cols r.cur 36 18), (1 : F)) ∈ events := slot
  obtain ⟨type, value⟩ :=
    closure_of_lookup decoded checked evaluation balanced boundaryBus bounds sent
  exact ⟨type, value hasValue⟩

/-- Under a reading of the expression store, each term decoded from the type
index or from the proof index is closed below the slot's universe count. -/
theorem theorem_slot_closed {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {r : Frame} {events boundary : List Event}
    {decodes : F → VLean.Expr → Prop}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (bounds : Range.LookupBounds events)
    (reading : ExprReading events decodes)
    (slot : ((7, L.cols r.cur 30 24), (1 : F)) ∈ events) (hasValue : cell r.cur 35 = 1) :
    (∀ e, decodes (cell r.cur 33) e → Core.Families.Closed (cell r.cur 32).val e) ∧
    (∀ e, decodes (cell r.cur 34) e → Core.Families.Closed (cell r.cur 32).val e) := by
  obtain ⟨type, value⟩ := theorem_slot_closure decoded checked evaluation balanced
    boundaryBus bounds slot hasValue
  exact ⟨fun _ term => type.closed reading term, fun _ term => value.closed reading term⟩

/-- A count read as a field element is at most the count. -/
theorem closed_of_count {count : Nat} {universes : F} {e : VLean.Expr}
    (read : universes = ofNat count) (closed : Core.Families.Closed universes.val e) :
    Core.Families.Closed count e := by
  have le : universes.val ≤ count := by
    rw [read]
    exact Nat.mod_le _ _
  exact ⟨closed.1, closed.2.1, Nat.le_trans closed.2.2 le⟩

#print axioms theorem_slot_closure
#print axioms theorem_slot_closed
#print axioms closed_of_count

end VLean.K.Slot

namespace VLean.K.Point

open Swirl EndToEnd

/-- Closure of the type and proof of a theorem admission for the candidate K
key, in any evaluation whose boundary holds only compression events. The
range bounds come from the same balance. -/
theorem TheoremAdmissionRequests.slot_closed {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {r : Frame} {events boundary : List Event} {decodes : F → VLean.Expr → Prop}
    (requests : TheoremAdmissionRequests r events)
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Slot.checkInventory key = true)
    (providers : Range.providersMatch key = true) (routing : Range.routingMatches key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (reading : Slot.ExprReading events decodes) (hasValue : cell r.cur 35 = 1) :
    (∀ e, decodes (cell r.cur 33) e → Core.Families.Closed (cell r.cur 32).val e) ∧
    (∀ e, decodes (cell r.cur 34) e → Core.Families.Closed (cell r.cur 32).val e) :=
  have layout := (Generated.decodeCheckedKernel_iff.mp decoded).1
  Slot.theorem_slot_closed layout checked evaluation balanced boundaryBus
    (Slot.lookupBounds_of_boundary layout providers routing evaluation balanced boundaryBus)
    reading requests.slot hasValue

/-- The same closure in a checked batch, whose boundary is its list of
compression providers. -/
theorem TheoremAdmissionRequests.slot_closed_of_batch {key : OracleCircuit}
    {params : Array F} {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness}
    {imports exports : Digest} {events : List Event} {trace : Trace} {r : Frame}
    {decodes : F → VLean.Expr → Prop}
    (requests : TheoremAdmissionRequests r events)
    (check : KeyChecks key) (checked : Slot.checkInventory key = true)
    (providers : Range.providersMatch key = true) (routing : Range.routingMatches key = true)
    (batch : CheckedBatch key params p seen w imports exports events trace)
    (reading : Slot.ExprReading events decodes) (hasValue : cell r.cur 35 = 1) :
    (∀ e, decodes (cell r.cur 33) e → Core.Families.Closed (cell r.cur 32).val e) ∧
    (∀ e, decodes (cell r.cur 34) e → Core.Families.Closed (cell r.cur 32).val e) := by
  refine requests.slot_closed check.decoded checked providers routing batch.evaluation
    batch.balance ?_ reading hasValue
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  simp [providerEvent, check.compressBus]

#print axioms TheoremAdmissionRequests.slot_closed
#print axioms TheoremAdmissionRequests.slot_closed_of_batch

end VLean.K.Point
