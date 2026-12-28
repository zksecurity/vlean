import Proof.EndToEnd.Readback.Fixed.Member.Pins
import Proof.EndToEnd.Readback.Fixed.Member.Table
import Proof.EndToEnd.Readback.Names
import Proof.K.History.Installation

/-! A family member with a fixed name has a pinned address.

The interface behind a member address holds the name digest of the slot. If
the consumer uses the address, this digest is the hash of the name that the
consumer gives to it. The setup computed the same hash for each reserved name.
So a slot with a reserved name holds the name pin, and the constraints of the
slot table then force the address pin. The argument applies to the 36 reserved
names, and the fixed names are among them. -/

set_option autoImplicit false
namespace VLean.K.Slot.Reserved
open Swirl J0 Expressions
open private valid_of_read from Proof.K.Slot.Reserved

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

/-- `address_of_request_of_setup` from the pin table alone. The address is the
one that the readers of the batch give to the slot. -/
theorem address_of_pin (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (pins : Pins params) {id : F} {tail : List F} {i : Nat}
    (hi : i < pinCount) (sent : ((7, id :: tail), (1 : F)) ∈ events)
    (named : (tail.drop 7).take 8 = namePin params i) :
    tail.drop 15 = addressPin params i := by
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨s, t, j, bus, found⟩ := Stores.lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance ext (by decide : 7 ∈ Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [Stores.Store.bus] at bus ⊢
  subst s
  obtain ⟨pv, valid⟩ := valid_of_read batch checked found
  rw [found.fieldsEq] at named ⊢
  exact (valid.address_and_public pins hi named).1

end VLean.K.Slot.Reserved

namespace VLean.EndToEnd
open Swirl Core.Admission TermAdmission
open Encoder (Spelled addressName)
open K.History (Assignment Layout Batch)
open K.History.Reuse (Stored Placed Placements)
open K.Slot.Reserved (addressPin namePin)

theorem fixed_protected : ∀ n ∈ fixedNames, n ∈ Reserved.protectedNames := by decide

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {c : Claim} {d : J0.Digest}
  {ids : Assignment} {b : Batch key params log}

/-- The name digest of a family slot is the hash of the name that the consumer
gives to its address. The hash relation holds for each name, not only for a
reserved one. -/
theorem ContextAddress.slot_spelled (layout : Layout key) (setup : K.History.Setup params log)
    (checks : K.Slot.FamilyIds.Checks key) {id kind : F} {tail : List F}
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) (member : kind ∈ ([4, 5, 6] : List F))
    (context : ContextAddress log c (K.Address.read b.w.traces id)) :
    Spelled log (addressName log (K.Address.read b.w.traces id)) ((tail.drop 6).take 8) :=
  context.spelled setup.good (K.Slot.FamilyIds.slot_names b layout setup checks sent member).2

/-- A family slot has the pinned address if the consumer gives a reserved name
to its address. The name selects the pin. -/
theorem ContextAddress.slot_pin (layout : Layout key) (setup : K.History.Setup params log)
    (checks : K.Slot.FamilyIds.Checks key) (reserved : K.Slot.Reserved.checkInventory key = true)
    {id kind : F} {tail : List F}
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) (member : kind ∈ ([4, 5, 6] : List F))
    (context : ContextAddress log c (K.Address.read b.w.traces id)) {i : Pins.Index}
    (label : addressName log (K.Address.read b.w.traces id) = Pins.label i) :
    K.Address.read b.w.traces id = addressPin params i := by
  obtain ⟨_, replay⟩ := setup.replay
  have name := context.slot_spelled layout setup checks sent member
  rw [label] at name
  rw [K.Address.read_slot b.evaluated sent]
  exact K.Slot.Reserved.address_of_pin b.evaluated reserved setup.reserved i.isLt sent
    (name.unique setup.functional (Pins.spelled replay i))

/-- An address of the consumer with a reserved name is a pin if a batch stores
it as a family member. -/
theorem ContextAddress.stored_pin (layout : Layout key) (setup : K.History.Setup params log)
    (checks : K.Slot.FamilyIds.Checks key) (reserved : K.Slot.Reserved.checkInventory key = true)
    {u : Nat} {type : VLean.Expr} (stored : Stored b ids (ids.slot d) u type)
    (context : ContextAddress log c d) (locked : addressName log d ∈ Reserved.protectedNames) :
    ∃ i : Pins.Index, d = addressPin params i := by
  obtain ⟨id, _, _, _, _, _, _, _, _, member, _, sent, slot, _⟩ := stored
  obtain rfl : K.Address.read b.w.traces id = d := ids.distinct slot
  obtain ⟨i, label⟩ := Pins.protected_iff.mp locked
  exact ⟨i, context.slot_pin layout setup checks reserved sent member label⟩

/-- The same fact for a constant of a placed block. -/
theorem ContextAddress.placed_pin (layout : Layout key) (setup : K.History.Setup params log)
    (checks : K.Slot.FamilyIds.Checks key) (reserved : K.Slot.Reserved.checkInventory key = true)
    {p : Core.Families.Nested.PublicBlock} (placed : Placed b ids p)
    {x : Core.Families.Constant} (mem : x ∈ p.constants) (at_ : x.index = ids.slot d)
    (context : ContextAddress log c d) (locked : addressName log d ∈ Reserved.protectedNames) :
    ∃ i : Pins.Index, d = addressPin params i := by
  rcases List.mem_append.mp mem with orig | aux
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp orig
    exact context.stored_pin layout setup checks reserved (at_ ▸ placed.slots.entries e he) locked
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp aux
    exact context.stored_pin layout setup checks reserved (at_ ▸ placed.slots.auxiliary r hr) locked

/-- An ordinary or a nested block. The other declarations have no placement. -/
def IsBlock : Declaration → Prop
  | .family _ | .nested _ => True
  | .point _ | .quotient _ => False

/-- The same fact for a member of a block in a history with placements. -/
theorem ContextAddress.member_pin (layout : Layout key) (setup : K.History.Setup params log)
    (checks : K.Slot.FamilyIds.Checks key) (reserved : K.Slot.Reserved.checkInventory key = true)
    {ds : List Declaration} (placements : Placements key params log ids ds)
    {decl : Declaration} (mem : decl ∈ ds) (block : IsBlock decl)
    {n : ConLeche.Name} (at_ : (ids.slot d, n) ∈ decl.constants)
    (context : ContextAddress log c d) (locked : addressName log d ∈ Reserved.protectedNames) :
    ∃ i : Pins.Index, d = addressPin params i := by
  have attached := placements decl mem
  cases decl with
  | point | quotient => exact block.elim
  | family B =>
    obtain ⟨b, placed⟩ := attached
    obtain ⟨e, he, eq⟩ := List.mem_map.mp at_
    exact context.placed_pin layout setup checks reserved placed
      (List.mem_append_left _ (List.mem_map_of_mem he)) (congrArg Prod.fst eq) locked
  | nested p =>
    obtain ⟨b, placed⟩ := attached
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp at_
    exact context.placed_pin layout setup checks reserved placed hx (congrArg Prod.fst eq) locked

/-- The family case of the premise of `Pins.Named.fixed`, for one batch. -/
theorem ContextAddress.fixed_stored (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key) {u : Nat} {type : VLean.Expr}
    (stored : Stored b ids (ids.slot d) u type)
    (context : ContextAddress log c d) (fixed : addressName log d ∈ fixedNames) :
    ∃ i : Pins.Index, d = addressPin params i :=
  context.stored_pin layout setup checks.interfaces checks.staged.ids.reserved stored
    (fixed_protected _ fixed)

/-- The family case of the premise of `Pins.Named.fixed`, for a history. -/
theorem ContextAddress.fixed_member (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key) {ds : List Declaration}
    (placements : Placements key params log ids ds)
    {decl : Declaration} (mem : decl ∈ ds) (block : IsBlock decl)
    {n : ConLeche.Name} (at_ : (ids.slot d, n) ∈ decl.constants)
    (context : ContextAddress log c d) (fixed : addressName log d ∈ fixedNames) :
    ∃ i : Pins.Index, d = addressPin params i :=
  context.member_pin layout setup checks.interfaces checks.staged.ids.reserved placements mem
    block at_ (fixed_protected _ fixed)

end VLean.EndToEnd

#print axioms VLean.EndToEnd.ContextAddress.fixed_stored
#print axioms VLean.EndToEnd.ContextAddress.fixed_member
