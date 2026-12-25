import Proof.EndToEnd.Readback.Fixed.Member
import Proof.EndToEnd.Readback.Fixed.Slots.Table
import Proof.EndToEnd.Readback.Fixed.Slots.Tag

/-! A slot with a fixed name has a pinned address.

`Fixed.Member` proves this for the slots of family members. Here the slot can
have any kind. The slot of a point holds the name digest that its address
absorbs, so a reserved name selects the pin as it does for a member. The
constraints of AIR 211 fix the names of the four quotient constants, so their
slots have pinned addresses without a premise about the consumer.

A slot can be declared in the batch or imported. `PackageChecks` already
contains each static check of the key that the proof uses. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open Swirl Core.Admission TermAdmission
open Encoder (Spelled addressName)
open K.History (Layout Batch)
open K.Slot.Reserved (addressPin namePin)

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {c : Claim}
  {b : Batch key params log} {id kind : F} {tail : List F}

/-- The name digest of a point slot is the hash of the name that the consumer
gives to its address. -/
theorem ContextAddress.point_slot_spelled (layout : Layout key)
    (setup : K.History.Setup params log) (checks : K.Slot.PointNames.checkImports key = true)
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ b.events)
    (point : kind ∈ ([0, 1, 2, 3] : List F))
    (context : ContextAddress log c (K.Address.read b.w.traces id)) :
    Spelled log (addressName log (K.Address.read b.w.traces id)) ((tail.drop 6).take 8) := by
  have name := K.Slot.PointNames.point_name b.evaluated layout setup checks
    (Bool.and_eq_true_iff.mp layout.judgments.constants).2 layout.judgments.get
    b.logged b.producers sent point
  change (tail.drop 6).take 8 = _ at name
  rw [name]
  exact context.point_spelled setup.good (b.point_tag layout setup sent point)

/-- The address of a quotient constant is a pin. -/
theorem quotient_slot_pin (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.IdentityChecks key)
    (sent : ((7, id :: kind :: tail), (1 : F)) ∈ b.events) (high : 6 < kind.val) :
    ∃ i : Pins.Index, K.Address.read b.w.traces id = addressPin params i := by
  obtain ⟨small, name⟩ := K.Slot.QuotientNames.name_of_request b.evaluated layout setup
    checks.quotients b.logged b.producers sent high
  have bound : 27 + (kind.val - 7) < K.Slot.Reserved.pinCount := by
    unfold K.Slot.Reserved.pinCount; omega
  refine ⟨⟨_, bound⟩, ?_⟩
  rw [K.Address.read_slot b.evaluated sent]
  exact K.Slot.Reserved.address_of_pin b.evaluated checks.reserved setup.reserved bound sent name

private theorem kind_cases (kind : F) :
    kind ∈ ([0, 1, 2, 3] : List F) ∨ kind ∈ ([4, 5, 6] : List F) ∨ 6 < kind.val := by
  by_cases high : 6 < kind.val
  · exact .inr (.inr high)
  have cases : ∀ i : Fin 7, (ofNat i.val : F) ∈ ([0, 1, 2, 3] : List F) ∨
      (ofNat i.val : F) ∈ ([4, 5, 6] : List F) := by decide
  have eq : ofNat kind.val = kind := Fin.ext (Nat.mod_eq_of_lt kind.isLt)
  have found := cases ⟨kind.val, by omega⟩
  rw [eq] at found
  exact found.imp_right .inl

/-- Each slot request has a kind field. -/
theorem slot_kind {fields : List F} (sent : ((7, id :: fields), (1 : F)) ∈ b.events) :
    ∃ kind tail, fields = kind :: tail := by
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨s, _, _, bus, found⟩ := K.Stores.lookup_of_evaluate b.evaluated.decoded
    b.evaluated.stores b.evaluated.evaluation balance ext (by decide : 7 ∈ K.Stores.storeBuses) sent
  have slot : s = .slot := by cases s <;> simp [K.Stores.Store.bus] at bus ⊢
  subst s
  exact ⟨_, _, found.fieldsEq⟩

/-- A slot has a pinned address if the consumer gives a reserved name to its
address. The slot can have any kind. -/
theorem ContextAddress.protected_slot (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key) {fields : List F}
    (sent : ((7, id :: fields), (1 : F)) ∈ b.events)
    (context : ContextAddress log c (K.Address.read b.w.traces id))
    (locked : addressName log (K.Address.read b.w.traces id) ∈ Reserved.protectedNames) :
    ∃ i : Pins.Index, K.Address.read b.w.traces id = addressPin params i := by
  obtain ⟨kind, tail, rfl⟩ := slot_kind sent
  have identity := checks.staged.ids
  rcases kind_cases kind with point | member | high
  · obtain ⟨i, label⟩ := Pins.protected_iff.mp locked
    obtain ⟨_, replay⟩ := setup.replay
    have name := context.point_slot_spelled layout setup identity.imports sent point
    rw [label] at name
    refine ⟨i, ?_⟩
    rw [K.Address.read_slot b.evaluated sent]
    exact K.Slot.Reserved.address_of_pin b.evaluated identity.reserved setup.reserved i.isLt sent
      (name.unique setup.functional (Pins.spelled replay i))
  · obtain ⟨i, label⟩ := Pins.protected_iff.mp locked
    exact ⟨i, context.slot_pin layout setup checks.interfaces identity.reserved sent member label⟩
  · exact quotient_slot_pin layout setup identity sent high

/-- The premise of `Pins.Named.fixed` for each slot of a batch. -/
theorem ContextAddress.fixed_slot (layout : Layout key) (setup : K.History.Setup params log)
    (checks : Batch.PackageChecks key) {tail : List F}
    (sent : ((7, id :: tail), (1 : F)) ∈ b.events)
    (context : ContextAddress log c (K.Address.read b.w.traces id))
    (fixed : addressName log (K.Address.read b.w.traces id) ∈ fixedNames) :
    ∃ i : Pins.Index, K.Address.read b.w.traces id = addressPin params i :=
  context.protected_slot layout setup checks sent (fixed_protected _ fixed)

end VLean.EndToEnd

#print axioms VLean.EndToEnd.quotient_slot_pin
#print axioms VLean.EndToEnd.ContextAddress.protected_slot
#print axioms VLean.EndToEnd.ContextAddress.fixed_slot
