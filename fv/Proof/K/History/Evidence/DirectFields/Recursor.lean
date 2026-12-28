import Proof.K.Family.RecFields

/-! The interface of a recursor that a selected row declares, when the position
of the row in its trace is not known. An export of the batch gives the row with
its events only. The row provides the fields of the recursor once, so a row of
the batch provides them, and the interface at the address of the slot has
them. The multiplicities of the RecData and RecK messages play no role. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl J0 Expressions
open Family.RecData (Provider RecHeader)
open Slot.FamilyIds (Exposes places Place)

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  {a : Air} {r : Frame} {out : List Event} {p : Provider}

/-- `declaration_exposed` for a row that is only known by its events. The
columns of the prefix are not part of the interface. -/
theorem declared_header (layout : Layout key) (setup : Setup params log) (checks : Family.RecFields.Checks key)
    (here : p ≠ .imported) (mem : a ∈ key.circuit.airs) (airId : a.id = p.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ b.events)
    (live : cell r.cur p.gate = 1) :
    ∃ info, Exposes log (Address.read b.w.traces (cell r.cur p.slot)) info ∧
      RecHeader log info (total params r p.numParams) (total params r p.numIndices)
        (total params r p.numMotives) (total params r p.numMinors) (total params r p.isK) := by
  obtain ⟨_, replay⟩ := setup.replay
  have members := checks.members layout
  obtain ⟨q, among, air, gate, slot, role, _, _, fields⟩ := Family.RecFields.place_of_provider here
  have contents := members.inventory
  simp only [Slot.FamilyIds.checkInventory, Slot.FamilyIds.checkCoordinates, Bool.and_eq_true,
    List.all_eq_true] at contents
  have content := contents.2.2 q among
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1).2
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  have index : i = q.air := (HeightLimit.covers_at cover at_).1.symm.trans (airId.trans air.symm)
  rw [← index, at_, Option.any_some] at content
  have h : Judgment.Normal.Active params b.events q.rule r :=
    Nested.Publication.active_of_row b.evaluated content accepted included
      (show cell r.cur q.gate = 1 from gate ▸ live)
  have shown := Slot.FamilyIds.place_public among b.evaluated members.sealed members.privacy mem
    (airId.trans air.symm) accepted included h
  obtain ⟨sent, _, _⟩ := Slot.FamilyIds.place_open b.evaluated members.privacy h shown
  -- The row provides the fields once, and some row at a known position provides them.
  have given := h.send (it := q.fieldsGive) (show _ ∈ q.reads by simp [Place.reads])
  simp only [emit, Place.fieldsGive, total, show cell r.cur q.gate = 1 from h.live, sent,
    Fin.one_mul] at given
  obtain ⟨port, listed, s, uses, take, _⟩ := Slot.FamilyIds.port_of_event b.evaluated
    (Slot.FamilyIds.bus_checked members.inventory (bus := 133) (ports := Slot.FamilyIds.fields)
      (by simp [Slot.FamilyIds.buses])) given (by decide)
  rcases List.mem_append.mp listed with listed | listed
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact absurd (take rfl) (by decide)
  obtain ⟨q', known, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, declared⟩ := uses.row
  have text := uses.message
  simp only [Place.coordinates, List.map_cons, total, List.cons_append, List.nil_append,
    List.cons.injEq] at text
  obtain ⟨_, slot', role', _, _, fields'⟩ := text
  rw [fields] at fields'
  have found := Family.RecFields.place_exposes b.evaluated members replay b.logged setup.good known
    (role'.trans role) declared (by rw [fields']; rfl)
  rwa [slot', slot] at found

end VLean.K.History.Batch
