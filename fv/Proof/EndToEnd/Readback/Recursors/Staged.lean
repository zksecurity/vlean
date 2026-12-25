import Proof.EndToEnd.Readback.Recursors.Staged.Width
import Proof.K.History.Staged

/-! A staged block publishes the inductive type and the recursor of each of
its members at the same index under one block root, so their addresses are
linked as an ordinary recursor. If the assignment names every linked address
after its parent, the recursors of the block have the names that the
admission of the block needs. -/

set_option autoImplicit false
namespace VLean.EndToEnd.Recursors
open Swirl J0 K K.Expressions K.ExportCore
open K.Slot.FamilyIds (Place places)
open K.Family (Seal.Row Seal.Entry)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8}

/-- The routes of the inductive type and of the recursor in a member row. -/
private def formerPlace : Place := places[0]
private def recursorPlace : Place := places[1]

private theorem place_row (batch : Batch key params pvs heights traces events)
    (checks : StagedKey key) {p : Place} (listed : p ∈ places) (air : p.air = 212) (gate : p.gate = 0)
    {j : Nat} {m : Frame} (row : Seal.Row key params pvs traces events Family.Seal.member j m) :
    Judgment.Normal.Active params events p.rule m := by
  obtain ⟨a, at_⟩ := row.place
  have contents := checks.published
  simp only [Slot.FamilyIds.checkInventory, Slot.FamilyIds.checkCoordinates, Bool.and_eq_true,
    List.all_eq_true] at contents
  have content := contents.2.2 p listed
  rw [air, show key.circuit.airs[212]? = some a from at_.1, Option.any_some] at content
  have at' : Nested.Header.RowAt key pvs traces p.rule.air j a m := by
    rw [show p.rule.air = 212 from air]; exact at_
  exact (Slot.FamilyIds.row_of_contains batch at' content
    (show cell m.cur p.gate = 1 from gate ▸ row.active.live)).active

/-- The two addresses that a member row computes are linked. -/
theorem member_link (batch : Batch key params pvs heights traces events)
    (checks : StagedKey key) (privacy : Privacy.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (functional : Functional log) {j : Nat} {m : Frame}
    (row : Seal.Row key params pvs traces events Family.Seal.member j m) :
    Link log (rowDigest m 648) (rowDigest m 732) 0 := by
  have hidden := (Slot.FamilyIds.family_public batch checks.sealed privacy).1 row.active
  have former := row.active.request (bus := 127) (message := [.cur 29, .cur 433]) (by decide)
  have recursor := row.active.request (bus := 127) (message := [.cur 233, .cur 433]) (by decide)
  simp only [List.map_cons, List.map_nil, total, hidden] at former recursor
  obtain ⟨_, bound, opens, parent⟩ := Slot.FamilyIds.place_address (p := formerPlace) (List.getElem_mem _)
    batch privacy replay compress (place_row batch checks (List.getElem_mem _) rfl rfl row) former
  obtain ⟨_, bound', opens', child⟩ := Slot.FamilyIds.place_address (p := recursorPlace) (List.getElem_mem _)
    batch privacy replay compress (place_row batch checks (List.getElem_mem _) rfl rfl row) recursor
  obtain rfl : bound = bound' := Slot.CtorPositions.absorb_functional functional opens opens'
  obtain ⟨k, less, u, np, rest, chain⟩ := member_root batch checks compress row
  exact ⟨bound, k, cell m.cur 89, cell m.cur 89, ⟨_, _, u, np, rest, opens, chain⟩,
    .inl ⟨less, rfl, rfl⟩, parent, child⟩

end VLean.EndToEnd.Recursors

namespace VLean.K.History.Batch
open Swirl J0 Expressions Core.Admission
open EndToEnd.Recursors (Link StagedKey suffix)
open Family

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {r : Frame} {es : List Seal.Entry}

/-- The addresses in the two slots of a member row are linked. -/
theorem slots_linked (layout : Layout key) (setup : Setup params log) (checks : StagedKey key)
    {j : Nat} {m : Frame}
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Seal.member j m) :
    Link log (Address.read b.w.traces (cell m.cur 29)) (Address.read b.w.traces (cell m.cur 233)) 0 := by
  obtain ⟨_, replay⟩ := setup.replay
  have interfaces : GroupedExport.checkInterfaces key = true := by
    have checked := layout.groupedExports
    simp only [GroupedExport.checkInventory, Bool.and_eq_true] at checked
    exact checked.1.1.1.1.1
  obtain ⟨_, _, mem, active⟩ := Location.active_route b.evaluated row Location.former_listed rfl rfl
  obtain ⟨_, _, mem', active'⟩ := Location.active_route b.evaluated row Location.recursor_listed rfl rfl
  have parent := Location.address_of_active b.evaluated interfaces mem active rfl
  have child := Location.address_of_active b.evaluated interfaces mem' active' rfl
  have link := EndToEnd.Recursors.member_link b.evaluated checks layout.privacy replay b.logged
    setup.functional row
  exact parent.symm ▸ child.symm ▸ link

/-- **The links of a staged block.** The type and the recursor of each member
have the indices of two addresses with a link of number zero. -/
theorem staged_links (layout : Layout key) (setup : Setup params log) (checks : StagedKey key)
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    ∀ m ∈ (b.familyBlock ids r es).members, ∃ p c : J0.Digest,
      ids.slot p = m.former.index ∧ ids.slot c = m.recursor.index ∧ Link log p c 0 := by
  intro m mem
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, at_⟩ := List.mem_iff_getElem?.mp inside
  have row := (sealed.rows.entry at_).1
  exact ⟨_, _,
    (b.local_addresses ids (row.active.record (bus := 7) (start := 29) (width := 24) (by decide))).symm,
    (b.local_addresses ids (row.active.record (bus := 7) (start := 233) (width := 24) (by decide))).symm,
    b.slots_linked layout setup checks row⟩

/-- The names that `StagedInputs` needs, for an assignment that follows the
links. -/
theorem staged_suffix (layout : Layout key) (setup : Setup params log) (checks : StagedKey key)
    (follows : ∀ p c n, Link log p c n → ids.name (ids.slot c) = .str (ids.name (ids.slot p)) (suffix n))
    (sealed : Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    ∀ m ∈ (b.familyBlock ids r es).members, m.recursor.name = .str m.former.name "rec" := by
  intro m mem
  obtain ⟨p, c, former, recursor, link⟩ := b.staged_links ids layout setup checks sealed m mem
  have named := follows p c 0 link
  rw [former, recursor] at named
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact named

end VLean.K.History.Batch

#print axioms VLean.EndToEnd.Recursors.seal_root
#print axioms VLean.EndToEnd.Recursors.member_link
#print axioms VLean.K.History.Batch.staged_links
#print axioms VLean.K.History.Batch.staged_suffix
