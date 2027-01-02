import Proof.J0.AddressHeader
import Proof.K.History.Evidence
import Proof.EndToEnd.Readback.Recursors.Staged

/-! The address facts of an ordinary block, from its seal.

The rows of the seal log every address of the block. The seal gives the
structural root its header and one digest for each member. The row of an
inductive type binds this root and the interface root of the admission rank
under its member index, and the row of a constructor binds the same two roots
under the same index. One rank has one interface root, so all rows of the block
use one bound root. The slot record of each entry has the universe count of the
block, and the interface behind the address has the count of the record.

The proof uses the seal and the checked rows only. It does not assume that the
block is admitted, and it uses no constructor-owner request. -/

set_option autoImplicit false
namespace VLean.K.History
open Swirl J0 Expressions ExportCore Core.Admission
open Core.Families.Nested (SourceGroup)
open Nested.Formation.SourceGroup (MemberAddress Rooted absorb_unique)
open Family (Seal.Row Seal.Entry Location.active_route Location.address_of_active)
open Family.Parent (PairAt interface_unique)
open Family.Seal (valuesAt memberContext sealContext familyContext ctorContext)
open Slot.FamilyIds (Place places)

/-- The checks of the exported key behind the address facts of a staged block.
Each of them is an existing check of the candidate key. -/
structure EvidenceChecks (key : OracleCircuit) : Prop where
  assembly : Family.Assembly.Checks key
  ids : Batch.IdentityChecks key
  header : EndToEnd.Recursors.checkHeader key = true
  members : Slot.FamilyIds.Checks key
  arities : Slot.checkImportArities key = true
  interface : Family.Parent.checkInterface key = true

theorem EvidenceChecks.root {key : OracleCircuit} (checks : EvidenceChecks key) :
    EndToEnd.Recursors.StagedKey key :=
  ⟨checks.header, checks.members.sealed, checks.members.inventory⟩

section Rows
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {j : Nat} {r : Frame}

/-- A row of the seal's inventory is also the row that publishes its slot. -/
private theorem place_row (batch : Expressions.Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) {p : Place} (listed : p ∈ places)
    {m : LevelNorm.Member} (air : m.air = p.air) (gate : p.gate = m.selector)
    (row : Seal.Row key params pvs traces events m j r) :
    Judgment.Normal.Active params events p.rule r := by
  obtain ⟨a, at_⟩ := row.place
  simp only [Slot.FamilyIds.checkInventory, Slot.FamilyIds.checkCoordinates, Bool.and_eq_true,
    List.all_eq_true] at checked
  have content := checked.2.2 p listed
  rw [← air, at_.1, Option.any_some] at content
  have at' : Nested.Header.RowAt key pvs traces p.rule.air j a r := by
    rw [show p.rule.air = m.air from air.symm]; exact at_
  exact (Slot.FamilyIds.row_of_contains batch at' content
    (show cell r.cur p.gate = 1 from gate ▸ row.active.live)).active

/-- The address in the type slot of a member row, with the interface root that
the row requests for its rank. -/
private theorem former_address (batch : Expressions.Batch key params pvs heights traces events)
    (checks : Slot.FamilyIds.Checks key) (privacy : Privacy.checkInventory key = true)
    (interfaces : GroupedExport.checkInterfaces key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events)
    (row : Seal.Row key params pvs traces events Family.Seal.member j r) :
    ((139, cell r.cur 372 :: rowDigest r 608), (1 : F)) ∈ events ∧
      MemberAddress log (rowDigest r 425) (rowDigest r 608) (cell r.cur 89)
        (Address.read traces (cell r.cur 29)) := by
  have hidden := (Slot.FamilyIds.family_public batch checks.sealed privacy).1 row.active
  have shown := row.active.request (bus := 127) (message := [.cur 29, .cur 433]) (by decide)
  simp only [List.map_cons, List.map_nil, total, hidden] at shown
  obtain ⟨asked, bound, hashed, opened⟩ := Slot.FamilyIds.place_address (p := places[0])
    (List.getElem_mem _) batch privacy replay compress
    (place_row batch checks.inventory (List.getElem_mem _) rfl rfl row) shown
  obtain ⟨_, _, mem, active⟩ := Location.active_route batch row Family.Location.former_listed rfl rfl
  have stored := Location.address_of_active batch interfaces mem active rfl
  exact ⟨asked, bound, hashed, stored.symm ▸ opened⟩

/-- The same for the constructor slot of a constructor row. -/
private theorem ctor_address (batch : Expressions.Batch key params pvs heights traces events)
    (checks : Slot.FamilyIds.Checks key) (privacy : Privacy.checkInventory key = true)
    (interfaces : GroupedExport.checkInterfaces key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events)
    (row : Seal.Row key params pvs traces events Family.Seal.ctor j r) :
    ((139, cell r.cur 424 :: rowDigest r 623), (1 : F)) ∈ events ∧
      ∃ bound, Hash log 58 [rowDigest r 431, rowDigest r 623] bound ∧
        Absorb log zero [address![54, 1, cell r.cur 148, cell r.cur 163], bound]
          (Address.read traces (cell r.cur 166)) := by
  have hidden := (Slot.FamilyIds.family_public batch checks.sealed privacy).2 row.active
  have shown := row.active.request (bus := 127) (message := [.cur 166, .cur 429]) (by decide)
  simp only [List.map_cons, List.map_nil, total, hidden] at shown
  obtain ⟨asked, bound, hashed, opened⟩ := Slot.FamilyIds.place_address (p := places[2])
    (List.getElem_mem _) batch privacy replay compress
    (place_row batch checks.inventory (List.getElem_mem _) rfl rfl row) shown
  obtain ⟨_, _, mem, active⟩ := Location.active_route batch row Family.Location.ctor_listed rfl rfl
  have stored := Location.address_of_active batch interfaces mem active rfl
  exact ⟨asked, bound, hashed, stored.symm ▸ opened⟩

end Rows

namespace Batch

variable {key : OracleCircuit} {params : Array F} {log : Log} (b : Batch key params log)
  (ids : Assignment) {r : Frame} {j : Nat} {es : List Seal.Entry}

private theorem interfaces_checked (layout : Layout key) : GroupedExport.checkInterfaces key = true := by
  have checked := layout.groupedExports
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at checked
  exact checked.1.1.1.1.1

/-- **The roots of a staged block.** The structural root of the seal has the
dimensions of the block, and each inductive type has the member address of its
position under this root and one interface root. -/
theorem staged_rooted (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    ∃ interfaces, Rooted log ids.slot (SourceGroup.ofBlock (b.familyBlock ids r es)) (rowDigest r 101)
      interfaces := by
  obtain ⟨_, replay⟩ := setup.replay
  have batch := b.evaluated
  have facts := b.store ids layout setup
  obtain ⟨rest, size, chain⟩ := EndToEnd.Recursors.seal_root batch checks.root b.logged row
  have nested := Family.Seal.header_check checks.members.sealed
  have address : ∀ {i : Nat} {e : Seal.Entry}, es[i]? = some e →
      ((139, cell r.cur 90 :: rowDigest e.row.2 608), (1 : F)) ∈ b.events ∧
      (cell e.row.2.cur 89).val = i ∧
      MemberAddress log (rowDigest r 101) (rowDigest e.row.2 608) (cell e.row.2.cur 89)
        (Address.read b.w.traces (cell e.row.2.cur 29)) := by
    intro i e at_
    obtain ⟨own, index, same⟩ := sealed.rows.entry at_
    obtain ⟨asked, opened⟩ := former_address batch checks.members layout.privacy
      (interfaces_checked layout) replay b.logged own
    have rank : cell e.row.2.cur 372 = cell r.cur 90 :=
      Option.some.inj (congrArg (fun l : List F => l[12]?) same)
    have root : rowDigest e.row.2 425 = rowDigest r 101 := congrArg (fun l : List F => l.drop 14) same
    exact ⟨rank ▸ asked, index, root ▸ opened⟩
  obtain ⟨first, others, shape⟩ := List.exists_cons_of_ne_nil sealed.flags.nonempty
  have start := (address (i := 0) (e := first) (by rw [shape]; rfl)).1
  have levels := Arrays.view (b := .level) batch layout.judgments.arrays
    (row.active.record (bus := 6) (start := 84) (width := 6) (by decide))
  have fields := Arrays.view (b := .expr) batch layout.judgments.arrays
    (row.active.record (bus := 5) (start := 53) (width := 7) (by decide))
  refine ⟨rowDigest first.row.2 608, ⟨cell r.cur 88, cell r.cur 57, cell r.cur 23, rest, ?_, ?_, ?_, chain⟩, ?_⟩
  · change _ = ((b.localReader ids).readLevels (cell r.cur 84)).length
    rw [facts.levels]
    simpa [Arrays.readLevels] using levels.length.symm
  · change _ = (Arrays.readArray (b.localReader ids) b.w.traces (cell r.cur 53)).length
    simpa [Arrays.readArray] using fields.length.symm
  · rw [size, ← sealed.flags.size]
    simp [SourceGroup.ofBlock, Family.Decoded.block]
  · intro i m at_
    simp only [SourceGroup.ofBlock, Family.Decoded.block, List.getElem?_map, Option.map_map,
      Option.map_eq_some_iff] at at_
    obtain ⟨e, at_, rfl⟩ := at_
    obtain ⟨asked, index, opened⟩ := address at_
    refine ⟨_, _, index, interface_unique batch checks.interface nested asked start ▸ opened, ?_⟩
    exact b.local_addresses ids ((sealed.rows.entry at_).1.active.record (bus := 7) (start := 29)
      (width := 24) (by decide))

/-- **The parents in a staged block.** Each constructor has the address that
belongs to the address of its inductive type, at its position in the member. -/
theorem staged_pairs (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
    (rows : Family.Seal.Rows key params b.w.publicValues b.w.traces b.events r es) :
    ∀ m ∈ (b.familyBlock ids r es).members, ∀ {n k}, m.ctors[n]? = some k →
      PairAt log (ids.address m.former.index) (ids.address k.index) n := by
  obtain ⟨_, replay⟩ := setup.replay
  have batch := b.evaluated
  have nested := Family.Seal.header_check checks.members.sealed
  intro m mem n k at_
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
  simp only [Family.Decoded.member, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨x, at_, rfl⟩ := at_
  obtain ⟨_, listed⟩ := List.mem_iff_getElem?.mp inside
  have own := (rows.entry listed).1
  obtain ⟨child, ordinal, same⟩ := (rows.constructors e inside).row at_
  obtain ⟨asked, bound, hashed, former⟩ := former_address batch checks.members layout.privacy
    (interfaces_checked layout) replay b.logged own
  obtain ⟨asked', bound', hashed', ctor⟩ := ctor_address batch checks.members layout.privacy
    (interfaces_checked layout) replay b.logged child
  have index : cell x.2.cur 148 = cell e.row.2.cur 89 :=
    Option.some.inj (congrArg (fun l : List F => l[8]?) same)
  have rank : cell x.2.cur 424 = cell e.row.2.cur 372 :=
    Option.some.inj (congrArg (fun l : List F => l[21]?) same)
  have root : rowDigest x.2 431 = rowDigest e.row.2 425 := congrArg (fun l : List F => l.drop 23) same
  rw [rank] at asked'
  rw [root, interface_unique batch checks.interface nested asked' asked] at hashed'
  obtain rfl := absorb_unique setup.functional hashed hashed'
  have parent : ids.address ((b.localReader ids).slot (cell e.row.2.cur 29)) =
      Address.read b.w.traces (cell e.row.2.cur 29) := ids.address_slot _
  have kid : ids.address ((b.localReader ids).slot (cell x.2.cur 166)) =
      Address.read b.w.traces (cell x.2.cur 166) := ids.address_slot _
  change PairAt log (ids.address ((b.localReader ids).slot _)) (ids.address ((b.localReader ids).slot _)) n
  rw [parent, kid]
  refine ⟨cell e.row.2.cur 89, bound, former, ?_⟩
  rw [← index, show ofNat n = cell x.2.cur 163 from
    Fin.ext ((Nat.mod_eq_of_lt (ordinal ▸ Fin.isLt _)).trans ordinal.symm)]
  exact ctor

/-- **The universe counts of a staged block.** The address of each entry
determines the count of the entry. -/
theorem staged_counts (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    ∀ x ∈ (b.familyBlock ids r es).entries, CountAt ids log x.constant.index x.universes := by
  obtain ⟨_, replay⟩ := setup.replay
  have injective := b.local_injective ids layout setup checks.ids
    (b.familyIds layout setup checks.ids.names checks.members)
  have support := Family.Assembly.support_of_batch checks.assembly b.evaluated replay injective
  intro x mem
  obtain ⟨s, u, _, _, _, _, sent, index, count, _⟩ := Family.Decoded.stored support sealed mem
  have member : Family.Decoded.kindTag x.position ∈ ([4, 5, 6] : List F) := by
    cases x.position <;> simp [Family.Decoded.kindTag]
  refine ⟨u, ?_, count.symm⟩
  rw [index, show ids.address ((b.localReader ids).slot s) = Address.read b.w.traces s from
    ids.address_slot _]
  exact Slot.FamilyIds.arity_of_slot b layout setup checks.members checks.arities sent member

/-- **The address facts of a staged block.** They follow from the seal of the
block, for every assignment and with no admission history. -/
theorem staged_evidence (layout : Layout key) (setup : Setup params log) (checks : EvidenceChecks key)
    (row : Seal.Row key params b.w.publicValues b.w.traces b.events Family.Seal.group j r)
    (sealed : Family.Seal.Block key params b.w.publicValues (b.localReader ids) b.w.traces b.events r es) :
    BlockEvidence ids log (b.familyBlock ids r es) where
  rooted := ⟨_, b.staged_rooted ids layout setup checks row sealed⟩
  pairs := b.staged_pairs ids layout setup checks sealed.rows
  counts := b.staged_counts ids layout setup checks sealed

end Batch
end VLean.K.History
