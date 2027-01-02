import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Records.Decode

/-! Assemble the description of a family from rows of the setup graph.

`Entry` lists the nodes of one former or constructor. The premises of
`describe` are closed facts about the table and the literals, except the
readings of the names, which `Labels` supplies. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames
open Swirl K J0 Core.Admission
open K.History (Assignment)
open K.Slot.FamilyIds (Coords Item Fold Before Exposes)
open Pins (Table Traced)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {table : Table}

/-- The table has a row for the node, with this literal block and these nodes after it. -/
def Row (table : Table) (n : Nat) (block : Vector F 8) (xs : List Nat) : Prop :=
  ∃ h, table.lookup n = some (h :: xs) ∧ SetupData.literals[h]? = some block

theorem Row.absorb (replay : ExportCore.SetupReplay arena params log)
    (logged : Logged arena log table) {n : Nat} {block : Vector F 8} {xs : List Nat}
    (row : Row table n block xs) :
    Absorb log J0.zero (block.toList :: xs.map fun i => (arena i).toList) (arena n).toList := by
  obtain ⟨h, found, literal⟩ := row
  have opened := logged n _ found
  rwa [List.map_cons, replay.literal h block literal] at opened

/-- One member of an interface root: its coordinates, its interface and its digest. -/
structure Listed where
  coords : Coords
  info : Nat
  node : Nat

def Listed.item (arena : Nat → Vector F 8) (x : Listed) : Item :=
  ⟨x.coords, (arena x.info).toList, (arena x.node).toList⟩

instance (x y : Coords) : Decidable (Before x y) := by unfold Before; infer_instance
instance (x : Coords) : Decidable x.Small := by unfold Coords.Small; infer_instance

/-- A block node with its interface root and the members of this root. -/
structure Interfaces (table : Table) (bound root : Nat) (items : List Listed) : Prop where
  block : ∃ interfaces total last,
    Row table bound #v[58, 0, 0, 0, 0, 0, 0, 0] [root, interfaces] ∧
    Row table interfaces #v[61, total, 0, 0, 0, 0, 0, 0] (items.map Listed.node) ∧
    total.val = items.length ∧ last.Small ∧
    ∀ x ∈ items, x.coords = last ∨ Before x.coords last
  opens : ∀ x ∈ items, Row table x.node #v[59, x.coords.1, x.coords.2.1, x.coords.2.2, 0, 0, 0, 0] [x.info]
  sorted : items.Pairwise fun x y => Before x.coords y.coords

theorem Interfaces.fold (replay : ExportCore.SetupReplay arena params log)
    (logged : Logged arena log table) {bound root : Nat} {items : List Listed}
    (shape : Interfaces table bound root items) :
    ∃ interfaces total last,
      Absorb log J0.zero [[58, 0, 0, 0, 0, 0, 0, 0], (arena root).toList, interfaces] (arena bound).toList ∧
      Fold log total total last interfaces (items.map (Listed.item arena)) := by
  obtain ⟨interfaces, total, last, block, list, size, small, upto⟩ := shape.block
  refine ⟨_, total, last, block.absorb replay logged, ?_, ?_, ?_, ?_, fun _ => small, ?_⟩
  · rw [size, List.length_map]
  · intro y mem
    obtain ⟨x, among, rfl⟩ := List.mem_map.mp mem
    exact (shape.opens x among).absorb replay logged
  · exact List.pairwise_map.mpr shape.sorted
  · intro y mem
    obtain ⟨x, among, rfl⟩ := List.mem_map.mp mem
    exact upto x among
  · have opened := list.absorb replay logged
    rw [List.map_map] at opened ⊢
    exact opened

/-- The nodes of a former or a constructor: its address, its listed member,
its name and its type. -/
structure Entry where
  address : Nat
  listed : Listed
  header : Vector F 8
  name : Nat
  type : Nat

/-- The rows of an entry, and the term at its type node for any slots. -/
structure Entry.Checked (table : Table) (bound former : Nat) (items : List Listed) (x : Entry)
    (label : ConLeche.Name) (type : (Nat → Nat) → VLean.Expr) : Prop where
  address : Row table x.address
    #address![54, x.listed.coords.1, x.listed.coords.2.1, x.listed.coords.2.2] [bound]
  among : x.listed ∈ items
  info : Row table x.listed.info x.header [x.name, x.type]
  labelled : (x.address, label) ∈ dependencies
  decoded : ∀ slot, ∃ fuel, typeAt slot former table fuel x.type = some (type slot)

theorem Entry.Checked.spec (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) (traced : Traced arena log table) {ids : Assignment}
    (labels : Labels arena ids) {bound root former : Nat} {items : List Listed}
    (shape : Interfaces table bound root items) {x : Entry} {ps : List ConLeche.Name}
    {record : ConLeche.Name × ConLeche.Expr} {type : (Nat → Nat) → VLean.Expr}
    (checked : x.Checked table bound former items record.1 type)
    (read : Reserved.namedTerm (fun i => some (ids.name i)) ps
      (type fun i => ids.slot (arena i).toList) = record.2) :
    MemberSpec log ids (arena former).toList (arena x.address).toList ps record x.header.toList := by
  obtain ⟨interfaces, total, last, block, fold⟩ := shape.fold replay logged
  obtain ⟨fuel, decoded⟩ := checked.decoded fun i => ids.slot (arena i).toList
  exact ⟨labels _ _ checked.labelled, _, _, _, _,
    ⟨x.listed.coords, _, interfaces, _, total, last, _, checked.address.absorb replay logged,
      block, fold, x.listed.item arena, List.mem_map_of_mem checked.among, rfl, rfl⟩,
    checked.info.absorb replay logged, typeAt_reads replay good logged traced decoded, read⟩

/-- A checked family has the description of its reserved record. -/
theorem describe (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) (traced : Traced arena log table) {ids : Assignment}
    (labels : Labels arena ids) {id : Reserved.FamilyIdentity} {bound root spec : Nat}
    {items : List Listed} {u np : F} {former : Entry} {ni nc flag : F}
    {type : (Nat → Nat) → VLean.Expr}
    (shape : Interfaces table bound root items)
    (rootRow : Row table root #v[52, u, np, 1, 0, 0, 0, 0] [spec])
    (levels : id.levelParams.length = u.val) (params : id.numParams = np.val)
    (record : Reserved.familyRecord id.former.1 = some id)
    (first : former.listed.coords = (0, 0, 0))
    (head : former.header = #v[68, u, np, ni, nc, flag, 0, 0])
    (count : nc.val = id.constructors.length)
    (checked : former.Checked table bound former.address items id.former.1 type)
    (read : Reserved.namedTerm (fun i => some (ids.name i)) id.levelParams
      (type fun i => ids.slot (arena i).toList) = id.former.2)
    (constructors : ∀ j c, id.constructors[j]? = some c → ∃ (x : Entry) (type : _),
      x.listed.coords = (1, 0, ofNat j) ∧
      x.Checked table bound former.address items c.1 type ∧
      Reserved.namedTerm (fun i => some (ids.name i)) id.levelParams
        (type fun i => ids.slot (arena i).toList) = c.2) :
    described log ids (arena bound).toList := by
  obtain ⟨interfaces, _, _, block, _⟩ := shape.fold replay logged
  refine ⟨id, (arena former.address).toList, ?_, ?_, ?_, ?_, ?_⟩
  · have opened := checked.address.absorb replay logged
    rwa [first] at opened
  · exact ⟨_, _, _, u, np, block, rootRow.absorb replay logged, levels, params⟩
  · rw [record]; rfl
  · have entry := checked.spec replay good logged traced labels shape read
    rw [head] at entry
    exact ⟨_, _, _, _, _, count, entry⟩
  · intro j c found
    obtain ⟨x, type, coords, checked, read⟩ := constructors j c found
    have opened := checked.address.absorb replay logged
    rw [coords] at opened
    exact ⟨_, opened, _, checked.spec replay good logged traced labels shape read⟩

end VLean.EndToEnd.ReservedNames
