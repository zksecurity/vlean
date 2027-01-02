import Proof.J0.AddressHeader
import Proof.EndToEnd.Readback.Reserved.Catalog.Records.Decode

/-! Assemble the description of a catalog family from rows of the setup graph.

`Family` collects closed facts about the table, the literals and the record.
A constructor is found either by its own address node or, if the setup
program has no such node, by its entry in `children`. In the second case the
caller must supply a digest that opens to the constructor address. -/
set_option autoImplicit false
namespace VLean.EndToEnd.ReservedNames.Catalog
open Swirl K J0 Core.Admission
open K.History (Assignment)
open Pins (Table Traced checkTable)

variable {arena : Nat → Vector F 8} {params : Array F} {log : J0.Log} {table : Table}

/-- The interface of one former or constructor and the decoding of its type. -/
structure Entry (table : Table) (former : Nat) (items : List Listed) (ps : List ConLeche.Name)
    (x : Listed) (header : Vector F 8) (name type : Nat) (record : ConLeche.Expr) : Prop where
  among : x ∈ items
  info : Row table x.info header [name, type]
  decoded : ∃ fuel, termAt ps former table fuel type = some record

/-- Where the digest of a constructor address comes from. -/
def Located (table : Table) (bound j : Nat) (name : ConLeche.Name) : Prop :=
  (∃ a, Row table a #address![54, 1, 0, ofNat j] [bound] ∧ names.lookup a = some name) ∨
    (bound, j, name) ∈ children

/-- The closed facts that describe one family of the catalog. -/
structure Family (table : Table) (bound : Nat) (id : Reserved.FamilyIdentity) : Prop where
  shape : ∃ (root spec former : Nat) (items : List Listed) (x : Listed) (u np ni nc flag : F)
      (name type : Nat),
    Interfaces table bound root items ∧
    Row table root #v[52, u, np, 1, 0, 0, 0, 0] [spec] ∧
    id.levelParams.length = u.val ∧ id.numParams = np.val ∧
    nc.val = id.constructors.length ∧
    Row table former #address![54, 0, 0, 0] [bound] ∧
    names.lookup former = some id.former.1 ∧ x.coords = (0, 0, 0) ∧
    Entry table former items id.levelParams x #v[68, u, np, ni, nc, flag, 0, 0] name type id.former.2 ∧
    ∀ j c, id.constructors[j]? = some c → ∃ (y : Listed) (header : Vector F 8) (name type : Nat),
      Located table bound j c.1 ∧ y.coords = (1, 0, ofNat j) ∧
      Entry table former items id.levelParams y header name type c.2
  identity : (Reserved.familyRecord id.former.1).orElse
    (fun _ => Reserved.generatedFamilies.lookup id.former.1) = some id

theorem Entry.spec (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log)
    (logged : Logged arena log table) (traced : Traced arena log table) {ids : Assignment}
    (named : Named arena log ids) {bound root former name type : Nat} {items : List Listed}
    (shape : Interfaces table bound root items) {x : Listed} {ps : List ConLeche.Name}
    {record : ConLeche.Name × ConLeche.Expr} {header : Vector F 8} {a : J0.Digest}
    (entry : Entry table former items ps x header name type record.2)
    (address : Absorb log J0.zero
      [address![54, x.coords.1, x.coords.2.1, x.coords.2.2], (arena bound).toList] a)
    (label : ids.name (ids.slot a) = record.1) :
    MemberSpec log ids (arena former).toList a ps record header.toList := by
  obtain ⟨interfaces, total, last, block, fold⟩ := shape.fold replay logged
  obtain ⟨fuel, decoded⟩ := entry.decoded
  obtain ⟨e, reads, eq⟩ := termAt_reads replay good logged traced named decoded
  exact ⟨label, _, _, _, e,
    ⟨x.coords, _, interfaces, _, total, last, _, address, block, fold,
      x.item arena, List.mem_map_of_mem entry.among, rfl, rfl⟩,
    entry.info.absorb replay logged, reads, eq⟩

/-- Every constructor without an address node in the setup has an address in the log. -/
def Present (arena : Nat → Vector F 8) (log : J0.Log) (n : Nat) : Prop :=
  ∀ j name, (n, j, name) ∈ children → ∃ d, Child arena log n j d

theorem Family.described {bound : Nat} {id : Reserved.FamilyIdentity} (family : Family table bound id)
    (checked : checkTable table = true)
    (replay : ExportCore.SetupReplay arena params log) (good : ¬J0.Bad log) {ids : Assignment}
    (named : Named arena log ids) (present : Present arena log bound) :
    described log ids (arena bound).toList := by
  have logged : Logged arena log table := .of_check replay checked
  have traced : Traced arena log table := .of_check replay good checked
  obtain ⟨root, spec, former, items, x, u, np, ni, nc, flag, name, type, shape, rootRow, levels,
    params, count, formerRow, label, first, entry, constructors⟩ := family.shape
  obtain ⟨interfaces, _, _, block, _⟩ := shape.fold replay logged
  have parent := formerRow.absorb replay logged
  refine ⟨id, (arena former).toList, parent,
    ⟨_, _, _, u, np, block, rootRow.absorb replay logged, levels, params⟩, family.identity,
    ⟨u, np, ni, nc, flag, count, entry.spec replay good logged traced named shape ?_ (named.label label)⟩, ?_⟩
  · rw [first]
    exact parent
  · intro j c found
    obtain ⟨y, header, name, type, located, coords, entry⟩ := constructors j c found
    have located : ∃ a : J0.Digest, Child arena log bound j a ∧ ids.name (ids.slot a) = c.1 := by
      rcases located with ⟨a, row, label⟩ | missing
      · exact ⟨_, row.absorb replay logged, named.label label⟩
      · obtain ⟨d, child⟩ := present j c.1 missing
        exact ⟨d, child, named.constructors _ _ _ missing d child⟩
    obtain ⟨a, child, label⟩ := located
    refine ⟨a, child, _, entry.spec replay good logged traced named shape ?_ label⟩
    rw [coords]
    exact child

end VLean.EndToEnd.ReservedNames.Catalog
