import Proof.K.Family.Common.Admission
import Proof.K.Family.Relative

/-! Every row that publishes a member commits to the root of an admitted block.

The sixteen rules that publish a member are of four kinds.

- The rows of a direct family in AIR 213 admit the rank on their own.
- A direct constructor of AIR 214 reads the rank and the root from a stage of its
  family on bus 52. Only the two direct rules with constructors provide this bus.
- A member of a staged block in AIR 212 has the context of a seal, which contains
  the rank and the root. A constructor has the context of its member.
- A row of AIR 242 reads the scalars of the header on bus 222 and the root on bus
  411. It has the rank of the header, and its root opens to the tables. -/

set_option autoImplicit false
namespace VLean.K.Family.Common
open Swirl J0 Expressions ExportCore
open LevelNorm (need)
open Judgment.Normal (Active)
open Nested.Header (RowAt emits_of_mem hdr tables_of_read header_read)
open Nested.Publication (digest digest_total root_opens publisher_active publishType publishAux publishCtor)
open Slot.FamilyIds (Coords Place places checkCoordinates gated_sound selector_bit row_of_contains)
open RuleFields (Published)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The static checks behind the common root. -/
structure Checks (key : OracleCircuit) : Prop where
  relative : Relative.Checks key
  parents : Parent.ParentChecks key
  admissions : checkInventory key = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {arena : Nat → Vector F 8} {q id : F} {at_ : Coords} {r : Frame} {j : Nat}

/-- A request for coordinates is answered by a row that publishes the slot there.
The row has a position in the traces. -/
theorem place_of_request (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true)
    (asked : ((132, [q, id, at_.1, at_.2.1, at_.2.2]), (1 : F)) ∈ events) :
    ∃ p a r out j, Published key params events q id at_ p a r out ∧ RowAt key pvs traces p.air j a r := by
  simp only [Slot.FamilyIds.checkInventory, checkCoordinates, Bool.and_eq_true] at checked
  obtain ⟨_, registers, contents⟩ := checked
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨n, mem, notZero, notOne⟩ := Stores.match_local balance
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) asked
  obtain ⟨s, emits⟩ := emits_of_mem batch.evaluation mem
  obtain ⟨a, r, it, place, id', member, itAt, eq⟩ := emits.origin batch
  have route := List.all_eq_true.mp (List.all_eq_true.mp registers a member) it
    (List.fst_mem_of_mem_zipIdx itAt)
  have busEq : it.bus = 132 := congrArg (fun e : Event => e.1.1) eq
  have count : total params r it.count = n := congrArg Prod.snd eq
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  have zeros := (row_total accepted).1
  simp only [busEq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at route
  rcases route with bit | ⟨p, listed, ⟨air, rfl⟩, gate⟩
  · have bit := Range.requestCountBit_sound bit zeros
    rw [count] at bit
    exact (bit.elim notZero notOne).elim
  have content := List.all_eq_true.mp contents p listed
  rw [id'.symm.trans air] at place
  rw [place.1, Option.any_some] at content
  have live := gated_sound gate (selector_bit content zeros) zeros (by
    intro z
    apply notZero
    rw [← count]
    simp only [total] at z ⊢
    rw [z]
    rfl)
  have message := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, Place.coordinates, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rank, slot, role, index, ordinal⟩ := message
  exact ⟨p, a, r, out, s.row, ⟨listed, member, air, accepted, included,
    (row_of_contains batch place content live).active, rank, slot,
    Prod.ext role (Prod.ext index ordinal)⟩, place⟩

/-- A member of a staged block has the rank and the root of a seal. -/
theorem admits_member (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) (h : Seal.Row key params pvs traces events Seal.member j r) :
    ∃ s, Admits key params pvs traces events log (cell r.cur 372) (rowDigest r 425) s := by
  obtain ⟨_, r', block, same⟩ := Seal.seal_of_member batch checked h
  have rank : cell r.cur 372 = cell r'.cur 90 := Option.some.inj (congrArg (fun x : List F => x[12]?) same)
  have root : rowDigest r 425 = rowDigest r' 101 := congrArg (List.drop 14) same
  rw [rank, root]
  exact ⟨_, admits_seal batch checked block⟩

/-- A constructor of a staged block has the rank and the root of its member. -/
theorem admits_ctor (batch : Batch key params pvs heights traces events)
    (checked : Seal.checkInventory key = true) (h : Seal.Row key params pvs traces events Seal.ctor j r) :
    ∃ s, Admits key params pvs traces events log (cell r.cur 424) (rowDigest r 431) s := by
  obtain ⟨_, m, member, same, _⟩ := Seal.member_of_ctor batch checked h
  have rank : cell m.cur 372 = cell r.cur 424 := Option.some.inj (congrArg (fun x : List F => x[21]?) same)
  have root : rowDigest m 425 = rowDigest r 431 := congrArg (List.drop 23) same
  rw [← rank, ← root]
  exact admits_member batch checked member

/-- A direct constructor has the rank and the root of a direct family. -/
theorem admits_child (batch : Batch key params pvs heights traces events)
    (rows : Parent.checkInventory key = true) (checked : checkInventory key = true) {b : Parent.Block}
    (h : Active params events (Parent.directChild b) r) :
    ∃ s, Admits key params pvs traces events log (cell r.cur b.rank) (rowDigest r b.root) s := by
  simp only [Parent.checkInventory, Bool.and_eq_true] at rows
  have asked := h.request (bus := 52)
    (message := [c 4, c 5, c 6, c 7, c 8, c 12, c 11, c b.rank, c 20] ++ digest b.root)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨m, among, i, s, row, msg⟩ := Parent.row_of_request batch rows.1.2 (by decide) asked
  obtain ⟨a, place⟩ := row.place
  have live := row.active.live
  simp only [Parent.directParents, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl <;>
    simp only [Parent.directParent, List.map_cons, digest_total, total,
      List.cons_append, List.nil_append, List.cons.injEq] at msg <;>
    obtain ⟨_, _, _, _, _, _, _, rank, _, root⟩ := msg <;> rw [← rank, ← root]
  · exact ⟨_, admits_direct checked (x := positive) (by simp [directs]) place live⟩
  · exact ⟨_, admits_direct checked (x := prop) (by simp [directs]) place live⟩

/-- A row that reads the scalars and the root of a nested block reads an admitted
rank and its root. -/
theorem admits_read (batch : Batch key params pvs heights traces events)
    (checked : Nested.Publication.checkInventory key = true) (compress : UnitCompressLogged log events)
    {b f axioms : F} {rest : List F} {root : Digest} (len : root.length = 8)
    (scalars : ((222, b :: f :: q :: rest), (1 : F)) ∈ events)
    (sent : ((411, [b, f] ++ root ++ [axioms]), (1 : F)) ∈ events) :
    ∃ s, Admits key params pvs traces events log q root s := by
  have header := Nested.Publication.header_checked checked
  obtain ⟨i, h, T, block, rfl, rfl, tables, _⟩ := tables_of_read batch header scalars
  have read := header_read batch header block scalars rfl
  simp only [hdr, Nested.Header.member, List.map_cons, total, List.cons.injEq, true_and] at read
  rw [read.1]
  exact admits_nested batch header block tables (root_opens batch checked compress block tables len sent)

/-- A row that publishes a member commits to the root of the block that is
admitted at its rank. -/
theorem admits_place (batch : Batch key params pvs heights traces events) (checks : Checks key)
    (compress : UnitCompressLogged log events) {p : Place} {a : Air} {out : List Event}
    (h : Published key params events q id at_ p a r out) (place : RowAt key pvs traces p.air j a r) :
    ∃ s, Admits key params pvs traces events log q (rowDigest r p.root) s := by
  have sealed := checks.relative.sealed
  have live : cell r.cur p.gate = 1 := h.active.live
  have listed := h.listed
  rw [← h.rank]
  have airId := h.airId
  have child {b : Parent.Block} (among : b ∈ Parent.directCtors) (air : a.id = 214) (shape : b.air = 214)
      (on : cell r.cur b.gate = 1) : Active params events (Parent.directChild b) r :=
    Parent.listed_active batch checks.parents.rows (List.mem_cons_of_mem _ (List.mem_map_of_mem among))
      h.member (air.trans shape.symm) h.accepted h.included on
  have nested {m : LevelNorm.Member} (among : m ∈ Nested.Publication.publishers) (air : a.id = 242)
      (on : cell r.cur m.selector = 1) : Active params events m r :=
    publisher_active batch checks.parents.publication among h.member air h.accepted h.included on
  simp only [places, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 2
    · exact admits_member batch sealed (Seal.row_of_selected batch sealed (by simp [Seal.rows]) place live)
  · exact admits_ctor batch sealed (Seal.row_of_selected batch sealed (by simp [Seal.rows]) place live)
  iterate 2
    · exact ⟨_, admits_direct checks.admissions (x := empty) (by simp [directs]) place live⟩
  iterate 2
    · exact ⟨_, admits_direct checks.admissions (x := positive) (by simp [directs]) place live⟩
  iterate 2
    · exact ⟨_, admits_direct checks.admissions (x := prop) (by simp [directs]) place live⟩
  · exact admits_child batch checks.parents.rows checks.admissions
      (child (b := Parent.plainCtor) (by simp [Parent.directCtors]) airId rfl live)
  · exact admits_child batch checks.parents.rows checks.admissions
      (child (b := Parent.recursiveCtor) (by simp [Parent.directCtors]) airId rfl live)
  · exact admits_child batch checks.parents.rows checks.admissions
      (child (b := Parent.laterCtor) (by simp [Parent.directCtors]) airId rfl live)
  iterate 2
    · have row := nested (m := publishType) (by simp [Nested.Publication.publishers]) airId live
      have rank := row.column (col := 236) (rhs := c 163) (List.mem_append_left _ (by decide))
      have scalars := row.request (bus := 222) (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145,
        c 133, c 151, c 136, c 139, c 148, c 154, c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))
      have root := row.request (bus := 411) (message := [c 67, c 118] ++ digest 241 ++ [c 56])
        (List.mem_append_left _ (by decide))
      simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total] at rank scalars root
      rw [← rank] at scalars
      exact admits_read batch checks.parents.publication compress (by simp [rowDigest]) scalars root
  · have row := nested (m := publishAux) (by simp [Nested.Publication.publishers]) airId live
    have rank := row.column (col := 234) (rhs := c 152) (List.mem_append_left _ (by decide))
    have scalars := row.request (bus := 222) (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134,
      c 122, c 140, c 125, c 128, c 137, c 143, c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide))
    have root := row.request (bus := 411) (message := [c 67, c 107] ++ digest 239 ++ [c 56])
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total] at rank scalars root
    rw [← rank] at scalars
    exact admits_read batch checks.parents.publication compress (by simp [rowDigest]) scalars root
  · have row := nested (m := publishCtor) (by simp [Nested.Publication.publishers]) airId live
    have rank := row.column (col := 258) (rhs := c 179) (List.mem_append_left _ (by decide))
    have scalars := row.request (bus := 222) (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161,
      c 143, c 167, c 146, c 155, c 164, c 170, c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide))
    have root := row.request (bus := 411) (message := [c 67, c 116] ++ digest 263 ++ [c 56])
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total] at rank scalars root
    rw [← rank] at scalars
    exact admits_read batch checks.parents.publication compress (by simp [rowDigest]) scalars root

end VLean.K.Family.Common
