import Proof.K.Nested.Publication.Chain

/-! The four publication rows. A selected row publishes the slot of one entry
of the header tables, with the entry's kind, universe count and type, the rank
of the header, and an address over the entry's role and indices. The facts
hold on every selected row and do not depend on any multiplicity. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (on eq need natural)
open Judgment.Normal (Active)
open Header (Row hdr member splitAt Recovers Tables MemData CtorData RecData RuleData header_read ofNat_val
  tables_of_read)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- The entry of the tables at a role and two indices, with its slot. The
kinds are 4 for an inductive type, 5 for a constructor and 6 for a recursor. -/
inductive Entry (r : Frame) (T : Tables) : (role i n kind slot arity type : F) → Prop
  | former {i : F} {x : MemData} : T.members[i.val]? = some x →
      Entry r T 0 i 0 4 x.slot (cell r.cur 136) x.type
  | ctor {i n : F} {x : MemData} {y : CtorData} : T.members[i.val]? = some x → x.ctors[n.val]? = some y →
      Entry r T 1 i n 5 y.slot (cell r.cur 136) y.type
  | recursor {i : F} {x : RecData} : T.recs[i.val]? = some x →
      Entry r T 2 i 0 6 x.slot (cell r.cur 102 + cell r.cur 136) x.type

/-- A slot published for the entry at `role, i, n` of the tables of the
header row `r`. -/
structure Published (log : Log) (events : List Event) (r : Frame) (T : Tables) (role i n slot : F)
    (address : Digest) : Prop where
  entry : ∃ kind arity type name, Entry r T role i n kind slot arity type ∧
    SlotAt events slot kind arity type (cell r.cur 167) name address ∧
    ((75, cell r.cur 56 :: slot :: name), (1 : F)) ∈ events
  certified : Certified events r
  opens : ∃ root axioms, RootOpens log events r T root axioms ∧
    AddressOpens log events (cell r.cur 167) root role i n address
  visible : ((127, [slot, 0]), (1 : F)) ∈ events

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r ra : Frame} {j : Nat} {T : Tables} {arena : Nat → Vector F 8}

theorem lt_of_diff {a b x : F} (hb : b.val < 2 ^ 28) (hx : x.val < 2 ^ 28) (same : b + x + 1 = a) :
    b.val < a.val := by
  have h := congrArg Fin.val same
  rw [Fin.val_add, Fin.val_add] at h
  change ((b.val + x.val) % 2013265921 + 1) % 2013265921 = a.val at h
  omega

theorem le_of_diff {a b x : F} (hb : b.val < 2 ^ 28) (hx : x.val < 2 ^ 28) (same : b + x = a) :
    b.val ≤ a.val := by
  have h := congrArg Fin.val same
  rw [Fin.val_add] at h
  omega

section
variable (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
  (compress : UnitCompressLogged log events) (replay : SetupReplay arena params log)
  (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
include batch checked h tables

omit checked in
/-- The index of a row of selector 52 or 54 is below the member count. -/
theorem index_lt {m : LevelNorm.Member} (live : Active params events m ra) {col lo : Nat}
    (block : cell ra.cur 67 = cell r.cur 56) (array : Judgment.Normal.record m.selector 5 67 7 ∈ m.reads)
    (bound : natural m.selector col ∈ m.splits)
    (split : splitAt m.selector ((k (-1) +ₑ c 71) +ₑ c col *ₑ k (-1)) lo ∈ m.splits) :
    (cell ra.cur col).val < T.members.length := by
  have length := block_length batch h tables block (live.record array)
  have lt := lt_of_diff (a := cell ra.cur 71) (live.natBound bound) (live.bound split live.live)
    (by simp only [splitAt, total]; grind)
  rwa [length, tables.members_length, ofNat_val, ← tables.members_length] at lt

omit checked in
/-- The index of a row of selector 53 or 55 is not below the member count. -/
theorem index_ge {m : LevelNorm.Member} (live : Active params events m ra) {col lo : Nat}
    (block : cell ra.cur 67 = cell r.cur 56) (array : Judgment.Normal.record m.selector 5 67 7 ∈ m.reads)
    (split : splitAt m.selector (c 71 *ₑ k (-1) +ₑ c col) lo ∈ m.splits) :
    T.members.length ≤ (cell ra.cur col).val := by
  have length := block_length batch h tables block (live.record array)
  have own := h.active.natBound (col := 99) (by decide)
  rw [tables.members_length, ofNat_val] at length
  have le := le_of_diff (b := cell ra.cur 71) (a := cell ra.cur col) (length ▸ own)
    (live.bound split live.live) (by simp only [splitAt, total]; grind)
  rwa [length, ← tables.members_length] at le

include compress replay

/-- Selector 52 publishes the recursor of an original member. -/
theorem original_recursor (live : Active params events publishType ra) (block : cell ra.cur 67 = cell r.cur 56)
    (first : cell ra.cur 118 = cell r.cur 80) :
    Published log events r T 2 (cell ra.cur 121) 0 (cell ra.cur 184) (rowDigest ra 200) ∧
      cell ra.cur 236 = cell r.cur 167 ∧ (cell ra.cur 121).val < T.members.length := by
  have header := header_checked checked
  have scalar := header_read batch header h (live.request (bus := 222)
    (message := [c 67, c 118, c 163, c 157, c 142, c 130, c 127, c 145, c 133, c 151, c 136, c 139, c 148, c 154,
      c 220, c 226, c 124, c 223]) (List.mem_append_left _ (by decide))) first
  simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  obtain ⟨_, _, q, nu, _, large, _⟩ := scalar
  have rank := live.column (col := 236) (rhs := c 163) (List.mem_append_left _ (by decide))
  have kind := live.column (col := 185) (rhs := k 6) (List.mem_append_left _ (by decide))
  have arity := live.column (col := 186) (rhs := c 130 +ₑ c 157) (List.mem_append_left _ (by decide))
  have own := live.column (col := 191) (rhs := c 236) (List.mem_append_left _ (by decide))
  simp only [total] at rank kind arity own
  rw [q] at rank
  have read := live.request (bus := 228)
    (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
    (List.mem_append_left _ (by decide))
  have root := live.request (bus := 411) (message := [c 67, c 118] ++ digest 241 ++ [c 56])
    (List.mem_append_left _ (by decide))
  have family := live.request (bus := 75) (message := [c 67, c 184] ++ digest 192)
    (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root family
  obtain ⟨x, at_, slot, _⟩ := tables.rec_read batch header h read
  have record := slot_at live (start := 184) (List.mem_append_left _ (by decide))
  obtain ⟨type, count, _⟩ := (slot.symm ▸ record).agrees batch (recursor_slot batch header h tables at_)
  rw [kind, count, type, own, rank] at record
  obtain ⟨visible, opened⟩ := recAddress.opens batch (privacy_checked checked) replay compress live.live
    (fun e he => live.zero (List.mem_append_right _ (List.mem_append_left _ he)))
    (fun it hit => live.send (List.mem_append_right _ (List.mem_append_left _ hit)))
  have opened : AddressOpens log events (cell ra.cur 236) (rowDigest ra 241) 2 (cell ra.cur 121) 0
    (rowDigest ra 200) := opened
  rw [rank] at opened
  refine ⟨⟨⟨_, _, _, _, slot ▸ .recursor at_, record, family⟩,
    certified_of_admission batch checked h (RecursorRow.admission batch checked (.inl ⟨live, block, first, rfl⟩)),
    ⟨_, _, root_opens batch checked compress h tables (rowDigest_length _ _) root, opened⟩, visible⟩, rank, ?_⟩
  exact index_lt batch h tables live block (List.mem_append_left _ (by decide)) (by decide)
    (lo := 249) (by decide)

/-- Selector 52 also publishes the inductive type of the same member. -/
theorem original_former (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true)
    (live : Active params events publishType ra) (block : cell ra.cur 67 = cell r.cur 56)
    (first : cell ra.cur 118 = cell r.cur 80) :
    Published log events r T 0 (cell ra.cur 121) 0 (cell ra.cur 74) (rowDigest ra 90) := by
  have header := header_checked checked
  obtain ⟨own, rankEq, below⟩ := original_recursor batch checked compress replay h tables live block first
  have kind := live.column (col := 75) (rhs := k 4) (List.mem_append_left _ (by decide))
  have rank := live.column (col := 81) (rhs := c 236) (List.mem_append_left _ (by decide))
  have tag := live.column (col := 110) (rhs := k 3) (List.mem_append_left _ (by decide))
  have target := live.column (col := 111) (rhs := c 74) (List.mem_append_left _ (by decide))
  simp only [total] at kind rank tag target
  have entry := live.request (bus := 8) (message := [c 67, c 121, c 109]) (List.mem_append_left _ (by decide))
  have const := live.record (bus := 3) (start := 109) (width := 9) (List.mem_append_left _ (by decide))
  have family := live.request (bus := 75) (message := [c 67, c 74] ++ digest 82)
    (List.mem_append_left _ (by decide))
  have root := live.request (bus := 411) (message := [c 67, c 118] ++ digest 241 ++ [c 56])
    (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at entry family root
  change ((3, cell ra.cur 109 :: cell ra.cur 110 :: cell ra.cur 111 :: L.cols ra.cur 112 6), (1 : F)) ∈ events at const
  -- The array entry of the row is the entry that the member row read.
  have at_ := List.getElem?_eq_getElem below
  obtain ⟨⟨entry', rest, entryAt, const'⟩, read⟩ := member_slot batch header h tables at_
  rw [ofNat_val] at entryAt
  have same := entry_unique batch arrays get entry entryAt
  rw [same] at const
  have slot : cell ra.cur 74 = _ :=
    target.symm.trans (List.cons.inj (List.cons.inj (record_agree batch (by decide) const const')).2).1
  have record := slot_at live (start := 74) (List.mem_append_left _ (by decide))
  obtain ⟨type, count, _⟩ := (slot ▸ record).agrees batch read
  rw [kind, count, type, rank, rankEq] at record
  obtain ⟨visible, opened⟩ := indAddress.opens batch (privacy_checked checked) replay compress live.live
    (fun e he => live.zero (List.mem_append_right _ (List.mem_append_right _ he)))
    (fun it hit => live.send (List.mem_append_right _ (List.mem_append_right _ hit)))
  have opened : AddressOpens log events (cell ra.cur 236) (rowDigest ra 241) 0 (cell ra.cur 121) 0
    (rowDigest ra 90) := opened
  rw [rankEq] at opened
  exact ⟨⟨_, _, _, _, slot ▸ .former at_, record, family⟩, own.certified,
    ⟨_, _, root_opens batch checked compress h tables (rowDigest_length _ _) root, opened⟩, visible⟩

/-- Selector 53 publishes an auxiliary recursor. -/
theorem auxiliary_recursor (live : Active params events publishAux ra) (block : cell ra.cur 67 = cell r.cur 56)
    (first : cell ra.cur 107 = cell r.cur 80) :
    Published log events r T 2 (cell ra.cur 110) 0 (cell ra.cur 176) (rowDigest ra 192) ∧
      cell ra.cur 234 = cell r.cur 167 ∧ T.members.length ≤ (cell ra.cur 110).val := by
  have header := header_checked checked
  have scalar := header_read batch header h (live.request (bus := 222)
    (message := [c 67, c 107, c 152, c 146, c 131, c 119, c 116, c 134, c 122, c 140, c 125, c 128, c 137, c 143,
      c 218, c 224, c 113, c 221]) (List.mem_append_left _ (by decide))) first
  simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  obtain ⟨_, _, q, nu, _, large, _⟩ := scalar
  have rank := live.column (col := 234) (rhs := c 152) (List.mem_append_left _ (by decide))
  have kind := live.column (col := 177) (rhs := k 6) (List.mem_append_left _ (by decide))
  have own := live.column (col := 183) (rhs := c 234) (List.mem_append_left _ (by decide))
  simp only [total] at rank kind own
  rw [q] at rank
  have read := live.request (bus := 228)
    (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
    (List.mem_append_left _ (by decide))
  have root := live.request (bus := 411) (message := [c 67, c 107] ++ digest 239 ++ [c 56])
    (List.mem_append_left _ (by decide))
  have family := live.request (bus := 75) (message := [c 67, c 176] ++ digest 184)
    (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root family
  obtain ⟨x, at_, slot, _⟩ := tables.rec_read batch header h read
  have record := slot_at live (start := 176) (List.mem_append_left _ (by decide))
  obtain ⟨type, count, _⟩ := (slot.symm ▸ record).agrees batch (recursor_slot batch header h tables at_)
  rw [kind, count, type, own, rank] at record
  obtain ⟨visible, opened⟩ := auxAddress.opens batch (privacy_checked checked) replay compress live.live
    (fun e he => live.zero (List.mem_append_right _ he)) (fun it hit => live.send (List.mem_append_right _ hit))
  have opened : AddressOpens log events (cell ra.cur 234) (rowDigest ra 239) 2 (cell ra.cur 110) 0
    (rowDigest ra 192) := opened
  rw [rank] at opened
  refine ⟨⟨⟨_, _, _, _, slot ▸ .recursor at_, record, family⟩,
    certified_of_admission batch checked h (RecursorRow.admission batch checked (.inr ⟨live, block, first, rfl⟩)),
    ⟨_, _, root_opens batch checked compress h tables (rowDigest_length _ _) root, opened⟩, visible⟩, rank, ?_⟩
  exact index_ge batch h tables live block (List.mem_append_left _ (by decide)) (lo := 247) (by decide)

/-- Selector 54 publishes a constructor of an original member. -/
theorem original_ctor (live : Active params events publishCtor ra) (block : cell ra.cur 67 = cell r.cur 56)
    (first : cell ra.cur 116 = cell r.cur 80) :
    Published log events r T 1 (cell ra.cur 128) (cell ra.cur 134) (cell ra.cur 74) (rowDigest ra 90) ∧
      cell ra.cur 258 = cell r.cur 167 := by
  have header := header_checked checked
  have scalar := header_read batch header h (live.request (bus := 222)
    (message := [c 67, c 116, c 179, c 173, c 158, c 140, c 137, c 161, c 143, c 167, c 146, c 155, c 164, c 170,
      c 236, c 251, c 131, c 239]) (List.mem_append_left _ (by decide))) first
  simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
  have q := scalar.2.2.1
  have rank := live.column (col := 258) (rhs := c 179) (List.mem_append_left _ (by decide))
  have kind := live.column (col := 75) (rhs := k 5) (List.mem_append_left _ (by decide))
  have own := live.column (col := 81) (rhs := c 258) (List.mem_append_left _ (by decide))
  simp only [total] at rank kind own
  rw [q] at rank
  have read := live.request (bus := 227) (message := [c 67, c 116, c 128, c 134, c 74, c 149, c 98, c 107])
    (List.mem_append_left _ (by decide))
  have root := live.request (bus := 411) (message := [c 67, c 116] ++ digest 263 ++ [c 56])
    (List.mem_append_left _ (by decide))
  have family := live.request (bus := 75) (message := [c 67, c 74] ++ digest 82)
    (List.mem_append_left _ (by decide))
  have state := live.request (bus := 413) (message := [c 67, c 116, c 128, c 134, c 176] ++ digest 314)
    (List.mem_append_left _ (by decide))
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first] at read root family state
  obtain ⟨x, y, at_, ctorAt, slot, _⟩ := tables.ctor_read batch header h read
  have record := slot_at live (start := 74) (List.mem_append_left _ (by decide))
  obtain ⟨type, count, _⟩ := (slot.symm ▸ record).agrees batch
    (Header.ctor_facts batch header h tables at_ ctorAt).slot
  rw [kind, count, type, own, rank] at record
  obtain ⟨visible, opened⟩ := ctorAddress.opens batch (privacy_checked checked) replay compress live.live
    (fun e he => live.zero (List.mem_append_right _ he)) (fun it hit => live.send (List.mem_append_right _ hit))
  have opened : AddressOpens log events (cell ra.cur 258) (rowDigest ra 263) 1 (cell ra.cur 128)
    (cell ra.cur 134) (rowDigest ra 90) := opened
  rw [rank] at opened
  obtain ⟨rs, start⟩ := recursor_of_inner batch checked state
  exact ⟨⟨⟨_, _, _, _, slot ▸ .ctor at_ ctorAt, record, family⟩,
    certified_of_admission batch checked h (start.admission batch checked),
    ⟨_, _, root_opens batch checked compress h tables (rowDigest_length _ _) root, opened⟩, visible⟩, rank⟩

end

end VLean.K.Nested.Publication
