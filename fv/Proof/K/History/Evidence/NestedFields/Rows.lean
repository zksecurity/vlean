import Proof.K.Nested.Publication
import Proof.K.Family.RecData.Request

/-! The publication rows of a nested block, with their positions in the trace.

`Nested.Publication.recursor_rows` and `rule_rows` give a selected row for each
entry of the tables, but they do not say which row of the trace it is. The rows
of the recursors form a chain on bus 412 and the rows of the rules one chain on
bus 413 for each recursor. The state after a row is requested by the next row,
or by the row that closes the chain. The provider of this request has a
position in the trace, and it is the row of the entry. -/

set_option autoImplicit false
namespace VLean.K.History.NestedFields
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (Member)
open Judgment.Normal (Active)
open Nested.Publication
open Nested.Header (Row RowAt hdr member Recovers Tables RecData contains header_read emits_of_mem ofNat_val
  val_ofNat succ_val)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {j : Nat} {T : Tables}

/-- A unit request on a chain bus is answered at a position of the trace. -/
theorem placed_of_request {bus : Nat} {sites : List GroupedExport.Site} {message : List F}
    (batch : Batch key params pvs heights traces events)
    (guard : checkBus bus sites key = true) (internal : bus ≠ 2)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ s ∈ sites, ∃ i a ra, RowAt key pvs traces s.air i a ra ∧ s.check a = true ∧ cell ra.cur s.gate = 1 ∧
      s.provider.message.map (total params ra) = message := by
  obtain ⟨_, balanced, boundary⟩ := batch.balance
  have bound := Generated.event_bound (Generated.decodeCheckedKernel_iff.mp batch.decoded).1 batch.evaluation
  obtain ⟨m, provided, nz, no⟩ := Stores.match_local balanced bound boundary internal sent
  obtain ⟨s, site⟩ := emits_of_mem batch.evaluation provided
  obtain ⟨a, ra, it, place, airId, among, at_, eq⟩ := site.origin batch
  obtain ⟨out, accepted, _⟩ := place.checked batch.evaluation
  have inv := List.all_eq_true.mp (List.all_eq_true.mp guard _ among) it (List.fst_mem_of_mem_zipIdx at_)
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have mass : total params ra it.count = m := congrArg Prod.snd eq
  simp only [busEq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at inv
  rcases inv with bit | listed
  · have active := Range.requestCountBit_sound bit (row_total accepted).1
    rw [mass] at active
    exact (active.elim nz no).elim
  obtain ⟨t, known, fits⟩ := List.any_eq_true.mp listed
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨here, rfl⟩, live⟩, checked⟩ := fits
  exact ⟨t, known, s.row, a, ra, (airId.symm.trans here) ▸ place, checked,
    liveWhen_sound live accepted (mass ▸ nz), congrArg (fun e : Event => e.1.2) eq⟩

private theorem placed_row (batch : Batch key params pvs heights traces events) {m : Member} {i : Nat} {a : Air}
    {ra : Frame} (place : RowAt key pvs traces 242 i a ra) (content : contains m a = true)
    (live : cell ra.cur m.selector = 1) : Row key params pvs traces events m i ra :=
  let ⟨_, accepted, included⟩ := place.checked batch.evaluation
  ⟨⟨a, place⟩, active_of_row batch content accepted included live⟩

section
variable (batch : Batch key params pvs heights traces events) (checked : Nested.Publication.checkInventory key = true)
include batch checked

/-- `outer_state` with the position of the row. -/
theorem outer_placed {message : List F} (sent : ((412, message), (1 : F)) ∈ events) :
    ∃ m ∈ outerRows, ∃ i ra, Row key params pvs traces events m i ra ∧
      m.message.map (total params ra) = message := by
  have inv := checked
  simp only [Nested.Publication.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨s, among, i, a, ra, place, content, live, eq⟩ := placed_of_request batch
    (List.all_eq_true.mp inv.1.1.1 (412, outerRows.map fun m => single m (gives m)) (by simp [sites]))
    (by decide) sent
  obtain ⟨m, listed, rfl⟩ := List.mem_map.mp among
  exact ⟨m, listed, i, ra, placed_row batch place content live, eq⟩

/-- `inner_state` with the position of the row. -/
theorem inner_placed {message : List F} (sent : ((413, message), (1 : F)) ∈ events) :
    ∃ m it, (m, it) ∈ [(publishType, typeStart), (publishAux, auxStart), (publishCtor, gives publishCtor),
        (publishRule, gives publishRule)] ∧
      ∃ i ra, Row key params pvs traces events m i ra ∧ it.message.map (total params ra) = message := by
  have inv := checked
  simp only [Nested.Publication.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨s, among, i, a, ra, place, content, live, eq⟩ := placed_of_request batch
    (List.all_eq_true.mp inv.1.1.1 (413, innerSites) (by simp [sites])) (by decide) sent
  simp only [innerSites, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl | rfl
  · exact ⟨_, typeStart, by simp, i, ra, placed_row batch place content live, eq⟩
  · exact ⟨_, auxStart, by simp, i, ra, placed_row batch place content live, eq⟩
  · exact ⟨_, gives publishCtor, by simp, i, ra, placed_row batch place content live, eq⟩
  · exact ⟨_, gives publishRule, by simp, i, ra, placed_row batch place content live, eq⟩

variable (h : Row key params pvs traces events hdr j r) (tables : Recovers key params pvs traces events r T)
include h tables

/-- The state after the row of a recursor is requested. -/
private theorem outer_request {n : Nat} (below : n < T.recs.length) :
    ∃ (i : F) (rest : List F), i.val = n + 1 ∧
      ((412, cell r.cur 56 :: cell r.cur 80 :: i :: rest), (1 : F)) ∈ events := by
  rcases Nat.lt_or_ge (n + 1) T.recs.length with more | last
  · have index : (ofNat (n + 1)).val = n + 1 := val_ofNat (tables.recs_length ▸ more)
    obtain ⟨ra, start⟩ := recursor_rows batch checked h tables more
    rcases start with ⟨live, block, first, same⟩ | ⟨live, block, first, same⟩
    · have sent := live.request (bus := 412) (message := [c 67, c 118, c 121, c 160, c 233] ++ digest 256)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.map_cons, total, block, first, same] at sent
      exact ⟨_, _, index, sent⟩
    · have sent := live.request (bus := 412) (message := [c 67, c 107, c 110, c 149, c 231] ++ digest 254)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.map_cons, total, block, first, same] at sent
      exact ⟨_, _, index, sent⟩
  · obtain ⟨ra, live, block, first⟩ := admission_of_header batch checked h
    have read := header_read batch (header_checked checked) h (live.request (bus := 222)
      (message := [c 56, c 74, c 116, c 110, c 95, c 83, c 80, c 98, c 86, c 104, c 89, c 92, c 101, c 107, c 119,
        c 125, c 77, c 122]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
    have sent := live.request (bus := 412) (message := [c 56, c 74, c 98, c 113, c 101] ++ digest 153) (by decide)
    simp only [List.cons_append, List.map_cons, total, block, first, read.2.2.2.2.2.2.2.1] at sent
    exact ⟨_, _, by rw [← tables.recs_length]; omega, sent⟩

/-- **Recursors.** Each recursor of the tables has a row of selector 52 or 53
in the trace. -/
theorem recursor_placed {n : Nat} (below : n < T.recs.length) :
    ∃ i ra, (Row key params pvs traces events publishType i ra ∧ cell ra.cur 67 = cell r.cur 56 ∧
        cell ra.cur 118 = cell r.cur 80 ∧ (cell ra.cur 121).val = n) ∨
      (Row key params pvs traces events publishAux i ra ∧ cell ra.cur 67 = cell r.cur 56 ∧
        cell ra.cur 107 = cell r.cur 80 ∧ (cell ra.cur 110).val = n) := by
  obtain ⟨i, rest, index, sent⟩ := outer_request batch checked h tables below
  obtain ⟨m, among, i', ra, row, msg⟩ := outer_placed batch checked sent
  simp only [outerRows, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · simp only [admission, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    rw [← msg.2.2.1] at index
    exact absurd index (Nat.succ_ne_zero n).symm
  · simp only [publishType, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    have next := succ_val (row.active.natBound (col := 121) (by decide))
    rw [msg.2.2.1, index] at next
    exact ⟨i', ra, .inl ⟨row, msg.1, msg.2.1, by omega⟩⟩
  · simp only [publishAux, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    have next := succ_val (row.active.natBound (col := 110) (by decide))
    rw [msg.2.2.1, index] at next
    exact ⟨i', ra, .inr ⟨row, msg.1, msg.2.1, by omega⟩⟩

/-- **Members.** Each member of the tables has a row of selector 52. -/
theorem member_placed {n : Nat} (below : n < T.members.length) :
    ∃ i ra, Row key params pvs traces events publishType i ra ∧ cell ra.cur 67 = cell r.cur 56 ∧
      cell ra.cur 118 = cell r.cur 80 ∧ (cell ra.cur 121).val = n := by
  obtain ⟨i, ra, own | ⟨row, block, _, index⟩⟩ :=
    recursor_placed batch checked h tables (Nat.lt_of_lt_of_le below (members_le h tables))
  · exact ⟨i, ra, own⟩
  · have above := index_ge batch h tables row.active (col := 110) block
      (List.mem_append_left _ (by decide)) (lo := 247) (by decide)
    omega

/-- The state after the row of a rule is requested. -/
private theorem inner_request {i n : Nat} {x : RecData} (at_ : T.recs[i]? = some x) (below : n < x.rules.length) :
    ∃ (m : F) (rest : List F), m.val = n + 1 ∧
      ((413, cell r.cur 56 :: cell r.cur 80 :: ofNat i :: m :: rest), (1 : F)) ∈ events := by
  have small := (List.getElem?_eq_some_iff.mp at_).1
  have index : (ofNat i).val = i := val_ofNat (tables.recs_length ▸ small)
  have header := header_checked checked
  obtain ⟨count, len, _⟩ := (tables.recs at_).row
  rcases Nat.lt_or_ge (n + 1) x.rules.length with more | last
  · have ordinal : (ofNat (n + 1)).val = n + 1 := val_ofNat (len ▸ more)
    obtain ⟨ra, start⟩ := rule_rows batch checked h tables at_ more
    rcases start with ⟨live, block, first, same, next⟩ | ⟨live, block, first, same, next⟩
    · have sent := live.request (bus := 413) (message := [c 67, c 116, c 128, c 134, c 176] ++ digest 314)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.map_cons, total, block, first, same, next] at sent
      exact ⟨_, _, ordinal, sent⟩
    · have sent := live.request (bus := 413) (message := [c 67, c 98, c 110, c 116, c 155] ++ digest 293)
        (by decide)
      simp only [List.cons_append, List.map_cons, total, block, first, same, next] at sent
      exact ⟨_, _, ordinal, sent⟩
  · obtain ⟨ra, start⟩ := recursor_rows batch checked h tables small
    rcases start with ⟨live, block, first, same⟩ | ⟨live, block, first, same⟩
    · have read := live.request (bus := 228)
        (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
        (List.mem_append_left _ (by decide))
      have sent := live.request (bus := 413) (message := [c 67, c 118, c 121, c 181, c 160] ++ digest 321)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.map_cons, List.map_nil, total, block, first, same] at read sent
      obtain ⟨x', at', _, _, _, size, _⟩ := tables.rec_read batch header h read
      rw [index, at_] at at'
      cases at'
      exact ⟨_, _, by omega, sent⟩
    · have read := live.request (bus := 228)
        (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
        (List.mem_append_left _ (by decide))
      have sent := live.request (bus := 413) (message := [c 67, c 107, c 110, c 170, c 149] ++ digest 303)
        (List.mem_append_left _ (by decide))
      simp only [List.cons_append, List.map_cons, List.map_nil, total, block, first, same] at read sent
      obtain ⟨x', at', _, _, _, size, _⟩ := tables.rec_read batch header h read
      rw [index, at_] at at'
      cases at'
      exact ⟨_, _, by omega, sent⟩

/-- **Constructors.** Each constructor of the tables has a row of selector 54. -/
theorem ctor_placed {t n : Nat} {x : Nested.Header.MemData} (at_ : T.members[t]? = some x)
    (below : n < x.ctors.length) :
    ∃ i ra, Row key params pvs traces events publishCtor i ra ∧ cell ra.cur 67 = cell r.cur 56 ∧
      cell ra.cur 116 = cell r.cur 80 ∧ (cell ra.cur 128).val = t ∧ (cell ra.cur 134).val = n := by
  have small := (List.getElem?_eq_some_iff.mp at_).1
  have index : (ofNat t).val = t := val_ofNat (tables.members_length ▸ small)
  have recAt := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le small (members_le h tables))
  have count := original_count batch checked h tables recAt at_
  obtain ⟨m, rest, ordinal, sent⟩ := inner_request batch checked h tables recAt (count ▸ below)
  obtain ⟨m', it, among, i, ra, row, msg⟩ := inner_placed batch checked sent
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
  rcases among with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [typeStart, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    rw [← msg.2.2.2.1] at ordinal
    exact absurd ordinal (Nat.succ_ne_zero n).symm
  · simp only [auxStart, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    rw [← msg.2.2.2.1] at ordinal
    exact absurd ordinal (Nat.succ_ne_zero n).symm
  · simp only [gives, publishCtor, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    have next := succ_val (row.active.natBound (col := 134) (by decide))
    rw [msg.2.2.2.1, ordinal] at next
    exact ⟨i, ra, row, msg.1, msg.2.1, by rw [msg.2.2.1, index], by omega⟩
  · simp only [gives, publishRule, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    have above := index_ge batch h tables row.active (col := 110) msg.1 (by decide) (lo := 250) (by decide)
    rw [msg.2.2.1, index] at above
    omega

end

end VLean.K.History.NestedFields
