import Proof.K.Nested.Publication.Rules

/-! Every entry of the tables has its publication row. A header row requests
the anchor that only an admission row gives. The admission row requests the
state of bus 412 after the last recursor, and each recursor's row requests the
state of bus 413 after its last rule. Both chains advance by one index. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (on eq need natural)
open Judgment.Normal (Active)
open Header (Row hdr member splitAt Recovers Tables MemData CtorData RecData RuleData header_read ofNat_val
  val_ofNat succ_val bus228 recOrig recAux)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r ra : Frame} {j : Nat} {T : Tables} {arena : Nat → Vector F 8}

/-- The row that publishes the rule at an index of a recursor. -/
def RuleRow (params : Array F) (events : List Event) (b f i n : F) (r : Frame) : Prop :=
  (Active params events publishCtor r ∧ cell r.cur 67 = b ∧ cell r.cur 116 = f ∧ cell r.cur 128 = i ∧
    cell r.cur 134 = n) ∨
  (Active params events publishRule r ∧ cell r.cur 67 = b ∧ cell r.cur 98 = f ∧ cell r.cur 110 = i ∧
    cell r.cur 116 = n)

private theorem below_succ {n : Nat} {i : F} (bound : i.val < 2 ^ 28) (lt : n < (1 + i).val) :
    n < i.val ∨ ofNat n = i := by
  rw [succ_val bound] at lt
  rcases Nat.lt_or_ge n i.val with less | ge
  · exact .inl less
  · right
    rw [show n = i.val by omega, ofNat_val]

theorem recursor_rows_below (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f i : F} {rest : List F}
    (sent : ((412, b :: f :: i :: rest), (1 : F)) ∈ events) :
    ∀ n < i.val, ∃ ra, RecursorRow params events b f (ofNat n) ra := by
  generalize size : i.val = m
  induction m using Nat.strong_induction_on generalizing i rest with
  | ind m ih =>
  intro n lt
  rw [← size] at lt
  obtain ⟨rule, among, r', live, msg⟩ := outer_state batch checked sent
  simp only [outerRows, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · simp only [admission, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    rw [← msg.2.2.1] at lt
    exact absurd lt (Nat.not_lt_zero n)
  · simp only [publishType, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, _⟩ := msg
    have bound := live.natBound (col := 121) (by decide)
    have next := succ_val bound
    have prior := live.request (bus := 412) (message := [c 67, c 118, c 121, c 160, c 233] ++ digest 256)
      (List.mem_append_left _ (by decide))
    rcases below_succ bound lt with less | same
    · exact ih _ (by change (cell r'.cur 121).val < m; omega) prior rfl n less
    · exact ⟨r', .inl ⟨live, rfl, rfl, same.symm⟩⟩
  · simp only [publishAux, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, _⟩ := msg
    have bound := live.natBound (col := 110) (by decide)
    have next := succ_val bound
    have prior := live.request (bus := 412) (message := [c 67, c 107, c 110, c 149, c 231] ++ digest 254)
      (List.mem_append_left _ (by decide))
    rcases below_succ bound lt with less | same
    · exact ih _ (by change (cell r'.cur 110).val < m; omega) prior rfl n less
    · exact ⟨r', .inr ⟨live, rfl, rfl, same.symm⟩⟩

theorem rule_rows_below (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f i n : F} {rest : List F}
    (sent : ((413, b :: f :: i :: n :: rest), (1 : F)) ∈ events) :
    ∀ m < n.val, ∃ ra, RuleRow params events b f i (ofNat m) ra := by
  generalize size : n.val = l
  induction l using Nat.strong_induction_on generalizing n rest with
  | ind l ih =>
  intro m lt
  rw [← size] at lt
  obtain ⟨rule, it, among, r', live, msg⟩ := inner_state batch checked sent
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
  rcases among with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [typeStart, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    rw [← msg.2.2.2.1] at lt
    exact absurd lt (Nat.not_lt_zero m)
  · simp only [auxStart, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    rw [← msg.2.2.2.1] at lt
    exact absurd lt (Nat.not_lt_zero m)
  · simp only [gives, publishCtor, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := msg
    have bound := live.natBound (col := 134) (by decide)
    have next := succ_val bound
    have prior := live.request (bus := 413) (message := [c 67, c 116, c 128, c 134, c 176] ++ digest 314)
      (List.mem_append_left _ (by decide))
    rcases below_succ bound lt with less | same
    · exact ih _ (by change (cell r'.cur 134).val < l; omega) prior rfl m less
    · exact ⟨r', .inl ⟨live, rfl, rfl, rfl, same.symm⟩⟩
  · simp only [gives, publishRule, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := msg
    have bound := live.natBound (col := 116) (by decide)
    have next := succ_val bound
    have prior := live.request (bus := 413) (message := [c 67, c 98, c 110, c 116, c 155] ++ digest 293)
      (by decide)
    rcases below_succ bound lt with less | same
    · exact ih _ (by change (cell r'.cur 116).val < l; omega) prior rfl m less
    · exact ⟨r', .inr ⟨live, rfl, rfl, rfl, same.symm⟩⟩

section
variable (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
  (h : Row key params pvs traces events hdr j r)
include batch checked h

/-- Every header row has its admission row. -/
theorem admission_of_header : ∃ ra, Active params events admission ra ∧ cell ra.cur 56 = cell r.cur 56 ∧
    cell ra.cur 74 = cell r.cur 80 := by
  have sent := h.active.request (bus := 402) (message := [c 56, c 80, c 167]) (by decide)
  obtain ⟨ra, live, msg⟩ := anchor_row batch checked sent
  simp only [anchor, List.map_cons, List.map_nil, total, List.cons.injEq] at msg
  exact ⟨ra, live, msg.1, msg.2.1⟩

variable (tables : Recovers key params pvs traces events r T)
include tables

/-- Every recursor of the tables has its publication row. -/
theorem recursor_rows {i : Nat} (below : i < T.recs.length) :
    ∃ ra, RecursorRow params events (cell r.cur 56) (cell r.cur 80) (ofNat i) ra := by
  obtain ⟨ra, live, block, first⟩ := admission_of_header batch checked h
  have read := header_read batch (header_checked checked) h (live.request (bus := 222)
    (message := [c 56, c 74, c 116, c 110, c 95, c 83, c 80, c 98, c 86, c 104, c 89, c 92, c 101, c 107, c 119,
      c 125, c 77, c 122]) (by decide)) first
  simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at read
  have count := read.2.2.2.2.2.2.2.1
  have last := live.request (bus := 412) (message := [c 56, c 74, c 98, c 113, c 101] ++ digest 153) (by decide)
  simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first, count] at last
  exact recursor_rows_below batch checked last i (tables.recs_length ▸ below)

/-- Every rule of the tables has its publication row. -/
theorem rule_rows {i n : Nat} {x : RecData} (at_ : T.recs[i]? = some x) (below : n < x.rules.length) :
    ∃ ra, RuleRow params events (cell r.cur 56) (cell r.cur 80) (ofNat i) (ofNat n) ra := by
  have header := header_checked checked
  have small := (List.getElem?_eq_some_iff.mp at_).1
  have index : (ofNat i).val = i := val_ofNat (tables.recs_length ▸ small)
  obtain ⟨ra, start⟩ := recursor_rows batch checked h tables small
  rcases start with ⟨live, block, first, same⟩ | ⟨live, block, first, same⟩
  · have read := live.request (bus := 228)
      (message := [c 67, c 118, c 121, c 184, c 178, c 208, c 181, c 211, c 166, c 169])
      (List.mem_append_left _ (by decide))
    have last := live.request (bus := 413) (message := [c 67, c 118, c 121, c 181, c 160] ++ digest 321)
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first, same] at read last
    obtain ⟨x', at', _, _, _, count, _⟩ := tables.rec_read batch header h read
    rw [index, at_] at at'
    cases at'
    exact rule_rows_below batch checked last n (count ▸ below)
  · have read := live.request (bus := 228)
      (message := [c 67, c 107, c 110, c 176, c 167, c 203, c 170, c 209, c 155, c 158])
      (List.mem_append_left _ (by decide))
    have last := live.request (bus := 413) (message := [c 67, c 107, c 110, c 170, c 149] ++ digest 303)
      (List.mem_append_left _ (by decide))
    simp only [List.map_append, List.map_cons, List.map_nil, digest_total, total, block, first, same] at read last
    obtain ⟨x', at', _, _, _, count, _⟩ := tables.rec_read batch header h read
    rw [index, at_] at at'
    cases at'
    exact rule_rows_below batch checked last n (count ▸ below)

/-- The recursor of a member has one rule for each constructor. -/
theorem original_count {i : Nat} {x : RecData} {m : MemData} (at_ : T.recs[i]? = some x)
    (memAt : T.members[i]? = some m) : x.rules.length = m.ctors.length := by
  have header := header_checked checked
  have small := (List.getElem?_eq_some_iff.mp memAt).1
  have index : (ofNat i).val = i := val_ofNat (tables.members_length ▸ small)
  obtain ⟨count, len, rule, among, j', r', row, msg⟩ := (tables.recs at_).row
  have live := row.active
  simp only [bus228, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl
  · simp only [recOrig, member, RecData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨block, first, same, _, _, _, rules, _⟩ := msg
    have parent := live.request (bus := 226)
      (message := [c 59, c 83, c 222, c 130, c 178, c 190, c 154, c 163]) (by decide)
    simp only [List.map_cons, List.map_nil, total, block, first, same] at parent
    obtain ⟨m', at', _, _, sameCount, _⟩ := tables.member_read batch header h parent
    rw [index, memAt] at at'
    cases at'
    rw [sameCount, ← len, rules]
  · simp only [recAux, member, RecData.message, List.map_cons, List.map_nil, total, List.cons.injEq,
      and_true] at msg
    obtain ⟨_, first, same, _⟩ := msg
    have scalar := header_read batch header h (live.request (bus := 222)
      (message := [c 59, c 83, c 177, c 160, c 142, c 114, c 111, c 145, c 130, c 154, c 133, c 139, c 151,
        c 157, c 189, c 232, c 108, c 199]) (by decide)) first
    simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at scalar
    have size := scalar.2.2.2.2.2.2.1
    have le := le_of_diff (b := cell r'.cur 111) (a := cell r'.cur 180) (live.natBound (col := 111) (by decide))
      (live.bound (s := splitAt 5 ((c 111 *ₑ k (-1)) +ₑ c 180) 269) (by decide) live.live)
      (by simp only [splitAt, total]; grind)
    rw [size, same, index, ← tables.members_length] at le
    omega

omit batch checked in
theorem members_le : T.members.length ≤ T.recs.length := by
  have small := h.active.natBound (col := 99) (by decide)
  have aux := h.active.natBound (col := 112) (by decide)
  have sum := h.active.column (col := 124) (rhs := c 99 +ₑ c 112) (by decide)
  simp only [total] at sum
  rw [tables.members_length, tables.recs_length]
  exact le_of_diff small aux sum.symm

variable (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true)
  (compress : UnitCompressLogged log events) (replay : SetupReplay arena params log)
include arrays get compress replay

/-- The converse of the publication facts. Every entry of the tables of a
header row has a selected publication row, so its slot is published. -/
theorem entries_published {role i n kind slot arity type : F}
    (entry : Entry r T role i n kind slot arity type) :
    ∃ address, Published log events r T role i n slot address := by
  have full := members_le h tables
  cases id entry with
  | recursor at_ =>
    obtain ⟨ra, start⟩ := recursor_rows batch checked h tables (List.getElem?_eq_some_iff.mp at_).1
    rw [ofNat_val] at start
    obtain ⟨slot, address, own⟩ := RecursorRow.published batch checked h tables compress replay start
    exact ⟨address, own.slot_eq entry ▸ own⟩
  | former at_ =>
    have below := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨ra, start⟩ := recursor_rows batch checked h tables (Nat.lt_of_lt_of_le below full)
    rw [ofNat_val] at start
    rcases start with ⟨live, block, first, rfl⟩ | ⟨live, block, first, rfl⟩
    · have own := original_former batch checked compress replay h tables arrays get live block first
      exact ⟨_, own.slot_eq entry ▸ own⟩
    · have above := (auxiliary_recursor batch checked compress replay h tables live block first).2.2
      omega
  | ctor at_ ctorAt =>
    have below := (List.getElem?_eq_some_iff.mp at_).1
    have recAt := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le below full)
    have count := original_count batch checked h tables recAt at_
    obtain ⟨ra, start⟩ := rule_rows batch checked h tables recAt
      (count ▸ (List.getElem?_eq_some_iff.mp ctorAt).1)
    rw [ofNat_val, ofNat_val] at start
    rcases start with ⟨live, block, first, rfl, rfl⟩ | ⟨live, block, first, rfl, _⟩
    · have own := (original_ctor batch checked compress replay h tables live block first).1
      exact ⟨_, own.slot_eq entry ▸ own⟩
    · have above := index_ge batch h tables live (col := 110) block (by decide) (lo := 250) (by decide)
      omega

end

end VLean.K.Nested.Publication
