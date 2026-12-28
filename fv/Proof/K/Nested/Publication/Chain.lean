import Proof.K.Nested.Publication.Root

/-! Every publication row belongs to an admitted block.

A state on bus 412 follows from the state at the previous index, and the first
state comes from the admission row of the same block and first rank. A state on
bus 413 leads back to the row of its recursor, which requests a state on bus
412. The admission row requests the certificate of the block. -/

set_option autoImplicit false
namespace VLean.K.Nested.Publication
open Swirl J0 Expressions ExportCore GroupedExport
open LevelNorm (on eq need natural)
open Judgment.Normal (Active)
open Header (Row hdr member scalars header_read succ_val)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {j : Nat}

theorem admission_of_outer (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f i : F} {rest : List F}
    (sent : ((412, b :: f :: i :: rest), (1 : F)) ∈ events) :
    ∃ ra, Active params events admission ra ∧ cell ra.cur 56 = b ∧ cell ra.cur 74 = f := by
  generalize size : i.val = m
  induction m using Nat.strong_induction_on generalizing i rest with
  | ind m ih =>
  obtain ⟨rule, among, r', live, msg⟩ := outer_state batch checked sent
  simp only [outerRows, List.mem_cons, List.not_mem_nil, or_false] at among
  rcases among with rfl | rfl | rfl
  · simp only [admission, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    exact ⟨r', live, msg.1, msg.2.1⟩
  · simp only [publishType, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, _⟩ := msg
    have next := succ_val (live.natBound (col := 121) (by decide))
    have prior := live.request (bus := 412) (message := [c 67, c 118, c 121, c 160, c 233] ++ digest 256)
      (List.mem_append_left _ (by decide))
    exact ih _ (by change (cell r'.cur 121).val < m; omega) prior rfl
  · simp only [publishAux, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, _⟩ := msg
    have next := succ_val (live.natBound (col := 110) (by decide))
    have prior := live.request (bus := 412) (message := [c 67, c 107, c 110, c 149, c 231] ++ digest 254)
      (List.mem_append_left _ (by decide))
    exact ih _ (by change (cell r'.cur 110).val < m; omega) prior rfl

/-- The row that publishes the recursor at an index of a block. -/
def RecursorRow (params : Array F) (events : List Event) (b f i : F) (r : Frame) : Prop :=
  (Active params events publishType r ∧ cell r.cur 67 = b ∧ cell r.cur 118 = f ∧ cell r.cur 121 = i) ∨
  (Active params events publishAux r ∧ cell r.cur 67 = b ∧ cell r.cur 107 = f ∧ cell r.cur 110 = i)

theorem RecursorRow.admission (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f i : F} (h : RecursorRow params events b f i r) :
    ∃ ra, Active params events admission ra ∧ cell ra.cur 56 = b ∧ cell ra.cur 74 = f := by
  rcases h with ⟨live, rfl, rfl, rfl⟩ | ⟨live, rfl, rfl, rfl⟩
  · exact admission_of_outer batch checked
      (live.request (bus := 412) (message := [c 67, c 118, c 121, c 160, c 233] ++ digest 256)
        (List.mem_append_left _ (by decide)))
  · exact admission_of_outer batch checked
      (live.request (bus := 412) (message := [c 67, c 107, c 110, c 149, c 231] ++ digest 254)
        (List.mem_append_left _ (by decide)))

/-- A state of a rule chain leads back to the row of the same recursor. -/
theorem recursor_of_inner (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {b f i n : F} {rest : List F}
    (sent : ((413, b :: f :: i :: n :: rest), (1 : F)) ∈ events) :
    ∃ ra, RecursorRow params events b f i ra := by
  generalize size : n.val = m
  induction m using Nat.strong_induction_on generalizing n rest with
  | ind m ih =>
  obtain ⟨rule, it, among, r', live, msg⟩ := inner_state batch checked sent
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at among
  rcases among with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [typeStart, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    exact ⟨r', .inl ⟨live, msg.1, msg.2.1, msg.2.2.1⟩⟩
  · simp only [auxStart, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    exact ⟨r', .inr ⟨live, msg.1, msg.2.1, msg.2.2.1⟩⟩
  · simp only [gives, publishCtor, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := msg
    have next := succ_val (live.natBound (col := 134) (by decide))
    have prior := live.request (bus := 413) (message := [c 67, c 116, c 128, c 134, c 176] ++ digest 314)
      (List.mem_append_left _ (by decide))
    exact ih _ (by change (cell r'.cur 134).val < m; omega) prior rfl
  · simp only [gives, publishRule, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := msg
    have next := succ_val (live.natBound (col := 116) (by decide))
    have prior := live.request (bus := 413) (message := [c 67, c 98, c 110, c 116, c 155] ++ digest 293)
      (by decide)
    exact ih _ (by change (cell r'.cur 116).val < m; omega) prior rfl

/-- What the admission row requests for the block of a header row: its
certificate (bus 408), the point admission span at the header's rank, and the
public mode of the batch. -/
structure Certified (events : List Event) (r : Frame) : Prop where
  certificate : ((408, [cell r.cur 56, cell r.cur 80]), (1 : F)) ∈ events
  span : ((59, [1, cell r.cur 56, cell r.cur 80, cell r.cur 167]), (1 : F)) ∈ events
  mode : ((121, [0]), (1 : F)) ∈ events

theorem certified_of_admission (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (found : ∃ ra, Active params events admission ra ∧ cell ra.cur 56 = cell r.cur 56 ∧
      cell ra.cur 74 = cell r.cur 80) : Certified events r := by
  obtain ⟨ra, live, block, first⟩ := found
  have certificate := live.request (bus := 408) (message := [c 56, c 74]) (by decide)
  have span := live.request (bus := 59) (message := [k 1, c 56, c 74, c 132]) (by decide)
  have mode := live.request (bus := 121) (message := [k 0]) (by decide)
  have rank := live.column (col := 116) (rhs := c 132) (by decide)
  have read := header_read batch (header_checked checked) h (live.request (bus := 222)
    (message := [c 56, c 74, c 116, c 110, c 95, c 83, c 80, c 98, c 86, c 104, c 89, c 92, c 101, c 107, c 119,
      c 125, c 77, c 122]) (by decide)) first
  simp only [hdr, member, List.map_cons, List.map_nil, total, List.cons.injEq] at read certificate span mode rank
  obtain ⟨_, _, q, _⟩ := read
  rw [block, first] at certificate span
  rw [← rank, q] at span
  exact ⟨certificate, span, mode⟩

end VLean.K.Nested.Publication
