import Proof.K.History.Evidence.NestedFields.Rows

/-! The publication rows of the rules of a nested block, with their positions
in the trace. `ctor_placed` finds the row of each constructor. Here each rule of
each recursor has one: a row of selector 54 for an original recursor and a row
of selector 55 for an auxiliary one. The chain on bus 413 gives the row, so no
request on bus 82 is needed. -/

set_option autoImplicit false
namespace VLean.K.History.NestedFields
open Swirl J0 Expressions ExportCore
open Nested.Publication
open Nested.Header (Row hdr member Recovers Tables RecData val_ofNat succ_val)
open private inner_request from Proof.K.History.Evidence.NestedFields.Rows

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {r : Frame} {j : Nat} {T : Tables}

/-- **Rules.** Each rule of the tables has a row of selector 54 or 55 in the
trace. -/
theorem rule_placed (batch : Batch key params pvs heights traces events)
    (checked : Nested.Publication.checkInventory key = true) (h : Row key params pvs traces events hdr j r)
    (tables : Recovers key params pvs traces events r T) {i n : Nat} {x : RecData} (at_ : T.recs[i]? = some x)
    (below : n < x.rules.length) :
    ∃ p ra, (Row key params pvs traces events publishCtor p ra ∧ cell ra.cur 67 = cell r.cur 56 ∧
        cell ra.cur 116 = cell r.cur 80 ∧ (cell ra.cur 128).val = i ∧ (cell ra.cur 134).val = n) ∨
      (Row key params pvs traces events publishRule p ra ∧ cell ra.cur 67 = cell r.cur 56 ∧
        cell ra.cur 98 = cell r.cur 80 ∧ (cell ra.cur 110).val = i ∧ (cell ra.cur 116).val = n) := by
  have index := val_ofNat (tables.recs_length ▸ (List.getElem?_eq_some_iff.mp at_).1)
  obtain ⟨m, rest, ordinal, sent⟩ := inner_request batch checked h tables at_ below
  obtain ⟨m', it, among, p, ra, row, msg⟩ := inner_placed batch checked sent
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
    exact ⟨p, ra, .inl ⟨row, msg.1, msg.2.1, by rw [msg.2.2.1, index], by omega⟩⟩
  · simp only [gives, publishRule, member, List.cons_append, List.map_cons, total, List.cons.injEq] at msg
    have next := succ_val (row.active.natBound (col := 116) (by decide))
    rw [msg.2.2.2.1, ordinal] at next
    exact ⟨p, ra, .inr ⟨row, msg.1, msg.2.1, by rw [msg.2.2.1, index], by omega⟩⟩

end VLean.K.History.NestedFields

#print axioms VLean.K.History.NestedFields.rule_placed
