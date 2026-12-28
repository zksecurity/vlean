import Proof.K.Spans.Rows

/-! Semantics of unit AdmissionSpan lookups in a checked K batch. -/

set_option autoImplicit false
namespace VLean.K.Spans
open Swirl

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}

theorem unit_semantics (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {tag block first finish : F}
    (sent : ((59, [tag, block, first, finish]), (1 : F)) ∈ events) :
    0 < first.val ∧ finish.val < 2 ^ 28 ∧
      ((tag = 0 ∧ block = 0 ∧ first = finish) ∨ (tag = 1 ∧ first.val < finish.val)) := by
  obtain ⟨a, trace, pv, j, airAt, pvAt, found⟩ := lookup_of_batch batch checked sent
  obtain ⟨out, accepted, included⟩ :=
    Range.evaluated_row batch.evaluation airAt found.traceAt pvAt found.inBounds
  have semantics := row_semantics batch.bounds (shape_of_inventory checked airAt)
    accepted included found.live
  have msg := found.messageEq
  simp only [fields, List.cons.injEq, and_true] at msg
  obtain ⟨tagEq, blockEq, firstEq, finishEq⟩ := msg
  rw [tagEq, blockEq, firstEq, finishEq]
  exact semantics

/-- A staged lookup names a strictly increasing interval of positive 28-bit ranks. -/
theorem staged_bounds (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {block first finish : F}
    (sent : ((59, [1, block, first, finish]), (1 : F)) ∈ events) :
    0 < first.val ∧ first.val < finish.val ∧ finish.val < 2 ^ 28 := by
  obtain ⟨positive, bounded, point | staged⟩ := unit_semantics batch checked sent
  · exact ((by decide : (1 : F) ≠ 0) point.1).elim
  · exact ⟨positive, staged.2, bounded⟩

/-- A point lookup has owner zero and a single positive 28-bit rank. -/
theorem point_bounds (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true) {block first finish : F}
    (sent : ((59, [0, block, first, finish]), (1 : F)) ∈ events) :
    block = 0 ∧ first = finish ∧ 0 < first.val ∧ finish.val < 2 ^ 28 := by
  obtain ⟨positive, bounded, point | staged⟩ := unit_semantics batch checked sent
  · exact ⟨point.2.1, point.2.2, positive, bounded⟩
  · exact ((by decide : (0 : F) ≠ 1) staged.1).elim

/-- Intersecting closed intervals from unit lookups come from the same
trace row, so their tags, owners and endpoints agree. -/
theorem intersecting_agree (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    {tag block first finish tag' block' first' finish' : F}
    (left : ((59, [tag, block, first, finish]), (1 : F)) ∈ events)
    (right : ((59, [tag', block', first', finish']), (1 : F)) ∈ events)
    (overlap : first.val ≤ finish'.val ∧ first'.val ≤ finish.val) :
    tag = tag' ∧ block = block' ∧ first = first' ∧ finish = finish' := by
  obtain ⟨a, trace, pv, i, airAt, pvAt, leftRow⟩ := lookup_of_batch batch checked left
  obtain ⟨_, trace', _, j, _, _, rightRow⟩ := lookup_of_batch batch checked right
  have sameTrace := Option.some.inj (Option.some.inj (leftRow.traceAt.symm.trans rightRow.traceAt))
  subst trace'
  have ordered {i j : Nat} := trace_order (i := i) (j := j) batch.bounds (shape_of_inventory checked airAt)
    (fun _ hj => Range.evaluated_row batch.evaluation airAt leftRow.traceAt pvAt hj)
  have leftMsg := leftRow.messageEq
  have rightMsg := rightRow.messageEq
  simp only [fields, List.cons.injEq, and_true] at leftMsg rightMsg
  obtain ⟨_, _, leftStart, leftEnd⟩ := leftMsg
  obtain ⟨_, _, rightStart, rightEnd⟩ := rightMsg
  rw [leftStart, leftEnd, rightStart, rightEnd] at overlap
  have sameRow : i = j := by
    rcases Nat.lt_trichotomy i j with before | same | after
    · have h := ordered before rightRow.inBounds rightRow.live
      exact (Nat.not_lt_of_ge overlap.2 h).elim
    · exact same
    · have h := ordered after leftRow.inBounds leftRow.live
      exact (Nat.not_lt_of_ge overlap.1 h).elim
  subst j
  simpa only [List.cons.injEq, and_true] using leftRow.messageEq.trans rightRow.messageEq.symm

end VLean.K.Spans
