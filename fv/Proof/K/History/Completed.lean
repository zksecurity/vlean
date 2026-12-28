import Proof.K.History.Completed.Point
import Proof.K.History.Completed.Staged

/-! No package remains partially admitted at an ordinary admission cut.
At the final cut every staged span ends below the global rank bound. -/

set_option autoImplicit false
namespace VLean.K.History.Batch
open Swirl

variable {key : OracleCircuit} {params : Array F} {log : J0.Log} {n : Nat}
  {block first last rank : F}

private theorem last_lt_of_span (b : Batch key params log) (cut : b.Cut n)
    (points : Completed.checkPoints key = true)
    (spans : Spans.checkInventory key = true)
    (span : ((59, [1, block, first, last]), (1 : F)) ∈ b.events)
    (startBefore : first.val ≤ rank.val) (before : rank.val < n) :
    last.val < n := by
  cases cut with
  | @point route a r out member active selected =>
    have pointSpan := Completed.point_request points member active selected
    by_contra hn
    have overlap : first.val ≤ (Point.rank route.air r).val ∧
        (Point.rank route.air r).val ≤ last.val :=
      ⟨startBefore.trans before.le, Nat.le_of_not_gt hn⟩
    have agree := Spans.intersecting_agree b.evaluated spans span pointSpan overlap
    exact (by decide : (1 : F) ≠ 0) agree.1
  | full =>
    exact (Spans.staged_bounds b.evaluated spans span).2.2

/-- At an ordinary or final history cut, every slot available at an earlier
rank has already reached its final rank. -/
theorem Cut.last_lt_of_available (b : Batch key params log) (cut : b.Cut n)
    (points : Completed.checkPoints key = true)
    (stages : Completed.checkStages key = true)
    (spans : Spans.checkInventory key = true)
    {id kind ty last rank : F} (available : Slot.Available b.events id kind ty last rank)
    (before : rank.val < n) : last.val < n := by
  cases available with
  | atSlot same => simpa only [same] using before
  | family _ _ span _ _ => exact b.last_lt_of_span cut points spans span le_rfl before
  | nested _ _ request lower _ =>
    obtain ⟨_, span, starts⟩ := Completed.span_of_stage_request b.evaluated stages request
    exact b.last_lt_of_span cut points spans span (starts.trans lower.le) before

end VLean.K.History.Batch
