import Proof.K.Slot.PublicNames.Layout

set_option autoImplicit false
set_option maxRecDepth 8192
namespace VLean.K.Slot.PublicNames

open Swirl AxiomSets ExportCore LevelMax

private def compareFrame (params : Array F) (r : Frame) : Frame :=
  { r with cur := Array.ofFn (n := 192) fun i =>
      if i.val = 0 then 1 else total params r (compareColumn i.val) }

private theorem compareCell {params : Array F} {r : Frame}
    (on : cell r.cur 10 = 1) (i : Nat) :
    cell (compareFrame params r).cur i = total params r (compareColumn i) := by
  by_cases small : i < 192
  · simp [compareFrame, cell, small]
    intro eq
    subst i
    exact on.symm
  · have tooLarge : 192 ≤ i := by omega
    simp [compareFrame, cell, tooLarge, compareColumn, total]

private theorem rebase_total {params : Array F} {r : Frame} (on : cell r.cur 10 = 1)
    (e : Swirl.Expr) :
    total params r (rebase e) = total params (compareFrame params r) e := by
  induction e with
  | cur i => exact (compareCell (params := params) on i).symm
  | add a b ihA ihB =>
    simp only [rebase]
    split
    · next eq =>
      obtain ⟨rfl, rfl⟩ := eq
      simp [total, compareCell (params := params) on, compareColumn]
    · simp only [total, ihA, ihB]
  | sub a b ihA ihB => simp only [rebase, total, ihA, ihB]
  | mul a b ihA ihB => simp only [rebase, total, ihA, ihB]
  | neg a ih => simp only [rebase, total, ih]
  | lit | param | next | pv => simp only [rebase, total, compareFrame]
  | first => cases b : r.first <;> simp [rebase, total, compareFrame, b]
  | last | transition => cases b : r.last <;> simp [rebase, total, compareFrame, b]

private def fixedZeros := prefixRow.zeros.take 20
private def fixedRequests := prefixRow.requests.take 4

private theorem fixed_zero {params : Array F} {r : Frame} (on : cell r.cur 10 = 1)
    {poly : Swirl.Expr} (mem : poly ∈ fixedZeros) :
    total params (compareFrame params r) poly = 0 := by
  simp [fixedZeros, prefixRow, equalWords, zeroTest, words, predExpr, minus,
    List.range_succ] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [total, compareCell (params := params) on, compareColumn, on]
  all_goals decide

private theorem fixed_split {params : Array F} {r : Frame} (on : cell r.cur 10 = 1)
    {s : Split} (mem : s ∈ prefixRow.splits) :
    (total params (compareFrame params r) s.value).val < 2 ^ 28 := by
  simp [prefixRow] at mem
  rcases mem with rfl | rfl | rfl
  all_goals simp [total, predExpr, minus, compareCell (params := params) on, compareColumn]
  all_goals decide

private theorem rebase_emit {params : Array F} {r : Frame} (on : cell r.cur 10 = 1)
    (it : Interaction) :
    emit params r { it with message := it.message.map rebase, count := rebase it.count } =
      emit params (compareFrame params r) it := by
  simp only [emit, List.map_map, Function.comp_def, rebase_total on]

private theorem compare_digest {params : Array F} {r : Frame}
    (on : cell r.cur 10 = 1) :
    rowDigest (compareFrame params r) 48 = rowDigest r 2 ∧
    rowDigest (compareFrame params r) 29 = rowDigest { r with cur := r.next } 2 := by
  constructor <;> apply List.map_congr_left
  all_goals
    intro i hi
    have small := List.mem_range.mp hi
    rw [compareCell (params := params) on]
    simp [compareColumn, total, show ¬192 ≤ 48 + i by omega,
      show ¬192 ≤ 29 + i by omega,
      show 48 + i ≠ 47 by omega, show 29 + i ≠ 47 by omega, show ¬48 + i < 37 by omega,
      show 29 ≤ 29 + i by omega, show 29 + i < 37 by omega, show 48 ≤ 48 + i by omega,
      show 48 + i < 56 by omega]

/-- Reuse the canonical digest order proof. The unrelated AXSET prefix
registers are supplied in a separate list; they contribute no range lookups. -/
theorem digest_step {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    (shape : checkNames a = true) (bounds : Range.LookupBounds events)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (on : cell r.cur 10 = 1) :
    rowDigest r 2 < rowDigest { r with cur := r.next } 2 := by
  simp only [checkNames, Bool.and_eq_true] at shape
  let f := compareFrame params r
  let extra := fixedRequests.map (emit params f)
  have noRange {e : Event} (mem : e ∈ extra) : e.1.1 ≠ 0 ∧ e.1.1 ≠ 124 := by
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp mem
    have buses : fixedRequests.all (fun i => i.bus != 0 && i.bus != 124) = true := by decide
    simpa [emit] using List.all_eq_true.mp buses it hit
  have extended : Range.LookupBounds (events ++ extra) :=
    ⟨fun x h => bounds.1 x ((List.mem_append.mp h).resolve_right (fun m => (noRange m).1 rfl)),
     fun x h => bounds.2 x ((List.mem_append.mp h).resolve_right (fun m => (noRange m).2 rfl))⟩
  have live : Live (events ++ extra) prefixRow params f := by
    refine ⟨?_, ?_, ?_, fun _ mem _ => fixed_split on mem⟩
    · change cell f.cur 0 = 1
      rw [compareCell (params := params) on]
      exact on
    · intro poly mem
      have decomposition : prefixRow.zeros =
          fixedZeros ++ ((List.range 8).flatMap compareZeros ++ [searching 8]) := by decide
      rw [decomposition, List.mem_append] at mem
      rcases mem with fixed | comp
      · exact fixed_zero on fixed
      · rw [← rebase_total on]
        apply L.row_zero accepted
        exact List.contains_iff_mem.mp (List.all_eq_true.mp shape.1.2 _
          (List.mem_map.mpr ⟨poly, comp, rfl⟩))
    · intro it mem
      have decomposition : prefixRow.requests =
          fixedRequests ++ (List.range 8).flatMap compareRequests := rfl
      rw [decomposition, List.mem_append] at mem
      rcases mem with fixed | comp
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨it, fixed, rfl⟩)
      · rw [← rebase_emit on it]
        apply List.mem_append_left
        apply included
        apply L.row_emit accepted
        exact List.contains_iff_mem.mp (List.all_eq_true.mp shape.2 _
          (List.mem_map.mpr ⟨it, comp, rfl⟩))
  have gate : total params f (minus (.cur 0) (.cur 47)) = 1 := by
    rw [← rebase_total on]
    exact on
  obtain ⟨left, right⟩ := compare_digest (params := params) on
  rw [← left, ← right]
  exact prefix_addresses_lt extended live gate

end VLean.K.Slot.PublicNames
