import Proof.K.Expressions.Rows
import Proof.K.Spans.Inventory

set_option autoImplicit false
namespace VLean.K.Spans
open Swirl

local notation "c" => Swirl.Expr.cur

/-- The payload in bus order: staged flag, owner, first rank, last rank. -/
def fields (r : Array F) : List F :=
  [cell r 4, cell r 3, cell r 1, cell r 2]

/-- A unit lookup is backed by a live row at a concrete position in AIR 207. -/
structure ReadAt (traces : List (Option Trace)) (trace : Trace) (j : Nat)
    (message : List F) : Prop where
  traceAt : traces[207]? = some (some trace)
  inBounds : j < trace.size
  live : cell (frameAt trace #[] j).cur 0 = 1
  messageEq : message = fields (frameAt trace #[] j).cur

private theorem zero_of_row {a : Air} {params : Array F} {r : Frame} {out : List Event}
    (constraints : (rowConstraints.all fun e => decide (e ∈ a.zeros)) = true)
    (accepted : row a params r = some out) (e : Swirl.Expr) (mem : e ∈ rowConstraints) :
    total params r e = 0 :=
  (row_total accepted).1 e (of_decide_eq_true (List.all_eq_true.mp constraints e mem))

theorem lookup_of_batch {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {message : List F}
    (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((59, message), (1 : F)) ∈ events) :
    ∃ (a : Air) (trace : Trace) (pv : Array F) (j : Nat),
      key.circuit.airs[207]? = some a ∧ pvs[a.id]? = some pv ∧ ReadAt traces trace j message := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨m, hm, nonzero, notUnit⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) sent
  obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have bus := congrArg (fun e : Event => e.1.1) eq
  have count : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
  have zeros := (row_total accepted).1
  rcases route_of_inventory checked (List.mem_of_getElem? airAt) registered bus with
    bit | ⟨id, rfl⟩
  · have bit := Range.requestCountBit_sound bit zeros
    rw [count] at bit
    exact (bit.elim nonzero notUnit).elim
  · have atSpan := (HeightLimit.covers_at cover airAt).1.symm.trans id
    subst index
    have shape := shape_of_inventory checked airAt
    simp only [shapeMatches, Bool.and_eq_true] at shape
    obtain ⟨⟨⟨⟨⟨⟨_, constraints⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := shape
    have countNonzero : cell (frameAt trace pv j).cur 23 ≠ 0 := by
      intro zero
      change -cell (frameAt trace pv j).cur 23 = m at count
      rw [zero, show -(0 : F) = 0 by decide] at count
      exact nonzero count.symm
    have live := Stores.live_of_off (zero_of_row constraints accepted (Stores.off 23) (by decide)) countNonzero
    have payload : fields (frameAt trace pv j).cur = message :=
      congrArg (fun e : Event => e.1.2) eq
    exact ⟨a, trace, pv, j, airAt, pvAt, traceAt, hj, live, payload.symm⟩

/-- All rows of the located AIR trace were checked in the same evaluation. -/
abbrev CheckedRows (a : Air) (params : Array F) (trace : Trace) (pv : Array F)
    (events : List Event) : Prop :=
  ∀ j, j < trace.size → ∃ out, row a params (frameAt trace pv j) = some out ∧
    ∀ e ∈ out, e ∈ events

private theorem endpoints {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    (bounds : Range.LookupBounds events) (shape : shapeMatches a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) :
    (cell r.cur 1).val < 2 ^ 28 ∧ (cell r.cur 2).val < 2 ^ 28 := by
  simp only [shapeMatches, Bool.and_eq_true] at shape
  obtain ⟨⟨⟨⟨⟨_, first⟩, finish⟩, _⟩, _⟩, _⟩ := shape
  exact ⟨(Range.split_of_row bounds accepted included first live).2,
    (Range.split_of_row bounds accepted included finish live).2⟩

/-- On a live row the interval starts above zero. The tag is either zero
with a point and owner zero, or one with a strictly larger last rank. -/
theorem row_semantics {a : Air} {params : Array F} {r : Frame} {out events : List Event}
    (bounds : Range.LookupBounds events) (shape : shapeMatches a = true)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur 0 = 1) :
    0 < (cell r.cur 1).val ∧ (cell r.cur 2).val < 2 ^ 28 ∧
      ((cell r.cur 4 = 0 ∧ cell r.cur 3 = 0 ∧ cell r.cur 1 = cell r.cur 2) ∨
       (cell r.cur 4 = 1 ∧ (cell r.cur 1).val < (cell r.cur 2).val)) := by
  obtain ⟨firstBound, finishBound⟩ := endpoints bounds shape accepted included live
  simp only [shapeMatches, Bool.and_eq_true] at shape
  obtain ⟨⟨⟨⟨⟨⟨_, constraints⟩, _⟩, _⟩, positiveSplit⟩, stagedSplit⟩, _⟩ := shape
  have zero := zero_of_row constraints accepted
  have posDiff := (Range.split_of_row bounds accepted included positiveSplit live).2
  have posEq : total params r positiveDifference = cell r.cur 1 - 0 - 1 := by
    simp only [positiveDifference, total]
    grind
  have positive := (Range.lt28 (show (0 : F).val < 2 ^ 28 by decide) firstBound posDiff posEq).1
  have bitZero := zero stagedBit (by decide)
  simp only [stagedBit, total, live, Fin.one_mul] at bitZero
  have bit : cell r.cur 4 = 0 ∨ cell r.cur 4 = 1 :=
    babyBear_bit _ (by grind)
  have product := zero stagedProduct (by decide)
  simp only [stagedProduct, total, live, Fin.one_mul] at product
  have gate : cell r.cur 5 = cell r.cur 4 := by grind
  refine ⟨positive, finishBound, ?_⟩
  rcases bit with point | staged
  · have on : total params r pointGate = 1 := by
      simp only [pointGate, total, live, gate, point, Fin.zero_mul, Fin.add_zero]
    have same := zero (.mul pointGate (.sub (c 1) (c 2))) (by decide)
    have owner := zero (.mul pointGate (c 3)) (by decide)
    change total params r pointGate * (cell r.cur 1 - cell r.cur 2) = 0 at same
    change total params r pointGate * cell r.cur 3 = 0 at owner
    simp only [on, Fin.one_mul] at same owner
    exact .inl ⟨point, owner, by grind⟩
  · have diff := (Range.split_of_row bounds accepted included stagedSplit (gate.trans staged)).2
    have eq := Range.strictDifferenceMatches_sound (params := params) (r := r)
      (diff := strictDifference (c 1) (c 2)) (left := c 1) (right := c 2) (by decide)
    exact .inr ⟨staged, (Range.lt28 firstBound finishBound diff eq).1⟩

private theorem next_cur (trace : Trace) (pv : Array F) (j : Nat)
    (hj : j + 1 < trace.size) :
    (frameAt trace pv j).next = (frameAt trace pv (j + 1)).cur := by
  simp [frameAt, Nat.mod_eq_of_lt hj]

/-- Every earlier row ends strictly before a later live row starts.
The transition constraint forces the entire prefix up to that row to be live. -/
theorem trace_order {a : Air} {trace : Trace} {params pv : Array F} {events : List Event}
    (bounds : Range.LookupBounds events) (shape : shapeMatches a = true)
    (rows : CheckedRows a params trace pv events)
    {i j : Nat} (lt : i < j) (hj : j < trace.size)
    (live : cell (frameAt trace pv j).cur 0 = 1) :
    (cell (frameAt trace pv i).cur 2).val < (cell (frameAt trace pv j).cur 1).val := by
  have inventory := shape
  simp only [shapeMatches, Bool.and_eq_true] at inventory
  obtain ⟨⟨⟨⟨⟨⟨_, constraints⟩, _⟩, _⟩, _⟩, _⟩, separationSplit⟩ := inventory
  have step (k : Nat) (hk : k + 1 < trace.size)
      (nextOn : cell (frameAt trace pv (k + 1)).cur 0 = 1) :
      cell (frameAt trace pv k).cur 0 = 1 ∧
        (cell (frameAt trace pv k).cur 2).val <
          (cell (frameAt trace pv (k + 1)).cur 1).val := by
    obtain ⟨out, accepted, included⟩ := rows k (by omega)
    obtain ⟨_, nextAccepted, nextIncluded⟩ := rows (k + 1) hk
    have zero := zero_of_row constraints accepted
    have transition := zero nextLive (by decide)
    have notLast : (frameAt trace pv k).last = false := by
      simp [frameAt, show k + 1 ≠ trace.size by omega]
    simp only [nextLive, total, notLast, next_cur trace pv k hk, nextOn] at transition
    have nextGate : cell (frameAt trace pv k).cur 6 = 1 := by grind
    have currentOn := Stores.live_of_off (zero (Stores.off 6) (by decide))
      (by rw [nextGate]; decide)
    have finishBound := (endpoints bounds shape accepted included currentOn).2
    have firstBound := (endpoints bounds shape nextAccepted nextIncluded nextOn).1
    have diff := (Range.split_of_row bounds accepted included separationSplit nextGate).2
    have eq := Range.strictDifferenceMatches_sound (params := params) (r := frameAt trace pv k)
      (diff := strictDifference (c 2) (.next 1)) (left := c 2) (right := .next 1) (by decide)
    simp only [total, next_cur trace pv k hk] at eq
    exact ⟨currentOn, (Range.lt28 finishBound firstBound diff eq).1⟩
  induction j with
  | zero => omega
  | succ k ih =>
    obtain ⟨previousOn, strict⟩ := step k hj live
    by_cases same : i = k
    · simpa only [same] using strict
    have earlier := ih (by omega) (by omega) previousOn
    obtain ⟨_, accepted, included⟩ := rows k (by omega)
    have localOrder := (row_semantics bounds shape accepted included previousOn).2.2
    rcases localOrder with ⟨_, _, eq⟩ | ⟨_, ordered⟩
    · rw [eq] at earlier
      exact earlier.trans strict
    · exact earlier.trans (ordered.trans strict)

end VLean.K.Spans
