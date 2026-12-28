import Proof.K.Levels.Row

/-! Each live row of the level store in a checked evaluation, together with
the rows of its children. A child is found by its unit lookup on bus 4, and
the range-checked gap places its index strictly below the row's own. -/

set_option autoImplicit false
namespace VLean.K.Levels
open Swirl Stores

/-- A live level row at index `id` whose lpb, zero and positive cells are the given values. -/
def Flagged (traces : List (Option Trace)) (id lpb zero positive : F) : Prop :=
  ∃ (trace : Trace) (j : Nat) (fields : List F), ReadAt traces .level trace j id fields ∧
    cell (frameAt trace #[] j).cur 10 = lpb ∧ cell (frameAt trace #[] j).cur 11 = zero ∧
    cell (frameAt trace #[] j).cur 12 = positive

/-- A live row after its range checks and child lookups. Column 1 is the
row's own index, and columns 7 to 12 are its six stored fields. -/
inductive Node (traces : List (Option Trace)) (row : Array F) : Prop
  | zero (kind : cell row 7 = 0) (x : cell row 8 = 0) (y : cell row 9 = 0)
      (lpb : cell row 10 = 0) (isZero : cell row 11 = 1) (positive : cell row 12 = 0)
  | param (kind : cell row 7 = 1) (y : cell row 9 = 0) (bound : (cell row 8).val < 2 ^ 28)
      (lpb : cell row 10 = 1 + cell row 8) (isZero : cell row 11 = 0)
      (positive : cell row 12 = 0)
  | succ {childZero childPositive : F} (kind : cell row 7 = 2) (y : cell row 9 = 0)
      (before : (cell row 8).val < (cell row 1).val)
      (child : Flagged traces (cell row 8) (cell row 10) childZero childPositive)
      (isZero : cell row 11 = 0) (positive : cell row 12 = 1)
  | max {leftLpb leftZero leftPositive rightLpb rightZero rightPositive : F}
      (kind : cell row 7 = 3)
      (leftBefore : (cell row 8).val < (cell row 1).val)
      (rightBefore : (cell row 9).val < (cell row 1).val)
      (left : Flagged traces (cell row 8) leftLpb leftZero leftPositive)
      (right : Flagged traces (cell row 9) rightLpb rightZero rightPositive)
      (lpb : (cell row 10).val = max leftLpb.val rightLpb.val)
      (isZero : cell row 11 = leftZero * rightZero)
      (positive : cell row 12 = leftPositive + rightPositive - leftPositive * rightPositive)
  | imax {leftLpb leftZero leftPositive rightLpb rightZero rightPositive : F}
      (kind : cell row 7 = 4)
      (leftBefore : (cell row 8).val < (cell row 1).val)
      (rightBefore : (cell row 9).val < (cell row 1).val)
      (left : Flagged traces (cell row 8) leftLpb leftZero leftPositive)
      (right : Flagged traces (cell row 9) rightLpb rightZero rightPositive)
      (lpb : (cell row 10).val = max leftLpb.val rightLpb.val)
      (isZero : cell row 11 = rightZero) (positive : cell row 12 = rightPositive)

/-- `seq - child - 1`, range-checked under the gate of a kind with children. -/
def gap (child : Nat) : Swirl.Expr :=
  .add (.add (.lit (-1)) (.cur 1)) (.mul (.cur child) (.lit (-1)))

/-- `2 * selected - left + right`, the absolute difference of the two lpbs. -/
def distance (selected left right : Nat) : Swirl.Expr :=
  .add (.add (.mul (.cur selected) (.lit 2)) (.mul (.cur left) (.lit (-1)))) (.cur right)

/-- The seven-cell record lookup of a child on the level bus. -/
def childLookup (gate index start : Nat) : Interaction :=
  ⟨4, .cur index :: (List.range' start 6).map Swirl.Expr.cur, .cur gate, 1⟩

private theorem le_of_small {a b d : F} (hb : b.val < 2 ^ 28) (hd : d.val < 2 ^ 28)
    (eq : b + d = a) : b.val ≤ a.val := by
  have vals := congrArg Fin.val eq
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)] at vals
  omega

/-- The `max` gadget on two 28-bit values. -/
private theorem max_of_pick {a b pick d out : F} (ha : a.val < 2 ^ 28) (hb : b.val < 2 ^ 28)
    (bit : pick = 0 ∨ pick = 1) (difference : d = pick * (a - b))
    (range : (d * 2 + a * -1 + b).val < 2 ^ 28) (result : out = b + d) :
    out.val = max a.val b.val := by
  rcases bit with rfl | rfl
  · have outEq : out = b := by grind
    have le := le_of_small (a := b) (b := a) ha range (by grind)
    rw [outEq]
    omega
  · have outEq : out = a := by grind
    have le := le_of_small (a := a) (b := b) hb range (by grind)
    rw [outEq]
    omega

/-- A row of AIR 8 in the level trace is accepted, with all its events in the evaluation. -/
private theorem accepted_row {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {trace : Trace} {j : Nat}
    (level : checkAir key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (traceAt : traces[8]? = some (some trace)) (hj : j < trace.size) :
    ∃ (pv : Array F) (out : List Event),
      row air params (frameAt trace pv j) = some out ∧ ∀ e ∈ out, e ∈ events := by
  have airAt := air_of_check level
  have entry : (key.circuit.airs.zip traces)[8]? = some (air, some trace) := by
    simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, traceAt]
  obtain ⟨_, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ evaluation
  obtain ⟨_, _, pv, _, _, _, pvAt, _, _⟩ := tables 8 air _ entry
  exact ⟨pv, Range.evaluated_row evaluation airAt traceAt pvAt hj⟩

/-- The index and the lpb of a live row are 28-bit values. -/
theorem bounds_of_read {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (level : checkAir key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (bounds : Range.LookupBounds events) (found : ReadAt traces .level trace j id fields) :
    id.val < 2 ^ 28 ∧ (cell (frameAt trace #[] j).cur 10).val < 2 ^ 28 := by
  obtain ⟨pv, out, accepted, included⟩ :=
    accepted_row level evaluation found.traceAt found.inBounds
  have index := (Range.split_of_row bounds accepted included
    (by decide +kernel : Range.splitMatches air (.cur 0) (.cur 1) (.cur 3) (.cur 4) = true)
    found.live).2
  have lpb := (Range.split_of_row bounds accepted included
    (by decide +kernel : Range.splitMatches air (.cur 0) (.cur 10) (.cur 13) (.cur 14) = true)
    found.live).2
  exact ⟨found.indexEq ▸ index, lpb⟩

/-- A unit lookup of a level record names a live row with the requested
flags. Its index and its lpb are 28-bit values. -/
private theorem child_of_lookup {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {index kind x y lpb zero positive : F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true) (level : checkAir key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) (bounds : Range.LookupBounds events)
    (sent : ((4, [index, kind, x, y, lpb, zero, positive]), (1 : F)) ∈ events) :
    Flagged traces index lpb zero positive ∧ index.val < 2 ^ 28 ∧ lpb.val < 2 ^ 28 := by
  obtain ⟨s, trace, j, bus, found⟩ :=
    lookup_of_evaluate decoded checked evaluation balanced boundaryBus (by decide : 4 ∈ storeBuses) sent
  cases s with
  | expr _ | exprArray | levelArray | slot => simp [Store.bus] at bus
  | level =>
    have fields : [kind, x, y, lpb, zero, positive] =
        [cell (frameAt trace #[] j).cur 7, cell (frameAt trace #[] j).cur 8,
          cell (frameAt trace #[] j).cur 9, cell (frameAt trace #[] j).cur 10,
          cell (frameAt trace #[] j).cur 11, cell (frameAt trace #[] j).cur 12] :=
      found.fieldsEq
    simp only [List.cons.injEq, and_true] at fields
    obtain ⟨_, _, _, lpbEq, zeroEq, positiveEq⟩ := fields
    obtain ⟨indexBound, lpbBound⟩ := bounds_of_read level evaluation bounds found
    exact ⟨⟨trace, j, _, found, lpbEq.symm, zeroEq.symm, positiveEq.symm⟩, indexBound,
      lpbEq ▸ lpbBound⟩

/-- The range-checked gap places a 28-bit child index strictly below the row's own. -/
private theorem before_of_gap {params : Array F} {r : Frame} {out events : List Event}
    {gate child low high : Nat} (bounds : Range.LookupBounds events)
    (accepted : row air params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (split : Range.splitMatches air (.cur gate) (gap child) (.cur low) (.cur high) = true)
    (active : cell r.cur gate = 1) (childBound : (cell r.cur child).val < 2 ^ 28)
    (ownBound : (cell r.cur 1).val < 2 ^ 28) :
    (cell r.cur child).val < (cell r.cur 1).val := by
  have difference := (Range.split_of_row bounds accepted included split active).2
  have affine : total params r (gap child) = cell r.cur 1 - cell r.cur child - 1 := by
    simp only [gap, total]
    grind
  exact (Range.lt28 childBound ownBound difference affine).1

/-- The constructor, children and flags of a live level row. -/
theorem node_of_read {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true) (level : checkAir key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (found : ReadAt traces .level trace j id fields) :
    Node traces (frameAt trace #[] j).cur := by
  have inventory := checked
  simp only [Stores.checkInventory, Bool.and_eq_true] at inventory
  have bounds := rangeBounds_of_evaluate decoded inventory.1.1.1 inventory.1.1.2
    evaluation balanced boundaryBus
  obtain ⟨pv, out, accepted, included⟩ :=
    accepted_row level evaluation found.traceAt found.inBounds
  have index : id = cell (frameAt trace pv j).cur 1 := found.indexEq
  have own : (cell (frameAt trace pv j).cur 1).val < 2 ^ 28 :=
    index ▸ (bounds_of_read level evaluation bounds found).1
  have child {gate index start : Nat} (registered : childLookup gate index start ∈ interactions)
      (active : cell (frameAt trace pv j).cur gate = 1) :
      Flagged traces (cell (frameAt trace pv j).cur index)
          (cell (frameAt trace pv j).cur (start + 3)) (cell (frameAt trace pv j).cur (start + 4))
          (cell (frameAt trace pv j).cur (start + 5)) ∧
        (cell (frameAt trace pv j).cur index).val < 2 ^ 28 ∧
        (cell (frameAt trace pv j).cur (start + 3)).val < 2 ^ 28 := by
    have sent := included _ (L.row_emit accepted registered)
    simp only [emit, childLookup, total, active, List.map_cons, List.map_map,
      Function.comp_def] at sent
    exact child_of_lookup decoded checked level evaluation balanced boundaryBus bounds sent
  change Node traces (frameAt trace pv j).cur
  rcases equations_of_row (row_total accepted).1 found.live with
    ⟨kind, x, y, lpb, isZero, positive⟩ | ⟨kind, gate, y, lpb, isZero, positive⟩ |
    ⟨kind, gate, y, lpb, isZero, positive⟩ |
    ⟨kind, gate, pick, difference, lpb, isZero, positive⟩ |
    ⟨kind, gate, pick, difference, lpb, isZero, positive⟩
  · exact .zero kind x y lpb isZero positive
  · exact .param kind y (Range.split_of_row bounds accepted included
      (by decide +kernel : Range.splitMatches air (.cur 20) (.cur 8) (.cur 21) (.cur 22) = true)
      gate).2 lpb isZero positive
  · obtain ⟨stored, index, _⟩ := child (gate := 25) (index := 8) (start := 28)
      (by decide +kernel) gate
    exact .succ kind y (before_of_gap bounds accepted included
      (by decide +kernel : Range.splitMatches air (.cur 25) (gap 8) (.cur 26) (.cur 27) = true)
      gate index own) (lpb ▸ stored) isZero positive
  · obtain ⟨left, leftIndex, leftLpb⟩ := child (gate := 36) (index := 8) (start := 41)
      (by decide +kernel) gate
    obtain ⟨right, rightIndex, rightLpb⟩ := child (gate := 36) (index := 9) (start := 47)
      (by decide +kernel) gate
    have range := (Range.split_of_row bounds accepted included
      (by decide +kernel :
        Range.splitMatches air (.cur 36) (distance 54 44 50) (.cur 55) (.cur 56) = true)
      gate).2
    exact .max kind
      (before_of_gap bounds accepted included
        (by decide +kernel : Range.splitMatches air (.cur 36) (gap 8) (.cur 37) (.cur 38) = true)
        gate leftIndex own)
      (before_of_gap bounds accepted included
        (by decide +kernel : Range.splitMatches air (.cur 36) (gap 9) (.cur 39) (.cur 40) = true)
        gate rightIndex own)
      left right (max_of_pick leftLpb rightLpb pick difference range lpb) isZero positive
  · obtain ⟨left, leftIndex, leftLpb⟩ := child (gate := 61) (index := 8) (start := 66)
      (by decide +kernel) gate
    obtain ⟨right, rightIndex, rightLpb⟩ := child (gate := 61) (index := 9) (start := 72)
      (by decide +kernel) gate
    have range := (Range.split_of_row bounds accepted included
      (by decide +kernel :
        Range.splitMatches air (.cur 61) (distance 79 69 75) (.cur 80) (.cur 81) = true)
      gate).2
    exact .imax kind
      (before_of_gap bounds accepted included
        (by decide +kernel : Range.splitMatches air (.cur 61) (gap 8) (.cur 62) (.cur 63) = true)
        gate leftIndex own)
      (before_of_gap bounds accepted included
        (by decide +kernel : Range.splitMatches air (.cur 61) (gap 9) (.cur 64) (.cur 65) = true)
        gate rightIndex own)
      left right (max_of_pick leftLpb rightLpb pick difference range lpb) isZero positive

end VLean.K.Levels
