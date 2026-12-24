import Proof.K.Range.Arithmetic
import Proof.K.Range.Lookup

/-! Reconstruction and strict comparisons on active rows of the decoded K AIRs. -/

set_option autoImplicit false
namespace VLean.K.Range

open Swirl EndToEnd

private def hasLookup (air : Air) (bus : Nat) (gate limb : Expr) : Bool :=
  air.interactions.any fun i => i.bus == bus && i.message == [limb] && i.count == gate

private def splitResidual (value low high : Expr) : Expr :=
  .sub value (.add low (.mul high (.lit 65536)))

/-- The arithmetic equation and both singleton lookups have the same gate.
The exporter can omit the multiplication by a literal one. -/
def splitMatches (air : Air) (gate value low high : Expr) : Bool :=
  let residual := splitResidual value low high
  (decide (.mul gate residual ∈ air.zeros) ||
    (gate == .lit 1 && decide (residual ∈ air.zeros))) &&
  hasLookup air 0 gate low && hasLookup air 124 gate high

private theorem hasLookup_sound {air : Air} {bus : Nat} {gate limb : Expr}
    {params : Array F} {r : Frame} {out : List Event}
    (shapeOK : hasLookup air bus gate limb = true)
    (rowOK : row air params r = some out) (active : total params r gate = 1) :
    ((bus, [total params r limb]), (1 : F)) ∈ out := by
  obtain ⟨i, mem, hi⟩ := List.any_eq_true.mp shapeOK
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  rw [(row_total rowOK).2]
  refine List.mem_map.mpr ⟨i, mem, ?_⟩
  simp [emit, hi.1.1, hi.1.2, hi.2, active]

/-- Recover the natural value of an active checked split and its 28-bit bound. -/
theorem split_of_row {air : Air} {gate value low high : Expr}
    {params : Array F} {r : Frame} {out events : List Event}
    (bounds : LookupBounds events)
    (rowOK : row air params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (shapeOK : splitMatches air gate value low high = true)
    (active : total params r gate = 1) :
    (total params r value).val =
      (total params r low).val + 65536 * (total params r high).val ∧
    (total params r value).val < 2 ^ 28 := by
  simp only [splitMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at shapeOK
  obtain ⟨⟨heq, hlo⟩, hhi⟩ := shapeOK
  have zeros := (row_total rowOK).1
  have z : total params r (splitResidual value low high) = 0 := by
    rcases heq with gated | ⟨_, ungated⟩
    · simpa only [total, active, Fin.one_mul] using zeros _ gated
    · exact zeros _ ungated
  have reconstruction : total params r value = total params r low + total params r high * 65536 := by
    simp only [splitResidual, total] at z
    grind
  exact recombine28
    (bounds.1 _ (included _ (hasLookup_sound hlo rowOK active)))
    (bounds.2 _ (included _ (hasLookup_sound hhi rowOK active))) reconstruction

/-- The successful evaluation exposes the checked row and includes all its events. -/
theorem evaluated_row {c : Circuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {index j : Nat} {air : Air} {trace : Trace} {pv : Array F}
    (evaluated : evaluate c params pvs heights traces = some events)
    (airAt : c.airs[index]? = some air) (traceAt : traces[index]? = some (some trace))
    (pvAt : pvs[air.id]? = some pv) (hj : j < trace.size) :
    ∃ out, row air params (frameAt trace pv j) = some out ∧ ∀ e ∈ out, e ∈ events := by
  have entry : (c.airs.zip traces)[index]? = some (air, some trace) := by
    simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, traceAt]
  obtain ⟨outputs, flat, tables⟩ := evaluate_table_facts _ _ _ _ _ _ evaluated
  obtain ⟨out, _, actualPV, _, outAt, _, actualPVAt, _, facts⟩ := tables index air _ entry
  have pvEq : actualPV = pv := Option.some.inj (actualPVAt.symm.trans pvAt)
  subst actualPV
  obtain ⟨rowOut, eq, checked⟩ := facts.rows
  refine ⟨rowOut j, checked j hj, ?_⟩
  intro e he
  rw [← flat]
  apply List.mem_flatten.mpr
  refine ⟨out, List.mem_of_getElem? outAt, ?_⟩
  rw [eq, List.mem_flatMap]
  exact ⟨j, List.mem_range.mpr hj, he⟩

/-- The two affine orders of `right - left - 1` in the K exporter. -/
def strictDifferenceMatches (diff left right : Expr) : Bool :=
  diff == .add (.add (.lit (-1)) (.mul left (.lit (-1)))) right ||
  diff == .add (.add (.lit (-1)) right) (.mul left (.lit (-1)))

theorem strictDifferenceMatches_sound {diff left right : Expr}
    {params : Array F} {r : Frame} (shapeOK : strictDifferenceMatches diff left right = true) :
    total params r diff = total params r right - total params r left - 1 := by
  simp only [strictDifferenceMatches, Bool.or_eq_true, beq_iff_eq] at shapeOK
  rcases shapeOK with rfl | rfl <;> simp only [total] <;> grind

/-- At a strict comparison site the two rank splits and the difference
split are all active. Recover the strict ordering and the exact difference. -/
theorem strict_of_row {air : Air} {gate left right diff ll lh rl rh dl dh : Expr}
    {params : Array F} {r : Frame} {out events : List Event}
    (bounds : LookupBounds events)
    (rowOK : row air params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (leftSplit : splitMatches air gate left ll lh = true)
    (rightSplit : splitMatches air gate right rl rh = true)
    (diffSplit : splitMatches air gate diff dl dh = true)
    (difference : strictDifferenceMatches diff left right = true)
    (active : total params r gate = 1) :
    (total params r left).val < (total params r right).val ∧
    (total params r diff).val = (total params r right).val - (total params r left).val - 1 :=
  lt28 (split_of_row bounds rowOK included leftSplit active).2
    (split_of_row bounds rowOK included rightSplit active).2
    (split_of_row bounds rowOK included diffSplit active).2
    (strictDifferenceMatches_sound difference)

/-- A split in a specific row of the candidate K evaluation. -/
theorem split_of_checked {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {events : List Event}
    {index j : Nat} {air : Air} {trace : Trace} {pv : Array F}
    {gate value low high : Expr}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : providersMatch key = true) (routing : routingMatches key = true)
    (checked : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (airAt : key.circuit.airs[index]? = some air) (traceAt : w.traces[index]? = some (some trace))
    (pvAt : w.publicValues[air.id]? = some pv) (hj : j < trace.size)
    (shapeOK : splitMatches air gate value low high = true)
    (active : total params (frameAt trace pv j) gate = 1) :
    (total params (frameAt trace pv j) value).val =
      (total params (frameAt trace pv j) low).val +
        65536 * (total params (frameAt trace pv j) high).val ∧
    (total params (frameAt trace pv j) value).val < 2 ^ 28 := by
  obtain ⟨out, rowOK, included⟩ := evaluated_row evaluated airAt traceAt pvAt hj
  exact split_of_row (lookupBounds_of_checked decoded providers routing checked noRequests evaluated)
    rowOK included shapeOK active

/-- A comparison can also use ranks already bounded by other checked rows.
Only the difference split needs to be local to this row. -/
theorem strict_of_checked_difference {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {events : List Event}
    {index j : Nat} {air : Air} {trace : Trace} {pv : Array F} {gate diff low high : Expr}
    {left right : F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : providersMatch key = true) (routing : routingMatches key = true)
    (checked : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (airAt : key.circuit.airs[index]? = some air) (traceAt : w.traces[index]? = some (some trace))
    (pvAt : w.publicValues[air.id]? = some pv) (hj : j < trace.size)
    (diffSplit : splitMatches air gate diff low high = true)
    (active : total params (frameAt trace pv j) gate = 1)
    (leftBound : left.val < 2 ^ 28) (rightBound : right.val < 2 ^ 28)
    (difference : total params (frameAt trace pv j) diff = right - left - 1) :
    left.val < right.val ∧
    (total params (frameAt trace pv j) diff).val = right.val - left.val - 1 :=
  lt28 leftBound rightBound
    (split_of_checked decoded providers routing checked noRequests evaluated
      airAt traceAt pvAt hj diffSplit active).2
    difference

/-- A strict comparison in a specific row of the candidate K evaluation. -/
theorem strict_of_checked {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {events : List Event}
    {index j : Nat} {air : Air} {trace : Trace} {pv : Array F}
    {gate left right diff ll lh rl rh dl dh : Expr}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : providersMatch key = true) (routing : routingMatches key = true)
    (checked : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    (airAt : key.circuit.airs[index]? = some air) (traceAt : w.traces[index]? = some (some trace))
    (pvAt : w.publicValues[air.id]? = some pv) (hj : j < trace.size)
    (leftSplit : splitMatches air gate left ll lh = true)
    (rightSplit : splitMatches air gate right rl rh = true)
    (diffSplit : splitMatches air gate diff dl dh = true)
    (difference : strictDifferenceMatches diff left right = true)
    (active : total params (frameAt trace pv j) gate = 1) :
    (total params (frameAt trace pv j) left).val < (total params (frameAt trace pv j) right).val ∧
    (total params (frameAt trace pv j) diff).val =
      (total params (frameAt trace pv j) right).val -
        (total params (frameAt trace pv j) left).val - 1 := by
  obtain ⟨out, rowOK, included⟩ := evaluated_row evaluated airAt traceAt pvAt hj
  exact strict_of_row (lookupBounds_of_checked decoded providers routing checked noRequests evaluated)
    rowOK included leftSplit rightSplit diffSplit difference active

end VLean.K.Range
