import Proof.K.Stores.Rows

set_option autoImplicit false
namespace VLean.K.Stores
open Swirl

private theorem next_cur (trace : Trace) (pv : Array F) (j : Nat)
    (hj : j + 1 < trace.size) :
    (frameAt trace pv j).next = (frameAt trace pv (j + 1)).cur := by
  simp [frameAt, Nat.mod_eq_of_lt hj]

private theorem sequence_of_trace {s : Store} {a : Air} {trace : Trace}
    {params pv : Array F} {events : List Event}
    (bounds : Range.LookupBounds events) (shape : s.shapeMatches a = true)
    (rows : ∀ j, j < trace.size → ∃ out, row a params (frameAt trace pv j) = some out ∧
      ∀ e ∈ out, e ∈ events) :
    (∀ j, j < trace.size → cell (frameAt trace pv j).cur 0 = 1 →
      (cell (frameAt trace pv j).cur 1).val < 2 ^ 28) ∧
    (∀ i j, i < j → j < trace.size → cell (frameAt trace pv j).cur 0 = 1 →
      (cell (frameAt trace pv i).cur 1).val < (cell (frameAt trace pv j).cur 1).val) := by
  simp only [Store.shapeMatches, Bool.and_eq_true, decide_eq_true_eq] at shape
  obtain ⟨⟨⟨⟨_, offNext⟩, transition⟩, seqSplit⟩, diffSplit⟩ := shape
  have bounded (j : Nat) (hj : j < trace.size) (live : cell (frameAt trace pv j).cur 0 = 1) :
      (cell (frameAt trace pv j).cur 1).val < 2 ^ 28 := by
    obtain ⟨out, accepted, included⟩ := rows j hj
    exact (Range.split_of_row bounds accepted included seqSplit live).2
  have step (j : Nat) (hj : j + 1 < trace.size)
      (live : cell (frameAt trace pv (j + 1)).cur 0 = 1) :
      cell (frameAt trace pv j).cur 0 = 1 ∧
      (cell (frameAt trace pv j).cur 1).val <
        (cell (frameAt trace pv (j + 1)).cur 1).val := by
    obtain ⟨out, accepted, included⟩ := rows j (by omega)
    have zeros := (row_total accepted).1
    have nextGate := zeros _ transition
    have notLast : (frameAt trace pv j).last = false := by
      simp [frameAt, show j + 1 ≠ trace.size by omega]
    simp only [nextLive, total, notLast, next_cur trace pv j hj,
      live] at nextGate
    have active : cell (frameAt trace pv j).cur 2 = 1 := by grind
    have current := live_of_off (zeros _ offNext) (by rw [active]; decide)
    have diff := (Range.split_of_row bounds accepted included diffSplit active).2
    have affine := Range.strictDifferenceMatches_sound (params := params) (r := frameAt trace pv j)
      (diff := difference) (left := .cur 1) (right := .next 1) (by decide)
    simp only [total, next_cur trace pv j hj] at affine
    exact ⟨current, (Range.lt28 (bounded j (by omega) current) (bounded (j + 1) hj live)
      diff affine).1⟩
  refine ⟨bounded, ?_⟩
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt hj live
    obtain ⟨prior, strict⟩ := step j hj live
    by_cases same : i = j
    · simpa only [same] using strict
    · exact Nat.lt_trans (ih (by omega) (by omega) prior) strict

private theorem sequence_of_evaluate {key : OracleCircuit} {s : Store} {trace : Trace}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event}
    (bounds : Range.LookupBounds events) (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (traceAt : traces[s.air]? = some (some trace)) :
    (∀ j, j < trace.size → cell (frameAt trace #[] j).cur 0 = 1 →
      (cell (frameAt trace #[] j).cur 1).val < 2 ^ 28) ∧
    (∀ i j, i < j → j < trace.size → cell (frameAt trace #[] j).cur 0 = 1 →
      (cell (frameAt trace #[] i).cur 1).val < (cell (frameAt trace #[] j).cur 1).val) := by
  have inventory := checked
  simp only [checkInventory, Bool.and_eq_true] at inventory
  have shape := List.all_eq_true.mp inventory.1.2 s s.listed
  cases airAt : key.circuit.airs[s.air]? with
  | none => simp [airAt] at shape
  | some a =>
    have entry : (key.circuit.airs.zip traces)[s.air]? = some (a, some trace) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, traceAt]
    obtain ⟨_, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ evaluation
    obtain ⟨_, _, pv, _, _, _, pvAt, _, _⟩ := tables s.air a _ entry
    exact sequence_of_trace (pv := pv) bounds (shape_of_inventory checked airAt)
      (fun _ hj => Range.evaluated_row evaluation airAt traceAt pvAt hj)

private theorem expr_index_val {a : Fin 4} {seq : F} (bound : seq.val < 2 ^ 28) :
    ((Store.expr a).index seq).val = a.val + 4 * seq.val := by
  have scaled : (seq * (4 : F)).val = 4 * seq.val := by
    rw [Fin.val_mul]
    change seq.val * 4 % 2013265921 = 4 * seq.val
    rw [Nat.mul_comm seq.val, Nat.mod_eq_of_lt (by omega)]
  have arity := a.isLt
  simp only [Store.index, Fin.val_add, scaled]
  change (a.val % 2013265921 + 4 * seq.val) % 2013265921 = _
  rw [Nat.mod_eq_of_lt (by omega : a.val < 2013265921), Nat.mod_eq_of_lt (by omega)]

private theorem index_injective {s t : Store} {seq seq' : F}
    (sameBus : s.bus = t.bus) (left : seq.val < 2 ^ 28) (right : seq'.val < 2 ^ 28)
    (sameIndex : s.index seq = t.index seq') : s = t ∧ seq.val = seq'.val := by
  cases s <;> cases t <;> simp only [Store.bus, Nat.reduceEqDiff] at sameBus
  all_goals try exact ⟨rfl, congrArg Fin.val sameIndex⟩
  · have eq := congrArg Fin.val sameIndex
    rw [expr_index_val left, expr_index_val right] at eq
    rename_i a b
    have ha := a.isLt
    have hb := b.isLt
    have arity : a = b := Fin.ext (by omega)
    exact ⟨congrArg Store.expr arity, by omega⟩

/-- Two live rows with the same store bus and index have the same location
and all the same data. The ordering test is on natural sequence numbers. -/
theorem ReadAt.unique {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {s t : Store} {trace trace' : Trace} {i j : Nat}
    {index : F} {fields fields' : List F}
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (bounds : Range.LookupBounds events) (sameBus : s.bus = t.bus)
    (left : ReadAt traces s trace i index fields) (right : ReadAt traces t trace' j index fields') :
    s = t ∧ trace = trace' ∧ i = j ∧ fields = fields' := by
  obtain ⟨leftBound, sorted⟩ := sequence_of_evaluate bounds checked evaluation left.traceAt
  have rightBound := (sequence_of_evaluate bounds checked evaluation right.traceAt).1
  obtain ⟨rfl, sameSeq⟩ := index_injective sameBus (leftBound i left.inBounds left.live)
    (rightBound j right.inBounds right.live) (left.indexEq.symm.trans right.indexEq)
  have sameTrace := Option.some.inj (Option.some.inj (left.traceAt.symm.trans right.traceAt))
  subst trace'
  have sameRow : i = j := by
    by_contra different
    rcases Nat.lt_or_gt_of_ne different with lt | gt
    · exact (Nat.ne_of_lt (sorted i j lt right.inBounds right.live)) sameSeq
    · exact (Nat.ne_of_lt (sorted j i gt left.inBounds left.live)) sameSeq.symm
  subst j
  exact ⟨rfl, rfl, rfl, left.fieldsEq.trans right.fieldsEq.symm⟩

theorem ReadAt.sequence_bound {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {s : Store} {trace : Trace} {i : Nat} {index : F} {fields : List F}
    (read : ReadAt traces s trace i index fields) (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (bounds : Range.LookupBounds events) :
    (cell (frameAt trace #[] i).cur 1).val < 2 ^ 28 :=
  (sequence_of_evaluate bounds checked evaluation read.traceAt).1 i read.inBounds read.live

/-- Two unit lookups on one store bus at the same index agree on the entire record. -/
theorem lookup_agree {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {bus : Nat} {index : F} {fields fields' : List F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (busKind : bus ∈ storeBuses)
    (left : ((bus, index :: fields), (1 : F)) ∈ events)
    (right : ((bus, index :: fields'), (1 : F)) ∈ events) : fields = fields' := by
  have inventory := checked
  simp only [checkInventory, Bool.and_eq_true] at inventory
  have bounds := rangeBounds_of_evaluate decoded inventory.1.1.1 inventory.1.1.2
    evaluation balanced boundaryBus
  obtain ⟨s, trace, i, hs, leftRow⟩ := lookup_of_evaluate decoded checked evaluation balanced
    boundaryBus busKind left
  obtain ⟨t, trace', j, ht, rightRow⟩ := lookup_of_evaluate decoded checked evaluation balanced
    boundaryBus busKind right
  exact (leftRow.unique checked evaluation bounds (hs.trans ht.symm) rightRow).2.2.2

end VLean.K.Stores
