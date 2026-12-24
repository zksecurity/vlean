import Proof.K.Slot.PublicNames.Layout

set_option autoImplicit false
namespace VLean.K.Slot.PublicNames

open Swirl Stores Expressions AxiomSets ExportCore

/-- A read of the actual live slot-store row whose private flag is clear. -/
def PublicRead (traces : List (Option Trace)) (id : F) (fields : List F) : Prop :=
  ∃ trace j, ReadAt traces .slot trace j id fields ∧ cell (frameAt trace #[] j).cur 38 = 0

def Occurs (events : List Event) (id : F) (name : List F) : Prop :=
  ((152, id :: name), (-1 : F)) ∈ events

private theorem slot_row {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (read : ReadAt traces .slot trace j id fields) :
    ∃ a pv out, checkSlot a = true ∧ row a params (frameAt trace pv j) = some out ∧
      ∀ e ∈ out, e ∈ events := by
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  cases airAt : key.circuit.airs[11]? with
  | none => simp [airAt] at shape
  | some a =>
    have traceAt : traces[11]? = some (some trace) := read.traceAt
    have entry : (key.circuit.airs.zip traces)[11]? = some (a, some trace) := by
      simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, traceAt]
    obtain ⟨_, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ batch.evaluation
    obtain ⟨_, _, pv, _, _, _, pvAt, _, _⟩ := tables 11 a _ entry
    obtain ⟨out, accepted, included⟩ :=
      Range.evaluated_row batch.evaluation airAt traceAt pvAt read.inBounds
    exact ⟨a, pv, out, by simpa [airAt] using shape, accepted, included⟩

private theorem digest_of_fields {traces : List (Option Trace)} {trace : Trace}
    {j : Nat} {id : F} {fields : List F} (read : ReadAt traces .slot trace j id fields) :
    (fields.drop 7).take 8 = rowDigest (frameAt trace #[] j) 14 := by
  rw [read.fieldsEq]
  rfl

theorem PublicRead.occurs {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (readPublic : PublicRead traces id fields) : Occurs events id ((fields.drop 7).take 8) := by
  obtain ⟨trace, j, read, off⟩ := readPublic
  obtain ⟨a, pv, out, shape, accepted, included⟩ := slot_row batch checked read
  simp only [checkSlot, Bool.and_eq_true, List.contains_iff_mem] at shape
  have live : cell (frameAt trace pv j).cur 0 = 1 := read.live
  have off : cell (frameAt trace pv j).cur 38 = 0 := off
  have on : total params (frameAt trace pv j) publicGate = 1 := by
    simp [publicGate, minus, total, live, off]
  unfold Occurs
  rw [digest_of_fields read, read.indexEq]
  change ((152, cell (frameAt trace pv j).cur 1 :: rowDigest (frameAt trace pv j) 14),
    (-1 : F)) ∈ events
  simpa only [emit, provideName, List.map_cons, total, on, words_eval] using
    included _ (L.row_emit accepted shape.1.1.1)

/-- A live slot of a point kind cannot enable the private kind lower bound. -/
theorem point_store_row_public {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (read : ReadAt traces .slot trace j id fields)
    (point : fields.headD 0 ∈ ([0, 1, 2, 3] : List F)) :
    cell (frameAt trace #[] j).cur 38 = 0 := by
  obtain ⟨a, pv, out, shape, accepted, included⟩ := slot_row batch checked read
  simp only [checkSlot, Bool.and_eq_true] at shape
  let r := frameAt trace pv j
  have kind : cell r.cur 7 ∈ ([0, 1, 2, 3] : List F) := by
    rw [read.fieldsEq] at point
    exact point
  have kindSmall : (cell r.cur 7).val < 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with h | h | h | h <;> rw [h] <;> decide
  change cell r.cur 38 = 0
  rcases Compression.countBit_sound shape.1.1.2 (row_total accepted).1 with off | on
  · exact off
  · have bounded := (Range.split_of_row batch.bounds accepted included shape.2 on).2
    have value : total params r kindGap = cell r.cur 7 - 4 := by
      simp only [kindGap, total]
      grind
    rw [value] at bounded
    have wrap : ((cell r.cur 7) - (4 : F)).val ≥ 2013265917 := by
      rw [Fin.val_sub]
      change (2013265921 - 4 + (cell r.cur 7).val) % 2013265921 ≥ 2013265917
      omega
    omega

/-- A unit read of a point kind recovers a public slot-store row. -/
theorem point_read_public {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {id : F} {fields : List F}
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (sent : ((7, id :: fields), (1 : F)) ∈ events)
    (point : fields.headD 0 ∈ ([0, 1, 2, 3] : List F)) :
    PublicRead traces id fields := by
  obtain ⟨boundary, balance, onlyBus⟩ := batch.balance
  obtain ⟨s, trace, j, bus, read⟩ := lookup_of_evaluate batch.decoded batch.stores
    batch.evaluation balance onlyBus (by decide : 7 ∈ storeBuses) sent
  cases s with
  | expr _ | level | exprArray | levelArray => simp [Store.bus] at bus
  | slot =>
    exact ⟨trace, j, read, point_store_row_public batch checked read point⟩

end VLean.K.Slot.PublicNames
