import Proof.K.Levels.Read
import Proof.K.Stores

/-! K's level store denotes levels. In a checked evaluation whose boundary is
confined to the compression bus, one function reads every index of the level
store: each live row has the constructor of its kind applied to the levels
read at its operands, and its lpb, zero and positive cells are the attributes
of that level. The proof uses the exact constraints of AIR 8 (`checkAir`),
the unit lookups of the children, the strict descent of their indices and the
uniqueness of a live row at an index. `Levels/Check.lean` runs the guard on the
candidate circuit, and `Levels/Witness.lean` holds a store with every kind
that the constraints accept. -/

set_option autoImplicit false
namespace VLean.K.Levels
open Swirl Stores

/-- A read on the level bus carries the index in column 1 and the six stored
fields kind, x, y, lpb, zero and positive in columns 7 to 12. -/
theorem record_of_read {traces : List (Option Trace)} {trace : Trace} {j : Nat} {id : F}
    {fields : List F} (found : ReadAt traces .level trace j id fields) :
    id = cell (frameAt trace #[] j).cur 1 ∧
    fields = [cell (frameAt trace #[] j).cur 7, cell (frameAt trace #[] j).cur 8,
      cell (frameAt trace #[] j).cur 9, cell (frameAt trace #[] j).cur 10,
      cell (frameAt trace #[] j).cur 11, cell (frameAt trace #[] j).cur 12] :=
  ⟨found.indexEq, found.fieldsEq⟩

/-- A live row is the row stored at its index, because indices are unique. -/
theorem rowAt_of_read {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {trace : Trace} {j : Nat} {id : F} {fields : List F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (found : ReadAt traces .level trace j id fields) :
    rowAt traces id = some (frameAt trace #[] j).cur := by
  have inventory := checked
  simp only [Stores.checkInventory, Bool.and_eq_true] at inventory
  have bounds := rangeBounds_of_evaluate decoded inventory.1.1.1 inventory.1.1.2
    evaluation balanced boundaryBus
  have stored : Stored traces id := ⟨trace, j, fields, found⟩
  obtain ⟨_, chosen⟩ := stored.choose_spec.choose_spec
  obtain ⟨_, sameTrace, sameRow, _⟩ := chosen.unique checked evaluation bounds rfl found
  rw [rowAt, dite_eq_left stored, sameRow, sameTrace]

/-- The level store of a checked batch is read by `read traces`. -/
theorem read_interprets {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true) (level : checkAir key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) :
    Interprets traces (read traces) :=
  interprets_of_nodes
    (fun _ _ _ _ found => rowAt_of_read decoded checked evaluation balanced boundaryBus found)
    (fun _ _ _ _ found =>
      node_of_read decoded checked level evaluation balanced boundaryBus found)

/-- One function reads the level store of a checked batch. Whenever a live
row has its zero flag set, the level read at its index is zero for every
universe assignment. -/
theorem levels_of_evaluate {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true) (level : checkAir key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) :
    ∃ read : F → Level, Interprets traces read ∧
      ∀ (trace : Trace) (j : Nat) (id : F) (fields : List F),
        ReadAt traces .level trace j id fields → cell (frameAt trace #[] j).cur 11 = 1 →
        (read id).isZero = true := by
  have interprets := read_interprets decoded checked level evaluation balanced boundaryBus
  exact ⟨read traces, interprets, fun trace j id fields found flag =>
    (interprets trace j id fields found).isZero_of_flag flag⟩

/-- A unit read on the level bus carries the index and the six fields of a
live row, which every reading of the store denotes. -/
theorem Interprets.lookup {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {read : F → Level} {id : F} {fields : List F}
    (interprets : Interprets traces read)
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (sent : ((4, id :: fields), (1 : F)) ∈ events) :
    ∃ row : Array F, id = cell row 1 ∧
      fields = [cell row 7, cell row 8, cell row 9, cell row 10, cell row 11, cell row 12] ∧
      Denotes traces read id row := by
  obtain ⟨s, trace, j, bus, found⟩ :=
    lookup_of_evaluate decoded checked evaluation balanced boundaryBus (.inr rfl) sent
  cases s with
  | expr _ => simp [Store.bus] at bus
  | level => exact ⟨_, found.indexEq, found.fieldsEq, interprets trace j id fields found⟩

/-- The level that theorem admission requests for the sort of its type is
zero for every universe assignment, under any reading of the level store. -/
theorem theorem_admission_level_isZero {r : Frame} {traces : List (Option Trace)}
    {read : F → Level} (interprets : Interprets traces read)
    (rows : Point.TheoremAdmissionStoreRows r traces) :
    (read (cell r.cur 54)).isZero = true := by
  obtain ⟨trace, j, found, flag⟩ := rows.level
  exact (interprets trace j _ _ found).isZero_of_flag flag

end VLean.K.Levels

#print axioms VLean.K.Levels.air_of_check
#print axioms VLean.K.Levels.candidate_of_decoded
#print axioms VLean.K.Levels.equations_of_row
#print axioms VLean.K.Levels.node_of_read
#print axioms VLean.K.Levels.interprets_of_nodes
#print axioms VLean.K.Levels.rowAt_of_read
#print axioms VLean.K.Levels.read_interprets
#print axioms VLean.K.Levels.levels_of_evaluate
#print axioms VLean.K.Levels.Interprets.agree
#print axioms VLean.K.Levels.Interprets.lookup
#print axioms VLean.K.Levels.theorem_admission_level_isZero
