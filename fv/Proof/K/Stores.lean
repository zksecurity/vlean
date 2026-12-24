import Proof.K.Stores.Order
import Proof.K.Point.Admission

set_option autoImplicit false
namespace VLean.K.Point
open Swirl Stores

/-- The three store records used by theorem admission. The sort and proof
records carry all eight expression fields, and the level carries all six
level fields. The sort's level index is the index of the recovered level row. -/
structure TheoremAdmissionStoreRows (r : Frame) (traces : List (Option Trace)) : Prop where
  sort : ∃ (arity : Fin 4) (trace : Trace) (j : Nat),
    ReadAt traces (.expr arity) trace j (cell r.cur 61) (L.cols r.cur 62 8) ∧
    cell (frameAt trace #[] j).cur 9 = 2 ∧
    cell (frameAt trace #[] j).cur 10 = cell r.cur 54
  proof : ∃ (arity : Fin 4) (trace : Trace) (j : Nat),
    ReadAt traces (.expr arity) trace j (cell r.cur 34) (L.cols r.cur 83 8)
  level : ∃ (trace : Trace) (j : Nat),
    ReadAt traces .level trace j (cell r.cur 54) (L.cols r.cur 55 6) ∧
    cell (frameAt trace #[] j).cur 11 = 1

private theorem cols_succ (a : Array F) (start width : Nat) :
    L.cols a start (width + 1) = cell a start :: L.cols a (start + 1) width := rfl

private theorem cols_cell {a b : Array F} {sa sb width offset : Nat}
    (eq : L.cols a sa width = L.cols b sb width) (lt : offset < width) :
    cell a (sa + offset) = cell b (sb + offset) := by
  have indexed := congrArg (fun l : List F => l[offset]?) eq
  simpa [L.cols, List.getElem?_map, List.getElem?_range' lt] using indexed

/-- Discharge the type-sort, proof and level reads of theorem admission
against the evaluated K stores. -/
theorem TheoremAdmissionRequests.store_rows {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {r : Frame} {events boundary : List Event}
    (requests : TheoremAdmissionRequests r events)
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : Stores.checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) :
    TheoremAdmissionStoreRows r traces := by
  have expr (start : Nat)
      (sent : ((3, L.cols r.cur start 9), (1 : F)) ∈ events) :
      ∃ (arity : Fin 4) (trace : Trace) (j : Nat),
        ReadAt traces (.expr arity) trace j (cell r.cur start) (L.cols r.cur (start + 1) 8) := by
    rw [cols_succ r.cur start 8] at sent
    obtain ⟨s, trace, j, bus, found⟩ :=
      lookup_of_evaluate decoded checked evaluation balanced boundaryBus (.inl rfl) sent
    cases s with
    | level => simp [Store.bus] at bus
    | expr arity => exact ⟨arity, trace, j, found⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨arity, trace, j, found⟩ := expr 61 requests.sort
    refine ⟨arity, trace, j, found, ?_, ?_⟩
    · exact (cols_cell found.fieldsEq (offset := 0) (by decide)).symm.trans requests.sortKind
    · exact (cols_cell found.fieldsEq (offset := 1) (by decide)).symm.trans requests.sortLevel
  · simpa only [requests.proofExprIndex] using expr 82 requests.proofExpr
  · have sent := requests.level
    rw [cols_succ r.cur 54 6] at sent
    obtain ⟨s, trace, j, bus, found⟩ :=
      lookup_of_evaluate decoded checked evaluation balanced boundaryBus (.inr rfl) sent
    cases s with
    | level =>
      exact ⟨trace, j, found, (cols_cell found.fieldsEq (offset := 4) (by decide)).symm.trans
        requests.propLevel⟩
    | expr _ => simp [Store.bus] at bus

end VLean.K.Point

#print axioms VLean.K.Stores.rangeBounds_of_evaluate
#print axioms VLean.K.Stores.lookupMessage_of_evaluate
#print axioms VLean.K.Stores.lookup_of_evaluate
#print axioms VLean.K.Stores.ReadAt.unique
#print axioms VLean.K.Stores.lookup_agree
#print axioms VLean.K.Point.TheoremAdmissionRequests.store_rows
