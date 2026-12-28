import Proof.K.Stores.Inventory
import Proof.L.Key

set_option autoImplicit false
namespace VLean.K.Stores
open Swirl

def Store.index (s : Store) (seq : F) : F :=
  match s with
  | .level | .exprArray | .levelArray | .slot => seq
  | .expr a => ofNat a.val + seq * 4

def Store.fields (s : Store) (row : Array F) : List F :=
  L.cols row s.payload.1 s.payload.2

private theorem indexExpr_total (s : Store) (params : Array F) (r : Frame) :
    total params r s.indexExpr = s.index (cell r.cur 1) := by
  cases s with
  | level | exprArray | levelArray | slot => rfl
  | expr a =>
    by_cases zero : a.val = 0
    · simp [Store.indexExpr, Store.index, zero, total, show ofNat 0 = 0 from rfl]
    · simp [Store.indexExpr, Store.index, zero, total]

/-- A read identifies a live row at a concrete position of the store trace.
The message carries the entire stored record after its index. -/
structure ReadAt (traces : List (Option Trace)) (s : Store) (trace : Trace) (j : Nat)
    (index : F) (fields : List F) : Prop where
  traceAt : traces[s.air]? = some (some trace)
  inBounds : j < trace.size
  live : cell (frameAt trace #[] j).cur 0 = 1
  indexEq : index = s.index (cell (frameAt trace #[] j).cur 1)
  fieldsEq : fields = s.fields (frameAt trace #[] j).cur

theorem live_of_off {r : Frame} {params : Array F} {col : Nat}
    (zero : total params r (off col) = 0) (nonzero : cell r.cur col ≠ 0) :
    cell r.cur 0 = 1 := by
  simp only [off, total] at zero
  have eq := ((babyBear_mul_eq_zero _ _).mp zero).resolve_right nonzero
  grind

/-- A unit read on any store bus matches a provider on an evaluated,
enabled row, with the full message of that provider. -/
theorem lookupMessage_of_evaluate {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {bus : Nat} {message : List F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (busKind : bus ∈ storeBuses) (sent : ((bus, message), (1 : F)) ∈ events) :
    ∃ (s : Store) (trace : Trace) (j : Nat) (index : F) (fields : List F),
      s.bus = bus ∧ message = index :: fields ∧ ReadAt traces s trace j index fields := by
  have layout := (Generated.decodeCheckedKernel_iff.mp decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  have internal : bus ≠ 2 := by
    intro eq
    subst bus
    exact (by decide : 2 ∉ storeBuses) busKind
  obtain ⟨m, hm, notZero, notOne⟩ :=
    match_local balanced (Generated.event_bound layout evaluation) boundaryBus internal sent
  obtain ⟨airIndex, a, trace, pv, j, out, it, airAt, traceAt, _, hj, accepted, registered, eq⟩ :=
    event_origin evaluation hm
  have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have countEq : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
  have zeros := (row_total accepted).1
  rcases route_of_inventory checked (List.mem_of_getElem? airAt) registered (busEq ▸ busKind) with
    bit | ⟨s, id, rfl⟩
  · have count := Range.requestCountBit_sound bit zeros
    rw [countEq] at count
    exact (count.elim notZero notOne).elim
  · have atStore := (HeightLimit.covers_at cover airAt).1.symm.trans id
    subst airIndex
    have shape := shape_of_inventory checked airAt
    simp only [Store.shapeMatches, Bool.and_eq_true, decide_eq_true_eq] at shape
    have nonzero : cell (frameAt trace pv j).cur s.countCol ≠ 0 := by
      intro h
      change -cell (frameAt trace pv j).cur s.countCol = m at countEq
      rw [h] at countEq
      exact notZero countEq.symm
    have live := live_of_off (zeros _ shape.1.1.1.1.2) nonzero
    have msg := congrArg (fun e : Event => e.1.2) eq
    simp only [emit, Store.provider, List.map_cons, indexExpr_total, List.map_map,
      Function.comp_def, total] at msg
    exact ⟨s, trace, j, s.index (cell (frameAt trace pv j).cur 1),
      s.fields (frameAt trace pv j).cur, busEq, msg.symm, ⟨traceAt, hj, live, rfl, rfl⟩⟩

/-- An indexed unit read identifies a live row carrying exactly its requested fields. -/
theorem lookup_of_evaluate {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event} {bus : Nat} {index : F} {fields : List F}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (busKind : bus ∈ storeBuses) (sent : ((bus, index :: fields), (1 : F)) ∈ events) :
    ∃ (s : Store) (trace : Trace) (j : Nat), s.bus = bus ∧ ReadAt traces s trace j index fields := by
  obtain ⟨s, trace, j, actualIndex, actualFields, busEq, message, found⟩ :=
    lookupMessage_of_evaluate decoded checked evaluation balanced boundaryBus busKind sent
  obtain ⟨rfl, rfl⟩ := List.cons.inj message
  exact ⟨s, trace, j, busEq, found⟩

end VLean.K.Stores
