import Proof.K.Slot.Inventory
import Proof.L.Key
import Proof.Swirl.Tables

/-! Route a unit Slot lookup to a valid row of the slot store. -/

set_option autoImplicit false
namespace VLean.K.Slot

open Swirl

/-- A row of the evaluated trace of AIR 11. Its valid flag is one and the
record in columns 1 and 7–29 is the whole bus message. -/
structure ProviderRow (key : OracleCircuit) (a : Air) (params : Array F)
    (pvs : List (Array F)) (traces : List (Option Trace)) (trace : Trace) (pv : Array F)
    (j : Nat) (out events : List Event) (message : List F) : Prop where
  airId : a.id = 11
  airAt : key.circuit.airs[11]? = some a
  traceAt : traces[11]? = some (some trace)
  publicAt : pvs[11]? = some pv
  rowIndex : j < trace.size
  accepted : row a params (frameAt trace pv j) = some out
  included : ∀ e ∈ out, e ∈ events
  message : message =
    cell (frameAt trace pv j).cur 1 :: L.cols (frameAt trace pv j).cur 7 23
  live : cell (frameAt trace pv j).cur 0 = 1

def HasProvider (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (message : List F) : Prop :=
  ∃ a trace pv j out, ProviderRow key a params pvs traces trace pv j out events message

theorem ProviderRow.airMem {key : OracleCircuit} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {message : List F}
    (provider : ProviderRow key a params pvs traces trace pv j out events message) :
    a ∈ key.circuit.airs :=
  List.mem_of_getElem? provider.airAt

/-- Some event at the requested key has a count other than zero and one.
The boundary holds only compression events. -/
private theorem match_local {events boundary : List Event} {message : List F}
    (balanced : Balanced (events ++ boundary)) (small : events.length < 2013265921)
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (sent : ((7, message), (1 : F)) ∈ events) :
    ∃ m : F, ((7, message), m) ∈ events ∧ m ≠ 0 ∧ m ≠ 1 := by
  refine Classical.byContradiction fun none => ?_
  have unit : ∀ e ∈ events, e.1 = (7, message) → e.2 = 0 ∨ e.2 = 1 := by
    intro e he ek
    refine Classical.byContradiction fun c => ?_
    exact none ⟨e.2, ek ▸ he, fun z => c (.inl z), fun o => c (.inr o)⟩
  obtain ⟨m, hm, _⟩ := balanced.match_send_suffix small sent unit
  have bus : (7 : Nat) = 2 := boundaryBus _ hm
  exact absurd bus (by decide)

private theorem provider_live {a : Air} {params : Array F} {r : Frame} {out : List Event}
    (accepted : row a params r = some out) (gate : inactive ∈ a.zeros)
    (nonzero : (emit params r provider).2 ≠ 0) : cell r.cur 0 = 1 := by
  have nz : cell r.cur 257 ≠ 0 := by
    intro z
    apply nonzero
    change -cell r.cur 257 = 0
    rw [z]
    rfl
  have off := ((babyBear_mul_eq_zero _ _).mp ((row_total accepted).1 _ gate)).resolve_right nz
  simp only [total] at off
  grind

/-- Every positive unit event on the Slot bus is answered by register 43 of
a valid row of AIR 11. Only the local events enter the characteristic bound. -/
theorem provider_of_request {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events boundary : List Event} {message : List F}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (sent : ((7, message), (1 : F)) ∈ events) :
    HasProvider key params pvs traces events message := by
  have cover := (Generated.decodeCircuitChecked_iff.mp decoded).2
  obtain ⟨m, matched, notZero, notOne⟩ :=
    match_local balanced (Generated.event_bound decoded evaluation) boundaryBus sent
  obtain ⟨outputs, tables, flatten⟩ := evaluate_tables _ _ _ _ _ _ evaluation
  obtain ⟨tableOut, htableOut, hEvent⟩ := List.mem_flatten.mp (flatten ▸ matched)
  obtain ⟨⟨a, t⟩, ha, call⟩ := mapM_mem_out _ _ _ tables _ htableOut
  obtain ⟨index, atIndex⟩ := List.getElem?_of_mem ha
  obtain ⟨airAt, traceAt⟩ := List.getElem?_zip_eq_some.mp atIndex
  have id := (HeightLimit.covers_at cover airAt).1
  obtain ⟨shape, pv, height, _, pvAt, _, facts⟩ := tableCall_facts _ _ _ _ _ _ _ call
  obtain ⟨rowOut, flatRows, rows⟩ := facts.rows
  obtain ⟨j, hj, hjEvent⟩ := List.mem_flatMap.mp (flatRows ▸ hEvent)
  have jBound := List.mem_range.mp hj
  have accepted := rows j jBound
  have included : ∀ e ∈ rowOut j, e ∈ events := by
    intro e hm
    rw [← flatten, List.mem_flatten]
    exact ⟨tableOut, htableOut, flatRows ▸ List.mem_flatMap.mpr ⟨j, hj, hm⟩⟩
  rw [(row_total accepted).2] at hjEvent
  obtain ⟨it, hit, eq⟩ := List.mem_map.mp hjEvent
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hit
  have itBus : it.bus = 7 := congrArg (fun e : Event => e.1.1) eq
  rcases inventory_at checked (List.mem_of_getElem? airAt) hi itBus with
    request | ⟨airId, _, rfl, gate⟩
  · have bit := Range.requestCountBit_sound request.2 (row_total accepted).1
    have count : total params (frameAt (t.getD #[]) pv j) it.count = m := congrArg Prod.snd eq
    rw [count] at bit
    exact (bit.elim notZero notOne).elim
  · have live := provider_live accepted gate
      (fun h => notZero ((congrArg Prod.snd eq).symm.trans h))
    have indexEq : index = 11 := id.symm.trans airId
    have msg : message = cell (frameAt (t.getD #[]) pv j).cur 1 ::
        L.cols (frameAt (t.getD #[]) pv j).cur 7 23 := by
      have h := congrArg (fun e : Event => e.1.2) eq
      simpa only [emit, provider, List.map_cons, List.map_map, Function.comp_def, total,
        L.cols] using h.symm
    cases t with
    | none => exact (Nat.not_lt_zero _ jBound).elim
    | some trace =>
      exact ⟨a, trace, pv, j, rowOut j,
        ⟨airId, indexEq ▸ airAt, indexEq ▸ traceAt, airId ▸ pvAt, jBound, accepted,
          included, msg, live⟩⟩

#print axioms provider_of_request

end VLean.K.Slot
