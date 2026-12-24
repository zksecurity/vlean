import Proof.K.JudgmentRouting.Inventory
import Proof.Swirl.Tables

set_option autoImplicit false
namespace VLean.K.JudgmentRouting

open Swirl

/-- A provider at its listed register and a concrete row of the evaluated
AIR's trace. The entire bus message is preserved, including rank and mode. -/
structure ProviderRow (key : OracleCircuit) (route : Route) (a : Air)
    (params : Array F) (pvs : List (Array F)) (traces : List (Option Trace))
    (trace : Trace) (pv : Array F) (j : Nat) (out events : List Event)
    (bus : Nat) (message : List F) : Prop where
  listed : route ∈ routes
  airId : a.id = route.air
  airAt : key.circuit.airs[route.air]? = some a
  register : a.interactions[route.register]? = some route.provider
  traceAt : traces[route.air]? = some (some trace)
  publicAt : pvs[route.air]? = some pv
  rowIndex : j < trace.size
  accepted : row a params (frameAt trace pv j) = some out
  included : ∀ e ∈ out, e ∈ events
  received : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧
    emit params (frameAt trace pv j) route.provider = ((bus, message), m)
  live : route.gate.Live (frameAt trace pv j)

def HasProvider (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (bus : Nat) (message : List F) : Prop :=
  ∃ route a trace pv j out,
    ProviderRow key route a params pvs traces trace pv j out events bus message

private theorem net_filter_key (events : List Event) (k l : Key) :
    net (events.filter fun e => e.1 == k) l = if l = k then net events l else 0 := by
  induction events with
  | nil => by_cases same : l = k <;> simp [same, net_nil]
  | cons e events ih =>
    by_cases same : l = k
    · subst l
      by_cases he : e.1 = k <;> simp [he, net_cons, ih]
    · by_cases he : e.1 = k
      · simp [he, Ne.symm same, net_cons, ih, same]
      · simp [he, ih, same]

private theorem match_local {events boundary : List Event} {k : Key}
    (balanced : Balanced (events ++ boundary)) (small : events.length < 2013265921)
    (absent : ∀ e ∈ boundary, e.1 ≠ k) (sent : (k, (1 : F)) ∈ events) :
    ∃ m : F, (k, m) ∈ events ∧ m ≠ 0 ∧ m ≠ 1 := by
  have empty : (boundary.filter fun e => e.1 == k) = [] :=
    List.filter_eq_nil_iff.mpr (fun e he => by simpa using absent e he)
  have netBoundary : net boundary k = 0 := by
    simpa [empty, net_nil] using (net_filter_key boundary k k).symm
  have netEvents := balanced k
  rw [net_append, netBoundary, Fin.add_zero] at netEvents
  have localBalanced : Balanced (events.filter fun e => e.1 == k) := by
    intro l
    rw [net_filter_key]
    split
    · next eq => exact eq.symm ▸ netEvents
    · rfl
  obtain ⟨m, hm, hn, ho⟩ := localBalanced.match_send
    (Nat.lt_of_le_of_lt (List.length_filter_le _ _) small)
    (List.mem_filter.mpr ⟨sent, by simp⟩)
  exact ⟨m, (List.mem_filter.mp hm).1, hn, ho⟩

/-- Every positive unit event on an internal judgment bus matches a live
provider register on an evaluated K row. Only the local events enter the
characteristic bound. -/
theorem provider_of_request {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events boundary : List Event} {bus : Nat} {message : List F}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (busKind : IsJudgmentBus bus)
    (sent : ((bus, message), (1 : F)) ∈ events) :
    HasProvider key params pvs traces events bus message := by
  have cover := (Generated.decodeCircuitChecked_iff.mp decoded).2
  have absent : ∀ e ∈ boundary, e.1 ≠ (bus, message) := by
    intro e he eq
    have eb : 2 = bus := (boundaryBus e he).symm.trans (congrArg Prod.fst eq)
    rcases busKind with h | h | h <;> omega
  obtain ⟨m, matched, notZero, notOne⟩ :=
    match_local balanced (Generated.event_bound decoded evaluation) absent sent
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
  have itBus : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  rcases inventory_at checked (List.mem_of_getElem? airAt) hi (itBus ▸ busKind) with
    request | ⟨route, listed, airId, rfl, rfl, gates⟩
  · have bit := Range.requestCountBit_sound request.2 (row_total accepted).1
    have count : total params (frameAt (t.getD #[]) pv j) it.count = m := congrArg Prod.snd eq
    rw [count] at bit
    exact (bit.elim notZero notOne).elim
  · have live := provider_live accepted gates (fun h => notZero ((congrArg Prod.snd eq).symm.trans h))
    have indexEq := id.symm.trans airId
    cases t with
    | none => exact (Nat.not_lt_zero _ jBound).elim
    | some trace =>
      exact ⟨route, a, trace, pv, j, rowOut j,
        ⟨listed, airId, indexEq ▸ airAt, hi, indexEq ▸ traceAt, airId ▸ pvAt,
          jBound, accepted, included, ⟨m, notZero, notOne, eq⟩, live⟩⟩

#print axioms provider_of_request

end VLean.K.JudgmentRouting
