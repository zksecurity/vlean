import Proof.K.Stores.Local
import Proof.L.Signs

set_option autoImplicit false
namespace VLean.K.Stores
open Swirl

private theorem range_provider {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {id bus bits : Nat} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {it : Interaction}
    (maxLog : key.circuit.maxLog = 24)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (airAt : key.circuit.airs[id]? = some (Range.rangeAir id bus bits))
    (traceAt : traces[id]? = some (some trace)) (pvAt : pvs[id]? = some pv)
    (hj : j < trace.size) (accepted : row (Range.rangeAir id bus bits) params
      (frameAt trace pv j) = some out) (registered : it ∈ (Range.rangeAir id bus bits).interactions)
    (fits : 2 ^ bits ≤ 2013265921) :
    ∃ x : F, (emit params (frameAt trace pv j) it).1 = (bus, [x]) ∧ x.val < 2 ^ bits := by
  obtain ⟨outputs, _, tables⟩ := evaluate_table_facts _ _ _ _ _ _ evaluation
  have entry : (key.circuit.airs.zip traces)[id]? = some (Range.rangeAir id bus bits, some trace) := by
    simp [List.zip_eq_zipWith, List.getElem?_zipWith, airAt, traceAt]
  obtain ⟨tableOut, _, actualPV, ht, _, _, actualPVAt, logAt, facts⟩ := tables id _ _ entry
  have pvEq : actualPV = pv := Option.some.inj (actualPVAt.symm.trans pvAt)
  subst actualPV
  have small : trace.size < 2013265921 := by
    cases ht with
    | none => have := (facts.absent rfl).1; contradiction
    | some k =>
      obtain ⟨t, ht, size, _⟩ := facts.present k rfl
      cases Option.some.inj ht
      have le := checkShape_height (evaluate_guard evaluation).1 logAt
      rw [maxLog] at le
      exact size ▸ Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) (by decide)
  obtain ⟨rowOut, flat, rows⟩ := facts.rows
  have eq := Option.some.inj ((rows j hj).symm.trans accepted)
  have emitted : emit params (frameAt trace pv j) it ∈ tableOut := by
    rw [flat, List.mem_flatMap]
    exact ⟨j, List.mem_range.mpr hj, eq ▸ L.row_emit accepted registered⟩
  exact (Range.provider_table facts small fits).2 _ emitted

/-- K's range bounds with an arbitrary boundary confined to compression. -/
theorem rangeBounds_of_evaluate {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events boundary : List Event}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : Range.providersMatch key = true) (routing : Range.routingMatches key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) : Range.LookupBounds events := by
  have checked := (Generated.decodeCheckedKernel_iff.mp decoded).1
  obtain ⟨raw, cover⟩ := Generated.decodeCircuitChecked_iff.mp checked
  have maxLog : key.circuit.maxLog = 24 := by
    simp only [Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at raw
    obtain ⟨_, _, _, _, rfl⟩ := raw
    rfl
  have lookup {bus bits : Nat} (kind : (bus = 0 ∧ bits = 16) ∨ (bus = 124 ∧ bits = 12))
      (x : F) (sent : ((bus, [x]), (1 : F)) ∈ events) : x.val < 2 ^ bits := by
    have internal : bus ≠ 2 := by rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    obtain ⟨m, hm, notZero, notOne⟩ :=
      match_local balanced (Generated.event_bound checked evaluation) boundaryBus internal sent
    obtain ⟨index, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
      event_origin evaluation hm
    have busEq : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
    have countEq : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
    have id := (HeightLimit.covers_at cover airAt).1
    have useProvider {providerBus providerBits : Nat}
        (h : key.circuit.airs[index]? = some (Range.rangeAir index providerBus providerBits))
        (fits : 2 ^ providerBits ≤ 2013265921) :
        bus = providerBus ∧ x.val < 2 ^ providerBits := by
      cases Option.some.inj (airAt.symm.trans h)
      obtain ⟨y, payload, bound⟩ :=
        range_provider maxLog evaluation h traceAt pvAt hj accepted registered fits
      rw [eq] at payload
      obtain ⟨rfl, message⟩ := Prod.mk.inj payload
      cases List.cons.inj message |>.1
      exact ⟨rfl, bound⟩
    obtain ⟨air0, air1⟩ := Range.providers_of_match providers
    by_cases zero : index = 0
    · rw [zero] at useProvider
      obtain ⟨busZero, bound⟩ := useProvider air0 (by decide)
      rcases kind with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact bound
      · exact (by omega : False).elim
    by_cases one : index = 1
    · rw [one] at useProvider
      obtain ⟨bus124, bound⟩ := useProvider air1 (by decide)
      rcases kind with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (by omega : False).elim
      · exact bound
    have routed := List.all_eq_true.mp routing _ (List.mem_of_getElem? airAt)
    simp only [id, beq_eq_false_iff_ne.mpr zero, beq_eq_false_iff_ne.mpr one,
      Bool.false_or] at routed
    have request := List.all_eq_true.mp routed it registered
    have bit : Range.requestCountBit a.zeros it.count = true := by
      rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simpa [busEq] using request
    have counts := Range.requestCountBit_sound bit (row_total accepted).1
    rw [countEq] at counts
    exact (counts.elim notZero notOne).elim
  exact ⟨lookup (.inl ⟨rfl, rfl⟩), lookup (.inr ⟨rfl, rfl⟩)⟩

end VLean.K.Stores
