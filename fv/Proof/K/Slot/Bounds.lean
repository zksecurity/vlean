import Proof.K.Range.Inventory
import Proof.Swirl.Tables

/-! Range lookup bounds for an evaluation whose boundary holds only
compression events. `Range.unit_lookup` reads the same bounds from a checked
witness, whose boundary is its list of compression providers. -/

set_option autoImplicit false
namespace VLean.K.Slot

open Swirl

private theorem maxLog_of_decoded {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    (h : Generated.decodeCircuit slots = some key) : key.circuit.maxLog = 24 := by
  simp only [Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

private theorem small_table {c : Circuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {a : Air} {s : AirShape} {pv : Array F} {ht : Option Nat} {t : Option Trace}
    {out : List Event}
    (maxLog : c.maxLog = 24)
    (evaluation : evaluate c params pvs heights traces = some events)
    (logAt : heights[a.id]? = some ht)
    (facts : TableFacts a s params pv ht t out) :
    (t.getD #[]).size < 2013265921 := by
  cases ht with
  | none => simp [(facts.absent rfl).1]
  | some k =>
    obtain ⟨rows, hTrace, hSize, _⟩ := facts.present k rfl
    have le := checkShape_height (evaluate_guard evaluation).1 logAt
    rw [maxLog] at le
    simp only [hTrace, Option.getD_some, hSize]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) (by decide)

/-- Some event at a requested range key has a count other than zero and one. -/
private theorem match_local {events boundary : List Event} {bus : Nat} {msg : List F}
    (balanced : Balanced (events ++ boundary)) (small : events.length < 2013265921)
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) (internal : bus ≠ 2)
    (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ m : F, ((bus, msg), m) ∈ events ∧ m ≠ 0 ∧ m ≠ 1 := by
  refine Classical.byContradiction fun none => ?_
  have unit : ∀ e ∈ events, e.1 = (bus, msg) → e.2 = 0 ∨ e.2 = 1 := by
    intro e he ek
    refine Classical.byContradiction fun c => ?_
    exact none ⟨e.2, ek ▸ he, fun z => c (.inl z), fun o => c (.inr o)⟩
  obtain ⟨m, hm, _⟩ := balanced.match_send_suffix small sent unit
  exact internal (boundaryBus _ hm)

/-- A unit request on either range bus has an in-range singleton message.
Every other count on these buses is a bit, so the request is answered by a
row of the range table itself. -/
theorem unit_range_lookup {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events boundary : List Event}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (providers : Range.providersMatch key = true) (routing : Range.routingMatches key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    {bus bits : Nat} (rangeBus : (bus = 0 ∧ bits = 16) ∨ (bus = 124 ∧ bits = 12))
    {msg : List F} (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ x : F, msg = [x] ∧ x.val < 2 ^ bits := by
  obtain ⟨raw, cover⟩ := Generated.decodeCircuitChecked_iff.mp decoded
  have internal : bus ≠ 2 := by rcases rangeBus with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨m, matched, notZero, notOne⟩ := match_local balanced
    (Generated.event_bound decoded evaluation) boundaryBus internal sent
  obtain ⟨outputs, tables, flatten⟩ := evaluate_tables _ _ _ _ _ _ evaluation
  obtain ⟨tableOut, htableOut, hEvent⟩ := List.mem_flatten.mp (flatten ▸ matched)
  obtain ⟨⟨a, t⟩, ha, call⟩ := mapM_mem_out _ _ _ tables _ htableOut
  obtain ⟨index, atIndex⟩ := List.getElem?_of_mem ha
  obtain ⟨airAt, _⟩ := List.getElem?_zip_eq_some.mp atIndex
  have id := (HeightLimit.covers_at cover airAt).1
  obtain ⟨shape, pv, height, _, _, logAt, facts⟩ := tableCall_facts _ _ _ _ _ _ _ call
  have tableSmall := small_table (maxLog_of_decoded raw) evaluation logAt facts
  obtain ⟨air0, air1⟩ := Range.providers_of_match providers
  by_cases zero : a.id = 0
  · have atZero : index = 0 := id.symm.trans zero
    rw [atZero] at airAt
    have eq : a = Range.rangeAir 0 0 16 := Option.some.inj (airAt.symm.trans air0)
    subst a
    obtain ⟨x, key', bound⟩ := (Range.provider_table facts tableSmall (by decide)).2 _ hEvent
    have busZero : bus = 0 := congrArg Prod.fst key'
    rcases rangeBus with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact ⟨x, congrArg Prod.snd key', bound⟩
    · omega
  by_cases one : a.id = 1
  · have atOne : index = 1 := id.symm.trans one
    rw [atOne] at airAt
    have eq : a = Range.rangeAir 1 124 12 := Option.some.inj (airAt.symm.trans air1)
    subst a
    obtain ⟨x, key', bound⟩ := (Range.provider_table facts tableSmall (by decide)).2 _ hEvent
    have bus124 : bus = 124 := congrArg Prod.fst key'
    rcases rangeBus with ⟨h, _⟩ | ⟨_, rfl⟩
    · omega
    · exact ⟨x, congrArg Prod.snd key', bound⟩
  · obtain ⟨j, _, rowEvents, hrowMem, hrow⟩ := table_event_mem _ _ _ _ _ _ _ facts _ hEvent
    obtain ⟨zeros, rfl⟩ := row_total hrow
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hrowMem
    have route := List.all_eq_true.mp routing a (List.mem_of_getElem? airAt)
    simp only [beq_eq_false_iff_ne.mpr zero, beq_eq_false_iff_ne.mpr one,
      Bool.false_or] at route
    have count := List.all_eq_true.mp route i hi
    have onBus : i.bus = bus := congrArg (fun e : Event => e.1.1) eq
    have bit : Range.requestCountBit a.zeros i.count = true := by
      rcases rangeBus with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simpa [onBus] using count
    have value := Range.requestCountBit_sound bit zeros
    rw [show total params _ i.count = m from congrArg Prod.snd eq] at value
    exact (value.elim notZero notOne).elim

/-- Both range bounds of an evaluation with a compression boundary. -/
theorem lookupBounds_of_boundary {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events boundary : List Event}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (providers : Range.providersMatch key = true) (routing : Range.routingMatches key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2) :
    Range.LookupBounds events := by
  constructor
  · intro x sent
    obtain ⟨y, eq, bound⟩ := unit_range_lookup decoded providers routing evaluation balanced
      boundaryBus (.inl ⟨rfl, rfl⟩) sent
    cases List.cons.inj eq |>.1
    exact bound
  · intro x sent
    obtain ⟨y, eq, bound⟩ := unit_range_lookup decoded providers routing evaluation balanced
      boundaryBus (.inr ⟨rfl, rfl⟩) sent
    cases List.cons.inj eq |>.1
    exact bound

#print axioms lookupBounds_of_boundary

end VLean.K.Slot
