import Proof.K.Range.Provider
import Proof.K.Range.Counts
import Proof.EndToEnd.CircuitExecution
import Proof.K.CandidateSlots

/-! Range lookups on the internal buses of a checked production K execution. -/

set_option autoImplicit false
namespace VLean.K.Range

open Swirl EndToEnd

private theorem decoded_fields {key : OracleCircuit}
    (h : Generated.decodeCircuit Generated.candidateSlots = some key) :
    key.compressBus = 2 ∧ key.circuit.maxLog = 24 := by
  simp only [Generated.decodeCircuit, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

private theorem small_table {c : Circuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {a : Air} {s : AirShape} {pv : Array F} {ht : Option Nat} {t : Option Trace}
    {out : List Event}
    (maxLog : c.maxLog = 24)
    (ev : evaluate c params pvs heights traces = some events)
    (logAt : heights[a.id]? = some ht)
    (facts : TableFacts a s params pv ht t out) :
    (t.getD #[]).size < 2013265921 := by
  cases ht with
  | none => simp [(facts.absent rfl).1]
  | some k =>
    obtain ⟨rows, hTrace, hSize, _⟩ := facts.present k rfl
    have le := checkShape_height (evaluate_guard ev).1 logAt
    rw [maxLog] at le
    simp only [hTrace, Option.getD_some, hSize]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) (by decide)

private theorem provider_or_bit {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events : List Event} {event : Event}
    (maxLog : key.circuit.maxLog = 24)
    (cover : Generated.heightLimit.covers key.circuit.airs = true)
    (providers : providersMatch key = true)
    (routing : routingMatches key = true)
    (ev : evaluate key.circuit params pvs heights traces = some events)
    (mem : event ∈ events) {bus bits : Nat}
    (rangeBus : (bus = 0 ∧ bits = 16) ∨ (bus = 124 ∧ bits = 12))
    (onBus : event.1.1 = bus) :
    (∃ x : F, event.1 = (bus, [x]) ∧ x.val < 2 ^ bits) ∨ event.2 = 0 ∨ event.2 = 1 := by
  obtain ⟨outputs, tables, rfl⟩ := evaluate_tables _ _ _ _ _ _ ev
  obtain ⟨out, hout, hmem⟩ := List.mem_flatten.mp mem
  obtain ⟨⟨air, trace⟩, hentry, htable⟩ := mapM_mem_out _ _ _ tables out hout
  obtain ⟨index, atIndex⟩ := List.getElem?_of_mem hentry
  obtain ⟨airAt, _⟩ := List.getElem?_zip_eq_some.mp atIndex
  have id := (HeightLimit.covers_at cover airAt).1
  obtain ⟨shape, pv, height, _, _, logAt, facts⟩ := tableCall_facts _ _ _ _ _ _ _ htable
  have tableSmall := small_table maxLog ev logAt facts
  rcases providers_of_match providers with ⟨air0, air1⟩
  have rangeEvent {b n : Nat} (eq : event.1.1 = b)
      (tableMsg : ∃ x : F, event.1 = (b, [x]) ∧ x.val < 2 ^ n) :
      ∃ x : F, event.1 = (bus, [x]) ∧ x.val < 2 ^ n := by
    rwa [← onBus, eq]
  by_cases zero : air.id = 0
  · have eq : air = rangeAir 0 0 16 :=
      Option.some.inj ((id ▸ zero : index = 0) ▸ airAt |>.symm.trans air0)
    subst air
    obtain ⟨x, msg, bound⟩ := (provider_table facts tableSmall (by decide)).2 event hmem
    have busZero : bus = 0 := onBus.symm.trans (congrArg Prod.fst msg)
    rcases rangeBus with ⟨_, rfl⟩ | ⟨h, _⟩
    · exact .inl (rangeEvent (congrArg Prod.fst msg) ⟨x, msg, bound⟩)
    · omega
  by_cases one : air.id = 1
  · have eq : air = rangeAir 1 124 12 :=
      Option.some.inj ((id ▸ one : index = 1) ▸ airAt |>.symm.trans air1)
    subst air
    obtain ⟨x, msg, bound⟩ := (provider_table facts tableSmall (by decide)).2 event hmem
    have bus124 : bus = 124 := onBus.symm.trans (congrArg Prod.fst msg)
    rcases rangeBus with ⟨h, _⟩ | ⟨_, rfl⟩
    · omega
    · exact .inl (rangeEvent (congrArg Prod.fst msg) ⟨x, msg, bound⟩)
  · obtain ⟨j, _, rowEvents, hrowMem, hrow⟩ :=
      table_event_mem _ _ _ _ _ _ _ facts _ hmem
    obtain ⟨zeros, rfl⟩ := row_total hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrowMem
    have route := List.all_eq_true.mp routing air (List.mem_of_getElem? airAt)
    simp only [beq_eq_false_iff_ne.mpr zero, beq_eq_false_iff_ne.mpr one,
      Bool.false_or] at route
    have count := List.all_eq_true.mp route i hi
    change i.bus = bus at onBus
    have bit : requestCountBit air.zeros i.count = true := by
      rcases rangeBus with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simpa [onBus] using count
    exact .inr (requestCountBit_sound bit zeros)

/-- A unit request on either K range bus has an in-range singleton message.
The height budget bounds the number of row events below the field modulus,
and the only external provider bus is compression. -/
theorem unit_lookup {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {events : List Event}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : providersMatch key = true) (routing : routingMatches key = true)
    (checked : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events)
    {bus bits : Nat} (rangeBus : (bus = 0 ∧ bits = 16) ∨ (bus = 124 ∧ bits = 12))
    {msg : List F} (sent : ((bus, msg), (1 : F)) ∈ events) :
    ∃ x : F, msg = [x] ∧ x.val < 2 ^ bits := by
  have layout := (Generated.decodeCheckedKernel_iff.mp decoded).1
  obtain ⟨raw, cover⟩ := Generated.decodeCircuitChecked_iff.mp layout
  obtain ⟨compressBus, maxLog⟩ := decoded_fields raw
  obtain ⟨actual, heval, balance⟩ := checked.sat
  have actualEq : actual = events := Option.some.inj (heval.symm.trans evaluated)
  subst actual
  simp only [noRequests, List.map_nil, List.nil_append] at balance
  by_contra absent
  have unit : ∀ e ∈ events, e.1 = (bus, msg) → e.2 = 0 ∨ e.2 = 1 := by
    intro e he keyEq
    rcases provider_or_bit maxLog cover providers routing evaluated he rangeBus
      (congrArg Prod.fst keyEq) with ⟨x, eq, bound⟩ | bit
    · exact False.elim (absent ⟨x, congrArg Prod.snd (keyEq.symm.trans eq), bound⟩)
    · exact bit
  obtain ⟨m, hm, _⟩ :=
    Balanced.match_send_suffix balance (Generated.event_bound layout evaluated) sent unit
  obtain ⟨r, _, eq⟩ := List.mem_map.mp hm
  have busEq : key.compressBus = bus := congrArg (fun e : Event => e.1.1) eq
  rcases rangeBus with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- All range lookup lemmas for one checked evaluation. -/
def LookupBounds (events : List Event) : Prop :=
  (∀ x : F, ((0, [x]), (1 : F)) ∈ events → x.val < 2 ^ 16) ∧
  (∀ x : F, ((124, [x]), (1 : F)) ∈ events → x.val < 2 ^ 12)

theorem lookupBounds_of_checked {key : OracleCircuit} {params : Array F}
    {p : Equiv.Perm Block} {seen : Finset Block} {w : Witness} {events : List Event}
    (decoded : Generated.decodeCheckedKernel Generated.candidateSlots = some key)
    (providers : providersMatch key = true) (routing : routingMatches key = true)
    (checked : RowsChecked p seen key params w []) (noRequests : w.requests = [])
    (evaluated : evaluate key.circuit params w.publicValues w.heights w.traces = some events) :
    LookupBounds events := by
  constructor
  · intro x sent
    obtain ⟨y, eq, bound⟩ :=
      unit_lookup decoded providers routing checked noRequests evaluated (.inl ⟨rfl, rfl⟩) sent
    cases List.cons.inj eq |>.1
    exact bound
  · intro x sent
    obtain ⟨y, eq, bound⟩ :=
      unit_lookup decoded providers routing checked noRequests evaluated (.inr ⟨rfl, rfl⟩) sent
    cases List.cons.inj eq |>.1
    exact bound

end VLean.K.Range
