import Proof.K.Slot.Sources

/-! Route a declaration request to the row carrying its CORE and the
corresponding slot read. The register that answered the request is
preserved so the distinction between local and imported rows is explicit. -/

set_option autoImplicit false
namespace VLean.K.Slot
open Swirl Expressions ExportCore

structure SourceRow (key : OracleCircuit) (params : Array F) (events : List Event)
    (bus : Nat) (id : F) (rest : List F) (route : Route) (a : Air) (r : Frame)
    (out : List Event) : Prop where
  listed : route ∈ sources bus
  member : a ∈ key.circuit.airs
  airId : a.id = route.air
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  live : cell r.cur route.gateCol = 1
  slot : cell r.cur route.occurrence = id
  register : ∃ it ∈ a.interactions, fits a it route = true ∧ ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧
    emit params r it = ((bus, id :: rest), m)
  importCore : bus = 27 → importRequest route ∈ a.interactions
  compressions : ∀ reg ∈ route.compressions, a.interactions[reg.1]? = some reg.2
  tied : ∃ it ∈ a.interactions, tiesSlot a route it = true

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {a : Air} {r : Frame} {out : List Event} {id : F} {route : Route}
  {log : J0.Log} {arena : Nat → Vector F 8} {bus : Nat} {rest : List F}

private theorem of_fits {it : Interaction} {m : F}
    (member : a ∈ key.circuit.airs) (reg : it ∈ a.interactions)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (nz : m ≠ 0) (no : m ≠ 1) (eq : emit params r it = ((bus, id :: rest), m))
    (listed : route ∈ sources bus) (layout : fits a it route = true) :
    SourceRow key params events bus id rest route a r out := by
  have actual : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have fitsAt := layout
  unfold fits at layout
  split at layout
  · rename_i mult head tail count msg
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, actual] at layout
    obtain ⟨⟨⟨⟨⟨air, rfl⟩, off⟩, pull⟩, calls⟩, slot⟩ := layout
    have nonzero : -cell r.cur mult ≠ 0 := by
      have mass : total params r it.count = m := congrArg Prod.snd eq
      rw [count] at mass
      exact fun z => nz (mass.symm.trans z)
    have on := ExportCore.provider_live (route := {route with countCol := mult}) accepted off nonzero
    have payload : it.message.map (total params r) = id :: rest :=
      congrArg (fun e : Event => e.1.2) eq
    rw [msg, List.map_cons] at payload
    refine ⟨listed, member, air, accepted, included, on, (List.cons.inj payload).1,
      ⟨it, reg, fitsAt, m, nz, no, eq⟩, ?_, ?_, List.any_eq_true.mp slot⟩
    · intro same
      simpa only [same, bne_self_eq_false, Bool.false_or, List.contains_iff_mem] using pull
    · intro pair mem
      exact decide_eq_true_eq.mp (List.all_eq_true.mp calls pair mem)
  · contradiction

theorem source_of_request (batch : Batch key params pvs heights traces events)
    (inv : checkSources key = true) (side : bus = 26 ∨ bus = 27)
    (sent : ((bus, id :: rest), (1 : F)) ∈ events) :
    ∃ route a r out, SourceRow key params events bus id rest route a r out := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨_, balanced, boundaryBus⟩ := batch.balance
  obtain ⟨m, hm, nz, no⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by omega) sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, reg, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  obtain ⟨out', accepted', included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have member := List.mem_of_getElem? airAt
  have chk := List.all_eq_true.mp (List.all_eq_true.mp inv a member) it reg
  have actual : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have ok : (bus == 26 || bus == 27) = true := by simpa using side
  simp only [actual, ok, ite_true] at chk
  split at chk
  · have bit := Range.requestCountBit_sound chk (row_total accepted).1
    have mass : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
    rw [mass] at bit
    exact (bit.elim nz no).elim
  obtain ⟨route, listed, fit⟩ := List.any_eq_true.mp chk
  exact ⟨_, _, _, _, of_fits member reg accepted included nz no eq listed fit⟩

theorem address_of_slot (batch : Batch key params pvs heights traces events)
    (replay : SetupReplay arena params log) (listed : route ∈ sources bus)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) (slot : cell r.cur route.occurrence = id)
    (tied : ∃ it ∈ a.interactions, tiesSlot a route it = true) :
    Address.read traces id = (route.entry params r).address := by
  obtain ⟨it, mem, ties⟩ := tied
  unfold tiesSlot at ties
  split at ties
  · contradiction
  · rename_i ix fields msg
    simp only [Bool.and_eq_true, beq_iff_eq] at ties
    obtain ⟨⟨⟨busEq, rfl⟩, count⟩, linked⟩ := ties
    have on : total params r it.count = 1 := by rw [count]; exact live
    have sent := included _ (L.row_emit accepted mem)
    simp only [emit, msg, busEq, List.map_cons, total, slot, on] at sent
    have eq := Address.tied_sound (row_total accepted).1 on linked
    rw [Address.read_slot batch sent, ← slot_address replay listed, Limbs.read, eq,
      List.map_drop]

theorem SourceRow.address (source : SourceRow key params events bus id rest route a r out)
    (batch : Batch key params pvs heights traces events) (replay : SetupReplay arena params log) :
    Address.read traces id = (route.entry params r).address :=
  address_of_slot batch replay source.listed source.accepted source.included source.live
    source.slot source.tied

theorem SourceRow.opens (source : SourceRow key params events bus id rest route a r out)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) :
    Entry.Opens log (route.output.read params r) (route.entry params r) :=
  Route.opens_of_row source.accepted source.included source.live rfl source.compressions
    (fun _ => source_quotient source.listed) (.of_replay layout_checked replay) compress

theorem SourceRow.request (source : SourceRow key params events 27 id rest route a r out) :
    ((41, id :: route.output.read params r), (1 : F)) ∈ events := by
  have sent := source.included _ (L.row_emit source.accepted (source.importCore rfl))
  simpa only [emit, importRequest, List.map_cons, total, source.slot, source.live, Limbs.read] using sent

/-- An imported slot receives its entry from an actual earlier batch, at
the same address that the local term and level readers use. -/
theorem SourceRow.import_valid {valid : Entry → Prop}
    (source : SourceRow key params events 27 id rest route a r out)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events) :
    valid (route.entry params r) := by
  have backed : Backed log valid (route.output.read params r) := prior.1 _ source.request
  exact backed.read good (source.opens replay compress)

theorem Owner.source {kind universes rank : F} {valid : Entry → Prop}
    (owner : Owner events id kind universes rank)
    (batch : Batch key params pvs heights traces events) (inv : checkSources key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬J0.Bad log) (prior : ImportsBacked log valid events) :
    ∃ route a r out,
      Address.read traces id = (route.entry params r).address ∧
      Entry.Opens log (route.output.read params r) (route.entry params r) ∧
      ((rank = 0 ∧ SourceRow key params events 27 id [] route a r out ∧ valid (route.entry params r)) ∨
       (rank ≠ 0 ∧ SourceRow key params events 26 id [rank] route a r out)) := by
  rcases owner.origin with ⟨zero, req⟩ | ⟨pos, req⟩
  · obtain ⟨route, a, r, out, found⟩ := source_of_request batch inv (.inr rfl) req
    exact ⟨route, a, r, out, found.address batch replay, found.opens replay compress,
      .inl ⟨zero, found, found.import_valid replay compress good prior⟩⟩
  · obtain ⟨route, a, r, out, found⟩ := source_of_request batch inv (.inl rfl) req
    exact ⟨route, a, r, out, found.address batch replay, found.opens replay compress,
      .inr ⟨pos, found⟩⟩

end VLean.K.Slot
