import Proof.K.Family.RecData.Headers
import Proof.K.History.Producers
import Proof.K.Slot.Kind.Package

/-! The batch that produced an imported recursor. The entry comes from an
export row of an earlier batch. When its interface has the header of a
recursor, this row is one of the local rows of `Provider`, so the entry has
the block and the values that a RecData or RecK request in that batch gets. -/

set_option autoImplicit false
namespace VLean.K.Family.RecData
open Swirl J0 Expressions ExportCore
open Nested.Header (RowAt emits_of_mem)
open Slot.Kind (tag)
open private cases_of_listed from Proof.K.Slot.Kind.Address
open private columns_of_live holds from Proof.K.Family.RecData.Inventory
open private entry_info setup_info from Proof.K.Point.Quotient.Export

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {log : Log} {route : Route} {arena : Nat → Vector F 8}

/-- Each local site is in its table, whether or not a message uses it. -/
def checkSites (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a => Provider.all.all fun p => a.id != p.air || siteMatches a p

/-- The checks that the producer of a recursor needs. -/
structure ProducerChecks (key : OracleCircuit) : Prop where
  core : ExportCore.checkInventory key = true
  grouped : GroupedExport.checkInventory key = true
  arrays : Arrays.checkInventory key = true
  get : Arrays.checkGet key = true
  points : Point.checkInventory key = true
  sites : checkSites key = true
  headers : checkHeaders key = true

private theorem provider_bus (listed : route ∈ routes) : route.provider.bus = 45 ∨ route.provider.bus = 120 := by
  have all : routes.all (fun t => decide (t.provider.bus = 45 ∨ t.provider.bus = 120)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all route listed)

private theorem recursor_route (listed : route ∈ routes) (grouped : route.air ∈ [212, 213, 214, 242])
    (recursor : GroupedExport.interfaceTag route = 70) : ∃ p : Provider, p ≠ .imported ∧ route = p.route := by
  have mem : route ∈ routes.filter (fun t => decide (t.air ∈ [212, 213, 214, 242] ∧
      GroupedExport.interfaceTag t = 70)) := List.mem_filter.mpr ⟨listed, decide_eq_true ⟨grouped, recursor⟩⟩
  have all : routes.filter (fun t => decide (t.air ∈ [212, 213, 214, 242] ∧ GroupedExport.interfaceTag t = 70)) =
      [Provider.ordinary.route, Provider.empty.route, Provider.positive.route, Provider.prop.route,
        Provider.original.route, Provider.auxiliary.route] := rfl
  rw [all] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h <;> exact ⟨_, by decide, h⟩

/-- The export message of a provider row is at a position of the trace, and the
row there exports the same entry. -/
private theorem placed_provider (batch : Batch key params pvs heights traces events)
    (core : ExportCore.checkInventory key = true) (setup : SetupLogged params log)
    (compress : UnitCompressLogged log events) (good : ¬Bad log) {bus : Nat} {occurrence : F} {digest : Digest}
    (provider : ProviderRow route a params r out events bus occurrence digest) :
    ∃ route' j a' r' out', RowAt key pvs traces route'.air j a' r' ∧ a' ∈ key.circuit.airs ∧
      ProviderRow route' a' params r' out' events bus occurrence digest ∧
      route.entry params r = route'.entry params r' := by
  obtain ⟨m, nz, no, eq⟩ := provider.received
  have side := provider_bus provider.listed
  rw [show route.provider.bus = bus from congrArg (fun e : Event => e.1.1) eq] at side
  have sent := provider.included _ (L.row_emit provider.accepted (List.mem_of_getElem? provider.register))
  rw [eq] at sent
  obtain ⟨s, site⟩ := emits_of_mem batch.evaluation sent
  obtain ⟨a', r', it, place, airId, member, itAt, msg⟩ := site.origin batch
  obtain ⟨out', accepted, included⟩ := place.checked batch.evaluation
  have register := List.mk_mem_zipIdx_iff_getElem?.mp itAt
  have itBus : it.bus = bus := congrArg (fun e : Event => e.1.1) msg
  rcases inventory_at core member register (itBus ▸ side) with leaf | ⟨route', listed, air, reg, rfl, off, calls⟩
  · have bit := Compression.countBit_sound leaf.2 (row_total accepted).1
    rw [show total params r' it.count = m from congrArg Prod.snd msg] at bit
    exact (bit.elim nz no).elim
  have count : -cell r'.cur route'.countCol = m := congrArg Prod.snd msg
  have output : route'.output.read params r' = digest := by
    have fields := congrArg (fun e : Event => e.1.2) msg
    change cell r'.cur route'.occurrence :: route'.output.read params r' = occurrence :: digest at fields
    exact (List.cons.inj fields).2
  have twin : ProviderRow route' a' params r' out' events bus occurrence digest :=
    ⟨listed, air, reg ▸ register, accepted, included, ⟨m, nz, no, msg⟩,
      provider_live accepted off (count ▸ nz), output, calls⟩
  have backed : Backed log (· = route'.entry params r') digest := ⟨_, twin.core_hash setup compress, rfl⟩
  exact ⟨route', s.row, a', r', out', (airId.symm.trans air) ▸ place, member, twin,
    backed.read good (provider.core_hash setup compress)⟩

private theorem RecHeader.tag {info : Digest} {np ni motives minors isK : F} (good : ¬Bad log)
    (h : RecHeader log info np ni motives minors isK) : tag log info = 70 := by
  obtain ⟨_, _, _, _, _, opened⟩ := h
  rw [Slot.Kind.tag, blocks_of_absorb good opened]
  rfl

/-- Only a grouped recursor row exports an interface with the tag 70. -/
private theorem provider_of_tag (batch : Batch key params pvs heights traces events) (checks : ProducerChecks key)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) (good : ¬Bad log)
    (functional : Functional log) (member : a ∈ key.circuit.airs) {bus : Nat} {occurrence : F} {digest : Digest}
    (provider : ProviderRow route a params r out events bus occurrence digest)
    (recursor : tag log (route.entry params r).info = 70) : ∃ p : Provider, p ≠ .imported ∧ route = p.route := by
  rcases cases_of_listed provider.listed with fact | single | quot | block
  · rw [Slot.Kind.fact_interface replay good provider fact] at recursor
    exact absurd recursor (by decide)
  · obtain ⟨value, _, _, eq, opened⟩ := Point.info_opening checks.points member provider single compress
    rw [Slot.Kind.tag, blocks_of_absorb good opened] at recursor
    have recursor : value = 70 := recursor
    rw [eq] at recursor
    simp at single
    rcases single with h | h | h | h <;> rw [h] at recursor <;> exact absurd recursor (by decide)
  · obtain ⟨i, rfl⟩ := Point.Quotient.route_cases provider.listed quot
    obtain ⟨_, info⟩ := setup_info replay i
    rw [entry_info, Slot.Kind.tag, blocks_of_absorb good info] at recursor
    exact absurd (show (72 : F) = 70 from recursor) (by decide)
  · have settled := GroupedExport.settled_of_functional batch checks.grouped checks.arrays checks.get
      member provider compress functional
    obtain ⟨_, _, ⟨_, _, _, info⟩, _⟩ := GroupedExport.tagged_of_settled batch checks.grouped checks.arrays
      member provider (GroupedExport.columns_of_grouped provider.listed block) compress settled
    rw [Slot.Kind.tag, blocks_of_absorb good info] at recursor
    exact recursor_route provider.listed block recursor

/-- **The producer of a recursor.** An entry that a batch produced, and whose
interface has the header of a recursor, is the entry of a local provider row
of that batch. The columns of the row are the fields of the header, and the
slot of the row has the address of the entry. -/
theorem producer_of_header (checks : ProducerChecks key) (blocks : Checks key)
    (replay : SetupReplay arena params log) (good : ¬Bad log) (functional : Functional log) {e : Entry}
    (produced : Produced key params log e) {np ni motives minors isK : F}
    (header : RecHeader log e.info np ni motives minors isK) :
    ∃ (w : EndToEnd.Witness) (events : List Event) (p : Provider) (a : Air) (r : Frame) (out : List Event),
      Batch key params w.publicValues w.heights w.traces events ∧ UnitCompressLogged log events ∧
      p ≠ .imported ∧ Source key params w.publicValues w.traces events p a r out ∧
      Address.read w.traces (cell r.cur p.slot) = e.address ∧
      total params r p.numParams = np ∧ total params r p.numIndices = ni ∧
      total params r p.recPrefix = np + motives + minors ∧ total params r p.isK = isK := by
  obtain ⟨w, events, route, a, r, out, bus, occurrence, core, batch, compress, _, provider, rfl⟩ := produced
  obtain ⟨route', j, a', r', out', place, member, twin, same⟩ :=
    placed_provider batch checks.core (.of_replay layout_checked replay) compress good provider
  rw [same] at header ⊢
  obtain ⟨p, here, rfl⟩ := provider_of_tag batch checks replay compress good functional member twin (header.tag good)
  have airId : a'.id = p.air := twin.airId.trans p.route_columns.1
  have site := List.all_eq_true.mp (List.all_eq_true.mp checks.sites a' member) p p.mem_all
  simp only [airId, bne_self_eq_false, Bool.false_or] at site
  have fits := Bool.and_eq_true_iff.mp site
  have source : Source key params w.publicValues w.traces events p a' r' out' :=
    ⟨⟨j, p.route_columns.1 ▸ place⟩, airId, twin.accepted, twin.included,
      List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp fits.1).2,
      columns_of_live (holds fits.2 (row_total twin.accepted).1) (p.route_columns.2.1 ▸ twin.live)⟩
  have mine := header_of_source batch compress blocks checks.headers checks.arrays checks.grouped here source
  obtain ⟨h1, h2, h3, h4, h5⟩ := RecHeader.unique good mine header
  have address : Address.read w.traces (cell r'.cur p.slot) = (p.route.entry params r').address := by
    have grouped : p.route.air ∈ [212, 213, 214, 242] := by cases p <;> first | exact absurd rfl here | decide
    have := GroupedExport.address_of_grouped batch checks.grouped member twin
      (GroupedExport.columns_of_grouped twin.listed grouped)
    rwa [p.route_columns.2.2] at this
  exact ⟨w, events, p, a', r', out', batch, compress, here, source, address, h1, h2,
    by rw [source.columns.recPrefix, h1, h3, h4], h5⟩

end VLean.K.Family.RecData
