import Proof.K.AxiomSets.Source.Rows
import Proof.K.AxiomSets.FamilySupport
import Proof.K.Slot.ImportArity
import Proof.K.Judgment.Fact
import Proof.K.History.Installation

/-! The axiom set of an entry and the axiom set of its Slot record. In the
batch that declares or imports the entry they have the same digest, so the
slot is available within a bound exactly when the committed set of one source
of its address opens inside that bound.

The digest of the AXSET store may be opaque. Nothing here opens it: an opening
in the hash log comes from the consumer or from the caller. Two slots may
have the same address with different sets, because the address of a theorem
omits its proof. Hence `Within` gives one source at the address, and says
nothing about the sets of the others. -/

set_option autoImplicit false
namespace VLean.K.AxiomSets.Source
open Swirl Expressions ExportCore Slot
open Expression (SlotBelow)
open K.History (Assignment)
open VLean.K.AxiomSets.Union (OpensBelow)

/-- The committed set opens to a sorted list of addresses from the bound. -/
def Under (log : J0.Log) (bound : List J0.Digest) (digest : J0.Digest) : Prop :=
  ∃ addresses, Opens log addresses digest ∧ addresses.Pairwise (· < ·) ∧ addresses ⊆ bound

section Rows
variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {log : J0.Log} {arena : Nat → Vector F 8} {bound : List J0.Digest}
  {a : Air} {r : Frame} {route : Route} {bus : Nat} {rest : List F}
  {id kind u ty v hv ax rank len flag : F} {tail : List F} {digest : J0.Digest}

theorem below_iff (batch : Batch key params pvs heights traces events) (sets : AxiomSets.Checks key)
    (read : Reads events ax len flag digest) :
    OpensBelow events log ax bound ↔ Under log bound digest := by
  constructor
  · rintro ⟨_, _, _, addresses, other, opening, sorted, inside⟩
    have same := (reads_agree batch sets.inventory sets.order other read).2.2
    exact ⟨addresses, same ▸ opening, sorted, inside⟩
  · rintro ⟨addresses, opening, sorted, inside⟩
    exact ⟨_, _, _, addresses, read, opening, sorted, inside⟩

theorem source_requests (inv : checkInventory key = true)
    (source : SourceRow key params events bus id rest route a r out) :
    ∃ kind universes ty value hasValue ax rank tail,
      Requests events params route a r kind universes ty value hasValue ax rank tail :=
  requests_of_row inv source.member (declaration_of_source source.listed) source.airId
    source.accepted source.included source.live

/-- The set of any unit Slot record of `id` is read with the digest that the
source of `id` hashes into its CORE. This covers both buses. -/
theorem reads_of_source (batch : Batch key params pvs heights traces events)
    (inv : checkInventory key = true)
    (source : SourceRow key params events bus id rest route a r out)
    (sent : ((7, id :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events) :
    ∃ len flag, Reads events ax len flag (route.entry params r).axiomSet := by
  obtain ⟨_, _, _, _, _, _, _, _, requests⟩ := source_requests inv source
  have own := requests.slot
  rw [source.slot] at own
  obtain ⟨_, balance, ext⟩ := batch.balance
  have same := Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) sent own
  simp only [List.cons.injEq] at same
  rw [same.2.2.2.2.2.1]
  exact requests.reads

/-- Conversely, every read of the record's set has that digest. -/
theorem read_eq (batch : Batch key params pvs heights traces events)
    (sets : AxiomSets.Checks key) (inv : checkInventory key = true)
    (source : SourceRow key params events bus id rest route a r out)
    (sent : ((7, id :: kind :: u :: ty :: v :: hv :: ax :: rank :: tail), (1 : F)) ∈ events)
    (read : Reads events ax len flag digest) : digest = (route.entry params r).axiomSet := by
  obtain ⟨_, _, own⟩ := reads_of_source batch inv source sent
  exact (reads_agree batch sets.inventory sets.order read own).2.2

/-- An enabled local declaration row sends its Slot record and reads the set
in it with the digest of its entry. Whether anything requests or exports the
declaration plays no role. -/
theorem requests_of_active (inv : checkInventory key = true) (member : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events) (air : route.air ∈ localAirs) :
    ∃ kind universes ty value hasValue ax rank tail,
      Requests events params route a r kind universes ty value hasValue ax rank tail :=
  requests_of_row inv member (declaration_of_source (local_listed active.listed air)) active.airId
    active.accepted active.included active.live

/-- The slot of an enabled declaration row is below the bound once the set of
its entry is, for a decoder that numbers slots by their addresses. -/
theorem slotBelow_of_requests {d : Decoders} {slot : J0.Digest → Nat}
    (reading : d.slot = slot ∘ Address.read traces)
    (batch : Batch key params pvs heights traces events) (replay : SetupReplay arena params log)
    (listed : route ∈ sources bus) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur route.gateCol = 1)
    (requests : Requests events params route a r kind u ty v hv ax rank tail)
    (under : Under log bound (route.entry params r).axiomSet) :
    SlotBelow d events log bound (slot (route.entry params r).address) := by
  obtain ⟨_, _, read⟩ := requests.reads
  obtain ⟨addresses, opening, sorted, inside⟩ := under
  refine ⟨_, _, _, ⟨_, _, _, _, _, _, requests.slot⟩, ?_,
    ⟨_, _, _, addresses, read, opening, sorted, inside⟩⟩
  rw [reading, Function.comp_apply,
    address_of_slot batch replay listed accepted included live rfl requests.tied]

end Rows

section History
variable {key : OracleCircuit} {params : Array F} {log : J0.Log}
  (b : K.History.Batch key params log) (ids : Assignment) {bound : List J0.Digest}
  {a : Air} {r : Frame} {out : List Event} {route : Route} {bus : Nat} {rest : List F} {id : F}

/-- The entry of an enabled local declaration row, exported or not. If its
committed set opens inside the bound, its slot is within the bound. -/
theorem within_of_active (setup : History.Setup params log) (inv : checkInventory key = true)
    (member : a ∈ key.circuit.airs) (active : ActiveRow route a params r out b.events)
    (air : route.air ∈ localAirs) (under : Under log bound (route.entry params r).axiomSet) :
    Within b ids bound (ids.slot (route.entry params r).address) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, _, _, _, _, _, _, _, requests⟩ := requests_of_active inv member active air
  exact slotBelow_of_requests rfl b.evaluated replay (local_listed active.listed air)
    active.accepted active.included active.live requests under

/-- The same for the source of any declaration request, including imports. -/
theorem within_of_source (setup : History.Setup params log) (inv : checkInventory key = true)
    (source : SourceRow key params b.events bus id rest route a r out)
    (under : Under log bound (route.entry params r).axiomSet) :
    Within b ids bound (ids.slot (route.entry params r).address) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨_, _, _, _, _, _, _, _, requests⟩ := source_requests inv source
  exact slotBelow_of_requests rfl b.evaluated replay source.listed
    source.accepted source.included source.live requests under

/-- The source of a slot: an import, or the local row with its rank. -/
def Declares (id : F) (route : Route) (a : Air) (r : Frame) (out : List Event) : Prop :=
  SourceRow key params b.events 27 id [] route a r out ∨
    ∃ rank, rank ≠ 0 ∧ SourceRow key params b.events 26 id [rank] route a r out

/-- A slot is within the bound exactly when some declaration row of the
batch, local or imported, has its address and a committed set that opens
inside the bound. -/
theorem within_iff (layout : History.Layout key) (setup : History.Setup params log)
    (sets : AxiomSets.Checks key) (inv : checkInventory key = true) {i : Nat} :
    Within b ids bound i ↔ ∃ id route a r out, Declares b id route a r out ∧
      ids.slot (route.entry params r).address = i ∧
      Under log bound (route.entry params r).axiomSet := by
  constructor
  · rintro ⟨id, kind, ax, ⟨_, _, _, _, _, _, sent⟩, index, below⟩
    obtain ⟨_, replay⟩ := setup.replay
    have declarations := layout.judgments.declarations
    have found {bus : Nat} {rest : List F} {route : Route} {a : Air} {r : Frame} {out : List Event}
        (source : SourceRow key params b.events bus id rest route a r out) :
        ids.slot (route.entry params r).address = i ∧
          Under log bound (route.entry params r).axiomSet := by
      obtain ⟨_, _, read⟩ := reads_of_source b.evaluated inv source sent
      refine ⟨?_, (below_iff b.evaluated sets read).mp below⟩
      rw [← source.address b.evaluated replay]
      exact index
    rcases (owner_of_request b.evaluated declarations.owner sent).origin with
      ⟨_, request⟩ | ⟨positive, request⟩
    · obtain ⟨route, a, r, out, source⟩ :=
        source_of_request b.evaluated declarations.sources (.inr rfl) request
      exact ⟨id, route, a, r, out, .inl source, found source⟩
    · obtain ⟨route, a, r, out, source⟩ :=
        source_of_request b.evaluated declarations.sources (.inl rfl) request
      exact ⟨id, route, a, r, out, .inr ⟨_, positive, source⟩, found source⟩
  · rintro ⟨_, _, _, _, _, source | ⟨_, _, source⟩, rfl, under⟩ <;>
      exact within_of_source b ids setup inv source under

/-- A row that exports `e` as a declaration in a balanced evaluation whose
compressions are in the same log. In that evaluation the slot of the entry is
below every bound under which the committed set opens. The order of the
evaluations is a matter for the schedule and is not recorded here. -/
structure Exported (key : OracleCircuit) (params : Array F) (log : J0.Log) (e : Entry)
    (w : EndToEnd.Witness) (events : List Event) (route : Route) (a : Air) (r : Frame)
    (out : List Event) : Prop where
  batch : Expressions.Batch key params w.publicValues w.heights w.traces events
  logged : UnitCompressLogged log events
  member : a ∈ key.circuit.airs
  active : ActiveRow route a params r out events
  exported : ∃ m : F, m ≠ 0 ∧ m ≠ 1 ∧ ∃ occurrence core,
    emit params r route.provider = ((45, occurrence :: core), m)
  declaration : route.air ∈ localAirs
  entry : e = route.entry params r
  within : ∀ (ids : Assignment) (bound : List J0.Digest), Under log bound e.axiomSet →
    SlotBelow (Judgment.decoder key params events ids.slot w.traces) events log bound
      (ids.slot e.address)

private theorem fact_or_local (listed : route ∈ routes) :
    route.air ∈ [37,39,41,43,45] ∨ route.air ∈ localAirs ∧ route.bus = 45 := by
  have inv : routes.all (fun t => decide (t.air ∈ [37,39,41,43,45] ∨
    t.air ∈ localAirs ∧ t.bus = 45)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp inv route listed)

/-- A judgment export cannot supply a declaration type. -/
theorem local_of_type {u : F} {t : J0.Digest} (setup : History.Setup params log)
    (listed : route ∈ routes) (opening : TypeOpening log (route.entry params r).info u t) :
    route.air ∈ localAirs ∧ route.bus = 45 := by
  obtain ⟨_, replay⟩ := setup.replay
  rcases fact_or_local listed with fact | localRow
  · refine (Judgment.fact_has_no_type setup.good ?_ opening).elim
    have info : (route.entry params r).info = paramDigest params 304 := by
      have listed : route ∈ routes.filter (fun t => decide (t.air ∈ [37,39,41,43,45])) :=
        List.mem_filter.mpr ⟨listed, decide_eq_true fact⟩
      change route ∈ [_,_,_,_,_] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl <;> exact read_params params r 304
    rw [info]
    exact (Judgment.Setup.of_replay replay).info
  · exact localRow

/-- An imported declaration is exported by a declaration row of an evaluation
in the same log, with the same address and the same axiom set. The interface that
the import opens has a type, so the entry is not one of a judgment. -/
theorem exported_of_import (layout : History.Layout key) (setup : History.Setup params log)
    (packages : History.Batch.PackageChecks key) (inv : checkInventory key = true)
    (source : SourceRow key params b.events 27 id [] route a r out) :
    ∃ w events route' a' r' out',
      Exported key params log (route.entry params r) w events route' a' r' out' := by
  obtain ⟨_, replay⟩ := setup.replay
  have declarations := layout.judgments.declarations
  obtain ⟨_, _, _, _, _, _, _, _, requests⟩ := source_requests inv source
  have own := requests.slot
  rw [source.slot] at own
  have opening := source.import_opening b.evaluated layout.importKinds packages.nested.arities
    declarations.interfaces declarations.quotients replay b.logged
    (Slot.RecChain.recChain b.evaluated declarations.chains b.logged) own
  obtain ⟨w, events, route', a', r', out', bus, occurrence, core, batch, logged, member,
    provider, eq⟩ := source.import_valid replay b.logged setup.good b.producers
  rw [eq] at opening
  obtain ⟨air, isExport⟩ := local_of_type setup provider.listed opening
  obtain ⟨m, nonzero, notOne, sent⟩ := provider.received
  have isBus : route'.bus = bus := congrArg (fun e : Event => e.1.1) sent
  refine ⟨w, events, route', a', r', out', batch, logged, member, provider.active,
    ⟨m, nonzero, notOne, occurrence, core, ?_⟩, air, eq, ?_⟩
  · rw [sent, ← isBus, isExport]
  · intro ids bound under
    rw [eq] at under ⊢
    obtain ⟨_, _, _, _, _, _, _, _, requests⟩ :=
      requests_of_active inv member provider.active air
    exact slotBelow_of_requests rfl batch replay (local_listed provider.listed air)
      provider.accepted provider.included provider.live requests under

/-- Where a slot within the bound comes from. Either a local row of this
batch declares it, or a declaration row of a producing evaluation exports it.
In both cases the committed set of the entry opens inside the bound, and in
the second the slot is below the bound in that evaluation as well. -/
theorem within_origin (layout : History.Layout key) (setup : History.Setup params log)
    (packages : History.Batch.PackageChecks key) (sets : AxiomSets.Checks key)
    (inv : checkInventory key = true) {i : Nat} (within : Within b ids bound i) :
    ∃ e : Entry, ids.slot e.address = i ∧ Under log bound e.axiomSet ∧
      ((∃ route a r out, a ∈ key.circuit.airs ∧ ActiveRow route a params r out b.events ∧
          route.air ∈ localAirs ∧ e = route.entry params r) ∨
       (∃ w events route a r out, Exported key params log e w events route a r out ∧
          SlotBelow (Judgment.decoder key params events ids.slot w.traces) events log bound i)) := by
  obtain ⟨_, route, a, r, out, source | ⟨_, _, source⟩, index, under⟩ :=
    (within_iff b ids layout setup sets inv).mp within
  · obtain ⟨w, events, route', a', r', out', exported⟩ :=
      exported_of_import b layout setup packages inv source
    exact ⟨_, index, under, .inr ⟨w, events, route', a', r', out', exported,
      index ▸ exported.within ids bound under⟩⟩
  · exact ⟨_, index, under, .inl ⟨route, a, r, out, source.member, source.active,
      local_air source.listed, rfl⟩⟩

end History

section Statement
open EndToEnd
open J0.Encoding (logOf unpack)
attribute [local irreducible] VLean.K.setupParams

/-- The selected axiom set is sorted and its addresses are permitted by
the consumer. No identification of the exporting row is needed here. -/
theorem statement_bound {claim : Claim} {e : Entry} {p : Equiv.Perm Block} {seen : Finset Block}
    (statement : StatementOpening p seen claim e) :
    ∃ bound : List J0.Digest, bound.length ≤ 3 ∧
      (∀ addr ∈ bound, Permitted (logOf p seen) claim addr) ∧
      Opens (logOf p seen) bound e.axiomSet ∧ bound.Pairwise (· < ·) := by
  obtain ⟨_, _, _, _, _, _, allowed, bound, _, _, _, len, mem, sorted, hash, perms⟩ := statement
  have opening : Opens (logOf p seen) (bound.map unpack)
      e.axiomSet := by
    simpa only [Opens, List.length_map] using hash
  refine ⟨bound.map unpack, by simpa using len, ?_, opening, List.pairwise_map.mpr sorted⟩
  intro addr inside
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp inside
  obtain ⟨permission, allows, opened⟩ : ∃ q ∈ claim.allowed,
      Encoder.PermissionOpening (logOf p seen) q d := by
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (mem d hd)
    have small := (List.getElem?_eq_some_iff.mp at_).1
    have source : i < claim.allowed.length := by rw [perms.length_eq]; exact small
    refine ⟨claim.allowed[i], List.getElem_mem _, ?_⟩
    have pair := perms.get source small
    simpa only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp at_).2] using pair
  exact ⟨permission, allows, d, opened, rfl⟩

/-- The entry selected by the consumer commits to at most three addresses,
each with a permission of the claim, and its slot is within that bound in the
batch of the exporting row. -/
theorem statement_within {key : OracleCircuit} {claim : Claim} {pub : Public}
    {p : Equiv.Perm Block} {seen : Finset Block}
    (b : K.History.Batch key (pub.setup.params .K) (logOf p seen)) (ids : Assignment)
    {a : Air} {r : Frame} {out : List Event} {route : Route}
    (setup : History.Setup (pub.setup.params .K) (logOf p seen)) (inv : checkInventory key = true)
    (member : a ∈ key.circuit.airs)
    (active : ActiveRow route a (pub.setup.params .K) r out b.events)
    (air : route.air ∈ localAirs)
    (statement : StatementOpening p seen claim (route.entry (pub.setup.params .K) r)) :
    ∃ bound : List J0.Digest, bound.length ≤ 3 ∧
      (∀ addr ∈ bound, Permitted (logOf p seen) claim addr) ∧
      Opens (logOf p seen) bound (route.entry (pub.setup.params .K) r).axiomSet ∧
      Within b ids bound (ids.slot (route.entry (pub.setup.params .K) r).address) := by
  obtain ⟨bound, len, perms, opening, sorted⟩ := statement_bound statement
  exact ⟨bound, len, perms, opening, within_of_active b ids setup inv member active air
    ⟨_, opening, sorted, List.Subset.refl _⟩⟩

end Statement

end VLean.K.AxiomSets.Source
