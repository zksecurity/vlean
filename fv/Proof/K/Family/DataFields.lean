import Proof.K.Family.DataFields.Import

/-! The fields in an IndData or CtorData message are the fields in the INFO
header of the interface that the address of the member opens to. This holds
for the providers of the batch and for the imported ones, and it uses no
declaration history. The address opens to one interface, so the fields of a
member are the same in every batch over one log. -/

set_option autoImplicit false
namespace VLean.K.Family.DataFields
open Swirl J0 Expressions ExportCore
open Slot.FamilyIds (Exposes)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The address opens to an interface root, where the interface of the member
has the header of a data message on `bus` with these values. -/
def Describes (log : Log) (address : Digest) (bus : Nat) (values : List F) : Prop :=
  ∃ info, Exposes log address info ∧ ∃ universes, Opens log info (header bus universes values)

/-- One address has one header. -/
theorem Describes.eq {log : Log} (good : ¬Bad log) {address : Digest} {bus bus' : Nat}
    {values values' : List F} (h : Describes log address bus values)
    (h' : Describes log address bus' values') :
    ∃ universes, header bus universes values = header bus' universes values' := by
  obtain ⟨_, exposed, u, opened⟩ := h
  obtain ⟨_, exposed', u', opened'⟩ := h'
  cases exposed.eq good exposed'
  have eq := opened.eq good opened'
  obtain rfl : u = u' := (List.cons.inj (List.cons.inj eq).2).1
  exact ⟨u, eq⟩

variable {key : OracleCircuit} {params : Array F} {log : Log}

section Rows
variable {a : Air} {r : Frame} {out : List Event} {s : Source}
  (b : History.Batch key params log) (layout : History.Layout key)
  (setup : History.Setup params log) (checks : Slot.FamilyIds.Checks key)
include layout setup checks

/-- Every selected row that declares an inductive type or constructor in the
batch has the values of its data message in the header of its member. The
statement does not mention the multiplicity of the message, which can be
zero. -/
theorem local_describes (listed : s ∈ locals) (mem : a ∈ key.circuit.airs) (airId : a.id = s.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ b.events)
    (live : cell r.cur s.gate = 1) :
    Describes log (Address.read b.w.traces (cell r.cur s.slot)) s.bus
      (s.values.map (total params r)) := by
  obtain ⟨_, replay⟩ := setup.replay
  obtain ⟨route, among, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp local_routes s listed)
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨_, bus⟩, grouped⟩, planned⟩ := fits
  obtain ⟨q, planned, fits⟩ := (Option.any_eq_true _ _).mp planned
  simp only [Source.planned, Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨air, gate⟩, slot⟩, tag⟩, fields⟩ := fits
  have here : a.id = route.air := airId.trans air.symm
  have on : cell r.cur route.gateCol = 1 := by rwa [gate]
  -- The row reads the address of its slot, and it hashes this address.
  have interfaces := layout.groupedExports
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at interfaces
  have check := List.all_eq_true.mp (List.all_eq_true.mp interfaces.1.1.1.1.1 a mem) route
    (List.mem_filter.mpr ⟨among, by rw [here]; exact beq_self_eq_true _⟩)
  simp only [planned, GroupedExport.Plan.check, Bool.and_eq_true, List.any_eq_true] at check
  obtain ⟨_, it, reg, ties, _⟩ := check
  have address : Address.read b.w.traces (cell r.cur s.slot) = (route.entry params r).address :=
    Slot.address_of_slot (bus := 26) b.evaluated replay
      (List.mem_filter.mpr ⟨among, by rw [bus]; rfl⟩) accepted included on (by rw [slot]) ⟨it, reg, ties⟩
  -- The export of this route closes its interface on the row.
  have table := List.all_eq_true.mp planned_places route (List.mem_filter.mpr ⟨among, grouped⟩)
  have other : (GroupedExport.interfaceTag route == 70) = false := by
    rw [GroupedExport.interfaceTag, planned]
    show (q.tag == 70) = false
    rw [tag, tagOf]
    split <;> decide
  rw [other, Bool.false_or, planned, Option.any_some] at table
  simp only [Bool.and_eq_true, List.any_eq_true] at table
  obtain ⟨_, p, place, fits⟩ := table
  obtain ⟨info, exposed, opened⟩ := route_header b.evaluated checks.inventory layout.judgments.get
    checks.sealed layout.privacy replay b.logged place fits mem here accepted included on
  rw [tag, header_total fields] at opened
  rw [address]
  exact ⟨info, exposed, _, opened⟩

/-- The same for all providers, with the import rows. -/
theorem source_describes (checked : checkInventory key = true) (listed : s ∈ sources)
    (mem : a ∈ key.circuit.airs) (airId : a.id = s.air) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ b.events) (live : cell r.cur s.gate = 1) :
    Describes log (Address.read b.w.traces (cell r.cur s.slot)) s.bus
      (s.values.map (total params r)) := by
  rcases List.mem_append.mp listed with listed | listed
  · obtain ⟨info, exposed, opened⟩ := import_header b layout setup checks checked listed mem airId
      accepted included live
    exact ⟨info, exposed, _, opened⟩
  · exact local_describes b layout setup checks listed mem airId accepted included live

/-- A unit request on one of the two data buses has the values of the
interface at the address of its slot. -/
theorem describes_of_message (checked : checkInventory key = true) {bus : Nat}
    (data : bus = 84 ∨ bus = 85) {message : List F} (sent : ((bus, message), (1 : F)) ∈ b.events) :
    ∃ id values rank, message = id :: (values ++ [rank]) ∧
      Describes log (Address.read b.w.traces id) bus values := by
  have decoded := (Generated.decodeCheckedKernel_iff.mp b.evaluated.decoded).1
  obtain ⟨_, balance, ext⟩ := b.evaluated.balance
  obtain ⟨n, provider, nz, no⟩ := Stores.match_local balance
    (Generated.event_bound decoded b.evaluated.evaluation) ext (by omega) sent
  obtain ⟨_, a, trace, pv, j, out, it, airAt, traceAt, pvAt, hj, accepted, registered, eq⟩ :=
    Stores.event_origin b.evaluated.evaluation provider
  obtain ⟨out', accepted', included⟩ :=
    Range.evaluated_row b.evaluated.evaluation airAt traceAt pvAt hj
  cases Option.some.inj (accepted'.symm.trans accepted)
  have mem := List.mem_of_getElem? airAt
  have zeros := (row_total accepted).1
  have same : it.bus = bus := congrArg (fun e : Event => e.1.1) eq
  have count : total params (frameAt trace pv j) it.count = n := congrArg Prod.snd eq
  have check := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 a mem) it registered
  have onBus : DataRank.dataBus it.bus = true := by
    rcases data with rfl | rfl <;> simp [DataRank.dataBus, same]
  simp only [onBus, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at check
  rcases check with bit | ⟨s, listed, ⟨air, rfl⟩, off⟩
  · have bit := Range.requestCountBit_sound bit zeros
    rw [count] at bit
    exact (bit.elim nz no).elim
  have live := DataRank.inactive_sound off zeros (fun zero => nz (by
    rw [← count]
    simp only [Source.interaction, total, zero]
    rfl))
  have text : s.message.map (total params (frameAt trace pv j)) = message :=
    congrArg (fun e : Event => e.1.2) eq
  have found := source_describes b layout setup checks checked listed mem air accepted included live
  rw [show s.bus = bus from same] at found
  refine ⟨_, _, total params (frameAt trace pv j) s.rank, ?_, found⟩
  rw [← text, Source.message, List.map_cons, List.map_append, List.map_cons, List.map_nil]
  rfl

/-- An IndData request has the parameter, index and constructor counts and the
recursion flag that the address of its slot commits to. -/
theorem indData_fields (checked : checkInventory key = true) {i np ni nc flag rank : F}
    (sent : ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ b.events) :
    ∃ info, Exposes log (Address.read b.w.traces i) info ∧
      ∃ u rest, Absorb log zero ([68, u, np, ni, nc, flag, 0, 0] :: rest) info := by
  obtain ⟨_, _, _, eq, info, exposed, u, rest, opened⟩ :=
    describes_of_message b layout setup checks checked (.inl rfl) sent
  obtain ⟨rfl, split⟩ := List.cons.inj eq
  obtain ⟨rfl, _⟩ := List.append_inj' (s₁ := [np, ni, nc, flag]) (t₁ := [rank]) split rfl
  exact ⟨info, exposed, u, rest, opened⟩

/-- A CtorData request has the parameter and field counts that the address of
its slot commits to. -/
theorem ctorData_fields (checked : checkInventory key = true) {i np nf rank : F}
    (sent : ((85, [i, np, nf, rank]), (1 : F)) ∈ b.events) :
    ∃ info, Exposes log (Address.read b.w.traces i) info ∧
      ∃ u rest, Absorb log zero ([69, u, np, nf, 0, 0, 0, 0] :: rest) info := by
  obtain ⟨_, _, _, eq, info, exposed, u, rest, opened⟩ :=
    describes_of_message b layout setup checks checked (.inr rfl) sent
  obtain ⟨rfl, split⟩ := List.cons.inj eq
  obtain ⟨rfl, _⟩ := List.append_inj' (s₁ := [np, nf]) (t₁ := [rank]) split rfl
  exact ⟨info, exposed, u, rest, opened⟩

end Rows

end VLean.K.Family.DataFields

namespace VLean.K.History.Batch
open Swirl J0 Expressions Family

variable {key key' : OracleCircuit} {params params' : Array F} {log : Log}

/-- Two IndData requests for slots with one address have the same fields, also
if they are in two batches. -/
theorem indData_agree (b : Batch key params log) (b' : Batch key' params' log)
    (layout : Layout key) (layout' : Layout key') (setup : Setup params log) (setup' : Setup params' log)
    (checks : Slot.FamilyIds.Checks key) (checks' : Slot.FamilyIds.Checks key')
    (checked : DataFields.checkInventory key = true) (checked' : DataFields.checkInventory key' = true)
    {i np ni nc flag rank i' np' ni' nc' flag' rank' : F}
    (sent : ((84, [i, np, ni, nc, flag, rank]), (1 : F)) ∈ b.events)
    (sent' : ((84, [i', np', ni', nc', flag', rank']), (1 : F)) ∈ b'.events)
    (same : Address.read b.w.traces i = Address.read b'.w.traces i') :
    np = np' ∧ ni = ni' ∧ nc = nc' ∧ flag = flag' := by
  obtain ⟨_, exposed, _, _, opened⟩ := DataFields.indData_fields b layout setup checks checked sent
  obtain ⟨_, exposed', _, _, opened'⟩ :=
    DataFields.indData_fields b' layout' setup' checks' checked' sent'
  rw [same] at exposed
  cases exposed.eq setup.good exposed'
  have eq := (blocks_of_absorb setup.good opened).symm.trans (blocks_of_absorb setup.good opened')
  simp only [List.cons.injEq, true_and, and_true] at eq
  exact eq.1.2

/-- The same for two CtorData requests. -/
theorem ctorData_agree (b : Batch key params log) (b' : Batch key' params' log)
    (layout : Layout key) (layout' : Layout key') (setup : Setup params log) (setup' : Setup params' log)
    (checks : Slot.FamilyIds.Checks key) (checks' : Slot.FamilyIds.Checks key')
    (checked : DataFields.checkInventory key = true) (checked' : DataFields.checkInventory key' = true)
    {i np nf rank i' np' nf' rank' : F}
    (sent : ((85, [i, np, nf, rank]), (1 : F)) ∈ b.events)
    (sent' : ((85, [i', np', nf', rank']), (1 : F)) ∈ b'.events)
    (same : Address.read b.w.traces i = Address.read b'.w.traces i') : np = np' ∧ nf = nf' := by
  obtain ⟨_, exposed, _, _, opened⟩ := DataFields.ctorData_fields b layout setup checks checked sent
  obtain ⟨_, exposed', _, _, opened'⟩ :=
    DataFields.ctorData_fields b' layout' setup' checks' checked' sent'
  rw [same] at exposed
  cases exposed.eq setup.good exposed'
  have eq := (blocks_of_absorb setup.good opened).symm.trans (blocks_of_absorb setup.good opened')
  simp only [List.cons.injEq, true_and, and_true] at eq
  exact eq.1.2

end VLean.K.History.Batch

#print axioms VLean.K.Family.DataFields.local_describes
#print axioms VLean.K.Family.DataFields.source_describes
#print axioms VLean.K.Family.DataFields.indData_fields
#print axioms VLean.K.Family.DataFields.ctorData_fields
#print axioms VLean.K.History.Batch.indData_agree
#print axioms VLean.K.History.Batch.ctorData_agree
