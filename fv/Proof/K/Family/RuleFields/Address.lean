import Proof.J0.AddressHeader
import Proof.K.Family.RuleFields.Chain

/-! The address of a slot that a batch publishes opens to the interface that the
interface row of the slot computes.

The interface row reads the coordinates of its slot, so a row that publishes the
slot at these coordinates answers. That row computes the address from the
coordinates and the interface root of the rank, and it reads this address in the
record of the slot. The interface row provides its interface at the same rank and
coordinates, and the rank has one interface root. -/

set_option autoImplicit false
namespace VLean.K.Family.RuleFields
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need)
open Judgment.Normal (Active)
open Nested.Header (emits_of_mem)
open Nested.Publication (digest digest_total)
open Slot.FamilyIds
open Family.Seal (Row)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {r : Frame} {arena : Nat → Vector F 8}

/-- A row that publishes the slot `id` at the rank `q` with these coordinates. -/
structure Published (key : OracleCircuit) (params : Array F) (events : List Event) (q id : F)
    (at_ : Coords) (p : Place) (a : Air) (r : Frame) (out : List Event) : Prop where
  listed : p ∈ places
  member : a ∈ key.circuit.airs
  airId : a.id = p.air
  accepted : row a params r = some out
  included : ∀ e ∈ out, e ∈ events
  active : Active params events p.rule r
  rank : cell r.cur p.rank = q
  slot : cell r.cur p.slot = id
  coordinates : p.at params r = at_

/-- A request for coordinates is answered by a row that publishes the slot there. -/
theorem published_of_request (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) {q id role i j : F}
    (sent : ((132, [q, id, role, i, j]), (1 : F)) ∈ events) :
    ∃ p a r out, Published key params events q id (role, i, j) p a r out := by
  simp only [Slot.FamilyIds.checkInventory, checkCoordinates, Bool.and_eq_true] at checked
  obtain ⟨_, registers, contents⟩ := checked
  obtain ⟨_, balance, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨n, mem, notZero, notOne⟩ := Stores.match_local balance
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) sent
  obtain ⟨s, emits⟩ := emits_of_mem batch.evaluation mem
  obtain ⟨a, r, it, at_, id', member, itAt, eq⟩ := emits.origin batch
  have route := List.all_eq_true.mp (List.all_eq_true.mp registers a member) it
    (List.fst_mem_of_mem_zipIdx itAt)
  have busEq : it.bus = 132 := congrArg (fun e : Event => e.1.1) eq
  have count : total params r it.count = n := congrArg Prod.snd eq
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  have zeros := (row_total accepted).1
  simp only [busEq, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at route
  rcases route with bit | ⟨p, listed, ⟨air, rfl⟩, gate⟩
  · have bit := Range.requestCountBit_sound bit zeros
    rw [count] at bit
    exact (bit.elim notZero notOne).elim
  have content := List.all_eq_true.mp contents p listed
  rw [id'.symm.trans air] at at_
  rw [at_.1, Option.any_some] at content
  have live := gated_sound gate (selector_bit content zeros) zeros (by
    intro z
    apply notZero
    rw [← count]
    simp only [total] at z ⊢
    rw [z]
    rfl)
  have message := congrArg (fun e : Event => e.1.2) eq
  simp only [emit, Place.coordinates, List.map_cons, List.map_nil, total, List.cons.injEq, and_true] at message
  obtain ⟨rank, slot, role, index, ordinal⟩ := message
  exact ⟨p, a, r, out, listed, member, air, accepted, included,
    (row_of_contains batch at_ content live).active, rank, slot, Prod.ext role (Prod.ext index ordinal)⟩

/-- The interface that a member row provides is in the interface root of its
rank, at the coordinates of the member. -/
theorem interface_in_root {x : Kind} (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) (h : Active params events x.rule r) :
    ∃ j s, Row key params pvs traces events root j s ∧ cell s.cur 1 = cell r.cur 1 ∧
      ∃ last items, Fold log (cell s.cur 2) (cell s.cur 2) last (rowDigest s 18) items ∧
        ∃ y ∈ items, y.coords = (x.role, cell r.cur 26, cell r.cur 27) ∧ y.info = rowDigest r x.output := by
  have give := given h rfl (bus := 137) (message := x.give) (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨p, listed, flow, s, uses⟩ :=
    consumer_of_provided batch (bus_checked checked (bus := 137) (ports := items) (by simp [buses]))
      (by decide) (by decide) give
  rw [items, List.mem_cons] at listed
  rcases listed with rfl | listed
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact nomatch flow
  obtain ⟨_, row⟩ := uses.row
  have g : Active params events step s := row.active
  have text := uses.message
  simp only [take, Kind.give, List.map_cons, total, digest_total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨rank, role, index, ordinal, info⟩ := text
  have request := g.request (bus := 138) (message := stepTake) (by decide)
  rw [(step_message s params).1] at request
  obtain ⟨prior, fold⟩ := fold_of_request batch checked get compress request
  have next := given g rfl (bus := 138) (message := stepGive) (by decide)
  rw [(step_message s params).2] at next
  obtain ⟨j, t, root, eq, last, more, whole⟩ :=
    reach batch checked get compress next (fold.step batch checked get compress g)
  exact ⟨j, t, root, eq.trans rank, last, _, whole, stepItem s, by simp,
    Prod.ext role (Prod.ext index ordinal), info⟩

/-- The slot of a published member has the address that the row computes. -/
theorem Published.address {q id : F} {at_ : Coords} {p : Place} {a : Air} {out : List Event}
    (h : Published key params events q id at_ p a r out)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true) :
    Address.read traces id = rowDigest r p.address := by
  have ties := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 p h.listed
  rw [← h.airId, air_at batch h.member, Option.any_some] at ties
  obtain ⟨it, mem, ties⟩ := List.any_eq_true.mp ties
  split at ties
  · contradiction
  · rename_i ix fields message
    simp only [Bool.and_eq_true, beq_iff_eq] at ties
    obtain ⟨⟨⟨bus, rfl⟩, count⟩, tied⟩ := ties
    have live : cell r.cur p.gate = 1 := h.active.live
    have on : total params r it.count = 1 := by rw [count]; exact live
    have sent := h.included _ (L.row_emit h.accepted mem)
    simp only [emit, message, bus, List.map_cons, total, h.slot, on] at sent
    rw [Address.read_slot batch sent, ← List.map_drop,
      ← Address.tied_sound (row_total h.accepted).1 on tied, digest_total]

/-- The address of a published member commits to the coordinates and to the
interface root of the rank. -/
theorem Published.opens {q id : F} {at_ : Coords} {p : Place} {a : Air} {out : List Event}
    (h : Published key params events q id at_ p a r out)
    (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (sealed : Family.Seal.checkInventory key = true) (privacy : Privacy.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events) :
    ∃ block interfaces bound, ((139, q :: interfaces), (1 : F)) ∈ events ∧
      Absorb log zero [[58, 0, 0, 0, 0, 0, 0, 0], block, interfaces] bound ∧
      Absorb log zero [address![54, at_.1, at_.2.1, at_.2.2], bound] (Address.read traces id) := by
  have isPublic := place_public h.listed batch sealed privacy h.member h.airId h.accepted h.included h.active
  obtain ⟨request, bound, root, address⟩ :=
    place_address h.listed batch privacy replay compress h.active isPublic
  rw [h.rank] at request
  rw [h.coordinates, ← h.address batch checked] at address
  exact ⟨_, _, bound, request, root, address⟩

/-- The interface root that a publishing row reads is the root of its rank. -/
theorem root_read (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true)
    (header : Nested.Header.checkInventory key = true) {q : F} {interfaces : Digest}
    (request : ((139, q :: interfaces), (1 : F)) ∈ events) {j : Nat} {s : Frame}
    (row : Row key params pvs traces events root j s) (rank : cell s.cur 1 = q) :
    rowDigest s 18 = interfaces := by
  have ports := bus_checked checked (bus := 139) (ports := roots) (by simp [buses])
  obtain ⟨port, among, flow, t, uses⟩ := provider_of_request batch ports (by decide) request
  rw [roots, List.mem_cons] at among
  rcases among with rfl | among
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
    exact (flow rfl).elim
  obtain ⟨j', row'⟩ := uses.row
  have text := uses.message
  simp only [List.map_cons, total, digest_total, List.cons.injEq] at text
  have content : (key.circuit.airs[70]?).any (Nested.Header.contains root) = true := by
    simp only [checkPorts, Bool.and_eq_true] at ports
    have at_ := List.all_eq_true.mp ports.2 _ List.mem_cons_self
    change (key.circuit.airs[70]?).any _ = true at at_
    cases found : key.circuit.airs[70]? with
    | none =>
      rw [found] at at_
      contradiction
    | some a =>
      rw [found, Option.any_some, Port.check, Bool.and_eq_true] at at_
      exact at_.2
  have eq := root_unique batch header row row' (rank.trans text.1.symm) content
  subst eq
  exact text.2

/-- The address of the slot of a member row opens to the interface that the row
provides. -/
theorem kind_exposes {x : Kind} (batch : Batch key params pvs heights traces events) (checked : checkInventory key = true)
    (interfaces : Slot.FamilyIds.checkInventory key = true) (get : Arrays.checkGet key = true)
    (sealed : Family.Seal.checkInventory key = true) (privacy : Privacy.checkInventory key = true)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (h : Active params events x.rule r) :
    Exposes log (Address.read traces (cell r.cur 2)) (rowDigest r x.output) := by
  have asked := h.request (bus := 132) (message := x.coordinates)
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [Kind.coordinates, List.map_cons, List.map_nil, total] at asked
  obtain ⟨p, a, s, out, published⟩ := published_of_request batch interfaces asked
  obtain ⟨block, state, bound, request, root_, address⟩ :=
    published.opens batch checked sealed privacy replay compress
  obtain ⟨j, t, row, rank, last, items, fold, y, mem, coords, info⟩ :=
    interface_in_root batch interfaces get compress h
  rw [root_read batch interfaces (Family.Seal.header_check sealed) request row rank] at fold
  exact ⟨_, block, state, bound, _, last, items, address, root_, fold, y, mem, coords, info⟩

end VLean.K.Family.RuleFields
