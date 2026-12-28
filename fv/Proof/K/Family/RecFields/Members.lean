import Proof.K.Family.RecFields.Inventory
import Proof.K.Family.RecData.Headers
import Proof.K.Slot.FamilyIds.Local

/-! The interface of a recursor in the interface root has the fields that its
declaration row provides.

`Slot.FamilyIds.member_signed` gives the universe count and the name of this
interface, because every interface row of a slot reads the same record. The
other fields are in no record. The interface row of a declaration starts a
chain of rules with a header of these fields, and an interface row for the
same rank and slot takes the last state of the chain. The two rows can only
belong to one member: a declaration row has the address in the record of its
slot, and this address has the coordinates of the member. So the interface at
these coordinates starts with the header. -/

set_option autoImplicit false
namespace VLean.K.Family.RecFields
open Swirl J0 Expressions ExportCore
open LevelNorm (Member)
open Judgment.Normal (Active)
open Nested.Publication (digest_total opened)
open Family.Seal (Row)
open Slot.FamilyIds hiding checkInventory
open RecData (RecHeader)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {arena : Nat → Vector F 8} {j : Nat}

/-- The static checks of the member interfaces for a recursor. -/
structure Members (key : OracleCircuit) : Prop where
  inventory : Slot.FamilyIds.checkInventory key = true
  sealed : Seal.checkInventory key = true
  privacy : Privacy.checkInventory key = true
  get : Arrays.checkGet key = true
  grouped : GroupedExport.checkInventory key = true
  gives : checkGives key = true

/-! ### Declaration rows -/

/-- A row with its AIR and its events. -/
theorem row_origin (batch : Batch key params pvs heights traces events) {m : Member}
    (h : Row key params pvs traces events m j r) :
    ∃ a out, a ∈ key.circuit.airs ∧ key.circuit.airs[m.air]? = some a ∧ a.id = m.air ∧
      row a params r = some out ∧ ∀ e ∈ out, e ∈ events := by
  obtain ⟨a, at_⟩ := h.place
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  exact ⟨a, out, List.mem_of_getElem? at_.1, at_.1, (HeightLimit.covers_at cover at_.1).1, accepted, included⟩

/-- A live row of a grouped route requests the slot record with the address of
the route. A provision with multiplicity zero does not matter. -/
theorem tied_of_active (grouped : GroupedExport.checkInventory key = true) (mem : a ∈ key.circuit.airs)
    {route : Route} (active : ActiveRow route a params r out events)
    (air : route.air ∈ [212, 213, 214, 242]) : ∃ it ∈ a.interactions, Slot.tiesSlot a route it = true := by
  have cols := GroupedExport.columns_of_grouped active.listed air
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at grouped
  obtain ⟨⟨⟨⟨⟨interfaces, direct⟩, _⟩, _⟩, _⟩, _⟩ := grouped
  have here : route ∈ routes.filter fun route => route.air == a.id :=
    List.mem_filter.mpr ⟨active.listed, beq_iff_eq.mpr active.airId.symm⟩
  unfold GroupedExport.columns at cols
  split at cols
  · rename_i p planned
    have at_ := List.all_eq_true.mp (List.all_eq_true.mp interfaces a mem) route here
    simp only [planned, GroupedExport.Plan.check, Bool.and_eq_true] at at_
    obtain ⟨it, reg, both⟩ := List.any_eq_true.mp at_.2
    exact ⟨it, reg, (Bool.and_eq_true_iff.mp both).1⟩
  · obtain ⟨e, ended, _⟩ := Option.map_eq_some_iff.mp cols
    simp only [GroupedExport.Direct.checkInventory, Bool.and_eq_true] at direct
    have at_ := List.all_eq_true.mp (List.all_eq_true.mp direct.2 a mem) route here
    simp only [ended, GroupedExport.Ending.check, Bool.and_eq_true] at at_
    obtain ⟨it, reg, both⟩ := List.any_eq_true.mp at_.1.2
    exact ⟨it, reg, (Bool.and_eq_true_iff.mp both).1⟩

section
variable (batch : Batch key params pvs heights traces events) (checks : Members key)
  (replay : SetupReplay arena params log)
include batch checks replay

/-- The record of the slot has the address of the declaration row. -/
theorem place_read {p : Place} (listed : p ∈ places) (h : Row key params pvs traces events p.rule j r) :
    Address.read traces (cell r.cur p.slot) = rowDigest r p.address := by
  obtain ⟨a, out, mem, _, airId, accepted, included⟩ := row_origin batch h
  obtain ⟨route, known, air, gate, slot, bus, grouped, address⟩ := route_of_place p listed
  have live : cell r.cur route.gateCol = 1 := gate ▸ h.active.live
  have active : ActiveRow route a params r out events :=
    ⟨known, airId.trans air.symm, accepted, included, live⟩
  have source : route ∈ Slot.sources 26 := by
    rw [Slot.sources, ite_eq_right (by decide)]
    exact List.mem_filter.mpr ⟨known, beq_iff_eq.mpr bus⟩
  rw [← address params r, ← slot]
  exact Slot.address_of_slot batch replay source accepted included live rfl
    (tied_of_active checks.grouped mem active grouped)

omit replay in
/-- A declaration row reads the public flag of its slot as zero. -/
theorem place_shown {p : Place} (listed : p ∈ places) (h : Row key params pvs traces events p.rule j r) :
    ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events := by
  obtain ⟨_, _, mem, _, airId, accepted, included⟩ := row_origin batch h
  exact place_public listed batch checks.sealed checks.privacy mem airId accepted included h.active

variable (compress : UnitCompressLogged log events) (good : ¬Bad log)
include compress

include good in
/-- Two declaration rows for one slot have the same coordinates. -/
theorem place_coords {p q : Place} {i : Nat} {s : Frame} (left : p ∈ places) (right : q ∈ places)
    (h : Row key params pvs traces events p.rule j r) (h' : Row key params pvs traces events q.rule i s)
    (same : cell r.cur p.slot = cell s.cur q.slot) : p.at params r = q.at params s := by
  obtain ⟨_, _, _, first⟩ := place_address left batch checks.privacy replay compress h.active
    (place_shown batch checks left h)
  obtain ⟨_, _, _, second⟩ := place_address right batch checks.privacy replay compress h'.active
    (place_shown batch checks right h')
  rw [← place_read batch checks replay left h, same, place_read batch checks replay right h'] at first
  have eq := (blocks_of_absorb good first).symm.trans (blocks_of_absorb good second)
  simp only [List.cons.injEq, and_true, true_and] at eq
  exact Prod.ext eq.1.1 (Prod.ext eq.1.2.1 eq.1.2.2)

/-! ### Interface rows -/

omit replay in
/-- The interface of a member row is in the interface root of its rank. -/
theorem item_of_kind {x : Kind} (h : Active params events x.rule r) :
    ∃ i t, Row key params pvs traces events root i t ∧ cell t.cur 1 = cell r.cur 1 ∧
      ∃ last items, Fold log (cell t.cur 2) (cell t.cur 2) last (rowDigest t 18) items ∧
        ∃ y ∈ items, y.coords = (x.role, cell r.cur 26, cell r.cur 27) ∧ y.info = rowDigest r x.output := by
  have give := given h rfl (bus := 137) (message := x.give) (by
    exact List.mem_append_left _ List.mem_cons_self)
  obtain ⟨p, listed, flow, s, uses⟩ :=
    consumer_of_provided batch (bus_checked checks.inventory (bus := 137) (ports := items) (by simp [buses]))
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
  obtain ⟨rank, role, index, ordinal, digest⟩ := text
  have request := g.request (bus := 138) (message := stepTake) (by decide)
  rw [(step_message s params).1] at request
  obtain ⟨prior, fold⟩ := fold_of_request batch checks.inventory checks.get compress request
  have next := given g rfl (bus := 138) (message := stepGive) (by decide)
  rw [(step_message s params).2] at next
  obtain ⟨i, t, root, eq, last, more, whole⟩ :=
    reach batch checks.inventory checks.get compress next (fold.step batch checks.inventory checks.get compress g)
  exact ⟨i, t, root, eq.trans rank, last, _, whole, stepItem s, by simp,
    Prod.ext role (Prod.ext index ordinal), digest⟩

omit replay compress in
/-- An interface row provides at a register that the check lists. -/
private theorem give_of_row {m : Member} {message : List Swirl.Expr} (listed : (m, message) ∈ gives)
    (gate : m.selector = 0) (h : Row key params pvs traces events m j r) :
    ((135, message.map (total params r)), (-1 : F)) ∈ events := by
  obtain ⟨a, out, _, at_, _, accepted, included⟩ := row_origin batch h
  have content := List.all_eq_true.mp checks.gives _ listed
  simp only [at_, Option.any_some, List.contains_iff_mem] at content
  have live : cell r.cur 0 = 1 := gate ▸ h.active.live
  simpa only [emit, give, total, live] using included _ (L.row_emit accepted content)

omit replay in
/-- A provided state of a chain of rules ends in an interface row for the same
rank and slot, and that row absorbs the state first. -/
theorem rules_reach {q id n : F} {state : Digest} {blocks : List Digest}
    (sent : ((135, [q, id, n] ++ state), (-1 : F)) ∈ events) (chain : Absorb log zero blocks state) :
    ∃ i s, Row key params pvs traces events recursor.rule i s ∧ cell s.cur 1 = q ∧ cell s.cur 2 = id ∧
      ∃ rules, Absorb log zero (blocks ++ rules) (rowDigest s 66) := by
  generalize size : 2013265921 - n.val = m
  induction m using Nat.strong_induction_on generalizing n state blocks with
  | ind m ih =>
  obtain ⟨p, listed, flow, s, uses⟩ :=
    consumer_of_provided batch (bus_checked checks.inventory (bus := 135) (ports := folded) (by simp [buses]))
      (by decide) (by decide) sent
  obtain ⟨i, row⟩ := uses.row
  have text := uses.message
  simp only [folded, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact absurd flow (by decide)
  · simp only [take, rulesTake, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rank, slot, _, rfl⟩ := text
    exact ⟨i, s, row, rank, slot, [], by rwa [List.append_nil]⟩
  · have row : Row key params pvs traces events rules i s := row
    simp only [take, ruleTake, List.map_cons, total, digest_total,
      List.cons_append, List.nil_append, List.cons.injEq] at text
    obtain ⟨rfl, rfl, rfl, rfl⟩ := text
    have bound : (cell s.cur 3).val < 2 ^ 28 :=
      row.active.bound (s := Nested.Header.splitAt 0 (c 3) 7) (by decide) row.active.live
    have next := give_of_row batch checks (message := ruleGive) (by simp [gives]) rfl row
    simp only [ruleGive, List.map_append, List.map_cons, List.map_nil, total, digest_total] at next
    obtain ⟨i', s', last, rank, slot, rest, whole⟩ :=
      ih _ (by rw [← size, valAddOne bound]; omega) next (Literals.absorb_snoc chain
        (absorbed row.active (left := 94) (right := 86) (next := 102) compress (by decide))) rfl
    exact ⟨i', s', last, rank, slot, _, by rwa [List.append_assoc] at whole⟩
  · exact absurd flow (by decide)

omit replay in
/-- The header of an interface row starts the interface that some interface row
for the same rank and slot provides. -/
theorem header_reach (h : Row key params pvs traces events recursor.rule j r) :
    ∃ i s, Row key params pvs traces events recursor.rule i s ∧ cell s.cur 1 = cell r.cur 1 ∧
      cell s.cur 2 = cell r.cur 2 ∧ RecHeader log (rowDigest s 66) (cell r.cur 28) (cell r.cur 29)
        (cell r.cur 30) (cell r.cur 31) (cell r.cur 32) := by
  have g : Active params events recursor.rule r := h.active
  have start := give_of_row batch checks (message := rulesGive) (by simp [gives]) rfl h
  simp only [rulesGive, List.map_append, List.map_cons, List.map_nil, total, digest_total] at start
  obtain ⟨i, s, row, rank, slot, rules, chain⟩ := rules_reach batch checks compress start
    (.step (opened g (state := 42) compress
      (fields := [k 70, c 4, c 28, c 29, c 30, c 31, c 32, c 33]) rfl (by decide))
    (.step (absorbed g (left := 42) (right := 10) (next := 50) compress (by decide))
    (.step (absorbed g (left := 50) (right := 34) (next := 58) compress (by decide)) .done)))
  exact ⟨i, s, row, rank, slot, _, _, _, _, rules, chain⟩

omit replay compress in
/-- An interface row of a recursor reads the fields of a declaration row. -/
theorem place_of_recursor (h : Row key params pvs traces events recursor.rule j r) :
    ∃ p ∈ places, ∃ i s, Row key params pvs traces events p.rule i s ∧ cell s.cur p.rank = cell r.cur 1 ∧
      cell s.cur p.slot = cell r.cur 2 ∧ p.at params s = (2, cell r.cur 26, cell r.cur 27) := by
  have read := h.active.request (bus := 133) (message := recursor.coordinates ++ c 4 :: recursor.fields)
    (by decide)
  obtain ⟨p, listed, flow, s, uses⟩ :=
    Slot.FamilyIds.provider_of_request batch (bus_checked checks.inventory (bus := 133) (ports := Slot.FamilyIds.fields)
      (by simp [buses])) (by decide) read
  rcases List.mem_append.mp listed with listed | listed
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact (flow rfl).elim
  obtain ⟨p, among, rfl⟩ := List.mem_map.mp listed
  obtain ⟨i, row⟩ := uses.row
  have text := uses.message
  simp only [Place.coordinates, Kind.coordinates, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨rank, slot, role, index, ordinal, _⟩ := text
  exact ⟨p, among, i, s, row, rank, slot, Prod.ext role (Prod.ext index ordinal)⟩

omit replay compress in
/-- The fields of a declaration row for a recursor are read by an interface
row for its rank and slot. -/
theorem recursor_of_place {p : Place} (listed : p ∈ places) (recs : p.role = 2)
    (h : Row key params pvs traces events p.rule j r) :
    ∃ i s, Row key params pvs traces events recursor.rule i s ∧ cell s.cur 1 = cell r.cur p.rank ∧
      cell s.cur 2 = cell r.cur p.slot ∧
      [cell s.cur 4, cell s.cur 28, cell s.cur 29, cell s.cur 30, cell s.cur 31, cell s.cur 32,
        cell s.cur 33] = p.fields.map (total params r) := by
  have live : cell r.cur p.gate = 1 := h.active.live
  obtain ⟨sent, _, _⟩ := place_open batch checks.privacy h.active (place_shown batch checks listed h)
  have given := h.active.send (it := p.fieldsGive)
    (show _ ∈ p.reads by simp [Place.reads])
  simp only [emit, Place.fieldsGive, total, live, sent, Fin.one_mul] at given
  obtain ⟨q, among, flow, s, uses⟩ :=
    consumer_of_provided batch (bus_checked checks.inventory (bus := 133) (ports := Slot.FamilyIds.fields)
      (by simp [buses])) (by decide) (by decide) given
  rcases List.mem_append.mp among with among | among
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
    exact nomatch flow
  obtain ⟨x, known, rfl⟩ := List.mem_map.mp among
  obtain ⟨i, row⟩ := uses.row
  have text := uses.message
  simp only [take, Kind.coordinates, Place.coordinates, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨rank, slot, role, _, _, fields⟩ := text
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl
  · exact absurd (role.trans recs) (by decide)
  · exact absurd (role.trans recs) (by decide)
  · exact ⟨i, s, row, rank, slot, by simpa only [recursor, List.map_cons, List.map_nil, total] using fields⟩

/-! ### The address -/

include good in
/-- **Fields of a declaration.** The address of a declaration row for a
recursor opens to an interface with the counts and the K flag that the row
provides. -/
theorem place_exposes {p : Place} (listed : p ∈ places) (recs : p.role = 2)
    (h : Row key params pvs traces events p.rule j r) {u np ni motives minors isK count : F}
    (fields : p.fields.map (total params r) = [u, np, ni, motives, minors, isK, count]) :
    ∃ info, Exposes log (Address.read traces (cell r.cur p.slot)) info ∧
      RecHeader log info np ni motives minors isK := by
  obtain ⟨_, s, read, rank, slot, eq⟩ := recursor_of_place batch checks listed recs h
  rw [fields] at eq
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, -⟩ := eq
  obtain ⟨_, t, last, rank', slot', header⟩ := header_reach batch checks compress read
  obtain ⟨q, among, _, s', declared, _, slot'', coords⟩ := place_of_recursor batch checks last
  have same := place_coords batch checks replay compress good listed among h declared
    (slot.symm.trans (slot'.symm.trans slot''.symm))
  obtain ⟨_, w, top, rank'', _, items, fold, y, mem, at_, info⟩ :=
    item_of_kind batch checks compress (x := recursor) last.active
  obtain ⟨request, bound, root_, address⟩ := place_address listed batch checks.privacy replay compress h.active
    (place_shown batch checks listed h)
  have ports := bus_checked checks.inventory (bus := 139) (ports := roots) (by simp [buses])
  obtain ⟨port, among, flow, w', uses⟩ := Slot.FamilyIds.provider_of_request batch ports (by decide) request
  rw [roots, List.mem_cons] at among
  rcases among with rfl | among
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp among
    exact (flow rfl).elim
  obtain ⟨_, top'⟩ := uses.row
  have text := uses.message
  simp only [List.map_cons, total, digest_total, List.cons.injEq] at text
  have content : (key.circuit.airs[70]?).any (Nested.Header.contains root) = true := by
    simp only [checkPorts, Bool.and_eq_true] at ports
    have at_ := List.all_eq_true.mp ports.2 _ List.mem_cons_self
    change (key.circuit.airs[70]?).any _ = true at at_
    obtain ⟨a, found, at_⟩ := (Option.any_eq_true _ _).mp at_
    rw [Port.check, Bool.and_eq_true] at at_
    exact (Option.any_eq_true _ _).mpr ⟨a, found, at_.2⟩
  obtain rfl := root_unique batch (Seal.header_check checks.sealed) top top'
    (rank''.trans (rank'.trans (rank.trans text.1.symm))) content
  rw [text.2] at fold
  rw [place_read batch checks replay listed h]
  exact ⟨rowDigest t 66, ⟨_, _, _, bound, _, _, items, address, root_, fold, y, mem,
    at_.trans (coords.symm.trans same.symm), info⟩, header⟩

end

end VLean.K.Family.RecFields
