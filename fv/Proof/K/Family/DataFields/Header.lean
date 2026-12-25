import Proof.K.Family.DataFields.Inventory

/-! The public address of an inductive type or constructor opens to an
interface whose header has the fields that the publishing row provides.

The row provides its fields once on bus 133, and the interface row that
takes them hashes the same values. The interface is then in the root that the
address commits to, at the coordinates of the address. The multiplicity of a
data message plays no role. -/

set_option autoImplicit false
namespace VLean.K.Family.DataFields
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need on)
open Judgment.Normal (Active)
open Nested.Publication (digest_total opened)
open Family.Seal (Row)
open Slot.FamilyIds hiding checkInventory

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The digest opens to a list of blocks that starts with this block. -/
def Opens (log : Log) (info block : Digest) : Prop :=
  ∃ rest, Absorb log zero (block :: rest) info

theorem Opens.eq {log : Log} (good : ¬Bad log) {info block block' : Digest}
    (h : Opens log info block) (h' : Opens log info block') : block = block' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact (List.cons.inj ((blocks_of_absorb good h).symm.trans (blocks_of_absorb good h'))).1

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {arena : Nat → Vector F 8} {p : Place} {route : Route}

/-- An interface row other than a recursor hashes its tag and the fields that
it takes. -/
theorem kind_opens {x : Kind} (listed : x ∈ kinds) (role : x.role ≠ 2)
    (compress : UnitCompressLogged log events) (h : Active params events x.rule r) :
    Opens log (rowDigest r x.output) (x.tag :: (c 4 :: x.fields).map (total params r)) := by
  rw [Kind.output, ite_eq_right role]
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨[_, _], .step (opened h (state := 40) compress
      (fields := [k 68, c 4, c 28, c 29, c 30, c 31, k 0, k 0]) rfl (by decide))
      (.step (absorbed h (left := 40) (right := 10) (next := 48) compress (by decide))
      (.step (absorbed h (left := 48) (right := 32) (next := 56) compress (by decide)) .done))⟩
  · exact ⟨[_, _], .step (opened h (state := 38) compress
      (fields := [k 69, c 4, c 28, c 29, k 0, k 0, k 0, k 0]) rfl (by decide))
      (.step (absorbed h (left := 38) (right := 10) (next := 46) compress (by decide))
      (.step (absorbed h (left := 46) (right := 30) (next := 54) compress (by decide)) .done))⟩
  · exact absurd rfl role

/-- The fields that are provided once at a rank are in the header of the
interface at these coordinates in the root of this rank. -/
theorem member_header (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) (get : Arrays.checkGet key = true)
    (compress : UnitCompressLogged log events) {q id : F} {at_ : Coords} {values : List F}
    (role : at_.1 ≠ 2)
    (sent : ((133, [q, id, at_.1, at_.2.1, at_.2.2] ++ values), (-1 : F)) ∈ events) :
    ∃ j r, Row key params pvs traces events root j r ∧ cell r.cur 1 = q ∧
      ∃ last items, Fold log (cell r.cur 2) (cell r.cur 2) last (rowDigest r 18) items ∧
        ∃ x ∈ items, x.coords = at_ ∧ Opens log x.info ((if at_.1 = 0 then 68 else 69) :: values) := by
  obtain ⟨p, listed, flow, r, uses⟩ :=
    consumer_of_provided batch (bus_checked checked (bus := 133) (ports := Slot.FamilyIds.fields)
      (by simp [buses])) (by decide) (by decide) sent
  rcases List.mem_append.mp listed with listed | listed
  swap
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp listed
    exact nomatch flow
  obtain ⟨x, among, rfl⟩ := List.mem_map.mp listed
  obtain ⟨_, row⟩ := uses.row
  have h : Active params events x.rule r := row.active
  have text := uses.message
  simp only [take, Kind.coordinates, List.map_cons, total,
    List.cons_append, List.nil_append, List.cons.injEq] at text
  obtain ⟨rfl, rfl, role', index, ordinal, rfl⟩ := text
  have tag : x.tag = if at_.1 = 0 then 68 else 69 := by
    rw [← role'] at role ⊢
    simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd rfl role
  have info := kind_opens among (fun two => role (role'.symm.trans two)) compress h
  have give := given h rfl (bus := 137) (message := x.give) (by
    exact List.mem_append_left _ List.mem_cons_self)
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
  obtain ⟨rank, role'', index', ordinal', digest⟩ := text
  have request := g.request (bus := 138) (message := stepTake) (by decide)
  rw [(step_message s params).1] at request
  obtain ⟨prior, fold⟩ := fold_of_request batch checked get compress request
  have next := given g rfl (bus := 138) (message := stepGive) (by decide)
  rw [(step_message s params).2] at next
  obtain ⟨j, t, root, eq, last, more, whole⟩ :=
    reach batch checked get compress next (fold.step batch checked get compress g)
  refine ⟨j, t, root, eq.trans rank, last, _, whole, stepItem s, by simp, ?_, ?_⟩
  · exact Prod.ext (role''.trans role') (Prod.ext (index'.trans index) (ordinal'.trans ordinal))
  · show Opens log (rowDigest s 45) _
    rw [digest, ← tag]
    exact info

private theorem place_send (h : Active params events p.rule r) {it : Interaction}
    (mem : it ∈ p.reads) : emit params r it ∈ events := h.send mem

/-- A public address of an inductive type or constructor opens to an
interface with the fields of its row in the header. -/
theorem place_header (listed : p ∈ places) (role : p.role ≠ 2)
    (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) (get : Arrays.checkGet key = true)
    (header : Nested.Header.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (h : Active params events p.rule r)
    (isPublic : ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events) :
    ∃ info, Exposes log (rowDigest r p.address) info ∧
      Opens log info ((if p.role = 0 then 68 else 69) :: p.fields.map (total params r)) := by
  have live : cell r.cur p.gate = 1 := h.live
  obtain ⟨sent, _, _⟩ := place_open batch privacy h isPublic
  obtain ⟨request, bound, root_, address⟩ := place_address listed batch privacy replay compress h isPublic
  have give := place_send h (it := p.fieldsGive) (by simp [Place.reads])
  obtain ⟨j, s, row, rank, last, items, fold, x, mem, at_, info⟩ :=
    member_header batch checked get compress (q := cell r.cur p.rank) (id := cell r.cur p.slot)
      (at_ := p.at params r) (values := p.fields.map (total params r)) role (by
        simpa only [emit, Place.fieldsGive, Place.coordinates, List.map_append, List.map_cons,
          List.map_nil, total, live, sent, Fin.one_mul, Place.at] using give)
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
  rw [text.2] at fold
  exact ⟨x.info, ⟨_, _, _, bound, _, _, items, address, root_, fold, x, mem, at_, rfl⟩, info⟩

/-- The same for the row of a grouped export, with the header that the export
hashes on this row. The row need not provide anything. -/
theorem route_header (batch : Batch key params pvs heights traces events)
    (checked : Slot.FamilyIds.checkInventory key = true) (get : Arrays.checkGet key = true)
    (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) {q : GroupedExport.Plan}
    (listed : p ∈ places) (fits : fitsPlace route q p = true) (mem : a ∈ key.circuit.airs)
    (airId : a.id = route.air) (accepted : row a params r = some out)
    (included : ∀ e ∈ out, e ∈ events) (live : cell r.cur route.gateCol = 1) :
    ∃ info, Exposes log (route.entry params r).address info ∧
      Opens log info (q.tag :: cell r.cur q.arity :: q.fields.map (total params r)) := by
  simp only [fitsPlace, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at fits
  obtain ⟨⟨⟨⟨⟨⟨air, gate⟩, slot⟩, fields⟩, role⟩, tag⟩, address⟩ := fits
  have contents := checked
  simp only [Slot.FamilyIds.checkInventory, checkCoordinates, Bool.and_eq_true, List.all_eq_true] at contents
  have content := contents.2.2 p listed
  rw [air, ← airId, air_at batch mem, Option.any_some] at content
  have h : Active params events p.rule r :=
    Nested.Publication.active_of_row batch content accepted included (show cell r.cur p.gate = 1 from gate ▸ live)
  have isPublic := place_public listed batch sealed privacy mem (airId.trans air.symm) accepted included h
  have entry : (route.entry params r).address = rowDigest r p.address := by
    unfold Route.entry
    split at address
    · rename_i computation
      rw [beq_iff_eq] at address
      simp only [computation, read_row, address]
    · contradiction
  have found := place_header listed role batch checked get (Family.Seal.header_check sealed) privacy
    replay compress h isPublic
  rw [fields, ← tag, ← entry] at found
  exact found

end VLean.K.Family.DataFields
