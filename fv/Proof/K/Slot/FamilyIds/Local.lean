import Proof.K.Slot.FamilyIds.Address

/-! The rows that declare a member in a batch publish it. A row of AIR 213,
214 or 242 reads the public flag of its slot as zero. A row of AIR 212 shares
the flag of the seal of its block, and no seal is private. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open LevelNorm (Member need)
open Judgment.Normal (Active)
open Nested.Header (contains)
open Nested.Publication (flag_unique)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {arena : Nat → Vector F 8} {p : Place} {route : Route}

theorem air_at (batch : Batch key params pvs heights traces events) (mem : a ∈ key.circuit.airs) :
    key.circuit.airs[a.id]? = some a := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  rwa [(HeightLimit.covers_at cover at_).1]

/-- The rows of a staged block are public. -/
theorem family_public (batch : Batch key params pvs heights traces events)
    (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) :
    (∀ {r}, Active params events Family.Seal.member r → cell r.cur 433 = 0) ∧
      ∀ {r}, Active params events Family.Seal.ctor r → cell r.cur 429 = 0 := by
  have member : ∀ {r}, Active params events Family.Seal.member r → cell r.cur 433 = 0 := by
    intro r h
    have request := h.request (bus := 72) (message := Family.Seal.memberContext.map c ++ [c 434]) (by decide)
    obtain ⟨m, among, j, s, row, message⟩ :=
      Family.Seal.row_of_request batch sealed (bus := 72) (members := [Family.Seal.group])
        (by simp [Family.Seal.buses]) (by decide) request
    rw [List.mem_singleton.mp among] at row message
    have flag := congrArg (fun l : List F => l[13]?) message
    change some (cell s.cur 117) = some (cell r.cur 433) at flag
    rw [← Option.some.inj flag]
    exact Family.Seal.seal_public batch sealed row
  refine ⟨member, ?_⟩
  intro r h
  have request := h.request (bus := 70) (message := Family.Seal.ctorContext.map c) (by decide)
  obtain ⟨m, among, j, s, row, message⟩ :=
    Family.Seal.row_of_request batch sealed (bus := 70) (members := [Family.Seal.member])
      (by simp [Family.Seal.buses]) (by decide) request
  rw [List.mem_singleton.mp among] at row message
  have slot := congrArg (fun l : List F => l[6]?) message
  change some (cell s.cur 29) = some (cell r.cur 38) at slot
  have shared := row.active.request (bus := 127) (message := [c 29, c 433]) (by decide)
  have own := h.request (bus := 127) (message := [c 38, c 429]) (by decide)
  simp only [List.map_cons, List.map_nil, total, member row.active, Option.some.inj slot] at shared own
  exact flag_unique batch privacy own shared

/-- Every row that declares a member reads the public flag of its slot as zero. -/
theorem place_public (listed : p ∈ places) (batch : Batch key params pvs heights traces events)
    (sealed : Family.Seal.checkInventory key = true) (privacy : Privacy.checkInventory key = true)
    (mem : a ∈ key.circuit.airs) (airId : a.id = p.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (h : Active params events p.rule r) : ((127, [cell r.cur p.slot, 0]), (1 : F)) ∈ events := by
  have live : cell r.cur p.gate = 1 := h.live
  have asked := h.send (it := p.isPublic.1) (show _ ∈ p.reads by simp [Place.reads])
  unfold Place.isPublic at asked
  have shape : places.all (fun p => match p.hidden with
      | none => true
      | some col => decide ((p.air = 212 ∧ p.gate = 0 ∧ col = 433) ∨ (p.air = 212 ∧ p.gate = 1 ∧ col = 429))) =
      true := by decide
  have shape := List.all_eq_true.mp shape p listed
  cases hidden : p.hidden with
  | none => simpa only [hidden, emit, need, List.map_cons, List.map_nil, total, live] using asked
  | some col =>
    simp only [hidden, decide_eq_true_eq] at shape
    simp only [hidden, emit, need, List.map_cons, List.map_nil, total, live] at asked
    have content {m : Member} (listed : m ∈ Family.Seal.rows) (air : m.air = 212) (at_ : a.id = 212)
        (on : cell r.cur m.selector = 1) : Active params events m r := by
      have found := air_at batch mem
      simp only [Family.Seal.checkInventory, Bool.and_eq_true, List.all_eq_true] at sealed
      have content := sealed.1.1.1.1.2 m listed
      rw [air, ← at_, found, Option.any_some] at content
      exact Nested.Publication.active_of_row batch content accepted included on
    have zero : cell r.cur col = 0 := by
      rcases shape with ⟨air, gate, rfl⟩ | ⟨air, gate, rfl⟩
      · exact (family_public batch sealed privacy).1 (content (m := Family.Seal.member) (by simp [Family.Seal.rows]) rfl
          (airId.trans air) (by rwa [gate] at live))
      · exact (family_public batch sealed privacy).2 (content (m := Family.Seal.ctor) (by simp [Family.Seal.rows]) rfl
          (airId.trans air) (by rwa [gate] at live))
    rwa [zero] at asked

/-- A declared member is public, and its address opens to an interface with
the universe count and the name of its slot. -/
theorem route_signed (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (listed : route ∈ routes)
    (grouped : route.air ∈ [212, 213, 214, 242]) (mem : a ∈ key.circuit.airs) (airId : a.id = route.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) :
    ((127, [cell r.cur route.occurrence, 0]), (1 : F)) ∈ events ∧
      ∀ {u name}, HasRecord events (cell r.cur route.occurrence) u name →
        ∃ info, Exposes log (route.entry params r).address info ∧ Signed log info u name := by
  have table : checkRoutes = true := by decide
  obtain ⟨p, among, fits⟩ := List.any_eq_true.mp (List.all_eq_true.mp table route
    (List.mem_filter.mpr ⟨listed, List.contains_iff_mem.mpr grouped⟩))
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨air, _⟩, gate⟩, slot⟩, address⟩ := fits
  have contents := checked
  simp only [checkInventory, checkCoordinates, Bool.and_eq_true, List.all_eq_true] at contents
  have content := contents.2.2 p among
  rw [air, ← airId, air_at batch mem, Option.any_some] at content
  have h : Active params events p.rule r :=
    Nested.Publication.active_of_row batch content accepted included (show cell r.cur p.gate = 1 from gate ▸ live)
  have isPublic := place_public among batch sealed privacy mem (airId.trans air.symm) accepted included h
  have entry : (route.entry params r).address = rowDigest r p.address := by
    unfold Route.entry
    split at address
    · rename_i computation
      rw [beq_iff_eq] at address
      simp only [computation, read_row, address]
    · contradiction
  rw [entry, ← slot]
  exact ⟨isPublic, fun record => place_signed among batch checked get (Family.Seal.header_check sealed) privacy
    replay compress h isPublic record⟩

/-- A declared member is public, and its address names its slot. -/
theorem route_names (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true) (get : Arrays.checkGet key = true)
    (sealed : Family.Seal.checkInventory key = true)
    (privacy : Privacy.checkInventory key = true) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (listed : route ∈ routes)
    (grouped : route.air ∈ [212, 213, 214, 242]) (mem : a ∈ key.circuit.airs) (airId : a.id = route.air)
    (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur route.gateCol = 1) :
    ((127, [cell r.cur route.occurrence, 0]), (1 : F)) ∈ events ∧
      ∀ {name}, HasName events (cell r.cur route.occurrence) name →
        Names log (route.entry params r).address name := by
  obtain ⟨isPublic, opens⟩ := route_signed batch checked get sealed privacy replay compress listed grouped
    mem airId accepted included live
  refine ⟨isPublic, fun named => ?_⟩
  obtain ⟨_, record⟩ := named.record batch
  obtain ⟨info, opened, signed⟩ := opens record
  exact names_iff.mpr ⟨info, opened, signed.named⟩

end VLean.K.Slot.FamilyIds
