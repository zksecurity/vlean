import Proof.K.Family.Decoded.Block
import Proof.K.Nested.Formation.Distinct
import Proof.K.BlockExport

/-! The addresses that the rows of an ordinary staged block publish.

AIR 212 has three export routes: the inductive type and the recursor of an
`adm-family` row, and the constructor of a `family-ctor` row. The gate of each
route is the selector of its row, so every selected row computes the address,
even if nothing requests the export. The address opens to the tag 54, the role
of the constant and its two indices, and the slot record of the constant ends
with this address. -/

set_option autoImplicit false
namespace VLean.K.Family.Location
open Swirl J0 Expressions ExportCore ExportCore.BlockExport GroupedExport
open Core.Families (Position)
open Nested.Header (ofNat_val)
open Nested.Formation (ReadsAddresses)
open Nested.Formation.Distinct (Opens Located code)
open Seal (Row)
open private emit_at address_step_logged addressHeader_signed from Proof.K.BlockExport

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event} {log : Log}
  {a : Air} {r : Frame} {out : List Event} {route : Route} {arena : Nat → Vector F 8}
  {d : Decoders} {slot : Digest → Nat} {j : Nat}

/-! ### The three routes -/

/-- The export of the inductive type, slot 29 of a member row. -/
def formerRoute : Route := ⟨212, 141, 45, 29, 771, 0, .chain 138 (.row 648) (.row 579) (.row 598) 656⟩

/-- The export of the recursor, slot 233 of a member row. -/
def recursorRoute : Route := ⟨212, 159, 45, 233, 776, 0, .chain 156 (.row 732) (.row 417) (.row 690) 740⟩

/-- The export of the constructor, slot 166 of a constructor row. -/
def ctorRoute : Route := ⟨212, 320, 45, 166, 788, 1, .chain 317 (.row 663) (.row 595) (.row 613) 671⟩

private theorem routes_eq : routes.filter (fun route : Route => decide (route.air = 212)) =
    [formerRoute, recursorRoute, ctorRoute] := by rfl

/-- AIR 212 has no other export. -/
theorem route_cases (listed : route ∈ routes) (air : route.air = 212) :
    route = formerRoute ∨ route = recursorRoute ∨ route = ctorRoute := by
  have mem : route ∈ routes.filter (fun route : Route => decide (route.air = 212)) :=
    List.mem_filter.mpr ⟨listed, decide_eq_true air⟩
  simpa only [routes_eq, List.mem_cons, List.not_mem_nil, or_false] using mem

private theorem listed_of (mem : route ∈ [formerRoute, recursorRoute, ctorRoute]) : route ∈ routes :=
  (List.mem_filter.mp (routes_eq ▸ mem)).1

theorem former_listed : formerRoute ∈ routes := listed_of (by simp)
theorem recursor_listed : recursorRoute ∈ routes := listed_of (by simp)
theorem ctor_listed : ctorRoute ∈ routes := listed_of (by simp)

/-- A selected row is a live row of each route with its selector as the gate. -/
theorem active_route (batch : Batch key params pvs heights traces events) {m : LevelNorm.Member}
    (row : Row key params pvs traces events m j r) (listed : route ∈ routes) (air : route.air = m.air)
    (gate : route.gateCol = m.selector) :
    ∃ a out, a ∈ key.circuit.airs ∧ ActiveRow route a params r out events := by
  obtain ⟨a, at_⟩ := row.place
  obtain ⟨out, accepted, included⟩ := at_.checked batch.evaluation
  have cover := (Generated.decodeCircuitChecked_iff.mp
    (Generated.decodeCheckedKernel_iff.mp batch.decoded).1).2
  have id := (HeightLimit.covers_at cover at_.1).1
  exact ⟨a, out, List.mem_of_getElem? at_.1, listed, id.trans air.symm, accepted, included,
    gate ▸ row.active.live⟩

/-! ### The slot record of a live row -/

/-- A live row of a planned route reads the record of the slot that it
exports, and the record ends with the exported address. -/
theorem slot_of_active {p : Plan} (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events) (planned : plan route.air route.register = some p)
    (chained : ∃ reg address info axiomSet state,
      route.computation = .chain reg address info axiomSet state) :
    ∃ (kind : F) (rest : List F),
      ((7, cell r.cur route.occurrence :: kind :: cell r.cur p.arity :: cell r.cur p.typeIndex :: rest),
        (1 : F)) ∈ events ∧ rest.drop 12 = (route.entry params r).address := by
  have inv := check_of_route checked airMem active.listed active.airId planned
  simp only [Plan.check, Bool.and_eq_true] at inv
  obtain ⟨slot, mem, both⟩ := List.any_eq_true.mp inv.2
  obtain ⟨ties, binds⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨kind, rest, shape, on, sent⟩ := slot_of_row mem binds active.accepted active.included active.live
  exact ⟨kind, _, sent, shape ▸ address_of_ties ties active.accepted on chained⟩

/-- The address stored at the exported slot is the exported address. This needs
no request for the export. -/
theorem address_of_active (batch : Batch key params pvs heights traces events)
    (checked : checkInterfaces key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events) (air : route.air = 212) :
    Address.read traces (cell r.cur route.occurrence) = (route.entry params r).address := by
  have found : ∃ p, plan route.air route.register = some p := by
    rcases route_cases active.listed air with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have chained : ∃ reg address info axiomSet state,
      route.computation = .chain reg address info axiomSet state := by
    rcases route_cases active.listed air with rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨p, planned⟩ := found
  obtain ⟨_, _, sent, address⟩ := slot_of_active checked airMem active planned chained
  rw [Address.read_slot batch sent, ← address]
  rfl

/-- The exported address opens to the header that the row computes. -/
theorem opens_of_active (checked : checkBlockAddresses key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events) (replay : SetupReplay arena params log)
    (compress : UnitCompressLogged log events) (air : route.air = 212) {role member ordinal : Swirl.Expr}
    (source : addressHeader route.air route.register = some (.row role member ordinal)) :
    Opens log (total params r role) (total params r member) (total params r ordinal)
      (route.entry params r).address := by
  have checkedAir := List.all_eq_true.mp checked a airMem
  have grouped : blockMemberAir a.id = true := by rw [active.airId, air]; rfl
  simp only [grouped, ite_true] at checkedAir
  have own := List.all_eq_true.mp checkedAir route (List.mem_filter.mpr
    ⟨active.listed, beq_iff_eq.mpr active.airId.symm⟩)
  unfold checkAddress at own
  split at own
  next source' reg address info axiomSet state sourceEq computation =>
    obtain rfl : source' = .row role member ordinal := Option.some.inj (sourceEq.symm.trans source)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at own
    obtain ⟨payload, call⟩ := address_step_logged compress active.live
      (addressHeader_signed replay r (.row role member ordinal) address) (emit_at active own.1)
    have sent := emit_at active own.2
    have header := Nested.Publication.logged_header (sel := route.gateCol) (state := address - 8)
      (fields := headerWords role member ordinal) rfl compress active.live (by
        simpa only [Nested.Publication.headerCall, LevelNorm.need, Nested.Publication.digest,
          headerInteraction, Limbs.exprs] using sent)
    refine ⟨payload, ?_⟩
    rw [Route.entry, computation]
    simp only [AddressHeader.state, read_row] at call ⊢
    exact .step header (.step call .done)
  next => contradiction

/-! ### The position of each slot -/

/-- The slot of a live row has the index of an address that opens to the
row's position. -/
theorem located_of_active (batch : Batch key params pvs heights traces events)
    (interfaces : checkInterfaces key = true) (addresses : checkBlockAddresses key = true)
    (airMem : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (reads : ReadsAddresses events traces d slot) (air : route.air = 212)
    {role member ordinal : Swirl.Expr}
    (source : addressHeader route.air route.register = some (.row role member ordinal)) {q : Position}
    (roleAt : total params r role = ofNat (code q).1) (memberAt : (total params r member).val = (code q).2.1)
    (ordinalAt : (total params r ordinal).val = (code q).2.2) {kind : F} {rest : List F}
    (sent : ((7, cell r.cur route.occurrence :: kind :: rest), (1 : F)) ∈ events) :
    Located log slot (d.slot (cell r.cur route.occurrence)) q := by
  have opened := opens_of_active addresses airMem active replay compress air source
  refine ⟨memberAt ▸ Fin.isLt _, ordinalAt ▸ Fin.isLt _, (route.entry params r).address, ?_, ?_⟩
  · rw [reads sent, address_of_active batch interfaces airMem active air]
  · rw [← roleAt, ← memberAt, ← ordinalAt, ofNat_val, ofNat_val]
    exact opened

section Row
variable (batch : Batch key params pvs heights traces events) (interfaces : checkInterfaces key = true)
  (addresses : checkBlockAddresses key = true) (replay : SetupReplay arena params log)
  (compress : UnitCompressLogged log events) (reads : ReadsAddresses events traces d slot)
include batch interfaces addresses replay compress reads

/-- The inductive type of a member row, at the row's index 89. -/
theorem former_located (row : Row key params pvs traces events Seal.member j r) :
    Located log slot (d.slot (cell r.cur 29)) (.former (cell r.cur 89).val) := by
  obtain ⟨a, out, mem, active⟩ := active_route batch row former_listed rfl rfl
  exact located_of_active batch interfaces addresses mem active replay compress reads rfl
    (source := rfl) rfl rfl rfl (row.active.record (bus := 7) (start := 29) (width := 24) (by decide))

/-- The recursor of a member row, at the same index. -/
theorem recursor_located (row : Row key params pvs traces events Seal.member j r) :
    Located log slot (d.slot (cell r.cur 233)) (.recursor (cell r.cur 89).val) := by
  obtain ⟨a, out, mem, active⟩ := active_route batch row recursor_listed rfl rfl
  exact located_of_active batch interfaces addresses mem active replay compress reads rfl
    (source := rfl) rfl rfl rfl (row.active.record (bus := 7) (start := 233) (width := 24) (by decide))

/-- The constructor of a constructor row, at the member index 148 and the
constructor index 163. -/
theorem ctor_located (row : Row key params pvs traces events Seal.ctor j r) :
    Located log slot (d.slot (cell r.cur 166)) (.ctor (cell r.cur 148).val (cell r.cur 163).val) := by
  obtain ⟨a, out, mem, active⟩ := active_route batch row ctor_listed rfl rfl
  exact located_of_active batch interfaces addresses mem active replay compress reads rfl
    (source := rfl) rfl rfl rfl (row.active.record (bus := 7) (start := 166) (width := 24) (by decide))

end Row

end VLean.K.Family.Location
