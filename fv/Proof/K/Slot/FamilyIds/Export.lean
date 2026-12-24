import Proof.K.Slot.FamilyIds.Members
import Proof.K.GroupedExport

/-! The exported interface of a member names its slot.

The row that computes the head of the interface absorbs the name in the
record of the slot that it reads. Eleven providers are this row, and the head
of a recursor with rules belongs to the slot of its provider. -/

set_option autoImplicit false
namespace VLean.K.Slot.FamilyIds
open Swirl J0 Expressions ExportCore
open GroupedExport hiding checkInventory

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The AIR, the selector, the column of a slot, and the column of the name
that the head of the slot's interface absorbs. -/
def heads : List (Nat × Nat × Nat × Nat) :=
  [(212, 0, 29, 37), (212, 0, 233, 241), (212, 1, 166, 174),
    (213, 0, 8, 16), (213, 0, 35, 43), (213, 1, 8, 16), (213, 2, 8, 16), (213, 5, 9, 58),
    (214, 0, 13, 79), (214, 1, 13, 79), (214, 2, 13, 80),
    (242, 52, 184, 192), (242, 52, 74, 82), (242, 53, 176, 184), (242, 54, 74, 82)]

/-- The row reads the record of the slot, with the name in these columns. -/
def readsName (a : Air) (gate slot name : Nat) : Bool :=
  a.interactions.any fun it => it.bus == 7 && it.count == c gate &&
    it.message.head? == some (c slot) && (it.message.drop 8).take 8 == (Limbs.row name).exprs

def checkHeads (key : OracleCircuit) : Bool :=
  heads.all fun (air, gate, slot, name) => (key.circuit.airs[air]?).any fun a => readsName a gate slot name

/- Every planned head is in the table. -/
private theorem planned_heads : routes.all (fun route => match plan route.air route.register with
    | some p => heads.contains (route.air, route.gateCol, route.occurrence, p.name)
    | none => true) = true := by decide

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event} {log : Log}
  {a : Air} {r : Frame} {route : Route} {bus : Nat} {occurrence : F} {core : Digest}

theorem air_at (batch : Batch key params pvs heights traces events) (mem : a ∈ key.circuit.airs) :
    key.circuit.airs[a.id]? = some a := by
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  have cover := (Generated.decodeCircuitChecked_iff.mp layout).2
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  rwa [(HeightLimit.covers_at cover at_).1]

theorem head_name (batch : Batch key params pvs heights traces events) (checked : checkHeads key = true)
    {air gate slot name : Nat} (listed : (air, gate, slot, name) ∈ heads) (mem : a ∈ key.circuit.airs)
    (airId : a.id = air) (accepted : row a params r = some out) (included : ∀ e ∈ out, e ∈ events)
    (live : cell r.cur gate = 1) : HasName events (cell r.cur slot) (rowDigest r name) := by
  have at_ := List.all_eq_true.mp checked _ listed
  simp only [← airId, air_at batch mem, Option.any_some, readsName, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at at_
  obtain ⟨it, reg, ⟨⟨busEq, count⟩, first⟩, last⟩ := at_
  have sent := included _ (L.row_emit accepted reg)
  obtain ⟨tail, shape⟩ := List.head?_eq_some_iff.mp first
  simp only [emit, busEq, count, shape, List.map_cons, total, live] at sent
  refine ⟨_, sent, ?_⟩
  rw [shape, List.drop_succ_cons] at last
  rw [← List.map_drop, ← List.map_take, last]
  simp only [Limbs.exprs, List.map_map, Function.comp_def, total, rowDigest]

/-- A head followed by rules names the slot whose record the head reads. -/
theorem head_named {p : Plan} {r0 : Frame} {id : F} {rules : List Digest} {info name : Digest}
    (batch : Batch key params pvs heights traces events) (head : Head log events params r0 p)
    (own : HasName events id (rowDigest r0 p.name))
    (chain : Absorb log (rowDigest r0 (p.state + 16)) rules info) (named : HasName events id name) :
    Named log info name := by
  rw [named.eq batch own]
  exact ⟨_, _, absorb_append head.blocks chain⟩

/-- The head of a direct recursor reads the slot that its provider exports. -/
theorem direct_named (batch : Batch key params pvs heights traces events)
    (checked : checkHeads key = true) (inv : Direct.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (mem : a ∈ key.circuit.airs)
    (provider : ExportCore.ProviderRow route a params r out events bus occurrence core) {e : Ending}
    (ended : Direct.ending route.air route.register = some e)
    (compress : UnitCompressLogged log events) {name : Digest}
    (named : HasName events (cell r.cur route.occurrence) name) :
    Named log (route.entry params r).info name := by
  simp only [Direct.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨closing, field⟩ := ending_of_provider inv.2 mem provider ended
  simp only [Direct.keyed, Bool.and_eq_true, beq_iff_eq] at field
  obtain ⟨sent, info⟩ := Ending.sent closing provider
  rw [field.1] at sent
  obtain ⟨origin, rules, ⟨a0, r0, out0, answer, eq0⟩, unchanged, chain⟩ :=
    chain_of_local Direct.rank Direct.fixed Direct.state (Origin key params events Direct.start)
      (Direct.step batch inv.1 arrays compress) sent
  have headed := (Bool.and_eq_true_iff.mp (show (Direct.head.head a0 5 &&
    a0.interactions.any (bindsSlot a0 5 9 52 53)) = true from answer.checked)).1
  have live : cell r0.cur 5 = 1 := answer.live
  have own := head_name batch checked (air := 213) (gate := 5) (slot := 9) (name := 58) (by decide)
    answer.member answer.airId answer.accepted answer.included live
  have left : (Direct.fixed origin)[1]? = some (cell r0.cur 9) := by rw [← eq0]; rfl
  have right : (Direct.fixed (e.request.message.map (total params r)))[1]? =
      some (cell r.cur route.occurrence) := by
    simp only [Direct.fixed, List.getElem?_take, List.getElem?_map, field.2]
    rfl
  have id : cell r0.cur 9 = cell r.cur route.occurrence := by
    rw [unchanged, right] at left
    exact (Option.some.inj left).symm
  rw [id] at own
  have first : Direct.state origin = rowDigest r0 153 := by rw [← eq0]; rfl
  have last : Direct.state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at20 : e.stateAt = 20 := by
      unfold Direct.ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at20]
    rfl
  rw [first, last] at chain
  exact head_named batch (p := Direct.head)
    (head_of_row headed answer.accepted answer.included live compress) own chain named

/-- The same for the recursor of a staged family. -/
theorem family_named (batch : Batch key params pvs heights traces events)
    (checked : checkHeads key = true) (inv : Family.checkInventory key = true)
    (mem : a ∈ key.circuit.airs)
    (provider : ExportCore.ProviderRow route a params r out events bus occurrence core) {e : Ending}
    (ended : Family.ending route.air route.register = some e)
    (compress : UnitCompressLogged log events) {name : Digest}
    (named : HasName events (cell r.cur route.occurrence) name) :
    Named log (route.entry params r).info name := by
  simp only [Family.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨closing, field⟩ := ending_of_provider inv.2 mem provider ended
  simp only [Family.keyed, Bool.and_eq_true, beq_iff_eq] at field
  obtain ⟨sent, info⟩ := Ending.sent closing provider
  rw [field.1] at sent
  obtain ⟨origin, rules, ⟨a0, r0, out0, answer, eq0⟩, unchanged, chain⟩ :=
    chain_of_local Family.rank Family.fixed Family.state (Origin key params events Family.start)
      (Family.step batch inv.1 compress) sent
  have headed := (Bool.and_eq_true_iff.mp (show (Family.head.head a0 0 &&
    a0.interactions.any (bindsSlot a0 0 233 235 236)) = true from answer.checked)).1
  have live : cell r0.cur 0 = 1 := answer.live
  have own := head_name batch checked (air := 212) (gate := 0) (slot := 233) (name := 241) (by decide)
    answer.member answer.airId answer.accepted answer.included live
  have left : (Family.fixed origin)[7]? = some (cell r0.cur 233) := by rw [← eq0]; rfl
  have right : (Family.fixed (e.request.message.map (total params r)))[7]? =
      some (cell r.cur route.occurrence) := by
    simp only [Family.fixed, List.getElem?_take, List.getElem?_map, field.2]
    rfl
  have id : cell r0.cur 233 = cell r.cur route.occurrence := by
    rw [unchanged, right] at left
    exact (Option.some.inj left).symm
  rw [id] at own
  have first : Family.state origin = rowDigest r0 544 := by rw [← eq0]; rfl
  have last : Family.state (e.request.message.map (total params r)) = (route.entry params r).info := by
    rw [← info]
    have at44 : e.stateAt = 44 := by
      unfold Family.ending at ended
      split at ended <;> first | contradiction | (cases ended; rfl)
    rw [at44]
    rfl
  rw [first, last] at chain
  exact head_named batch (p := Family.head)
    (head_of_row headed answer.accepted answer.included live compress) own chain named

/-- The same for a recursor of a nested block, whose head row is the only one
of its member. -/
theorem nested_named (batch : Batch key params pvs heights traces events)
    (checked : checkHeads key = true) (inv : Nested.checkInventory key = true)
    (mem : a ∈ key.circuit.airs)
    (provider : ExportCore.ProviderRow route a params r out events bus occurrence core) {e : Ending}
    (ended : Nested.ending route.air route.register = some e)
    (compress : UnitCompressLogged log events)
    (unique : Nested.OneHead key log events params route e r) {name : Digest}
    (named : HasName events (cell r.cur route.occurrence) name) :
    Named log (route.entry params r).info name := by
  obtain ⟨s, known, r0, source⟩ := Nested.source_of_provider batch inv mem provider ended compress
  have same := unique s known r0 source
  obtain ⟨a0, out0, answer⟩ := source.row
  obtain ⟨rules, chain⟩ := source.rules
  have listed : (242, s.gate, s.slot, s.head.name) ∈ heads := by
    have all : Nested.starts.all (fun s => heads.contains (242, s.gate, s.slot, s.head.name)) = true := by
      decide
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all s known)
  have own := head_name batch checked listed answer.member answer.airId answer.accepted answer.included
    answer.live
  rw [same] at own
  exact head_named batch source.head own chain named

/-- The interface of every exported member names its slot. -/
theorem export_named (batch : Batch key params pvs heights traces events)
    (checked : checkHeads key = true) (inv : GroupedExport.checkInventory key = true)
    (arrays : Arrays.checkInventory key = true) (get : Arrays.checkGet key = true)
    (mem : a ∈ key.circuit.airs)
    (provider : ExportCore.ProviderRow route a params r out events bus occurrence core)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (compress : UnitCompressLogged log events) (functional : Functional log) {name : Digest}
    (named : HasName events (cell r.cur route.occurrence) name) :
    Named log (route.entry params r).info name := by
  have settled := settled_of_functional batch inv arrays get mem provider compress functional
  have cols := columns_of_grouped provider.listed grouped
  have table := List.all_eq_true.mp planned_heads route provider.listed
  simp only [GroupedExport.checkInventory, Bool.and_eq_true] at inv
  obtain ⟨⟨⟨⟨⟨interfaces, direct⟩, family⟩, nested⟩, _⟩, _⟩ := inv
  cases planned : plan route.air route.register with
  | none =>
    simp only [columns, planned, Option.map_eq_some_iff] at cols
    obtain ⟨e, ended, _⟩ := cols
    exact direct_named batch checked direct arrays mem provider ended compress named
  | some p =>
    simp only [planned] at table
    have kinds : (p.closes route || (Family.ending route.air route.register).isSome ||
        (Nested.ending route.air route.register).isSome) = true := by
      have all : routes.all (fun route => match plan route.air route.register with
          | none => true
          | some p => p.closes route || (Family.ending route.air route.register).isSome ||
              (Nested.ending route.air route.register).isSome) = true := by decide
      simpa only [planned] using List.all_eq_true.mp all route provider.listed
    simp only [Bool.or_eq_true, Option.isSome_iff_exists] at kinds
    rcases kinds with (closed | ⟨e, ended⟩) | ⟨e, ended⟩
    · have head := head_of_provider interfaces mem provider planned compress
      have own := head_name batch checked (List.contains_iff_mem.mp table) mem provider.airId
        provider.accepted provider.included provider.live
      rw [info_of_closes closed]
      exact head_named batch head own .done named
    · exact family_named batch checked family mem provider ended compress named
    · exact nested_named batch checked nested mem provider ended compress (settled e ended) named

end VLean.K.Slot.FamilyIds
