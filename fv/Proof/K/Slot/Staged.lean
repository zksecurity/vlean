import Proof.K.Slot.Type
import Proof.K.Slot.Staged.Inventory

set_option autoImplicit false
namespace VLean.K.Slot.Staged
open Swirl Expressions

private theorem slot_of_provider {p : StageProvider} {a : Air} {params : Array F}
    {r : Frame} {out : List Event} {block id first last m : F}
    (accepted : row a params r = some out)
    (matched : emit params r p.provider = ((130, [block, id, first, last]), m))
    (nonzero : m ≠ 0) (slot : p.slotRead ∈ a.interactions)
    (inactive : p.inactive ∈ a.zeros) (kindConstraint : p.kindConstraint ∈ a.zeros) :
    ∃ tail : List F, ((7, id :: p.kind :: tail), (1 : F)) ∈ out := by
  have count : -cell r.cur p.mult = m := congrArg Prod.snd matched
  have multNonzero : cell r.cur p.mult ≠ 0 := by
    intro zero
    rw [zero, show -(0 : F) = 0 by decide] at count
    exact nonzero count.symm
  have off := (row_total accepted).1 _ inactive
  simp only [StageProvider.inactive, total] at off
  have gate := ((babyBear_mul_eq_zero _ _).mp off).resolve_right multNonzero
  have live : cell r.cur p.gate = 1 := by grind
  have kind := (row_total accepted).1 _ kindConstraint
  simp only [StageProvider.kindConstraint, total, live, Fin.one_mul] at kind
  have kindEq : cell r.cur p.kindCol = p.kind := by grind
  have payload := congrArg (fun e : Event => e.1.2) matched
  simp only [emit, StageProvider.provider, List.map_cons, List.map_nil, total] at payload
  have idEq : cell r.cur p.slot = id := (List.cons.inj (List.cons.inj payload).2).1
  have read := L.row_emit accepted slot
  simp only [emit, StageProvider.slotRead, List.map_cons, total, live, idEq, kindEq] at read
  exact ⟨_, read⟩

/-- A unit bus 130 request is backed by a unit slot lookup of kind 4, 5, or 6. -/
theorem slot_of_request {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
    {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
    {block id first last : F} (batch : Batch key params pvs heights traces events)
    (checked : checkInventory key = true)
    (sent : ((130, [block, id, first, last]), (1 : F)) ∈ events) :
    ∃ (kind : F) (tail : List F), kind ∈ [4, 5, 6] ∧
      ((7, id :: kind :: tail), (1 : F)) ∈ events := by
  obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
  have layout := (Generated.decodeCheckedKernel_iff.mp batch.decoded).1
  obtain ⟨m, hm, nonzero, notUnit⟩ := Stores.match_local balanced
    (Generated.event_bound layout batch.evaluation) boundaryBus (by decide) sent
  obtain ⟨_, a, trace, pv, j, _, it, airAt, traceAt, pvAt, hj, _, registered, eq⟩ :=
    Stores.event_origin batch.evaluation hm
  have bus : it.bus = 130 := congrArg (fun e : Event => e.1.1) eq
  obtain ⟨out, accepted, included⟩ := Range.evaluated_row batch.evaluation airAt traceAt pvAt hj
  rcases route_of_inventory checked (List.mem_of_getElem? airAt) registered bus with
    bit | ⟨p, rfl, slot, inactive, kindConstraint, known⟩
  · have count : total params (frameAt trace pv j) it.count = m := congrArg Prod.snd eq
    have unit := Range.requestCountBit_sound bit (row_total accepted).1
    rw [count] at unit
    exact (unit.elim nonzero notUnit).elim
  · obtain ⟨tail, lookup⟩ := slot_of_provider accepted eq nonzero slot inactive kindConstraint
    exact ⟨p.kind, tail, known, included _ lookup⟩

end VLean.K.Slot.Staged

namespace VLean.K.Slot
open Swirl Expressions

/-- Point slots are available at their final rank. The family branch fixes
the kind to 4, and the nested branch is backed by a lookup of a staged kind
at the same slot index. -/
theorem Available.rank_eq_of_point_kind {key : OracleCircuit} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {events : List Event} {id kind ty last rank : F} {tail : List F}
    (position : Available events id kind ty last rank)
    (batch : Batch key params pvs heights traces events) (checked : Staged.checkInventory key = true)
    (slot : ((7, id :: kind :: tail), (1 : F)) ∈ events) (point : kind ∈ [0, 1, 2, 3]) :
    last = rank := by
  cases position with
  | atSlot same => exact same
  | family _ kindEq _ _ _ =>
    rw [kindEq] at point
    exact ((by decide : (4 : F) ∉ [0, 1, 2, 3]) point).elim
  | nested _ _ request _ _ =>
    obtain ⟨other, _, staged, lookup⟩ := Staged.slot_of_request batch checked request
    obtain ⟨boundary, balanced, boundaryBus⟩ := batch.balance
    have fields := Stores.lookup_agree batch.decoded batch.stores batch.evaluation
      balanced boundaryBus (by decide) slot lookup
    have same := (List.cons.inj fields).1
    rw [← same] at staged
    have disjoint : ([4, 5, 6] : List F).all
        (fun k => decide (k ∉ ([0, 1, 2, 3] : List F))) = true := by decide
    exact (of_decide_eq_true (List.all_eq_true.mp disjoint kind staged) point).elim

end VLean.K.Slot
