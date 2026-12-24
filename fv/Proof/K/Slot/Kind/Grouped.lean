import Proof.K.Slot.Kind.Grouped.Address
import Proof.K.Expressions.Rows

/-! A checked Slot lookup at a grouped declaration occurrence agrees with the
member role in the row's actual CORE address. The local argument covers the
same sixteen providers as `Proof.K.GroupedExport.Inventory`. -/

set_option autoImplicit false
namespace VLean.K.Slot.Kind
open Swirl J0 Expressions ExportCore BlockExport

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events out : List Event}
  {a : Air} {r : Frame} {route : Route} {kind : F} {tail : List F}
  {log : Log} {arena : Nat → Vector F 8}

private theorem grouped_slot_request
    (checked : checkGroupedSlots key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events)
    (grouped : route.air ∈ [212, 213, 214, 242]) :
    ∃ fields, ((7, cell r.cur route.occurrence :: (4 + groupedRole route) :: fields), (1 : F))
      ∈ events := by
  have checkedAir := List.all_eq_true.mp checked a airMem
  have groupedAir : blockMemberAir a.id = true := by
    rw [active.airId]
    exact List.contains_iff_mem.mpr grouped
  simp only [groupedAir, ite_true] at checkedAir
  have checkedRoute := List.all_eq_true.mp checkedAir route (List.mem_filter.mpr
    ⟨active.listed, beq_iff_eq.mpr active.airId.symm⟩)
  unfold checkGroupedSlot at checkedRoute
  split at checkedRoute
  next reg kindCol _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at checkedRoute
    obtain ⟨request, zero⟩ := checkedRoute
    have value : cell r.cur kindCol = 4 + groupedRole route := by
      have vanishes := L.row_zero active.accepted zero
      simp only [groupedKindZero, total, active.live, Fin.one_mul] at vanishes
      grind
    have sent := active.included _ (L.row_emit active.accepted (List.mem_of_getElem? request))
    simp only [emit, groupedSlotRequest, List.map_cons, total, active.live, value] at sent
    exact ⟨_, sent⟩
  next => contradiction

/-- All unit Slot reads at the live row's occurrence have the route's kind.
The concrete kind for each provider register is given by `grouped_route_kinds`. -/
theorem grouped_slot_kind (batch : Expressions.Batch key params pvs heights traces events)
    (checked : checkGroupedSlots key = true) (airMem : a ∈ key.circuit.airs)
    (active : ActiveRow route a params r out events)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (slot : ((7, cell r.cur route.occurrence :: kind :: tail), (1 : F)) ∈ events) :
    kind = 4 + groupedRole route := by
  obtain ⟨_, sent⟩ := grouped_slot_request checked airMem active grouped
  obtain ⟨_, balance, ext⟩ := batch.balance
  exact (List.cons.inj (Stores.lookup_agree batch.decoded batch.stores batch.evaluation balance ext
    (by decide) slot sent)).1

/-- A unit Slot lookup at a live grouped declaration has kind 4 plus the
second limb of the header of that row's actual CORE address. -/
theorem grouped_kind (batch : Expressions.Batch key params pvs heights traces events)
    (addresses : checkBlockAddresses key = true) (slots : checkGroupedSlots key = true)
    (airMem : a ∈ key.circuit.airs) (active : ActiveRow route a params r out events)
    (grouped : route.air ∈ [212, 213, 214, 242])
    (replay : SetupReplay arena params log) (compress : UnitCompressLogged log events)
    (good : ¬Bad log)
    (slot : ((7, cell r.cur route.occurrence :: kind :: tail), (1 : F)) ∈ events) :
    kind = 4 + (((Expressions.blocks log (route.entry params r).address).headD []).getD 1 0) := by
  rw [grouped_address_role addresses airMem active grouped replay compress good]
  exact grouped_slot_kind batch slots airMem active grouped slot

end VLean.K.Slot.Kind
