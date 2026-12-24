import Proof.K.Slot.Routing
import Spec.Rules.Families.Opening

/-! Closure of the type and value expressions of a looked-up slot. The slot
store fixes the two scope bounds of each Expr record at zero and range-checks
the difference from the universe count to the record's parameter bound. The
expression store range-checks that bound itself, which enters through the
reading of the store. -/

set_option autoImplicit false
namespace VLean.K.Slot

open Swirl

/-- A unit Expr record of `id` with zero loose-bound and free-variable
bounds. The universe count minus its universe-parameter bound fits 28 bits. -/
def ClosedRecord (events : List Event) (id universes : F) : Prop :=
  ∃ kind x y z lbr fvb lpb ax : F,
    ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events ∧
    lbr = 0 ∧ fvb = 0 ∧ (universes - lpb).val < 2 ^ 28

/-- A reading of the expression store. Each unit Expr record carries the
attributes of every term decoded from its identifier, and a universe-parameter
bound below `2 ^ 28`. -/
def ExprReading (events : List Event) (decodes : F → VLean.Expr → Prop) : Prop :=
  ∀ (id kind x y z lbr fvb lpb ax : F) (e : VLean.Expr),
    ((3, [id, kind, x, y, z, lbr, fvb, lpb, ax]), (1 : F)) ∈ events → decodes id e →
    lbr.val = e.lbr ∧ fvb.val = e.fvb ∧ lpb.val = Core.exprLpb e ∧ lpb.val < 2 ^ 28

/-- A 28-bit difference above a 28-bit bound does not wrap. -/
theorem le_of_slack {universes lpb : F} (small : lpb.val < 2 ^ 28)
    (slack : (universes - lpb).val < 2 ^ 28) : lpb.val ≤ universes.val := by
  have fieldEq : lpb + (universes - lpb) = universes := by grind
  have vals := congrArg Fin.val fieldEq
  rw [Fin.val_add] at vals
  omega

/-- The decoded term of a closed record is closed below the universe count. -/
theorem ClosedRecord.closed {events : List Event} {decodes : F → VLean.Expr → Prop}
    {id universes : F} {e : VLean.Expr}
    (record : ClosedRecord events id universes) (reading : ExprReading events decodes)
    (term : decodes id e) : Core.Families.Closed universes.val e := by
  obtain ⟨kind, x, y, z, lbr, fvb, lpb, ax, sent, noLoose, noFree, slack⟩ := record
  obtain ⟨loose, free, params, small⟩ := reading id kind x y z lbr fvb lpb ax e sent term
  refine ⟨?_, ?_, ?_⟩
  · rw [← free, noFree]
    rfl
  · rw [← loose, noLoose]
    rfl
  · rw [← params]
    exact le_of_slack small slack

/-- An Expr record of the slot store under an active gate. The attribute
columns follow the kind and three fields of the record payload. -/
private theorem closedRecord_of_row {a : Air} {params : Array F} {s : Frame}
    {out events : List Event} {id payload gate low high : Nat}
    (bounds : Range.LookupBounds events)
    (accepted : row a params s = some out) (included : ∀ e ∈ out, e ∈ events)
    (record : exprRecord id payload gate ∈ a.interactions)
    (noLoose : Swirl.Expr.mul (.cur gate) (.cur (payload + 4)) ∈ a.zeros)
    (noFree : Swirl.Expr.mul (.cur gate) (.cur (payload + 5)) ∈ a.zeros)
    (split : Range.splitMatches a (.cur gate) (slack (payload + 6)) (.cur low) (.cur high) = true)
    (active : cell s.cur gate = 1) :
    ClosedRecord events (cell s.cur id) (cell s.cur 8) := by
  have sent : ((3, [cell s.cur id, cell s.cur payload, cell s.cur (payload + 1),
      cell s.cur (payload + 2), cell s.cur (payload + 3), cell s.cur (payload + 4),
      cell s.cur (payload + 5), cell s.cur (payload + 6), cell s.cur (payload + 7)]),
      cell s.cur gate) ∈ events := included _ (L.row_emit accepted record)
  rw [active] at sent
  have loose := L.row_zero accepted noLoose
  have free := L.row_zero accepted noFree
  simp only [total, active, Fin.one_mul] at loose free
  have bound := (Range.split_of_row bounds accepted included split active).2
  have difference : total params s (slack (payload + 6)) =
      cell s.cur 8 - cell s.cur (payload + 6) := by
    simp only [slack, total]
    grind
  rw [difference] at bound
  exact ⟨_, _, _, _, _, _, _, _, sent, loose, free, bound⟩

/-- The type of a valid slot-store row is closed below its universe count,
and so is its value when the value flag is set. Both records are lookups of
that row. -/
theorem ProviderRow.closure {key : OracleCircuit} {a : Air} {params : Array F}
    {pvs : List (Array F)} {traces : List (Option Trace)} {trace : Trace} {pv : Array F}
    {j : Nat} {out events : List Event} {message : List F}
    (provider : ProviderRow key a params pvs traces trace pv j out events message)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events) :
    ClosedRecord events (cell (frameAt trace pv j).cur 9) (cell (frameAt trace pv j).cur 8) ∧
    (cell (frameAt trace pv j).cur 11 = 1 →
      ClosedRecord events (cell (frameAt trace pv j).cur 10)
        (cell (frameAt trace pv j).cur 8)) := by
  have store := store_at checked provider.airMem provider.airId
  have zero {e : Swirl.Expr} (required : e ∈ zeros) : e ∈ a.zeros := zero_mem store required
  have register {i : Nat} {request : Interaction} (required : (i, request) ∈ records) :
      request ∈ a.interactions := List.mem_of_getElem? (record_at store required)
  refine ⟨closedRecord_of_row bounds provider.accepted provider.included
    (register (i := 19) (by decide)) (zero (by decide)) (zero (by decide))
    (splits store).1 provider.live, fun hasValue => ?_⟩
  have has : cell (frameAt trace pv j).cur 55 = 1 := by
    have product := L.row_zero provider.accepted
      (zero (e := .sub (.mul (.cur 0) (.cur 11)) (.cur 55)) (by decide))
    simp only [total, provider.live, hasValue] at product
    grind
  exact closedRecord_of_row bounds provider.accepted provider.included
    (register (i := 22) (by decide)) (zero (by decide)) (zero (by decide))
    (splits store).2 has

/-- Closure of the type and value named by any unit Slot lookup. The message
fields after the identifier are the kind, universe count, type, value and
value flag. -/
theorem closure_of_lookup {slots : Nat → Array SetupSlot} {key : OracleCircuit}
    {params : Array F} {pvs : List (Array F)} {heights : List (Option Nat)}
    {traces : List (Option Trace)} {events boundary : List Event}
    {id kind universes type value hasValue : F} {rest : List F}
    (decoded : Generated.decodeCircuitChecked slots = some key)
    (checked : checkInventory key = true)
    (evaluation : evaluate key.circuit params pvs heights traces = some events)
    (balanced : Balanced (events ++ boundary))
    (boundaryBus : ∀ e ∈ boundary, e.1.1 = 2)
    (bounds : Range.LookupBounds events)
    (sent : ((7, id :: kind :: universes :: type :: value :: hasValue :: rest), (1 : F)) ∈
      events) :
    ClosedRecord events type universes ∧
    (hasValue = 1 → ClosedRecord events value universes) := by
  obtain ⟨a, trace, pv, j, out, provider⟩ :=
    provider_of_request decoded checked evaluation balanced boundaryBus sent
  have fields : id :: kind :: universes :: type :: value :: hasValue :: rest =
      cell (frameAt trace pv j).cur 1 :: cell (frameAt trace pv j).cur 7 ::
      cell (frameAt trace pv j).cur 8 :: cell (frameAt trace pv j).cur 9 ::
      cell (frameAt trace pv j).cur 10 :: cell (frameAt trace pv j).cur 11 ::
      L.cols (frameAt trace pv j).cur 12 18 := provider.message
  simp only [List.cons.injEq] at fields
  obtain ⟨-, -, rfl, rfl, rfl, rfl, -⟩ := fields
  exact provider.closure checked bounds

/-- The bound on the subtrahend is needed: the difference wraps without it. -/
example : ∃ universes lpb : F, (universes - lpb).val < 2 ^ 28 ∧ ¬lpb.val ≤ universes.val :=
  ⟨0, -1, by decide, by decide⟩

/-- A reading and a closed record hold together on a nonempty store: the
record of `Sort (param 0)` at identifier 7 under one universe. -/
example : ∃ (events : List Event) (decodes : F → VLean.Expr → Prop),
    ExprReading events decodes ∧ ClosedRecord events 7 1 ∧
    decodes 7 (.sort (.param 0)) ∧ Core.Families.Closed 1 (.sort (.param 0)) := by
  let events : List Event := [((3, [7, 2, 0, 0, 0, 0, 0, 1, 0]), 1)]
  let decodes : F → VLean.Expr → Prop := fun id e => id = 7 ∧ e = .sort (.param 0)
  have reading : ExprReading events decodes := by
    intro id kind x y z lbr fvb lpb ax e sent term
    simp only [events, List.mem_singleton, Prod.mk.injEq, List.cons.injEq] at sent
    obtain ⟨⟨-, -, -, -, -, -, rfl, rfl, rfl, -⟩, -⟩ := sent
    obtain ⟨-, rfl⟩ := term
    exact ⟨rfl, rfl, rfl, by decide⟩
  have record : ClosedRecord events 7 1 :=
    ⟨2, 0, 0, 0, 0, 0, 1, 0, List.mem_singleton.mpr rfl, rfl, rfl, by decide⟩
  exact ⟨events, decodes, reading, record, ⟨rfl, rfl⟩, record.closed reading ⟨rfl, rfl⟩⟩

#print axioms ClosedRecord.closed
#print axioms closure_of_lookup

end VLean.K.Slot
