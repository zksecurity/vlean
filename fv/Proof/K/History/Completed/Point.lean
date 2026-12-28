import Proof.K.History.Prefix

/-! The four ordinary admission rows request a singleton AdmissionSpan at
exactly the rank used by the history cut. -/

set_option autoImplicit false
namespace VLean.K.History.Completed
open Swirl ExportCore

private def pointSpan (air : Nat) : Interaction :=
  let rank := Swirl.Expr.cur (if air = 201 then 73 else 91)
  ⟨59, [.lit 0, .lit 0, rank, rank], .cur 0, 1⟩

def checkPoints (key : OracleCircuit) : Bool :=
  key.circuit.airs.all fun a =>
    !([201, 202, 203, 204].contains a.id) || a.interactions.contains (pointSpan a.id)

theorem point_request {key : OracleCircuit} {params : Array F} {events : List Event}
    {route : Route} {a : Air} {r : Frame} {out : List Event}
    (checked : checkPoints key = true)
    (member : a ∈ key.circuit.airs) (row : ActiveRow route a params r out events)
    (selected : route.air ∈ [201, 202, 203, 204]) :
    ((59, [0, 0, Point.rank route.air r, Point.rank route.air r]), (1 : F)) ∈ events := by
  have guard := List.all_eq_true.mp checked a member
  have routeId : [201, 202, 203, 204].contains a.id = true :=
    List.contains_iff_mem.mpr (row.airId.symm ▸ selected)
  have registered : pointSpan a.id ∈ a.interactions := by
    simpa only [routeId, Bool.not_true, Bool.false_or, List.contains_iff_mem] using guard
  have gate : route.gateCol = 0 := by
    have gates : routes.all (fun s =>
        !([201, 202, 203, 204].contains s.air) || s.gateCol == 0) = true := by decide
    have h := List.all_eq_true.mp gates route row.listed
    simpa only [row.airId ▸ routeId, Bool.not_true, Bool.false_or, beq_iff_eq] using h
  have live := row.live
  rw [gate] at live
  have sent := row.included _ (L.row_emit row.accepted registered)
  by_cases ax : route.air = 201 <;>
    simpa only [emit, pointSpan, row.airId, Point.rank, Point.Axiom.parentRank, Ranks.parentRank,
      ite_true, ite_false, ax, List.map_cons, List.map_nil, total, live] using sent

end VLean.K.History.Completed
