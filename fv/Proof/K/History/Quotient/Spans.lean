import Proof.K.Point.Quotient.Rows

/-! AIR 211 requests a singleton AdmissionSpan at the rank of each
quotient declaration, so no staged family can be incomplete there. This is
the call to `point_admission` in rule/quotient.rs::quotient_admission. -/

set_option autoImplicit false
namespace VLean.K.History.Quotient
open Swirl ExportCore
open Point.Quotient (admissionRoute parentRank rankColumn)

private def span (i : Fin 4) : Interaction :=
  let rank := Swirl.Expr.cur (rankColumn i)
  ⟨59, [.lit 0, .lit 0, rank, rank], .cur i.val, 1⟩

def checkSpans (key : OracleCircuit) : Bool :=
  key.circuit.airs.any (fun a => a.id == 211) &&
    key.circuit.airs.all fun a => a.id != 211 ||
      ([0, 1, 2, 3] : List (Fin 4)).all fun i => a.interactions.contains (span i)

/-- Drop the span request of one selector. -/
def dropSpan (key : OracleCircuit) (i : Fin 4) : OracleCircuit :=
  { key with circuit := { key.circuit with airs := key.circuit.airs.map fun a =>
    if a.id == 211 then { a with interactions := a.interactions.filter (· != span i) } else a } }

theorem span_request {key : OracleCircuit} {params : Array F} {events out : List Event}
    {a : Air} {r : Frame} {i : Fin 4} (checked : checkSpans key = true)
    (member : a ∈ key.circuit.airs)
    (active : ActiveRow (admissionRoute i) a params r out events) :
    ((59, [0, 0, parentRank i r, parentRank i r]), (1 : F)) ∈ events := by
  have guard := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 a member
  have id : a.id = 211 := active.airId
  simp only [id, bne_self_eq_false, Bool.false_or] at guard
  have registered := List.contains_iff_mem.mp
    (List.all_eq_true.mp guard i (by fin_cases i <;> decide))
  have live : cell r.cur i.val = 1 := active.live
  have sent := active.included _ (L.row_emit active.accepted registered)
  simpa only [emit, span, parentRank, List.map_cons, List.map_nil, total, live] using sent

end VLean.K.History.Quotient
