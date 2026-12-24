import Proof.K.Judgment.Rule

/-! The standalone `red-delta` row in the exported K circuit (AIR 165). -/

set_option autoImplicit false
namespace VLean.K.Judgment.Delta

open Swirl Expressions JudgmentRouting
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

private def natOpRequest : Interaction := ⟨147, [c 1, k 0, k 0], c 0, 1⟩

private def deltaRoute : Route := ⟨165, 20, 20, [c 25, c 34, c 70], 81, .standalone 0⟩

def layout : Rule.Layout where
  air := 165
  left := 25
  right := 34
  rank := 70
  reads := [
    .request 7 (List.range' 1 24) (c 0),
    Rule.record 46,
    Rule.record 61,
    .request 6 (List.range' 55 6) (c 0),
    equalWhen 0 26 (k 3),
    equalWhen 0 27 (c 1),
    equalWhen 0 28 (c 55),
    equalWhen 0 59 (c 43),
    .request 25 [1, 61, 75] (c 0),
    Rule.smaller 70 75,
    .request 24 [1, 43, 46, 78] (c 0),
    Rule.smaller 70 78,
    equalWhen 0 75 (c 78),
    .request 109 [61, 55, 34] (c 0)]
  inst := [natOpRequest]

def checkRow (key : OracleCircuit) : Bool :=
  layout.matches key && (key.circuit.airs[165]?).any fun a =>
    decide (a.interactions[deltaRoute.register]? = some deltaRoute.provider)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {traces : List (Option Trace)} {events : List Event} {r : Frame}

/-- Both declaration requests have slot column 1. The equality of their rank
columns follows from the exported gated equation, on the very row issuing them. -/
theorem declaration_requests (h : Rule.Active layout params events r) :
    ((24, [cell r.cur 1, cell r.cur 43, cell r.cur 46, cell r.cur 78]), (1 : F)) ∈ events ∧
    ((25, [cell r.cur 1, cell r.cur 61, cell r.cur 78]), (1 : F)) ∈ events := by
  have sameRank : cell r.cur 75 = cell r.cur 78 :=
    h.col (v := c 78) (by decide)
  have valueReq := h.checked.requestAt (bus := 25) (cols := [1, 61, 75]) (gate := c 0)
    (by decide) h.checked.live
  exact ⟨h.checked.requestAt (bus := 24) (cols := [1, 43, 46, 78]) (gate := c 0)
    (by decide) h.checked.live, by simpa only [List.map_cons, List.map_nil, sameRank] using valueReq⟩

theorem natOp_request (h : Rule.Active layout params events r) :
    ((147, [cell r.cur 1, 0, 0]), (1 : F)) ∈ events := by
  simpa only [emit, natOpRequest, List.map_cons, List.map_nil, total, h.checked.live] using
    h.extra natOpRequest (by decide)

theorem of_provider {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (inventory : checkRow key = true) (routing : Routing key params pvs traces events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 165) :
    let r := frameAt trace pv j
    Rule.Active layout params events r ∧ cell r.cur 25 = x ∧ cell r.cur 34 = y ∧
      cell r.cur 70 = rank := by
  exact Rule.of_provider (l := layout) (Bool.and_eq_true_iff.mp inventory).1 routing
    provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 165) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [deltaRoute] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)

end VLean.K.Judgment.Delta
