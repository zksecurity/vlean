import Proof.K.Judgment.Equality.Premises

/-! Term interpretation of the DefEq reduction providers, AIR 172. The
subject reduces, and either the reduct is compared with the other side or
the two coincide and the other side has a Shape guard. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below)
open Expressions (Batch)

/-- Either provider of AIR 172 gives the conversion of its message in the
requested mode. The reduction and the optional comparison are routed to
provider rows of strictly smaller rank. The Shape guard is read where the
comparison is omitted. -/
theorem defeq_of_red {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {trace : Trace} {pv : Array F} {j : Nat} {out events : List Event} {x y k : F}
    {mode : Bool} {d : Reading} {Γ : Context}
    (batch : Batch key params pvs heights traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (inventory : checkEquality key = true)
    (store : ReadsTerms d events) (guards : ShapeGuards d Γ events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 172)
    (ih : Below key params pvs traces events d Γ k.val) :
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode := by
  obtain ⟨active, rfl, rfl, rfl, strict, strictGate, allowed⟩ :=
    opened inventory (rule := red) (.tail _ (.head _)) provider air
  have step := active.red batch routing ranks ih (gate := 0) (left := 1) (right := 10)
    (child := 37) (low := 38) (high := 39) (by decide) (.head _) active.live
  have output : DefEqOutput (d.expr (cell (frameAt trace pv j).cur 1))
      (d.expr (cell (frameAt trace pv j).cur 19)) strict mode :=
    ⟨active.closed store (start := 1) (by decide) (by decide),
      active.closed store (start := 19) (by decide) (by decide), allowed⟩
  rcases active.gate (left := 10) (right := 19) (indicator := 40) (gate := 42) (by decide) with
    on | ⟨off, same⟩
  · have tail := active.defeq batch routing ranks ih (gate := 42) (left := 10) (right := 19)
      (child := 43) (low := 44) (high := 45) (by decide) (.tail _ (.head _)) strictGate on
    exact base (.defeq_red _ _ _ strict mode true step (fun _ => tail)
      (fun absent => nomatch absent) (fun absent => nomatch absent) output)
  · have terminal := active.shape guards (col := 19)
      (count := .add (.cur 0) (.mul (.cur 42) (.lit (-1)))) (by decide)
      (by simp only [total, active.live, off]; decide)
    exact base (.defeq_red _ _ _ strict mode false step (fun present => nomatch present)
      (fun _ => congrArg d.expr same) (fun _ => terminal) output)

#print axioms defeq_of_red

end VLean.K.Judgment.Equality
