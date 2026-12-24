import Proof.K.Judgment.Equality.Premises

/-! Term interpretation of the DefEq application providers, AIR 173. Both
operands are application records. Functions and arguments are compared
unless their identifiers agree, and both operands have a Shape guard. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below)
open Expressions (Batch)

/-- Either provider of AIR 173 gives the conversion of its message in the
requested mode. Each requested comparison is routed to a provider row of
strictly smaller rank. -/
theorem defeq_of_app {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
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
    (air : route.air = 173)
    (ih : Below key params pvs traces events d Γ k.val) :
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode := by
  obtain ⟨active, rfl, rfl, rfl, strict, strictGate, allowed⟩ :=
    opened inventory (rule := app) (.tail _ (.tail _ (.head _))) provider air
  have leftClosed := active.closed store (start := 1) (by decide) (by decide)
  have rightClosed := active.closed store (start := 10) (by decide) (by decide)
  have leftShape := active.shape guards (col := 1) (count := .cur 0) (by decide) active.live
  have rightShape := active.shape guards (col := 10) (count := .cur 0) (by decide) active.live
  have leftApp := active.app store (start := 1) (function := 19) (argument := 40)
    (by decide) (by decide) (by decide) (by decide)
  have rightApp := active.app store (start := 10) (function := 28) (argument := 49)
    (by decide) (by decide) (by decide) (by decide)
  have functions := active.unlessSame batch routing ranks ih (gate := 66) (left := 19)
    (right := 28) (indicator := 64) (child := 67) (low := 68) (high := 69)
    (by decide) (by decide) (.head _) strictGate
  have arguments := active.unlessSame batch routing ranks ih (gate := 72) (left := 40)
    (right := 49) (indicator := 70) (child := 73) (low := 74) (high := 75)
    (by decide) (by decide) (.tail _ (.head _)) strictGate
  rw [leftApp] at leftClosed leftShape
  rw [rightApp] at rightClosed rightShape
  have congruence := base (Γ := Γ) (.defeq_app _ _ _ _ strict mode functions arguments
    leftShape rightShape ⟨leftClosed, rightClosed, allowed⟩)
  rw [← leftApp, ← rightApp] at congruence
  exact congruence

#print axioms defeq_of_app

end VLean.K.Judgment.Equality
