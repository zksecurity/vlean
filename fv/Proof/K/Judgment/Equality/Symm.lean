import Proof.K.Judgment.Equality.Premises

/-! Term interpretation of the DefEq symmetry providers, AIR 171. The row
requests the reversed comparison in the mode of its strict gate. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below)
open Expressions (Batch)

/-- Either provider of AIR 171 gives the conversion of its message in the
requested mode. The reversed premise is routed to a provider row of
strictly smaller rank, where the induction hypothesis applies. -/
theorem defeq_of_symm {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {trace : Trace} {pv : Array F} {j : Nat} {out events : List Event} {x y k : F}
    {mode : Bool} {d : Reading} {Γ : Context}
    (batch : Batch key params pvs heights traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranks : Ranks.checkProviderInventory key = true)
    (inventory : checkEquality key = true)
    (store : ReadsTerms d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 171)
    (ih : Below key params pvs traces events d Γ k.val) :
    DefEq Γ.1 Γ.2 (d.expr x) (d.expr y) mode := by
  obtain ⟨active, rfl, rfl, rfl, strict, strictGate, allowed⟩ :=
    opened inventory (rule := symm) (.head _) provider air
  have reverse := active.defeq batch routing ranks ih (gate := 0) (left := 10) (right := 1)
    (child := 28) (low := 29) (high := 30) (by decide) (.head _) strictGate active.live
  exact base (.defeq_symm _ _ strict mode reverse
    ⟨active.closed store (start := 1) (by decide) (by decide),
      active.closed store (start := 10) (by decide) (by decide), allowed⟩)

#print axioms defeq_of_symm

end VLean.K.Judgment.Equality
