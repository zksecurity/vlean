import Proof.K.Judgment.Induction
import Proof.K.Judgment.StringRules

/-! The cases of AIR 233 in the two open hooks of the judgment induction.
`Proof.K.Judgment.StringRules` does not import this module, so the
induction can import the dispatchers without a cycle. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {limit : Nat}

/-- `Remaining` from its cases off AIR 233. The four registers of the group
are discharged by `Group.red` and `Group.defeq`. -/
theorem remaining (g : Group key params pvs heights traces events d Γ limit)
    (red : ∀ {x y k : F} {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
      {out : List Event}, k.val < limit →
      Point.Below key params pvs traces events (d.reading traces) Γ k.val →
      Normal.StuckBelow (d.reading traces) Γ events k.val →
      ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, k] →
      route.air ∉ [40,162,163,164,165,169,170] → route.air ≠ 233 →
      Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y))
    (defeq : ∀ {x y k : F} {mode : Bool} {route : Route} {a : Air} {trace : Trace}
      {pv : Array F} {j : Nat} {out : List Event}, k.val < limit →
      Point.Below key params pvs traces events (d.reading traces) Γ k.val →
      ProviderRow key route a params pvs traces trace pv j out events 21
        [x, y, if mode then 1 else 0, k] →
      route.air ≠ 42 → route.air ∉ Equality.solved → route.air ∉ Conversion.solved →
      route.air ≠ 233 →
      DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode) :
    Remaining key params pvs traces events (d.reading traces) Γ limit where
  red := fun {_ _ _ route _ _ _ _ _} lt below stuck provider other => by
    by_cases selected : route.air = 233
    · exact g.red lt below provider selected
    · exact red lt below stuck provider other selected
  defeq := fun {_ _ _ _ route _ _ _ _ _} lt below provider imported supported converted => by
    by_cases selected : route.air = 233
    · exact g.defeq lt below provider selected
    · exact defeq lt below provider imported supported converted selected

end VLean.K.Judgment.StringRules
