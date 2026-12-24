import Proof.K.Judgment.Arithmetic.Comparison
import Proof.K.Judgment.Arithmetic.Difference
import Proof.K.Judgment.Arithmetic.Product

/-! The Red cases of the natural arithmetic groups of the exported K
circuit: AIR 221 (`group-natural-comparison`), AIR 222
(`group-natural-difference`) and AIR 223 (`group-natural-product`).

`checkInventory` is the guard for the layout of the members, and the
routes of `JudgmentRouting.routes` select the member of a provider row.
`Reads` isolates what the unit side lookups of these rows state. The
reductions of the operands come from the judgments below the rank of the
conclusion. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- The Red cases of AIRs 221, 222 and 223: every Red provider row of the
three natural arithmetic groups. -/
theorem red_arithmetic_row {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Reads params d Γ.1 traces events)
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 221 ∨ route.air = 222 ∨ route.air = 223)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  rcases selected with air | air | air
  · exact red_comparison_row store literals ranks levels reads inventory routing decl provider air
      ih
  · exact red_difference_row store literals ranks levels reads inventory routing decl provider
      air ih
  · exact red_product_row store literals ranks levels reads inventory routing decl provider air ih

end VLean.K.Judgment.Arithmetic
