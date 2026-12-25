import Proof.K.Judgment.Arithmetic.Comparison
import Proof.K.Judgment.Arithmetic.Difference
import Proof.K.Judgment.Arithmetic.Product
import Proof.K.Judgment.Arithmetic.Enabled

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

/-- The Red cases of AIRs 221, 222 and 223 in any context, from the address
reads of the implicit primitives that the route uses. -/
theorem red_arithmetic_of_pins {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F}
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : RowReads params d Γ.1 traces events)
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 221 ∨ route.air = 222 ∨ route.air = 223)
    (implicit : ImplicitPins params d Γ.1 events (Used route))
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  rcases selected with air | air | air
  · exact red_comparison_row store literals ranks levels reads inventory routing decl provider air
      implicit ih
  · exact red_difference_row store literals ranks levels reads inventory routing decl provider
      air implicit ih
  · exact red_product_row store literals ranks levels reads inventory routing decl provider air ih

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
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) :=
  red_arithmetic_of_pins store literals ranks levels reads.row inventory routing decl provider
    selected (reads.implicit _) ih

/-- `red_arithmetic_row` with the implicit primitive addresses masked. The
reads are about the original context. Each implicit address that the row
observes is enabled by the row's own empty AxiomSet read, at the rank of a
ConstType premise below the conclusion. The rows compare that digest with
the positive parameters of the empty set, so the proof does not use the
negative ones that `EmptySigned` describes. -/
theorem red_arithmetic_masked {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y rank : F} {allow : Nat → Bool}
    (store : Store key params pvs heights traces events d)
    (literals : Literals.checkInventory key = true)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (reads : Reads params d Γ.1 traces events)
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (decl : Constants.ReadsConstType key params pvs traces events d (masked Γ allow) rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 221 ∨ route.air = 222 ∨ route.air = 223)
    (ih : Point.Below key params pvs traces events (d.reading traces) (masked Γ allow) rank.val)
    (eligible : Eligible params events d allow rank.val)
    (_signed : AxiomSets.Union.EmptySigned params)
    (types : Slot.checkTypes key = true)
    (empties : checkImplicit key = true) :
    Red (masked Γ allow).1 (masked Γ allow).2 ((d.reading traces).expr x)
      ((d.reading traces).expr y) :=
  red_arithmetic_of_pins store literals ranks levels reads.row.masked inventory routing decl
    provider selected (reads.implicit_masked (enabled_of_provider store.batch ranks types
      inventory empties routing provider eligible)) ih

end VLean.K.Judgment.Arithmetic
