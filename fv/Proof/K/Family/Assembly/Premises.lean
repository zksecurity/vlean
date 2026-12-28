import Proof.K.Family.Assembly.Counts

/-! Every premise of the constructor rule at one row of a sealed block.

`ConstructorRow` collects what the block supplies for one constructor row:
`Constructor.Premises` for the decoded block, the declaration and the shared
syntax that the row names, and its position. It holds for a block of any
number of members, so it serves the mutual rule and the rules of one member.
The staged judgments and the annotations are the only premises that are not
derived. They are read at the bounds that the seal stores, in any two
contexts. -/

set_option autoImplicit false
namespace VLean.K.Family.Assembly
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Seal (Row valuesAt ctorContext familyContext)
open Member (Support)
open Constructor (Declares Shares Annotated)
open Decoded (block member constructor layout memberLayout)

/-- The checks of the exported key that the assembly relies on. -/
structure Checks (key : OracleCircuit) : Prop where
  seal_ : Seal.checkInventory key = true
  member : Member.checkInventory key = true
  applied : Decoded.checkApplied key = true
  constructor : Constructor.Checks key
  visibility : Visibility.checkInventory key = true

theorem Checks.members {key : OracleCircuit} (checks : Checks key) : Member.Checks key :=
  ⟨checks.member, checks.constructor.tele, checks.constructor.helpers, checks.constructor.grouped,
    checks.constructor.levelParams, checks.constructor.judgments⟩

theorem Checks.visible {key : OracleCircuit} (checks : Checks key) : Visibility.Checks key :=
  .of_inventory checks.constructor.judgments checks.visibility checks.constructor.fields
    checks.constructor.predicates checks.constructor.helpers

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {labels : Nat → ConLeche.Name} {r : Frame} {es : List Seal.Entry}
  {e : Seal.Entry} {i j j' : Nat} {k : Frame}
  {rest : Seal.Entry → Nat × Frame → MutualConstructorLayout}
  {annotations : Nat → Option Nat} {ΓF ΓR : Context}

/-- The premises of the constructor rule at a row with the context of the
member `i` of a sealed block. -/
theorem premises_of_row (checks : Checks key)
    (sup : Support key params pvs heights traces events d) (injective : Function.Injective d.slot)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e)
    (own : Row key params pvs traces events Seal.ctor j' k)
    (same : valuesAt k ctorContext = valuesAt e.row.2 familyContext)
    (annotated : Annotated params traces events d annotations (cell r.cur 74).val)
    (formers : Point.Below key params pvs traces events (d.reading traces) ΓF
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces) ΓR (cell r.cur 90).val) :
    Constructor.Premises key params pvs traces events d annotations ΓF ΓR
      (block d traces labels r es) k := by
  have ctx := rowContext sealed.rows at_ same
  refine ⟨?_, countsUniverses sup injective sealed, ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩
  · rw [ctx.types, ctx.recursors, ctx.universes]
    exact keyed sup checks.member sealed
  · rw [ctx.types, ctx.recursors, ctx.params, ctx.universes, ctx.prefixVars, ctx.motives]
    exact countsIndices sup checks.seal_ checks.member checks.applied row sealed
  · intro m found
    rw [ctx.index, (sealed.rows.entry at_).2.1, Decoded.member_at at_] at found
    rw [← Option.some.inj found, ctx.numIndices]
    exact numIndices_read sup checks.member sealed at_
  · rw [ctx.ready]
    exact formers
  · rw [ctx.rank]
    exact entries
  · rw [ctx.ready]
    exact annotated
  · exact Visibility.visible_of_row checks.visible sup.tele.store
      (active_visible checks.visibility sup.tele.store.batch own)

/-- What the sealed block supplies for one constructor row: the row `k` with
the context of the member `i`, whose data the entry `e` holds. -/
structure ConstructorRow (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (events : List Event) (d : Decoders)
    (annotations : Nat → Option Nat) (ΓF ΓR : Context) (labels : Nat → ConLeche.Name)
    (rest : Seal.Entry → Nat × Frame → MutualConstructorLayout) (r : Frame) (es : List Seal.Entry)
    (e : Seal.Entry) (i : Nat) (k : Frame) : Prop where
  live : Active params events Constructor.ctorRow k
  premises : Constructor.Premises key params pvs traces events d annotations ΓF ΓR
    (block d traces labels r es) k
  declares : Declares d traces k (constructor d traces labels k)
  shares : Shares d traces k (layout d traces rest r es)
  position : (cell k.cur 148).val = i
  member : (block d traces labels r es).members[i]? = some (member d traces labels e)
  motive : readExpr d traces (cell k.cur 250) = (memberLayout d traces rest e).motive
  /-- The row's array of motives has one entry for each member. -/
  motives : (Arrays.readArray d traces (cell k.cur 259)).length =
    (block d traces labels r es).members.length
  /-- The variables of the prefix are ordered, and it has the published length. -/
  ordered : LocalsAfter (Arrays.readArray d traces (cell k.cur 286)) 0
  prefixLength : (Arrays.readArray d traces (cell k.cur 286)).length =
    (block d traces labels r es).recPrefix
  /-- The first minor premise of the member comes after those of the members before it. -/
  offset : (cell k.cur 269).val =
    (((layout d traces rest r es).members.take i).map fun ml => ml.ctors.length).sum

/-- **One constructor row of a sealed block**, for any active row with the
context of one of its members. -/
theorem constructor_row (checks : Checks key)
    (sup : Support key params pvs heights traces events d) (injective : Function.Injective d.slot)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e)
    (own : Row key params pvs traces events Seal.ctor j' k)
    (same : valuesAt k ctorContext = valuesAt e.row.2 familyContext)
    (annotated : Annotated params traces events d annotations (cell r.cur 74).val)
    (formers : Point.Below key params pvs traces events (d.reading traces) ΓF
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces) ΓR (cell r.cur 90).val) :
    ConstructorRow key params pvs traces events d annotations ΓF ΓR labels rest r es e i k := by
  have ctx := rowContext sealed.rows at_ same
  have motives := Decoded.motives_read (rest := rest) sup checks.member sealed
  have prefixVars := Decoded.prefixVars_read (rest := rest) sup row checks.member sealed
  exact {
    live := active_ctor checks.constructor.rows sup.tele.store.batch own
    premises := premises_of_row checks sup injective row sealed at_ own same annotated formers entries
    declares := ⟨rfl, rfl, rfl, rfl⟩
    shares := ⟨by rw [ctx.params]; rfl, by rw [ctx.prefixVars, prefixVars],
      by rw [ctx.motives, motives], by rw [ctx.level]; rfl⟩
    position := by rw [ctx.index, (sealed.rows.entry at_).2.1]
    member := Decoded.member_at at_
    motive := by
      rw [ctx.motive]
      exact Member.motive_read sup
        (Decoded.active checks.member sup.tele.store.batch (sealed.rows.entry at_).1)
    motives := by
      rw [ctx.motives, ← motives, MutualLayout.motives, List.length_map]
      exact Decoded.member_count
    ordered := by
      rw [ctx.prefixVars, ← prefixVars]
      exact Decoded.prefix_ordered sup row checks.member sealed
    prefixLength := by
      rw [ctx.prefixVars, ← prefixVars]
      exact Decoded.prefix_length
    offset := by
      rw [ctx.offset]
      exact Decoded.offset_eq sup sealed at_ }

/-- The same for the constructor `n` that the block lists for a member. The
row's position in the chain is `n`. -/
theorem listed_row (checks : Checks key)
    (sup : Support key params pvs heights traces events d) (injective : Function.Injective d.slot)
    (row : Row key params pvs traces events Seal.group j r)
    (sealed : Seal.Block key params pvs d traces events r es) (at_ : es[i]? = some e)
    {n : Nat} {x : Nat × Frame} (listed : e.ctors[n]? = some x)
    (annotated : Annotated params traces events d annotations (cell r.cur 74).val)
    (formers : Point.Below key params pvs traces events (d.reading traces) ΓF
      ((cell r.cur 74).val + 1))
    (entries : Point.Below key params pvs traces events (d.reading traces) ΓR (cell r.cur 90).val) :
    ConstructorRow key params pvs traces events d annotations ΓF ΓR labels rest r es e i x.2 ∧
      (cell x.2.cur 163).val = n ∧
      (member d traces labels e).ctors[n]? = some (constructor d traces labels x.2) := by
  obtain ⟨own, ordinal, same⟩ := (sealed.rows.constructors e (List.mem_of_getElem? at_)).row listed
  exact ⟨constructor_row checks sup injective row sealed at_ own same annotated formers entries,
    ordinal, by simp [member, listed]⟩

end VLean.K.Family.Assembly
