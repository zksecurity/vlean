import Proof.K.Family.Decoded
import Proof.K.Family.Constructor
import Proof.K.Family.Visibility

/-! A constructor row of a sealed block under every inventory that reads it.
The seal, the constructor rule and the visibility of fields each list some
constraints and requests of the same selector, so one selected row is active
for all of them. Its context on bus 70 is the context of its member row, and
through the member row the context of the seal. -/

set_option autoImplicit false
namespace VLean.K.Family.Assembly
open Swirl Core Core.Families
open Expressions hiding childDifference
open Judgment.Normal (Active)
open Seal (Row valuesAt ctorContext familyContext)

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {es : List Seal.Entry} {e : Seal.Entry} {i j : Nat} {k : Frame}

/-! ### One row, several inventories -/

/-- A selected row is active for every inventory of its AIR and selector that
the key matches. -/
theorem active_of_matches (batch : Batch key params pvs heights traces events)
    {m m' : LevelNorm.Member} (row : Row key params pvs traces events m j k)
    (matched : (key.circuit.airs[m'.air]?).any m'.matches = true) (air : m.air = m'.air)
    (selector : m.selector = m'.selector) : Active params events m' k := by
  obtain ⟨a, place⟩ := row.place
  obtain ⟨out, accepted, included⟩ := place.checked batch.evaluation
  rw [← air, place.1, Option.any_some] at matched
  exact ⟨selector ▸ row.active.live,
    fun mem => (row_total accepted).1 _ (LevelNorm.Member.zero_mem matched mem),
    fun mem => included _ (L.row_emit accepted (LevelNorm.Member.read_mem matched mem)),
    fun mem gate => (Range.split_of_row batch.bounds accepted included
      (LevelNorm.Member.split_mem matched mem) gate).2⟩

/-- A constructor row of the seal is a row of the constructor rule. -/
theorem active_ctor (checked : Constructor.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (row : Row key params pvs traces events Seal.ctor j k) :
    Active params events Constructor.ctorRow k :=
  active_of_matches batch row (Bool.and_eq_true_iff.mp checked).1 rfl rfl

/-- It is also a row of the rule that makes its fields visible. -/
theorem active_visible (checked : Visibility.checkInventory key = true)
    (batch : Batch key params pvs heights traces events)
    (row : Row key params pvs traces events Seal.ctor j k) :
    Active params events Visibility.constructor k :=
  active_of_matches batch row
    (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2 _
      (by simp [Visibility.chainMembers])) rfl rfl

/-! ### The context of the row -/

/-- The columns of the constructor row `k` that hold data of the seal `r` and
of the member row `m`. -/
structure RowContext (r m k : Frame) : Prop where
  types : cell k.cur 31 = cell r.cur 19
  recursors : cell k.cur 338 = cell r.cur 77
  params : cell k.cur 279 = cell r.cur 53
  universes : cell k.cur 409 = cell r.cur 84
  prefixVars : cell k.cur 286 = cell r.cur 60
  motives : cell k.cur 259 = cell r.cur 46
  level : cell k.cur 199 = cell r.cur 29
  ready : cell k.cur 317 = cell r.cur 74
  rank : cell k.cur 424 = cell r.cur 90
  index : cell k.cur 148 = cell m.cur 89
  motive : cell k.cur 250 = cell m.cur 166
  numIndices : cell k.cur 266 = cell m.cur 114
  offset : cell k.cur 269 = cell m.cur 216

theorem rowContext (rows : Seal.Rows key params pvs traces events r es) (at_ : es[i]? = some e)
    (same : valuesAt k ctorContext = valuesAt e.row.2 familyContext) : RowContext r e.row.2 k := by
  have outer := Decoded.shared_at rows at_
  have inner (n : Nat) := congrArg (fun l : List F => l[n]?) same
  exact ⟨(Option.some.inj (inner 0)).trans outer.types,
    (Option.some.inj (inner 1)).trans outer.recursors,
    (Option.some.inj (inner 2)).trans outer.params,
    (Option.some.inj (inner 3)).trans outer.universes,
    (Option.some.inj (inner 4)).trans outer.prefixVars,
    (Option.some.inj (inner 5)).trans outer.motives,
    (Option.some.inj (inner 17)).trans outer.level,
    (Option.some.inj (inner 20)).trans outer.ready,
    (Option.some.inj (inner 21)).trans outer.rank, Option.some.inj (inner 8),
    Option.some.inj (inner 14), Option.some.inj (inner 22), Option.some.inj (inner 9)⟩

end VLean.K.Family.Assembly
