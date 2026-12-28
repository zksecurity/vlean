import Proof.K.Judgment.StructureEq.Struct
import Proof.K.Judgment.StructureEq.Unit
import Proof.K.Judgment.Equality
import Proof.K.Judgment.Conversion

/-! Term interpretation of the structure and unit comparison AIRs in both
DefEq modes.

Each theorem takes a routed provider row and the induction hypothesis at
the natural rank of its message, and concludes the original conversion
judgment in the requested mode. Both provider registers of an AIR are
covered: mode zero under the row gate and mode one under the strict gate.

| AIR | rule | theorem | routed premises | helper requests |
| --- | --- | --- | --- | --- |
| 197 | `defeq_struct` | `defeq_of_struct` | two Infer, optional Red, optional DefEq | Spine, Concat, level array comparison, ParameterPairs, EtaFields, two Normal |
| 200 | `defeq_unit` | `defeq_of_unit` | two Infer, optional Red, gated Check, optional DefEq | Spine, two Normal |

Check, Infer, Red and DefEq requests use `Point.Below` at a strictly
smaller rank, and Normal requests use `Normal.Below` at a strictly smaller
rank. The ParameterPairs bus 156 and the EtaFields bus 89 are interpreted
here from their provider rows, AIRs 181, 182, 195 and 196, by induction on
the requested rank: `readsParameterPairs` and `readsEtaFields`. Spine and
Concat requests are interpreted by `Spine.readsSpine` and
`Stuck.readsConcat`, and the comparison of universe arguments by
`Arrays.Equality.eq_of_request`.

The declaration requests remain a hypothesis, `Projection.Lookups`, on
the unit requests that the two rows send: the universe count in the slot
record of the inductive, the constructor parent on bus 86, and the ranked
buses 84 and 85. The ranked ones receive their matched provider and the
induction hypothesis below the requested rank. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StructureEq

open Swirl Core Core.Families JudgmentRouting Expressions
open Point (Below)
open Application (Store)

/-- The structure comparison AIRs interpreted by `defeq_of_rule`. -/
def solved : List Nat := [197, 200]

/-- The interpreted AIRs are those of the checked rule layouts. -/
theorem solved_eq : solved = rules.map (·.header.air) := by decide

/-- Both AIRs are among the DefEq providers that `Judgment.Remaining`
leaves open: neither is the import AIR nor an AIR of the equality or
conversion rule sets. -/
theorem solved_remaining {air : Nat} (mem : air ∈ solved) :
    air ≠ 42 ∧ air ∉ Equality.solved ∧ air ∉ Conversion.solved := by
  simp only [solved, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> decide

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}

/-- Every DefEq provider on these AIRs, in the form consumed by the
simultaneous judgment induction. -/
theorem defeq_of_rule {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat}
    {out : List Event} {x y k : F} {mode : Bool}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : Equality.ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (slots : Equality.SlotKinds Γ.1 d events)
    (spines : Spine.checkInventory key = true)
    (concat : Stuck.checkConcat key = true)
    (levelRows : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelNorms : Equality.LevelNorms (d.reading traces) events)
    (lookups : Projection.Lookups key params pvs traces events d Γ k.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air ∈ solved)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  simp only [solved, List.mem_cons, List.not_mem_nil, or_false] at air
  rcases air with structAir | unitAir
  · exact defeq_of_struct inventory routing store terms normalRows norms slots
      (Spine.readsSpine store spines) (Stuck.readsConcat store concat) levelRows arrays
      levelNorms lookups provider structAir ih
  · exact defeq_of_unit inventory routing store terms normalRows norms slots
      (Spine.readsSpine store spines) arrays lookups provider unitAir ih

/-- The DefEq arm of `Judgment.Remaining` at the AIRs of `solved`, with
the same binders. The Normal arm of the induction below the limit covers
the two Normal requests of each row. -/
theorem remaining_defeq {limit : Nat}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : Equality.ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (norms : Normal.Below (d.reading traces) Γ events limit)
    (slots : Equality.SlotKinds Γ.1 d events)
    (spines : Spine.checkInventory key = true)
    (concat : Stuck.checkConcat key = true)
    (levelRows : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (levelNorms : Equality.LevelNorms (d.reading traces) events)
    (lookups : Projection.Lookups key params pvs traces events d Γ limit) :
    ∀ {x y k : F} {mode : Bool} {route : Route} {a : Air} {trace : Trace} {pv : Array F}
      {j : Nat} {out : List Event},
      k.val < limit → Below key params pvs traces events (d.reading traces) Γ k.val →
      ProviderRow key route a params pvs traces trace pv j out events 21
        [x, y, if mode then 1 else 0, k] →
      route.air ∈ solved →
      DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  intro x y k mode route a trace pv j out lt ih provider air
  exact defeq_of_rule inventory routing store terms normalRows (norms.mono lt.le) slots spines
    concat levelRows arrays levelNorms (lookups.mono lt.le) provider air ih

/-- The array at identifier zero is empty in every batch: a snoc entry
reads a strictly smaller identifier. -/
private theorem readArray_zero (d : Decoders) (traces : List (Option Trace)) :
    Arrays.readArray d traces 0 = [] := by
  have none : ¬ (cell (Arrays.Kind.expr.rowAt traces 0) 7 = 1 ∧
      (cell (Arrays.Kind.expr.rowAt traces 0) 8).val < (0 : F).val) :=
    fun both => Nat.not_lt_zero _ both.2
  unfold Arrays.readArray
  rw [Arrays.Kind.read]
  simp only [none, ite_false, List.map_nil]

/-- Pointwise comparison relates every array to itself. -/
private theorem pairs_refl {eq : VLean.Expr → VLean.Expr → Prop} (xs : List VLean.Expr) :
    Recursive.ParameterPairs eq xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (fun different => (different rfl).elim) ih

/-- The ParameterPairs interface admits a nonempty list of unit requests:
one at two empty arrays and one at the same array on both sides, at
distinct ranks. -/
example (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (d : Decoders) (Γ : Context) :
    ∃ events : List Event, ReadsParameterPairs key params pvs traces events d Γ ∧
      ((156, [0, 0, 3]), (1 : F)) ∈ events ∧ ((156, [7, 7, 5]), (1 : F)) ∈ events := by
  refine ⟨[((156, [0, 0, 3]), 1), ((156, [7, 7, 5]), 1)], ?_, by decide, by decide⟩
  intro xs ys rank sent _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
    and_true] at sent
  rcases sent with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩
  · rw [readArray_zero]
    exact .nil
  · exact pairs_refl _

/-- The EtaFields interface admits a nonempty list of unit requests, with
the exact flag off and on, at distinct ranks. -/
example (key : OracleCircuit) (params : Array F) (pvs : List (Array F))
    (traces : List (Option Trace)) (d : Decoders) (Γ : Context) :
    ∃ events : List Event, ReadsEtaFields key params pvs traces events d Γ ∧
      ((89, [4, 9, 0, 0, 3]), (1 : F)) ∈ events ∧ ((89, [4, 9, 0, 1, 6]), (1 : F)) ∈ events := by
  refine ⟨[((89, [4, 9, 0, 0, 3]), 1), ((89, [4, 9, 0, 1, 6]), 1)], ?_, by decide, by decide⟩
  intro ind a fields exact rank sent _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
    and_true] at sent
  rcases sent with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩
  all_goals
    rw [readArray_zero]
    exact .eta_fields_nil

end VLean.K.Judgment.StructureEq
