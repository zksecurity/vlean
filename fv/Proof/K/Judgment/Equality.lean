import Proof.K.Judgment.Equality.Symm
import Proof.K.Judgment.Equality.Red
import Proof.K.Judgment.Equality.App
import Proof.K.Judgment.Equality.Sort
import Proof.K.Judgment.Equality.Reading
import Proof.K.Judgment.Equality.Binding
import Proof.K.Judgment.Equality.Constant

/-! Term interpretation of DefEq rule providers in the exported K circuit.

Each theorem takes a routed provider row and the induction hypothesis at
the natural rank of its message, and concludes the original conversion
judgment in the requested mode. Both provider registers of an AIR are
covered: mode zero under the row gate and mode one under the strict gate.

| AIR | rule | theorem | routed premises | other reads |
| --- | --- | --- | --- | --- |
| 171 | `defeq_symm` | `defeq_of_symm` | DefEq | |
| 172 | `defeq_red` | `defeq_of_red` | Red, optional DefEq | Shape |
| 173 | `defeq_app` | `defeq_of_app` | two optional DefEq | Shape, twice |
| 174, 175 | `defeq_lam`, `defeq_pi` | `defeq_of_binder` | optional DefEq, Check for different lambda bodies | Inst, arrays |
| 176 | `defeq_sort` | `defeq_of_sort` | none | level normalization, twice |
| 177 | `defeq_const` | `defeq_of_const` | none | slot kind and universe array comparison |

A routed premise is a unit request on bus 18, 20 or 21. `routed` gives its
provider row and a 28-bit rank, and `Active.child_lt` places that rank
strictly below the rank of the requesting row, so the hypothesis is used
only at smaller ranks. An omitted optional premise has equal identifiers.

Expression records are read through `ReadsTerms`, which a checked batch
satisfies by `Expressions.Batch.readsTerms`. Two unranked buses are not
judgments of the induction hypothesis and enter as `ShapeGuards` (bus 154,
provided by AIR 236) and `LevelNorms` (bus 142, provided by AIR 229). Both
constrain only requests that are issued. Neither is derived here.

The other DefEq rule AIRs read further stores or judgments outside the
hypothesis: 178 to 180, 197 and 200 (Infer or Normal), and the grouped
providers of AIRs 233 and 234. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality

open Swirl Core Core.Families JudgmentRouting
open Point (Reading Below)
open Expressions (Batch)

/-- The rule AIRs interpreted in this module. -/
def solved : List Nat := [171, 172, 173, 176, 174, 175, 177]

/-- Every DefEq provider on a solved AIR, in the shape that the rank
induction consumes. -/
theorem defeq_of_rule {key : OracleCircuit} {route : Route} {a : Air} {params : Array F}
    {pvs : List (Array F)} {heights : List (Option Nat)} {traces : List (Option Trace)}
    {trace : Trace} {pv : Array F} {j : Nat} {out events : List Event} {x y k : F}
    {mode : Bool} {d : Expressions.Decoders} {Γ : Context}
    (localStore : Application.Store key params pvs heights traces events d)
    (inst : Application.ReadsInst d traces events)
    (routing : JudgmentRouting.checkInventory key = true)
    (ranked : Routing key params pvs traces events)
    (inventory : checkEquality key = true)
    (store : ReadsTerms (d.reading traces) events) (guards : ShapeGuards (d.reading traces) Γ events)
    (norms : LevelNorms (d.reading traces) events)
    (levelEq : Arrays.Equality.checkInventory key = true)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (kinds : SlotKinds Γ.1 d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air ∈ solved)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) mode := by
  have batch := localStore.batch
  have ranks := ranked.ranks
  simp only [solved, List.mem_cons, List.not_mem_nil, or_false] at air
  rcases air with air | air | air | air | air | air | air
  · exact defeq_of_symm batch routing ranks inventory store provider air ih
  · exact defeq_of_red batch routing ranks inventory store guards provider air ih
  · exact defeq_of_app batch routing ranks inventory store guards provider air ih
  · exact defeq_of_sort Γ inventory store norms provider air

  · exact defeq_of_binder (lam := true) inventory routing ranked localStore store inst provider air ih
  · exact defeq_of_binder (lam := false) inventory routing ranked localStore store inst provider air ih
  · exact defeq_of_const inventory levelEq localStore store arrays norms kinds provider air

/-- The three reading hypotheses hold together on a nonempty store: a sort
record at identifier 7, its application to itself at identifier 9, a Shape
request for the sort and a normalization request for level zero. -/
example : ∃ (d : Reading) (events : List Event),
    ReadsTerms d events ∧ ShapeGuards d Admission.empty events ∧ LevelNorms d events ∧
      d.expr 9 = .app (d.expr 7) (d.expr 7) ∧
      ((154, [7]), (1 : F)) ∈ events ∧ ((142, [0, 0]), (1 : F)) ∈ events := by
  refine ⟨⟨fun i => if i = 9 then .app (.sort .zero) (.sort .zero) else .sort .zero,
      fun _ => .zero, fun _ => 0⟩,
    [((3, [7, 2, 0, 0, 0, 0, 0, 1, 0]), 1), ((3, [9, 4, 7, 7, 0, 0, 0, 1, 0]), 1),
      ((154, [7]), 1), ((142, [0, 0]), 1)], ⟨?_, ?_, ?_⟩, ?_, ?_, rfl, by decide, by decide⟩
  · intro i tag x y z l f p a sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
      and_true] at sent
    rcases sent with ⟨_, rfl, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _, _, _, _, rfl, _⟩ |
      ⟨bus, _⟩ | ⟨bus, _⟩
    · rfl
    · rfl
    · exact absurd bus (by decide)
    · exact absurd bus (by decide)
  · intro i x y z l f p a sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
      and_true] at sent
    rcases sent with ⟨_, _, tag, _⟩ | ⟨_, rfl, _, rfl, rfl, _⟩ | ⟨bus, _⟩ | ⟨bus, _⟩
    · exact absurd tag (by decide)
    · rfl
    · exact absurd bus (by decide)
    · exact absurd bus (by decide)
  · intro i x y z l f p a sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
      and_true] at sent
    rcases sent with ⟨_, rfl, _, rfl, _⟩ | ⟨_, _, tag, _⟩ | ⟨bus, _⟩ | ⟨bus, _⟩
    · rfl
    · exact absurd tag (by decide)
    · exact absurd bus (by decide)
    · exact absurd bus (by decide)
  · intro x sent
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.cons.injEq,
      and_true] at sent
    rcases sent with ⟨bus, _⟩ | ⟨bus, _⟩ | ⟨_, rfl⟩ | ⟨bus, _⟩
    · exact absurd bus (by decide)
    · exact absurd bus (by decide)
    · exact .shape_other _ (.sort .zero) [] (.spine_head _ (fun _ _ eq => nomatch eq)) trivial
    · exact absurd bus (by decide)
  · intro u n _
    exact .lnorm_atom _ .zero 0 (.loffset_base _ (fun _ eq => nomatch eq)) (.inl rfl)

end VLean.K.Judgment.Equality
