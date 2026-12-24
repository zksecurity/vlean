import Proof.K.Judgment.Iota.Firing
import Proof.K.Judgment.Iota.K
import Proof.K.Judgment.Iota.Helpers

/-! The Red cases of AIRs 166, 167 and 168 in the simultaneous judgment
induction: `red-iota`, `red-iota-succ` and `red-iota-k`.

Each theorem takes the provider row of a Red request and the induction
hypotheses below its rank, and derives the Core reduction with the
`IotaStep` constructor of its row. Every premise of that constructor is
read from the row: the layouts in `Iota.Layout` are checked against the
exported circuit, and each judgment premise has a checked rank gap below
the row's rank.

Spine, Concat, Apps and PiTail are read from their own provider rows.
The unit reads without an interpretation are the fields of `ReadsRules`,
`ReadsFiring` and `ReadsNatSafe` in `Iota.Premises`, next to the reads of
`Stuck.ReadsDeclarations`, `Constants.ReadsLInstS`,
`Constants.ReadsConstType` and `Shape.ReadsNatOp` that other rows already
take. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Iota
open Swirl Core Core.Families Expressions JudgmentRouting
open Application (Store)
local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context}
  {route : Route} {a : Air} {trace : Trace} {pv : Array F} {j : Nat} {out : List Event}
  {x y rank : F}

/-- Collect the reads of the iota rows. The Spine, Concat, Apps and
PiTail readers come from their checked provider rows. -/
theorem Reads.of_inventory (store : Store key params pvs heights traces events d)
    (routing : Routing key params pvs traces events)
    (ranks : Constants.checkDeclarationRanks key = true)
    (levelArrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (spines : Spine.checkInventory key = true) (concat : Stuck.checkConcat key = true)
    (apps : checkApps key = true) (piTail : checkPiTail key = true)
    (decls : Stuck.ReadsDeclarations Γ d events)
    (linst : Constants.ReadsLInstS d traces events)
    (constType : Constants.ReadsConstType key params pvs traces events d Γ)
    (rules : ReadsRules Γ d traces events) :
    Reads key params pvs heights traces events d Γ :=
  ⟨store, routing, ranks, levelArrays, Spine.readsSpine store spines,
    Stuck.readsConcat store concat, readsApps store apps, readsPiTail store piTail, decls, linst,
    constType, rules⟩

private theorem layouts (inventory : checkInventory key = true) :
    ordinary.matches key = true ∧ successor.matches key = true ∧ kRule.matches key = true := by
  simp only [checkInventory, Cols.matches, Bool.and_eq_true] at inventory
  exact ⟨inventory.1.1.1, inventory.1.2.1, inventory.2.1⟩

/-- AIR 166, `red-iota`. -/
theorem red_iota_row (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ)
    (firing : ReadsFiring key params pvs traces events d Γ)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 166)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := ordinary) (layouts inventory).1
    reads.routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 166) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [ordinaryCols.route] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  exact ordinary_row h reads firing natOp ih

/-- AIR 167, `red-iota-succ`. Its NatSafe premise may come from a Stuck
term, so the row also takes the Stuck hypotheses below its rank. -/
theorem red_iota_succ_row (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ)
    (firing : ReadsFiring key params pvs traces events d Γ)
    (safe : ReadsNatSafe key params pvs traces events d Γ)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 167)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := successor) (layouts inventory).2.1
    reads.routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 167) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [succCols.route] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  exact successor_row h reads firing safe ih stuck

/-- AIR 168, `red-iota-k`. -/
theorem red_iota_k_row (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air = 168)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := Rule.of_provider (l := kRule) (layouts inventory).2.2
    reads.routing provider selected (by decide) (by
      intro t listed eq
      have mem : t ∈ routes.filter (fun u => u.air == 168) :=
        List.mem_filter.mpr ⟨listed, beq_iff_eq.mpr eq⟩
      change t ∈ [kCols.route] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl, rfl⟩)
  exact k_row h reads level reader ih

/-- The three rows in the shape of the Red arm of `Judgment.Remaining`:
the hypotheses below the request's rank and its provider row. -/
theorem red_rows (inventory : checkInventory key = true)
    (reads : Reads key params pvs heights traces events d Γ)
    (firing : ReadsFiring key params pvs traces events d Γ)
    (natOp : Shape.ReadsNatOp d Γ.1 events)
    (safe : ReadsNatSafe key params pvs traces events d Γ)
    (level : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val)
    (stuck : Normal.StuckBelow (d.reading traces) Γ events rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x,y,rank])
    (selected : route.air ∈ [166, 167, 168]) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with plain | succ | kLike
  · exact red_iota_row inventory reads firing natOp provider plain ih
  · exact red_iota_succ_row inventory reads firing safe provider succ ih stuck
  · exact red_iota_k_row inventory reads level reader provider kLike ih

end VLean.K.Judgment.Iota
