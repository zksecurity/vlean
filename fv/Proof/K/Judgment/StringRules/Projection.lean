import Proof.K.Judgment.StringRules.Expansion
import Proof.K.Judgment.RedProj
import Proof.K.Judgment.Stuck.Ranked

/-! The Red register 168 of AIR 233, `red-proj-string`: a projection of a
term that is, or reduces to, a string literal. The literal expands, the
expansion is or reduces to a saturated constructor application, and the
projection selects a field of it. The field row is read as in the
standalone `red-proj` row of AIR 162. The declaration data that it selects
is published at ranks strictly below the row. -/

set_option autoImplicit false
namespace VLean.K.Judgment.StringRules
open Swirl Core Expressions JudgmentRouting
open Core.Families (Context Reduces)
open LevelNorm (Member Split on eq need natural)
open Normal (Active)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

/-- The saturated constructor application and its selected field. -/
private theorem field_row (h : Active params events projString r) {limit : Nat}
    (reads : RankedReads key params pvs heights traces events d Γ limit)
    (spines : Spine.ReadsSpine d traces events) (gets : Arrays.checkGet key = true)
    (declarations : Stuck.RankedDeclarations Γ d events (cell r.cur 139).val)
    (universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events) :
    ProjectionRows.FieldRow Γ.2.toDeclarations (d.slot (cell r.cur 13)) (cell r.cur 73).val
      (readExpr d traces (cell r.cur 103)) (readExpr d traces (cell r.cur 46)) := by
  let a := cell r.cur
  have store := reads.store
  have ctorSent : ((85, [a 79, a 115, a 112, a 167]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 85) (message := [c 79, c 115, c 112, c 167]) (by decide)
  have ctorLt : (a 167).val < (a 139).val :=
    Stuck.smaller h (gate := c 4) (parent := 139) (rank := 167) (by decide) (by decide) h.live
      (declarations.ctorData ctorSent).1
  have ctor := (declarations.ctorData ctorSent).2 ctorLt
  have ordinal : ((86, [a 79, a 13, a 76]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 86) (message := [c 79, c 13, c 76]) (by decide)
  have first : a 76 = 0 := h.poly (e := c 76) (by decide)
  rw [first] at ordinal
  have ind : ((84, [a 13, a 115, 0, 1, a 118, a 149]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 84) (message := [c 13, c 115, k 0, k 1, c 118, c 149]) (by decide)
  have family := (declarations.indData ind).2
    (Stuck.smaller h (gate := c 4) (parent := 139) (rank := 149) (by decide) (by decide) h.live
      (declarations.indData ind).1)
  have head : readExpr d traces (a 64) = .const (d.slot (a 66)) (d.readLevels (a 67)) :=
    Normal.const_read store (h.expr (start := 64) (by decide))
      (h.column (col := 65) (rhs := k 3) (by decide))
  have slot : a 66 = a 79 := h.column (rhs := c 79) (by decide)
  have spine := h.spine spines (e := 103) (head := 64) (args := 6) (by decide)
  rw [head, slot] at spine
  have np : (a 115).val < 2 ^ 28 := h.natBound (by decide)
  have nf : (a 112).val < 2 ^ 28 := h.natBound (by decide)
  have idx : (a 73).val < 2 ^ 28 := h.natBound (by decide)
  have diff := h.bound (s := ⟨c 4, projIndexGap, 170, 171⟩) (by decide) h.live
  have fieldLt : (a 73).val < (a 112).val :=
    (Range.lt28 idx nf diff (by simp only [projIndexGap, total]; grind)).1
  have getSent : ((8, [a 6, a 73 + a 115, a 46]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 8) (message := [c 6, c 73 +ₑ c 115, c 46]) (by decide)
  have entry := Arrays.get store.batch store.arrays gets getSent (readExpr d traces)
  rw [Normal.add_val idx np, Nat.add_comm] at entry
  obtain ⟨length, _⟩ := h.arrayLength store (start := 6) (by decide)
  have count : a 10 = a 112 + a 115 := h.column (rhs := c 112 +ₑ c 115) (by decide)
  change (Arrays.readArray d traces (a 6)).length = (a 10).val at length
  rw [count, Normal.add_val nf np, Nat.add_comm] at length
  have levelSent : ((6, [a 67, a 144, a 145, a 146, a 147, a 148]), (1 : F)) ∈ events :=
    fields h (start := 144) (width := 5) (by decide)
  have ls := Arrays.view (b := .level) store.batch store.arrays levelSent
  have size : a 147 = a 15 := h.column (rhs := c 15) (by decide)
  have levelLength : (Arrays.Kind.level.read traces (a 67)).length = (a 147).val := ls.length
  have arity : (d.readLevels (a 67)).length = (a 15).val := by
    rwa [reads.arrays, List.length_map, ← size]
  have slotSent : ((7, a 13 :: a 14 :: a 15 :: L.cols r.cur 16 21), (1 : F)) ∈ events :=
    h.record (bus := 7) (start := 13) (width := 24) (by decide)
  have declared := universes slotSent ind
  exact ⟨d.slot (a 79), (a 115).val, (a 112).val, 0, (a 167).val, d.readLevels (a 67),
    Arrays.readArray d traces (a 6), ctor, fieldLt,
    declarations.ctorOf ordinal ⟨_, _, _, ctorSent, ctorLt⟩, spine, entry, rfl,
    ⟨(a 118).val, family⟩, length, arity.trans declared.symm⟩

/-- The register 168 case of `Remaining.red` at AIR 233. Its row sends no
Stuck request. -/
theorem red_proj_string_row {route : Route} {a : Air} {trace : Trace} {pv : Array F}
    {j : Nat} {out : List Event} {x y rank : F}
    (inventory : checkInventory key = true) (routing : Routing key params pvs traces events)
    (reads : RankedReads key params pvs heights traces events d Γ rank.val)
    (spines : Spine.checkInventory key = true) (gets : Arrays.checkGet key = true)
    (declarations : Stuck.RankedDeclarations Γ d events rank.val)
    (universes : RedProj.ReadsUniverseCount Γ.2.toDeclarations d events)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ rank.val)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 20 [x, y, rank])
    (selected : route.air = 233) (register : route.register = 168)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ rank.val) :
    Red Γ.1 Γ.2 ((d.reading traces).expr x) ((d.reading traces).expr y) := by
  obtain ⟨h, rfl, rfl, rfl⟩ := proj_of_provider inventory routing provider selected register
  let v := cell (frameAt trace pv j).cur
  have proj : readExpr d traces (v 37) =
      .proj (d.slot (v 39)) (v 40).val (readExpr d traces (v 41)) :=
    Normal.proj_read reads.store (h.expr (start := 37) (by decide))
      (h.column (col := 38) (rhs := k 8) (by decide))
  rw [show v 39 = v 13 from h.column (rhs := c 13) (by decide),
    show v 40 = v 73 from h.column (rhs := c 73) (by decide),
    show v 41 = v 130 from h.column (rhs := c 130) (by decide)] at proj
  have expSent : ((117, [v 121, v 55, v 158]), (1 : F)) ∈ events := by
    simpa only [List.map_cons, List.map_nil, total] using
      h.request (bus := 117) (message := [c 121, c 55, c 158]) (by decide)
  have expLt : (v 158).val < (v 139).val :=
    Stuck.smaller h (gate := c 4) (parent := 139) (rank := 158) (by decide) (by decide) h.live
      (expansionRank reads.store.batch inventory expSent)
  obtain ⟨str, expansion⟩ :=
    expansion_of_request inventory routing reads decl ih expSent expLt.le
  have literal : Reduces Γ (readExpr d traces (v 130)) (readExpr d traces (v 121)) :=
    Stuck.optionalRed h routing (site := projLiteralRed) (parent := 139) (by decide) (by decide)
      (by decide) (by decide) ih
  have step : Reduces Γ (readExpr d traces (v 55)) (readExpr d traces (v 103)) :=
    Stuck.optionalRed h routing (site := projMajorRed) (parent := 139) (by decide) (by decide)
      (by decide) (by decide) ih
  rw [str] at literal
  have row := field_row h reads (Spine.readsSpine reads.store spines) gets declarations universes
  have closed : closedPair (readExpr d traces (v 37)) (readExpr d traces (v 46)) :=
    ⟨Stuck.closed h reads.store (subject := 37) (by decide) (by decide),
      Stuck.closed h reads.store (subject := 46) (by decide) (by decide)⟩
  change Red Γ.1 Γ.2 (readExpr d traces (v 37)) (readExpr d traces (v 46))
  rw [proj] at closed ⊢
  exact .step _ (.core (.reduce (.red_proj_string _ _ _ _ _ _ _ literal expansion step row
    closed))) (fun _ premise => premise)

end VLean.K.Judgment.StringRules
