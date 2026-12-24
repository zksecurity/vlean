import Proof.K.Judgment.Normal.Consumer

/-! Term interpretation of both providers on AIR 179. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Conversion

open Swirl Core Core.Families JudgmentRouting Equality Expressions
open Point (Below record guardedZero)
open Application (Store)

local notation "c" => Swirl.Expr.cur

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context}

private theorem propLevel (h : Active irrel a params r out events)
    (batch : Batch key params pvs heights traces events)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces) :
    (d.readLevel (cell r.cur 46)).isZero = true := by
  have sent : ((4, L.cols r.cur 46 7), (1 : F)) ∈ events := by
    simpa only [emit, record, List.map_map, Function.comp_def, total, h.live, L.cols] using
      h.send (it := record 4 46 7) (by decide)
  obtain ⟨_, balance, ext⟩ := batch.balance
  obtain ⟨row, _, fields, denotes⟩ := (Arrays.levels batch levels).lookup batch.decoded
    batch.stores batch.evaluation balance ext (id := cell r.cur 46) sent
  change [cell r.cur 47, cell r.cur 48, cell r.cur 49, cell r.cur 50, cell r.cur 51, cell r.cur 52] =
    _ at fields
  have flag : cell r.cur 51 = 1 := h.column 51 (.lit 1) (by decide)
  simp only [List.cons.injEq, and_true] at fields
  rw [reader]
  exact denotes.isZero_of_flag (fields.2.2.2.2.1.symm.trans flag)

private theorem lambdaGuard (h : Active irrel a params r out events)
    (store : Store key params pvs heights traces events d) :
    ¬((readExpr d traces (cell r.cur 28)).isLam = true ∧
      (readExpr d traces (cell r.cur 37)).isLam = true) := by
  rintro ⟨left, right⟩
  have lt := lambdaTag store (start := 28) (h.recordAt (by decide)) left
  have rt := lambdaTag store (start := 37) (h.recordAt (by decide)) right
  have oneL := tagBit h (bit := 71) (inverse := 72) (by decide) h.live lt
  have oneR := tagBit h (bit := 73) (inverse := 74) (by decide) h.live rt
  have product := h.zero (e := guardedZero 0 (.mul (c 71) (c 73))) (by decide)
  simp only [guardedZero, total, h.live, oneL, oneR, Fin.one_mul] at product
  exact (by decide : (1 : F) ≠ 0) product

private theorem piGuard (h : Active irrel a params r out events)
    (store : Store key params pvs heights traces events d) :
    ¬((readExpr d traces (cell r.cur 28)).isPi = true ∧
      (readExpr d traces (cell r.cur 37)).isPi = true) := by
  rintro ⟨left, right⟩
  have lt := piTag store (start := 28) (h.recordAt (by decide)) left
  have rt := piTag store (start := 37) (h.recordAt (by decide)) right
  have oneL := tagBit h (bit := 75) (inverse := 76) (by decide) h.live lt
  have oneR := tagBit h (bit := 77) (inverse := 78) (by decide) h.live rt
  have product := h.zero (e := guardedZero 0 (.mul (c 75) (c 77))) (by decide)
  simp only [guardedZero, total, h.live, oneL, oneR, Fin.one_mul] at product
  exact (by decide : (1 : F) ≠ 0) product

theorem defeq_of_irrel {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {mode : Bool}
    (inventory : checkInventory key = true)
    (routing : Routing key params pvs traces events)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (normalRows : Normal.checkInventory key = true)
    (consumerRanks : Normal.checkConsumerRanks key = true)
    (norms : Normal.Below (d.reading traces) Γ events k.val)
    (levels : Levels.checkAir key = true) (reader : d.readLevel = Levels.read traces)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 179)
    (ih : Below key params pvs traces events (d.reading traces) Γ k.val) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, gate, allowed⟩ :=
    opened inventory (rule := irrel) (by simp [rules]) provider air
  have left := readInfer h routing ih (left := 28) (right := 1) (child := 79)
    (low := 80) (high := 81) (by decide) (by decide)
  have type := readInfer h routing ih (left := 1) (right := 19) (child := 82)
    (low := 83) (high := 84) (by decide) (by decide)
  have right := readInfer h routing ih (left := 37) (right := 10) (child := 91)
    (low := 92) (high := 93) (by decide) (by decide)
  have compare := readOptionalDefEq h routing ih (left := 1) (right := 10)
    (indicator := 94) (gate := 96) (child := 97) (low := 98) (high := 99)
    (strict := strict) (modeExpr := c 70)
    (fun _ mem => List.mem_append_right _ mem) (by decide) (by decide) gate
  have sort := h.sort terms (start := 53) (level := 46) (by decide) (by decide) (by decide)
  have reduce := readOptionalRed h routing ih (left := 19) (right := 53) (indicator := 85)
    (gate := 87) (child := 88) (low := 89) (high := 90)
    (fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)) (by decide) (by decide)
  rw [sort] at reduce
  exact base (Γ := Γ) (.defeq_irrel _ _ _ _ _ _ strict mode (lambdaGuard h store) (piGuard h store)
    left type reduce (propLevel h store.batch levels reader) right compare
    (Normal.readBelow .irrelLeft store.batch normalRows consumerRanks
      (by have rowAt := provider.airAt; rw [air] at rowAt; exact rowAt) h norms)
    (Normal.readBelow .irrelRight store.batch normalRows consumerRanks
      (by have rowAt := provider.airAt; rw [air] at rowAt; exact rowAt) h norms)
    ⟨h.closed terms (start := 28) (by decide) (by decide),
      h.closed terms (start := 37) (by decide) (by decide), allowed⟩)

end VLean.K.Judgment.Conversion
