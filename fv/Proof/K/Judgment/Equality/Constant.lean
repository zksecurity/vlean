import Proof.K.Judgment.Equality.Premises
import Proof.K.Judgment.Application.Stores
import Proof.K.Arrays.Equality

/-! Conversion at a constant with two universe argument lists. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Equality
open Swirl Core Core.Families JudgmentRouting Expressions
open Point (Reading Below guardedZero record)
open Application (Store ExprRequest)

variable {key : OracleCircuit} {a : Air} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {r : Frame}
  {out events : List Event} {d : Decoders} {Γ : Context}

/-- Slot kind is read from the same row as the identifier on bus 7. -/
def SlotKinds (env : Environment) (d : Decoders) (events : List Event) : Prop :=
  ∀ {i kind tail}, ((7, i :: kind :: tail), (1 : F)) ∈ events →
    env.isDefOrThm (d.slot i) = true → kind = 1 ∨ kind = 2

theorem Active.const_read (h : Active constant a params r out events)
    (store : Store key params pvs heights traces events d)
    {start levels : Nat} (mem : record 3 start 9 ∈ constant.reads)
    (tag : eq (start+1) (.lit 3) ∈ constant.zeros)
    (first : eq (start+2) (.cur 19) ∈ constant.zeros)
    (second : eq (start+3) (.cur levels) ∈ constant.zeros) :
    readExpr d traces (cell r.cur start) =
      .const (d.slot (cell r.cur 19)) (d.readLevels (cell r.cur levels)) := by
  have sent : ExprRequest events r start := h.recordAt mem
  obtain ⟨row, same, kind, slot, us⟩ := store.read_ctor sent.fields
  have t : cell r.cur (start+1) = 3 := h.column _ _ tag
  have x : cell r.cur (start+2) = cell r.cur 19 := h.column _ _ first
  have y : cell r.cur (start+3) = cell r.cur levels := h.column _ _ second
  simpa [construct, kind, slot, us, t, x, y] using same

theorem Active.const_same (h : Active constant a params r out events)
    (kind : cell r.cur 20 = 1 ∨ cell r.cur 20 = 2) :
    cell r.cur 46 = cell r.cur 52 := by
  have z := h.zero (e := guardedZero 0
    (.mul (.add (.cur 46) (.mul (.cur 52) (.lit (-1)))) (.cur 64))) (by decide)
  have same : cell r.cur 64 = 1 := by
    rcases kind with one | two
    · have test := h.zero (e := guardedZero 0 (.sub (.mul (.add (.lit (-1)) (.cur 20)) (.cur 67))
        (.add (.lit 1) (.mul (.cur 66) (.lit (-1)))))) (by decide)
      have force := h.zero (e := guardedZero 0 (.mul (.cur 66)
        (.add (.lit 1) (.mul (.cur 64) (.lit (-1)))))) (by decide)
      simp only [guardedZero, total, h.live, one, Fin.one_mul] at test force
      have bit : cell r.cur 66 = 1 := by grind
      rw [bit] at force
      grind
    · have test := h.zero (e := guardedZero 0 (.sub (.mul (.add (.lit (-2)) (.cur 20)) (.cur 69))
        (.add (.lit 1) (.mul (.cur 68) (.lit (-1)))))) (by decide)
      have force := h.zero (e := guardedZero 0 (.mul (.cur 68)
        (.add (.lit 1) (.mul (.cur 64) (.lit (-1)))))) (by decide)
      simp only [guardedZero, total, h.live, two, Fin.one_mul] at test force
      have bit : cell r.cur 68 = 1 := by grind
      rw [bit] at force
      grind
  simp only [guardedZero, total, h.live, same, Fin.one_mul] at z
  grind

theorem defeq_of_const {route : Route} {trace : Trace} {pv : Array F} {j : Nat} {x y k : F}
    {mode : Bool}
    (inventory : checkEquality key = true)
    (check : Arrays.Equality.checkInventory key = true)
    (store : Store key params pvs heights traces events d)
    (terms : ReadsTerms (d.reading traces) events)
    (arrays : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
    (norms : LevelNorms (d.reading traces) events)
    (slots : SlotKinds Γ.1 d events)
    (provider : ProviderRow key route a params pvs traces trace pv j out events 21
      [x, y, if mode then 1 else 0, k])
    (air : route.air = 177) :
    DefEq Γ.1 Γ.2 (readExpr d traces x) (readExpr d traces y) mode := by
  obtain ⟨h, rfl, rfl, rfl, strict, _, allowed⟩ :=
    opened inventory (rule := constant) (by simp [rules]) provider air
  let row := frameAt trace pv j
  have left := h.const_read store (start := 1) (levels := 46)
    (by decide) (by decide) (by decide) (by decide)
  have right := h.const_read store (start := 10) (levels := 52)
    (by decide) (by decide) (by decide) (by decide)
  have closedL := h.closed terms (start := 1) (by decide) (by decide)
  have closedR := h.closed terms (start := 10) (by decide) (by decide)
  change (readExpr d traces _).lbr = 0 at closedL closedR
  change DefEq _ _ (readExpr d traces (cell row.cur 1)) (readExpr d traces (cell row.cur 10)) _
  rw [left] at closedL ⊢
  rw [right] at closedR ⊢
  refine base (Γ := Γ) (.defeq_const _ _ _ strict mode ?_ ?_ ⟨closedL, closedR, allowed⟩)
  · intro unfoldable
    have sent : ((7, L.cols row.cur 19 24), (1 : F)) ∈ events := by
      simpa only [emit, Point.record, List.map_map, Function.comp_def, total, h.live, L.cols, row]
        using h.send (it := record 7 19 24) (by decide)
    have kind : cell row.cur 20 = 1 ∨ cell row.cur 20 = 2 :=
      slots (i := cell row.cur 19) (tail := L.cols row.cur 21 22) sent unfoldable
    exact congrArg d.readLevels (h.const_same kind)
  · have sent : ((23, [cell row.cur 46, cell row.cur 52, cell row.cur 70]), (1 : F)) ∈ events := by
      simpa only [emit, List.map_cons, List.map_nil, total, h.live, row] using
        h.send (it := ⟨23, [.cur 46, .cur 52, .cur 70], .cur 0, 1⟩) (by decide)
    rw [arrays, arrays]
    exact Arrays.Equality.eq_of_request store.batch store.arrays check d.readLevel norms sent

end VLean.K.Judgment.Equality
