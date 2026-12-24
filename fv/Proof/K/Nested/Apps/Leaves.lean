import Proof.K.Nested.Apps.Rows
import Proof.CoreSoundness.Substitution

set_option autoImplicit false
namespace VLean.K.Nested.Apps
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active tagTests)
open LevelNorm (need)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame}

theorem hit_of_live (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (live : Active params events repHit r) :
    readExpr d traces (cell r.cur 102) =
      replaceFVars (tableLookup (Arrays.readArray d traces (cell r.cur 92)))
        (readExpr d traces (cell r.cur 83)) := by
  obtain ⟨row, value, ht, hx, _, _⟩ := expr_at store live (start := 83) (by decide)
  have tag := live.column (col := 84) (rhs := k 1) (by decide)
  have index := live.column (col := 85) (rhs := c 99) (by decide)
  have entry := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get
    (live.request (bus := 8) (message := [c 92, c 99, c 102]) (by decide)) (readExpr d traces))
  change (Arrays.readArray d traces (cell r.cur 92))[(cell r.cur 99).val]? =
    some (readExpr d traces (cell r.cur 102)) at entry
  have kindTest := live.test (value := c 103) (bit := 111) (inverse := 112) (by
    intro poly mem
    simp only [tagTests, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide)
  have indexTest := live.test (value := c 104) (bit := 113) (inverse := 114) (by
    intro poly mem
    simp only [tagTests, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> decide)
  have product := live.poly (e := .sub (.mul (c 111) (c 113)) (c 115)) (by decide)
  have clear := live.poly (e := c 115) (by decide)
  have different : readExpr d traces (cell r.cur 102) ≠ .bvar 0 := by
    intro sentinel
    obtain ⟨zeroTag, zeroIndex⟩ := (sentinel_iff store
      (live.expr (start := 102) (by decide)).fields).mp sentinel
    simp only [total, zeroTag, zeroIndex, ite_true] at kindTest indexTest
    simp only [total, kindTest, indexTest, show cell r.cur 115 = 0 from clear] at product
    exact (by decide : (1 : F) * 1 - 0 ≠ 0) product
  simp only [total] at tag index
  rw [value]
  simp [construct, ht, hx, tag, index, replaceFVars, tableLookup, entry,
    withoutSentinel_of_ne different]

theorem keep_of_live (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true) (live : Active params events repKeep r) :
    readExpr d traces (cell r.cur 83) =
      replaceFVars (tableLookup (Arrays.readArray d traces (cell r.cur 92)))
        (readExpr d traces (cell r.cur 83)) := by
  obtain ⟨row, value, ht, hx, _, _⟩ := expr_at store live (start := 83) (by decide)
  have tag := live.column (col := 84) (rhs := k 1) (by decide)
  have index := live.column (col := 85) (rhs := c 99) (by decide)
  have entry := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get
    (live.request (bus := 8) (message := [c 92, c 99, c 102]) (by decide)) (readExpr d traces))
  change (Arrays.readArray d traces (cell r.cur 92))[(cell r.cur 99).val]? =
    some (readExpr d traces (cell r.cur 102)) at entry
  have sentinel := (sentinel_iff store (live.expr (start := 102) (by decide)).fields).mpr
    ⟨live.poly (e := c 103) (by decide), live.poly (e := c 104) (by decide)⟩
  simp only [total] at tag index
  rw [value]
  simp [construct, ht, hx, tag, index, replaceFVars, tableLookup, entry, sentinel, withoutSentinel]

theorem high_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events repHigh r) :
    readExpr d traces (cell r.cur 83) =
      replaceFVars (tableLookup (Arrays.readArray d traces (cell r.cur 92)))
        (readExpr d traces (cell r.cur 83)) := by
  obtain ⟨row, value, ht, hx, _, _⟩ := expr_at store live (start := 83) (by decide)
  have tag := live.column (col := 84) (rhs := k 1) (by decide)
  have index := live.column (col := 85) (rhs := c 99) (by decide)
  have request := live.record (bus := 5) (start := 92) (width := 7) (by decide)
  have arr := Arrays.view (b := .expr) (id := cell r.cur 92) (len := cell r.cur 96)
    store.batch store.arrays request
  have diff := live.bound (s := ⟨c 3, .add (.mul (c 96) (k (-1))) (c 99), 102, 103⟩)
    (by decide) live.live
  have le := le28 (right := cell r.cur 99) arr.bound diff (by simp only [total]; grind)
  have length : (Arrays.readArray d traces (cell r.cur 92)).length = (cell r.cur 96).val := by
    simpa [Arrays.readArray] using arr.length
  have outside : (Arrays.readArray d traces (cell r.cur 92))[(cell r.cur 99).val]? = none :=
    List.getElem?_eq_none (length ▸ le)
  simp only [total] at tag index
  rw [value]
  simp [construct, ht, hx, tag, index, replaceFVars, tableLookup, outside]

theorem erase_fvar_of_live (store : Store key params pvs heights traces events d)
    (levels : Levels.checkAir key = true) (readLevel : d.readLevel = Levels.read traces)
    (live : Active params events eraseFvar r) :
    readExpr d traces (cell r.cur 102) =
      replaceFVars erasedFVar (readExpr d traces (cell r.cur 83)) := by
  obtain ⟨row, value, ht, hx, _, _⟩ := expr_at store live (start := 83) (by decide)
  obtain ⟨out, output, ot, ox, oy, _⟩ := expr_at store live (start := 102) (by decide)
  obtain ⟨sort, sorted, st, sx, _, _⟩ := expr_at store live (start := 111) (by decide)
  have tag := live.column (col := 84) (rhs := k 1) (by decide)
  have index := live.column (col := 85) (rhs := c 92) (by decide)
  have outTag := live.column (col := 103) (rhs := k 1) (by decide)
  have outIndex := live.column (col := 104) (rhs := c 92) (by decide)
  have outType := live.column (col := 105) (rhs := c 111) (by decide)
  have sortTag := live.column (col := 112) (rhs := k 2) (by decide)
  have sortLevel := live.column (col := 113) (rhs := c 95) (by decide)
  have levelTag := live.poly (e := c 96) (by decide)
  have level := LevelMax.record store.batch levels
    (live.record (bus := 4) (start := 95) (width := 7) (by decide))
  have zero := level.shape.isZero levelTag
  simp only [total] at tag index outTag outIndex outType sortTag sortLevel
  simp [construct, st, sx, sortTag, sortLevel, readLevel, zero] at sorted
  rw [output, value]
  simp [construct, ht, hx, ot, ox, oy, tag, index, outTag, outIndex, outType,
    sorted, replaceFVars, erasedFVar]

end VLean.K.Nested.Apps
