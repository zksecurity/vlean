import Proof.K.Nested.Lift.Rows
import ConLeche.Verify.AbstractRange

set_option autoImplicit false
namespace VLean.K.Nested.Lift
open Swirl Expressions
open Judgment.Application (Store)
open Judgment.Normal (Active)
open CoreSoundness (Names term)
open Shift (readTerm readTerms bvar_at offset fromEnd)
open LevelNorm (on eq)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {r : Frame} {names : Names}

local notation "atC" => cell r.cur

private theorem val_add {x y : F} (bound : x.val + y.val < 2013265921) :
    (x + y).val = x.val + y.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt bound]

private theorem offset_vals {j depth diff : F} (depthBound : depth.val < 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (offsetEq : diff = j - depth) :
    depth.val ≤ j.val ∧ diff.val = j.val - depth.val := by
  have le := le28 depthBound diffBound offsetEq
  exact ⟨le, offsetEq ▸ Fin.sub_val_of_le le⟩

theorem liftVar_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events liftVar r) :
    Meaning .lift names d traces (atC 103) (atC 115) 0 (atC 100) (atC 118) := by
  have src := bvar_at (names := names) store live (start := 103) (index := c 112)
    (by decide) (by decide) (by decide)
  have out := bvar_at (names := names) store live (start := 118) (index := c 112 +ₑ c 115)
    (by decide) (by decide) (by decide)
  have depth := live.natBound (col := 100) (by decide)
  have index := live.natBound (col := 112) (by decide)
  have amount := live.natBound (col := 115) (by decide)
  have diff := live.bound (s := liftVarSite.toSite.split (offset liftVarSite.toSite 112) 127)
    (by decide) live.live
  obtain ⟨cutoff, _⟩ := offset_vals depth diff (j := atC 112)
    (by simp [Shift.Site.split, offset, total, liftVarSite]; grind)
  simp only [total] at src out
  rw [val_add (by omega)] at out
  simp [Meaning, Walk.apply, src, out, ConLeche.Expr.liftLooseBVars, cutoff]

private theorem arrayView (store : Store key params pvs heights traces events d)
    {m : LevelNorm.Member} (live : Active params events m r) {start : Nat}
    (mem : Apps.arrayRecord m.selector start ∈ m.reads) :
    (readTerms names d traces (atC start)).length = (atC (start+4)).val ∧
      (atC (start+4)).val < 2 ^ 28 := by
  have sent := live.record (bus := 5) (start := start) (width := 7) mem
  have view := Arrays.view (b := .expr) (id := atC start) (len := atC (start+4))
    store.batch store.arrays sent
  exact ⟨by simpa [readTerms, Arrays.readArray] using view.length, view.bound⟩

theorem instHit_of_live (store : Store key params pvs heights traces events d)
    (get : Arrays.checkGet key = true)
    (live : Active params events instHit r)
    (lift : Request .lift events (atC 131) (atC 100) 0 0 (atC 115) →
      Meaning .lift names d traces (atC 131) (atC 100) 0 0 (atC 115)) :
    Meaning .instLift names d traces (atC 103) (atC 124) 0 (atC 100) (atC 115) := by
  have src := bvar_at (names := names) store live (start := 103) (index := c 112)
    (by decide) (by decide) (by decide)
  let diff := total params r (offset instHitSite.toSite 112)
  have low : diff.val < 2 ^ 28 :=
    live.bound (s := instHitSite.toSite.split (offset instHitSite.toSite 112) 140)
      (by decide) live.live
  obtain ⟨cutoff, val⟩ := offset_vals (live.natBound (col := 100) (by decide)) low (j := atC 112)
    (by simp [diff, offset, total, instHitSite]; grind)
  have sent : ((8, [atC 124, diff, atC 131]), (1 : F)) ∈ events :=
    live.request (bus := 8) (message := [c 124, offset instHitSite.toSite 112, c 131]) (by decide)
  have entry := CoreSoundness.lookupExpr (Arrays.get store.batch store.arrays get sent (readExpr d traces))
  change (Arrays.readArray d traces (atC 124))[diff.val]? = some (readExpr d traces (atC 131)) at entry
  have lookup : (readTerms names d traces (atC 124))[(atC 112).val - (atC 100).val]? =
      some (readTerm names d traces (atC 131)) := by
    rw [← val]
    simp [readTerms, List.getElem?_map, entry]
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp lookup
  have child := lift (live.request (bus := 167) (message := [c 131, c 100, k 0, c 115]) (by decide))
  have inArray : (atC 112).val - (atC 100).val < (Arrays.readArray d traces (atC 124)).length := by
    simpa only [readTerms, List.length_map] using inside
  simp only [total] at src
  simpa [Meaning, Walk.apply, src, ConLeche.Expr.instantiateLift, Nat.not_lt_of_ge cutoff,
    inside, inArray, found] using child

theorem instHigh_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events instHigh r) :
    Meaning .instLift names d traces (atC 103) (atC 124) 0 (atC 100) (atC 115) := by
  have src := bvar_at (names := names) store live (start := 103) (index := c 112)
    (by decide) (by decide) (by decide)
  have out := bvar_at (names := names) store live (start := 115) (index := c 112 +ₑ c 128 *ₑ k (-1))
    (by decide) (by decide) (by decide)
  let diff := total params r (offset instHighSite.toSite 112)
  have low : diff.val < 2 ^ 28 :=
    live.bound (s := instHighSite.toSite.split (offset instHighSite.toSite 112) 131)
      (by decide) live.live
  obtain ⟨cutoff, val⟩ := offset_vals (live.natBound (col := 100) (by decide)) low (j := atC 112)
    (by simp [diff, offset, total, instHighSite]; grind)
  obtain ⟨len, bounded⟩ := arrayView (names := names) store live (start := 124) (by decide)
  have high := live.bound
    (s := instHighSite.toSite.split (offset instHighSite.toSite 112 +ₑ c 128 *ₑ k (-1)) 133)
    (by decide) live.live
  have outside := le28 bounded high (right := diff)
    (by simp only [Shift.Site.split, total, diff]; grind)
  change (atC 128).val ≤ diff.val at outside
  change (atC 100).val ≤ (atC 112).val at cutoff
  rw [val] at outside
  have sub : total params r (c 112 +ₑ c 128 *ₑ k (-1)) = atC 112 - atC 128 := by
    simp only [total]
    grind
  rw [sub, Fin.sub_val_of_le (by omega)] at out
  simp only [total] at src
  simp [Meaning, Walk.apply, src, out, ConLeche.Expr.instantiateLift, len,
    Nat.not_lt_of_ge cutoff, Nat.not_lt_of_ge outside]

private theorem fvar_at (store : Store key params pvs heights traces events d)
    {m : LevelNorm.Member} (live : Active params events m r) {start index : Nat}
    (mem : Apps.exprRecord m.selector start ∈ m.reads)
    (tag : eq m.selector (start+1) (k 1) ∈ m.zeros)
    (field : eq m.selector (start+2) (c index) ∈ m.zeros) :
    ∃ ty, readTerm names d traces (atC start) = .fvar (atC index).val ty := by
  obtain ⟨row, value, ht, hx, hy, _⟩ := Apps.expr_at store live mem
  have tagEq := live.column tag
  have indexEq := live.column field
  simp only [total] at tagEq indexEq
  simp [readTerm, value, construct, ht, hx, hy, tagEq, indexEq, term]

private theorem fvarsBelow {e : VLean.Expr} {i : Nat} (names : Names) (h : e.fvb ≤ i) :
    (term names id e).fvarsBelow i := by
  induction e <;> simp_all [VLean.Expr.fvb, term, ConLeche.Expr.fvarsBelow, Nat.max_le]

theorem rangeSkip_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events rangeSkip r) :
    Meaning .range names d traces (atC 20) (atC 29) (atC 32) (atC 17) (atC 20) := by
  have src := (live.expr (start := 20) (by decide)).fields
  obtain ⟨_, _, _, found⟩ := store.batch.lookupExpr src
  have bound := (store.batch.checkedRow store.expressions found).attributesBound.2.1
  have fields := fields_eq found
  simp only [List.cons.injEq, and_true] at fields
  obtain ⟨_, _, _, _, _, hf, _⟩ := fields
  rw [← hf] at bound
  have diff := live.bound (s := rangeSkipSite.toSite.split (c 26 *ₑ k (-1) +ₑ c 29) 35)
    (by decide) live.live
  have le := le28 bound diff (right := atC 29) (by simp only [Shift.Site.split, total]; grind)
  change (atC 26).val ≤ (atC 29).val at le
  have fvb := (store.batch.unit_attributes store.expressions store.agrees src).2.1
  exact (ConLeche.abstractRange_eq_self (fvarsBelow names (fvb.trans_le le))).symm

theorem rangeKeep_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events rangeKeep r) :
    Meaning .range names d traces (atC 103) (atC 112) (atC 118) (atC 100) (atC 103) := by
  obtain ⟨ty, src⟩ := fvar_at (names := names) store live (start := 103) (index := 115)
    (by decide) (by decide) (by decide)
  have i := live.natBound (col := 112) (by decide)
  have n := live.natBound (col := 118) (by decide)
  have endVal := val_add (x := atC 112) (y := atC 118) (by omega)
  have endBound : (atC 112 + atC 118).val < 2 ^ 29 := by rw [endVal]; omega
  have diff := live.bound
    (s := rangeKeepSite.toSite.split (c 112 *ₑ k (-1) +ₑ c 115 +ₑ c 118 *ₑ k (-1)) 121)
    (by decide) live.live
  -- The left operand is the sum of two 28-bit values, so the sum with the difference still fits.
  have sum : atC 112 + atC 118 +
      total params r (c 112 *ₑ k (-1) +ₑ c 115 +ₑ c 118 *ₑ k (-1)) = atC 115 := by
    simp only [total]
    grind
  have diffBound : (total params r (c 112 *ₑ k (-1) +ₑ c 115 +ₑ c 118 *ₑ k (-1))).val < 2 ^ 28 := diff
  have vals := congrArg Fin.val sum
  rw [val_add (by omega), endVal] at vals
  have outside : ¬ (atC 115).val < (atC 112).val + (atC 118).val := by omega
  simp [Meaning, Walk.apply, src, ConLeche.Expr.abstractRange, outside]

theorem rangeHit_of_live (store : Store key params pvs heights traces events d)
    (live : Active params events rangeHit r) :
    Meaning .range names d traces (atC 20) (atC 29) (atC 35) (atC 17) (atC 38) := by
  obtain ⟨ty, src⟩ := fvar_at (names := names) store live (start := 20) (index := 32)
    (by decide) (by decide) (by decide)
  have out := bvar_at (names := names) store live (start := 38) (index := rangeIndex)
    (by decide) (by decide) (by decide)
  let remainder := total params r (k (-1) +ₑ c 29 +ₑ c 32 *ₑ k (-1) +ₑ c 35)
  have i := live.natBound (col := 29) (by decide)
  have n := live.natBound (col := 35) (by decide)
  have index := live.natBound (col := 32) (by decide)
  have cursor := live.natBound (col := 17) (by decide)
  have low := live.bound (s := rangeHitSite.toSite.split (c 29 *ₑ k (-1) +ₑ c 32) 47)
    (by decide) live.live
  have high : remainder.val < 2 ^ 28 :=
    live.bound (s := rangeHitSite.toSite.split (k (-1) +ₑ c 29 +ₑ c 32 *ₑ k (-1) +ₑ c 35) 49)
      (by decide) live.live
  have start := le28 i low (right := atC 32) (by simp only [Shift.Site.split, total]; grind)
  have diffEq : remainder = atC 29 + atC 35 - atC 32 - 1 := by
    simp only [remainder, total]
    grind
  have endVal := val_add (x := atC 29) (y := atC 35) (by omega)
  have inside := Instantiation.lt_of_split index high diffEq
  rw [endVal] at inside
  have remVal : remainder.val = (atC 29).val + (atC 35).val - 1 - (atC 32).val := by
    have first : (atC 32).val ≤ (atC 29 + atC 35).val := by omega
    have second : 1 ≤ (atC 29 + atC 35 - atC 32).val := by rw [Fin.sub_val_of_le first]; omega
    rw [diffEq, Fin.sub_val_of_le second, Fin.sub_val_of_le first, endVal]
    omega
  have outEq : total params r rangeIndex = atC 17 + remainder := by
    simp only [rangeIndex, remainder, total]
    grind
  rw [outEq, val_add (by omega), remVal] at out
  simp [Meaning, Walk.apply, src, out, ConLeche.Expr.abstractRange, start, inside]

theorem rangeZero_of_live (live : Active params events rangeZero r) :
    Meaning .range names d traces (atC 103) (atC 112) (atC 115) (atC 100) (atC 103) := by
  have zero := live.poly (e := c 115) (by decide)
  change atC 115 = 0 at zero
  simp [Meaning, Walk.apply, zero, ConLeche.abstractRange_zero]

end VLean.K.Nested.Lift
