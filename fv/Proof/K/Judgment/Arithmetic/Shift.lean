import Proof.K.Judgment.Arithmetic.Operands
import Proof.K.Judgment.Arithmetic.Bits

/-! The Red cases of `Rule::shift_reduction` in AIR 222
(`group-natural-difference`): `red-nat-shift-left`, `red-nat-shift-right`
and `red-nat-shift-right-zero`. -/

set_option autoImplicit false
namespace VLean.K.Judgment.Arithmetic
open Swirl Core Core.Families Expressions JudgmentRouting
open Core.Arithmetic Core.Primitive
open Application (Store ExprRequest)
open LevelNorm (Split on eq need natural)
open Normal (Active record tagTests)
open Stuck (OptionalRed child boolPoly gated)
open LiteralTyping (pinned ReadsPin)
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {pvs : List (Array F)}
  {heights : List (Option Nat)} {traces : List (Option Trace)} {events : List Event}
  {d : Decoders} {Γ : Context} {r : Frame}

section Gadgets

variable {m : LevelNorm.Member}

/-- `Spec::less_than`: the flag holds exactly when the left value is below
the right value. -/
theorem less (h : Active params events m r) {g : Less} {left right : F}
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    (leftBound : left.val < 2 ^ 28) (rightBound : right.val < 2 ^ 28)
    (strict : total params r g.strict = right - left - 1)
    (weak : total params r g.weak = left - right) :
    cell r.cur g.bit = if left.val < right.val then 1 else 0 := by
  obtain ⟨b, isBit⟩ := Stuck.bit h (col := g.bit) (zs _ (by simp [Less.zeros]))
  have copy : cell r.cur g.bit = cell r.cur (g.bit + 1) :=
    h.column (rhs := c (g.bit + 1)) (zs _ (by simp [Less.zeros]))
  cases b
  · have off : cell r.cur (g.bit + 1) = 0 := copy.symm.trans isBit
    have range := h.bound (s := ⟨c m.selector *ₑ (k 1 +ₑ c (g.bit + 1) *ₑ k (-1)), g.weak,
        g.bit + 4, g.bit + 5⟩) (ss _ (by simp [Less.splits]))
      (by simp only [total, h.live, off]; decide)
    have le := Expressions.le28 rightBound range weak
    rw [ite_eq_right (Nat.not_lt.mpr le)]
    exact isBit
  · have on : cell r.cur (g.bit + 1) = 1 := copy.symm.trans isBit
    have range := h.bound (s := ⟨c m.selector *ₑ c (g.bit + 1), g.strict, g.bit + 2, g.bit + 3⟩)
      (ss _ (by simp [Less.splits])) (by simp only [total, h.live, on]; decide)
    rw [ite_eq_left (Range.lt28 leftBound rightBound range strict).1]
    exact isBit

/-- The bit count that `Rule::shift_count` adds to 24 times the word
count: the value of its column, or zero. -/
def Count.shift (g : Count) (r : Frame) : F :=
  match g.s with
  | none => 0
  | some s => cell r.cur s

/-- The low and the high word of `Rule::shift_count` in the field. -/
theorem Count.low_total (g : Count) :
    total params r g.low = cell r.cur g.carry * (-16777216) + g.shift r +
      24 * total params r (pack g.bits 23) := by
  unfold Count.low
  rw [scaledAfter_total]
  unfold Count.lowHead Count.shift
  cases g.s <;> simp only [total]
  grind

theorem Count.high_total (g : Count) :
    total params r g.high = cell r.cur g.carry + 24 * total params r (pack (g.bits + 24) 3) :=
  scaledAfter_total _ _ _ _

/-- `Rule::shift_count`: the low and the high word are the two base
`2 ^ 24` digits of 24 times the word count plus a bit count below 24. -/
theorem count (h : Active params events m r) {g : Count}
    (zs : ∀ e ∈ g.zeros m.selector, e ∈ m.zeros) (ss : ∀ s ∈ g.splits m.selector, s ∈ m.splits)
    (small : (g.shift r).val < 24) :
    ShiftCount (cell r.cur g.q).val (g.shift r).val (total params r g.low).val
      (total params r g.high).val := by
  have each : ∀ i ≤ 27, (cell r.cur (g.bits + i)).val ≤ 1 :=
    (bits h (b := ⟨g.q, g.bits, 27⟩) zs (show 27 < 30 by decide)).1
  have value : (cell r.cur g.q).val = packed r g.bits 27 :=
    (bits h (b := ⟨g.q, g.bits, 27⟩) zs (show 27 < 30 by decide)).2
  have parts := packed_parts (r := r) (start := g.bits) (a := 23) (b := 3) each
  have qSmall : (cell r.cur g.q).val < 2 ^ 28 := value ▸ packed_lt each
  have lowPack : (total params r (pack g.bits 23)).val = (cell r.cur g.q).val % 16777216 := by
    rw [pack_val (by decide) fun i le => each i (by omega), value]
    exact parts.1
  have highPack : (total params r (pack (g.bits + 24) 3)).val =
      (cell r.cur g.q).val / 16777216 := by
    have upper : ∀ i ≤ 3, (cell r.cur (g.bits + 24 + i)).val ≤ 1 := fun i le =>
      (show g.bits + (24 + i) = g.bits + 24 + i by omega) ▸ each (24 + i) (by omega)
    rw [pack_val (by decide) upper, value]
    exact parts.2
  have carryBound : (cell r.cur g.carry).val < 2 ^ 28 :=
    h.natBound (ss _ (by simp [Count.splits]))
  have carry : (cell r.cur g.carry).val ≤ 23 :=
    atMost_le h (n := 23) (low := g.bits + 28) (ss _ (by simp [Count.splits])) carryBound
  have lowBound : (total params r g.low).val < 2 ^ 28 :=
    h.bound (s := ⟨c m.selector, g.low, g.bits + 30, g.bits + 31⟩)
      (ss _ (by simp [Count.splits])) h.live
  have spare : (total params r (scaledAfter g.spareHead g.bits (-24) 23)).val < 2 ^ 28 :=
    h.bound (s := ⟨c m.selector, scaledAfter g.spareHead g.bits (-24) 23, g.bits + 32,
      g.bits + 33⟩) (ss _ (by simp [Count.splits])) h.live
  have lowSmall : (total params r g.low).val < 16777216 :=
    (Range.lt28 (right := 16777216) lowBound (by decide) spare (by
      rw [scaledAfter_total, Count.low_total]
      unfold Count.spareHead Count.shift
      cases g.s <;> (simp only [total]; grind))).1
  have sum : total params r g.low + cell r.cur g.carry * 16777216 =
      g.shift r + 24 * total params r (pack g.bits 23) := by
    rw [Count.low_total]
    grind
  have left : (total params r g.low + cell r.cur g.carry * 16777216).val =
      (total params r g.low).val + (cell r.cur g.carry).val * 16777216 := by
    have scaled : (cell r.cur g.carry * 16777216).val = (cell r.cur g.carry).val * 16777216 :=
      val_mul_lt (show (cell r.cur g.carry).val * 16777216 < 2013265921 by omega)
    rw [val_add_lt (by rw [scaled]; omega), scaled]
  have right : (g.shift r + 24 * total params r (pack g.bits 23)).val =
      (g.shift r).val + 24 * ((cell r.cur g.q).val % 16777216) := by
    have scaled : (24 * total params r (pack g.bits 23)).val =
        24 * ((cell r.cur g.q).val % 16777216) := by
      rw [← lowPack]
      exact val_mul_lt (show 24 * (total params r (pack g.bits 23)).val < 2013265921 by
        rw [lowPack]; omega)
    rw [val_add_lt (by rw [scaled]; omega), scaled]
  have equation := congrArg Fin.val sum
  rw [left, right] at equation
  have highValue : (total params r g.high).val =
      (cell r.cur g.q).val / 16777216 * 24 + (cell r.cur g.carry).val := by
    have scaled : (24 * total params r (pack (g.bits + 24) 3)).val =
        24 * ((cell r.cur g.q).val / 16777216) := by
      rw [← highPack]
      exact val_mul_lt (show 24 * (total params r (pack (g.bits + 24) 3)).val < 2013265921 by
        rw [highPack]; omega)
    rw [Count.high_total, val_add_lt (by rw [scaled]; omega), scaled]
    omega
  refine ⟨qSmall, (cell r.cur g.carry).val, by omega, lowSmall, ?_, highValue⟩
  show (cell r.cur g.q).val % 16777216 * 24 + (g.shift r).val =
    (total params r g.low).val + (cell r.cur g.carry).val * 16777216
  omega

end Gadgets

variable (store : Store key params pvs heights traces events d)
  (literals : Literals.checkInventory key = true)
  (ranks : Constants.checkDeclarationRanks key = true)
  (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
  (routing : Routing key params pvs traces events)
  (reads : RowReads params d Γ.1 traces events)

include store literals ranks levels routing reads in
/-- `red-nat-shift-right-zero`: `Nat.shiftRight a b` reduces to the literal
zero when `b` has three or more limbs, or when its two limbs are at least
24 times the number of limbs of `a`. -/
theorem shiftRightZero_row (h : Active params events shiftRightZero r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 144).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 144).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 93)) (readExpr d traces (cell r.cur 102)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := differenceHeader 7 93 102 111 126 135 144 1360) h store literals ranks levels
      routing (reads.operator (cls := 13) (start := 1360) rfl) decl ih
  obtain ⟨v, vRead, vLen, _, bounded⟩ := boundedResult h store literals reads (out := 102)
    (by decide) (by decide) (by decide)
  have zero : v.digits.length = 0 :=
    vLen.trans (congrArg Fin.val (h.poly (e := c 104) (by decide)))
  have lowDigit : digit y.digits 0 = (cell r.cur 123).val :=
    digitAt h reads (g := shiftRightZeroLow) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have highDigit : digit y.digits 1 = (cell r.cur 120).val :=
    digitAt h reads (g := shiftRightZeroHigh) ops.litB ops.lenB ops.boundB (by decide)
      (by decide) (by decide)
  have words : ShiftCount x.digits.length 0 (total params r shiftRightZeroCount.low).val
      (total params r shiftRightZeroCount.high).val :=
    ops.lenA ▸ count h (g := shiftRightZeroCount) (by decide) (by decide)
      (show ((0 : F)).val < 24 by decide)
  obtain ⟨limbs, carry, carryLt, lowSmall, _, highValue⟩ := words
  have lowSmall : (total params r shiftRightZeroCount.low).val < 16777216 := lowSmall
  have highValue : (total params r shiftRightZeroCount.high).val =
      x.digits.length / 16777216 * 24 + carry := highValue
  have live : cell r.cur 7 = 1 := h.live
  have lowTotal : total params r shiftRightZeroCount.low =
      cell r.cur 90 * (-16777216) + 0 + 24 * total params r (pack 195 23) :=
    Count.low_total _
  have highTotal : total params r shiftRightZeroCount.high =
      cell r.cur 90 + 24 * total params r (pack 219 3) :=
    Count.high_total _
  have short : y.digits.length < 3 → cell r.cur 235 = 1 := by
    intro few
    have flag := less h (g := shiftRightZeroShort) (left := cell r.cur 23) (right := 3)
      (by decide) (by decide) ops.boundB (by decide)
      (by simp only [shiftRightZeroShort, total]; grind)
      (by simp only [shiftRightZeroShort, total]; grind)
    have copy : cell r.cur 229 = cell r.cur 235 := h.column (rhs := c 235) (by decide)
    rw [ite_eq_left (show (cell r.cur 23).val < ((3 : F)).val from ops.lenB ▸ few)] at flag
    exact copy.symm.trans flag
  have high : y.digits.length < 3 →
      (total params r shiftRightZeroCount.high).val ≤ digit y.digits 1 := by
    intro few
    have range := h.bound (s := shiftRightZeroAbove) (by decide)
      (by simp only [shiftRightZeroAbove, total, live, short few]; decide)
    rw [highDigit]
    exact Expressions.le28 (by omega) range (by
      simp only [shiftRightZeroAbove]
      rw [scaledAfter_total, highTotal]
      simp only [total]
      grind)
  have low : y.digits.length < 3 →
      (total params r shiftRightZeroCount.high).val = digit y.digits 1 →
      (total params r shiftRightZeroCount.low).val ≤ digit y.digits 0 := by
    intro few same
    have gate := short few
    have gap : total params r shiftRightZeroGap = 0 := by
      have equal : total params r shiftRightZeroCount.high = cell r.cur 120 :=
        Fin.ext (same.trans highDigit)
      unfold shiftRightZeroGap
      rw [scaledAfter_total]
      rw [highTotal] at equal
      simp only [total]
      grind
    have inverse := Stuck.gated_zero h (gate := c 235) (e := c 275 -ₑ (k 1 +ₑ c 238 *ₑ k (-1)))
      (by decide) gate
    have product := h.poly (e := shiftRightZeroGap *ₑ c 239 -ₑ c 275) (by decide)
    have both := h.poly (e := c 235 *ₑ c 238 -ₑ c 240) (by decide)
    simp only [total] at inverse product both
    rw [gap] at product
    rw [gate] at both
    have equal : cell r.cur 238 = 1 := by grind
    have enabled : cell r.cur 240 = 1 := by grind
    have range := h.bound (s := shiftRightZeroBeyond) (by decide)
      (by simp only [shiftRightZeroBeyond, total, live, enabled]; decide)
    rw [lowDigit]
    exact Expressions.le28 (by omega) range (by
      simp only [shiftRightZeroBeyond]
      rw [scaledAfter_total, lowTotal]
      simp only [total]
      grind)
  exact ops.red vRead fun cl => .red_nat_shift_right_zero _ _ _ _ _ _ _ x y v bounded ops.address
    ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ zero
    (ops.lenA ▸ count h (g := shiftRightZeroCount) (by decide) (by decide)
      (show ((0 : F)).val < 24 by decide)) high low cl

include store literals ranks levels routing reads in
/-- `red-nat-shift-right`: `Nat.shiftRight a b` for `b = 24 * q + s` with
`s` below 24 and `q` below the number of limbs of `a` reduces to the
bounded literal that the NatShift request relates to `a`, `q` and `s`. -/
theorem shiftRight_row (h : Active params events shiftRight r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 150).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 150).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 93)) (readExpr d traces (cell r.cur 102)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := differenceHeader 5 93 102 111 126 141 150 1360) h store literals ranks levels
      routing (reads.operator (cls := 13) (start := 1360) rfl) decl ih
  obtain ⟨v, vRead, vLen, vBound, bounded⟩ := boundedResult h store literals reads (out := 102)
    (by decide) (by decide) (by decide)
  have lenA : x.digits.length = (cell r.cur 14).val := ops.lenA
  have boundA : (cell r.cur 14).val < 2 ^ 28 := ops.boundA
  have vLen : v.digits.length = (cell r.cur 104).val := vLen
  have vBound : (cell r.cur 104).val < 2 ^ 28 := vBound
  have length : y.digits.length ≤ 2 :=
    ops.lenB ▸ atMost_le h (col := 23) (n := 2) (low := 201) (by decide) ops.boundB
  have lowDigit : digit y.digits 0 = (cell r.cur 123).val :=
    digitAt h reads (g := shiftRightLow) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have highDigit : digit y.digits 1 = (cell r.cur 120).val :=
    digitAt h reads (g := shiftRightHigh) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have qBound : (cell r.cur 135).val < 2 ^ 28 := h.natBound (by decide)
  have sBound : (cell r.cur 138).val < 2 ^ 28 := h.natBound (by decide)
  have bits : (cell r.cur 138).val < 24 :=
    Nat.lt_succ_of_le (atMost_le h (col := 138) (n := 23) (low := 203) (by decide) sBound)
  have words : ShiftCount (cell r.cur 135).val (cell r.cur 138).val (digit y.digits 0)
      (digit y.digits 1) := by
    have lowEq : cell r.cur 123 = total params r shiftRightCount.low :=
      h.column (rhs := shiftRightCount.low) (by decide)
    have highEq : cell r.cur 120 = total params r shiftRightCount.high :=
      h.column (rhs := shiftRightCount.high) (by decide)
    rw [lowDigit, highDigit, lowEq, highEq]
    exact count h (g := shiftRightCount) (by decide) (by decide) bits
  have inside : (cell r.cur 135).val < x.digits.length := by
    rw [lenA]
    exact (Range.lt28 qBound boundA
      (h.bound (s := ⟨c 5, k (-1) +ₑ c 14 +ₑ c 135 *ₑ k (-1), 239, 240⟩) (by decide) h.live)
      (by simp only [total]; grind)).1
  have limbs : (cell r.cur 14 + cell r.cur 135 * (-1)).val =
      x.digits.length - (cell r.cur 135).val := by
    have same : cell r.cur 14 + cell r.cur 135 * (-1) = cell r.cur 14 - cell r.cur 135 := by grind
    rw [same, val_sub_le (by omega), lenA]
  have fits : v.digits.length ≤ x.digits.length - (cell r.cur 135).val := by
    have range : (total params r (c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135 *ₑ k (-1))).val < 2 ^ 28 :=
      h.bound (s := ⟨c 5, c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135 *ₑ k (-1), 241, 242⟩) (by decide) h.live
    have small : (cell r.cur 104).val +
        (total params r (c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135 *ₑ k (-1))).val < 2013265921 := by omega
    rw [vLen, ← limbs]
    exact le_of_range small (by simp only [total]; grind)
  have request := h.request (bus := 99)
    (message := [c 12, c 102, c 135, c 138, k 1, c 14 +ₑ c 135 *ₑ k (-1)]) (by decide)
  simp only [List.map_cons, List.map_nil, total] at request
  have shift := reads.shift (right := true) request ops.litA vRead
  rw [limbs] at shift
  exact ops.red vRead fun cl => .red_nat_shift_right _ _ _ _ _ _ _ x y v bounded ops.address
    ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ length bits
    words inside fits shift cl

include store literals ranks levels routing reads in
/-- `red-nat-shift-left`: `Nat.shiftLeft a b` for `b = 24 * q + s` with `s`
below 24 reduces to the bounded literal that the NatShift request relates
to `a`, `q` and `s`. The word count of `a` and `q` satisfy the size cap of
the result. -/
theorem shiftLeft_row (h : Active params events shiftLeft r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 153).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 153).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 93)) (readExpr d traces (cell r.cur 102)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := differenceHeader 4 93 102 111 126 141 153 1328) h store literals ranks levels
      routing (reads.operator (cls := 12) (start := 1328) rfl) decl ih
  obtain ⟨v, vRead, vLen, vBound, bounded⟩ := boundedResult h store literals reads (out := 102)
    (by decide) (by decide) (by decide)
  have lenA : x.digits.length = (cell r.cur 14).val := ops.lenA
  have boundA : (cell r.cur 14).val < 2 ^ 28 := ops.boundA
  have vLen : v.digits.length = (cell r.cur 104).val := vLen
  have vBound : (cell r.cur 104).val < 2 ^ 28 := vBound
  have length : y.digits.length ≤ 2 :=
    ops.lenB ▸ atMost_le h (col := 23) (n := 2) (low := 204) (by decide) ops.boundB
  have lowDigit : digit y.digits 0 = (cell r.cur 123).val :=
    digitAt h reads (g := shiftLeftLow) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have highDigit : digit y.digits 1 = (cell r.cur 120).val :=
    digitAt h reads (g := shiftLeftHigh) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have qBound : (cell r.cur 135).val < 2 ^ 28 := h.natBound (by decide)
  have sBound : (cell r.cur 138).val < 2 ^ 28 := h.natBound (by decide)
  have wordBound : (cell r.cur 150).val < 2 ^ 28 := h.natBound (by decide)
  have bits : (cell r.cur 138).val < 24 :=
    Nat.lt_succ_of_le (atMost_le h (col := 138) (n := 23) (low := 206) (by decide) sBound)
  have count : ShiftCount (cell r.cur 135).val (cell r.cur 138).val (digit y.digits 0)
      (digit y.digits 1) := by
    have lowEq : cell r.cur 123 = total params r shiftLeftCount.low :=
      h.column (rhs := shiftLeftCount.low) (by decide)
    have highEq : cell r.cur 120 = total params r shiftLeftCount.high :=
      h.column (rhs := shiftLeftCount.high) (by decide)
    rw [lowDigit, highDigit, lowEq, highEq]
    exact count h (g := shiftLeftCount) (by decide) (by decide) bits
  -- The word count of the first operand and the size cap.
  have wordRequest := h.request (bus := 101) (message := [c 12, c 150]) (by decide)
  simp only [List.map_cons, List.map_nil, total] at wordRequest
  have wordsEq : x.words = (cell r.cur 150).val := reads.words wordRequest ops.litA
  have wordCap : (cell r.cur 150).val ≤ 16777216 :=
    atMost_le h (col := 150) (n := 16777216) (low := 242) (by decide) wordBound
  have words : x.words ≤ base := wordsEq ▸ wordCap
  have wordShift : (cell r.cur 135).val < 2 ^ 26 :=
    Nat.lt_succ_of_le (atMost_le h (col := 135) (n := 67108863) (low := 244) (by decide) qBound)
  have mid : cell r.cur 246 = if 7 < (cell r.cur 138).val then 1 else 0 :=
    less h (g := shiftLeftMid) (left := 7) (right := cell r.cur 138) (by decide) (by decide)
      (by decide) sBound (by simp only [shiftLeftMid, total]; grind)
      (by simp only [shiftLeftMid, total]; grind)
  have top : cell r.cur 252 = if 15 < (cell r.cur 138).val then 1 else 0 :=
    less h (g := shiftLeftTop) (left := 15) (right := cell r.cur 138) (by decide) (by decide)
      (by decide) sBound (by simp only [shiftLeftTop, total]; grind)
      (by simp only [shiftLeftTop, total]; grind)
  have midValue : (cell r.cur 246).val = if 7 < (cell r.cur 138).val then 1 else 0 := by
    rw [mid]
    split <;> rfl
  have topValue : (cell r.cur 252).val = if 15 < (cell r.cur 138).val then 1 else 0 := by
    rw [top]
    split <;> rfl
  have midSmall : (cell r.cur 246).val ≤ 1 := by
    rw [midValue]
    split <;> decide
  have topSmall : (cell r.cur 252).val ≤ 1 := by
    rw [topValue]
    split <;> decide
  have size : x.words * 8 + (cell r.cur 135).val * 3 +
      (if 7 < (cell r.cur 138).val then 1 else 0) +
      (if 15 < (cell r.cur 138).val then 1 else 0) + 1 ≤ base * 8 := by
    have scaledWords : (cell r.cur 150 * 8).val = (cell r.cur 150).val * 8 :=
      val_mul_lt (show (cell r.cur 150).val * 8 < 2013265921 by omega)
    have scaledShift : (cell r.cur 135 * 3).val = (cell r.cur 135).val * 3 :=
      val_mul_lt (show (cell r.cur 135).val * 3 < 2013265921 by omega)
    have first : (cell r.cur 150 * 8 + cell r.cur 135 * 3).val =
        (cell r.cur 150).val * 8 + (cell r.cur 135).val * 3 := by
      rw [val_add_lt (by rw [scaledWords, scaledShift]; omega), scaledWords, scaledShift]
    have second : (cell r.cur 150 * 8 + cell r.cur 135 * 3 + cell r.cur 246).val =
        (cell r.cur 150).val * 8 + (cell r.cur 135).val * 3 + (cell r.cur 246).val := by
      rw [val_add_lt (by rw [first]; omega), first]
    have third : (cell r.cur 150 * 8 + cell r.cur 135 * 3 + cell r.cur 246 + cell r.cur 252).val =
        (cell r.cur 150).val * 8 + (cell r.cur 135).val * 3 + (cell r.cur 246).val +
          (cell r.cur 252).val := by
      rw [val_add_lt (by rw [second]; omega), second]
    have all : (cell r.cur 150 * 8 + cell r.cur 135 * 3 + cell r.cur 246 + cell r.cur 252 + 1).val =
        (cell r.cur 150).val * 8 + (cell r.cur 135).val * 3 + (cell r.cur 246).val +
          (cell r.cur 252).val + 1 := by
      rw [val_add_lt (by rw [third]; show _ + 1 < 2013265921; omega), third]
      rfl
    have range : (total params r (k 134217727 +ₑ c 135 *ₑ k (-3) +ₑ c 150 *ₑ k (-8) +ₑ
        c 246 *ₑ k (-1) +ₑ c 252 *ₑ k (-1))).val < 2 ^ 28 :=
      h.bound (s := ⟨c 4, k 134217727 +ₑ c 135 *ₑ k (-3) +ₑ c 150 *ₑ k (-8) +ₑ
        c 246 *ₑ k (-1) +ₑ c 252 *ₑ k (-1), 258, 259⟩) (by decide) h.live
    have small : (cell r.cur 150 * 8 + cell r.cur 135 * 3 + cell r.cur 246 + cell r.cur 252 + 1).val +
        (total params r (k 134217727 +ₑ c 135 *ₑ k (-3) +ₑ c 150 *ₑ k (-8) +ₑ c 246 *ₑ k (-1) +ₑ
          c 252 *ₑ k (-1))).val < 2013265921 := by
      rw [all]
      omega
    have le := le_of_range (right := 134217728) small (by simp only [total]; grind)
    rw [all, midValue, topValue, ← wordsEq] at le
    exact le
  -- The limbs of the result.
  have limbs : (1 + cell r.cur 14 + cell r.cur 135).val =
      x.digits.length + (cell r.cur 135).val + 1 := by
    have first : ((1 : F) + cell r.cur 14).val = 1 + (cell r.cur 14).val :=
      val_add_lt (show 1 + (cell r.cur 14).val < 2013265921 by omega)
    rw [val_add_lt (by rw [first]; omega), first, lenA]
    omega
  have fits : v.digits.length ≤ x.digits.length + (cell r.cur 135).val + 1 := by
    have range : (total params r (k 1 +ₑ c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135)).val < 2 ^ 28 :=
      h.bound (s := ⟨c 4, k 1 +ₑ c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135, 260, 261⟩) (by decide) h.live
    have small : (cell r.cur 104).val +
        (total params r (k 1 +ₑ c 14 +ₑ c 104 *ₑ k (-1) +ₑ c 135)).val < 2013265921 := by omega
    rw [vLen, ← limbs]
    exact le_of_range small (by simp only [total]; grind)
  have request := h.request (bus := 99)
    (message := [c 12, c 102, c 135, c 138, k 0, k 1 +ₑ c 14 +ₑ c 135]) (by decide)
  simp only [List.map_cons, List.map_nil, total] at request
  have shift := reads.shift (right := false) request ops.litA vRead
  rw [limbs] at shift
  exact ops.red vRead fun cl => .red_nat_shift_left _ _ _ _ _ _ _ x y v bounded ops.address
    ops.decl left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips _ _ length bits
    count words wordShift size fits shift cl

end VLean.K.Judgment.Arithmetic
