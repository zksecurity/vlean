import Proof.K.Judgment.Arithmetic.Operands
import Proof.K.Judgment.Arithmetic.Bits

/-! The Red cases of `Rule::power_reduction` in AIR 223
(`group-natural-product`): `red-nat-pow` and `red-nat-pow-base`. -/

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

variable (store : Store key params pvs heights traces events d)
  (literals : Literals.checkInventory key = true)
  (ranks : Constants.checkDeclarationRanks key = true)
  (levels : ∀ i, d.readLevels i = (Arrays.Kind.level.read traces i).map d.readLevel)
  (routing : Routing key params pvs traces events)
  (reads : RowReads params d Γ.1 traces events)

include store literals ranks levels routing reads in
/-- `red-nat-pow-base`: `Nat.pow a b` for a base literal zero or one and an
exponent of at most two limbs reduces to the literal one when the exponent
is zero, and to the literal of the base otherwise. -/
theorem powBase_row (h : Active params events powBase r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 150).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 150).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 99)) (readExpr d traces (cell r.cur 108)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := productHeader 11 99 108 117 132 141 150 1200) h store literals ranks levels
      routing (reads.operator (cls := 6) (start := 1200) rfl) decl ih
  obtain ⟨v, vRead, vLen, _, bounded⟩ := boundedResult h store literals reads (out := 108)
    (by decide) (by decide) (by decide)
  have length : y.digits.length ≤ 2 :=
    ops.lenB ▸ atMost_le h (col := 29) (n := 2) (low := 187) (by decide) ops.boundB
  have highDigit : digit y.digits 1 = (cell r.cur 126).val :=
    digitAt h reads (g := powBaseHigh) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have high : digit y.digits 1 < 256 := by
    have small : (cell r.cur 126).val < 2 ^ 28 := by
      rw [← highDigit]
      exact Nat.lt_trans (digit_lt _ _) (by decide)
    have le := atMost_le h (col := 126) (n := 255) (low := 203) (by decide) small
    rw [highDigit]
    exact Nat.lt_succ_of_le le
  have shortBase : x.digits.length ≤ 1 :=
    ops.lenA ▸ atMost_le h (col := 20) (n := 1) (low := 205) (by decide) ops.boundA
  have lowDigit : digit x.digits 0 = (cell r.cur 96).val :=
    digitAt h reads (g := powBaseLow) ops.litA ops.lenA ops.boundA (by decide) (by decide)
      (by decide)
  have smallBase : digit x.digits 0 ≤ 1 := by
    have small : (cell r.cur 96).val < 2 ^ 28 := by
      rw [← lowDigit]
      exact Nat.lt_trans (digit_lt _ _) (by decide)
    rw [lowDigit]
    exact atMost_le h (col := 96) (n := 1) (low := 214) (by decide) small
  have test := h.test (value := c 29) (bit := 216) (inverse := 217) (by decide)
  have flag : cell r.cur 216 = cell r.cur 218 := h.column (rhs := c 218) (by decide)
  have atZero : y.digits.length = 0 → v.digits.length = 1 ∧ digit v.digits 0 = 1 := by
    intro empty
    have none : total params r (c 29) = 0 := Fin.ext (ops.lenB.symm.trans empty)
    have on : total params r (c 218) = 1 := by
      rw [ite_eq_left none] at test
      exact flag.symm.trans test
    have count := Stuck.gated_zero h (gate := c 218) (e := c 110 -ₑ k 1) (by decide) on
    have request := Stuck.gated_request h (gate := c 218) (bus := 95)
      (msg := [c 108, k 0, k 1]) (by decide) on
    simp only [total] at count
    simp only [List.map_cons, List.map_nil, total] at request
    have one : cell r.cur 110 = 1 := by grind
    exact ⟨vLen.trans (congrArg Fin.val one), reads.digit request vRead⟩
  have atPositive : y.digits.length ≠ 0 → v.expr = x.expr := by
    intro some
    have present : total params r (c 29) ≠ 0 :=
      fun none => some (ops.lenB.trans (congrArg Fin.val none))
    have off : total params r (k 1 +ₑ c 218 *ₑ k (-1)) = 1 := by
      rw [ite_eq_right present] at test
      simp only [total, ← flag, test]
      decide
    have same := Stuck.gated_zero h (gate := k 1 +ₑ c 218 *ₑ k (-1)) (e := c 108 -ₑ c 18)
      (by decide) off
    simp only [total] at same
    have ids : cell r.cur 108 = cell r.cur 18 := by grind
    exact vRead.symm.trans ((congrArg (readExpr d traces) ids).trans ops.litA)
  exact ops.red vRead fun cl => .red_nat_pow_base _ _ _ _ _ _ _ x y v bounded ops.address ops.decl
    left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips length high shortBase
    smallBase atZero atPositive cl

include store literals ranks levels routing reads in
/-- `red-nat-pow`: `Nat.pow a b` for an exponent of at most two limbs whose
high limb is at most one reduces to the bounded literal that the NatPower
request relates to the base and the exponent. The product of the word
count of the base and the exponent is at most the base of the limbs. -/
theorem pow_row (h : Active params events pow r)
    (decl : Constants.ReadsConstType key params pvs traces events d Γ (cell r.cur 150).val)
    (ih : Point.Below key params pvs traces events (d.reading traces) Γ (cell r.cur 150).val) :
    Red Γ.1 Γ.2 (readExpr d traces (cell r.cur 96)) (readExpr d traces (cell r.cur 105)) := by
  obtain ⟨x, y, left, right, t, p, ops⟩ :=
    operands (b := productHeader 10 96 105 114 129 138 150 1200) h store literals ranks levels
      routing (reads.operator (cls := 6) (start := 1200) rfl) decl ih
  have request := h.request (bus := 100) (message := [c 18, c 126, c 123, c 105]) (by decide)
  simp only [List.map_cons, List.map_nil, total] at request
  obtain ⟨base, v, baseRead, vRead, power⟩ := reads.power request
  have sameBase : base = x := literal_eq (baseRead.symm.trans ops.litA)
  rw [sameBase] at power
  have bounded : natBounded (decode v.digits) :=
    reads.bounded (h.request (bus := 102) (message := [c 105]) (by decide)) vRead
  have length : y.digits.length ≤ 2 :=
    ops.lenB ▸ atMost_le h (col := 29) (n := 2) (low := 187) (by decide) ops.boundB
  have lowDigit : digit y.digits 0 = (cell r.cur 126).val :=
    digitAt h reads (g := powLow) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have highDigit : digit y.digits 1 = (cell r.cur 123).val :=
    digitAt h reads (g := powHigh) ops.litB ops.lenB ops.boundB (by decide) (by decide)
      (by decide)
  have highSmall : (cell r.cur 123).val < 2 ^ 28 := by
    rw [← highDigit]
    exact Nat.lt_trans (digit_lt _ _) (by decide)
  have high : digit y.digits 1 < 256 := by
    rw [highDigit]
    exact Nat.lt_succ_of_le (atMost_le h (col := 123) (n := 255) (low := 203) (by decide) highSmall)
  have top : digit y.digits 1 ≤ 1 := by
    rw [highDigit]
    exact atMost_le h (col := 123) (n := 1) (low := 205) (by decide) highSmall
  have lowLimb := digit_lt y.digits 0
  -- The word count of the base and its two parts.
  have wordRequest := h.request (bus := 101) (message := [c 18, c 147]) (by decide)
  simp only [List.map_cons, List.map_nil, total] at wordRequest
  have words : x.words = (cell r.cur 147).val := reads.words wordRequest ops.litA
  have wordBits : ∀ i ≤ 26, (cell r.cur (207 + i)).val ≤ 1 :=
    (bits h (b := powWordBits) (by decide) (by decide)).1
  have wordValue : (cell r.cur 147).val = packed r 207 26 :=
    (bits h (b := powWordBits) (by decide) (by decide)).2
  have wordParts := packed_parts (r := r) (start := 207) (a := 11) (b := 14) wordBits
  have wordsSmall : x.words < 2 ^ 27 := by
    rw [words, wordValue]
    exact packed_lt wordBits
  have wl : (total params r (pack 207 11)).val = x.words % 4096 := by
    rw [pack_val (by decide) fun i le => wordBits i (by omega), words, wordValue]
    exact wordParts.1
  have wh : (total params r (pack 219 14)).val = x.words / 4096 := by
    have upper : ∀ i ≤ 14, (cell r.cur (219 + i)).val ≤ 1 := fun i le =>
      (show 207 + (12 + i) = 219 + i by omega) ▸ wordBits (12 + i) (by omega)
    rw [pack_val (by decide) upper, words, wordValue]
    exact wordParts.2
  -- The low limb of the exponent and its two parts.
  have lowBits : ∀ i ≤ 23, (cell r.cur (234 + i)).val ≤ 1 :=
    (bits h (b := powLowBits) (by decide) (by decide)).1
  have lowValue : (cell r.cur 126).val = packed r 234 23 :=
    (bits h (b := powLowBits) (by decide) (by decide)).2
  have lowParts := packed_parts (r := r) (start := 234) (a := 11) (b := 11) lowBits
  have kl : (total params r (pack 234 11)).val = digit y.digits 0 % 4096 := by
    rw [pack_val (by decide) fun i le => lowBits i (by omega), lowDigit, lowValue]
    exact lowParts.1
  have kh : (total params r powHighPart).val =
      digit y.digits 0 / 4096 + digit y.digits 1 * 4096 := by
    have upper : ∀ i ≤ 11, (cell r.cur (246 + i)).val ≤ 1 := fun i le =>
      (show 234 + (12 + i) = 246 + i by omega) ▸ lowBits (12 + i) (by omega)
    have rest : (total params r (pack 246 11)).val = digit y.digits 0 / 4096 := by
      rw [pack_val (by decide) upper, lowDigit, lowValue]
      exact lowParts.2
    have scaled : (cell r.cur 123 * 4096).val = digit y.digits 1 * 4096 := by
      rw [highDigit]
      exact val_mul_lt (show (cell r.cur 123).val * 4096 < 2013265921 by omega)
    have value : total params r powHighPart = cell r.cur 123 * 4096 + total params r (pack 246 11) :=
      packAfter_total _ _ _
    rw [value, val_add_lt (by rw [scaled, rest]; omega), scaled, rest]
    omega
  -- The four products of the parts.
  have wlSmall : x.words % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have whSmall : x.words / 4096 < 32768 := by omega
  have klSmall : digit y.digits 0 % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have khSmall : digit y.digits 0 / 4096 + digit y.digits 1 * 4096 < 8192 := by omega
  have lowSmall := Nat.mul_lt_mul'' wlSmall klSmall
  have firstSmall := Nat.mul_lt_mul'' wlSmall khSmall
  have secondSmall := Nat.mul_lt_mul'' whSmall klSmall
  have highProductSmall := Nat.mul_lt_mul'' whSmall khSmall
  have lowProduct := productColumn h (x := pack 207 11) (y := pack 234 11) (col := 258)
    (by decide) (by rw [wl, kl]; omega)
  have firstCross := productColumn h (x := pack 207 11) (y := powHighPart) (col := 259)
    (by decide) (by rw [wl, kh]; omega)
  have secondCross := productColumn h (x := pack 219 14) (y := pack 234 11) (col := 260)
    (by decide) (by rw [wh, kl]; omega)
  have highProduct := productColumn h (x := pack 219 14) (y := powHighPart) (col := 261)
    (by decide) (by rw [wh, kh]; omega)
  rw [wl, kl] at lowProduct
  rw [wl, kh] at firstCross
  rw [wh, kl] at secondCross
  rw [wh, kh] at highProduct
  -- The size cap.
  have cross : (cell r.cur 259).val + (cell r.cur 260).val ≤ 4096 := by
    have sum : (cell r.cur 259 + cell r.cur 260).val = (cell r.cur 259).val + (cell r.cur 260).val :=
      val_add_lt (by omega)
    have le := Expressions.le28 (left := cell r.cur 259 + cell r.cur 260) (right := 4096)
      (by rw [sum]; omega) (h.bound (s := powCross) (by decide) h.live)
      (by simp only [powCross, total]; grind)
    rw [sum] at le
    exact le
  have one : (cell r.cur 261).val ≤ 1 :=
    atMost_le h (col := 261) (n := 1) (low := 264) (by decide) (by omega)
  have all : (cell r.cur 258).val + (cell r.cur 259).val * 4096 + (cell r.cur 260).val * 4096 +
      (cell r.cur 261).val * 16777216 ≤ 16777216 := by
    have first : (cell r.cur 259 * 4096).val = (cell r.cur 259).val * 4096 :=
      val_mul_lt (show (cell r.cur 259).val * 4096 < 2013265921 by omega)
    have second : (cell r.cur 260 * 4096).val = (cell r.cur 260).val * 4096 :=
      val_mul_lt (show (cell r.cur 260).val * 4096 < 2013265921 by omega)
    have last : (cell r.cur 261 * 16777216).val = (cell r.cur 261).val * 16777216 :=
      val_mul_lt (show (cell r.cur 261).val * 16777216 < 2013265921 by omega)
    have sum : (cell r.cur 258 + cell r.cur 259 * 4096 + cell r.cur 260 * 4096 +
        cell r.cur 261 * 16777216).val = (cell r.cur 258).val + (cell r.cur 259).val * 4096 +
        (cell r.cur 260).val * 4096 + (cell r.cur 261).val * 16777216 := by
      rw [val_add_lt (by rw [val_add_lt (by rw [val_add_lt (by rw [first]; omega), first, second]; omega),
          val_add_lt (by rw [first]; omega), first, second, last]; omega),
        val_add_lt (by rw [val_add_lt (by rw [first]; omega), first, second]; omega),
        val_add_lt (by rw [first]; omega), first, second, last]
    have le := Expressions.le28 (left := cell r.cur 258 + cell r.cur 259 * 4096 +
        cell r.cur 260 * 4096 + cell r.cur 261 * 16777216) (right := 16777216)
      (by rw [sum]; omega) (h.bound (s := powTotal) (by decide) h.live)
      (by simp only [powTotal, total]; grind)
    rw [sum] at le
    exact le
  rw [firstCross, secondCross] at cross
  rw [highProduct] at one
  rw [lowProduct, firstCross, secondCross, highProduct] at all
  have size : PowerSize x (digit y.digits 0) (digit y.digits 1) :=
    ⟨wordsSmall, top, cross, one, by
      show _ + (_ + _) * 4096 + _ * 16777216 ≤ 16777216
      omega⟩
  rw [← lowDigit, ← highDigit] at power
  exact ops.red vRead fun cl => .red_nat_pow _ _ _ _ _ _ _ x y v bounded ops.address ops.decl
    left right ops.leftSteps ops.leftSkips ops.rightSteps ops.rightSkips length high size power cl

end VLean.K.Judgment.Arithmetic
