import Proof.K.Judgment.Arithmetic.Operands

/-! The Red cases of `Rule::power_reduction` in AIR 223
(`group-natural-product`): `red-nat-pow-base`. -/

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
  (reads : Reads params d Γ.1 traces events)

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

end VLean.K.Judgment.Arithmetic
