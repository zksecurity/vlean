import Proof.K.Literals.Bounded.Layout
import Proof.K.Literals.Bounded.Arithmetic

set_option autoImplicit false
namespace VLean.K.Literals.Bounded
open Swirl Expressions
local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

variable {key : OracleCircuit} {params : Array F} {events : List Event}
  {a : Air} {r : Frame} {out : List Event}

private theorem empty_bit (shape : checkHeader a = true) (accepted : row a params r = some out)
    (natural : cell r.cur 14 = 1) :
    (cell r.cur 3 = 0 → cell r.cur 15 = 1) ∧ (cell r.cur 3 ≠ 0 → cell r.cur 15 = 0) := by
  have prod := zero_at shape accepted
    (poly := c 14 *ₑ (c 3 *ₑ c 15)) (by simp [requirements, Expressions.zeroTest])
  have inv := zero_at shape accepted
    (poly := c 14 *ₑ (c 3 *ₑ c 16 -ₑ minus (k 1) (c 15)))
    (by simp [requirements, Expressions.zeroTest, minus])
  simp only [total_minus, total, natural, Fin.one_mul] at prod inv
  refine ⟨?_, fun ne => ((babyBear_mul_eq_zero _ _).mp prod).resolve_left ne⟩
  intro eq
  rw [eq] at inv
  grind

/-- A natural header uses zero as the top limb when its payload is empty.
Otherwise the checked row requests the actual digit at count minus one. -/
theorem top_cases (h : Active key params events .header a r out)
    (checked : checkInventory key = true) (natural : cell r.cur 14 = 1)
    (countSmall : (cell r.cur 3).val < 2 ^ 28) :
    ((cell r.cur 3).val = 0 ∧ cell r.cur 18 = 0) ∨
    (∃ pos : F, pos.val = (cell r.cur 3).val - 1 ∧
      ((95, [cell r.cur 1, pos, cell r.cur 18]), (1 : F)) ∈ events) := by
  have shape := header_check checked h.airAt
  have test := empty_bit shape h.accepted natural
  have gate := zero_at shape h.accepted (poly := nonemptyGate) (by simp [requirements])
  simp only [nonemptyGate, total_minus, total, natural, Fin.one_mul] at gate
  by_cases empty : cell r.cur 3 = 0
  · have off : cell r.cur 17 = 0 := by rw [test.1 empty] at gate; grind
    have top := zero_at shape h.accepted (poly := emptyTop) (by simp [requirements])
    simp only [emptyTop, total_minus, total, natural, off] at top
    exact .inl ⟨congrArg Fin.val empty, by grind⟩
  · have on : cell r.cur 17 = 1 := by rw [test.2 empty] at gate; grind
    have sent := h.included _ (L.row_emit h.accepted
      (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp shape).1).2))
    change ((95, [cell r.cur 1, -1 + cell r.cur 3, cell r.cur 18]), cell r.cur 17) ∈ events at sent
    rw [on] at sent
    have pred := Expressions.valPred countSmall test
    rw [test.2 empty] at pred
    have eq : (-1 : F) + cell r.cur 3 = cell r.cur 3 - (1 - 0) := by grind
    exact .inr ⟨_, eq ▸ pred, sent⟩

private theorem comparison_bit {threshold : F} {bit : Nat}
    (h : Active key params events .header a r out)
    (shape : checkHeader a = true) (bounds : Range.LookupBounds events)
    (natural : cell r.cur 14 = 1) (topBound : (cell r.cur 18).val < 2 ^ 28)
    (thresholdBound : threshold.val < 2 ^ 28)
    (mem : ∀ req ∈ comparison threshold bit, req ∈ requirements) :
    (cell r.cur bit).val = if threshold.val < (cell r.cur 18).val then 1 else 0 := by
  have b := zero_at shape h.accepted (mem _ (by simp [comparison] :
    Requirement.zero (c 14 *ₑ (c bit *ₑ (k (-1) +ₑ c bit))) ∈ comparison threshold bit))
  have g := zero_at shape h.accepted (mem _ (by simp [comparison] :
    Requirement.zero (c 14 *ₑ c bit -ₑ c (bit + 1)) ∈ comparison threshold bit))
  simp only [total, natural, Fin.one_mul] at b g
  have binary := babyBear_bit (cell r.cur bit) (by grind)
  rcases binary with off | on
  · have offGate : cell r.cur (bit + 1) = 0 := by grind
    have split := split_at shape h.accepted h.included bounds
      (mem _ (by simp [comparison] :
        Requirement.split (minus (c 14) (c (bit+1))) (minus (k threshold) (c 18))
          (bit+4) (bit+5) ∈ comparison threshold bit))
      (by simp only [total_minus, total, natural, offGate]; decide)
    have le := Literals.le28 (right := threshold) topBound split (by simp only [total_minus, total])
    simp [off, Nat.not_lt_of_ge le]
  · have onGate : cell r.cur (bit + 1) = 1 := by grind
    have split := split_at shape h.accepted h.included bounds
      (mem _ (by simp [comparison] :
        Requirement.split (c (bit+1)) (k (-threshold - 1) +ₑ c 18)
          (bit+2) (bit+3) ∈ comparison threshold bit)) onGate
    have lt := (Range.lt28 thresholdBound topBound split
      (by simp only [total]; grind)).1
    simp [on, lt]

private theorem mul_small {x y : F} (h : x.val * y.val < 2013265921) :
    (x * y).val = x.val * y.val := by
  rw [Fin.val_mul, Nat.mod_eq_of_lt h]

/-- Recover the rounded word count and cap using both limbs of every active
split. The padding equation is lifted to Nat using the count and word ranges. -/
theorem header_word_count (h : Active key params events .header a r out)
    (checked : checkInventory key = true) (bounds : Range.LookupBounds events)
    (natural : cell r.cur 14 = 1) (fits : cell r.cur 42 = 1)
    (countSmall : (cell r.cur 3).val < 2 ^ 28)
    (topSmall : (cell r.cur 18).val < Core.Arithmetic.base) :
    (cell r.cur 31).val = (byteCount (cell r.cur 3).val (cell r.cur 18).val + 7) / 8 ∧
      (cell r.cur 31).val ≤ Core.Arithmetic.base := by
  have shape := header_check checked h.airAt
  have split {gate value : Swirl.Expr} {lo hi : Nat}
      (mem : Requirement.split gate value lo hi ∈ requirements) (on : total params r gate = 1) :=
    split_at shape h.accepted h.included bounds mem on
  have words := split (gate := c 14) (value := c 31) (lo := 32) (hi := 33)
    (by simp [requirements]) natural
  have wordsDiff := split (gate := c 14) (value := minus (k 134217727) (c 31))
    (lo := 34) (hi := 35) (by simp [requirements]) natural
  have wordsSmall : (cell r.cur 31).val < 2 ^ 27 :=
    (Range.lt28 (right := (134217728 : F)) words (by decide) wordsDiff (by
      simp only [total_minus, total]
      grind)).1
  have fitsDiff := split (gate := c 42) (value := minus (k 16777216) (c 31))
    (lo := 43) (hi := 44) (by simp [requirements]) fits
  have capped := (Range.lt28 (right := (16777217 : F)) words (by decide) fitsDiff (by
    simp only [total_minus, total]
    grind)).1
  have pad := split (gate := c 14) (value := padding) (lo := 36) (hi := 37)
    (by simp [requirements]) natural
  have padDiff := split (gate := c 14) (value := paddingDiff) (lo := 38) (hi := 39)
    (by simp [requirements]) natural
  have padEq : total params r padding + total params r paddingDiff = 7 := by
    simp only [padding, paddingDiff, total]
    grind
  have padValues := congrArg Fin.val padEq
  rw [add_small (by omega : (total params r padding).val +
    (total params r paddingDiff).val < 2013265921)] at padValues
  change _ = 7 at padValues
  have topBound := topSmall.trans (by decide : Core.Arithmetic.base < 2 ^ 28)
  have mid := comparison_bit h shape bounds natural topBound (threshold := 255) (bit := 19)
    (by decide) (fun req mem => by simp [requirements, mem])
  have high := comparison_bit h shape bounds natural topBound (threshold := 65535) (bit := 25)
    (by decide) (fun req mem => by simp [requirements, mem])
  change (cell r.cur 19).val = (if 255 < (cell r.cur 18).val then 1 else 0) at mid
  change (cell r.cur 25).val = (if 65535 < (cell r.cur 18).val then 1 else 0) at high
  have midSmall : (cell r.cur 19).val ≤ 1 := by split at mid <;> omega
  have highSmall : (cell r.cur 25).val ≤ 1 := by split at high <;> omega
  have empty := empty_bit shape h.accepted natural
  have emptyVal : (cell r.cur 15).val = if (cell r.cur 3).val = 0 then 1 else 0 := by
    split
    · next eq => exact congrArg Fin.val (empty.1 (Fin.ext eq))
    · next ne => exact congrArg Fin.val (empty.2 (fun eq => ne (congrArg Fin.val eq)))
  have emptySmall : (cell r.cur 15).val ≤ 1 := by split at emptyVal <;> omega
  -- Moving the negative coefficients across the equality leaves two
  -- nonnegative sums. Both fit in the field by the recovered bounds.
  have affine : total params r padding + cell r.cur 3 * 3 + cell r.cur 15 * 3 +
      cell r.cur 19 + cell r.cur 25 = 2 + cell r.cur 31 * 8 := by
    simp only [padding, total]
    grind
  have countMul : (cell r.cur 3 * (3 : F)).val = (cell r.cur 3).val * 3 :=
    mul_small (by change (cell r.cur 3).val * 3 < 2013265921; omega)
  have emptyMul : (cell r.cur 15 * (3 : F)).val = (cell r.cur 15).val * 3 :=
    mul_small (by change (cell r.cur 15).val * 3 < 2013265921; omega)
  have wordMul : (cell r.cur 31 * (8 : F)).val = (cell r.cur 31).val * 8 :=
    mul_small (by change (cell r.cur 31).val * 8 < 2013265921; omega)
  have values := congrArg Fin.val affine
  simp only [Fin.val_add, countMul, emptyMul, wordMul] at values
  change
    (((((total params r padding).val + (cell r.cur 3).val * 3) % 2013265921 +
       (cell r.cur 15).val * 3) % 2013265921 + (cell r.cur 19).val) % 2013265921 +
       (cell r.cur 25).val) % 2013265921 = (2 + (cell r.cur 31).val * 8) % 2013265921 at values
  have exactValues : (total params r padding).val + (cell r.cur 3).val * 3 +
      (cell r.cur 15).val * 3 + (cell r.cur 19).val + (cell r.cur 25).val =
        2 + (cell r.cur 31).val * 8 := by omega
  constructor
  · rw [byteCount, ← mid, ← high]
    split at emptyVal <;> omega
  · change (cell r.cur 31).val < 16777217 at capped
    exact Nat.le_of_lt_succ capped

end VLean.K.Literals.Bounded
