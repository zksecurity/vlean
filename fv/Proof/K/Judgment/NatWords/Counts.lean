import Proof.K.Literals.Bounded.Counts

/-! Rounded word counts on the natural branch of the literal hash header. -/

set_option autoImplicit false
namespace VLean.K.Judgment.NatWords
open Swirl Expressions Literals Literals.Bounded
open private empty_bit comparison_bit
  mul_small from Proof.K.Literals.Bounded.Counts

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit

/-- The arithmetic constraints of AIR 86 give the rounded word count on
every natural header. This is the word-count portion of
`Literals.Bounded.header_word_count`, using the same split and comparison
lemmas with no fits-gate premise. -/
theorem header_words {key : OracleCircuit} {params : Array F} {events : List Event}
    {a : Air} {r : Frame} {out : List Event} (h : Active key params events .header a r out)
    (checked : Bounded.checkInventory key = true) (bounds : Range.LookupBounds events)
    (natural : cell r.cur 14 = 1)
    (countSmall : (cell r.cur 3).val < 2 ^ 28)
    (topSmall : (cell r.cur 18).val < Core.Arithmetic.base) :
    (cell r.cur 31).val = (byteCount (cell r.cur 3).val (cell r.cur 18).val + 7) / 8 := by
  have shape := header_check checked h.airAt
  have split {gate value : Swirl.Expr} {lo hi : Nat}
      (mem : Requirement.split gate value lo hi ∈ Bounded.requirements) (on : total params r gate = 1) :=
    split_at shape h.accepted h.included bounds mem on
  have words := split (gate := c 14) (value := c 31) (lo := 32) (hi := 33)
    (by simp [Bounded.requirements]) natural
  have wordsDiff := split (gate := c 14) (value := minus (k 134217727) (c 31))
    (lo := 34) (hi := 35) (by simp [Bounded.requirements]) natural
  have wordsSmall : (cell r.cur 31).val < 2 ^ 27 :=
    (Range.lt28 (right := (134217728 : F)) words (by decide) wordsDiff (by
      simp only [total_minus, total]
      grind)).1
  have pad := split (gate := c 14) (value := padding) (lo := 36) (hi := 37)
    (by simp [Bounded.requirements]) natural
  have padDiff := split (gate := c 14) (value := paddingDiff) (lo := 38) (hi := 39)
    (by simp [Bounded.requirements]) natural
  have padEq : total params r padding + total params r paddingDiff = 7 := by
    simp only [padding, paddingDiff, total]
    grind
  have padValues := congrArg Fin.val padEq
  rw [add_small (by omega : (total params r padding).val +
    (total params r paddingDiff).val < 2013265921)] at padValues
  change _ = 7 at padValues
  have topBound := topSmall.trans (by decide : Core.Arithmetic.base < 2 ^ 28)
  have mid := comparison_bit h shape bounds natural topBound (threshold := 255) (bit := 19)
    (by decide) (fun req mem => by simp [Bounded.requirements, mem])
  have high := comparison_bit h shape bounds natural topBound (threshold := 65535) (bit := 25)
    (by decide) (fun req mem => by simp [Bounded.requirements, mem])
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
  rw [byteCount, ← mid, ← high]
  split at emptyVal <;> omega

end VLean.K.Judgment.NatWords
