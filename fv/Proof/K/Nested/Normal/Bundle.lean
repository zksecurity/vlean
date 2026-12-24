import Proof.K.Nested.Normal.Inert

/-! The stage bundle of a row. The bundle index `b` is a natural, `ps` is a
bit, and the ranged differences leave `b ≤ 2` at `ps = 0` and `3 ≤ b ≤ 4` at
`ps = 1`. The row's `b - ps` is then the stage and the view of the bundle. -/

set_option autoImplicit false
namespace VLean.K.Nested.Normal
open Swirl Expressions
open Judgment.Normal (Active add_val)
open LevelNorm (Member Split on natural)

local notation "c" => Swirl.Expr.cur
local notation "k" => Swirl.Expr.lit
local infixl:65 " +ₑ " => Swirl.Expr.add
local infixl:65 " -ₑ " => Swirl.Expr.sub
local infixl:70 " *ₑ " => Swirl.Expr.mul

/-- A ranged difference above a ranged value adds up without wrapping. -/
theorem val_of_diff {left right diff : F} (leftBound : left.val < 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (eq : diff = right - left) :
    right.val = left.val + diff.val := by
  have sum : left + diff = right := by grind
  have val := congrArg Fin.val sum
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : left.val + diff.val < 2013265921)] at val
  omega

theorem stageOf_le {b : Nat} (le : b ≤ 4) : stageOf b ≤ 3 := by
  unfold stageOf
  split <;> omega

variable {params : Array F} {events : List Event} {m : Member} {r : Frame}

theorem bundle_of_live (live : Active params events m r) {b ps low : Nat}
    (zeros : ∀ z ∈ bundleZeros m.selector ps low, z ∈ m.zeros)
    (splits : ∀ s ∈ bundleSplits m.selector b low, s ∈ m.splits)
    (bound : natural m.selector b ∈ m.splits) :
    cell r.cur ps = psOf (cell r.cur b).val ∧
      (cell r.cur b + cell r.cur ps * (-1 : F)).val = stageOf (cell r.cur b).val ∧
      (cell r.cur b).val ≤ 4 := by
  have small := live.natBound bound
  have isBit := live.poly (e := c ps *ₑ (k (-1) +ₑ c ps)) (zeros _ (by simp [bundleZeros]))
  have lowEq := live.poly (e := k 1 +ₑ c ps *ₑ k (-1) -ₑ c low) (zeros _ (by simp [bundleZeros]))
  have highEq := live.poly (e := c ps -ₑ c (low+1)) (zeros _ (by simp [bundleZeros]))
  simp only [total] at isBit lowEq highEq
  rcases (babyBear_mul_eq_zero _ _).mp isBit with zero | one
  · have gate : total params r (c m.selector *ₑ c low) = 1 := by
      simp only [total, live.live]
      rw [zero] at lowEq
      grind
    have diff := live.bound (s := ⟨c m.selector *ₑ c low, k 2 +ₑ c b *ₑ k (-1), low+2, low+3⟩)
      (splits _ (by simp [bundleSplits])) gate
    simp only [total] at diff
    have le : (cell r.cur b).val ≤ 2 := le28 small diff (right := 2) (by grind)
    refine ⟨by simp only [zero, psOf, le, ↓reduceIte], ?_, by omega⟩
    simp only [zero, stageOf, le, ↓reduceIte]
    exact congrArg Fin.val (by grind : cell r.cur b + 0 * (-1 : F) = cell r.cur b)
  · have one : cell r.cur ps = 1 := by grind
    have gate : total params r (c m.selector *ₑ c (low+1)) = 1 := by
      simp only [total, live.live]
      rw [one] at highEq
      grind
    have above := live.bound
      (s := ⟨c m.selector *ₑ c (low+1), k (-3) +ₑ c b, low+4, low+5⟩)
      (splits _ (by simp [bundleSplits])) gate
    have under := live.bound
      (s := ⟨c m.selector *ₑ c (low+1), k 4 +ₑ c b *ₑ k (-1), low+6, low+7⟩)
      (splits _ (by simp [bundleSplits])) gate
    simp only [total] at above under
    have three : (cell r.cur b).val = 3 + (-3 + cell r.cur b : F).val :=
      val_of_diff (left := 3) (by decide) above (by grind)
    have four : (cell r.cur b).val ≤ 4 := le28 small under (right := 4) (by grind)
    have high : ¬(cell r.cur b).val ≤ 2 := by omega
    refine ⟨by simp only [one, psOf, high, ↓reduceIte], ?_, four⟩
    simp only [one, stageOf, high, ↓reduceIte]
    rw [(by grind : cell r.cur b + 1 * (-1 : F) = 2 + (-3 + cell r.cur b)),
      add_val (by decide) above]
    change 2 + _ = _
    omega

end VLean.K.Nested.Normal
