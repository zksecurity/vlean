import Spec.Swirl.Expr

/-! No-wrap arithmetic for K's two-limb reconstruction and strict comparison. -/

set_option autoImplicit false
namespace VLean.K.Range

open Swirl

/-- The production split uses a 16-bit low limb and a 12-bit high limb. -/
theorem recombine28 {value lo hi : F}
    (low : lo.val < 2 ^ 16) (high : hi.val < 2 ^ 12)
    (reconstruct : value = lo + hi * (65536 : F)) :
    value.val = lo.val + 65536 * hi.val ∧ value.val < 2 ^ 28 := by
  have max : lo.val + 65536 * hi.val < 2 ^ 28 := by omega
  have hmul : (hi * (65536 : F)).val = 65536 * hi.val := by
    rw [Fin.val_mul]
    change hi.val * 65536 % 2013265921 = 65536 * hi.val
    rw [Nat.mul_comm hi.val, Nat.mod_eq_of_lt (by omega)]
  have eq : value.val = lo.val + 65536 * hi.val := by
    rw [reconstruct, Fin.val_add, hmul, Nat.mod_eq_of_lt (by omega)]
  exact ⟨eq, eq ▸ max⟩

/-- Lift the production equation for `right - left - 1` to an exact Nat
equation. Both rank bounds and the difference bound are explicit. -/
theorem lt28 {left right diff : F}
    (leftBound : left.val < 2 ^ 28) (rightBound : right.val < 2 ^ 28)
    (diffBound : diff.val < 2 ^ 28) (difference : diff = right - left - 1) :
    left.val < right.val ∧ diff.val = right.val - left.val - 1 := by
  have fieldEq : left + 1 + diff = right := by grind
  have sumSmall : left.val + 1 + diff.val < 2013265921 := by omega
  have rightSmall : right.val < 2013265921 := Nat.lt_trans rightBound (by decide)
  have reduced : (left.val + 1 + diff.val) % 2013265921 =
      right.val % 2013265921 := by
    have vals := congrArg Fin.val fieldEq
    rw [Fin.val_add, Fin.val_add] at vals
    change ((left.val + 1) % 2013265921 + diff.val) % 2013265921 = _ at vals
    rw [Nat.mod_eq_of_lt (by omega : left.val + 1 < 2013265921)] at vals
    simpa only [Nat.mod_eq_of_lt rightSmall] using vals
  rw [Nat.mod_eq_of_lt sumSmall, Nat.mod_eq_of_lt rightSmall] at reduced
  omega

end VLean.K.Range
