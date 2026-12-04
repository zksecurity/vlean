import Proof.CoreSoundness.Natural
set_option autoImplicit false
namespace VLean.CoreSoundness.Natural
open VLean.Core.Arithmetic VLean.Core.Primitive

theorem sumValue {x y v : Literal} (h : Sum x y v) :
    decode v.digits = decode x.digits + decode y.digits := by
  have eq := addition _ _ _ _ _ h
  rw [fullTake x.digits _ (by omega), fullTake y.digits _ (by omega),
    fullTake v.digits _ (by omega)] at eq
  simpa using eq.symm

theorem emptyValue {x : Literal} (h : x.digits.length = 0) : decode x.digits = 0 := by
  simp [List.length_eq_zero_iff.mp h,decode]

private theorem zeroDigits (xs : Digits) (h : decode xs = 0) :
    xs = [] ∨ xs.getLast? = some 0 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    simp [decode,base] at h
    rcases ih (by omega) with rfl | last
    · right; simpa using h.1
    · cases xs with
      | nil => cases last
      | cons => exact Or.inr last

theorem positiveValue {x : Literal} (h : 0 < x.digits.length) : 0 < decode x.digits := by
  by_cases hz : 0 < decode x.digits
  · exact hz
  rcases zeroDigits x.digits (by omega) with empty | last
  · simp [empty] at h
  · exact (x.canonical last).elim

end VLean.CoreSoundness.Natural
