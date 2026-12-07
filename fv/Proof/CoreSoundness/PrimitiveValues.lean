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

theorem divisionValues {x y q rem prod gap : Literal}
    (h : NatProduct y.digits q.digits prod.digits) (a : Sum prod rem x)
    (b : Sum rem gap y) (nz : 0 < gap.digits.length) :
    decode x.digits / decode y.digits = decode q.digits ∧
    decode x.digits % decode y.digits = decode rem.digits := by
  have prodEq := multiplication _ _ _ h
  have lt : decode rem.digits < decode y.digits := by
    have := positiveValue nz; have := sumValue b; omega
  have pos : 0 < decode y.digits := by omega
  have eq := sumValue a
  rw [prodEq,Nat.add_comm] at eq
  rw [eq,Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem gcdValue {a b d x y u v : Nat} (ha : a = d*x) (hb : b = d*y)
    (bezout : u*a = v*b + d ∨ v*b = u*a + d) : Nat.gcd a b = d := by
  apply Nat.dvd_antisymm
  · have l := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left a b) u
    have r := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right a b) v
    rcases bezout with eq | eq
    · have h := Nat.dvd_sub l r
      rwa [eq,Nat.add_sub_cancel_left] at h
    · have h := Nat.dvd_sub r l
      rwa [eq,Nat.add_sub_cancel_left] at h
  · exact Nat.dvd_gcd ⟨x,ha⟩ ⟨y,hb⟩

end VLean.CoreSoundness.Natural
