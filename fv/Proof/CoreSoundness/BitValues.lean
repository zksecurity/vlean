import Proof.CoreSoundness.PrimitiveValues

set_option autoImplicit false
namespace VLean.CoreSoundness.Natural
open VLean.Core.Arithmetic VLean.Core.Primitive

theorem twoDigits (xs : Digits) (len : xs.length ≤ 2) :
    decode xs = digit xs 0 + base * digit xs 1 := by
  rw [← fullTake xs 2 len, takeSucc xs 1, takeSucc xs 0]
  simp [decode]

private theorem decodeBound (xs : Digits) : decode xs < base ^ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [decode,List.length_cons,Nat.pow_succ]
    have := a.isLt
    unfold base at *; omega

private theorem bitBound (xs : Digits) (i : Nat) (len : xs.length ≤ i) :
    decode xs < 2 ^ (24*i) := by
  rw [Nat.pow_mul]
  exact Nat.lt_of_lt_of_le (decodeBound xs) (Nat.pow_le_pow_right (by decide : 0 < base) len)

theorem logicValue {a b v : Digits} {k i : Nat} (h : NatLogic a b v k i)
    (la : a.length ≤ i) (lb : b.length ≤ i) (lv : v.length ≤ i) :
    decode v = (if k = 0 then decode a &&& decode b else if k = 1 then decode a ||| decode b
      else decode a ^^^ decode b) := by
  rw [← fullTake v i lv, bitLogic _ _ _ _ _ h, Nat.mod_eq_of_lt]
  change _ < (2 ^ 24) ^ i
  rw [← Nat.pow_mul]
  split
  · exact Nat.and_lt_two_pow _ (bitBound _ _ lb)
  · split
    · exact Nat.or_lt_two_pow (bitBound _ _ la) (bitBound _ _ lb)
    · exact Nat.xor_lt_two_pow (bitBound _ _ la) (bitBound _ _ lb)

theorem countValue {q s lo hi : Nat} (h : ShiftCount q s lo hi) :
    24*q+s = lo + base*hi := by
  obtain ⟨_,carry,_,_,low,high⟩ := h
  have := Nat.mod_add_div q base
  unfold base at *; omega

theorem leftValue {a v : Digits} {q s : Nat} (h : NatShift a v q s false (a.length+q+1))
    (bits : s < 24) (fits : v.length ≤ a.length+q+1) :
    decode v = decode a <<< (24*q+s) := by
  rw [← fullTake v _ fits,shift _ _ _ _ _ _ h,ite_eq_right (by decide),Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  have lt := Nat.mul_lt_mul_of_pos_right (bitBound a a.length (Nat.le_refl _)) (Nat.two_pow_pos (24*q+s))
  rw [← Nat.pow_add] at lt
  change _ < (2^24) ^ _
  rw [← Nat.pow_mul]; exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem rightValue {a v : Digits} {q s : Nat} (h : NatShift a v q s true (a.length-q))
    (inside : q < a.length) (fits : v.length ≤ a.length-q) :
    decode v = decode a >>> (24*q+s) := by
  rw [← fullTake v _ fits,shift _ _ _ _ _ _ h,ite_eq_left rfl,Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  change _ < (2^24)^_ * 2^_
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.lt_of_lt_of_le (bitBound a _ (Nat.le_refl _)) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem threeDigits {y : Literal} (len : 3 ≤ y.digits.length) : base*base ≤ decode y.digits := by
  obtain ⟨ys,can⟩ := y
  cases ys with
  | nil => contradiction
  | cons a ys =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      have nz : 0 < ys.length := by simp at len; omega
      have valid : ys.getLast? ≠ some 0 := by
        cases ys with
        | nil => simp
        | cons => exact can
      have pos := positiveValue (x := ⟨ys,valid⟩) nz
      change 0 < decode ys at pos
      change base * base ≤ a.val + base * (b.val + base * decode ys)
      unfold base; omega

theorem rightZeroValue {x y : Literal} {bl bh : Nat} (count : ShiftCount x.digits.length 0 bl bh)
    (high : y.digits.length < 3 → bh ≤ digit y.digits 1)
    (low : y.digits.length < 3 → bh = digit y.digits 1 → bl ≤ digit y.digits 0) :
    decode x.digits >>> decode y.digits = 0 := by
  have sz := count.1
  have eq := countValue count
  have blt := (Classical.choose_spec count.2).2.1
  have le : 24*x.digits.length ≤ decode y.digits := by
    by_cases small : y.digits.length < 3
    · rw [twoDigits _ (by omega)]
      have := high small
      specialize low small
      unfold base at *; omega
    · have h := threeDigits (y := y) (by omega)
      unfold base at *; omega
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (bitBound x.digits _ (Nat.le_refl _))
    (Nat.pow_le_pow_right (by decide) le))

end VLean.CoreSoundness.Natural
