import Spec.Rules.NatArithmetic

set_option autoImplicit false
namespace VLean.Core.Arithmetic

theorem takeSucc (xs : Digits) (i : Nat) :
    decode (xs.take (i + 1)) = decode (xs.take i) + base ^ i * digit xs i := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [digit, decode]
  | succ i ih =>
    cases xs with
    | nil => simp [decode, digit]
    | cons x xs =>
      simp only [List.take_succ_cons, decode, Nat.pow_succ]
      change _ = _ + _ * digit xs i
      rw [ih]
      grind

theorem fullTake (xs : Digits) (i : Nat) (h : xs.length ≤ i) :
    decode (xs.take i) = decode xs := by rw [List.take_of_length_le h]

theorem decodeDrop (xs : Digits) (i : Nat) :
    decode (xs.drop i) = digit xs i + base * decode (xs.drop (i + 1)) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp [digit, decode]
  | succ i ih => cases xs with
    | nil => simp [decode, digit]
    | cons x xs => exact ih xs

theorem oneDigit (xs : Digits) (h : xs.length ≤ 1) : decode xs = digit xs 0 := by
  rw [← fullTake xs 1 h, takeSucc xs 0]
  simp [decode]

theorem digitOfValue (xs : Digits) (i : Nat) :
    digit xs i = decode xs / base ^ i % base := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [decode, digit]
    | cons x xs =>
      simp [decode, digit, Nat.mod_eq_of_lt x.isLt, base]
  | succ i ih =>
    cases xs with
    | nil => simp [decode, digit]
    | cons x xs =>
      change digit xs i = (x.val + base * decode xs) / base ^ (i + 1) % base
      rw [ih, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      simp [base, Nat.div_eq_of_lt x.isLt, Nat.add_mul_div_left]

theorem bitSums (a b : Nat) :
    (a ||| b) + (a &&& b) = a + b ∧ (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | pos
    · simp
    obtain ⟨orHigh, xorHigh⟩ := ih pos (a := a / 2)
    have aand : (a &&& b) % 2 = a % 2 &&& b % 2 := Nat.and_mod_two_pow (n := 1)
    have oor := Nat.or_mod_two (a := a) (b := b)
    have xxor : (a ^^^ b) % 2 = a % 2 ^^^ b % 2 := Nat.xor_mod_two_pow (n := 1)
    have := Nat.or_div_two (a := a) (b := b)
    have := Nat.and_div_two (a := a) (b := b)
    have := Nat.xor_div_two (a := a) (b := b)
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rw [ha, hb] at aand oor xxor <;>
      simp only [Nat.zero_xor, Nat.xor_zero, Nat.xor_self, Nat.zero_and, Nat.and_zero, Nat.and_self,
        Nat.zero_or, Nat.or_zero, Nat.or_self] at aand oor xxor <;> omega

theorem digitBit (xs : Digits) (i j : Nat) (hj : j < 24) :
    (digit xs i).testBit j = (decode xs).testBit (24 * i + j) := by
  rw [digitOfValue]
  change ((decode xs / (2 ^ 24) ^ i) % 2 ^ 24).testBit j = _
  rw [← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, Nat.add_comm]

theorem packedBits (x y low high low' high' k t : Nat)
    (hx : x = low + 2 ^ k * high) (hy : y = low' + 2 ^ k * high')
    (hl : low < 2 ^ k) (hl' : low' < 2 ^ k) (hh : high' < 2 ^ t)
    (j : Nat) :
    (2 ^ t * low + high').testBit j =
      (if j < t then y.testBit (j + k) else x.testBit (j - t) && decide (j - t < k)) := by
  rw [Nat.testBit_two_pow_mul_add _ hh, hx, hy, Nat.add_comm low, Nat.add_comm low',
      Nat.testBit_two_pow_mul_add _ hl, Nat.testBit_two_pow_mul_add _ hl']
  by_cases h : j < t
  · simp [h, show ¬ j + k < k by omega]
  · simp only [h, ↓reduceIte]
    by_cases hk : j - t < k
    · simp [hk]
    · simp [hk, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hk)))]

theorem halfProduct (al ah bl bh lo hi bridge u carry dv : Nat)
    (cross : al * bh + ah * bl = lo + hi * 4096)
    (low : u + carry + al * bl + lo * 4096 = dv + bridge * base) :
    u + carry + (al + ah * 4096) * (bl + bh * 4096) =
      dv + base * (ah * bh + hi + bridge) := by
  unfold base at *
  have scaled := congrArg (· * 4096) cross
  grind

theorem numberDigitBits (n i : Nat) (j : Nat) (hj : j < 24) :
    (n / base ^ i % base).testBit j = n.testBit (24 * i + j) := by
  change ((n / (2 ^ 24) ^ i) % 2 ^ 24).testBit j = _
  rw [← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, Nat.add_comm]

theorem digitExt (xs : Digits) (n i : Nat)
    (h : ∀ j < 24, (digit xs i).testBit j = n.testBit (24 * i + j)) :
    digit xs i = n / base ^ i % base := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 24
  · rw [numberDigitBits _ _ _ hj, h j hj]
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hj)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (xs[i]?.getD 0).isLt le)).trans
      (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < base)) le)).symm

end VLean.Core.Arithmetic
