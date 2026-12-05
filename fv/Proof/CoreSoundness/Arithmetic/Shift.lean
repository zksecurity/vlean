import Proof.CoreSoundness.Arithmetic.Limbs

set_option autoImplicit false
namespace VLean.Core.Arithmetic

theorem shiftRightDigit {a v : Digits} {q s i : Nat} (small : s < 24)
    (limb : ShiftLimb (digit a (i + q)) (digit a (i + q + 1)) (digit v i) s true) :
    digit v i = (decode a >>> (24 * q + s)) / base ^ i % base := by
  obtain ⟨al,ah,bl,bh,h1,h2,eq1,h3,h4,eq2,eqv⟩ := limb
  simp only [↓reduceIte] at eq1 eq2 eqv h1 h2 h3 h4
  apply digitExt
  intro j hj
  rw [eqv, packedBits _ _ _ _ _ _ s (24-s) eq2 eq1 h3 h1 h2 j, Nat.testBit_shiftRight]
  split
  · rw [digitBit _ _ _ (by omega)]
    congr 1 <;> omega
  · have hj' : j - (24 - s) < s := by omega
    simp only [hj', decide_true, Bool.and_true, digitBit _ _ _ (Nat.lt_trans hj' small)]
    congr 1 <;> omega

theorem shiftLeftDigit {a v : Digits} {q s i : Nat} (small : s < 24)
    (limb : ShiftLimb (if i < q then 0 else digit a (i - q))
        (if q < i then digit a (i - q - 1) else 0) (digit v i) s false) :
    digit v i = (decode a <<< (24 * q + s)) / base ^ i % base := by
  obtain ⟨al,ah,bl,bh,h1,h2,eq1,h3,h4,eq2,eqv⟩ := limb
  simp only [Bool.false_eq_true, ↓reduceIte] at eq1 eq2 eqv h1 h2 h3 h4
  apply digitExt
  intro j hj
  rw [eqv, packedBits _ _ _ _ _ _ (24-s) s eq1 eq2 h1 h3 h4 j, Nat.testBit_shiftLeft]
  split <;> rename_i side
  · split <;> rename_i pos
    · have hbit : j + (24 - s) < 24 := by omega
      simp only [digitBit _ _ _ hbit, show 24 * i + j ≥ 24 * q + s by omega,
        decide_true, Bool.true_and]
      congr 1 <;> omega
    · simp [show ¬ 24 * i + j ≥ 24 * q + s by omega]
  · have hbit : j - s < 24 := by omega
    simp only [show j - s < 24 - s by omega, decide_true, Bool.and_true]
    split <;> rename_i pos
    · simp [show ¬ 24 * i + j ≥ 24 * q + s by omega]
    · simp only [digitBit _ _ _ hbit, show 24 * i + j ≥ 24 * q + s by omega,
        decide_true, Bool.true_and]
      congr 1 <;> omega

end VLean.Core.Arithmetic
