import Init

set_option autoImplicit false
namespace VLean.Swirl

private abbrev p := 2013265921

/-- Split the interval to keep the kernel's recursion depth logarithmic. -/
private def checkDivisors : Nat → Nat → Bool
  | 0, lo => p % lo != 0
  | n + 1, lo => checkDivisors n lo && checkDivisors n (lo + 2 ^ n)

private theorem checked (d n lo : Nat) (h : checkDivisors n lo = true)
    (l : lo ≤ d) (r : d < lo + 2 ^ n) : ¬ d ∣ p := by
  induction n generalizing lo with
  | zero =>
    have : lo = d := by simp at r; omega
    subst lo
    simp [checkDivisors] at h
    exact fun dvd => h (Nat.mod_eq_zero_of_dvd dvd)
  | succ n ih =>
    simp only [checkDivisors, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at r
    by_cases cond : d < lo + 2 ^ n
    · exact ih lo h.1 l cond
    · exact ih (lo + 2 ^ n) h.2 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
private theorem small : checkDivisors 16 2 = true := by decide +kernel

theorem babyBear_mul_eq_zero (x y : Fin 2013265921) :
    x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have div : p ∣ x.val * y.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
    obtain ⟨a, b, ax, by', eq⟩ := Nat.dvd_mul.mp div
    by_cases hx : x.val = 0
    · exact Or.inl (Fin.ext hx)
    by_cases hy : y.val = 0
    · exact Or.inr (Fin.ext hy)
    have al := Nat.le_of_dvd (by omega : 0 < x.val) ax
    have bl := Nat.le_of_dvd (by omega : 0 < y.val) by'
    have hdiv (a b : Nat) (eq : a * b = p) (bl : b < p) : 65538 ≤ a := by
      have ha : 2 ≤ a := by
        match a with
        | 0 => simp [p] at eq
        | 1 => simp [p] at eq bl; omega
        | _ + 2 => omega
      exact Nat.le_of_not_gt fun lt => checked a 16 2 small ha lt ⟨b, eq.symm⟩
    have big := Nat.mul_le_mul (hdiv a b eq (Nat.lt_of_le_of_lt bl y.isLt))
      (hdiv b a (by rw [Nat.mul_comm, eq]) (Nat.lt_of_le_of_lt al x.isLt))
    rw [eq] at big
    contradiction
  · rintro (rfl | rfl) <;> grind

theorem babyBear_bit (x : Fin 2013265921) (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases (babyBear_mul_eq_zero _ _).mp h with h | h
  · exact .inl h
  · exact .inr (by grind)

end VLean.Swirl
