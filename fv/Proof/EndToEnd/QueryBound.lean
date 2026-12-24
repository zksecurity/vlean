import Proof.EndToEnd.TheoremRow

/-! A closed upper bound for the ideal game. The numerator counts
the zero digest and all pairs of distinct exposed inputs. -/

set_option autoImplicit false
open scoped ENNReal
namespace VLean.EndToEnd

private theorem target_sum (q : Nat) :
    (∑ i ∈ Finset.range q, (i + 1)) = q * (q + 1) / 2 := by
  have h := Finset.sum_range_id (q + 1)
  rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.add_zero, Nat.mul_comm] at h
  exact h

/-- At most Q distinct pairs are charged, across all phases and both
directions. The last fresh pair has at least N² + 1 - Q possible answers. -/
theorem errorBound_le_closed {q Q : Nat} (cap : q ≤ Q) (fits : Q ≤ N * N) :
    errorBound q ≤ (↑(Q * (Q + 1) / 2 * N) : ℝ≥0∞) / ↑(N * N + 1 - Q) := by
  unfold errorBound
  refine le_trans (min_le_right _ _) ?_
  rw [min_eq_left (cap.trans fits), ← target_sum, Finset.sum_mul, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono cap)
    (fun _ _ _ => bot_le))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← div_eq_mul_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have earlier := Finset.mem_range.mp hi
  exact ENNReal.div_le_div le_rfl (Nat.cast_le.mpr (by omega))

theorem errorBound_lt_two_to_neg_128 {q : Nat} (cap : q ≤ 2 ^ 60) :
    errorBound q < 1 / 2 ^ 128 := by
  refine lt_of_le_of_lt (errorBound_le_closed cap (by decide)) ?_
  have positive : (↑(N * N + 1 - 2 ^ 60 : Nat) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N * N + 1 - 2 ^ 60 ≠ 0 by decide)
  rw [ENNReal.lt_div_iff_mul_lt (.inl (by positivity)) (.inl (by simp)),
    mul_comm _ (2 ^ 128), ← mul_div_assoc,
    ENNReal.div_lt_iff (.inl positive) (.inl (ENNReal.natCast_ne_top _)),
    one_mul, ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_lt]
  decide

/-- A concrete specialization of the checked-row result. -/
theorem theoremRow_bound_128 {key : Swirl.OracleCircuit} (check : AdmissionKey key)
    (a : Prover) (b : Budget) (cap : b.pairs ≤ 2 ^ 60) :
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game (systemFor key) a b] {result | ∃ c, result = some c ∧ ¬TheoremRow key b.pairs c} <
      1 / 2 ^ 128 :=
  lt_of_le_of_lt (theoremRow_bound check a b) (errorBound_lt_two_to_neg_128 cap)

end VLean.EndToEnd
