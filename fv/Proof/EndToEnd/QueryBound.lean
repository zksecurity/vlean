import Proof.EndToEnd.TheoremRow

/-! A closed upper bound for the ideal game. The numerator counts
the zero digest and all pairs of distinct exposed inputs. -/

set_option autoImplicit false
open scoped ENNReal
namespace VLean.EndToEnd

/-- A repeated subtree can occur at a different position in the tree. With
the same permutation and public setup, checking it again returns the same
result and leaves any extension of the first check's log unchanged. -/
theorem checkTree_replay {cs : Circuits} {pub : Public} {tree : Tree} {p : Equiv.Perm Block}
    {before seen later : Finset Block} {out : Option Export}
    (run : (out, seen) ∈ support ((simulateQ (forward p) (checkTree cs pub tree)).run before))
    (le : seen ⊆ later) :
    (simulateQ (forward p) (checkTree cs pub tree)).run later = pure (out, later) := by
  generalize checkTree cs pub tree = program at run ⊢
  induction program using OracleComp.inductionOn generalizing before with
  | pure result =>
    obtain ⟨rfl, _⟩ := mem_support_forward_pure_iff.mp run
    rfl
  | query_bind x next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, forward_run, pure_bind]
      at run ⊢
    have mem : x ∈ later := le (simulateQ_forward_subset run (Finset.mem_insert_self x before))
    rw [Finset.insert_eq_of_mem mem]
    exact ih (p x) run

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

/-- A lower bound on the numerical expression only. It gives no lower
bound on the probability of accepting a claim without a model. -/
theorem errorBound_ge_triangular {q : Nat} (fits : q ≤ N * N) :
    min 1 ((↑(q * (q + 1) / 2) : ℝ≥0∞) / ↑N) ≤ errorBound q := by
  have pos : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by decide)
  unfold errorBound
  apply min_le_min le_rfl
  rw [min_eq_left fits, ← target_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← div_eq_mul_inv, Nat.cast_add, Nat.cast_one, ← ENNReal.mul_div_mul_right _ _ pos
    (ENNReal.natCast_ne_top _)]
  exact ENNReal.div_le_div le_rfl (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (Nat.sub_le _ _))

/-- Charge a fixed amount per distinct pair up to Q. The rate depends on
Q, since a fresh digest has to avoid up to Q earlier targets. -/
theorem errorBound_le_linear_of_cap {q Q k : Nat} (cap : q ≤ Q) (fits : Q ≤ N * N)
    (pos : 0 < k) (rate : k * (Q + 1) * N ≤ 2 * (N * N + 1 - Q)) :
    errorBound q ≤ (q : ℝ≥0∞) / ↑k := by
  have hd : (↑(N * N + 1 - q : Nat) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show N * N + 1 - q ≠ 0 by omega)
  have hk : (↑k : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt pos
  refine le_trans (errorBound_le_closed le_rfl (cap.trans fits)) ?_
  rw [ENNReal.le_div_iff_mul_le (.inl hk) (.inl (ENNReal.natCast_ne_top _)),
    mul_comm _ (↑k : ℝ≥0∞), ← mul_div_assoc, ENNReal.div_le_iff hd (ENNReal.natCast_ne_top _),
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  calc
    _ = k * (q * (q + 1) / 2 * 2) * N := by ring
    _ ≤ k * (q * (Q + 1)) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      ((Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left q (Nat.succ_le_succ cap))))
    _ = q * (k * (Q + 1) * N) := by ring
    _ ≤ q * (2 * (N * N + 1 - q)) := Nat.mul_le_mul_left q
      (rate.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left cap _)))
    _ = _ := by ring

theorem errorBound_linear_60 {q : Nat} (cap : q ≤ 2 ^ 60) :
    errorBound q ≤ (q : ℝ≥0∞) / 2 ^ 188 := by
  rw [← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_pow]
  exact errorBound_le_linear_of_cap cap (by decide) (by decide) (by decide)

/-- A single linear upper bound over the full range of budgets. -/
theorem errorBound_linear (q : Nat) : errorBound q ≤ (q : ℝ≥0∞) / 2 ^ 124 := by
  rw [← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_pow]
  by_cases cap : q ≤ 2 ^ 124
  · exact errorBound_le_linear_of_cap cap (by decide) (by decide) (by decide)
  refine le_trans (min_le_left _ _) ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (ENNReal.natCast_ne_top _)),
    one_mul, Nat.cast_le]
  exact le_of_not_ge cap

theorem errorBound_mono : Monotone errorBound := by
  intro q r le
  apply min_le_min le_rfl
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (min_le_min le le_rfl)) (fun _ _ _ => bot_le)

/-- At these budgets the numerical bound gives no information beyond
the universal upper bound on a probability. -/
theorem errorBound_eq_one {q : Nat} (cap : 2 ^ 125 ≤ q) : errorBound q = 1 := by
  apply le_antisymm (min_le_left _ _)
  apply le_trans _ (errorBound_mono cap)
  apply le_trans _ (errorBound_ge_triangular (by decide))
  refine le_min le_rfl ?_
  have hd : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by decide)
  rw [ENNReal.le_div_iff_mul_le (.inl hd) (.inl (ENNReal.natCast_ne_top _)),
    one_mul, Nat.cast_le]
  decide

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
    (a : Prover) (q : Nat) (cap : q ≤ 2 ^ 60) :
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game (systemFor key) a q] {result | ∃ c, result = some c ∧ ¬TheoremRow key q c} <
      1 / 2 ^ 128 :=
  lt_of_le_of_lt (theoremRow_bound check a q) (errorBound_lt_two_to_neg_128 cap)

end VLean.EndToEnd
