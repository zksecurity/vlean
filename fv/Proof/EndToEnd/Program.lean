import Proof.EndToEnd.Exposure
import Proof.EndToEnd.Program.Logs
import Proof.EndToEnd.Program.Execution

/-! Lift the single fresh-query counting bound to arbitrary adaptive programs. -/

set_option autoImplicit false
set_option maxRecDepth 1024
open scoped ENNReal
open OracleComp MeasureTheory

namespace VLean.EndToEnd.Exposure

attribute [local irreducible] completions failureMass uniformSample

private noncomputable def hazard (i : Nat) : ℝ≥0∞ :=
  ((i + 1) * N : ℝ≥0∞) / ↑(N * N - i)

private noncomputable def remaining (q i : Nat) : ℝ≥0∞ :=
  ∑ j ∈ Finset.Ico i (min q (N * N)), hazard j

private theorem remaining_step {q i : Nat} (h : i < min q (N * N)) :
    remaining q i = hazard i + remaining q (i + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot h hazard

open scoped Classical in
private theorem step_le_hazard (step : StepBound) {p : Perm} {s : Finset Block}
    (r : Request) (hg : ¬ Bad p s) (hf : input p r ∉ s) (hi : s.card < N * N) :
    (((completions p s).filter fun u => Bad u (insert (input u r) s)).card : ℝ≥0∞) ≤
      (completions p s).card * hazard s.card := by
  classical
  have hd : (↑(N * N - s.card) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.sub_pos_of_lt hi))
  rw [hazard, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hd)
    (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast step p s r hg hf

/-- Each answer fiber contributes at most its size times the remaining hazard
when the extended log is good. A fiber with a bad log contributes at most its size. -/
private theorem sum_fresh_le {α : Type} (step : StepBound) (q : Nat)
    (p : Perm) (s : Finset Block) (r : Request) (k : Block → OracleComp proverSpec α)
    (ih : ∀ b u t, ¬ Bad u t →
      ∑ v ∈ completions u t, failureMass q v t (k b) ≤
        (completions u t).card * remaining q t.card)
    (hg : ¬ Bad p s) (hf : input p r ∉ s) :
    ∑ u ∈ completions p s,
        failureMass q u (insert (input u r) s) (k (answer u r)) ≤
      (completions p s).card * remaining q s.card := by
  classical
  let c := completions p s
  have hcard : ∀ u ∈ c, (insert (input u r) s).card = s.card + 1 :=
    fun u hu => Finset.card_insert_of_notMem (input_not_mem_of_completion r hu hf)
  by_cases hq : s.card < q
  · have hi : s.card < N * N := by
      have h := Finset.card_le_univ (s := insert (input p r) s)
      rw [Finset.card_insert_of_notMem hf, card_block] at h
      exact h
    let a := remaining q (s.card + 1)
    let weight (u : Perm) : ℝ≥0∞ := if Bad u (insert (input u r) s) then 1 else a
    have hm : (c : Set Perm).MapsTo (fun u => answer u r)
        (c.image (fun u => answer u r)) := fun u hu => Finset.mem_image_of_mem _ hu
    have hsum : ∑ u ∈ c, failureMass q u (insert (input u r) s) (k (answer u r)) ≤
        ∑ u ∈ c, weight u := by
      rw [← Finset.sum_fiberwise_of_maps_to hm
        (fun u => failureMass q u (insert (input u r) s) (k (answer u r))),
        ← Finset.sum_fiberwise_of_maps_to hm weight]
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      let t := insert (input v r) s
      have h_fiber : c.filter (fun u => answer u r = answer v r) = completions v t :=
        filter_answer_eq_completions r hv
      have h_mem : ∀ u ∈ c.filter (fun u => answer u r = answer v r),
          answer u r = answer v r ∧ insert (input u r) s = t ∧ (Bad u t ↔ Bad v t) := by
        intro u hu
        have ha := (Finset.mem_filter.mp hu).2
        exact ⟨ha, congrArg (fun x => insert x s) (input_eq_of_answer_eq ha),
          bad_congr (h_fiber ▸ hu)⟩
      by_cases hb : Bad v t
      · apply Finset.sum_le_sum
        intro u hu
        have ⟨_, ht, he⟩ := h_mem u hu
        dsimp only [weight]
        rw [ht, ite_eq_left (he.mpr hb)]
        exact failureMass_le_one _ _ _ _
      · calc
          _ = ∑ u ∈ completions v t, failureMass q u t (k (answer v r)) := by
            rw [← h_fiber]
            apply Finset.sum_congr rfl
            intro u hu
            have ⟨ha, ht, _⟩ := h_mem u hu
            rw [ha, ht]
          _ ≤ (completions v t).card * a := by
            have h := ih (answer v r) v t hb
            simpa only [a, show t.card = s.card + 1 from hcard v hv] using h
          _ = _ := by
            rw [← h_fiber, ← nsmul_eq_mul, ← Finset.sum_const]
            apply Finset.sum_congr rfl
            intro u hu
            have ⟨_, ht, he⟩ := h_mem u hu
            dsimp only [weight]
            rw [ht, ite_eq_right (fun h => hb (he.mp h))]
    calc
      _ ≤ ∑ u ∈ c, weight u := hsum
      _ ≤ ((c.filter fun u => Bad u (insert (input u r) s)).card : ℝ≥0∞) + c.card * a := by
        rw [← Finset.sum_filter_add_sum_filter_not c (fun u => Bad u (insert (input u r) s)) weight]
        apply add_le_add
        · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          apply Finset.sum_le_sum
          intro u hu
          dsimp only [weight]
          rw [ite_eq_left (Finset.mem_filter.mp hu).2, Nat.cast_one]
        · calc
            _ = ((c.filter fun u => ¬ Bad u (insert (input u r) s)).card : ℝ≥0∞) * a := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              apply Finset.sum_congr rfl
              intro u hu
              dsimp only [weight]
              rw [ite_eq_right (Finset.mem_filter.mp hu).2]
            _ ≤ c.card * a := by
              gcongr
              exact Finset.filter_subset _ _
      _ ≤ c.card * hazard s.card + c.card * a :=
        add_le_add (step_le_hazard step r hg hf hi) le_rfl
      _ = _ := by rw [remaining_step (lt_min hq hi), mul_add]
  · have hz : ∀ u ∈ c, failureMass q u (insert (input u r) s) (k (answer u r)) = 0 := by
      intro u hu
      apply failureMass_of_over_budget
      rw [hcard u hu]
      exact Nat.lt_succ_of_le (Nat.le_of_not_gt hq)
    rw [Finset.sum_eq_zero hz]
    exact zero_le

/-- Average over the permutations agreeing with a good log, stated after
multiplying by the number of completions. -/
private theorem sum_failureMass_le {α : Type} (step : StepBound) (q : Nat)
    (program : OracleComp proverSpec α) (p : Perm) (s : Finset Block) (hg : ¬ Bad p s) :
    ∑ u ∈ completions p s, failureMass q u s program ≤
      (completions p s).card * remaining q s.card := by
  classical
  induction program using OracleComp.inductionOn generalizing p s with
  | pure x =>
    rw [Finset.sum_eq_zero fun u hu => failureMass_pure q u s x (fun h => hg ((bad_congr hu).mp h))]
    exact zero_le
  | query_bind t k ih =>
    cases t with
    | inl n =>
      simp only [failureMass_coin, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← div_eq_mul_inv, ENNReal.div_le_iff (by positivity) (by simp)]
      calc
        _ ≤ ∑ _ : Fin (n + 1), ((completions p s).card : ℝ≥0∞) * remaining q s.card :=
          Finset.sum_le_sum fun i _ => ih i p s hg
        _ = _ := by simp [mul_comm]
    | inr r =>
      simp only [failureMass_perm]
      by_cases hr : input p r ∈ s
      · refine (Finset.sum_congr rfl ?_).trans_le (ih (answer p r) p s hg)
        intro u hu
        have ha := answer_eq_of_input_mem r hu hr
        rw [ha, input_eq_of_answer_eq ha, Finset.insert_eq_of_mem hr]
      · exact sum_fresh_le step q p s r k ih hg hr

private theorem uniformSample_event {γ β : Type} [Fintype γ] [SampleableType γ]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (k : γ → ProbComp β) (event : β → Prop) :
    𝒟[uniformSample γ >>= k] {z | event z} =
      (∑ x : γ, Pr{let z ← k x}[event z]) / (Fintype.card γ : ℝ≥0∞) := by
  let : MeasurableSpace γ := ⊤
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
    SampleableType.evalDist_uniformSample, ProbabilityTheory.lintegral_uniformOn_univ]

private theorem uniformSample_event_le {γ β : Type} [Fintype γ] [Nonempty γ]
    [SampleableType γ] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (k : γ → ProbComp β) (event : β → Prop) (ε : ℝ≥0∞)
    (h : (∑ x : γ, Pr{let z ← k x}[event z]) ≤ (Fintype.card γ : ℝ≥0∞) * ε) :
    𝒟[uniformSample γ >>= k] {z | event z} ≤ min 1 ε := by
  rw [le_min_iff]
  refine ⟨measure_le_one _ _, ?_⟩
  rw [uniformSample_event k event]
  have hc : (Fintype.card γ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := γ)
  rw [ENNReal.div_le_iff hc (ENNReal.natCast_ne_top _), mul_comm ε]
  exact h

private theorem sum_failureMass_empty_le (step : StepBound) (q : Nat)
    (program : OracleComp proverSpec (Option Claim)) :
    (∑ p : Perm, failureMass q p ∅ program) ≤
      (Fintype.card Perm : ℝ≥0∞) * remaining q 0 := by
  have hc : completions (Equiv.refl Block) ∅ = Finset.univ := by
    ext u
    simp [mem_completions]
  have h := sum_failureMass_le step q program (Equiv.refl Block) ∅ (by simp [Bad])
  simpa only [hc, Finset.card_univ, Finset.card_empty] using h

private def taggedRun (program : OracleComp proverSpec (Option Claim)) (p : Perm) :
    ProbComp (Perm × Finset Block) := do
  let (_, seen) ← (simulateQ (proverOracle p) program).run ∅
  return (p, seen)

private def cappedBad (q : Nat) (t : Perm × Finset Block) : Prop :=
  t.2.card ≤ q ∧ Bad t.1 t.2

private theorem prEvent_taggedRun (program : OracleComp proverSpec (Option Claim))
    (p : Perm) (q : Nat) :
    Pr{let z ← taggedRun program p}[cappedBad q z] = failureMass q p ∅ program := by
  unfold failureMass taggedRun cappedBad
  rw [bind_pure_comp, prEvent_map]

private theorem errorBound_eq (q : Nat) : errorBound q = min 1 (remaining q 0) := by
  rw [errorBound, remaining, Nat.Ico_zero_eq_range]
  rfl

-- Keep the frozen experiment's pair matcher and abstract its sampler so the
-- kernel can check the specialization without reducing the permutation enumeration.
set_option linter.auxLemma false in
private theorem taggedRun_bound (step : StepBound) (q : Nat)
    (program : OracleComp proverSpec (Option Claim)) (sampler : SampleableType Perm) :
    letI := sampler
    letI : MeasurableSpace (Perm × Finset Block) := ⊤
    𝒟[(do
      let p ← uniformSample Perm
      let output ← (simulateQ (proverOracle p) program).run ∅
      ProgramBound.match_1 (fun _ => ProbComp (Perm × Finset Block)) output
        (fun _ seen => pure (p, seen)) : ProbComp (Perm × Finset Block))]
      {t | t.2.card ≤ q ∧ Bad t.1 t.2} ≤ errorBound q := by
  let : SampleableType Perm := sampler
  let : MeasurableSpace (Perm × Finset Block) := ⊤
  change 𝒟[uniformSample Perm >>= taggedRun program] {z | cappedBad q z} ≤ errorBound q
  rw [errorBound_eq]
  apply uniformSample_event_le (taggedRun program) (cappedBad q)
  simp only [prEvent_taggedRun]
  exact sum_failureMass_empty_le step q program

theorem programBound_of_stepBound (step : StepBound) : ProgramBound := by
  intro program q
  -- Infer the sampler directly from the frozen experiment.
  exact taggedRun_bound step q program _

#print axioms programBound_of_stepBound

end VLean.EndToEnd.Exposure
