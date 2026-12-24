import Proof.EndToEnd.Counting
import Proof.EndToEnd.Program
import VCVio.OracleComp.EvalDist.Measure

/-! Factor the adaptive game into a single oracle program and the
deterministic obligation on the accepted statement. -/

set_option autoImplicit false
namespace VLean.EndToEnd
open MeasureTheory
open scoped ENNReal
universe u

/-- Only the public implementation of the forward interface is needed to
embed setup and checking into the prover's larger oracle signature. -/
def asRequest : QueryImpl forwardSpec (OracleComp proverSpec) :=
  fun x => HasQuery.query (spec := proverSpec) (.inr (.forward x))

theorem simulate_asRequest (p : Equiv.Perm Block) {α : Type} (x : OracleComp forwardSpec α) :
    simulateQ (proverOracle p) (simulateQ asRequest x) = simulateQ (forward p) x := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, asRequest, simulateQ_HasQuery_query, ih]
    rfl

noncomputable def program (sys : System) (a : Prover) (b : Budget) :
    OracleComp proverSpec (Option Claim) := do
  let some pub ← simulateQ asRequest (prepare sys) | return none
  let answer ← a pub
  unless answer.tree.nodes ≤ b.nodes do return none
  unless ← simulateQ asRequest (verify sys pub answer) do return none
  return some answer.claim

theorem simulate_program (sys : System) (a : Prover) (b : Budget) (p : Equiv.Perm Block) :
    simulateQ (proverOracle p) (program sys a b) = experiment sys a b p := by
  unfold program experiment
  rw [simulateQ_bind, simulate_asRequest]
  congr 1
  funext result
  cases result with
  | none => rfl
  | some pub =>
    simp only [simulateQ_bind]
    congr 1
    funext answer
    split
    · rw [simulateQ_bind, simulate_asRequest]
      congr 1
      funext ok
      cases ok <;> rfl
    · rfl

private theorem request_grows (p : Equiv.Perm Block) (s : Finset Block)
    (r : proverSpec.Domain) (v : proverSpec.Range r × Finset Block)
    (hv : v ∈ support ((proverOracle p r).run s)) : s ⊆ v.2 := by
  rcases r with n | (x | y)
  · change v ∈ support ((ProbComp.uniformFin n) >>= fun z => pure (z, s)) at hv
    obtain ⟨z, _, h⟩ := MonadAttach.mem_support_bind.mp hv
    rw [OracleComp.eq_of_mem_support_pure _ h]
  · have h : v = (p x, insert x s) := by simpa [proverOracle, forward] using hv
    rw [h]
    exact Finset.subset_insert _ _
  · have h : v = (p.symm y, insert (p.symm y) s) := by simpa [proverOracle] using hv
    rw [h]
    exact Finset.subset_insert _ _

theorem prover_grows (p : Equiv.Perm Block) {α : Type} (x : OracleComp proverSpec α)
    (s : Finset Block) (v : α × Finset Block)
    (hv : v ∈ support ((simulateQ (proverOracle p) x).run s)) : s ⊆ v.2 := by
  induction x using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hv
    subst v
    exact Finset.Subset.rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hv
    obtain ⟨z, hz, hv⟩ := MonadAttach.mem_support_bind.mp hv
    exact (request_grows p s t z hz).trans (ih z.1 z.2 hv)

/-- A deterministic obligation on a particular implementation. Any
intervening computation may enlarge the log before presenting its answer. -/
def AcceptanceSound (sys : System) : Prop :=
  ∀ (V : Type u) [ConLeche.SetTheory V] (p : Equiv.Perm Block) (pub : Public) (answer : Answer)
    (s₀ s₁ s₂ : Finset Block),
    (some pub, s₀) ∈ support ((simulateQ (forward p) (prepare sys)).run ∅) →
    s₀ ⊆ s₁ →
    (true, s₂) ∈ support ((simulateQ (forward p) (verify sys pub answer)).run s₁) →
    ¬ Exposure.Bad p s₂ → HasModel V answer.claim

/-- Recover both successful forward runs and the exact claim chosen by
the adaptive prover. This step does not depend on the target property. -/
theorem experiment_checked {sys : System} {a : Prover} {b : Budget} {p : Equiv.Perm Block}
    {c : Claim} {seen : Finset Block}
    (h : (some c, seen) ∈ support ((experiment sys a b p).run ∅)) :
    ∃ (pub : Public) (answer : Answer) (initial start : Finset Block),
      c = answer.claim ∧
      (some pub, initial) ∈ support ((simulateQ (forward p) (prepare sys)).run ∅) ∧
      initial ⊆ start ∧
      (true, seen) ∈ support ((simulateQ (forward p) (verify sys pub answer)).run start) := by
  rw [experiment, StateT.run_bind] at h
  obtain ⟨⟨(_ | pub), s₀⟩, hpub, h⟩ := MonadAttach.mem_support_bind.mp h
  · simp at h
  simp only [StateT.run_bind] at h
  obtain ⟨⟨answer, s₁⟩, hans, h⟩ := MonadAttach.mem_support_bind.mp h
  have grow := prover_grows p (a pub) s₀ _ hans
  by_cases hn : answer.tree.nodes ≤ b.nodes
  · simp only [hn, ite_true, StateT.run_bind] at h
    obtain ⟨⟨(_ | _), s₂⟩, hver, h⟩ := MonadAttach.mem_support_bind.mp h
    · simp at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨pub, answer, s₀, s₁, rfl, hpub, grow, hver⟩
  · simp [hn] at h

theorem experiment_hasModel {sys : System} (hs : AcceptanceSound.{u} sys)
    (V : Type u) [ConLeche.SetTheory V] (a : Prover) (b : Budget) (p : Equiv.Perm Block)
    (c : Claim) (seen : Finset Block)
    (h : (some c, seen) ∈ support ((experiment sys a b p).run ∅))
    (good : ¬ Exposure.Bad p seen) : HasModel V c := by
  obtain ⟨pub, answer, initial, start, rfl, prepared, grow, accepted⟩ := experiment_checked h
  exact hs V p pub answer initial start seen prepared grow accepted good

private theorem bind_event_le {α β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
    (x : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ)
    {A : Set β} {B : Set γ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ a ∈ support x, 𝒟[f a] A ≤ 𝒟[g a] B) :
    𝒟[x >>= f] A ≤ 𝒟[x >>= g] B := by
  induction x using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t k ih =>
    let : MeasurableSpace (unifSpec.Range t) := ⊤
    rw [bind_assoc, bind_assoc, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      Measure.bind_apply ha Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hb Measurable.of_discrete.aemeasurable]
    exact lintegral_mono fun u => ih u fun a hu =>
      h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, hu⟩)

private theorem run_event_le {sys : System} (a : Prover) (b : Budget) {valid : Claim → Prop}
    (hs : ∀ p c seen, (some c, seen) ∈ support ((experiment sys a b p).run ∅) →
      seen.card ≤ b.pairs → ¬ Exposure.Bad p seen → valid c)
    (draw : ProbComp Exposure.Perm) :
    letI : MeasurableSpace (Option Claim) := ⊤
    letI : MeasurableSpace (Exposure.Perm × Finset Block) := ⊤
    𝒟[(do
      let p ← draw
      let (result, seen) ← (experiment sys a b p).run ∅
      return if seen.card ≤ b.pairs then result else none : ProbComp (Option Claim))]
        {result | ∃ c, result = some c ∧ ¬ valid c} ≤
    𝒟[(do
      let p ← draw
      let pair ← (experiment sys a b p).run ∅
      return (p, pair.2) : ProbComp (Exposure.Perm × Finset Block))]
        {t | t.2.card ≤ b.pairs ∧ Exposure.Bad t.1 t.2} := by
  classical
  let : MeasurableSpace (Option Claim) := ⊤
  let : MeasurableSpace (Exposure.Perm × Finset Block) := ⊤
  refine bind_event_le draw _ _ .of_discrete .of_discrete fun p _ => ?_
  refine bind_event_le ((experiment sys a b p).run ∅) _ _ .of_discrete .of_discrete ?_
  rintro ⟨result, seen⟩ h
  rw [evalDist_pure, evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hq : seen.card ≤ b.pairs
  · by_cases bad : Exposure.Bad p seen
    · simp [Set.indicator, hq, bad]
      split <;> simp
    · have ok : ∀ c, result = some c → valid c := by
        rintro c rfl
        exact hs p c seen h hq bad
      simpa [Set.indicator, hq, bad] using ok
  · simp [Set.indicator, hq]

-- Keep the sampler abstract until the final specialization. In particular,
-- the kernel never needs to reduce the enumeration of permutations.
set_option linter.auxLemma false in
private theorem sampled_game_bound {sys : System} (a : Prover) (b : Budget) {valid : Claim → Prop}
    (hs : ∀ p c seen, (some c, seen) ∈ support ((experiment sys a b p).run ∅) →
      seen.card ≤ b.pairs → ¬ Exposure.Bad p seen → valid c)
    (sampler : SampleableType (Equiv.Perm Block)) :
    letI := sampler
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[(do
      let p ← uniformSample (Equiv.Perm Block)
      let pair ← (experiment sys a b p).run ∅
      game.match_1 (fun _ => ProbComp (Option Claim)) pair
        (fun result seen => pure (if seen.card ≤ b.pairs then result else none)) :
          ProbComp (Option Claim))]
        {result | ∃ c, result = some c ∧ ¬ valid c} ≤ errorBound b.pairs := by
  have bound := Exposure.taggedRun_bound Exposure.stepBound b.pairs (program sys a b) sampler
  simp only [simulate_program] at bound
  exact le_trans (run_event_le a b hs (@uniformSample Exposure.Perm sampler)) bound

/-- Charge any failed postcondition to the same exposed permutation pairs.
The postcondition may retain a witness with the run's actual query budget. -/
theorem game_bound {sys : System} (a : Prover) (b : Budget) {valid : Claim → Prop}
    (hs : ∀ p c seen, (some c, seen) ∈ support ((experiment sys a b p).run ∅) →
      seen.card ≤ b.pairs → ¬ Exposure.Bad p seen → valid c) :
    letI : MeasurableSpace (Option Claim) := ⊤
    𝒟[game sys a b] {result | ∃ c, result = some c ∧ ¬ valid c} ≤ errorBound b.pairs := by
  rw [game.eq_def]
  exact sampled_game_bound a b hs _

/-- All probabilistic obligations are discharged here. It remains to derive
the claim's joint model from successful deterministic verification under the
chosen system, on logs with no zero or repeated digest. -/
theorem soundness_of_acceptance {sys : System} (hs : AcceptanceSound.{u} sys) :
    Soundness.{u} sys := by
  intro V _ a b
  exact game_bound a b fun p c seen h _ => experiment_hasModel hs V a b p c seen h

end VLean.EndToEnd
