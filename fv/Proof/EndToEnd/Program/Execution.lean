import Proof.EndToEnd.Exposure
import VCVio.OracleComp.SimSemantics.StateT.PreservesInv
import VCVio.OracleComp.Constructions.UniformFinMeasure

/-! The terminal event and the effect of each kind of prover query on it. -/

set_option autoImplicit false
set_option maxRecDepth 1024
open scoped ENNReal
open OracleComp MeasureTheory

namespace VLean.EndToEnd.Exposure

noncomputable def failureMass {α : Type} (q : Nat) (p : Perm) (s : Finset Block)
    (program : OracleComp proverSpec α) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (proverOracle p) program).run s}[z.2.card ≤ q ∧ Bad p z.2]

theorem failureMass_le_one {α : Type} (q : Nat) (p : Perm) (s : Finset Block)
    (program : OracleComp proverSpec α) : failureMass q p s program ≤ 1 :=
  prEvent_le_one _

private theorem run_perm_query (p : Perm) (s : Finset Block) (r : Request) :
    (proverOracle p (Sum.inr r)).run s = pure (answer p r, insert (input p r) s) := by
  cases r <;> simp [proverOracle, forward, input, answer]

private theorem run_coin_query (p : Perm) (s : Finset Block) (n : Nat) :
    (proverOracle p (Sum.inl n)).run s = (fun i => (i, s)) <$> ProbComp.uniformFin n := by
  simp [proverOracle, StateT.run_monadLift]

theorem failureMass_pure {α : Type} (q : Nat) (p : Perm) (s : Finset Block) (a : α)
    (h : ¬ Bad p s) : failureMass q p s (pure a) = 0 := by
  classical
  simp [failureMass, h]

theorem failureMass_perm {α : Type} (q : Nat) (p : Perm) (s : Finset Block) (r : Request)
    (k : Block → OracleComp proverSpec α) :
    failureMass q p s (proverSpec.query (Sum.inr r) >>= k) =
      failureMass q p (insert (input p r) s) (k (answer p r)) := by
  unfold failureMass
  rw [run_simulateQ_query_bind, run_perm_query, pure_bind]

theorem failureMass_coin {α : Type} (q : Nat) (p : Perm) (s : Finset Block) (n : Nat)
    (k : Fin (n + 1) → OracleComp proverSpec α) :
    failureMass q p s (proverSpec.query (Sum.inl n) >>= k) =
      (∑ i, failureMass q p s (k i)) / (n + 1) := by
  unfold failureMass
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  rw [run_simulateQ_query_bind, run_coin_query, bind_map_left,
    prEvent_bind_eq_lintegral_of_discrete, ProbComp.lintegral_evalDist_uniformFin]

theorem failureMass_of_over_budget {α : Type} {q : Nat} (p : Perm) {s : Finset Block}
    (program : OracleComp proverSpec α) (h : q < s.card) : failureMass q p s program = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz hwin
  have hpres : QueryImpl.PreservesInv (proverOracle p) (fun u => s ⊆ u) := by
    intro t u hu v hv
    cases t with
    | inl n =>
      rw [run_coin_query] at hv
      obtain ⟨i, _, rfl⟩ := mem_support_map_peel _ _ hv
      exact hu
    | inr r =>
      rw [run_perm_query, support_pure, Set.mem_singleton_iff] at hv
      exact hv ▸ hu.trans (Finset.subset_insert _ _)
  have hsub := simulateQ_run_preservesInv _ _ hpres program s (Finset.Subset.refl s) z hz
  exact (not_le_of_gt h) ((Finset.card_le_card hsub).trans hwin.1)

end VLean.EndToEnd.Exposure
