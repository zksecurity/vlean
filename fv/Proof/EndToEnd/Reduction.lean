import Proof.EndToEnd.Exposure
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

end VLean.EndToEnd
