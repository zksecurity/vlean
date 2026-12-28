import Spec.EndToEnd.Oracle

/-! Running a forward-only oracle program against a fixed permutation is deterministic. -/

set_option autoImplicit false
namespace VLean.EndToEnd

/-- The state transition of a forward query. -/
theorem forward_run (p : Equiv.Perm Block) (x : Block) (s : Finset Block) :
    (forward p x).run s = pure (p x, insert x s) := by
  rfl

/-- Interpret a forward program with the same answers and log, without a probability monad. -/
def runForward {α : Type} (p : Equiv.Perm Block) (program : OracleComp forwardSpec α)
    (s : Finset Block) : α × Finset Block :=
  (simulateQ (r := StateM (Finset Block)) (fun x seen => (p x, insert x seen)) program).run s

theorem simulateQ_forward_run {α : Type} (p : Equiv.Perm Block)
    (program : OracleComp forwardSpec α) (s : Finset Block) :
    (simulateQ (forward p) program).run s = pure (runForward p program s) := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind x next ih =>
    simp only [runForward, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      forward_run, pure_bind]
    exact ih (p x) (insert x s)

theorem mem_support_simulateQ_forward_iff {α : Type} {p : Equiv.Perm Block}
    {program : OracleComp forwardSpec α} {s : Finset Block} {result : α × Finset Block} :
    result ∈ support ((simulateQ (forward p) program).run s) ↔
      result = runForward p program s := by
  rw [simulateQ_forward_run, mem_support_pure_iff]

/-- Every input exposed before a forward program is still exposed after it. -/
theorem simulateQ_forward_subset {α : Type} {p : Equiv.Perm Block}
    {program : OracleComp forwardSpec α} {s s' : Finset Block} {a : α}
    (h : (a, s') ∈ support ((simulateQ (forward p) program).run s)) :
    s ⊆ s' := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure b =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at h
    exact h.2 ▸ Finset.Subset.rfl
  | query_bind x next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, forward_run,
      pure_bind] at h
    exact (Finset.subset_insert x s).trans (ih (p x) h)

theorem mem_support_forward_pure_iff {α : Type} {p : Equiv.Perm Block}
    {s s' : Finset Block} {a b : α} :
    (b, s') ∈ support ((simulateQ (forward p) (pure a : OracleComp forwardSpec α)).run s) ↔
      b = a ∧ s' = s := by
  rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq]

theorem mem_support_forward_bind_iff {α β : Type} {p : Equiv.Perm Block}
    {program : OracleComp forwardSpec α} {next : α → OracleComp forwardSpec β}
    {s s' : Finset Block} {b : β} :
    (b, s') ∈ support ((simulateQ (forward p) (program >>= next)).run s) ↔
      ∃ a mid, (a, mid) ∈ support ((simulateQ (forward p) program).run s) ∧
        (b, s') ∈ support ((simulateQ (forward p) (next a)).run mid) := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, Prod.exists]

end VLean.EndToEnd
