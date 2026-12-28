import Spec.EndToEnd

/-! The finite experiment conditioned on pairs already exposed. -/

set_option autoImplicit false
namespace VLean.EndToEnd
namespace Exposure

abbrev Perm := Equiv.Perm Block

/-- The digest used by application hashing for an exposed pair. -/
def digest (p : Perm) (x : Block) : Digest :=
  Vector.zipWith (· + ·) (p x).1 x.1

def Bad (p : Perm) (s : Finset Block) : Prop :=
  (∃ x ∈ s, digest p x = zero) ∨
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ digest p x = digest p y

/-- All permutations agreeing with the observed partial bijection. -/
noncomputable def completions (p : Perm) (s : Finset Block) : Finset Perm := by
  classical
  exact Finset.univ.filter fun p' => ∀ x ∈ s, p' x = p x

def input (p : Perm) : Request → Block
  | .forward x => x
  | .inverse y => p.symm y

def answer (p : Perm) : Request → Block
  | .forward x => p x
  | .inverse y => p.symm y

open scoped Classical in
/-- Count completions for which a fresh query spoils a previously good log. -/
def StepBound : Prop :=
  ∀ (p : Perm) (s : Finset Block) (r : Request),
    ¬ Bad p s → input p r ∉ s →
    ((completions p s).filter fun p' => Bad p' (insert (input p' r) s)).card *
        (N * N - s.card) ≤
      (completions p s).card * ((s.card + 1) * N)

open scoped ENNReal in
/-- The adversary can use both directions and private coins. The final cap
is applied to the distinct pairs even if the program runs over budget. -/
def ProgramBound : Prop :=
  ∀ (program : OracleComp proverSpec (Option Claim)) (q : Nat),
    letI := SampleableType.ofFintype Perm
    letI : MeasurableSpace (Perm × Finset Block) := ⊤
    𝒟[(do
      let p ← uniformSample Perm
      let (_, seen) ← (simulateQ (proverOracle p) program).run ∅
      return (p, seen) : ProbComp (Perm × Finset Block))]
      {t | t.2.card ≤ q ∧ Bad t.1 t.2} ≤ errorBound q

end Exposure
end VLean.EndToEnd
