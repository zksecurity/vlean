import Proof.Families.RecursiveFunctionAccess
import ConLeche.Verify.Inductives.DirectGen

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- The support bound of a selected function-field Pi spine. The endpoint
contributes the singleton support of its recursive target. -/
noncomputable def recursiveSpineBound (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w base : Nat) : Nat → ConLeche.Expr → (Nat → V) → V
  | 0, _ => fun _ => unitSet
  | count+1, .forallE A B => piBoundF w base (evalF M φ A)
      (recursiveSpineBound M φ w (base+1) count (B.instantiate1 (.fvar base A)))
  | _+1, _ => fun _ => empty

/-- Substitution by an allowed local preserves invariance, even when the
substituted binder is below other bound variables. -/
theorem invariantInstantiate {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    {allowed : Nat → Prop} {e : ConLeche.Expr} (invariant : ∀ ρ,
      InvOnF allowed (fun σ => eval M φ σ ρ e)) (depth : Nat) (A : ConLeche.Expr)
    (permitted : allowed depth) (index : Nat) :
    ∀ ρ, InvOnF allowed (fun σ => eval M φ σ ρ (e.instantiate1 (.fvar depth A) index)) := by
  intro ρ σ τ agree
  change eval M φ σ ρ (e.instantiate1 (.fvar depth A) index) =
    eval M φ τ ρ (e.instantiate1 (.fvar depth A) index)
  rw [eval_instantiate1 (v := .fvar depth A) rfl,eval_instantiate1 (v := .fvar depth A) rfl]
  simp only [eval_fvar]
  rw [agree depth permitted]
  exact invariant _ σ τ agree

/-- No endpoint or field type is required to be globally scoped for this
bound calculation. It needs invariance of the actual Pi domains and
permission to read the fresh positions used when opening them. -/
theorem recursiveSpineBoundInvariant (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (w : Nat) (allowed : Nat → Prop) :
    ∀ (count base : Nat) (e terminal : ConLeche.Expr) (domains : List ConLeche.Expr),
      e.stripPis count = some (domains,terminal) →
      (∀ D ∈ domains, ∀ ρ, InvOnF allowed (fun σ => eval M φ σ ρ D)) →
      (∀ i, i < count → allowed (base+i)) →
      InvOnF allowed (recursiveSpineBound M φ w base count e) := by
  intro count
  induction count with
  | zero => intro base e terminal domains strip inputs positions; exact InvOnF.const _ _
  | succ count ih =>
    intro base e terminal domains strip inputs positions
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ds,last⟩,rest,eq⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have domainInvariant : InvOnF allowed (evalF M φ A) := inputs A List.mem_cons_self ConLeche.ρ₀
      obtain ⟨after,opened,atDomain⟩ := ConLeche.stripPis_instantiate1_full
        (v := .fvar base A) count 0 rest
      have afterInputs : ∀ D ∈ after, ∀ ρ, InvOnF allowed (fun σ => eval M φ σ ρ D) := by
        intro D mem
        obtain ⟨i,atAfter⟩ := List.getElem?_of_mem mem
        have rawCount := ConLeche.Expr.stripPis_length count rest
        have afterCount := ConLeche.Expr.stripPis_length count opened
        have lessAfter := (List.getElem?_eq_some_iff.mp atAfter).1
        have less : i < ds.length := by omega
        have atRaw := List.getElem?_eq_getElem less
        have identify := Option.some.inj (atAfter.symm.trans (atDomain i ds[i] atRaw))
        rw [identify]
        exact invariantInstantiate (inputs ds[i] (List.mem_cons_of_mem _ (List.getElem_mem less)))
          base A (positions 0 (Nat.zero_lt_succ _)) (0+i)
      have later : ∀ i, i < count → allowed (base+1+i) := by
        intro i hi
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using positions (i+1) (by omega)
      exact InvOnF.pi domainInvariant ((ih (base+1) _ _ after opened afterInputs later).mono
        (fun i h => Or.inr h))

end VLean.Core.Families
