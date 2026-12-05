import Proof.Families.RecursiveSpineBound
import Proof.Families.RecursivePiInputs

set_option autoImplicit false
namespace VLean.Core.Families
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- Open the actual syntactic Pi domains at fresh consecutive levels.
The endpoint is read separately by openRestE. -/
noncomputable def recursiveSpineDomains (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) : Nat → Nat → ConLeche.Expr → List ((Nat → V) → V)
  | 0, _, _ => []
  | count+1, base, .forallE A B => evalF M φ A ::
      recursiveSpineDomains M φ count (base+1) (B.instantiate1 (.fvar base A))
  | _+1, _, _ => []

theorem recursiveSpineDomainsLength (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) : ∀ count base e, (e.stripPis count).isSome = true →
      (recursiveSpineDomains M φ count base e).length = count := by
  intro count
  induction count with
  | zero => exact fun _ _ _ => rfl
  | succ count ih =>
    intro base e spine
    cases e <;> try contradiction
    case forallE A B =>
      have rest : (B.stripPis count).isSome = true := by simpa [ConLeche.Expr.stripPis] using spine
      simp only [recursiveSpineDomains,List.length_cons]
      rw [ih (base+1) _ (ConLeche.Expr.stripPis_instantiate1_isSome count 0 rest)]

/-- A walked Pi spine reads as the semantic recursive-function spine.
Choosing base above its free locals avoids any scoping premise on the
original prover-selected reduct. -/
theorem recursiveSpineValue (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) :
    ∀ count base e, (e.stripPis count).isSome = true → e.fvarsBelow base →
      evalF M φ e = recursivePi base (recursiveSpineDomains M φ count base e)
        (evalF M φ (openRestE e base count)) := by
  intro count
  induction count with
  | zero => exact fun _ _ _ _ => rfl
  | succ count ih =>
    intro base e spine scope
    cases e <;> try contradiction
    case forallE A B =>
      have rest : (B.stripPis count).isSome = true := by simpa [ConLeche.Expr.stripPis] using spine
      rw [evalF_forallE scope.2]
      change piF base (evalF M φ A) (evalF M φ (B.instantiate1 (.fvar base A))) = _
      rw [ih (base+1) _ (ConLeche.Expr.stripPis_instantiate1_isSome count 0 rest)
        (ConLeche.Expr.fvarsBelow_instantiate1 0 scope.2)]
      rfl

/-- The support computed from the walked syntax is exactly the semantic
Pi support used by recursiveFunctionAccessible. -/
theorem recursiveSpineSupport (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (w : Nat) : ∀ count base e, (e.stripPis count).isSome = true →
      recursiveSpineBound M φ w base count e =
        recursivePiBound w base (recursiveSpineDomains M φ count base e) := by
  intro count
  induction count with
  | zero => exact fun _ _ _ => rfl
  | succ count ih =>
    intro base e spine
    cases e <;> try contradiction
    case forallE A B =>
      have rest : (B.stripPis count).isSome = true := by simpa [ConLeche.Expr.stripPis] using spine
      change piBoundF w base (evalF M φ A) _ = piBoundF w base (evalF M φ A) _
      rw [ih (base+1) _ (ConLeche.Expr.stripPis_instantiate1_isSome count 0 rest)]

/-- Hole-free actual argument domains stay constant after every opened
argument. The arguments use fresh non-hole positions; the relation puts
the same argument value in both frames. -/
theorem recursiveSpineInputs (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat)
    (holes : Nat → Prop) :
    ∀ count base e terminal domains, e.stripPis count = some (domains,terminal) →
      (∀ D ∈ domains, ∀ ρ, InvOnF (fun q => ¬ holes q) (fun σ => eval M φ σ ρ D)) →
      (∀ i, i < count → ¬ holes (base+i)) →
      ∀ R : FrameRel V, R.AgreesOff holes →
      RecursivePiDomains R (fun _ => True) base (recursiveSpineDomains M φ count base e) := by
  intro count
  induction count with
  | zero => exact fun _ _ _ _ _ _ _ _ _ => trivial
  | succ count ih =>
    intro base e terminal domains strip inputs positions R agree
    cases e <;> try contradiction
    case forallE A B =>
      obtain ⟨⟨ds,last⟩,rest,eq⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have domainInvariant : InvOnF (fun q => ¬ holes q) (evalF M φ A) :=
        inputs A List.mem_cons_self ConLeche.ρ₀
      refine ⟨ConstOnF.of_invOnF agree domainInvariant,domainInvariant.mono (fun _ _ => trivial),?_⟩
      obtain ⟨after,opened,atDomain⟩ := ConLeche.stripPis_instantiate1_full
        (v := .fvar base A) count 0 rest
      have afterInputs : ∀ D ∈ after, ∀ ρ,
          InvOnF (fun q => ¬ holes q) (fun σ => eval M φ σ ρ D) := by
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
      have later : ∀ i, i < count → ¬ holes (base+1+i) := by
        intro i hi
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using positions (i+1) (by omega)
      have result := ih (base+1) _ _ after opened afterInputs later (R.underBoth base (evalF M φ A))
        (agree.underBoth _ _)
      simpa only [show (fun i => i = base ∨ True) = (fun _ : Nat => True) by funext i; exact propext (by simp)] using result

end VLean.Core.Families
