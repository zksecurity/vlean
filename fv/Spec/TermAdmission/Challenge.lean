/- A history of ordinary point declarations has a con-leche model for every
realizer of its axioms. The same model validates the full strengthened core
relation and every published type. No closed subject checks at the literal
type ∀ p : Prop, p. Ordinary names may be renamed by their indices. The
full admission relation also authenticates protected names by their values. The witness admits an axiom
and a transparent definition whose body reads that axiom. Both types and the
definition body are available in the resulting context, and one realizer
satisfies the axiom premise.

The rules were compared by inspection with rule.rs, rule/quotient.rs and
store.rs in vlean-circuit at c192d6dd. The reserved spellings come from
vlean-hash/src/reserved_pins.rs. The declaration values come from the Lean
4.36.0 exports NatArithmetic, Step6String, KernelNames and QuotBase under
tests/lean. The verifier compares the sandbox copies under fv/fixtures byte for byte.
The quotient witness starts from a context that publishes the Eq type and
identifies it as inductive. Its model stores con-leche's Eq and the exact four quotient
records under the five translated names. Every quotient step checks its type in the
preceding context. The current family rule covers a single nonrecursive, unindexed family. Canonical Eq requires the indexed family case before a quotient
history from the empty context can be exhibited. -/
import Spec.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Point := ⟨0, .str .anonymous "A", 0, .sort (.succ .zero), .axiomDecl⟩
    let alias : Point := ⟨1, .str .anonymous "Alias", 0, A.type, .definition (.const 0 [])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias, .point A] ∧
      (∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames) ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ q, Γ.1.constType 0 0 A.type q) ∧ (∃ q, Γ.1.constType 1 0 alias.type q) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 []) q := by sorry

theorem ordinarySoundness (V : Type _) [ConLeche.SetTheory V] (Γ : Families.Context) (h : Admitted Γ)
    (ordinary : ∀ d ∈ h.declarations, ∃ p, d = .point p ∧ p.name ∉ Reserved.protectedNames)
    (a : Nat → List Nat → V) (real : Realizers V h.declarations a) :
    ∃ (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      Interprets V h.declarations n E m a ∧ PublishedTypes V Γ n E m ∧
      (∀ φ r, Recursive.FullClaims V Γ.1 Γ.2 n E m φ r) ∧
      ∀ e : Expr, e.fvb = 0 → ¬Checked.Check Γ.1 Γ.2 e (.pi (.sort .zero) (.bvar 0)) := by sorry

theorem quotientWitness (V : Type _) [ConLeche.SetTheory V] :
    let decl (i : Nat) (k : AdmissionSoundness.QuotientPackage.Part) : QuotientEntry := ⟨i,k,0,1,2⟩
    let known (count i : Nat) := ([ConLeche.eqName,ConLeche.quotName,ConLeche.quotMkName,
      ConLeche.quotLiftName].take count)[i]?
    ∃ (g₀ g₁ g₂ g₃ g₄ : Families.Context) (n : Names) (E : ConLeche.Env) (m : ConLeche.Model.EnvModel V E),
      QuotientStep (known 1) g₀ (decl 1 .former) g₁ ∧ QuotientStep (known 2) g₁ (decl 2 .ctor) g₂ ∧
      QuotientStep (known 3) g₂ (decl 3 .lift) g₃ ∧ QuotientStep (known 4) g₃ (decl 4 .ind) g₄ ∧
      E.find? (n.constant 0) = some ConLeche.eqI ∧
      (∀ i k, (i,k) ∈ [(1,.former),(2,.ctor),(3,.lift),(4,.ind)] →
        E.find? (n.constant i) = some (ConLeche.quotPin (decl i k).quotKind)) ∧
      PublishedTypes V g₄ n E m ∧ ∀ φ r, Recursive.FullClaims V g₄.1 g₄.2 n E m φ r := by sorry

end VLean.TermAdmission
