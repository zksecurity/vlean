/- Term-level admission over the core judgments. The witness admits an axiom
and a transparent definition whose body reads that axiom. Both types and the
definition body are available in the resulting context, and one realizer
satisfies the axiom premise.

The rules were compared by inspection with rule.rs, rule/quotient.rs and
store.rs in vlean-circuit at c192d6dd. The reserved spellings come from
vlean-hash/src/reserved_pins.rs. The declaration values come from the Lean
4.36.0 exports NatArithmetic, Step6String, KernelNames and QuotBase under
tests/lean. The current family rule covers a single nonrecursive, unindexed
family. Canonical Eq requires the indexed family case before a quotient
history from the empty context can be exhibited. -/
import Spec.TermAdmission.Semantics

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission CoreSoundness

theorem pointWitness (V : Type _) [ConLeche.SetTheory V] :
    let A : Point := ⟨0, .str .anonymous "A", 0, .sort (.succ .zero), .axiomDecl⟩
    let alias : Point := ⟨1, .str .anonymous "Alias", 0, A.type, .definition (.const 0 [])⟩
    ∃ (Γ : Families.Context) (h : Admitted Γ), h.declarations = [.point alias, .point A] ∧
      Realizers V h.declarations (fun _ _ => ConLeche.SetTheory.empty) ∧
      (∃ q, Γ.1.constType 0 0 A.type q) ∧ (∃ q, Γ.1.constType 1 0 alias.type q) ∧
      ∃ q, Γ.1.constValue 1 (.const 0 []) q := by sorry

end VLean.TermAdmission
