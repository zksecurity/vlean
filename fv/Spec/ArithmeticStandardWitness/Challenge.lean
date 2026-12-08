/- The arithmetic extension is exercised by a closed admitted history
containing the exact exported Nat.div and satisfying StandardAxiomsOnly.
Its model follows under the same ArithmeticCertificate.Accepted premise as
soundnessCertifiedStandard. StandardAxiomsOnly excludes stand-in
object-language axioms. The witness also uses the exported theorem bodies.
That equality is checked on the proof side and is not part of this claim.

The reserved identity and acceptance links are those of
Spec.ArithmeticCertificate.Challenge. In particular GenerateReserved.lean
and GenerateCertificatePrelude.lean use the NatArithmetic and
LiteralAdmission fixtures under tests/lean, and verify.py regenerates their
output and evaluates ArithmeticCertificate.Accepted. That evaluation uses
Lean's IR interpreter and runtime, with the con-leche trust surface disclosed
in the arithmetic certificate challenge. Nothing here adds a Lean axiom. -/
import Spec.ArithmeticCertificate.Accepted
import Spec.ArithmeticCertificate.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem reservedNatDivStandardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natDivName ∧
      canonical h.declarations p.index = some ConLeche.natDivName ∧
      Γ.1.natOpClass p.index = 4 ∧ ¬ Covered (.point p) ∧
      (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (ArithmeticCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) := by
  sorry

end VLean.TermAdmission
