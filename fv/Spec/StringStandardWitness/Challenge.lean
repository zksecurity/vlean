/- The string extension is exercised by an admitted history containing the
exact Char and String families and the exact String.ofList definition.
The history satisfies StandardAxiomsOnly and has a model under the same
StringCertificate.Accepted premise as soundnessStringsStandard. The constructed
history checks the exported theorem bodies in Proof. Equality of those bodies
with the export is not part of this statement. The history does not require
Char.ofNat, so this is not a standard-axiom string-literal witness.

The identity and acceptance links are those of Spec.StringCertificate.Challenge.
GenerateReserved.lean and GenerateCertificatePrelude.lean use LiteralAdmission
and NatArithmetic under tests/lean. verify.py regenerates their output and
evaluates StringCertificate.Accepted with Lean's IR interpreter and runtime,
using the disclosed con-leche trust surface. This challenge adds no axioms. -/
import Spec.StringCertificate.Accepted
import Spec.StringCertificate.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem reservedStringStandardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (s c : Families.Block) (sm cm : Families.Member) (p : Point),
      Declaration.family s ∈ h.declarations ∧ Declaration.family c ∈ h.declarations ∧
      s.members = [sm] ∧ c.members = [cm] ∧
      sm.former.name = ConLeche.stringName ∧ cm.former.name = ConLeche.charName ∧
      canonical h.declarations sm.former.index = some ConLeche.stringName ∧
      canonical h.declarations cm.former.index = some ConLeche.charName ∧
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.stringOfListName ∧
      canonical h.declarations p.index = some ConLeche.stringOfListName ∧
      ¬ ArithmeticCovered (.point p) ∧ (∀ d ∈ h.declarations, StringCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (StringCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) := by
  sorry

end VLean.TermAdmission
