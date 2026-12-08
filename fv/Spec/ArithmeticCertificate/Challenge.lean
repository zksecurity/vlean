/-
The term-admission soundness theorem extends to all fourteen protected Nat
operations, including the seven previously outside Covered. The existing
soundness and soundnessStandard statements for Covered are unchanged, so
histories in that fragment need no certificate hypothesis.

The extension is conditional on a closed, decidable statement about
con-leche's verified checker accepting the generated reference prelude.
fv/verify.py establishes that statement using the Lean compiler's IR
interpreter, not the kernel. The three permitted axioms are unchanged.
If Accepted is false, these two theorems make no claim. The executed check
assumes the compiler and runtime, including con-leche's pointer equality
and sharing escapes (listed in its tests/trust-surface.sh) and its native/nat_hash.c,
return the same acceptance result as the logical checker.

The circuit rules and authentication link are in the term-admission
challenge header. fv/GenerateCertificatePrelude.lean selects the checked
input from tests/lean/NatArithmetic.ndjson and tests/lean/LiteralAdmission.ndjson
using the pinned con-leche certificate terms. fv/verify.py checks that input
by regenerating Data.lean byte for byte before evaluating Accepted.
-/
import Spec.ArithmeticCertificate.Accepted
import Spec.ArithmeticCertificate.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem soundnessCertified (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, ArithmeticCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : ArithmeticCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem soundnessCertifiedStandard (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, ArithmeticCovered d)
    (standard : StandardAxiomsOnly h.declarations) (accepted : ArithmeticCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

end VLean.TermAdmission
