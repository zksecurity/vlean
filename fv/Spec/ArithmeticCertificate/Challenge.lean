/-
The term-admission soundness theorem extends to all fourteen protected Nat
operations, including the seven previously outside Covered. The existing
soundness and soundnessStandard statements for Covered are unchanged, so
histories in that fragment need no certificate hypothesis.

The extension is conditional on a closed, decidable statement about
con-leche's verified checker accepting the generated reference prelude.
fv/verify.py establishes that statement by compiled evaluation, not by the
kernel, and the three permitted axioms are unchanged. The link assumes that
the Lean compiler and runtime, including con-leche's allowlisted compiler
escapes (tests/trust-surface.sh) and native/nat_hash.c, return the logical
checker result.

The circuit rules and authentication link are in the term-admission
challenge header. The additional trusted link is
fv/GenerateCertificatePrelude.lean with tests/lean/NatArithmetic.ndjson,
tests/lean/LiteralAdmission.ndjson and the pinned con-leche checker and
certificate terms. fv/verify.py regenerates Data.lean byte for byte
before evaluating exactly the proposition stated here.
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
