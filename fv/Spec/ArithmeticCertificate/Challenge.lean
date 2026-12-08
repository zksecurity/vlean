/-
The nested arm is the planned replacement of circuit admission. Rust at the
pinned revision still implements the private pipeline. Its pins trigger
re-inspection of proof-side audit material, not a mirror check for this rule.
The nested part of this theorem says nothing about circuit acceptance until
the replacement is implemented.

The term-admission soundness theorem extends to all fourteen protected Nat
operations, including the seven previously outside Covered. The existing
soundness and soundnessStandard statements for Covered are unchanged, so
histories in that fragment need no certificate hypothesis.

The extension is conditional on a closed, decidable statement about
con-leche's verified checker accepting the generated reference prelude.
fv/verify.py establishes that statement using the Lean compiler's IR
interpreter, not the kernel. The three permitted axioms are unchanged.
If Accepted is false, the two soundness theorems make no claim. The executed check
assumes the compiler and runtime, including con-leche's pointer equality
and sharing escapes (listed in its tests/trust-surface.sh) and its native/nat_hash.c,
return the same acceptance result as the logical checker.

The circuit rules and authentication link are in the term-admission
challenge header. fv/GenerateCertificatePrelude.lean selects the checked
input from tests/lean/NatArithmetic.ndjson and tests/lean/LiteralAdmission.ndjson
using the pinned con-leche certificate terms. fv/verify.py checks that input
by regenerating Data.lean byte for byte before evaluating Accepted.

The seven admitted-history witnesses do not assume Accepted. Each includes
one of the seven additional operations and exercises its literal row.
A few source theorem bodies use separate object-language axiom declarations.
The Rust importer hashes theorem types and omits the proofs
(crates/vlean-import/src/lib.rs:803–811), so this retains the pinned identities.
These witnesses do not claim StandardAxiomsOnly or a model of those axioms.
Neither the circuit rules nor the axiom allowance for the Lean proofs changes.
-/
import Spec.ArithmeticCertificate.Accepted
import Spec.ArithmeticCertificate.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Primitive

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

theorem reservedNatDivWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natDivName ∧
      canonical h.declarations p.index = some ConLeche.natDivName ∧
      Γ.1.natOpClass p.index = 4 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 0)) (.natLit 0) := by sorry

theorem reservedNatModWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natModName ∧
      canonical h.declarations p.index = some ConLeche.natModName ∧
      Γ.1.natOpClass p.index = 5 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 0) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 0)) (.natLit 1) := by sorry

theorem reservedNatShiftRightWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natShiftRightName ∧
      canonical h.declarations p.index = some ConLeche.natShiftRightName ∧
      Γ.1.natOpClass p.index = 14 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 2) (.natLit 1)) (.natLit 1) := by sorry

theorem reservedNatGcdWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natGcdName ∧
      canonical h.declarations p.index = some ConLeche.natGcdName ∧
      Γ.1.natOpClass p.index = 6 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) := by sorry

theorem reservedNatLandWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natLandName ∧
      canonical h.declarations p.index = some ConLeche.natLandName ∧
      Γ.1.natOpClass p.index = 10 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) := by sorry

theorem reservedNatLorWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natLorName ∧
      canonical h.declarations p.index = some ConLeche.natLorName ∧
      Γ.1.natOpClass p.index = 11 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 1) := by sorry

theorem reservedNatXorWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (p : Point),
      Declaration.point p ∈ h.declarations ∧ p.name = ConLeche.natXorName ∧
      canonical h.declarations p.index = some ConLeche.natXorName ∧
      Γ.1.natOpClass p.index = 12 ∧ (∀ d ∈ h.declarations, ArithmeticCovered d) ∧
      ¬ Covered (.point p) ∧
      Core.Red Γ.1 Γ.2 (app₂ p.index (.natLit 1) (.natLit 1)) (.natLit 0) := by sorry

end VLean.TermAdmission
