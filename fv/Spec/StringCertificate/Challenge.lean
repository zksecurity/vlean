/-
Term-admission soundness includes the authenticated String and Char blocks
and String.ofList and Char.ofNat, so the string literal rules can read
the actual pinned library declarations. The existing arithmetic and
term-admission theorems do not require this string extension.

The extension is conditional on a closed, decidable statement about
con-leche's verified checker accepting the arithmetic prelude plus the
generated string stream. fv/verify.py establishes it using the Lean
compiler's IR interpreter and runtime, not the kernel. This assumes
the same logical acceptance result, with con-leche's runtime escapes
described in the arithmetic-certificate challenge. The three permitted
axioms are unchanged.

The same admission gate is in vlean-circuit/src/store.rs:513–526.
String expansion and comparison use rule/string.rs:36–97 and the literal
typing cases in rule.rs:1106–1145. The rules are unchanged here.
fv/GenerateReserved.lean follows their identity dependencies in
tests/lean/LiteralAdmission.ndjson. The Rust pin test
(vlean-cli/tests/workflow.rs:1918–1934,2343–2360) hashes that same export.
fv/GenerateCertificatePrelude.lean selects the checked reference stream.
fv/verify.py regenerates both data files byte for byte before running
the acceptance check.

The standard-axiom character witness admits the exact Char block with no
nonstandard axioms and gives a model under the string acceptance premise.
It stops before Char.ofNat. The two literal-admission witnesses below use
neither acceptance premise. The
string witness checks, infers, expands and compares the Unicode literal λ
in an admitted history. The histories may contain unprotected object-language
axioms. Theorem identities bind their types, not their proofs. Those two
witnesses do not claim standard axioms or a model.
-/
import Spec.StringCertificate.Accepted
import Spec.StringCertificate.Coverage
import Spec.TermAdmission.PublicAxioms

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

theorem soundnessStrings (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, StringCovered d)
    (ax : AxiomHypothesis V h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem soundnessStringsStandard (V : Type _) [ConLeche.SetTheory V]
    (Γ : Families.Context) (h : Admitted Γ)
    (coverage : ∀ d ∈ h.declarations, StringCovered d)
    (standard : StandardAxiomsOnly h.declarations) (accepted : StringCertificate.Accepted) :
    ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations)) := by sorry

theorem reservedCharStandardWitness (V : Type _) [ConLeche.SetTheory V] :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member),
      Declaration.family b ∈ h.declarations ∧ b.members = [m] ∧
      m.former.name = ConLeche.charName ∧
      canonical h.declarations m.former.index = some ConLeche.charName ∧
      Γ.1.stringAddress m.former.index = some .charType ∧
      ¬ ArithmeticCovered (.family b) ∧ (∀ d ∈ h.declarations, StringCovered d) ∧
      StandardAxiomsOnly h.declarations ∧
      (StringCertificate.Accepted →
        ∃ model, ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (translate h.declarations))) := by sorry

theorem reservedCharWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block) (m : Families.Member) (p : Point),
      Declaration.family b ∈ h.declarations ∧ Declaration.point p ∈ h.declarations ∧
      b.members = [m] ∧ m.former.name = ConLeche.charName ∧ p.name = ConLeche.charOfNatName ∧
      canonical h.declarations m.former.index = some ConLeche.charName ∧
      canonical h.declarations p.index = some ConLeche.charOfNatName ∧
      Γ.1.stringAddress m.former.index = some .charType ∧
      Γ.1.stringAddress p.index = some .charOfNat ∧
      (∀ d ∈ h.declarations, StringCovered d) := by sorry

theorem reservedStringLiteralWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block)
      (m : Families.Member) (p : Point) (expanded : Expr),
      Declaration.family b ∈ h.declarations ∧ Declaration.point p ∈ h.declarations ∧
      b.members = [m] ∧ m.former.name = ConLeche.stringName ∧ p.name = ConLeche.stringOfListName ∧
      canonical h.declarations m.former.index = some ConLeche.stringName ∧
      canonical h.declarations p.index = some ConLeche.stringOfListName ∧
      Γ.1.stringAddress m.former.index = some .stringType ∧
      Γ.1.stringAddress p.index = some .ofList ∧
      (∀ d ∈ h.declarations, StringCovered d) ∧ ¬ ArithmeticCovered (.point p) ∧
      Core.Check Γ.1 Γ.2 (.strLit "λ") (.const m.former.index []) ∧
      Core.Infer Γ.1 Γ.2 (.strLit "λ") (.const m.former.index []) ∧
      Core.Recursive.StringExpansion (Core.Recursive.Full Γ.1 Γ.2) "λ" expanded ∧
      Core.DefEq Γ.1 Γ.2 (.strLit "λ") expanded true := by sorry

end VLean.TermAdmission
