/- The nested arm states the planned replacement of circuit admission. Rust at
the pinned revision still implements the kernel-style private pipeline. Its
source pins trigger re-inspection of proof-side audit material; they do not
link this replacement rule to current Rust acceptance. The nested claims say
nothing about the circuit until that replacement is implemented.

Public nested admission witnesses. Rose is admitted after one unprotected
UserList family by the complete public certificate. Its original and auxiliary
recursors have the literal public types and rule bodies in Rose.lean, and the
auxiliary iota step selects the list nil minor.

The second theorem independently witnesses the certificate with the preceding
history's source groups, roles and annotation identities. No private compiler,
shadow, restoration or accepted-checker premise is an input to admission.
The name-guard theorem rejects every nested presentation claiming Nat, including
one with surplus auxiliary classes (store.rs:507–527).

The relevant Rust source interfaces are pinned in fv/nested-rule-sources.json;
verify.py checks those pins and the reserved identities against the export.
The private compile/check/restore transcription is proof-side audit material.
-/
import Spec.TermAdmission.Admitted
import Spec.NestedAdmission.Rose
import Spec.Rules.Families.NestedPublicRelaxedCertificate

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested
open VLean.FamilySoundness.NestedRose

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      Admits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by sorry

theorem nestedRosePublicCertificate :
    ∃ (list : Block) (before after : Context)
      (src : PublicCheck.Sources before (sourceGroups [.family list]))
      (w : PublicCheck.RelaxedWitness),
      Admits [.family list] before ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      NewNames [.family list] (.nested block) ∧
      (∀ c ∈ block.constants, c.name ∉ Reserved.protectedNames) ∧
      PublicCheck.RelaxedCertificate (Reserved.roles (canonical [.family list]))
        (Reserved.annotations (canonical [.family list])) (sourceGroups [.family list])
        before block src w after := by sorry

theorem nestedNatRejected (xs : List Declaration) (Γ : Context) (p : PublicBlock)
    (admitted : Admits xs Γ) (seen : Declaration.nested p ∈ xs)
    (named : ∃ c ∈ p.constants, c.name = ConLeche.natName) : False := by sorry

end VLean.TermAdmission
