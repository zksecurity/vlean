/- This witness reaches a nested declaration through the strengthened
admission history, after one unprotected list family. It publishes the original recursor
and the auxiliary recursor at the exact public types and rule bodies in
Spec.NestedAdmission.Rose. It fires the latter on the earlier list's nil with
fixed motives and minors, selecting the nonempty list in its nil minor.

This tests the raw mirror of crates/vlean-circuit/src/rule/nested.rs and
rule/nested/*.rs at 0e63d942 and the shared Rust source pinned by
fv/nested-rule-sources.json. The strengthened history additionally checks
literal former counts, the syntactic recursive flag, and literal recursor
major binders. These checks are separate from the raw circuit mirror.
The copied-field comparison has no pair to
check for this witness's single copy. It neither extends Covered nor asserts general
nested soundness. -/
import Spec.TermAdmission.Strengthened
import Spec.NestedAdmission.Rose

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families Core.Families.Nested
open VLean.FamilySoundness.NestedRose

theorem nestedRoseWitness :
    ∃ (Γ : Context) (list : Block),
      StrengthenedAdmits [.nested block,.family list] Γ ∧
      list.members.map (fun m => (m.former.index,m.former.name)) = [(0,listName)] ∧
      Γ.2.ctorOf 1 0 0 ∧
      Γ.2.recItem 6 0 1 5 nodeRhs ∧ Γ.2.recItem 7 0 0 1 nilRhs ∧ Γ.2.recItem 7 1 2 2 consRhs ∧
      Red Γ.1 Γ.2 auxCall nilBranch := by sorry

end VLean.TermAdmission
