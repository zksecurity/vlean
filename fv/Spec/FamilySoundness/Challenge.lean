/-
A concrete indexed family step from the empty context publishes the
canonical types and computation rule of Eq and its K observation. This witness
and the two direct witnesses exercise the term rules themselves, not
reserved-name logic in an admission history or installation theorems. The direct
witnesses give an empty type with a recursor but no equations, and a
two-constructor enumeration with both ordered equations. Their rules
are transcribed in Spec.Rules.Families.Direct.

The term-level rule and its inspection links are in Spec.Rules.Families
and Spec.Rules.Families.Indexed. This challenge has no external fixture.
-/
import Spec.TermAdmission.Reserved
import Spec.CoreSoundness.Agreements.Environment
import ConLeche.Kernel.Basis.Eq
import ConLeche.Semantics.BasisRules

set_option autoImplicit false
namespace VLean.FamilySoundness
open Core Core.Families CoreSoundness

theorem indexedWitness :
    ∃ (b : Block) (m : Member) (c : Constructor) (Γ : Context) (n : Names),
      FamilyStep (Core.Admission.Reserved.roles (fun _ => none))
        (Core.Admission.Reserved.annotations (fun _ => none)) Core.Admission.empty b Γ ∧
      b.numUniverses = 1 ∧ b.numParams = 2 ∧ b.members = [m] ∧
      m.numIndices = 1 ∧ m.ctors = [c] ∧ c.numFields = 0 ∧
      m.former.name = ConLeche.eqName ∧ c.name = ConLeche.eqReflName ∧ m.recursor.name = ConLeche.eqName.str "rec" ∧
      (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) ∧
      term (declarationNames n [ConLeche.uN]) id m.former.type = ConLeche.eqA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.uN]) id c.type = ConLeche.eqReflA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id m.recursor.type = ConLeche.eqRecA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.u1N,ConLeche.uN]) id c.rhs = ConLeche.Semantics.eqRecRule.rhs ∧
      Γ.2.recItem m.recursor.index 0 0 c.index c.rhs ∧ Γ.2.recK m.recursor.index 2 0 := by
  sorry

theorem emptyWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (m : Member) (Γ : Context),
      EmptyMember roles (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      Γ.1.recData m.recursor.index 1 0 0 ∧
      (∀ j f c rhs, ¬ Γ.2.recItem m.recursor.index j f c rhs) := by
  sorry

theorem directEnumerationWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (m : Member) (Γ : Context) (left right : Constructor),
      DirectMember roles annotations (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      m.ctors = [left,right] ∧ left.index ≠ right.index ∧
      Γ.2.recItem m.recursor.index 0 0 left.index left.rhs ∧
      Γ.2.recItem m.recursor.index 1 0 right.index right.rhs := by
  sorry

end VLean.FamilySoundness
