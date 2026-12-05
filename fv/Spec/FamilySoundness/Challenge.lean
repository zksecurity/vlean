/-
A concrete indexed family step from the empty context publishes the
canonical types and computation rule of Eq and its K observation. This witness
and the three direct witnesses exercise the term rules themselves, not
reserved-name logic in an admission history or installation theorems. The direct
witnesses give an empty type with a recursor but no equations, and a
two-constructor enumeration, and Nat with its nullary and recursive
equations. The Nat witness compares the names, types and both ordered
rules with con-leche. Reserved.record has no inductive declarations, so
no block matches a reserved identity. The Nat step starts directly from
the empty context, with no assigned roles and thus no Nat or successor
observations. It does not witness admission through a history. The direct
rules are transcribed in
Spec.Rules.Families.Direct and Spec.Rules.Families.RecursiveDirect.

The term-level rule and its inspection links are in Spec.Rules.Families
and Spec.Rules.Families.Indexed. This challenge has no external fixture.
-/
import Spec.Rules.Reserved
import Spec.CoreSoundness.Agreements.Environment
import ConLeche.Kernel.Basis.Eq
import ConLeche.Kernel.Basis.Nat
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

theorem directRecursiveWitness :
    let roles := Core.Admission.Reserved.roles (fun _ => none)
    let annotations := Core.Admission.Reserved.annotations (fun _ => none)
    ∃ (b : Block) (m : Member) (Γ : Context) (n : Names) (z s : Constructor),
      DirectRecursiveMember roles annotations (withColumns Core.Admission.empty b roles) b m ∧
      FamilyStep roles annotations Core.Admission.empty b Γ ∧
      b.members = [m] ∧ b.numUniverses = 0 ∧ b.numParams = 0 ∧ b.large = true ∧
      m.numIndices = 0 ∧ m.ctors = [z,s] ∧ z.numFields = 0 ∧ s.numFields = 1 ∧
      m.former.name = ConLeche.natName ∧ z.name = ConLeche.natZeroName ∧
      s.name = ConLeche.natSuccName ∧ m.recursor.name = ConLeche.natName.str "rec" ∧
      (∀ e ∈ b.entries, n.constant e.constant.index = e.constant.name) ∧
      term (declarationNames n []) id m.former.type = ConLeche.natA.toConstantVal.type ∧
      term (declarationNames n []) id z.type = ConLeche.natZeroA.toConstantVal.type ∧
      term (declarationNames n []) id s.type = ConLeche.natSuccA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.uN]) id m.recursor.type = ConLeche.natRecA.toConstantVal.type ∧
      term (declarationNames n [ConLeche.uN]) id z.rhs = ConLeche.Semantics.natRecZeroRule.rhs ∧
      term (declarationNames n [ConLeche.uN]) id s.rhs = ConLeche.Semantics.natRecSuccRule.rhs ∧
      Γ.2.recItem m.recursor.index 0 0 z.index z.rhs ∧
      Γ.2.recItem m.recursor.index 1 1 s.index s.rhs ∧
      Γ.2.indData m.former.index 0 0 2 1 ∧
      Γ.1.recData m.recursor.index 3 0 0 ∧
      Γ.2.ctorData z.index 0 0 0 ∧ Γ.2.ctorData s.index 0 1 0 ∧
      (∀ p q, ¬ Γ.2.recK m.recursor.index p q) := by
  sorry

end VLean.FamilySoundness
