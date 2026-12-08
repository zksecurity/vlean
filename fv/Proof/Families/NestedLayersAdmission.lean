import Proof.Families.NestedLayersWitness
import Proof.Families.NestedRoseRawAdmission

/-!
# The doubly nested `Layers` block is admitted by the nested arm

`inductive Layers | node : UserList (UserList Layers) → Layers` after the admitted, unprotected `UserList`
family. The nested arm's premise is the relaxed certificate of `NestedLayersWitness`; the block's constants are
fresh names, none protected. The block has two auxiliary recursors, one for each nesting depth of the single
container `UserList`: `UserList (UserList Layers)` and `UserList Layers`.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedLayers
open Core Core.Admission Core.Families Core.Families.Nested VLean.TermAdmission
open VLean.FamilySoundness.NestedRose (listBlock history userBefore actualRoles)

theorem layers_unprotected : ∀ c ∈ block.constants, c.name ∉ Reserved.protectedNames := by decide

theorem layers_newNames : NewNames history (.nested block) := by
  unfold NewNames; decide

theorem layers_reaches : Admits (Declaration.nested block :: history) (block.published userBefore actualRoles) :=
  .nested UserListElimination.reachesFamily layers_newNames layers_unprotected layers_certificate_extension

/-- **The nested arm admits double nesting through one container**: the block `Layers` with its two
auxiliary recursors, after the `UserList` family. -/
theorem layersAdmitted :
    ∃ (Γ : Core.Families.Context) (list : Core.Families.Block) (p : Core.Families.Nested.PublicBlock),
      Core.Admission.Admits [.nested p, .family list] Γ ∧
      list.members.map (fun m => (m.former.index, m.former.name)) = [(0, NestedRose.listName)] ∧
      p.original.numUniverses = 0 ∧ p.original.numParams = 0 ∧
      p.original.members.map (fun m => (m.former.index, m.former.type, m.ctors.map (·.type))) =
        [(4, .sort (.succ .zero),
          [.pi (.app (.const 0 [.zero]) (.app (.const 0 [.zero]) (.const 4 []))) (.const 4 [])])] ∧
      p.auxiliary.length = 2 :=
  ⟨_, listBlock, block, layers_reaches, rfl, rfl, rfl, rfl, rfl⟩

end VLean.FamilySoundness.NestedLayers
