import Proof.NestedAdmission.Rose
import Proof.TermAdmission.UserListElimination

/-!
# The shared data of the `UserList` / `Rose` witness

The preceding history of the public `Rose` block (the admitted `UserList` family) and the roles and
annotation identities its canonical reserved history gives. This is the data every `Rose` file reads; it
contains no admission step, so the raw certificate files and the old compiled admission both import it
without depending on one another.
-/

set_option autoImplicit false
namespace VLean.FamilySoundness.NestedRose
open Core Core.Families Core.Families.Nested Core.Admission

abbrev listBlock := VLean.TermAdmission.UserListElimination.block
abbrev history := [Declaration.family listBlock]
abbrev actualRoles := Reserved.roles (canonical history)
abbrev actualAnnotations := Reserved.annotations (canonical history)

end VLean.FamilySoundness.NestedRose
