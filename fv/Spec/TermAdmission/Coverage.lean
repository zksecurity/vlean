/- Fragment of the admission rules for which a model is constructed. -/
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

/-- Every admitted family with only unprotected entries is covered. Admission
authenticates nonrecursive Eq and Bool and recursive Nat. Quotient steps
require canonical Eq. Nested admission is not yet covered. -/
def Covered : Declaration → Prop
  | .point p => p.name ∈ Reserved.protectedNames →
      p.name ∈ [ConLeche.Name.str .anonymous "optParam", .str .anonymous "outParam",
        .str .anonymous "semiOutParam", ConLeche.eagerReduceName, ConLeche.quotSoundName]
  | .quotient _ => True
  | .family b =>
      (∀ e ∈ b.entries, e.constant.name ∉ Reserved.protectedNames) ∨
      (b.recursive = false ∧ ∃ m ∈ b.members,
        m.former.name = ConLeche.eqName ∨ m.former.name = ConLeche.boolName) ∨
      (b.recursive = true ∧ ∃ m ∈ b.members, m.former.name = ConLeche.natName)
  | .nested _ => False

end VLean.TermAdmission
