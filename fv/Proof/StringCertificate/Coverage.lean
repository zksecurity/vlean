import Proof.ArithmeticCertificate.Coverage

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

/-- In addition to arithmetic, allow the four authenticated string and character declarations.
Their unprotected dependencies already use ordinary family and point admission. -/
def StringCovered (d : Declaration) : Prop :=
  ArithmeticCovered d ∨ match d with
  | .point p => p.name = ConLeche.stringOfListName ∨ p.name = ConLeche.charOfNatName
  | .family b => ∃ m ∈ b.members, m.former.name = ConLeche.stringName ∨ m.former.name = ConLeche.charName
  | _ => False

end VLean.TermAdmission
