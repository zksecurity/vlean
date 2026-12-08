import Proof.TermAdmission.Coverage

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission

/-- The original model fragment and the additional certificate-backed Nat
definitions. con-leche's list includes Nat.shiftLeft, already in Covered.
Admission and the circuit rows are unchanged. -/
def ArithmeticCovered (d : Declaration) : Prop :=
  Covered d ∨ match d with
  | .point p => p.name ∈ ConLeche.natDivModNames
  | _ => False

end VLean.TermAdmission
