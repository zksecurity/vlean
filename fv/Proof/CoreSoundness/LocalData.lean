/-
Inputs for the projection, structure and iota examples in the recursive circuit relations.
Slot 9 is the constructor of family 10. Slot 8 supplies a recursor rule
with one field. These local declaration facts do not assert admission.
-/
import Proof.CoreLocality.Examples
import Spec.Rules.RecursorRows
set_option autoImplicit false
namespace VLean.Core.Examples

-- A public recursor with one argument before the major and no indices.
def recEnv : Environment := { env with
  kind := fun c => if c = 8 then .recursorSlot else env.kind c
  recData := fun c n i p => c = 8 ∧ n = 1 ∧ i = 0 ∧ p = 2 }

def rowDeclarations : RecursorRows.Declarations where
  universeCount _ := 0
  ctorOf k c j := k = 9 ∧ c = 10 ∧ j = 0
  indData c np ni nc recFlag := c = 10 ∧ np = 0 ∧ ni = 0 ∧ nc = 1 ∧ recFlag = 0
  ctorData k np nf q := k = 9 ∧ np = 0 ∧ nf = 1 ∧ q = 2
  isInd c := c == 10
  exprPrivate _ := false
  recK _ _ _ := False
  recItem r j nf k rhs := r = 8 ∧ j = 0 ∧ nf = 1 ∧ k = 9 ∧ rhs = identity

end VLean.Core.Examples
