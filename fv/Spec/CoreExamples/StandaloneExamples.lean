/-
Smoke-test inputs for the standalone projection, structure and iota rows.
Slot 9 is the constructor of family 10. Slot 8 supplies a recursor rule
with one field. These local declaration facts do not assert admission.
-/
import Spec.CoreExamples.Examples
import Spec.Rules.RecursorRows
set_option autoImplicit false
namespace VLean.Core.Examples

def rowEnv : Environment := { recEnv with
  kind := fun c => if c = 9 then .ctorSlot else recEnv.kind c }

def rowDeclarations : RecursorRows.Declarations where
  universeCount _ := 0
  ctorOf k c j := k = 9 ∧ c = 10 ∧ j = 0
  indData c np ni nc recFlag := c = 10 ∧ np = 0 ∧ ni = 0 ∧ nc = 1 ∧ recFlag = 0
  ctorData k np nf q := k = 9 ∧ np = 0 ∧ nf = 1 ∧ q = 2
  isInd c := c == 10
  exprPrivate _ := false
  recK _ _ _ := False
  recItem r j nf k rhs := r = 8 ∧ j = 0 ∧ nf = 1 ∧ k = 9 ∧ rhs = identity

def rowBuses : RecursorRows.Buses where
  red := Red rowEnv
  infer := Infer rowEnv
  eq := DefEq rowEnv
  stuck := Stuck rowEnv
  natSafe := NatSafe rowEnv
  etaMajor _ _ := False
  stringExpansion := StringExpansion rowEnv

def unitDeclarations : ProjectionRows.Declarations := { rowDeclarations.toDeclarations with
  ctorData := fun k np nf q => k = 9 ∧ np = 0 ∧ nf = 0 ∧ q = 2 }

end VLean.Core.Examples
