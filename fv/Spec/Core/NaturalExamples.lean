/-
Concrete type providers for Nat, its constructors, Nat.add, Nat.beq, Bool and
its constructors, in that order. Slots six and seven are false and true.
Naturals and Booleans have no universe parameters. The semantic witness uses
the same slots as the source reductions. The primitive class order follows
crates/vlean-hash/src/reserved.rs.
-/
import Spec.Core.Examples
set_option autoImplicit false
namespace VLean.Core.Examples

def binaryNatType (codomain : Expr) : Expr := .pi (.const 0 []) (.pi (.const 0 []) codomain)

def primitiveType : Nat → Expr
  | 0 => typeSort
  | 1 => .const 0 []
  | 2 => .pi (.const 0 []) (.const 0 [])
  | 3 => binaryNatType (.const 0 [])
  | 4 => binaryNatType (.const 5 [])
  | 5 => typeSort
  | _ => .const 5 []

def primitiveEnv : Environment := { natConstructorEnv with
  natOpClass := fun c => match c with | 2 => 15 | 3 => 1 | 4 => 8 | _ => 0
  boolCtorAddress := fun c => match c with | 6 => some false | 7 => some true | _ => none
  constType := fun c n t p => c < 8 ∧ n = 0 ∧ t = primitiveType c ∧ p = 1 }

end VLean.Core.Examples
