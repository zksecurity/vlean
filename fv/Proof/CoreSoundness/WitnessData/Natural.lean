/-
Concrete type providers for Nat, its constructors, Nat.add, Nat.beq, Bool and
its constructors, in that order. Slots six and seven are false and true.
Naturals and Booleans have no universe parameters. The semantic witness uses
the same slots as the source reductions. The primitive class order follows
crates/vlean-hash/src/reserved.rs.
-/
import Proof.CoreSoundness.WitnessData.Basics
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

def arithmeticEnv : Environment := { primitiveEnv with
  natOpClass := fun c => if c = 8 then 3 else if c = 9 then 7 else primitiveEnv.natOpClass c
  constType := fun c n t p => if c = 8 ∨ c = 9 then
    n = 0 ∧ t = binaryNatType (.const 0 []) ∧ p = 1 else primitiveEnv.constType c n t p }

-- The shared provider supplies a monomorphic helper as the body of slot 3.
def fallbackBody : Expr := .const 8 []

def fallbackEnv : Environment := { primitiveEnv with
  kind := fun c => if c = 3 then .definition else primitiveEnv.kind c
  constValue := fun c v p => c = 3 ∧ v = fallbackBody ∧ p = 1 }

end VLean.Core.Examples
