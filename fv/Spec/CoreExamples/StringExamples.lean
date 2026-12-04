/-
Concrete decoded slots for the literal, list and character declarations consumed
by rule/string.rs. The type templates use positional universe parameters, with
slot 6 for Nat, slot 7 for List and slots 18/19 for Nat.zero/Nat.succ. The examples assert source derivations.
-/
import Spec.Rules.RecursiveRecursor
set_option autoImplicit false
namespace VLean.Core.Examples

def stringPinAt : Nat → Option StringPin
  | 0 => some .stringType
  | 1 => some .ofList
  | 2 => some .listNil
  | 3 => some .listCons
  | 4 => some .charType
  | 5 => some .charOfNat
  | _ => none

def stringSlotType : Nat → Expr
  | 0 | 4 | 6 => .sort (.succ .zero)
  | 1 => .pi (.app (.const 7 [.zero]) (.const 4 [])) (.const 0 [])
  | 2 => .pi (.sort (.succ (.param 0))) (.app (.const 7 [.param 0]) (.bvar 0))
  | 3 => .pi (.sort (.succ (.param 0))) (.pi (.bvar 0)
      (.pi (.app (.const 7 [.param 0]) (.bvar 1)) (.app (.const 7 [.param 0]) (.bvar 2))))
  | 5 => .pi (.const 6 []) (.const 4 [])
  | 7 => .pi (.sort (.succ (.param 0))) (.sort (.succ (.param 0)))
  | 18 => .const 6 []
  | 19 => .pi (.const 6 []) (.const 6 [])
  | _ => .sort .zero

def stringEnv : Environment where
  kind _ := .other
  boolCtorAddress _ := none
  natCtorAddress c := if c = 18 then some false else if c = 19 then some true else none
  natOpClass _ := 0
  eliminator _ := false
  eagerReduce _ := false
  natAddress c := c == 6
  stringAddress := stringPinAt
  quotAddress _ := none
  slotPrivate _ := false
  recData _ _ _ _ := False
  slotType := stringSlotType
  constType c arity t p := (c < 8 ∨ c = 18 ∨ c = 19) ∧ arity = (if c = 2 ∨ c = 3 ∨ c = 7 then 1 else 0) ∧
    t = stringSlotType c ∧ p = 1
  constValue _ _ _ := False

def charNil : Expr := .app (.const 2 [.zero]) (.const 4 [])

def charCons (ch : Char) (tail : Expr) : Expr :=
  .app (.app (.app (.const 3 [.zero]) (.const 4 []))
    (.app (.const 5 []) (.natLit ch.toNat))) tail

end VLean.Core.Examples
