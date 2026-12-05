/-
Inputs for non-vacuity examples. The first environment provides a definition of Prop
and a universe-polymorphic axiom. natEnv supplies the Nat type pin; natConstructorEnv
also supplies zero and successor. recEnv provides a public recursor and its counts.
Provider numbers are shared where the type and value must come from the same rank.
The examples use the validated-store reading of Spec.Rules.Term and the declaration
observations of Spec.Rules.Reduction. Their link to rule.rs is by inspection.
Inspected at commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
-/

import Spec.Rules.RecursiveRecursor

set_option autoImplicit false

namespace VLean.Core.Examples

def propSort : Expr := .sort .zero
def typeSort : Expr := .sort (.succ .zero)
def identity : Expr := .lam typeSort (.bvar 0)
def identityType : Expr := .pi typeSort typeSort

def env : Environment where
  kind c := if c = 0 then .definition else .axiomSlot
  stringAddress _ := none
  quotAddress _ := none
  slotPrivate _ := false
  recData _ _ _ _ := False
  slotType _ := .sort .zero
  natAddress _ := false
  boolCtorAddress _ := none
  natCtorAddress _ := none
  natOpClass _ := 0
  eliminator _ := false
  eagerReduce _ := false
  constType c n t rank :=
    (c = 0 ∧ n = 0 ∧ t = typeSort ∧ rank = 1) ∨
    (c = 1 ∧ n = 1 ∧ t = .sort (.param 0) ∧ rank = 2)
  constValue c v rank := c = 0 ∧ v = propSort ∧ rank = 1

-- A zero-universe type provider at Nat's pinned address.
def natEnv : Environment := { env with
  natAddress := fun c => c == 0
  kind := fun _ => .other
  constType := fun c n t p => c = 0 ∧ n = 0 ∧ t = typeSort ∧ p = 1
  constValue := fun _ _ _ => False }

-- Slots 0, 1 and 2 correspond to Nat, Nat.zero and Nat.succ respectively.
def natConstructorType : Nat → Expr
  | 0 => typeSort
  | 1 => .const 0 []
  | _ => .pi (.const 0 []) (.const 0 [])

def natConstructorEnv : Environment := { natEnv with
  natCtorAddress := fun c => match c with | 1 => some false | 2 => some true | _ => none
  natOpClass := fun c => if c = 2 then 15 else 0
  constType := fun c n t p => c < 3 ∧ n = 0 ∧ t = natConstructorType c ∧ p = 1 }

-- A public recursor with one argument before the major and no indices.
def recEnv : Environment := { env with
  kind := fun c => if c = 8 then .recursorSlot else env.kind c
  recData := fun c n i p => c = 8 ∧ n = 1 ∧ i = 0 ∧ p = 2 }

end VLean.Core.Examples
