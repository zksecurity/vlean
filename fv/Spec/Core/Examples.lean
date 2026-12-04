/-
Concrete inputs for the Core comparator challenge. Slot 0 is a definition of Prop,
with type Sort 1. Slot 1 is an axiom with one universe parameter and type Sort u.
Only those two slots have type facts, and only slot 0 has a value fact. The provider
number is shared for the definition's type and value. The total kind and class
observations are read only for these slots in the examples.
Rust link by inspection only at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c,
crates/vlean-circuit/src/rule.rs Rule::{typing,reduction,equality}. Assumes the
store interpretation in Spec.Rules.Term. No additional rules or judgment parameters.
-/

import Spec.Rules.Typing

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
