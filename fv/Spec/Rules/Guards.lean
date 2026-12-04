/-
Shared slot observations, equality output and side conditions for the core rules.
Inspected at 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c:
  crates/vlean-circuit/src/rule.rs: build, Rule::{equality, ex, need, give, premise,
    premise_when, optional, defeq_optional, strict, defeq_conclusion, fresh,
    singleton, ea, array, inst, delta_free}
  crates/vlean-circuit/src/rule/guard.rs: Rule::{primitive, subject_primitive,
    closed, congruence_sides, reduction_sides, other_side, flagged_premise, safe_premise}
  crates/vlean-circuit/src/store.rs: expression_air, composite, level_air, nat_primitive_class
  crates/vlean-hash/src/reserved.rs: NAT_SUCC_CLASS, nat_primitive_addresses

Assume validated store payloads. Distinct identifiers may denote the same term,
level or array. Each retained rule includes its circuit derivations after decoding. Lean binders for store fields range over
their decoded values. Constructor patterns substitute fields fixed by node
lookups; singleton lists stand for the nil and snoc rows checked by singleton.
Ranks are dropped because inductive derivations are finite. The other buses
are parameters (Infer is the typing grade consumed here). The Boolean strict
is the rule row's flag; mode is the consumer's requested output.

For a standalone defeq_optional, unequal terms require a tail since their IDs
must differ. In the two reduction rules, present retains the circuit's choice
because the absence of the tail also enables terminal guards.
Lean 4.36.0 rejects a recursive occurrence under Or with these local indices.
For nonrecursive optional premises we write equality or the requested fact.
The uniquely determined Normal presence flags in evidence rows are substituted
by their enabling conditions. Link by inspection only, with no CI link check.
-/

import Spec.Rules.Term

set_option autoImplicit false

namespace VLean

-- rule.rs Rule::defeq_conclusion checks scope before supplying the two modes.
def DefEqOutput (a b : Expr) (strict mode : Bool) : Prop :=
  a.lbr = 0 ∧ b.lbr = 0 ∧ (mode = false ∨ strict = true)

-- rule/guard.rs Rule::primitive and Rule::subject_primitive. Zero means
-- unrecognized. Class 15 is Nat.succ; the other nonzero classes are binary.
def primitiveClass (env : ConstEnv) : Expr → Nat
  | .app (.app (.const c []) _) _ =>
    if env.natOpClass c = 15 then 0 else env.natOpClass c
  | .app (.const c []) _ => if env.natOpClass c = 15 then 15 else 0
  | _ => 0

-- rule/guard.rs Rule::reduction_sides tests NAT with a nonzero digit count.
def positiveLiteral : Expr → Prop
  | .natLit n => n ≠ 0
  | _ => False

-- rule/guard.rs Rule::safe_premise can consume extra evidence when need is false.
def safePremise (natSafe : Expr → Expr → Prop) (s safe : Expr) (need : Prop) : Prop :=
  natSafe s safe ∨ (s = safe ∧ ¬ need)

-- rule/guard.rs Rule::congruence_sides, in lookup order.
def congruenceSides (env : ConstEnv) (natSafe : Expr → Expr → Prop)
    (normal : Expr → Nat → Prop) (a b aSafe bSafe : Expr) (strict : Bool) : Prop :=
  let ka := primitiveClass env a
  let kb := primitiveClass env b
  let offset := ka = 15 ∧ kb = 15
  let evaluates := (a.fvb = 0 ∧ b.fvb = 0) ∨ strict = true
  safePremise natSafe a aSafe (ka ≠ 0 ∧ ¬offset ∧ evaluates) ∧
  safePremise natSafe b bSafe (kb ≠ 0 ∧ ¬offset ∧ evaluates) ∧
  (ka = 0 → normal a 2) ∧
  (kb = 0 → normal b 2)

-- rule.rs Rule::delta_free inspects a slot only for a constant spine head.
def deltaFreeHead (env : ConstEnv) : Expr → Prop
  | .const c _ => env.isDefOrThm c = false
  | _ => True

def Expr.isLam : Expr → Bool
  | .lam .. => true
  | _ => false

def Expr.isPi : Expr → Bool
  | .pi .. => true
  | _ => false

end VLean
