/-
Shared equality output, mode checks, primitive classification and delta guards.
Rust: rule.rs Rule::defeq_conclusion and Rule::delta_free; rule/guard.rs Rule::primitive,
Rule::subject_primitive, Rule::safe_premise and Rule::congruence_sides; store.rs
nat_primitive_class; crates/vlean-hash/src/reserved.rs nat_primitive_addresses and NAT_SUCC_CLASS.
Inspected at commit e26f0ca3b57a6b1eca4dfe93311a2ff3303f2845.
Assume validated expression, level and slot rows. Distinct identifiers can decode alike.
Environment defines the environment and Shape. JudgmentRules defines Stuck, Normal, NatSafe and the equality rows.
The definitions here restrict judgments covered by soundness and have no separate
semantic conclusion.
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
