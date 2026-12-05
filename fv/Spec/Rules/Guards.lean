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

-- rule/guard.rs Rule::reduction_sides tests NAT with a nonzero digit count.
def positiveLiteral : Expr → Prop
  | .natLit n => n ≠ 0
  | _ => False

-- rule/guard.rs Rule::safe_premise can consume extra evidence when need is false.
def safePremise (natSafe : Expr → Expr → Prop) (s safe : Expr) (need : Prop) : Prop :=
  natSafe s safe ∨ (s = safe ∧ ¬ need)

def Expr.isLam : Expr → Bool
  | .lam .. => true
  | _ => false

def Expr.isPi : Expr → Bool
  | .pi .. => true
  | _ => false

end VLean
