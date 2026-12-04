/-
Core DefEq rule rows, including the distinct red-ev and app-ev catalog entries.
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

-- rule/guard.rs Rule::reduction_sides with Rule::other_side and Rule::safe_premise.
def reductionSides (env : ConstEnv) (red infer natSafe : Expr → Expr → Prop)
    (normal : Expr → Nat → Prop) (a b full safe p s sortL : Expr)
    (l : Level) (strict proof present : Bool) : Prop :=
  let atEnd := present = false
  let inspectFull := atEnd ∧ proof = false
  let k := primitiveClass env full
  let offset := k = 15 ∧ positiveLiteral a
  (proof = true → atEnd) ∧
  (¬inspectFull → full = b) ∧
  (b = full ∨ red b full) ∧
  safePremise natSafe full safe
    (inspectFull ∧ k ≠ 0 ∧ ¬offset ∧ (strict = true ∨ full.fvb = 0)) ∧
  (inspectFull ∧ k = 0 → normal full 2) ∧
  (proof = true → normal b 1) ∧
  (proof = true → infer b p) ∧
  (proof = true → infer p s) ∧
  (proof = false → s = sortL) ∧
  (s = sortL ∨ red s sortL) ∧
  (proof = true → sortL = .sort l) ∧
  (proof = true → l = .zero)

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

inductive DefEq (env : ConstEnv) (red infer : Expr → Expr → Prop)
    (lnorm : Level → Level → Prop) (levelEqArray : List Level → List Level → Prop)
    (inst : Expr → List Expr → Nat → Expr → Prop) (spine : Expr → Expr → List Expr → Prop)
    (shape : Expr → Prop) (normal : Expr → Nat → Prop) (natSafe : Expr → Expr → Prop) :
    Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("symm"), Rule::premise, Rule::defeq_conclusion
  | defeq_symm (a b : Expr) (strict mode : Bool)
      (reverse : DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe b a strict)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a b mode
  -- rule.rs Rule::equality("red"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_red (a a' b : Expr) (strict mode present : Bool)
      (step : red a a')
      (tail : present = true → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a' b strict)
      (atEnd : present = false → a' = b)
      (terminal : present = false → shape b)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a b mode
  -- rule.rs Rule::equality("red-ev"); rule/guard.rs Rule::reduction_sides
  | defeq_red_ev (a a' b full safe p s sortL : Expr) (l : Level) (strict mode proof present : Bool)
      (step : red a a')
      (tail : present = true → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a' b strict)
      (atEnd : present = false → a' = b)
      (sides : reductionSides env red infer natSafe normal a b full safe p s sortL l strict proof present)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a b mode
  -- rule.rs Rule::equality("app"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_app (f x g y : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe f g strict)
      (arguments : x ≠ y → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe x y strict)
      (leftShape : shape (.app f x)) (rightShape : shape (.app g y))
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("app-ev"); rule/guard.rs Rule::congruence_sides
  | defeq_app_ev (f x g y aSafe bSafe : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe f g strict)
      (arguments : x ≠ y → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe x y strict)
      (sides : congruenceSides env natSafe normal (.app f x) (.app g y) aSafe bSafe strict)
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("lam"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_lam (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d)
      (freshRight : (Expr.lam a' t).fvb ≤ d)
      (openLeft : inst s [.fvar d a] 0 s')
      (openRight : inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe s' t' strict)
      (output : DefEqOutput (.lam a s) (.lam a' t) strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.lam a s) (.lam a' t) mode
  -- rule.rs Rule::equality("pi"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_pi (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a a' strict)
      (freshLeft : (Expr.pi a s).fvb ≤ d)
      (freshRight : (Expr.pi a' t).fvb ≤ d)
      (openLeft : inst s [.fvar d a] 0 s')
      (openRight : inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe s' t' strict)
      (output : DefEqOutput (.pi a s) (.pi a' t) strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.pi a s) (.pi a' t) mode
  -- rule.rs Rule::equality("sort"), Rule::need, Rule::defeq_conclusion
  | defeq_sort (u v n : Level) (strict mode : Bool)
      (leftNorm : lnorm u n) (rightNorm : lnorm v n)
      (output : DefEqOutput (.sort u) (.sort v) strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.sort u) (.sort v) mode
  -- rule.rs Rule::equality("const"), Rule::premise, Rule::defeq_conclusion
  | defeq_const (c : Nat) (us vs : List Level) (strict mode : Bool)
      (whenUnfolded : env.isDefOrThm c = true → us = vs)
      (levels : levelEqArray us vs)
      (output : DefEqOutput (.const c us) (.const c vs) strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.const c us) (.const c vs) mode
  -- rule.rs Rule::equality("eta"), Rule::delta_free, Rule::fresh, Rule::inst
  | defeq_eta (a s f head : Expr) (args : List Expr) (a' b ty s' : Expr)
      (d : Nat) (strict mode : Bool)
      (decompose : spine f head args) (headGuard : deltaFreeHead env head)
      (nonLambda : f.isLam = false)
      (typeOf : infer f ty) (toPi : ty = .pi a' b ∨ red ty (.pi a' b))
      (domains : a ≠ a' → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d) (freshRight : f.fvb ≤ d)
      (openLeft : inst s [.fvar d a] 0 s')
      (bodies : s' ≠ .app f (.fvar d a) → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe s' (.app f (.fvar d a)) strict)
      (normalRight : normal f 2)
      (output : DefEqOutput (.lam a s) f strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe (.lam a s) f mode
  -- rule.rs Rule::equality("irrel"), Rule::optional, Rule::defeq_optional
  | defeq_irrel (a b p s q : Expr) (l : Level) (strict mode : Bool)
      (lambdaGuard : ¬(a.isLam = true ∧ b.isLam = true))
      (piGuard : ¬(a.isPi = true ∧ b.isPi = true))
      (typeOfLeft : infer a p) (typeOfType : infer p s)
      (toSort : s = .sort l ∨ red s (.sort l))
      (propLevel : l.isZero = true)
      (typeOfRight : infer b q)
      (types : p ≠ q → DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe p q strict)
      (normalLeft : normal a 1) (normalRight : normal b 1)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer lnorm levelEqArray inst spine shape normal natSafe a b mode

end VLean
