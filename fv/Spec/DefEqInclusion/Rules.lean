/-
Strengthened copy of the core equality rules in Spec.Rules.DefEqCore.
Premises marked “added” are requirements of this prototype.
The added fullInfer parameter stands for the circuit's Check judgment.
-/

import Spec.Rules.DefEqCore

set_option autoImplicit false

namespace VLean.Inclusion

def etaHead : Expr → Bool
  | .lam .. | .letE .. => false
  | _ => true

inductive DefEq (env : ConstEnv) (red infer fullInfer : Expr → Expr → Prop)
    (lnorm : Level → Level → Prop) (levelEqArray : List Level → List Level → Prop)
    (inst : Expr → List Expr → Nat → Expr → Prop) (spine : Expr → Expr → List Expr → Prop)
    (shape : Expr → Prop) (normal : Expr → Nat → Prop) (natSafe : Expr → Expr → Prop) :
    Expr → Expr → Bool → Prop where
  -- rule.rs Rule::equality("symm"), Rule::premise, Rule::defeq_conclusion
  | defeq_symm (a b : Expr) (strict mode : Bool)
      (reverse : DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe b a strict)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a b mode
  -- rule.rs Rule::equality("red"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_red (a a' b : Expr) (strict mode present : Bool)
      (step : red a a')
      (tail : present = true → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a' b strict)
      (atEnd : present = false → a' = b)
      (terminal : present = false → shape b)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a b mode
  -- rule.rs Rule::equality("red-ev"); rule/guard.rs Rule::reduction_sides
  | defeq_red_ev (a a' b full safe p s sortL : Expr) (l : Level) (strict mode proof present : Bool)
      (step : red a a')
      (tail : present = true → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a' b strict)
      (atEnd : present = false → a' = b)
      (sides : reductionSides env red infer natSafe normal a b full safe p s sortL l strict proof present)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a b mode
  -- rule.rs Rule::equality("app"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_app (f x g y : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe f g strict)
      (arguments : x ≠ y → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe x y strict)
      (leftShape : shape (.app f x)) (rightShape : shape (.app g y))
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("app-ev"); rule/guard.rs Rule::congruence_sides
  | defeq_app_ev (f x g y aSafe bSafe : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe f g strict)
      (arguments : x ≠ y → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe x y strict)
      (sides : congruenceSides env natSafe normal (.app f x) (.app g y) aSafe bSafe strict)
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("lam"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_lam (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d)
      (freshRight : (Expr.lam a' t).fvb ≤ d)
      (openLeft : inst s [.fvar d a] 0 s')
      (openRight : inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe s' t' strict)
      -- added: use full typing for each unequal body pair to apply con-leche’s inner rule.
      (leftType rightType : Expr) (typeLeft : s' ≠ t' → fullInfer s' leftType) (typeRight : s' ≠ t' → fullInfer t' rightType)
      -- added: the open bodies must inhabit definitionally equal types.
      (bodyTypes : s' ≠ t' → leftType ≠ rightType → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe leftType rightType strict)
      (output : DefEqOutput (.lam a s) (.lam a' t) strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.lam a s) (.lam a' t) mode
  -- rule.rs Rule::equality("pi"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_pi (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a a' strict)
      (freshLeft : (Expr.pi a s).fvb ≤ d)
      (freshRight : (Expr.pi a' t).fvb ≤ d)
      (openLeft : inst s [.fvar d a] 0 s')
      (openRight : inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe s' t' strict)
      (output : DefEqOutput (.pi a s) (.pi a' t) strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.pi a s) (.pi a' t) mode
  -- rule.rs Rule::equality("sort"), Rule::need, Rule::defeq_conclusion
  | defeq_sort (u v n : Level) (strict mode : Bool)
      (leftNorm : lnorm u n) (rightNorm : lnorm v n)
      (output : DefEqOutput (.sort u) (.sort v) strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.sort u) (.sort v) mode
  -- rule.rs Rule::equality("const"), Rule::premise, Rule::defeq_conclusion
  | defeq_const (c : Nat) (us vs : List Level) (strict mode : Bool)
      (whenUnfolded : env.isDefOrThm c = true → us = vs)
      (levels : levelEqArray us vs)
      (output : DefEqOutput (.const c us) (.const c vs) strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.const c us) (.const c vs) mode
  -- rule.rs Rule::equality("eta"), Rule::delta_free, Rule::fresh, Rule::inst
  | defeq_eta (a s f head : Expr) (args : List Expr) (a' b ty s' : Expr)
      (d : Nat) (strict mode : Bool)
      (decompose : spine f head args) (headGuard : deltaFreeHead env head)
      (nonLambda : f.isLam = false)
      (typeOf : infer f ty) (toPi : ty = .pi a' b ∨ red ty (.pi a' b))
      (domains : a ≠ a' → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d) (freshRight : f.fvb ≤ d)
      (openLeft : inst s [.fvar d a] 0 s')
      (bodies : s' ≠ .app f (.fvar d a) → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe s' (.app f (.fvar d a)) strict)
      -- added: eta excludes lambda and let spine heads (output closure excludes a bound head).
      (neutral : etaHead head = true)
      -- added: eta checks the full type of the opened lambda body.
      (bodyType expected : Expr) (typeBody : fullInfer s' bodyType)
      -- added: instantiate the inferred pi codomain at the same variable.
      (openExpected : inst b [.fvar d a] 0 expected)
      -- added: the actual body type must agree with the instantiated codomain.
      (bodyTypes : bodyType ≠ expected → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe bodyType expected strict)
      (normalRight : normal f 2)
      (output : DefEqOutput (.lam a s) f strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe (.lam a s) f mode
  -- rule.rs Rule::equality("irrel"), Rule::optional, Rule::defeq_optional
  | defeq_irrel (a b p s q : Expr) (l : Level) (strict mode : Bool)
      (lambdaGuard : ¬(a.isLam = true ∧ b.isLam = true))
      (piGuard : ¬(a.isPi = true ∧ b.isPi = true))
      (typeOfLeft : infer a p) (typeOfType : infer p s)
      (toSort : s = .sort l ∨ red s (.sort l))
      (propLevel : l.isZero = true)
      (typeOfRight : infer b q)
      (types : p ≠ q → DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe p q strict)
      -- added: proof irrelevance needs independent evidence that the right type is a proposition.
      (rightSort : Expr) (rightLevel : Level) (inferRightSort : p ≠ q → infer q rightSort)
      -- added: expose the sort of the right type, allowing a reflexive reduction.
      (toRightSort : p ≠ q → rightSort = .sort rightLevel ∨ red rightSort (.sort rightLevel))
      -- added: the right sort must have level zero.
      (rightProp : p ≠ q → rightLevel.isZero = true)
      (normalLeft : normal a 1) (normalRight : normal b 1)
      (output : DefEqOutput a b strict mode) :
      DefEq env red infer fullInfer lnorm levelEqArray inst spine shape normal natSafe a b mode

end VLean.Inclusion
