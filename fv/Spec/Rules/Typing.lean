/-
Mutual Check (full typing), Infer (infer-only typing) and DefEq, with StringExpansion.
Rust: rule.rs Rule::typing, Rule::equality, Rule::defeq_optional and Rule::conclusion;
rule/guard.rs Rule::reduction_sides, Rule::congruence_sides, Rule::delta_open and
Rule::not_eager; rule/string.rs Rule::string_rule and Rule::string_defeq;
literal.rs literal_hash and crates/vlean-hash/src/{lib.rs,reserved.rs} for literal bounds and pins.
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated rows, ranged arithmetic and available declaration facts. Finite
derivations erase rank bounds. Optional comparisons use decoded terms. In red and
red-ev, present records the tail lookup even when distinct identifiers decode alike.
Mode false accepts either row strictness. The red-ev guard exposes its Infer premises.
Reduction defines Red and Stuck separately. ProjectionRows contains check-proj and
infer-proj; StructureRows contains defeq-struct and defeq-unit. Batch imports of
Check, Infer and DefEq are outside this transcription.
Soundness covers these rows only through the strengthened CoreSoundness.Rules copy.
Restriction maps its derivations back to the transcribed judgments here.
-/

import Spec.Rules.Strings
import Spec.Rules.LevelOrder

set_option autoImplicit false

namespace VLean.Core

mutual

inductive Check (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::typing(true, "string"), literal.rs literal_hash, Rule::conclusion
  | check_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (output : closedPair (.strLit s) (.const c [])) : Check env (.strLit s) (.const c [])
  -- rule.rs Rule::typing(true, "nat"), literal.rs literal_hash, Rule::conclusion
  | check_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (output : closedPair (.natLit n) (.const c [])) : Check env (.natLit n) (.const c [])
  -- rule.rs Rule::typing(true, "fvar"), Rule::conclusion
  | check_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) : Check env (.fvar d a) a
  -- rule.rs Rule::typing(true, "sort"), Rule::conclusion
  | check_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      : Check env (.sort u) (.sort (.succ u))
  -- rule.rs Rule::typing(true, "const"), Rule::conclusion
  | check_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) : Check env (.const c us) out
  -- rule.rs Rule::typing(true, "app"), Rule::conclusion
  | check_app (f x ft a b a' out : Expr) (function : Check env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (argument : Check env x a')
      (domain : a' ≠ a → DefEq env a' a true) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) : Check env (.app f x) out
  -- rule.rs Rule::typing(true, "app-open"), Rule::conclusion
  | check_app_open (f x ft a b a' out : Expr) (function : Check env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (argument : Check env x a')
      (domain : a' ≠ a → DefEq env a' a false) (guard : notEager env x)
      (instantiate : Inst b [x] 0 out) (output : closedPair (.app f x) out) : Check env (.app f x) out
  -- rule.rs Rule::typing(true, "lam"), Rule::conclusion
  | check_lam (a b opened bodyType resultBody s : Expr) (d : Nat) (u : Level)
      (fresh : (Expr.lam a b).fvb ≤ d) (openBody : Inst b [.fvar d a] 0 opened)
      (domain : Check env a s) (toSort : s = .sort u ∨ Red env s (.sort u))
      (body : Check env opened bodyType) (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody)
      (bound : resultBody.fvb ≤ d) (output : closedPair (.lam a b) (.pi a resultBody))
      : Check env (.lam a b) (.pi a resultBody)
  -- rule.rs Rule::typing(true, "pi"), Rule::conclusion
  | check_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Check env a s)
      (domainSort : s = .sort u ∨ Red env s (.sort u)) (body : Check env opened t)
      (bodySort : t = .sort v ∨ Red env t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) : Check env (.pi a b) (.sort uv)
  -- rule.rs Rule::typing(true, "let"), Rule::conclusion
  | check_let (a v b opened t s vt : Expr) (u : Level) (openBody : Inst b [v] 0 opened)
      (domain : Check env a s) (toSort : s = .sort u ∨ Red env s (.sort u)) (value : Check env v vt)
      (sameType : vt ≠ a → DefEq env vt a false) (body : Check env opened t)
      (output : closedPair (.letE a v b) t) : Check env (.letE a v b) t

inductive Infer (env : Environment) : Expr → Expr → Prop where
  -- rule.rs Rule::typing(false, "string"), literal.rs literal_hash, Rule::conclusion
  | infer_string (s : String) (c provider : Nat) (t : Expr)
      (address : env.stringAddress c = some .stringType) (decl : env.constType c 0 t provider)
      (output : closedPair (.strLit s) (.const c [])) : Infer env (.strLit s) (.const c [])
  -- rule.rs Rule::typing(false, "nat"), literal.rs literal_hash, Rule::conclusion
  | infer_nat (n c provider : Nat) (t : Expr) (valid : natBounded n)
      (address : env.natAddress c = true) (decl : env.constType c 0 t provider)
      (output : closedPair (.natLit n) (.const c [])) : Infer env (.natLit n) (.const c [])
  -- rule.rs Rule::typing(false, "fvar"), Rule::conclusion
  | infer_fvar (d : Nat) (a : Expr) (output : closedPair (.fvar d a) a) : Infer env (.fvar d a) a
  -- rule.rs Rule::typing(false, "sort"), Rule::conclusion
  | infer_sort (u : Level) (output : closedPair (.sort u) (.sort (.succ u)))
      : Infer env (.sort u) (.sort (.succ u))
  -- rule.rs Rule::typing(false, "const"), Rule::conclusion
  | infer_const (c n provider : Nat) (us : List Level) (t out : Expr) (arity : us.length = n)
      (available : env.constType c n t provider) (instantiate : LInstS t us out)
      (output : closedPair (.const c us) out) : Infer env (.const c us) out
  -- rule.rs Rule::typing(false, "app"), Rule::conclusion
  | infer_app (f x ft a b out : Expr) (function : Infer env f ft)
      (toPi : ft = .pi a b ∨ Red env ft (.pi a b)) (instantiate : Inst b [x] 0 out)
      (output : closedPair (.app f x) out) : Infer env (.app f x) out
  -- rule.rs Rule::typing(false, "lam"), Rule::conclusion
  | infer_lam (a b opened bodyType resultBody : Expr) (d : Nat) (fresh : (Expr.lam a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (body : Infer env opened bodyType)
      (abstractBody : Abs bodyType [.fvar d a] d 0 resultBody) (bound : resultBody.fvb ≤ d)
      (output : closedPair (.lam a b) (.pi a resultBody)) : Infer env (.lam a b) (.pi a resultBody)
  -- rule.rs Rule::typing(false, "pi"), Rule::conclusion
  | infer_pi (a b opened s t : Expr) (d : Nat) (u v uv : Level) (fresh : (Expr.pi a b).fvb ≤ d)
      (openBody : Inst b [.fvar d a] 0 opened) (domain : Infer env a s)
      (domainSort : s = .sort u ∨ Red env s (.sort u)) (body : Infer env opened t)
      (bodySort : t = .sort v ∨ Red env t (.sort v)) (combine : LIMaxS u v uv)
      (output : closedPair (.pi a b) (.sort uv)) : Infer env (.pi a b) (.sort uv)
  -- rule.rs Rule::typing(false, "let"), Rule::conclusion
  | infer_let (a v b opened t : Expr) (openBody : Inst b [v] 0 opened) (body : Infer env opened t)
      (output : closedPair (.letE a v b) t) : Infer env (.letE a v b) t
  -- rule.rs Rule::typing(false, "check"), Rule::conclusion
  | infer_check (e t : Expr) (checked : Check env e t) (output : closedPair e t) : Infer env e t

inductive DefEq (env : Environment) : Expr → Expr → Bool → Prop where
  -- rule/guard.rs Rule::delta_open, primitive_value and other_side.
  | defeq_delta_nat (c p : Nat) (v t a b full safeB : Expr) (args : List Expr) (strict mode : Bool)
      (primitive : 0 < env.natOpClass c) (binary : env.natOpClass c ≤ 14)
      (value : env.constValue c v p) (decl : env.constType c 0 t p) (inst : LInstS v [] v)
      (spine : args.foldl Expr.app (.const c []) = a) (arity : args.length ≤ 2)
      (rest : args.foldl Expr.app v ≠ b → DefEq env (args.foldl Expr.app v) b strict)
      (reduce : b = full ∨ Red env b full)
      (openPair : args.length = 2 → ¬(a.fvb = 0 ∧ full.fvb = 0))
      (lazy : args.length = 2 → strict = false)
      (safety : safePremise (NatSafe env) full safeB (primitiveClass env.observations full ≠ 0 ∧
        ((a.fvb = 0 ∧ full.fvb = 0) ∨ strict = true)))
      (guard : primitiveClass env.observations full = 0 → Normal env full 2)
      (output : DefEqOutput a b strict mode) : DefEq env a b mode

  -- rule.rs Rule::equality("proj"), defeq_optional, defeq_conclusion
  | defeq_proj (c i : Nat) (x y : Expr) (strict mode : Bool)
      (targets : x ≠ y → DefEq env x y strict)
      (normalLeft : Normal env (.proj c i x) 1) (normalRight : Normal env (.proj c i y) 1)
      (output : DefEqOutput (.proj c i x) (.proj c i y) strict mode) :
      DefEq env (.proj c i x) (.proj c i y) mode
  -- rule/string.rs Rule::string_defeq: the right head is String.ofList at no levels.
  | defeq_string (s : String) (c provider : Nat) (arg expanded normalized : Expr) (strict mode : Bool)
      (expansion : StringExpansion env s expanded) (head : stringConstant env c .ofList 0 provider)
      (step : expanded = normalized ∨ Red env expanded normalized)
      (tail : normalized ≠ .app (.const c []) arg → DefEq env normalized (.app (.const c []) arg) strict)
      (output : DefEqOutput (.strLit s) (.app (.const c []) arg) strict mode) :
      DefEq env (.strLit s) (.app (.const c []) arg) mode
  -- rule.rs Rule::equality("symm"), Rule::premise, Rule::defeq_conclusion
  | defeq_symm (a b : Expr) (strict mode : Bool)
      (reverse : DefEq env b a strict)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("red"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_red (a a' b : Expr) (strict mode present : Bool)
      (step : Red env a a')
      (tail : present = true → DefEq env a' b strict)
      (atEnd : present = false → a' = b)
      (terminal : present = false → Shape env b)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("red-ev"); rule/guard.rs Rule::reduction_sides
  | defeq_red_ev (a a' b full safe p s sortL : Expr) (l : Level) (strict mode proof present : Bool)
      (step : Red env a a')
      (tail : present = true → DefEq env a' b strict)
      (atEnd : present = false → a' = b)
      (terminalProof : proof = true → present = false)
      (unusedFull : ¬(present = false ∧ proof = false) → full = b)
      (toFull : b = full ∨ Red env b full)
      (safety : safePremise (NatSafe env) full safe
        (present = false ∧ proof = false ∧ primitiveClass env.observations full ≠ 0 ∧
          ¬(primitiveClass env.observations full = 15 ∧ positiveLiteral a) ∧
          (strict = true ∨ full.fvb = 0)))
      (fullNormal : present = false ∧ proof = false ∧ primitiveClass env.observations full = 0 →
        Normal env full 2)
      (proofNormal : proof = true → Normal env b 1)
      (proofType : proof = true → Infer env b p)
      (typeSort : proof = true → Infer env p s)
      (unusedSort : proof = false → s = sortL)
      (toSort : s = sortL ∨ Red env s sortL)
      (sortNode : proof = true → sortL = .sort l)
      (propLevel : proof = true → l = .zero)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode
  -- rule.rs Rule::equality("app"), Rule::defeq_optional, Rule::defeq_conclusion
  | defeq_app (f x g y : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env f g strict)
      (arguments : x ≠ y → DefEq env x y strict)
      (leftShape : Shape env (.app f x)) (rightShape : Shape env (.app g y))
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("app-ev"); rule/guard.rs Rule::congruence_sides
  | defeq_app_ev (f x g y aSafe bSafe : Expr) (strict mode : Bool)
      (functions : f ≠ g → DefEq env f g strict)
      (arguments : x ≠ y → DefEq env x y strict)
      (sides : congruenceSides env.observations (NatSafe env) (Normal env) (.app f x) (.app g y) aSafe bSafe strict)
      (output : DefEqOutput (.app f x) (.app g y) strict mode) :
      DefEq env (.app f x) (.app g y) mode
  -- rule.rs Rule::equality("lam"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_lam (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d)
      (freshRight : (Expr.lam a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env s' t' strict)
      (output : DefEqOutput (.lam a s) (.lam a' t) strict mode) :
      DefEq env (.lam a s) (.lam a' t) mode
  -- rule.rs Rule::equality("pi"), Rule::fresh, Rule::singleton, Rule::inst
  | defeq_pi (a a' s t s' t' : Expr) (d : Nat) (strict mode : Bool)
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.pi a s).fvb ≤ d)
      (freshRight : (Expr.pi a' t).fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (openRight : Inst t [.fvar d a] 0 t')
      (bodies : s' ≠ t' → DefEq env s' t' strict)
      (output : DefEqOutput (.pi a s) (.pi a' t) strict mode) :
      DefEq env (.pi a s) (.pi a' t) mode
  -- rule.rs Rule::equality("sort"), Rule::need, Rule::defeq_conclusion
  | defeq_sort (u v n : Level) (strict mode : Bool)
      (leftNorm : LNorm u n) (rightNorm : LNorm v n)
      (output : DefEqOutput (.sort u) (.sort v) strict mode) :
      DefEq env (.sort u) (.sort v) mode
  -- rule.rs Rule::equality("const"), Rule::premise, Rule::defeq_conclusion
  | defeq_const (c : Nat) (us vs : List Level) (strict mode : Bool)
      (whenUnfolded : env.observations.isDefOrThm c = true → us = vs)
      (levels : LevelEqArray us vs)
      (output : DefEqOutput (.const c us) (.const c vs) strict mode) :
      DefEq env (.const c us) (.const c vs) mode
  -- rule.rs Rule::equality("eta"), Rule::delta_free, Rule::fresh, Rule::inst
  | defeq_eta (a s f head : Expr) (args : List Expr) (a' b ty s' : Expr)
      (d : Nat) (strict mode : Bool)
      (decompose : Spine f head args) (headGuard : deltaFreeHead env.observations head)
      (nonLambda : f.isLam = false)
      (typeOf : Infer env f ty) (toPi : ty = .pi a' b ∨ Red env ty (.pi a' b))
      (domains : a ≠ a' → DefEq env a a' strict)
      (freshLeft : (Expr.lam a s).fvb ≤ d) (freshRight : f.fvb ≤ d)
      (openLeft : Inst s [.fvar d a] 0 s')
      (bodies : s' ≠ .app f (.fvar d a) → DefEq env s' (.app f (.fvar d a)) strict)
      (normalRight : Normal env f 2)
      (output : DefEqOutput (.lam a s) f strict mode) :
      DefEq env (.lam a s) f mode
  -- rule.rs Rule::equality("irrel"), Rule::optional, Rule::defeq_optional
  | defeq_irrel (a b p s q : Expr) (l : Level) (strict mode : Bool)
      (lambdaGuard : ¬(a.isLam = true ∧ b.isLam = true))
      (piGuard : ¬(a.isPi = true ∧ b.isPi = true))
      (typeOfLeft : Infer env a p) (typeOfType : Infer env p s)
      (toSort : s = .sort l ∨ Red env s (.sort l))
      (propLevel : l.isZero = true)
      (typeOfRight : Infer env b q)
      (types : p ≠ q → DefEq env p q strict)
      (normalLeft : Normal env a 1) (normalRight : Normal env b 1)
      (output : DefEqOutput a b strict mode) :
      DefEq env a b mode

inductive StringExpansion (env : Environment) : String → Expr → Prop where
  -- rule/string.rs Rule::string_rule("expand"), string_constant, Rule::conclusion
  | string_expand (s : String) (list type : Expr) (c provider : Nat)
      (characters : StringList env s 0 list) (head : stringConstant env c .ofList 0 provider)
      (literal : Check env (.strLit s) type) : StringExpansion env s (.app (.const c []) list)

end

end VLean.Core
