/-
Expression instantiation, abstraction and its scope check, universe substitution and spines.
Rust: rule.rs Rule::expr_substitution, Rule::structural and abstraction_scope_air.
Inst inspected at commit f434b2a86527e195fa5f58df1559de46b05e6ebb.
Other rules inspected at commit 1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4.
Assume validated rows and prefix-ordered arrays. Distinct identifiers may decode
alike. The inst-skip and inst-var leaves check that the substitution is closed.
The latter returns the selected entry unchanged at every cutoff.
Projection rows retain the slot and field index.
The rows are unranked. All local rows of these judgments are present, including
projection traversal. Level and array substitution are in LevelConstruction.
Soundness covers Inst, Abs, AbstractionScope, LInstS, Spine and plain universe substitution (LInst).
-/

import Spec.Rules.LevelConstruction

set_option autoImplicit false

namespace VLean.Core

-- store.rs expression_air, composite and array_air: maximum universe-parameter bound.
def exprLpb : Expr → Nat
  | .bvar _ | .natLit _ | .strLit _ => 0
  | .fvar _ t | .proj _ _ t => exprLpb t
  | .sort u => lpb u
  | .const _ us => us.foldr (fun u b => max (lpb u) b) 0
  | .app a b | .lam a b | .pi a b => max (exprLpb a) (exprLpb b)
  | .letE t v b => max (exprLpb t) (max (exprLpb v) (exprLpb b))

-- store.rs array_air: expression array lbr.
def arrayLbr (xs : List Expr) : Nat := xs.foldr (fun e b => max e.lbr b) 0

inductive AbstractionScope : List Expr → Nat → Prop where
  -- rule.rs abstraction_scope_air (nil)
  | nil (d : Nat) : AbstractionScope [] d
  -- rule.rs abstraction_scope_air (snoc)
  | snoc (p : List Expr) (d : Nat) (a : Expr) (tail : AbstractionScope p (d + 1))
      : AbstractionScope (p ++ [.fvar d a]) d

-- Each recursive row passes s unchanged to a strict child. Only the two leaves
-- open s to check closedness. A shortcut uses the same child identifier in
-- both parent openings and checks that child's loose bound at the parent
-- cutoff. A binder body still recurses at the successor cutoff.
inductive Inst : Expr → List Expr → Nat → Expr → Prop where
  -- rule.rs Rule::expr_substitution("inst", "skip")
  | inst_skip (e : Expr) (s : List Expr) (k : Nat) (scope : arrayLbr s = 0) (bound : e.lbr ≤ k)
      : Inst e s k e
  -- rule.rs Rule::expr_substitution("inst", "var")
  | inst_var (i : Nat) (x : Expr) (s : List Expr) (k : Nat) (scope : arrayLbr s = 0) (cutoff : k ≤ i)
      (inside : i - k < s.length) (entry : Get s (i - k) x) : Inst (.bvar i) s k x
  -- rule.rs Rule::expr_substitution("inst", "proj")
  | inst_proj (c i : Nat) (x out : Expr) (s : List Expr) (k : Nat)
      (target : Inst x s k out) : Inst (.proj c i x) s k (.proj c i out)
  -- rule.rs Rule::expr_substitution("inst", "app")
  | inst_app (a b a' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : Inst a s k a') (bChild : Inst b s k b') : Inst (Expr.app a b) s k (.app a' b')
  -- rule.rs Rule::expr_substitution("inst", "lam")
  | inst_lam (a b a' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : Inst a s k a') (bChild : Inst b s (k + 1) b') : Inst (Expr.lam a b) s k (.lam a' b')
  -- rule.rs Rule::expr_substitution("inst", "pi")
  | inst_pi (a b a' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : Inst a s k a') (bChild : Inst b s (k + 1) b') : Inst (Expr.pi a b) s k (.pi a' b')
  -- rule.rs Rule::expr_substitution("inst", "let")
  | inst_let (a v b a' v' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : Inst a s k a') (vChild : Inst v s k v') (bChild : Inst b s (k + 1) b')
      : Inst (Expr.letE a v b) s k (.letE a' v' b')
  -- rule.rs Rule::expr_substitution("inst", "app-skip-fn")
  | inst_app_skip_fn (a b b' : Expr) (s : List Expr) (k : Nat)
      (bound : a.lbr ≤ k) (bChild : Inst b s k b')
      : Inst (.app a b) s k (.app a b')
  -- rule.rs Rule::expr_substitution("inst", "app-skip-arg")
  | inst_app_skip_arg (a b a' : Expr) (s : List Expr) (k : Nat)
      (aChild : Inst a s k a') (bound : b.lbr ≤ k)
      : Inst (.app a b) s k (.app a' b)
  -- rule.rs Rule::expr_substitution("inst", "lam-skip-domain")
  | inst_lam_skip_domain (a b b' : Expr) (s : List Expr) (k : Nat)
      (bound : a.lbr ≤ k) (bChild : Inst b s (k + 1) b')
      : Inst (.lam a b) s k (.lam a b')
  -- rule.rs Rule::expr_substitution("inst", "pi-skip-domain")
  | inst_pi_skip_domain (a b b' : Expr) (s : List Expr) (k : Nat)
      (bound : a.lbr ≤ k) (bChild : Inst b s (k + 1) b')
      : Inst (.pi a b) s k (.pi a b')

inductive Abs : Expr → List Expr → Nat → Nat → Expr → Prop where
  -- rule.rs Rule::expr_substitution("abs", "skip")
  | abs_skip (e : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (bound : e.fvb ≤ d) : Abs e s d k e
  -- rule.rs Rule::expr_substitution("abs", "hit")
  | abs_hit (level j : Nat) (a : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (entry : Get s j (.fvar level a)) : Abs (.fvar level a) s d k (.bvar (k + j))
  -- rule.rs Rule::expr_substitution("abs", "keep")
  | abs_keep (level : Nat) (a : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      : Abs (.fvar level a) s d k (.fvar level a)
  -- rule.rs Rule::expr_substitution("abs", "proj")
  | abs_proj (c i : Nat) (x out : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (target : Abs x s d k out) : Abs (.proj c i x) s d k (.proj c i out)
  -- rule.rs Rule::expr_substitution("abs", "app")
  | abs_app (a b a' b' : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (aChild : Abs a s d k a') (bChild : Abs b s d k b') : Abs (Expr.app a b) s d k (.app a' b')
  -- rule.rs Rule::expr_substitution("abs", "lam")
  | abs_lam (a b a' b' : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (aChild : Abs a s d k a') (bChild : Abs b s d (k + 1) b') : Abs (Expr.lam a b) s d k (.lam a' b')
  -- rule.rs Rule::expr_substitution("abs", "pi")
  | abs_pi (a b a' b' : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (aChild : Abs a s d k a') (bChild : Abs b s d (k + 1) b') : Abs (Expr.pi a b) s d k (.pi a' b')
  -- rule.rs Rule::expr_substitution("abs", "let")
  | abs_let (a v b a' v' b' : Expr) (s : List Expr) (d k : Nat) (scope : AbstractionScope s d)
      (aChild : Abs a s d k a') (vChild : Abs v s d k v') (bChild : Abs b s d (k + 1) b')
      : Abs (Expr.letE a v b) s d k (.letE a' v' b')

inductive LInst : Expr → List Level → Expr → Prop where
  -- rule.rs Rule::expr_substitution("linst", "skip")
  | linst_skip (e : Expr) (us : List Level) (scope : e.fvb = 0) (params : exprLpb e = 0)
      : LInst e us e
  -- rule.rs Rule::expr_substitution("linst", "sort")
  | linst_sort (u v : Level) (us : List Level) (scope : (Expr.sort u).fvb = 0)
      (subst : LInstL u us v) : LInst (.sort u) us (.sort v)
  -- rule.rs Rule::expr_substitution("linst", "const")
  | linst_const (c : Nat) (vs ws : List Level) (us : List Level) (scope : (Expr.const c vs).fvb = 0)
      (subst : LInstA vs us ws) : LInst (.const c vs) us (.const c ws)
  -- rule.rs Rule::expr_substitution("linst", "proj")
  | linst_proj (c i : Nat) (x out : Expr) (us : List Level) (scope : (Expr.proj c i x).fvb = 0)
      (target : LInst x us out) : LInst (.proj c i x) us (.proj c i out)
  -- rule.rs Rule::expr_substitution("linst", "app")
  | linst_app (a b a' b' : Expr) (us : List Level) (scope : (Expr.app a b).fvb = 0)
      (aChild : LInst a us a') (bChild : LInst b us b') : LInst (Expr.app a b) us (.app a' b')
  -- rule.rs Rule::expr_substitution("linst", "lam")
  | linst_lam (a b a' b' : Expr) (us : List Level) (scope : (Expr.lam a b).fvb = 0)
      (aChild : LInst a us a') (bChild : LInst b us b') : LInst (Expr.lam a b) us (.lam a' b')
  -- rule.rs Rule::expr_substitution("linst", "pi")
  | linst_pi (a b a' b' : Expr) (us : List Level) (scope : (Expr.pi a b).fvb = 0)
      (aChild : LInst a us a') (bChild : LInst b us b') : LInst (Expr.pi a b) us (.pi a' b')
  -- rule.rs Rule::expr_substitution("linst", "let")
  | linst_let (a v b a' v' b' : Expr) (us : List Level) (scope : (Expr.letE a v b).fvb = 0)
      (aChild : LInst a us a') (vChild : LInst v us v') (bChild : LInst b us b')
      : LInst (Expr.letE a v b) us (.letE a' v' b')

inductive LInstS : Expr → List Level → Expr → Prop where
  -- rule.rs Rule::expr_substitution("linsts", "skip")
  | linsts_skip (e : Expr) (us : List Level) (scope : e.fvb = 0) (params : exprLpb e = 0)
      : LInstS e us e
  -- rule.rs Rule::expr_substitution("linsts", "sort")
  | linsts_sort (u v : Level) (us : List Level) (scope : (Expr.sort u).fvb = 0)
      (subst : LInstLS u us v) : LInstS (.sort u) us (.sort v)
  -- rule.rs Rule::expr_substitution("linsts", "const")
  | linsts_const (c : Nat) (vs ws : List Level) (us : List Level) (scope : (Expr.const c vs).fvb = 0)
      (subst : LInstAS vs us ws) : LInstS (.const c vs) us (.const c ws)
  -- rule.rs Rule::expr_substitution("linsts", "proj")
  | linsts_proj (c i : Nat) (x out : Expr) (us : List Level) (scope : (Expr.proj c i x).fvb = 0)
      (target : LInstS x us out) : LInstS (.proj c i x) us (.proj c i out)
  -- rule.rs Rule::expr_substitution("linsts", "app")
  | linsts_app (a b a' b' : Expr) (us : List Level) (scope : (Expr.app a b).fvb = 0)
      (aChild : LInstS a us a') (bChild : LInstS b us b') : LInstS (Expr.app a b) us (.app a' b')
  -- rule.rs Rule::expr_substitution("linsts", "lam")
  | linsts_lam (a b a' b' : Expr) (us : List Level) (scope : (Expr.lam a b).fvb = 0)
      (aChild : LInstS a us a') (bChild : LInstS b us b') : LInstS (Expr.lam a b) us (.lam a' b')
  -- rule.rs Rule::expr_substitution("linsts", "pi")
  | linsts_pi (a b a' b' : Expr) (us : List Level) (scope : (Expr.pi a b).fvb = 0)
      (aChild : LInstS a us a') (bChild : LInstS b us b') : LInstS (Expr.pi a b) us (.pi a' b')
  -- rule.rs Rule::expr_substitution("linsts", "let")
  | linsts_let (a v b a' v' b' : Expr) (us : List Level) (scope : (Expr.letE a v b).fvb = 0)
      (aChild : LInstS a us a') (vChild : LInstS v us v') (bChild : LInstS b us b')
      : LInstS (Expr.letE a v b) us (.letE a' v' b')

inductive Spine : Expr → Expr → List Expr → Prop where
  -- rule.rs Rule::structural("spine-head")
  | spine_head (e : Expr) (head : ∀ f a : Expr, e ≠ .app f a) : Spine e e []
  -- rule.rs Rule::structural("spine-app")
  | spine_app (f a h : Expr) (args : List Expr) (function : Spine f h args)
      : Spine (.app f a) h (args ++ [a])

end VLean.Core
