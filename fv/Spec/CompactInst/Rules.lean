/-
Proposed compact rules for the Inst bus of Rule::expr_substitution in
crates/vlean-circuit/src/rule.rs. As in Spec.Rules.Substitution, identifiers
denote validated store entries and cutoffs denote ranged naturals. The
constructor checks on both parent expressions bind all child identifiers.
Every recursive premise uses the same substitution array. Only leaves
open it to check closedness. A skipped child occupies the same identifier
in both parents and its expression record supplies the loose variable bound.
The unchanged Inst relation remains the interface to the admission model.
-/
import Spec.Rules.Substitution

set_option autoImplicit false

namespace VLean.Core

inductive CompactInst : Expr → List Expr → Nat → Expr → Prop where
  -- inst-skip
  | inst_skip (e : Expr) (s : List Expr) (k : Nat) (scope : arrayLbr s = 0) (bound : e.lbr ≤ k)
      : CompactInst e s k e
  -- inst-var
  | inst_var (i : Nat) (x : Expr) (s : List Expr) (k : Nat) (scope : arrayLbr s = 0) (cutoff : k ≤ i)
      (inside : i - k < s.length) (entry : Get s (i - k) x) : CompactInst (.bvar i) s k x
  -- inst-proj
  | inst_proj (c i : Nat) (x out : Expr) (s : List Expr) (k : Nat)
      (target : CompactInst x s k out) : CompactInst (.proj c i x) s k (.proj c i out)
  -- inst-app
  | inst_app (a b a' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : CompactInst a s k a') (bChild : CompactInst b s k b')
      : CompactInst (.app a b) s k (.app a' b')
  -- inst-lam
  | inst_lam (a b a' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : CompactInst a s k a') (bChild : CompactInst b s (k + 1) b')
      : CompactInst (.lam a b) s k (.lam a' b')
  -- inst-pi
  | inst_pi (a b a' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : CompactInst a s k a') (bChild : CompactInst b s (k + 1) b')
      : CompactInst (.pi a b) s k (.pi a' b')
  -- inst-let
  | inst_let (a v b a' v' b' : Expr) (s : List Expr) (k : Nat)
      (aChild : CompactInst a s k a') (vChild : CompactInst v s k v')
      (bChild : CompactInst b s (k + 1) b')
      : CompactInst (.letE a v b) s k (.letE a' v' b')
  -- inst-app-skip-fn
  | inst_app_skip_fn (a b b' : Expr) (s : List Expr) (k : Nat)
      (bound : a.lbr ≤ k) (bChild : CompactInst b s k b')
      : CompactInst (.app a b) s k (.app a b')
  -- inst-app-skip-arg
  | inst_app_skip_arg (a b a' : Expr) (s : List Expr) (k : Nat)
      (aChild : CompactInst a s k a') (bound : b.lbr ≤ k)
      : CompactInst (.app a b) s k (.app a' b)
  -- inst-lam-skip-domain
  | inst_lam_skip_domain (a b b' : Expr) (s : List Expr) (k : Nat)
      (bound : a.lbr ≤ k) (bChild : CompactInst b s (k + 1) b')
      : CompactInst (.lam a b) s k (.lam a b')
  -- inst-pi-skip-domain
  | inst_pi_skip_domain (a b b' : Expr) (s : List Expr) (k : Nat)
      (bound : a.lbr ≤ k) (bChild : CompactInst b s (k + 1) b')
      : CompactInst (.pi a b) s k (.pi a b')

end VLean.Core
