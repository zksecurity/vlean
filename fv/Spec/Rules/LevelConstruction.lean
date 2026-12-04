/-
Array lookup, consecutive universe parameters, offsets, strict order, simplifying
max/imax and plain and simplifying universe substitution on levels and arrays.
Rust: rule.rs Rule::structural; rule/order.rs Rule::level_order; rule/simplify.rs
Rule::level_simplification, Rule::simplifying_max and Rule::simplifying_imax;
air.rs max_by (selects the left operand on ties).
Inspected at commit 389aed5b5bdb9a10866cd2b34c4df5e8040c3b5c.
Assume validated rows and ranged arithmetic. Lists are in prefix-to-last order;
lookups recurse over array prefixes or level children. These rows are unranked.
All rows of the listed judgments are present. Expression substitution is in Substitution.
Soundness covers Get, LGet, LOffset, LLt, LMaxS, LIMaxS, LInstLS and LInstAS.
LInstL and LInstA have an auxiliary substitution theorem. LevelParams has no correctness theorem.
-/

import Spec.Rules.Term

set_option autoImplicit false

namespace VLean.Core

-- store.rs level_air: lpb and positive.
def lpb : Level → Nat
  | .zero => 0
  | .param i => i + 1
  | .succ u => lpb u
  | .max u v | .imax u v => max (lpb u) (lpb v)

def positive : Level → Bool
  | .zero | .param _ => false
  | .succ _ => true
  | .max u v => positive u || positive v
  | .imax _ v => positive v

inductive LGet : List Level → Nat → Level → Prop where
  -- rule.rs Rule::structural (lget-last)
  | lget_last (p : List Level) (x : Level) (i : Nat) (len : (p ++ [x]).length = i + 1)
      : LGet (p ++ [x]) i x
  -- rule.rs Rule::structural (lget-prev)
  | lget_prev (p : List Level) (x tail : Level) (i : Nat) (before : i + 1 < (p ++ [tail]).length)
      (entry : LGet p i x) : LGet (p ++ [tail]) i x

inductive Get : List Expr → Nat → Expr → Prop where
  -- rule.rs Rule::structural (get-last)
  | get_last (p : List Expr) (x : Expr) (i : Nat) (len : (p ++ [x]).length = i + 1)
      : Get (p ++ [x]) i x
  -- rule.rs Rule::structural (get-prev)
  | get_prev (p : List Expr) (x tail : Expr) (i : Nat) (before : i + 1 < (p ++ [tail]).length)
      (entry : Get p i x) : Get (p ++ [tail]) i x

inductive LOffset : Level → Level → Nat → Prop where
  -- rule/simplify.rs Rule::level_simplification (loffset-base)
  | loffset_base (a : Level) (base : ∀ u : Level, a ≠ .succ u) : LOffset a a 0
  -- rule/simplify.rs Rule::level_simplification (loffset-succ)
  | loffset_succ (a b : Level) (k : Nat) (child : LOffset a b k) : LOffset (.succ a) b (k + 1)

inductive LevelParams : List Level → Nat → Prop where
  -- rule.rs Rule::structural (lparams-nil)
  | lparams_nil (start : Nat) : LevelParams [] start
  -- rule.rs Rule::structural (lparams-snoc), Rule::array
  | lparams_snoc (p : List Level) (u : Level) (start : Nat)
      (entry : u = .param (start + (p ++ [u]).length - 1))
      (tail : LevelParams p start) : LevelParams (p ++ [u]) start

-- The common MAX or IMAX tag in Rule::level_order.
def joinLevel (imax : Bool) (x y : Level) : Level :=
  if imax then .imax x y else .max x y

inductive LLt : Level → Level → Prop where
  -- rule/order.rs Rule::level_order (llt-offset)
  | llt_offset (a b : Level) (ka kb : Nat) (x : Level) (left : LOffset a x ka)
      (right : LOffset b x kb) (order : ka < kb) : LLt a b
  -- rule/order.rs Rule::level_order (llt-zero)
  | llt_zero (a b : Level) (ka kb : Nat) (y : Level) (left : LOffset a .zero ka)
      (right : LOffset b y kb) (order : y ≠ .zero) : LLt a b
  -- rule/order.rs Rule::level_order (llt-max)
  | llt_max (a b : Level) (ka kb : Nat) (p q y : Level) (left : LOffset a (.max p q) ka)
      (right : LOffset b y kb) (order : (∃ i : Nat, y = .param i) ∨ (∃ u v : Level, y = .imax u v))
      : LLt a b
  -- rule/order.rs Rule::level_order (llt-imax)
  | llt_imax (a b : Level) (ka kb : Nat) (p q : Level) (i : Nat) (left : LOffset a (.imax p q) ka)
      (right : LOffset b (.param i) kb) : LLt a b
  -- rule/order.rs Rule::level_order (llt-param)
  | llt_param (a b : Level) (ka kb : Nat) (i j : Nat) (left : LOffset a (.param i) ka)
      (right : LOffset b (.param j) kb) (order : i < j) : LLt a b
  -- rule/order.rs Rule::level_order (llt-lhs)
  | llt_lhs (a b : Level) (ka kb : Nat) (kind : Bool) (p q p' q' : Level)
      (left : LOffset a (joinLevel kind p q) ka) (right : LOffset b (joinLevel kind p' q') kb)
      (order : LLt p p') : LLt a b
  -- rule/order.rs Rule::level_order (llt-rhs)
  | llt_rhs (a b : Level) (ka kb : Nat) (kind : Bool) (p q q' : Level)
      (left : LOffset a (joinLevel kind p q) ka) (right : LOffset b (joinLevel kind p q') kb)
      (order : LLt q q') : LLt a b

-- rule/order.rs Rule::distinct: the Boolean witness selects the lookup direction.
def distinctLevels (a b : Level) : Prop := LLt a b ∨ LLt b a

def distinctChildren (outer inner : Level) : Prop :=
  match outer with
  | .max x y => distinctLevels inner x ∧ distinctLevels inner y
  | _ => True

inductive LMaxS : Level → Level → Level → Prop where
  -- rule/simplify.rs Rule::simplifying_max (lmax-same)
  | lmax_same (a : Level) : LMaxS a a a
  -- rule/simplify.rs Rule::simplifying_max (lmax-zero-l)
  | lmax_zero_l (b : Level) : LMaxS .zero b b
  -- rule/simplify.rs Rule::simplifying_max (lmax-zero-r)
  | lmax_zero_r (a : Level) : LMaxS a .zero a
  -- rule/simplify.rs Rule::simplifying_max (lmax-absorb-r)
  | lmax_absorb_r (a x y : Level) (child : a = x ∨ a = y) : LMaxS a (.max x y) (.max x y)
  -- rule/simplify.rs Rule::simplifying_max (lmax-absorb-l)
  | lmax_absorb_l (x y b : Level) (child : b = x ∨ b = y) : LMaxS (.max x y) b (.max x y)
  -- rule/simplify.rs Rule::simplifying_max (lmax-explicit)
  | lmax_explicit (a b : Level) (ka kb : Nat) (left : LOffset a .zero ka)
      (right : LOffset b .zero kb) : LMaxS a b (if kb ≤ ka then a else b)
  -- rule/simplify.rs Rule::simplifying_max (lmax-offset)
  | lmax_offset (a b base : Level) (ka kb : Nat) (left : LOffset a base ka)
      (right : LOffset b base kb) : LMaxS a b (if kb ≤ ka then a else b)
  -- rule/simplify.rs Rule::simplifying_max (lmax-plain)
  | lmax_plain (a b ba bb : Level) (ka kb : Nat) (leftNonzero : a ≠ .zero) (rightNonzero : b ≠ .zero)
      (left : LOffset a ba ka) (right : LOffset b bb kb) (bases : distinctLevels ba bb)
      (rightChildren : distinctChildren b a) (leftChildren : distinctChildren a b)
      : LMaxS a b (.max a b)

inductive LIMaxS : Level → Level → Level → Prop where
  -- rule/simplify.rs Rule::simplifying_imax (limax-same)
  | limax_same (a : Level) : LIMaxS a a a
  -- rule/simplify.rs Rule::simplifying_imax (limax-pos)
  | limax_pos (a b out : Level) (pos : positive b = true) (combine : LMaxS a b out) : LIMaxS a b out
  -- rule/simplify.rs Rule::simplifying_imax (limax-zero-r)
  | limax_zero_r (a : Level) : LIMaxS a .zero .zero
  -- rule/simplify.rs Rule::simplifying_imax (limax-zero-l)
  | limax_zero_l (b : Level) : LIMaxS .zero b b
  -- rule/simplify.rs Rule::simplifying_imax (limax-one-l)
  | limax_one_l (b : Level) (pos : positive b = false) : LIMaxS (.succ .zero) b b
  -- rule/simplify.rs Rule::simplifying_imax (limax-plain)
  | limax_plain (a b : Level) (pos : positive b = false) (right : b ≠ .zero) (left : a ≠ .zero)
      (one : a ≠ .succ .zero) (diff : distinctLevels a b) : LIMaxS a b (.imax a b)

inductive LInstL : Level → List Level → Level → Prop where
  -- rule.rs Rule::level_substitution (linstl-skip)
  | linstl_skip (l : Level) (us : List Level) (closed : lpb l = 0) : LInstL l us l
  -- rule.rs Rule::level_substitution (linstl-param)
  | linstl_param (i : Nat) (us : List Level) (u : Level) (lookup : LGet us i u)
      : LInstL (.param i) us u
  -- rule.rs Rule::level_substitution (linstl-zero)
  | linstl_zero (us : List Level) : LInstL .zero us .zero
  -- rule.rs Rule::level_substitution (linstl-succ)
  | linstl_succ (a a' : Level) (us : List Level) (child : LInstL a us a')
      : LInstL (.succ a) us (.succ a')
  -- rule.rs Rule::level_substitution (linstl-max)
  | linstl_max (a b a' b' : Level) (us : List Level) (left : LInstL a us a') (right : LInstL b us b')
      : LInstL (.max a b) us (.max a' b')
  -- rule.rs Rule::level_substitution (linstl-imax)
  | linstl_imax (a b a' b' : Level) (us : List Level) (left : LInstL a us a')
      (right : LInstL b us b') : LInstL (.imax a b) us (.imax a' b')

inductive LInstA : List Level → List Level → List Level → Prop where
  -- rule.rs Rule::structural (linsta-nil)
  | linsta_nil (us : List Level) : LInstA [] us []
  -- rule.rs Rule::structural (linsta-snoc)
  | linsta_snoc (p q us : List Level) (u v : Level) (prefixFact : LInstA p us q)
      (entry : LInstL u us v) : LInstA (p ++ [u]) us (q ++ [v])

inductive LInstLS : Level → List Level → Level → Prop where
  -- rule/simplify.rs Rule::simplifying_level_instantiation (linstls-skip)
  | linstls_skip (l : Level) (us : List Level) (closed : lpb l = 0) : LInstLS l us l
  -- rule/simplify.rs Rule::simplifying_level_instantiation (linstls-param)
  | linstls_param (i : Nat) (us : List Level) (u : Level) (lookup : LGet us i u)
      : LInstLS (.param i) us u
  -- rule/simplify.rs Rule::simplifying_level_instantiation (linstls-succ)
  | linstls_succ (a a' : Level) (us : List Level) (child : LInstLS a us a')
      : LInstLS (.succ a) us (.succ a')
  -- rule/simplify.rs Rule::simplifying_level_instantiation (linstls-max)
  | linstls_max (a b a' b' out : Level) (us : List Level) (params : 0 < lpb (.max a b))
      (left : LInstLS a us a') (right : LInstLS b us b') (combine : LMaxS a' b' out)
      : LInstLS (.max a b) us out
  -- rule/simplify.rs Rule::simplifying_level_instantiation (linstls-imax)
  | linstls_imax (a b a' b' out : Level) (us : List Level) (params : 0 < lpb (.imax a b))
      (left : LInstLS a us a') (right : LInstLS b us b') (combine : LIMaxS a' b' out)
      : LInstLS (.imax a b) us out

inductive LInstAS : List Level → List Level → List Level → Prop where
  -- rule/simplify.rs Rule::level_simplification (linstas-nil)
  | linstas_nil (us : List Level) : LInstAS [] us []
  -- rule/simplify.rs Rule::level_simplification (linstas-snoc)
  | linstas_snoc (p q us : List Level) (u v : Level) (prefixFact : LInstAS p us q)
      (entry : LInstLS u us v) : LInstAS (p ++ [u]) us (q ++ [v])

end VLean.Core
