/-
Level normalization, list and domination witnesses, level-array equality, comparison and signs.
Rust: rule/order.rs Rule::level_leaf, Rule::level_domination, Rule::level_normal,
Rule::level_list and Rule::level_geq; rule.rs Rule::ranked and Rule::structural.
Inspected at commit 1c75dc83a7f77f1c51035f0cab3f3c6b8bbd29e4.
Assume validated level and array rows and ranged arithmetic. Lists run from prefix
to last. The geq rows have zero in both offset operands. Rank bounds on LevelEqArray
and Leq are erased for finite derivations.
All local rows of these judgments are present. The relation excludes Leq facts
imported from a previous batch by judgment.rs, which may have nonzero offsets. Such
imports exist only in judgment mode (judgment.rs:133); the import gap in
TermAdmission/Challenge.lean states when the admission theorem covers them.
Soundness includes normalization, equality and comparison at every assignment,
and the semantic interpretation of Zero and Pos.
-/

import Spec.Rules.LevelConstruction

set_option autoImplicit false

namespace VLean.Core

def nonMax (u : Level) : Prop := ∀ a b : Level, u ≠ .max a b

def nonIMax (u : Level) : Prop := ∀ a b : Level, u ≠ .imax a b

inductive LFlat : Level → Level → Prop where
  -- rule/order.rs Rule::level_leaf("leaf")
  | lflat_leaf (t : Level) (leaf : nonMax t) : LFlat t t
  -- rule/order.rs Rule::level_leaf("l")
  | lflat_l (a b t : Level) (child : LFlat a t) : LFlat (.max a b) t
  -- rule/order.rs Rule::level_leaf("r")
  | lflat_r (a b t : Level) (child : LFlat b t) : LFlat (.max a b) t

inductive LDomN : Level → List Level → Prop where
  -- rule/order.rs Rule::level_domination(true, "max")
  | ldomn_max (a b : Level) (args : List Level) (left : LDomN a args) (right : LDomN b args)
      : LDomN (.max a b) args
  -- rule/order.rs Rule::level_domination(true, "leaf")
  | ldomn_leaf (a x ba bx : Level) (args : List Level) (i ka kx : Nat) (leaf : nonMax a)
      (entry : LGet args i x) (left : LOffset a ba ka) (right : LOffset x bx kx) (offset : ka ≤ kx)
      (base : ba = .zero ∨ bx = ba) : LDomN a args

mutual

inductive LNorm : Level → Level → Prop where
  -- rule/order.rs Rule::level_normal("atom")
  | lnorm_atom (l r : Level) (k : Nat) (offset : LOffset l r k) (atom : r = .zero ∨ ∃ i
      : Nat, r = .param i) : LNorm l l
  -- rule/order.rs Rule::level_normal("imax")
  | lnorm_imax (l a b a' b' m base n : Level) (k km : Nat) (offset : LOffset l (.imax a b) k)
      (left : LNorm a a') (right : LNorm b b') (combine : LIMaxS a' b' m) (inner : LOffset m base km)
      (outer : LOffset n base (km + k)) : LNorm l n
  -- rule/order.rs Rule::level_normal("max")
  | lnorm_max (l a b n first : Level) (k maxoff : Nat) (args : List Level)
      (offset : LOffset l (.max a b) k) (sorted : LNList (.max a b) k args n first maxoff)
      (dom : LDom (.max a b) args) : LNorm l n

inductive LArg : Level → Level → Prop where
  -- rule/order.rs Rule::level_normal("arg")
  | lnorm_arg (a b t nt x : Level) (leaf : LFlat (.max a b) t) (norm : LNorm t nt)
      (entry : LFlat nt x) : LArg (.max a b) x

inductive LNList : Level → Nat → List Level → Level → Level → Nat → Prop where
  -- rule/order.rs Rule::level_list("one")
  | lnlist_one (r x base out : Level) (k kx : Nat) (arg : LArg r x) (offset : LOffset x base kx)
      (shift : LOffset out base (kx + k)) : LNList r k [x] out x kx
  -- rule/order.rs Rule::level_list("snoc")
  | lnlist_snoc (r x base o y byBase xs out : Level) (k kx ky m maxoff : Nat) (p : List Level)
      (arg : LArg r x) (offset : LOffset x base kx) (snoc : p ≠ []) (tail : LNList r k p o y m)
      (prev : LOffset y byBase ky) (ordered : LLt base byBase) (shift : LOffset xs base (kx + k))
      (combine : LMaxS xs o out) (largest : max kx m = maxoff) (numeral : base = .zero → m < kx)
      : LNList r k (p ++ [x]) out x maxoff

inductive LDom : Level → List Level → Prop where
  -- rule/order.rs Rule::level_domination(false, "max")
  | ldom_max (a b : Level) (args : List Level) (left : LDom a args) (right : LDom b args)
      : LDom (.max a b) args
  -- rule/order.rs Rule::level_domination(false, "leaf")
  | ldom_leaf (t nt : Level) (args : List Level) (leaf : nonMax t) (norm : LNorm t nt)
      (dom : LDomN nt args) : LDom t args

end

inductive LevelEqArray : List Level → List Level → Prop where
  -- rule.rs Rule::ranked("lvleqa-nil")
  | lvleqa_nil : LevelEqArray [] []
  -- rule.rs Rule::ranked("lvleqa-snoc")
  | lvleqa_snoc (p q : List Level) (u v n : Level) (tail : LevelEqArray p q)
      (entry : u = v ∨ (LNorm u n ∧ LNorm v n)) : LevelEqArray (p ++ [u]) (q ++ [v])

inductive Zero : Level → Prop where
  -- rule.rs Rule::structural("lz-zero")
  | lz_zero : Zero .zero
  -- rule.rs Rule::structural("lz-max")
  | lz_max (a b : Level) (left : Zero a) (right : Zero b) : Zero (.max a b)
  -- rule.rs Rule::structural("lz-imax")
  | lz_imax (a b : Level) (right : Zero b) : Zero (.imax a b)

inductive Pos : Level → Prop where
  -- rule.rs Rule::structural("lp-succ")
  | lp_succ (a : Level) : Pos (.succ a)
  -- rule.rs Rule::structural("lp-max-l")
  | lp_max_l (a b : Level) (left : Pos a) : Pos (.max a b)
  -- rule.rs Rule::structural("lp-max-r")
  | lp_max_r (a b : Level) (right : Pos b) : Pos (.max a b)
  -- rule.rs Rule::structural("lp-imax")
  | lp_imax (a b : Level) (right : Pos b) : Pos (.imax a b)

inductive Leq : Level → Level → Prop where
  -- rule/order.rs Rule::level_geq("eq")
  | geq_eq (u v n : Level) (big : LNorm v n) (small : LNorm u n) : Leq u v
  -- rule/order.rs Rule::level_geq("zero")
  | geq_zero (u v : Level) (small : LNorm u .zero) : Leq u v
  -- rule/order.rs Rule::level_geq("max-r")
  | geq_max_r (u v n a b : Level) (big : LNorm v n) (small : LNorm u (.max a b)) (left : Leq a n)
      (right : Leq b n) : Leq u v
  -- rule/order.rs Rule::level_geq("imax-r")
  | geq_imax_r (u v n a b : Level) (big : LNorm v n) (small : LNorm u (.imax a b)) (left : Leq a n)
      (right : Leq b n) : Leq u v
  -- rule/order.rs Rule::level_geq("max-l")
  | geq_max_l (u v n a b c : Level) (big : LNorm v (.max a b)) (small : LNorm u n) (guard : nonMax n)
      (choice : c = a ∨ c = b) (child : Leq n c) : Leq u v
  -- rule/order.rs Rule::level_geq("imax-l")
  | geq_imax_l (u v n a b : Level) (big : LNorm v (.imax a b)) (small : LNorm u n) (guard : nonMax n)
      (guardI : nonIMax n) (child : Leq n b) : Leq u v
  -- rule/order.rs Rule::level_geq("offset")
  | geq_offset (u v n₁ n₂ b₁ b₂ : Level) (k₁ k₂ : Nat) (big : LNorm v n₁) (small : LNorm u n₂)
      (guard : nonMax n₂) (rightI : nonIMax n₂) (leftI : nonIMax n₁) (left : LOffset n₁ b₁ k₁)
      (right : LOffset n₂ b₂ k₂) (base : b₂ = .zero ∨ b₁ = b₂) (offset : k₂ ≤ k₁) : Leq u v
  -- rule/order.rs Rule::level_geq("succ")
  | geq_succ (u v n₁ n₂ b₁ b₂ : Level) (k : Nat) (big : LNorm v n₁) (small : LNorm u n₂)
      (guard : nonMax n₂) (rightI : nonIMax n₂) (leftI : nonIMax n₁) (left : LOffset n₁ b₁ k)
      (right : LOffset n₂ b₂ k) (pos : 0 < k) (bases : Leq b₂ b₁) : Leq u v

end VLean.Core
