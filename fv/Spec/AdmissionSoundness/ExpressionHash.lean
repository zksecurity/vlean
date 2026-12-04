/-
hash_air.rs::expression_hash at c192d6dd reads Address for CONST and PROJ.
Represent an eight-word address as a radix-p integer in a term's constant
positions. All other syntax, including positional universe parameters, is
retained. A digest separates the finite set of observed payloads and
reference templates under comparison in the batch.
-/
import Spec.Rules.AdmissionTrace

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.AdmissionRules

def addressNumber (d : Digest) : Nat :=
  d.toList.foldr (fun x n => x.val + 2013265921 * n) 0

def mapSlots (f : Nat → Nat) : Expr → Expr
  | .const c us => .const (f c) us
  | .fvar k a => .fvar k (mapSlots f a)
  | .app a b => .app (mapSlots f a) (mapSlots f b)
  | .pi a b => .pi (mapSlots f a) (mapSlots f b)
  | .lam a b => .lam (mapSlots f a) (mapSlots f b)
  | .letE t v b => .letE (mapSlots f t) (mapSlots f v) (mapSlots f b)
  | .proj c i a => .proj (f c) i (mapSlots f a)
  | e => e

def addressed (s : Store) := mapSlots (fun c => addressNumber (s.slot (Fin.ofNat _ c)).address)

-- The interpretation concerns only preimages actually opened on the ExprHash
-- bus or specified by a fixed fixture. The reads field interprets the addressed
-- syntax of an ExprHash opening. The separates field assumes collision resistance
-- for the preimages in those comparisons.
structure ExprHashInterpretation (s : Store) (j : Inputs s) (fixtures : List (Expr × Digest))
    (hash : Expr → Digest) : Prop where
  reads : ∀ i d, j.available (.exprHash i d) → hash (addressed s (s.term i)) = d
  fixture : ∀ pair ∈ fixtures, hash pair.1 = pair.2
  separates : ∀ x y, (x ∈ fixtures.map Prod.fst ∨ ∃ i d, j.available (.exprHash i d) ∧ x = addressed s (s.term i)) →
    (y ∈ fixtures.map Prod.fst ∨ ∃ i d, j.available (.exprHash i d) ∧ y = addressed s (s.term i)) →
    hash x = hash y → x = y

end VLean.AdmissionSoundness
