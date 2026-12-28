import Proof.K.Nested.Typing.Bundle
import Proof.K.Nested.Substitution.Expressions

/-! The terms of the judgments and the terms of the certificate.

A judgment reads its terms at the names of the common level representation.
The certificate states its checks on `encode ps e`, with `ps` the names of
one declaration. A recursor type or rule is stored in the representation, so
both readings agree. A former or constructor type enters shifted past the
motive parameter (`T* = NpLInst(T, shLv)`), and its reading is the encoding
of the stored type. -/

set_option autoImplicit false
namespace VLean.K.Nested.Typing
open Core Core.Families Core.Families.Nested Core.Families.Nested.PublicCheck
open CoreSoundness (Names term level declarationNames)
open Substitution (substLevel substExpr positionalLookup)

private theorem level_rename {n m : Names} {f : Nat → Option Level} {bound : Nat}
    (same : ∀ i < bound, level n ((f i).getD (.param i)) = .param (m.levelParam i)) {u : Level}
    (small : lpb u ≤ bound) : level n (substLevel f u) = level m u := by
  induction u with
  | param i => exact same i (by simpa [lpb] using small)
  | _ => simp_all [substLevel, level, lpb, Nat.max_le]

private theorem levels_rename {n m : Names} {f : Nat → Option Level} {bound : Nat}
    (same : ∀ i < bound, level n ((f i).getD (.param i)) = .param (m.levelParam i)) {us : List Level}
    (small : us.foldr (fun u b => max (lpb u) b) 0 ≤ bound) :
    (us.map (substLevel f)).map (level n) = us.map (level m) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨head, tail⟩ := Nat.max_le.mp small
    simp only [List.map_cons, level_rename same head, ih tail]

/-- A substitution of universe parameters is a change of names on the
parameters below the bound of the term. -/
theorem term_rename {n m : Names} {f : Nat → Option Level} {bound : Nat}
    (constant : n.constant = m.constant)
    (same : ∀ i < bound, level n ((f i).getD (.param i)) = .param (m.levelParam i)) {e : Expr}
    (small : exprLpb e ≤ bound) : term n id (substExpr f e) = term m id e := by
  induction e with
  | const c us =>
    simp only [substExpr, term, constant, levels_rename same (by simpa [exprLpb] using small)]
  | sort u => simp only [substExpr, term, level_rename same small]
  | _ => simp_all [substExpr, term, exprLpb, Nat.max_le]

private theorem substExpr_none (e : Expr) : substExpr (fun _ => none) e = e := by
  have plain (u : Level) : substLevel (fun _ => none) u = u := by
    induction u <;> simp_all [substLevel]
  have plains (us : List Level) : us.map (substLevel fun _ => none) = us := by
    simp [show substLevel (fun _ => none) = id from funext plain]
  induction e <;> simp_all [substExpr]

/-- A term stored in the certificate's level representation, such as a
recursor type or rule, reads as its encoding at the recursor's names. -/
theorem term_recursorFormals (b : Block) {e : Expr}
    (small : exprLpb e ≤ b.numUniverses + b.large.toNat) :
    term (levelNames b.large) id e = encode (recursorFormals b) e := by
  conv_lhs => rw [← substExpr_none e]
  refine term_rename (n := levelNames b.large) (m := declarationNames indexNames (recursorFormals b)) rfl (fun i inside => ?_) small
  cases large : b.large
  · have small : i < b.numUniverses := by simpa [large] using inside
    simp [level, levelNames, declarationNames, recursorFormals, large, formals, indexNames, small]
  · cases i with
    | zero => simp [level, levelNames, declarationNames, recursorFormals, large]
    | succ i =>
      have small : i < b.numUniverses := by simpa [large] using inside
      simp [level, levelNames, declarationNames, recursorFormals, large, formals, indexNames, small]

/-- The shifted type of a former or constructor reads as the encoding of the
stored type at the block's names. `us` is the array `[param L, …]`. -/
theorem term_shifted {large : Bool} {n : Nat} {us : List Level} {e : Expr}
    (shift : us = (List.range n).map fun i => .param (i + large.toNat)) (small : exprLpb e ≤ n) :
    term (levelNames large) id (substExpr (positionalLookup us) e) = encode (formals n) e := by
  refine term_rename (n := levelNames large) (m := declarationNames indexNames (formals n)) rfl (fun i inside => ?_) small
  subst shift
  cases large <;>
    simp [positionalLookup, level, levelNames, declarationNames, formals, indexNames, inside]

end VLean.K.Nested.Typing
