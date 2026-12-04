import Proof.AdmissionSoundness.MinorFrame

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness VLean.AdmissionRules

-- Abs's hit uses the entire annotated variable. Reopening its result
-- therefore recovers even the annotations needed to apply core soundness.
private theorem reopenAbs (n : Names) (index : Nat → Nat) {e b : Expr} {xs : List Expr} {d k : Nat}
    (row : Abs e xs d k b) (x : Expr) (one : xs = [x]) (bound : e.lbr ≤ k) :
    (term n index b).instantiate1 (term n index x) k = term n index e := by
  induction row with
  | abs_skip =>
    apply ConLeche.Expr.instantiate1_eq_self
    rwa [ConLeche.Expr.looseBVarsBounded_iff,boundedTerm]
  | abs_hit level j a _ _ k _ entry =>
    have hit := lookupExpr entry
    rw [one] at hit
    have size := (List.getElem?_eq_some_iff.mp hit).1
    change j < 1 at size
    obtain rfl : j = 0 := by omega
    obtain rfl : x = .fvar level a := Option.some.inj hit
    simp [term,ConLeche.Expr.instantiate1]
  | abs_keep => rfl
  | abs_proj _ _ _ _ _ _ _ _ _ ih =>
    exact congrArg _ (ih one bound)
  | abs_app _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Expr.lbr,Nat.max_le] at bound
    simp only [term,ConLeche.Expr.instantiate1,ih1 one bound.1,ih2 one bound.2]
  | abs_pi _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Expr.lbr,Nat.max_le] at bound
    simp only [term,ConLeche.Expr.instantiate1,ih1 one bound.1,ih2 one (by omega)]
  | abs_lam _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [Expr.lbr,Nat.max_le] at bound
    simp only [term,ConLeche.Expr.instantiate1,ih1 one bound.1,ih2 one (by omega)]
  | abs_let _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.lbr,Nat.max_le] at bound
    simp only [term,ConLeche.Expr.instantiate1,ih1 one (by omega),ih2 one (by omega),ih3 one (by omega)]

-- Keep the remainder and the domains from the very same walk. This lets
-- the semantic telescope use the circuit's binder keys, including gaps.
inductive OpensAs : List ConLeche.Expr → ConLeche.Expr → ConLeche.Expr → Prop
  | nil (e) : OpensAs [] e e
  | cons {xs B z a d} (tail : OpensAs xs (B.instantiate1 (.fvar d a)) z) :
      OpensAs (.fvar d a :: xs) (.forallE a B) z

private theorem OpensAs.append {xs ys a b t} (h : OpensAs xs a b) (g : OpensAs ys b t) :
    OpensAs (xs ++ ys) a t := by
  induction h with
  | nil => exact g
  | cons _ ih => exact .cons (ih g)

theorem reopenBinders {abs} (decode : ∀ a xs d k b, abs a xs d k b → Abs a xs d k b)
    {e out : Expr} {xs : List Expr} (close : ClosePi abs e xs out) (n : Names) (index : Nat → Nat) :
    OpensAs (xs.map (term n index)) (term n index out) (term n index e) := by
  induction close with
  | close_pi_nil => exact .nil _
  | close_pi_snoc e A b out d p _ read _ closed _ ih =>
    rw [List.map_append]
    apply ih.append
    apply OpensAs.cons
    rw [show (term n index b).instantiate1 (.fvar (index d) (term n index A)) =
      term n index e from reopenAbs n index (decode _ _ _ _ _ read) _ rfl (Nat.le_of_eq closed)]
    exact .nil _

end VLean.AdmissionSoundness
