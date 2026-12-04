import Spec.Rules.Families
import Proof.CoreSoundness.Substitution
import ConLeche.Semantics.EvalClose

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

def closePiAt (names : Names) (index : Nat → Nat) (xs : List Expr) (body : ConLeche.Expr) :
    ConLeche.Expr := xs.foldr (fun x rest => match x with
    | .fvar d a => .forallE (term names index a) (rest.abstract1 (index d) 0)
    | _ => rest) body

theorem closePiEq {abs} {e out : Expr} {xs : List Expr}
    (decode : ∀ a s d k b, abs a s d k b → Abs a s d k b)
    (row : ClosePi abs e xs out) (names : Names) (index : Nat → Nat) (inj : Function.Injective index) :
    term names index out = closePiAt names index xs (term names index e) := by
  induction row with
  | close_pi_nil => rfl
  | close_pi_snoc e ty body out d p bound ab _ _ _ ih =>
    rw [ih]
    simp only [closePiAt,List.foldr_append,List.foldr_cons,List.foldr_nil,term]
    rw [abstractMapped names (decode _ _ _ _ _ ab) index bound (fun _ lt eq => (Nat.ne_of_lt lt) (inj eq))]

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

open ConLeche.Sem ConLeche.SetTheory

-- At a valuation assigning each binder a member of its annotation, opening
-- the stored Pi type gives both the type and the free-variable discipline
-- required by judgments on each later domain.
theorem OpensAs.typedBinders {V : Type _} [ConLeche.SetTheory V]
    {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat} {σ : Nat → V}
    {xs a b} (h : OpensAs xs a b) (typed : WellDenoted M φ σ ConLeche.ρ₀ a)
    (placed : FvarsOk M φ σ a)
    (values : ∀ d A, ConLeche.Expr.fvar d A ∈ xs → σ d ∈ˢ eval M φ σ ConLeche.ρ₀ A) :
    ∀ d A, ConLeche.Expr.fvar d A ∈ xs →
      WellDenotedTy M φ σ ConLeche.ρ₀ A ∧ FvarsOk M φ σ A := by
  induction h with
  | nil => simp
  | @cons xs B z A d tail ih =>
    have val := values d A List.mem_cons_self
    have ann : FvarsOk M φ σ A :=
      fun l hl => placed l (by rw [ConLeche.Expr.fvarLeaves]; exact List.mem_append_left _ hl)
    have var : FvarsOk M φ σ (.fvar d A) := by
      intro l hl
      rw [ConLeche.Expr.fvarLeaves] at hl
      rcases List.mem_cons.mp hl with rfl | old
      · exact ⟨val,typed.1,typed.2.1⟩
      · exact ann l old
    have opened : FvarsOk M φ σ (B.instantiate1 (.fvar d A)) := by
      intro l hl
      rcases ConLeche.Expr.fvarLeaves_instantiate1 B 0 hl with old | fresh
      · exact placed l (by rw [ConLeche.Expr.fvarLeaves]; exact List.mem_append_right _ old)
      · exact var l fresh
    have wd := (WD_inst0 (M := M) (φ := φ) (σ := σ) (v := .fvar d A) rfl B trivial).mpr
      (typed.2.2.1 _ val)
    intro k C hit
    rcases List.mem_cons.mp hit with eq | later
    · cases eq
      exact ⟨⟨typed.1,typed.2.1⟩,ann⟩
    · exact ih wd opened (fun k C h => values k C (List.mem_cons_of_mem _ h)) k C later

end VLean.AdmissionSoundness
