import Proof.Families.DirectLambda
import ConLeche.Semantics.EvalLift

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]
variable (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (σ : Nat → V)

private theorem foldedRead (ds : List Expr) (t : Expr) (xs : List V) (ρ : Nat → V)
    (formed : WellDenoted M φ σ ρ (term n id (ds.foldr Expr.pi t)))
    (fit : FitsS (evalTele M φ σ ds.length ρ (term n id (ds.foldr Expr.pi t))) xs)
    {j : Nat} {a : Expr} (hit : ds[j]? = some a) :
    let ρ' := pushList (xs.take j) ρ
    WellDenotedTy M φ σ ρ' (term n id a) ∧ xs.getD j empty ∈ˢ eval M φ σ ρ' (term n id a) := by
  induction ds generalizing xs ρ j with
  | nil => simp at hit
  | cons d ds ih =>
    cases xs with
    | nil => have := fit.length_eq; simp at this
    | cons x xs =>
      obtain ⟨domain,isType,body,_⟩ :=
        (WD_forallE M φ σ ρ (term n id d) (term n id (ds.foldr Expr.pi t))).mp formed
      obtain ⟨value,tail⟩ := FitsS_cons.mp fit
      cases j with
      | zero =>
        obtain rfl : d = a := Option.some.inj hit
        exact ⟨⟨domain,isType⟩,value⟩
      | succ j =>
        exact ih xs (ConLeche.push x ρ) (body x value) tail hit

/-- At the fitting prefix values, the minor at ordinal j has the type read
from the declared Pi. The motive is at position zero of that prefix. -/
theorem directMinorRead {b : Block} {m : Member} {minors : List Expr} {j : Nat} {a : Expr}
    (shape : m.recursor.type = .pi (directMotive b m) (minors.foldr Expr.pi (directResult b m)))
    (xs : List V) (ρ : Nat → V)
    (formed : WellDenoted M φ σ ρ (term n id m.recursor.type))
    (fit : FitsS (evalTele M φ σ (minors.length+1) ρ (term n id m.recursor.type)) xs)
    (hit : minors[j]? = some a) :
    let ρ' := pushList (xs.take (j+1)) ρ
    WellDenotedTy M φ σ ρ' (term n id a) ∧ xs.getD (j+1) empty ∈ˢ eval M φ σ ρ' (term n id a) := by
  rw [shape] at formed fit
  cases xs with
  | nil => have := fit.length_eq; simp at this
  | cons mot xs =>
    obtain ⟨motive,tail⟩ := FitsS_cons.mp fit
    have body := (WD_forallE M φ σ ρ (term n id (directMotive b m))
      (term n id (minors.foldr Expr.pi (directResult b m)))).mp formed
    exact foldedRead n M φ σ minors (directResult b m) xs _ (body.2.2.1 mot motive) tail hit

theorem readPushedOrdinal (xs : List V) (ρ : Nat → V) (j : Nat) (lt : j < xs.length) :
    pushList xs ρ (xs.length-1-j) = xs.getD j empty := by
  have bound : xs.length-1-j < xs.length := by omega
  rw [pushList_lt xs ρ _ bound]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_reverse,bound]
  rw [show xs.length - 1 - (xs.length - 1 - j) = j by omega]

theorem readPushedMotive (xs : List V) (ρ : Nat → V) (j : Nat) (lt : j < xs.length) :
    pushList (xs.take (j+1)) ρ j = xs.getD 0 empty := by
  have cnt : (xs.take (j+1)).length = j + 1 := List.length_take_of_le (by omega)
  have read := readPushedOrdinal (xs.take (j+1)) ρ 0 (by omega)
  simpa [cnt,List.getD_eq_getElem?_getD,List.getElem?_take,
    List.getElem?_eq_getElem (show 0 < xs.length by omega)] using read

end VLean.Core.Families
