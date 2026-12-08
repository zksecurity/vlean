import Proof.Families.DirectMinorRead
import Proof.CoreSoundness.Recursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

variable {V : Type _} [ConLeche.SetTheory V]

/-- At the arguments of a direct equation, the reverse de Bruijn list of
the recursive call reads the entire prefix followed by the field. -/
theorem directPushedArguments (xs : List V) (ρ : Nat → V) :
    (List.range xs.length).reverse.map (pushList xs ρ) = xs := by
  apply List.ext_getElem (by simp)
  intro j left right
  simp only [List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  have read := readPushedOrdinal xs ρ j right
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem right,Option.getD_some] at read
  exact read

theorem directRecursiveApplication (n : Names) (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) (σ ρ : Nat → V) (head : Expr) (xs : List V) :
    eval M φ σ (pushList xs ρ) (term n id
      (apps head ((List.range xs.length).reverse.map Expr.bvar))) =
      appList (eval M φ σ (pushList xs ρ) (term n id head)) xs := by
  unfold apps
  rw [RecursorProof.translateApps,eval_mkAppN_appList]
  simp only [List.map_map,Function.comp_def,term,eval_bvar]
  rw [directPushedArguments]

end VLean.Core.Families
