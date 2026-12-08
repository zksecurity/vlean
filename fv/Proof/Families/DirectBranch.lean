import Proof.Families.DirectMinorRead
import Proof.Families.DirectRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- At the fitting prefix, a direct minor returns the motive on the
constructor applied to its (at most one) field. In the unary case the raw
and shifted field agree by positional universe instantiation. -/
theorem DirectField.branch {ann Γ b m c l field}
    (h : DirectField ann Γ b m c l field)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (xs fs : List V) (j : Nat)
    (hasMinor : j < xs.length)
    (fits : FitsS (teleS M φ c.numFields (c.toConstant.translate n (familyFormals b.numUniverses)).type) fs)
    (minor : xs.getD (j+1) empty ∈ˢ eval M φ ConLeche.σ₀
      (pushList (xs.take (j+1)) ConLeche.ρ₀)
      (term (declarationNames n b.recFormals) id
        (directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j field))) :
    appList (xs.getD (j+1) empty) fs ∈ˢ app (xs.getD 0 empty)
      (appList (M (n.constant c.index) ((familyFormals b.numUniverses).map φ)) fs) := by
  let ns := declarationNames n b.recFormals
  have motive := readPushedMotive xs ConLeche.ρ₀ j hasMinor
  have levels : (universes b.numUniverses b.large.toNat).map (level ns) =
      (familyFormals b.numUniverses).map .param := selectedFormals b n
  cases h with
  | nullary count shape =>
    have len := fits.length_eq
    rw [count] at len
    obtain rfl := List.length_eq_zero_iff.mp len
    change xs.getD (j+1) empty ∈ˢ app (pushList (xs.take (j+1)) ConLeche.ρ₀ j)
      (M (n.constant c.index) (((universes b.numUniverses b.large.toNat).map (level ns)).map
        (ConLeche.Level.eval φ))) at minor
    rw [levels,motive] at minor
    simpa [List.map_map,Function.comp_def,ConLeche.Level.eval,appList] using minor
  | field domain shifted count shape cd independent formed bare pos shift =>
    let X := term (declarationNames n (familyFormals b.numUniverses)) id domain
    have translate : term ns id shifted = X := translatedShift b n id shift
    have loose : X.looseBVarsBounded 0 = true := by
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      rw [boundedTerm,cd.2.1]; exact Nat.le_refl _
    have ty : (c.toConstant.translate n (familyFormals b.numUniverses)).type =
        .forallE X (term (declarationNames n (familyFormals b.numUniverses)) id
          (.const m.former.index (universes b.numUniverses 0))) := by
      change term _ id c.type = _
      rw [shape]; rfl
    rw [count,ty] at fits
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp fits.length_eq
    have member := (FitsS_cons.mp fits).1
    rw [directMinor,term,translate,eval_forallE] at minor
    have evalDomain : eval M φ ConLeche.σ₀ (pushList (xs.take (j+1)) ConLeche.ρ₀) X =
        evalS M φ X := eval_closed loose _ _
    rw [evalDomain] at minor
    have result := app_mem_piV minor member
    change app (xs.getD (j+1) empty) x ∈ˢ
      app (pushList (xs.take (j+1)) ConLeche.ρ₀ j)
        (app (M (n.constant c.index) (((universes b.numUniverses b.large.toNat).map (level ns)).map
          (ConLeche.Level.eval φ))) x) at result
    rw [levels,motive] at result
    simpa [List.map_map,Function.comp_def,ConLeche.Level.eval,appList] using result

end VLean.Core.Families
