import Proof.Families.DirectBranch
import ConLeche.Semantics.EvalLift

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- The direct equation body selects its own minor. A unary field is
checked against that minor's domain, not the domain of some other minor
or an independently chosen equation prefix. -/
theorem DirectField.ruleBody {ann Γ b m c l field}
    (h : DirectField ann Γ b m c l field)
    (n : Names) (M : ConLeche.Name → List Nat → V) (φ : ConLeche.Name → Nat) (xs : List V) {j : Nat}
    (ordinal : j < m.ctors.length) (len : xs.length = m.ctors.length + 1)
    (minor : let ρ := pushList (xs.take (j+1)) ConLeche.ρ₀
      let t := term (declarationNames n b.recFormals) id
        (directMinor (.const c.index (universes b.numUniverses b.large.toNat)) j field)
      WellDenotedTy M φ ConLeche.σ₀ ρ t ∧ xs.getD (j+1) empty ∈ˢ eval M φ ConLeche.σ₀ ρ t) :
    let ρ := pushList xs ConLeche.ρ₀
    let body := term (declarationNames n b.recFormals) id (directMinorBody m.ctors.length j field)
    WellDenoted M φ ConLeche.σ₀ ρ body ∧
    ∀ fs, FitsS (teleS M φ c.numFields (c.toConstant.translate n (familyFormals b.numUniverses)).type) fs →
      appList (eval M φ ConLeche.σ₀ ρ body) fs = appList (xs.getD (j+1) empty) fs ∧
      SpineOk (eval M φ ConLeche.σ₀ ρ body) fs := by
  let ns := declarationNames n b.recFormals
  let ρ := pushList xs ConLeche.ρ₀
  let ρm := pushList (xs.take (j+1)) ConLeche.ρ₀
  have v : ρ (m.ctors.length-1-j) = xs.getD (j+1) empty := by
    have read := readPushedOrdinal xs ConLeche.ρ₀ (j+1) (by omega)
    rw [len,show m.ctors.length + 1 - 1 - (j+1) = m.ctors.length-1-j by omega] at read
    exact read
  cases h with
  | nullary count shape =>
    refine ⟨by simp [directMinorBody,term],?_⟩
    intro fs fit
    have length := fit.length_eq
    rw [count] at length
    obtain rfl := List.length_eq_zero_iff.mp length
    exact ⟨v,trivial⟩
  | field domain shifted count shape cd independent sort bare pos shift =>
    let X := term ns id shifted
    let A := term (declarationNames n (familyFormals b.numUniverses)) id domain
    have translate : X = A := translatedShift b n id shift
    have loose : X.looseBVarsBounded 0 = true := by
      rw [translate]
      apply ConLeche.Expr.looseBVarsBounded_iff.mpr
      rw [boundedTerm,cd.2.1]; exact Nat.le_refl _
    have lookup (x : V) : ConLeche.push x ρ (m.ctors.length-j) = xs.getD (j+1) empty := by
      rw [show m.ctors.length-j = (m.ctors.length-1-j)+1 by omega]
      exact v
    have atMinor := (WD_forallE M φ ConLeche.σ₀ ρm X _).mp minor.1.1
    have inMinor := minor.2
    change xs.getD (j+1) empty ∈ˢ piV (eval M φ ConLeche.σ₀ ρm X) _ at inMinor
    have domainEq := eval_closed (M := M) (φ := φ) (σ := ConLeche.σ₀) loose ρm ρ
    have dom := (WD_closed (M := M) (φ := φ) (σ := ConLeche.σ₀) loose ρm ρ).mp atMinor.1
    have ty : IsTy (eval M φ ConLeche.σ₀ ρ X) := domainEq ▸ atMinor.2.1
    have applied (x : V) (mem : x ∈ˢ eval M φ ConLeche.σ₀ ρ X) :
        AppliesTo (xs.getD (j+1) empty) x :=
      appliesTo_of_mem_piV inMinor atMinor.2.1 (domainEq.symm ▸ mem)
    constructor
    · change WellDenoted M φ ConLeche.σ₀ ρ (.lam X (.app (.bvar (m.ctors.length-j)) (.bvar 0)))
      rw [WD_lam]
      refine ⟨dom,ty,fun x mem => ?_⟩
      simp only [WD_app,WD_bvar,true_and]
      change AppliesTo (ConLeche.push x ρ (m.ctors.length-j)) x
      rw [lookup]
      exact applied x mem
    · intro fs fit
      have ctorTy : (c.toConstant.translate n (familyFormals b.numUniverses)).type =
          .forallE A (term (declarationNames n (familyFormals b.numUniverses)) id
            (.const m.former.index (universes b.numUniverses 0))) := by
        change term _ id c.type = _
        rw [shape]; rfl
      rw [count,ctorTy] at fit
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp fit.length_eq
      have mem : x ∈ˢ eval M φ ConLeche.σ₀ ρ X := by
        rw [eval_closed loose ρ ConLeche.ρ₀,translate]
        exact (FitsS_cons.mp fit).1
      change app (lamV (eval M φ ConLeche.σ₀ ρ X)
        (fun a => app (ConLeche.push a ρ (m.ctors.length-j)) a)) x =
        app (xs.getD (j+1) empty) x ∧ _
      rw [app_lamV mem,lookup]
      exact ⟨rfl,⟨appliesTo_lamV ty mem,trivial⟩⟩

end VLean.Core.Families
