import Proof.Families.RecursiveMinorRead
import Proof.Families.RecursiveRuleBeta

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
variable {V : Type _} [ConLeche.SetTheory V]

/-- The actual closed equation computes the selected minor on the
fields followed by its actual recursive calls. Formation comes from
the recursor prefix and minor type, without typing the RHS beforehand. -/
theorem RecursiveMinor.compute {fields prefixVars resultIndices hyps calls : List Expr}
    {motive minor ctorApp : Expr} {minorDepth : Nat} {minorType rhs : Expr}
    (shape : RecursiveMinor fields prefixVars resultIndices hyps calls motive minor ctorApp minorDepth minorType rhs)
    (ns : Names) {M : ConLeche.Name → List Nat → V} {φ : ConLeche.Name → Nat}
    (σ : Nat → V) (order : OrderedBinders prefixVars) (fieldOrder : LocalsAfter fields (arrayFvb prefixVars))
    (inPrefix : .fvar minorDepth minorType ∈ prefixVars)
    {T middle : ConLeche.Expr}
    (preOpen : OpensAs (prefixVars.map (term ns id)) T middle)
    (typed : WellDenoted M φ σ ConLeche.ρ₀ T) (leaves : FvarsOk M φ σ T)
    (values : BinderMembers (M := M) (φ := φ) σ ConLeche.ρ₀ ((prefixVars ++ fields).map (term ns id))) :
    appList (eval M φ σ ConLeche.ρ₀ (term ns id rhs))
      (argumentValues σ prefixVars ++ argumentValues σ fields) =
        appList (σ minorDepth) (argumentValues σ fields ++
          calls.map (fun call => eval M φ σ ConLeche.ρ₀ (term ns id call))) ∧
      SpineOk (eval M φ σ ConLeche.ρ₀ (term ns id rhs))
        (argumentValues σ prefixVars ++ argumentValues σ fields) := by
  have prefixMembers : BinderMembers (M := M) (φ := φ) σ ConLeche.ρ₀ (prefixVars.map (term ns id)) :=
    fun d A mem => values d A (by rw [List.map_append]; exact List.mem_append_left _ mem)
  have fieldMembers : BinderMembers (M := M) (φ := φ) σ ConLeche.ρ₀ (fields.map (term ns id)) :=
    fun d A mem => values d A (by rw [List.map_append]; exact List.mem_append_right _ mem)
  have prefixTypes := preOpen.typedBinders typed leaves prefixMembers
  have atMinor := List.mem_map_of_mem (f := term ns id) inPrefix
  have minorTyped := prefixTypes minorDepth (term ns id minorType) atMinor
  have minorOpen := reopenBinders (fun _ _ _ _ _ => id) shape.typeShape ns id
  rw [List.map_append] at minorOpen
  obtain ⟨_,fieldOpen⟩ := minorOpen.first
  have fieldTypes := fieldOpen.typedBinders minorTyped.1.1 minorTyped.2 fieldMembers
  have lam := openRuleBinders shape.equationBody ns
  have formed : ∀ d A, ConLeche.Expr.fvar d A ∈ (prefixVars ++ fields).map (term ns id) →
      IsTy (eval M φ σ ConLeche.ρ₀ A) := by
    intro d A mem
    rw [List.map_append] at mem
    exact (List.mem_append.mp mem).elim (fun h => (prefixTypes d A h).1.2)
      (fun h => (fieldTypes d A h).1.2)
  have computed := lam.betaTyped σ ConLeche.ρ₀ values formed
  rw [List.map_append,List.map_append,argumentsEval ns σ _ _ order,
    argumentsEval ns σ _ _ (orderedOfLocals fieldOrder)] at computed
  have body : eval M φ σ ConLeche.ρ₀ (term ns id (apps (apps minor fields) calls)) =
      appList (σ minorDepth) (argumentValues σ fields ++
        calls.map (fun call => eval M φ σ ConLeche.ρ₀ (term ns id call))) := by
    rw [apps,RecursorProof.translateApps,eval_mkAppN_appList]
    rw [apps,RecursorProof.translateApps,eval_mkAppN_appList,shape.localExpr]
    rw [argumentsEval ns σ _ _ (orderedOfLocals fieldOrder)]
    simp only [term,eval_fvar,List.map_map]
    exact (appList_append _ _ _).symm
  rw [body] at computed
  exact computed

end VLean.Core.Families
