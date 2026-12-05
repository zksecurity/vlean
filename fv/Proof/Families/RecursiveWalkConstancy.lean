import Proof.Families.RecursiveWalkData
import Proof.Families.RecursivePrefixFrames

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory

/-- A family-free walked expression reads no member hole. This applies
to erased walks even without classifying their field position. -/
theorem RecursiveOpening.absentInvariant {b member ctor Γ params level names}
    (opening : RecursiveOpening b member ctor Γ params level names)
    (injective : Function.Injective names.constant) {walked : Expr}
    (absent : Occurs walked [recursiveFamily b member] false)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (φ : ConLeche.Name → Nat) :
    InvOnF (fun q => ¬ (params.length ≤ q ∧ q < params.length+1))
      (evalF M φ (opening.walkedTerm walked)) := by
  let ns := declarationNames names b.recFormals
  let idx := recursiveDepth params.length 1 opening.depths
  have rawClear : (term ns idx walked).nestOcc [names.constant member.former.index] 0 0 = false := by
    simpa [memberNames,recursiveFamily,ns,declarationNames] using occurrenceAtRoot ns injective idx absent
  have erasedClear : ((term ns idx walked).eraseFVarTys).nestOcc [names.constant member.former.index] 0 0 = false :=
    (occursAfterErase _ _).trans rawClear
  unfold RecursiveOpening.walkedTerm
  rw [plainDomainUnchanged _ _ _ erasedClear]
  intro σ τ agree
  change eval M φ σ ConLeche.ρ₀ (term ns idx walked).eraseFVarTys =
    eval M φ τ ConLeche.ρ₀ (term ns idx walked).eraseFVarTys
  rw [← eval_erasedEq σ (erasedEq_eraseFVarTys _) ConLeche.ρ₀,
    ← eval_erasedEq τ (erasedEq_eraseFVarTys _) ConLeche.ρ₀]
  exact evalUsesLocal ns idx M φ walked σ τ
    (fun d _ => agree _ (recursiveDepthNoHole params.length 1 opening.depths d)) ConLeche.ρ₀

end VLean.Core.Families
