import Proof.Families.MutualOpening
import Proof.Families.MutualCandidateTotal

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- The actual typing model at one sized candidate, shared by every
member and constructor of the block. -/
structure MutualCandidateReading {b L i member ctor cl Γ names}
    (opening : MutualOpening b L i member ctor cl Γ names)
    {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (normalized : Nat → ConLeche.Expr) (result : ConLeche.Level) (isorts : List (List ConLeche.Level))
    (φ : ConLeche.Name → Nat) (ps : List V) (X : Nat → V) where
  environment : ConLeche.Env
  model : EnvModel V environment
  agreements : CoreSoundness.Agreements Γ.1 Γ.2 names environment
  formed : FormedAt model.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ cl.shifted
  shared : SharedLocals model.M φ (declarationNames names b.recFormals) emptyWorld ConLeche.σ₀ L.params
  away : ∀ c, (blockFormerNames b names).contains c = false → M c = model.M c
  literals : ∀ c ∈ ConLeche.litGuardNames, M c = model.M c
  parameters : ∀ k (hk : k < b.members.length),
    appList (model.M (names.constant b.members[k].former.index) ((familyFormals b.numUniverses).map φ)) ps =
      (BlockData.ofRun M (mutualBlock b names normalized result) isorts).toLfp.holeVal φ ps X k
  parameterFit : FitsS (teleS model.M φ L.params.length
    (ctor.toConstant.translate names (familyFormals b.numUniverses)).type) ps
  fieldBounds : let d := BlockData.ofRun M (mutualBlock b names normalized result) isorts
    (∃ η, d.w η ≠ 0) → TeleIn (d.w φ)
      (evalTele model.M φ ConLeche.σ₀ ctor.numFields (pushList ps ConLeche.ρ₀)
        (piBody L.params.length (ctor.toConstant.translate names (familyFormals b.numUniverses)).type))

end VLean.Core.Families
