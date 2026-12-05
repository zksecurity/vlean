import Spec.Rules.Families.Recursive
import Proof.Families.IndexedFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory.Tower

theorem RecursiveConstructor.fixedPointFields {Γ ΓF ΓR : Context}
    {ann : Nat → Option Nat} {b : Block} {member : Member} {c : Constructor}
    {params indices pre ds : List Expr} {motive minor shifted z : Expr} {result blockLevel : Level} {erased recursive : Bool}
    (formed : ∃ u, HasSort Γ member.former.type u)
    (shift : LInst member.former.type (universes b.numUniverses b.large.toNat) shifted)
    (opening : Opens ann Γ false 0 shifted (params ++ indices) ds z)
    (ctor : RecursiveConstructor ann ΓF ΓR b member c params pre motive minor blockLevel erased recursive)
    (levels : BlockLevel result blockLevel)
    (fClosed : Closed b.numUniverses member.former.type) (cClosed : Closed b.numUniverses c.type)
    (n : Names) {V : Type _} [ConLeche.SetTheory V] {E EF : ConLeche.Env} (m : EnvModel V E)
    (mF : EnvModel V EF) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n EF) (stageF : CoreSoundness.Agreements ΓF.1 ΓF.2 n EF)
    (agree : AgreeOn E m.M mF.M)
    (literals : ∀ nm ∈ ConLeche.litGuardNames, m.M nm = mF.M nm)
    (cl : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (φ : ConLeche.Name → Nat) :
    let T := (c.toConstant.translate n (familyFormals b.numUniverses)).type
    let normalized := preparedFormer b n member.former.type (params ++ indices) result
    let w := preparedLevel b n result
    let pars := teleS m.M φ params.length normalized
    TeleEq (teleS mF.M φ params.length T) pars ∧
    ∀ ps, FitsS pars ps → (∃ η, w.eval η ≠ 0) →
      TeleIn (w.eval φ) (evalTele mF.M φ ConLeche.σ₀ c.numFields
        (pushList ps ConLeche.ρ₀) (piBody params.length T)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,op,sorts,_⟩ := ctor.shape
  exact fixedPointFieldsFromOpening formed shift opening ctor.formed op.shift op.telescope
    op.paramCount op.fieldCount sorts levels fClosed cClosed n m mF ag old stageF agree literals cl φ

end VLean.Core.Families
