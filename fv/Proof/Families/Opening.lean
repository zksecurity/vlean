import Spec.Rules.Families
import Proof.CoreSoundness.Substitution
import ConLeche.Kernel.Inductives.RecCheck

set_option autoImplicit false
namespace VLean.Core.Families
open VLean.CoreSoundness

-- Constructor telescopes use the same annotated variables when selecting
-- the raw domains and when instantiating the return type.
theorem OpensWith.constructorTelescope {Γ : Context} {t z : Expr} {xs ds : List Expr}
    {annotations : Nat → Option Nat} {shared : Nat}
    (h : Opens annotations Γ true shared t xs ds z) (n : Names) (index : Nat → Nat) :
    ConLeche.instPisWith (xs.map (term n index)) (term n index t) = some (term n index z) ∧
    ConLeche.targetPiDomsWith (xs.map (term n index)) (term n index t) = some (ds.map (term n index)) := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @pi t A X B body z d shared xs ds head _ _ _ _ _ _ inst _ ih =>
    obtain rfl | ⟨bad,_⟩ := head
    · have eq := instOne inst n index
      simp only [List.map_cons,term,ConLeche.instPisWith,ConLeche.targetPiDomsWith,
        term] at eq ⊢
      rw [← eq,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
    · contradiction

end VLean.Core.Families
