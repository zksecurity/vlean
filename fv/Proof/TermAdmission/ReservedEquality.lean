import Proof.Families.Equality
import Proof.TermAdmission.ReservedFamily

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families CoreSoundness

namespace ReservedEquality
open Core.Families.Example.Equality (block)

theorem identityMatches : Reserved.blockMatches (canonical []) block = true := by decide

theorem reaches :
    Admits [.family block] (published (Reserved.roles (canonical [])) empty block) :=
  .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) (fun _ _ _ => identityMatches)
    (Core.Families.Example.Equality.admission _ _ _)

end ReservedEquality

theorem reservedEqWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ canonical h.declarations 0 = some ConLeche.eqName ∧
      canonical h.declarations 1 = some ConLeche.eqReflName ∧
      Γ.2.isInd 0 = true := by
  refine ⟨_,⟨_,ReservedEquality.reaches⟩,_,rfl,?_,?_,?_⟩ <;> decide

end VLean.TermAdmission
