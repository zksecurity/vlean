import Proof.Families.NaturalExample
import Spec.TermAdmission.Admitted

set_option autoImplicit false
namespace VLean.TermAdmission
open Core Core.Admission Core.Families
open Core.Families.Example.Natural (block member certificate typeBounds)

theorem reservedNatWitness :
    ∃ (Γ : Families.Context) (h : Admitted Γ) (b : Families.Block),
      h.declarations = [.family b] ∧ b.recursive = true ∧
      canonical h.declarations 0 = some ConLeche.natName ∧
      canonical h.declarations 1 = some ConLeche.natZeroName ∧
      canonical h.declarations 2 = some ConLeche.natSuccName ∧
      Γ.1.natAddress 0 = true ∧
      Γ.1.natCtorAddress 1 = some false ∧
      Γ.1.natCtorAddress 2 = some true := by
  let roles := Reserved.roles (canonical [])
  let annotations := Reserved.annotations (canonical [])
  have step : FamilyStep roles annotations empty block (published roles empty block) :=
    .directRecursive member (certificate annotations empty roles) (by decide) (by decide) rfl typeBounds
  have matched : Reserved.blockMatches (canonical []) block = true := by decide
  have reaches : Admits [.family block] (published roles empty block) :=
    .family .empty (fun _ _ _ _ _ h => h.elim) (by simp [NewNames]) (fun _ _ _ => matched) step
  refine ⟨_,⟨_,reaches⟩,_,rfl,rfl,?_,?_,?_,?_,?_,?_⟩ <;> (first | rfl | decide)

end VLean.TermAdmission
