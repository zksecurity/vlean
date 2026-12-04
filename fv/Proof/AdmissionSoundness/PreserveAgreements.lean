import Spec.AdmissionSoundness.ModelledPrefix
import Proof.TermAdmission.AgreementTransport

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open VLean.Core VLean.CoreSoundness

-- Transport earlier family facts across an installation. In particular a
-- conditional RecItem or eta law cannot start matching a newly added name.
theorem preserveAgreements {src : Environment} {ds : RecursorRows.Declarations}
    {names : Names} {E F : ConLeche.Env} (a : Recursive.Agreements src ds names E)
    (scope : PublicationScope src ds fun c => (E.find? (names.constant c)).isSome = true)
    (kept : ∀ c, (E.find? (names.constant c)).isSome = true → F.find? (names.constant c) = E.find? (names.constant c))
    (tables : ∀ c, (E.find? (names.constant c)).isSome = true → F.findTable? (names.constant c) = E.findTable? (names.constant c)) :
    Recursive.Agreements src ds names F :=
  TermAdmission.preserveAgreements a
    ⟨scope.constType,scope.constValue,scope.recData,scope.ctorOf,
      scope.indData,scope.ctorData,scope.recK,scope.recItem⟩ kept tables

end VLean.AdmissionSoundness
