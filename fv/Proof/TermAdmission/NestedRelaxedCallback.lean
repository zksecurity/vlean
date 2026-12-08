import Proof.TermAdmission.NestedRelaxedAdvance
import Proof.TermAdmission.PublicHistoryFold

/-!
# The nested callback of the publication fold over the raw certificate

`PublicHistoryFold`'s nested callback reads the old compiled `Certificate`. The planned admission arm for
a nested block carries the raw `RelaxedCertificate` instead, with the preceding history's own source
groups, roles and annotation identities. `PublicRelaxedNestedExtensions` is the callback over that
certificate, and `publicRelaxedNestedExtensions` proves it at the small basis from the existing raw
installer `SmallBasis.extendPublicNested`, for any admitted history in which no nested block introduces
a protected name. Nothing here is a field of the certificate and no checker run is assumed: the global
`HN` prefix model, the callback's readiness and the keeps are the fold's own data.
-/

set_option autoImplicit false
namespace VLean.TermAdmission.SmallBasis
open Core Core.Admission Core.Families Core.Families.Nested CoreSoundness
open ConLeche.Model

/-- The fold's nested callback over the raw certificate. -/
def PublicRelaxedNestedExtensions (V : Type _) [ConLeche.SetTheory V] (xs : List Declaration)
    (a : Nat → List Nat → V) : Prop :=
  ∀ {prior before after p} {src : PublicCheck.Sources before (sourceGroups prior)}
    {w : PublicCheck.RelaxedWitness},
    (.nested p :: prior) <:+ xs → Admits prior before →
    PublicCheck.RelaxedCertificate (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior))
      (sourceGroups prior) before p src w after →
    ∀ s : HistoryModel V prior before (basisNames xs) a env, Keeps env s.env → s.NestedReady →
    ∃ ex : s.Extension (.nested p :: prior) after,
      StoredNested (basisNames xs) ex.after.env p ∧
      NestedIotaReads ex.after.model.normalize (basisNames xs) p ∧ ex.after.NestedReady

/-- **The raw nested callback is provable** for an admitted history without protected nested names. -/
theorem publicRelaxedNestedExtensions {V : Type _} [ConLeche.SetTheory V] {xs : List Declaration}
    {final : Context} (hist : Admits xs final) (unprotected : NestedUnprotected xs)
    (a : Nat → List Nat → V) : PublicRelaxedNestedExtensions V xs a := by
  intro prior before after p src w suffix previous cert s keeps ready
  exact SmallBasis.extendPublicNested cert hist suffix previous
    (unprotected p (suffix.subset (.head _))) s ready keeps

end VLean.TermAdmission.SmallBasis
