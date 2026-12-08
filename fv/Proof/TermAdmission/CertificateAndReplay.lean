/- And's address identity is in the string cone. The arithmetic prelude
already contains the same records, reused only after reading both proof fields. -/
import Proof.TermAdmission.CertificateSingletonReplay
import Proof.Families.AndSingletonLarge

set_option autoImplicit false
namespace VLean.TermAdmission.CertificatePrelude
open Core Core.Admission Core.Families
open ConLeche ConLeche.Model
open SmallBasis StructuralShape CertificateSingleton

theorem replayAndAt {V : Type _} [SetTheory V] {base : Env} {xs prior final Γ Δ b a m}
    (copies : Keeps environment base) (copiedTables : KeepsTables environment base)
    (hist : Admits xs final) (suffix : (.family b :: prior) <:+ xs)
    (s : HistoryModel V prior Γ (auxiliaryNames xs base) a base)
    (history : Admits prior Γ) (fresh : ∀ e ∈ b.entries, Fresh Γ e.constant.index)
    (new : NewNames prior (.family b))
    (step : FamilyStep (Reserved.roles (canonical prior)) (Reserved.annotations (canonical prior)) Γ b Δ)
    (one : b.members = [m]) (key : m.former.name = Pin.andProp.key)
    (matched : Reserved.blockMatches (canonical prior) b = true)
    (keeps : Keeps base s.env) (tables : KeepsTables base s.env) :
    ∃ ex : s.Extension (.family b :: prior) Δ,
      FamilyIotaReads ex.after.model.normalize (auxiliaryNames xs base) b := by
  apply replayFrom copies copiedTables checkedAnd (by decide)
    hist suffix s history fresh new step one key matched keeps tables
  intro c src fk family indices _
  exact family.andSingletonLarge src.ctors src.arity src.params indices src.formerType
    (by rw [fk]; exact src.ctorType)
    (fun _ _ h => historyNamesInjective hist (base.consts.map ConstantInfo.name) h)

end VLean.TermAdmission.CertificatePrelude
