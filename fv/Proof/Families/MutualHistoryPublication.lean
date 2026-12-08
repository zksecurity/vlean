import Proof.Families.MutualPublication
import Proof.Families.PrefixReferences
import Proof.Families.StageAgreements
import Proof.TermAdmission.HistoryModel
import Proof.Families.MutualPublicRead

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Complete the history observations once the declarations of every member
of a mutual family and the required projection tables have been installed. -/
theorem extendMutualFromInstallationReads {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b L n a auxiliary roles annotations}
    (before : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (family : MutualFamily roles annotations (withColumns Γ b roles) b L)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (fresh : ∀ e ∈ b.entries, before.env.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (pinned : PinnedNames (.family b :: xs) n)
    (E : ConLeche.Env) (m : EnvModel V E) (inst : MutualInstallation family n before.env E)
    (tables : ∀ member ∈ b.members, member.numIndices = 0 → HasStructureTable n E b member)
    (spineOf : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      (((blkCtor (family.shape n) i j).1.type).stripPis
        ((family.shape n).nP + (blkCtor (family.shape n) i j).2)).isSome = true)
    (agree : AgreeOn before.env before.model.M m.M) (cover : LfpCover m []) :
    let after := published roles Γ b
    ∃ (E : ConLeche.Env) (m : EnvModel V E),
      (∀ k ci, before.env.find? k = some ci → E.find? k = some ci) ∧
      AgreeOn before.env before.model.M m.M ∧ LfpCover m [] ∧
      Agreements after.1 after.2 n E ∧ StoresFamily n E b ∧
      (∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = before.env.find? (n.constant i)) ∧
      PinnedNames (.family b :: xs) n ∧ FamilyIotaReads m n b ∧ KeepsTables before.env E := by
  have inj : Function.Injective n.constant := fun _ _ => before.interprets.2.1 _ _
  have owners := (owned history).1
  have freshIndex (e) (mem : e ∈ b.entries) : Fresh Γ e.constant.index := by
    intro u t q typed
    obtain ⟨ci,hit,_⟩ := before.agreements.environment.typeLookup _ _ _ _ typed
    rw [fresh e mem] at hit
    contradiction
  let G₀ := withColumns Γ b roles
  have owners₀ : OwnersTyped G₀ :=
    ⟨owners.constType,owners.constValue,owners.recData,owners.ctorOf,
      owners.indData,owners.ctorData,owners.recK,owners.recItem⟩
  have ag₀ : Agreements G₀.1 G₀.2 n before.env := by
    unfold G₀
    rw [← emptyStage Γ b roles]
    exact stagedAgreements before.agreements owners (by simp) freshIndex rolesNone (by simp)
  have source : MutualSource G₀ b := ⟨freshIndex,owners₀⟩
  have stores := inst.stores
  have staged := (inst.agreements ag₀ owners₀ fresh rolesNone).2.2.2
  have stages := inst.agreements ag₀ owners₀ fresh rolesNone
  have reads := family.familyIotaReads
    (fun i => types _ (b.formerEntryAt i))
    (fun i j => types _ (b.constructorEntryAt i j))
    (fun i => types _ (b.recursorEntryAt i))
    n inj m stages.1 stages.2.1 inst.recursors inst.ctors
  have agreements := inst.publicationAgreements source inj indices m.wf tables spineOf staged
  have keep := inst.unpublished (roles := roles) (Γ := G₀) inj fresh
  rw [columnsPublished Γ b roles] at agreements keep
  exact ⟨E,m,keep.1,agree,cover,agreements,stores,keep.2,pinned,reads,inst.tables⟩

end VLean.Core.Families
