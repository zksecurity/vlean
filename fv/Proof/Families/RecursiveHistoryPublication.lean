import Proof.Families.RecursivePublication
import Proof.Families.PrefixReferences
import Proof.Families.StageAgreements
import Proof.TermAdmission.HistoryModel
import Proof.Families.RecursivePublicRead

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Complete the history observations once the recursive declarations and
any required projection table have been installed. -/
theorem extendRecursiveFromInstallationReads {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b member n a auxiliary roles annotations}
    (before : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (family : RecursiveMember roles annotations (withColumns Γ b roles) b member)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (fresh : ∀ e ∈ b.entries, before.env.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (pinned : PinnedNames (.family b :: xs) n)
    (o : RecursiveFrame roles annotations (withColumns Γ b roles) b member)
    (E : ConLeche.Env) (m : EnvModel V E) (inst : RecursiveInstallation o n before.env E)
    (tables : member.numIndices = 0 → HasStructureTable n E b member)
    (spineOf : ∀ j : Fin member.ctors.length,
      (((blkCtor (o.shape n) 0 j).1.type).stripPis
        ((o.shape n).nP + (blkCtor (o.shape n) 0 j).2)).isSome = true)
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
  have source : SingleSource G₀ b member := ⟨family.single,freshIndex,owners₀⟩
  have old := earlierAgreements ag₀ owners₀ inst.previous inst.tables
  have stores := o.stores family.single n inst.former inst.constructor inst.recursor
  have staged := stagedAgreements (roles := roles) old owners₀ (fun _ => id) freshIndex rolesNone
    (fun e mem => by
      obtain ⟨ci,hit,nd,len,ty,_⟩ := stores e mem
      exact ⟨ci,hit,len,nd,ty⟩)
  have agF := stagedAgreements (roles := roles) (es := b.formers) old owners₀
    (fun e he => List.mem_append_left _ (List.mem_append_left _ he)) freshIndex rolesNone
    (fun e mem => by
      obtain ⟨ci,hit,nd,len,ty,_⟩ := stores e (List.mem_append_left _ (List.mem_append_left _ mem))
      exact ⟨ci,hit,len,nd,ty⟩)
  have cc (c) (mem : c ∈ member.ctors) : Closed b.numUniverses c.type := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    exact types _ (List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt family.single hj)))
  have reads := o.familyIotaReads family (types _ (formerEntry family.single)) cc
    (types _ (recEntry family.single)) n inj m old agF inst.recursor inst.constructor
  have agreements := inst.publicationAgreements source family inj (singleIndices family.single indices)
    m.wf tables spineOf staged
  have keep := inst.unpublished family.single inj fresh
  rw [columnsPublished Γ b roles] at agreements keep
  exact ⟨E,m,keep.1,agree,cover,agreements,stores,keep.2,pinned,reads,inst.tables⟩

end VLean.Core.Families
