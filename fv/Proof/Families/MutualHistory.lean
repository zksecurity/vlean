import Proof.Families.MutualInstallation
import Proof.Families.MutualHistoryPublication

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Extend the current model by an ordinary mutual family. The construction is
independent of how the current interpretations of axioms were chosen. -/
theorem extendMutualFamilyReads {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b L n a auxiliary roles annotations}
    (before : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (family : MutualFamily roles annotations (withColumns Γ b roles) b L)
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    (fresh : ∀ e ∈ b.entries, before.env.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ e ∈ b.entries, let name := n.constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (pinned : PinnedNames (.family b :: xs) n) :
    let after := published roles Γ b
    ∃ (E : ConLeche.Env) (m : EnvModel V E),
      (∀ k ci, before.env.find? k = some ci → E.find? k = some ci) ∧
      AgreeOn before.env before.model.M m.M ∧ LfpCover m [] ∧
      CoreSoundness.Agreements after.1 after.2 n E ∧ StoresFamily n E b ∧
      (∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = before.env.find? (n.constant i)) ∧
      PinnedNames (.family b :: xs) n ∧ FamilyIotaReads m n b ∧ KeepsTables before.env E := by
  have inj : Function.Injective n.constant := fun _ _ => before.interprets.2.1 _ _
  have owners := (owned history).1
  have closure := prefixReferences history before.model before.agreements before.interprets.2.2.1
  have freshIndex (e) (mem : e ∈ b.entries) : Fresh Γ e.constant.index := by
    intro u t q typed
    obtain ⟨ci,hit,_⟩ := before.agreements.environment.typeLookup _ _ _ _ typed
    rw [fresh e mem] at hit
    contradiction
  let G₀ := withColumns Γ b roles
  have owners₀ : OwnersTyped G₀ :=
    ⟨owners.constType,owners.constValue,owners.recData,owners.ctorOf,
      owners.indData,owners.ctorData,owners.recK,owners.recItem⟩
  have fixed : withColumns G₀ b roles = G₀ := columnsIdempotent Γ b roles
  have ag₀ : CoreSoundness.Agreements G₀.1 G₀.2 n before.env := by
    unfold G₀
    rw [← emptyStage Γ b roles]
    exact stagedAgreements before.agreements owners (by simp) freshIndex rolesNone (by simp)
  have scope₀ : Locality.Closed G₀.1 G₀.2 (fun i => (before.env.find? (n.constant i)).isSome = true) := by
    have prior (c) (ty : HasType Γ c) : (before.env.find? (n.constant c)).isSome = true := by
      obtain ⟨u,t,q,hit⟩ := ty
      obtain ⟨ci,found,_⟩ := before.agreements.environment.typeLookup _ _ _ _ hit
      exact Option.isSome_iff_exists.mpr ⟨ci,found⟩
    unfold G₀
    rw [← emptyStage Γ b roles]
    exact stageClosed owners closure prior (fun _ => id) (by simp) rolesNone (by simp)
  obtain ⟨E,m,inst,tables,spine,_,agree,_,cover⟩ :=
    family.installMutual fixed n inj indices types bodies before.model
      ag₀ owners₀ scope₀ before.cover fresh rolesNone ordinary
  apply extendMutualFromInstallationReads before history family types indices fresh rolesNone pinned
    E m inst _ spine agree cover
  intro member hm zero
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
  exact tables ⟨i,hi⟩ zero

theorem extendMutualFamily {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b L n a auxiliary roles annotations}
    (before : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (family : MutualFamily roles annotations (withColumns Γ b roles) b L)
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    (fresh : ∀ e ∈ b.entries, before.env.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ e ∈ b.entries, let name := n.constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (pinned : PinnedNames (.family b :: xs) n) :
    let after := published roles Γ b
    ∃ (E : ConLeche.Env) (m : EnvModel V E),
      (∀ k ci, before.env.find? k = some ci → E.find? k = some ci) ∧
      AgreeOn before.env before.model.M m.M ∧ LfpCover m [] ∧
      CoreSoundness.Agreements after.1 after.2 n E ∧ StoresFamily n E b ∧
      (∀ i, Fresh after i → Fresh Γ i ∧ E.find? (n.constant i) = before.env.find? (n.constant i)) ∧
      PinnedNames (.family b :: xs) n := by
  obtain ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins,_,_⟩ :=
    extendMutualFamilyReads before history family indices types bodies fresh rolesNone ordinary pinned
  exact ⟨E,m,keep,agree,cover,ag,stored,unpublished,pins⟩

end VLean.Core.Families
