import Proof.Families.IndexedIotaWiring
import Proof.Families.ProjectionAgreement
import Proof.Families.RecursorAgreement
import Proof.Families.PrefixReferences
import Proof.Families.StageAgreements
import Proof.TermAdmission.HistoryModel

set_option autoImplicit false
namespace VLean.Core.Families
open Admission CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- Extend the current model by an ordinary plain family. The construction is
independent of how the current interpretations of axioms were chosen. -/
theorem extendPlainFamilyReads {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b member n a auxiliary roles annotations}
    (before : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (family : IndexedMember roles annotations (withColumns Γ b roles) b member)
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    (indexFree : ∀ member ∈ b.members, member.numIndices = 0)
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
  have indexed := family
  have family := family.toPlain (indexFree member (by simp [family.single]))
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
  have idx := singleIndices family.single indices
  obtain ⟨o,E,m,inst,stores,agree,_,cover⟩ :=
    family.install fixed n inj idx types bodies before.model ag₀ owners₀ scope₀ before.cover
      fresh rolesNone ordinary
  have source : SingleSource G₀ b member := ⟨family.single,freshIndex,owners₀⟩
  have cc (c) (mem : c ∈ member.ctors) : Closed b.numUniverses c.type := by
    obtain ⟨j,atC⟩ := List.mem_iff_getElem?.mp mem
    exact types _ (List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt family.single atC)))
  have old := earlierAgreements ag₀ owners₀ inst.previous inst.tables
  have staged := stagedAgreements (roles := roles) old owners₀ (fun _ => id) freshIndex rolesNone
    (fun e mem => by
      obtain ⟨ci,hit,nd,len,ty,_⟩ := stores e mem
      exact ⟨ci,hit,len,nd,ty⟩)
  obtain ⟨projection,bodiesAgree,structureEta⟩ :=
    inst.projectionAgreements source m.wf family inj cc staged
  obtain ⟨recursor,domain,recK⟩ := inst.recursorAgreements source family inj idx staged
  have environment : EnvironmentAgreement (published roles G₀ b).1 n E :=
    ⟨staged.environment.primitiveLookup,staged.environment.boolCtorLookup,staged.environment.natCtorLookup,
      staged.environment.stringLookup,staged.environment.stringHead,staged.environment.natLookup,
      staged.environment.typeLookup,staged.environment.definitionLookup⟩
  have qLift : QuotientLiftAgreement (published roles G₀ b).1 n :=
    ⟨staged.quotientLift.liftLookup,staged.quotientLift.mkLookup⟩
  have qInd : QuotientIndAgreement (published roles G₀ b).1 n := ⟨staged.quotientInd.indLookup⟩
  have agreements : CoreSoundness.Agreements (published roles G₀ b).1 (published roles G₀ b).2 n E :=
    ⟨environment,projection,bodiesAgree,structureEta,recursor,domain,recK,qLift,qInd⟩
  let records := (recursorInfo b member n :: (ctorRecords o n).reverse) ++ [formerInfo o n]
  have extension : E.consts = records ++ before.env.consts := by
    simpa only [records,List.append_assoc,List.singleton_append] using inst.records
  have recordOwner (ci) (mem : ci ∈ records) : ∃ e ∈ b.entries, ci.name = n.constant e.constant.index := by
    rcases List.mem_append.mp mem with h | h
    · rcases List.mem_cons.mp h with rfl | ctor
      · exact ⟨_,recEntry family.single,rfl⟩
      · have atName := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp ctor)
        rw [ctorRecordNames] at atName
        obtain ⟨c,hc,eq⟩ := List.mem_map.mp atName
        obtain ⟨j,atC⟩ := List.mem_iff_getElem?.mp hc
        exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt family.single atC)),eq.symm⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨_,formerEntry family.single,rfl⟩
  have keep := publishedLookups (Γ := Γ) (roles := roles) inj extension recordOwner (fun ci mem => by
    obtain ⟨e,he,eq⟩ := recordOwner ci mem
    exact eq ▸ fresh e he)
  rw [columnsPublished Γ b roles] at agreements
  have agF := stagedAgreements (roles := roles) (es := b.formers) old owners₀
    (fun e he => List.mem_append_left _ (List.mem_append_left _ he)) freshIndex rolesNone
    (fun e mem => by
      obtain ⟨ci,hit,nd,len,ty,_⟩ := stores e (List.mem_append_left _ (List.mem_append_left _ mem))
      exact ⟨ci,hit,len,nd,ty⟩)
  obtain ⟨frame⟩ := indexed.frame
  have nf := indexFree member (by simp [indexed.single])
  have storeRec : E.find? (n.constant member.recursor.index) = some (indexedRecursorInfo b member n) := by
    simpa only [indexedRecursorInfo,recursorInfo,nf,Nat.add_zero] using inst.recursor
  have reads := frame.familyIotaReads indexed (types _ (formerEntry indexed.single)) cc
    (types _ (recEntry indexed.single)) n inj m old agF storeRec inst.constructor
  exact ⟨E,m,keep.1,agree,cover,agreements,stores,keep.2,pinned,reads,inst.tables⟩

theorem extendPlainFamily {V : Type _} [ConLeche.SetTheory V]
    {xs Γ b member n a auxiliary roles annotations}
    (before : HistoryModel V xs Γ n a auxiliary) (history : Admits xs Γ)
    (family : IndexedMember roles annotations (withColumns Γ b roles) b member)
    (indices : (b.entries.map (·.constant.index)).Nodup)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    (indexFree : ∀ member ∈ b.members, member.numIndices = 0)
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
  obtain ⟨E,m,keep,agree,cover,ag,stores,fresh',pins,_,_⟩ :=
    extendPlainFamilyReads before history family indices types bodies indexFree fresh rolesNone ordinary pinned
  exact ⟨E,m,keep,agree,cover,ag,stores,fresh',pins⟩

end VLean.Core.Families
