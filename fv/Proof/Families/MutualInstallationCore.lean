import Proof.Families.MutualInstallRecursors
import Proof.Families.MutualInstallationFacts
import Proof.Families.MutualReplayTypes

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Install all formers, constructors and recursors of the checked mutual
block at one fixed point, retaining the leaves used by projection tables. -/
theorem MutualFamily.installMutualCore {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ) (n : Names) (injective : Function.Injective n.constant)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (cover : LfpCover m []) (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ e ∈ b.entries, let name := n.constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false) :
    let R := mutualRecursorEnv (family.carrierEnv n E) b n
    ∃ (isorts : List (List ConLeche.Level)) (out : EnvModel V R),
      MutualInstallation family n E R ∧ AgreeOn E m.M out.M ∧
      out.lfpBlocks = (BlockData.ofRun m.normalize.M (family.shape n) isorts).toLfp :: m.lfpBlocks ∧
      LfpCover out [] ∧
      (∀ i : Fin b.members.length,
        out.M (n.constant b.members[i].former.index) =
          (BlockData.ofRun m.normalize.M (family.shape n) isorts).formerLeaf i) ∧
      (∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
        out.M (n.constant b.members[i].ctors[j].index) =
          ctorLeafAt (BlockData.ofRun m.normalize.M (family.shape n) isorts) i j) := by
  intro R
  have freshIndices (e) (mem : e ∈ b.entries) : Admission.Fresh Γ e.constant.index := by
    intro u t q hit
    obtain ⟨ci,found,_⟩ := ag.environment.typeLookup _ _ _ _ hit
    rw [fresh e mem] at found
    contradiction
  have fc (member) (mem : member ∈ b.members) : Closed b.numUniverses member.former.type := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact types _ (b.formerEntryAt ⟨i,hi⟩)
  have cc (member) (mem : member ∈ b.members) (c) (atCtor : c ∈ member.ctors) : Closed b.numUniverses c.type := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem atCtor
    exact types _ (b.constructorEntryAt ⟨i,hi⟩ ⟨j,hj⟩)
  have rc (i : Fin b.members.length) : Closed (b.numUniverses+b.large.toNat) b.members[i].recursor.type :=
    types _ (b.recursorEntryAt i)
  have ordinaryF (member) (mem : member ∈ b.members) :
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact ordinary _ (b.formerEntryAt ⟨i,hi⟩)
  have reservedR (member) (mem : member ∈ b.members) :
      ConLeche.reservedBasisNames.contains (n.constant member.recursor.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.recursor.index) = false ∧
      ConLeche.natOpName (n.constant member.recursor.index) = false := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact ordinary _ (b.recursorEntryAt ⟨i,hi⟩)
  have base := m.normalize_offBase
  have coverBase := cover.ofLfpBlocks m.normalize_lfpBlocks
  obtain ⟨isorts,mC,agreeC,blocksC,offC,coverC,formersAt,ctorsAt⟩ := family.carrierStage fixed fc cc m.normalize
    injective ag owners closure fresh freshIndices rolesNone indexNames ordinary base coverBase
  let C := family.carrierEnv n E
  change EnvModel V C at mC
  have fo (i : Fin b.members.length) := (formersAt i i.isLt).1
  have ct (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) := (ctorsAt i j i.isLt j.isLt).1
  have keeps := family.carrierKeeps n E fresh
  obtain ⟨old,formers,ctors⟩ := family.carrierAgreements n ag owners keeps.1 keeps.2 fresh rolesNone fo ct
  have vacant (member) (mem : member ∈ b.members) : C.find? (n.constant member.recursor.index) = none := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact family.carrierRecursorVacant n injective E indexNames fresh ⟨i,hi⟩
  have formed := family.replayType fixed mC ag owners closure keeps.1 rolesNone vacant ctors
  let D := (BlockData.ofRun m.normalize.M (family.shape n) isorts).toLfp
  have recorded : D ∈ mC.lfpBlocks := blocksC ▸ List.mem_cons_self
  let branches := fun i j => Classical.choice (family.branchReadout n injective cc i j)
  have literals := family.carrierLiterals n E (fun e he => (ordinary e he).2.1) base offC agreeC
  obtain ⟨out,_,agreeR,blocksR,coverR⟩ := family.installRecursorsActual fixed fc cc rc bodies n injective indexNames
    branches m.normalize mC isorts ag old formers ctors formed recorded (coverC.own _ recorded) coverC fo ct
    owners closure fresh freshIndices rolesNone ordinaryF base coverBase
    (fun k hit => by
      obtain ⟨ci,hci⟩ := Option.isSome_iff_exists.mp hit
      rw [keeps.1 k ci hci]; rfl)
    agreeC literals vacant (b.recursorNamesDistinct n injective indexNames) reservedR
  have inst := family.installation n injective E indexNames fresh fo ct
  have inC (k ci) (hit : C.find? k = some ci) : mC.M k = out.M k := agreeR k (by rw [hit]; rfl)
  refine ⟨isorts,out,inst,?_,?_,coverR,?_,?_⟩
  · intro k hit
    obtain ⟨ci,hci⟩ := Option.isSome_iff_exists.mp hit
    exact (m.normalize_agree k hit).trans ((agreeC k hit).trans (inC k ci (keeps.1 k ci hci)))
  · rw [blocksR,blocksC,m.normalize_lfpBlocks]
  · intro i
    exact (inC _ _ (fo i)).symm.trans (formersAt i i.isLt).2
  · intro i j
    exact (inC _ _ (ct i j)).symm.trans (ctorsAt i j i.isLt j.isLt).2

end VLean.Core.Families
