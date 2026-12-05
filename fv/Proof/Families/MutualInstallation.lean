import Proof.Families.MutualInstallationCore
import Proof.Families.MutualFinishTables

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Complete mutual installation, including projection tables for every eligible member. -/
theorem MutualFamily.installMutual {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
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
    ∃ (F : ConLeche.Env) (out : EnvModel V F),
      MutualInstallation family n E F ∧
      (∀ i : Fin b.members.length, b.members[i].numIndices = 0 → HasStructureTable n F b b.members[i]) ∧
      (∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
        ((blkCtor (family.shape n) i j).1.type.stripPis
          ((family.shape n).nP + (blkCtor (family.shape n) i j).2)).isSome = true) ∧
      StoresFamily n F b ∧ AgreeOn E m.M out.M ∧
      (∃ isorts, out.lfpBlocks = (BlockData.ofRun m.normalize.M (family.shape n) isorts).toLfp :: m.lfpBlocks) ∧
      LfpCover out [] := by
  obtain ⟨isorts,mR,inst,agreeR,blocksR,coverR,formerLeaf,ctorLeaf⟩ :=
    family.installMutualCore fixed n injective indexNames types bodies m ag owners closure cover fresh rolesNone ordinary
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
  have ordinaryF (member) (mem : member ∈ b.members) :
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact ordinary _ (b.formerEntryAt ⟨i,hi⟩)
  let D := (BlockData.ofRun m.normalize.M (family.shape n) isorts).toLfp
  have recorded : D ∈ mR.lfpBlocks := blocksR ▸ List.mem_cons_self
  have small := family.carrierFieldsSmall fixed fc cc m.normalize n injective ag owners closure fresh freshIndices rolesNone
    indexNames ordinaryF m.normalize_offBase (cover.ofLfpBlocks m.normalize_lfpBlocks) isorts
  have fitsPars := family.parsFit fixed fc m.normalize ag owners closure fresh rolesNone isorts
  obtain ⟨F,out,constants,same,blocks,coverF,tables,otherTables⟩ := family.finishTables n
    (b.formerNamesDistinct n injective indexNames)
    (fun i _ vis => family.visibleResult fixed fc m.normalize ag owners closure fresh rolesNone i vis) mR m.normalize.M isorts
    recorded coverR inst.formers inst.ctors
    (fun i => (ordinary _ (b.formerEntryAt i)).1)
    (fun i j => (ordinary _ (b.constructorEntryAt i j)).1) formerLeaf ctorLeaf
    (fun i ψ ps fit => (fitsPars i (by change i.val < (family.shape n).k; rw [family.shape_k]; exact i.isLt) ψ ps).mpr fit) small
  have lookup (k : ConLeche.Name) : F.find? k = (mutualRecursorEnv (family.carrierEnv n E) b n).find? k := by
    simp only [ConLeche.Env.find?,constants]
  have installed : MutualInstallation family n E F := by
    refine ⟨constants.trans inst.records,fun k ci hit => (lookup k).trans (inst.previous k ci hit),?_,
      fun i => (lookup _).trans (inst.formers i),fun i j => (lookup _).trans (inst.ctors i j),
      fun i => (lookup _).trans (inst.recursors i)⟩
    intro k hit
    refine (otherTables k ?_).trans (inst.tables k hit)
    intro i eq
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    have no := fresh _ (b.formerEntryAt i)
    rw [eq,no] at found
    contradiction
  have spine (i : Fin b.members.length) (j : Fin b.members[i].ctors.length) :
      ((blkCtor (family.shape n) i j).1.type.stripPis
        ((family.shape n).nP + (blkCtor (family.shape n) i j).2)).isSome = true := by
    have recordedF : D ∈ out.lfpBlocks := blocks ▸ recorded
    have hc : i.val < D.k := by change i.val < (family.shape n).k; rw [family.shape_k]; exact i.isLt
    have hj : j.val < D.nctors i := by
      change j.val < (blkMem (family.shape n) i).ctors.length
      rw [family.shape_ctorCount n i.isLt]; exact j.isLt
    obtain ⟨cv,np,nf,parent,hit,ds,args,shape⟩ := (out.lfp_ok _ recordedF).2.2.2.2.1.2 i hc j hj
    have ct := family.shape_ctor n i.isLt j.isLt
    have atKey : D.ctorName i j = n.constant b.members[i].ctors[j].index := congrArg (·.1.name) ct
    rw [atKey,installed.ctors i j] at hit
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hit.symm)
    rw [ct]
    change ((b.members[i].ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + b.members[i].ctors[j].numFields)).isSome = true
    rw [shape]; rfl
  exact ⟨F,out,installed,tables,spine,installed.stores,same ▸ agreeR,⟨isorts,blocks.trans blocksR⟩,coverF⟩

end VLean.Core.Families
