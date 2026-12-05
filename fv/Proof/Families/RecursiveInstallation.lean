import Proof.Families.RecursiveInstallComplete
import Proof.Families.RecursiveInstallationFacts
import Proof.Families.RecursiveCarrierLiterals
import Proof.Families.RecursiveProjectionSmall
import Proof.Families.RecursiveFinish
import Proof.Families.RecursiveTypeReferences
import Proof.Families.RecursiveBranchData

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower

/-- Install one checked recursive family, with any number of indices:
the former and constructors at their fixed point, the recursor at its
graph-recursive value, and the projection table when the family has no
indices. -/
theorem RecursiveMember.installRecursive {roles ann Γ b member} (family : RecursiveMember roles ann Γ b member)
    (fixed : withColumns Γ b roles = Γ)
    (n : Names) (inj : Function.Injective n.constant) (idx : SingleIndices member)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
    (bodies : ∀ c ∈ member.ctors, Closed (b.numUniverses+b.large.toNat) c.rhs)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (closure : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (cover : LfpCover m []) (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (rolesNone : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : ∀ e ∈ b.entries, let name := n.constant e.constant.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false) :
    ∃ (o : RecursiveFrame roles ann Γ b member) (F : ConLeche.Env) (out : EnvModel V F),
      RecursiveInstallation o n E F ∧ (member.numIndices = 0 → HasStructureTable n F b member) ∧
      (∀ j : Fin member.ctors.length, ((blkCtor (o.shape n) 0 j).1.type.stripPis
        ((o.shape n).nP + (blkCtor (o.shape n) 0 j).2)).isSome = true) ∧
      StoresFamily n F b ∧ AgreeOn E m.M out.M ∧
      (∃ isorts, out.lfpBlocks = (BlockData.ofRun m.normalize.M (o.shape n) isorts).toLfp :: m.lfpBlocks) ∧
      LfpCover out [] := by
  have freshIndices (e) (mem : e ∈ b.entries) : Admission.Fresh Γ e.constant.index := by
    intro u t q hit
    obtain ⟨ci,found,_⟩ := ag.environment.typeLookup _ _ _ _ hit
    rw [fresh e mem] at found
    contradiction
  obtain ⟨o⟩ := family.frame
  let EC := o.carrierEnv n E
  have fe := formerEntry family.single
  have re := recEntry family.single
  have ce {j : Nat} {c : Constructor} (atC : member.ctors[j]? = some c) :
      (⟨c.toConstant,.ctor 0 j,b.numUniverses⟩ : Entry) ∈ b.entries :=
    List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt family.single atC))
  have cc (c) (hc : c ∈ member.ctors) : Closed b.numUniverses c.type := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc; exact types _ (ce hj)
  have hcFresh (c) (hc : c ∈ member.ctors) : E.find? (n.constant c.index) = none := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc; exact fresh _ (ce hj)
  have ctorNames (c) (hc : c ∈ member.ctors) : let k := n.constant c.index
      ConLeche.reservedBasisNames.contains k = false ∧ ConLeche.natOpName k = false ∧ ConLeche.litGuardNames.contains k = false := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
    have ns := ordinary _ (ce hj)
    exact ⟨ns.1,ns.2.2,ns.2.1⟩
  have distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup := by
    have nd : ((member.ctors.map (·.index)).map n.constant).Nodup :=
      List.Pairwise.map n.constant (fun _ _ ne eq => ne (inj eq)) idx.distinct
    rw [List.map_map] at nd; exact nd
  have base := m.normalize_offBase
  have coverBase := cover.ofLfpBlocks m.normalize_lfpBlocks
  obtain ⟨isorts,mC,agreeC,blocksC,offC,coverC,fo,formerLeaf,ctorsFound,ctorLeaf⟩ :=
    o.carrierStage family fixed (types _ fe) cc m.normalize n inj ag owners closure
      base coverBase fresh freshIndices rolesNone (ordinary _ fe) distinct idx.apart hcFresh ctorNames
  change EnvModel V EC at mC
  let D := (BlockData.ofRun m.normalize.M (o.shape n) isorts).toLfp
  have recD : D ∈ mC.lfpBlocks := blocksC ▸ List.mem_cons_self
  have ct (j : Fin member.ctors.length) : EC.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)) := by
    have bound : j.val < (blkMem (o.shape n) 0).ctors.length := by
      change j.val < (member.ctors.map _).length
      simp
    have atC := ctorsFound j bound
    rw [show (blkCtor (o.shape n) 0 j).1.name = _ from congrArg (·.1.name) (o.ctorAt n j)] at atC
    unfold singleCtor at atC
    rw [o.ctorAt n j] at atC
    exact atC
  have vacant : EC.find? (n.constant member.recursor.index) = none := by
    have miss : ∀ v ∈ (o.ctorRecords n).reverse, (v.name == n.constant member.recursor.index) = false := by
      intro c mem
      apply Bool.eq_false_iff.mpr
      intro hit
      have atName := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp mem)
      rw [o.ctorRecordNames n] at atName
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp atName
      exact idx.recCtor d hd (inj ((beq_iff_eq.mp hit).symm.trans eq.symm))
    unfold EC RecursiveFrame.carrierEnv ConLeche.Env.find?
    rw [List.find?_append,List.find?_eq_none.mpr (fun x hx h => Bool.noConfusion (h.symm.trans (miss x hx)))]
    exact (find?_consC_ne (fun eq => idx.recFormer (inj eq.symm))).trans (fresh _ re)
  have fo' : EC.find? (n.constant member.former.index) = some (o.formerInfo n) := fo
  obtain ⟨old,formers,ctors⟩ := o.carrierStages n family.single E ag owners fresh rolesNone fo' ct
  have keepC := o.carrierKeeps n E family.single fresh
  obtain ⟨opening,ending,_⟩ := o.replay family fixed (types _ fe) m.normalize ag owners closure fresh rolesNone
  have formed := o.replayType family.single fixed mC ag owners closure keepC.1 rolesNone vacant ctors
  let branches := fun j => Classical.choice (o.branchReadout n inj cc j)
  have literals := o.carrierLiterals n E family.single (fun e he => (ordinary e he).2.1) base offC agreeC
  let ci := recursiveRecursorInfo b member n
  let R := EC.consC ci
  obtain ⟨mR,agreeR,blocksR,coverR⟩ := o.installRecursor family opening ending n inj branches
    (types _ fe) cc (types _ re) bodies mC m.normalize ag isorts old formers ctors formed recD coverC fo ct vacant
    (ordinary _ re) owners closure freshIndices rolesNone (fresh _ fe) (ordinary _ fe) base coverBase
    (fun k hit => by
      obtain ⟨v,lookup⟩ := Option.isSome_iff_exists.mp hit
      rw [keepC.1 k v lookup]; rfl)
    agreeC literals
  let ext := EnvExtS.consC (c₀ := ci) mC.wf vacant
  have installed : RecursiveInstallation o n E R :=
    ⟨rfl,fun k v hit => ext.find k v (keepC.1 k v hit),fun k hit => (ext.table k).trans (keepC.2 k hit),
      ext.find _ _ fo',(fun j => ext.find _ _ (ct j)),ConLeche.Env.find?_cons_self ..⟩
  have inC (k) (v) (hit : EC.find? k = some v) : mC.M k = mR.M k := agreeR k (by rw [hit]; rfl)
  have recordedR : D ∈ mR.lfpBlocks := blocksR ▸ recD
  have small := o.carrierFieldsSmall family fixed (types _ fe) cc m.normalize n inj ag owners closure fresh
    freshIndices rolesNone (ordinary _ fe) base coverBase isorts
  obtain ⟨F,out,inst,table,same,blocks,coverF⟩ := installed.finish (types _ fe) mR m.normalize.M isorts recordedR
    coverR (fresh _ fe) (ordinary _ fe).1 (fun c hc => (ctorNames c hc).1)
    ((inC _ _ fo).symm.trans formerLeaf) (fun j => (inC _ _ (ct j)).symm.trans (ctorLeaf j)) small
  have spine (j : Fin member.ctors.length) : ((blkCtor (o.shape n) 0 j).1.type.stripPis
      ((o.shape n).nP + (blkCtor (o.shape n) 0 j).2)).isSome = true := by
    have recorded : D ∈ out.lfpBlocks := blocks ▸ recordedR
    have present : 0 < D.k := Nat.zero_lt_succ _
    have count : D.nctors 0 = member.ctors.length := by change (member.ctors.map _).length = _; simp
    have ord : j.val < D.nctors 0 := by rw [count]; exact j.isLt
    obtain ⟨cv,np,nf,parent,hit,ds,args,shape⟩ := (out.lfp_ok _ recorded).2.2.2.2.1.2 0 present j ord
    have ctA := o.ctorAt n j
    have atKey : D.ctorName 0 j = n.constant member.ctors[j].index := congrArg (·.1.name) ctA
    rw [atKey,inst.constructor j] at hit
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hit.symm)
    rw [ctA]
    change ((member.ctors[j].translate n (familyFormals b.numUniverses)).type.stripPis
      (b.numParams + member.ctors[j].numFields)).isSome = true
    rw [shape]; rfl
  refine ⟨o,F,out,inst,table,spine,o.stores family.single n inst.former inst.constructor inst.recursor,?_,
    ⟨isorts,?_⟩,coverF⟩
  · intro k hit
    obtain ⟨v,lookup⟩ := Option.isSome_iff_exists.mp hit
    rw [same]
    exact (m.normalize_agree k hit).trans ((agreeC k hit).trans (inC k v (keepC.1 k v lookup)))
  · rw [blocks,blocksR,blocksC,m.normalize_lfpBlocks]

end VLean.Core.Families
