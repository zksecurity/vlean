import Proof.Families.IndexedInstallRecursor
import Proof.Families.IndexedCarrier
import Proof.Families.CarrierAgreements
import Proof.Families.StageAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

def IndexedFrame.formerInfo {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member) (n : Names) :
    ConLeche.ConstantInfo :=
  .indInfo (member.former.translate n (familyFormals b.numUniverses))
    (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)

def IndexedFrame.carrierEnv {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (n : Names) (E : ConLeche.Env) : ConLeche.Env :=
  ⟨(o.ctorRecords n).reverse ++ (E.consC (o.formerInfo n)).consts,E.tables⟩

theorem IndexedFrame.ctorRecordNames {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member) (n : Names) :
    (o.ctorRecords n).map (·.name) = member.ctors.map (fun c => n.constant c.index) := by
  apply List.ext_getElem
  · simp [IndexedFrame.ctorRecords]
  · intro j hj hk
    have bound : j < member.ctors.length := by simpa [IndexedFrame.ctorRecords] using hj
    simpa [IndexedFrame.ctorRecords,singleCtor,ConLeche.ConstantInfo.name,ConLeche.ConstantInfo.toConstantVal,Constant.translate] using
      congrArg (·.1.name) (o.ctorAt n ⟨j,bound⟩)

theorem IndexedFrame.stores {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (one : b.members = [member]) (n : Names) {E : ConLeche.Env}
    (former : E.find? (n.constant member.former.index) = some (o.formerInfo n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (recFound : E.find? (n.constant member.recursor.index) = some (indexedRecursorInfo b member n)) :
    StoresFamily n E b := by
  intro e he
  have arity : (familyFormals b.numUniverses).length = b.numUniverses := by simp [familyFormals]
  rcases singleEntries one he with rfl | ⟨j,rfl⟩ | rfl
  · refine ⟨_,former,familyFormalsDistinct _,arity,rfl,rfl,member,by simp [one],?_,?_,?_,?_,?_⟩
    · rw [blockCapsAt_all,one]; rfl
    · exact (blockCapsAt_tele ..).1
    · exact (blockCapsAt_tele ..).2
    · exact singleBlock_eta ..
    · rw [blockCapsAt_ctors]
      change (member.ctors.map _).map _ = _
      simp [List.map_map,Constant.translate,Function.comp_def]
  · exact ⟨_,constructor j,familyFormalsDistinct _,arity,rfl,rfl,member,member.ctors[j],by simp [one],
      List.getElem?_eq_getElem j.isLt,rfl,rfl,rfl⟩
  · refine ⟨_,recFound,b.recDistinct,b.recArity,rfl,rfl,member,by simp [one],rfl,rfl,rfl,?_⟩
    simp [indexedRecursorInfo,blockRule,List.map_map,Function.comp_def,Constant.translate,ConLeche.ConstantInfo.toConstantVal]

theorem IndexedFrame.carrierKeeps {ann Γ b member roles} (o : IndexedFrame roles ann Γ b member) (n : Names)
    (E : ConLeche.Env) (one : b.members = [member])
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none) :
    let EC := o.carrierEnv n E
    (∀ k ci, E.find? k = some ci → EC.find? k = some ci) ∧
    ∀ k, (E.find? k).isSome = true → EC.findTable? k = E.findTable? k := by
  intro EC
  have miss (k) (hit : (E.find? k).isSome = true) : EC.find? k = E.find? k := by
    have ne (ci) (hc : ci ∈ (o.ctorRecords n).reverse) : ci.name ≠ k := by
      have atName := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp hc)
      rw [o.ctorRecordNames n] at atName
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp atName
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
      have vacant := fresh _ (List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt one hj)))
      rintro rfl
      rw [← eq,vacant] at hit
      contradiction
    have diff : (o.formerInfo n).name ≠ k := by
      rintro rfl
      have absent := fresh _ (formerEntry one)
      change E.find? (o.formerInfo n).name = none at absent
      rw [absent] at hit; contradiction
    change ((o.ctorRecords n).reverse ++ (E.consC (o.formerInfo n)).consts).find? _ = _
    rw [List.find?_append,List.find?_eq_none.mpr (fun x hx eq => ne x hx (beq_iff_eq.mp eq))]
    exact find?_consC_ne diff
  refine ⟨fun k ci hit => (miss k (by rw [hit]; rfl)).trans hit,?_⟩
  intro k hit
  simp only [ConLeche.Env.findTable?,miss k hit]; rfl

theorem IndexedFrame.carrierStages {ann Γ b member roles} (o : IndexedFrame roles ann Γ b member)
    (n : Names) (one : b.members = [member]) (E : ConLeche.Env)
    (prior : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (fo : (o.carrierEnv n E).find? (n.constant member.former.index) = some (o.formerInfo n))
    (ct : ∀ j : Fin member.ctors.length, (o.carrierEnv n E).find? (n.constant member.ctors[j].index) =
      some (.ctorInfo (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams
        member.ctors[j].numFields (n.constant member.former.index))) :
    let EC := o.carrierEnv n E
    CoreSoundness.Agreements Γ.1 Γ.2 n EC ∧
    (let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n EC) ∧
    (let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n EC) := by
  intro EC
  have kept := o.carrierKeeps n E one fresh
  have ag := earlierAgreements prior owners kept.1 kept.2
  have typed (es : List Entry) (sub : ∀ e ∈ es, e ∈ b.formers ++ b.constructors) :
      let G := withTypes Γ b roles es; CoreSoundness.Agreements G.1 G.2 n EC := by
    have freshIndex (e) (he : e ∈ b.entries) : Admission.Fresh Γ e.constant.index := by
      intro u t q pub
      obtain ⟨_,hit,_⟩ := prior.environment.typeLookup _ _ _ _ pub
      rw [fresh e he] at hit; contradiction
    apply stagedAgreements ag owners (fun e h => List.mem_append_left _ (sub e h)) freshIndex ordinary
    intro e he
    rcases List.mem_append.mp (sub e he) with fe | ce
    · have feq : e = ⟨member.former,.former 0,b.numUniverses⟩ := by simpa [Block.formers,one,List.zipIdx] using fe
      subst e
      exact ⟨_,fo,by simp [IndexedFrame.formerInfo,ConLeche.ConstantInfo.toConstantVal,Constant.translate,familyFormals],
        familyFormalsDistinct _,rfl⟩
    · change e ∈ b.members.zipIdx.flatMap _ at ce
      obtain ⟨⟨m,i⟩,hm,hc⟩ := List.mem_flatMap.mp ce
      have pair : (m,i) = (member,0) := by simpa [one,List.zipIdx] using hm
      cases pair
      obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp hc
      obtain ⟨bound,same⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hj)
      subst c
      exact ⟨_,ct ⟨j,bound⟩,by simp [ConLeche.ConstantInfo.toConstantVal,Constant.translate,familyFormals],
        familyFormalsDistinct _,rfl⟩
  exact ⟨ag,typed _ (fun _ h => List.mem_append_left _ h),typed _ (fun _ => id)⟩


/-- The declarations computed from one checked family whose index count is
positive. Indexed families publish no projection table. -/
structure IndexedInstallation {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member)
    (n : Names) (E F : ConLeche.Env) : Prop where
  records : F.consts = (indexedRecursorInfo b member n :: (o.ctorRecords n).reverse) ++ (o.formerInfo n) :: E.consts
  previous : ∀ k ci, E.find? k = some ci → F.find? k = some ci
  tables : ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k
  former : F.find? (n.constant member.former.index) = some (o.formerInfo n)
  constructor : ∀ j : Fin member.ctors.length, F.find? (n.constant member.ctors[j].index) = some (.ctorInfo
    (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
    (n.constant member.former.index))
  recursor : F.find? (n.constant member.recursor.index) = some (indexedRecursorInfo b member n)

theorem IndexedMember.installIndexed {roles ann Γ b member} (family : IndexedMember roles ann Γ b member)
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
    ∃ (o : IndexedFrame roles ann Γ b member) (F : ConLeche.Env) (out : EnvModel V F),
      IndexedInstallation o n E F ∧ StoresFamily n F b ∧ AgreeOn E m.M out.M ∧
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
  obtain ⟨isorts,mC,agreeC,blocksC,_,coverC,fo,_,ctorsFound,_⟩ :=
    o.carrierStage family fixed (types _ fe) cc m.normalize n inj ag owners closure
      m.normalize_offBase (cover.ofLfpBlocks m.normalize_lfpBlocks)
      fresh freshIndices rolesNone (ordinary _ fe) distinct idx.apart hcFresh ctorNames
  change EnvModel V EC at mC
  let D := (BlockData.ofRun m.normalize.M (o.shape n) isorts).toLfp
  have recD : D ∈ mC.lfpBlocks := blocksC ▸ List.mem_cons_self
  have ct (j : Fin member.ctors.length) : EC.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)) := by
    have bound : j.val < (blkMem (o.shape n) 0).ctors.length := by
      change j.val < (member.ctors.map _).length
      simpa using j.isLt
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
    unfold EC IndexedFrame.carrierEnv ConLeche.Env.find?
    rw [List.find?_append,List.find?_eq_none.mpr (fun x hx h => Bool.noConfusion (h.symm.trans (miss x hx)))]
    exact (find?_consC_ne (fun eq => idx.recFormer (inj eq.symm))).trans (fresh _ re)
  obtain ⟨old,formers,ctors⟩ := o.carrierStages n family.single E ag owners fresh rolesNone fo ct
  have keepC := o.carrierKeeps n E family.single fresh
  obtain ⟨opening,ending,_⟩ := o.replay family fixed (types _ fe) m.normalize ag owners closure fresh rolesNone
  have formed := replayRecursorTyping family.single fixed mC ag owners closure keepC.1 rolesNone vacant ctors
    o.typeReferences o.recursor.formed
  let ci := indexedRecursorInfo b member n
  let F := EC.consC ci
  obtain ⟨out,agreeR,blocksR,coverR⟩ := o.installRecursor family opening ending n inj
    (types _ fe) cc (types _ re) bodies mC m.normalize ag isorts old formers ctors
    formed recD coverC fo ct vacant (ordinary _ re)
  let ext := EnvExtS.consC (c₀ := ci) mC.wf vacant
  have installed : IndexedInstallation o n E F :=
    ⟨rfl,fun k v hit => ext.find k v (keepC.1 k v hit),fun k hit => (ext.table k).trans (keepC.2 k hit),
      ext.find _ _ fo,(fun j => ext.find _ _ (ct j)),ConLeche.Env.find?_cons_self ..⟩
  refine ⟨o,F,out,installed,o.stores family.single n installed.former installed.constructor installed.recursor,?_,
    ⟨isorts,?_⟩,coverR⟩
  · intro k hit
    obtain ⟨ci,lookup⟩ := Option.isSome_iff_exists.mp hit
    exact (m.normalize_agree k hit).trans ((agreeC k hit).trans
      (agreeR k (Option.isSome_iff_exists.mpr ⟨ci,keepC.1 k ci lookup⟩)))
  · rw [blocksR,blocksC,m.normalize_lfpBlocks]

end VLean.Core.Families
