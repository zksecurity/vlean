import Proof.Families.RecursiveCarrierStage
import Proof.Families.RecursiveRecursorRecord
import Proof.Families.StoredMembers
import Proof.Families.CarrierAgreements
import Proof.Families.StageAgreements

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

def RecursiveFrame.formerInfo {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member) (n : Names) :
    ConLeche.ConstantInfo :=
  .indInfo (member.former.translate n (familyFormals b.numUniverses))
    (ConLeche.blockCapsAt (o.shape n) 0 b.recursive)

def RecursiveFrame.carrierEnv {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (E : ConLeche.Env) : ConLeche.Env :=
  ⟨(o.ctorRecords n).reverse ++ (E.consC (o.formerInfo n)).consts,E.tables⟩

theorem RecursiveFrame.ctorRecordNames {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member) (n : Names) :
    (o.ctorRecords n).map (·.name) = member.ctors.map (fun c => n.constant c.index) := by
  apply List.ext_getElem
  · simp [RecursiveFrame.ctorRecords]
  · intro j hj hk
    have bound : j < member.ctors.length := by simpa [RecursiveFrame.ctorRecords] using hj
    simpa [RecursiveFrame.ctorRecords,singleCtor,ConLeche.ConstantInfo.name,ConLeche.ConstantInfo.toConstantVal,Constant.translate] using
      congrArg (·.1.name) (o.ctorAt n ⟨j,bound⟩)

theorem RecursiveFrame.stores {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (one : b.members = [member]) (n : Names) {E : ConLeche.Env}
    (former : E.find? (n.constant member.former.index) = some (o.formerInfo n))
    (constructor : ∀ j : Fin member.ctors.length, E.find? (n.constant member.ctors[j].index) = some (.ctorInfo
      (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
      (n.constant member.former.index)))
    (recFound : E.find? (n.constant member.recursor.index) = some (recursiveRecursorInfo b member n)) :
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
    simp [recursiveRecursorInfo,blockRule,List.map_map,Function.comp_def,Constant.translate,ConLeche.ConstantInfo.toConstantVal]

theorem RecursiveFrame.carrierKeeps {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member) (n : Names)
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

theorem RecursiveFrame.carrierStages {ann Γ b member roles} (o : RecursiveFrame roles ann Γ b member)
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
      exact ⟨_,fo,by simp [RecursiveFrame.formerInfo,ConLeche.ConstantInfo.toConstantVal,Constant.translate,familyFormals],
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


/-- The declarations computed from one checked recursive family, with any
number of indices. -/
structure RecursiveInstallation {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (n : Names) (E F : ConLeche.Env) : Prop where
  records : F.consts = (recursiveRecursorInfo b member n :: (o.ctorRecords n).reverse) ++ (o.formerInfo n) :: E.consts
  previous : ∀ k ci, E.find? k = some ci → F.find? k = some ci
  tables : ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k
  former : F.find? (n.constant member.former.index) = some (o.formerInfo n)
  constructor : ∀ j : Fin member.ctors.length, F.find? (n.constant member.ctors[j].index) = some (.ctorInfo
    (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
    (n.constant member.former.index))
  recursor : F.find? (n.constant member.recursor.index) = some (recursiveRecursorInfo b member n)

end VLean.Core.Families
