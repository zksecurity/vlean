import Proof.Families.SingleEntries
import Proof.TermAdmission.Publication

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model

theorem earlierAgreements {Γ : Context} {n : Names} {E F : ConLeche.Env}
    (prior : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (keep : ∀ k ci, E.find? k = some ci → F.find? k = some ci)
    (tables : ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k) :
    CoreSoundness.Agreements Γ.1 Γ.2 n F := by
  have stored {i} (typed : HasType Γ i) : (E.find? (n.constant i)).isSome = true := by
    obtain ⟨u,t,q,h⟩ := typed
    obtain ⟨ci,hit,_⟩ := prior.environment.typeLookup _ _ _ _ h
    exact Option.isSome_iff_exists.mpr ⟨_,hit⟩
  apply preserveAgreements prior
    ⟨fun _ _ _ _ h => stored (owners.constType _ _ _ _ h),fun _ _ _ h => stored (owners.constValue _ _ _ h),
      fun _ _ _ _ h => stored (owners.recData _ _ _ _ h),fun _ _ _ h => (owners.ctorOf _ _ _ h).imp stored stored,
      fun _ _ _ _ _ h => stored (owners.indData _ _ _ _ _ h),fun _ _ _ _ h => stored (owners.ctorData _ _ _ _ h),
      fun _ _ _ h => stored (owners.recK _ _ _ h),fun _ _ _ _ _ h => (owners.recItem _ _ _ _ _ h).imp stored stored⟩
  · intro i hit
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    exact (keep _ _ found).trans found.symm
  · exact fun _ h => tables _ h

theorem FormerOpening.carrierKeeps {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names)
    (E : ConLeche.Env) (one : b.members = [member])
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none) :
    let EC := carrierEnv o n E
    (∀ k ci, E.find? k = some ci → EC.find? k = some ci) ∧
    ∀ k, (E.find? k).isSome = true → EC.findTable? k = E.findTable? k := by
  intro EC
  have miss (k) (hit : (E.find? k).isSome = true) : EC.find? k = E.find? k := by
    have ne (ci) (hc : ci ∈ (ctorRecords o n).reverse) : ci.name ≠ k := by
      have atName := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp hc)
      rw [ctorRecordNames] at atName
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp atName
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
      have vacant := fresh _ (List.mem_append_left _ (List.mem_append_right _ (ctorEntryAt one hj)))
      rintro rfl
      rw [← eq,vacant] at hit
      contradiction
    have diff : (formerInfo o n).name ≠ k := by
      rintro rfl
      have absent := fresh _ (formerEntry one)
      change E.find? (formerInfo o n).name = none at absent
      rw [absent] at hit; contradiction
    change ((ctorRecords o n).reverse ++ (E.consC (formerInfo o n)).consts).find? _ = _
    rw [List.find?_append,List.find?_eq_none.mpr (fun x hx eq => ne x hx (beq_iff_eq.mp eq))]
    exact find?_consC_ne diff
  refine ⟨fun k ci hit => (miss k (by rw [hit]; rfl)).trans hit,?_⟩
  intro k hit
  simp only [ConLeche.Env.findTable?,miss k hit]; rfl

theorem FormerOpening.carrierStages {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (one : b.members = [member]) (E : ConLeche.Env) (roles : Roles)
    (prior : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (inj : Function.Injective n.constant) (idx : SingleIndices member) :
    let EC := carrierEnv o n E
    CoreSoundness.Agreements Γ.1 Γ.2 n EC ∧
    (let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n EC) ∧
    (let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n EC) := by
  intro EC
  have kept := o.carrierKeeps n E one fresh
  have ag := earlierAgreements prior owners kept.1 kept.2
  obtain ⟨fo,ct,_⟩ := o.carrierLookups n inj idx E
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
      exact ⟨_,fo,by simp [formerInfo,ConLeche.ConstantInfo.toConstantVal,Constant.translate,familyFormals],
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

end VLean.Core.Families
