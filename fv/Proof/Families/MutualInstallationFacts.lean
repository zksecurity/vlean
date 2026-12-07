import Proof.Families.MutualCarrierFacts
import Proof.Families.MutualCandidateTelescope
import Proof.Families.MutualEntries
import Proof.Families.MutualBlock
import Proof.Families.StoredMembers

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-! The declarations a mutual family publishes: every former, then every
constructor, then every recursor, each group consed in order on top of the
earlier environment. -/

/-- The recursor entries contain exactly the members' recursors, in order. -/
theorem Block.recursorMap {α : Type _} (b : Block) (f : Constant → α) :
    b.recursors.map (fun e => f e.constant) = b.members.map (fun m => f m.recursor) := by
  unfold Block.recursors
  conv => rhs; rw [← List.zipIdx_map_fst 0 b.members]
  simp only [List.map_map]
  rfl

theorem Block.recursorIndicesDistinct (b : Block)
    (distinct : (b.entries.map (·.constant.index)).Nodup) :
    (b.members.map (·.recursor.index)).Nodup := by
  simp only [Block.entries,List.map_append,List.nodup_append] at distinct
  have recursor := distinct.2.1
  rwa [b.recursorMap (·.index)] at recursor

theorem Block.recursorNamesDistinct (b : Block) (n : Names) (injective : Function.Injective n.constant)
    (distinct : (b.entries.map (·.constant.index)).Nodup) :
    (b.members.map fun member => n.constant member.recursor.index).Nodup := by
  have names : ((b.members.map (·.recursor.index)).map n.constant).Nodup :=
    (b.recursorIndicesDistinct distinct).map n.constant (fun _ _ ne eq => ne (injective eq))
  simpa only [List.map_map,Function.comp_def] using names

/-- Every former record of the block, in member order. -/
def MutualFamily.formerRecords {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names) :
    List ConLeche.ConstantInfo :=
  (mutualDeclared b n).zipIdx.map fun (cv,i) => .indInfo cv (ConLeche.blockCapsAt (family.shape n) i b.recursive)

/-- Every constructor record of the block, member by member. -/
def MutualFamily.ctorRecords {roles ann Γ b L} (family : MutualFamily roles ann Γ b L) (n : Names) :
    List ConLeche.ConstantInfo :=
  (mutualSlots (family.shape n)).map (mutualCtor (family.shape n))

theorem consBlockInds_eq (p : ConLeche.BlockShape) (isRec : Bool) :
    ∀ (cvs : List ConLeche.ConstantVal) (i : Nat) (E : ConLeche.Env),
      ConLeche.consBlockInds p isRec cvs i E =
        ⟨((cvs.zipIdx i).map fun (cv,k) => .indInfo cv (ConLeche.blockCapsAt p k isRec)).reverse ++ E.consts,E.tables⟩
  | [], _, ⟨_,_⟩ => rfl
  | cv :: cvs, i, E => by
    rw [ConLeche.consBlockInds,consBlockInds_eq p isRec cvs (i+1)]
    simp [List.zipIdx_cons]

theorem MutualFamily.carrierEnv_eq {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (E : ConLeche.Env) :
    family.carrierEnv n E =
      ⟨(family.ctorRecords n).reverse ++ (family.formerRecords n).reverse ++ E.consts,E.tables⟩ := by
  unfold MutualFamily.carrierEnv
  dsimp only
  rw [consBlockInds_eq]
  simp [MutualFamily.ctorRecords,MutualFamily.formerRecords]

/-- The declarations computed from one checked mutual family. -/
structure MutualInstallation {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (E F : ConLeche.Env) : Prop where
  records : F.consts = (mutualRecursorInfos b n).reverse ++ (family.ctorRecords n).reverse ++
    (family.formerRecords n).reverse ++ E.consts
  previous : ∀ k ci, E.find? k = some ci → F.find? k = some ci
  tables : ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k
  formers : ∀ i : Fin b.members.length, F.find? (n.constant b.members[i].former.index) = some
    (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
      (ConLeche.blockCapsAt (family.shape n) i b.recursive))
  ctors : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
    F.find? (n.constant b.members[i].ctors[j].index) = some
      (.ctorInfo (b.members[i].ctors[j].translate n (familyFormals b.numUniverses))
        b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index))
  recursors : ∀ i : Fin b.members.length,
    F.find? (n.constant b.members[i].recursor.index) = some (recursiveRecursorInfo b b.members[i] n)

/-- The carrier stage followed by every recursor record at once is the
family's installation. -/
theorem MutualFamily.installation {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (injective : Function.Injective n.constant) (E : ConLeche.Env)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (formers : ∀ i : Fin b.members.length, (family.carrierEnv n E).find? (n.constant b.members[i].former.index) =
      some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
        (ConLeche.blockCapsAt (family.shape n) i b.recursive)))
    (ctors : ∀ (i : Fin b.members.length) (j : Fin b.members[i].ctors.length),
      (family.carrierEnv n E).find? (n.constant b.members[i].ctors[j].index) = some
        (.ctorInfo (b.members[i].ctors[j].translate n (familyFormals b.numUniverses))
          b.numParams b.members[i].ctors[j].numFields (n.constant b.members[i].former.index))) :
    MutualInstallation family n E (mutualRecursorEnv (family.carrierEnv n E) b n) := by
  let EC := family.carrierEnv n E
  have kept := family.carrierKeeps n E fresh
  have vacant : ∀ c ∈ mutualRecursorInfos b n, EC.find? c.name = none := by
    intro c hc
    obtain ⟨member,hm,rfl⟩ := List.mem_map.mp hc
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
    exact family.carrierRecursorVacant n injective E indexNames fresh ⟨i,hi⟩
  have old {k ci} (h : EC.find? k = some ci) : (mutualRecursorEnv EC b n).find? k = some ci :=
    consRecords_old vacant h
  refine ⟨?_,fun k ci h => old (kept.1 k ci h),?_,fun i => old (formers i),fun i j => old (ctors i j),
    mutualRecursorEnv_find EC b n (b.recursorNamesDistinct n injective indexNames)⟩
  · unfold mutualRecursorEnv
    rw [consRecords_eq,family.carrierEnv_eq]
    simp
  · intro k hit
    rw [← kept.2 k hit]
    obtain ⟨ci,found⟩ := Option.isSome_iff_exists.mp hit
    have inC := kept.1 k ci found
    unfold ConLeche.Env.findTable?
    rw [old inC,inC]
    unfold mutualRecursorEnv
    rw [consRecords_tables]

/-- An installed mutual family is stored as the published family. -/
theorem MutualInstallation.stores {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E F : ConLeche.Env} (inst : MutualInstallation family n E F) : StoresFamily n F b := by
  intro e he
  have arity : (familyFormals b.numUniverses).length = b.numUniverses := by simp [familyFormals]
  unfold Block.entries at he
  rcases List.mem_append.mp he with fc | hr
  · rcases List.mem_append.mp fc with hf | hc
    · obtain ⟨⟨member,i⟩,hm,rfl⟩ := List.mem_map.mp hf
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
      have atMember := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort ⟨i,hi⟩
      refine ⟨_,inst.formers ⟨i,hi⟩,familyFormalsDistinct _,arity,rfl,rfl,b.members[i],
        List.getElem?_eq_getElem hi,?_,?_,?_,?_,?_⟩
      · rw [blockCapsAt_all]
        exact mutualBlock_memberNames b n (family.normalized n) (family.shape n).resSort
      · exact (blockCapsAt_tele ..).1
      · rw [(blockCapsAt_tele ..).2]
        change (blkMem (mutualBlock b n (family.normalized n) (family.shape n).resSort) i).nIdx = _
        rw [atMember]; rfl
      · exact mutualBlock_eta b n (family.normalized n) (family.shape n).resSort ⟨i,hi⟩
      · rw [blockCapsAt_ctors]
        change (blkMem (mutualBlock b n (family.normalized n) (family.shape n).resSort) i).ctors.map _ = _
        rw [atMember]
        simp [List.map_map,Constant.translate,Function.comp_def]
    · obtain ⟨⟨member,i⟩,hm,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
      obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp hc
      obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hj)
      exact ⟨_,inst.ctors ⟨i,hi⟩ ⟨j,bound⟩,familyFormalsDistinct _,arity,rfl,rfl,b.members[i],b.members[i].ctors[j],
        List.getElem?_eq_getElem hi,List.getElem?_eq_getElem bound,rfl,rfl,rfl⟩
  · obtain ⟨⟨member,i⟩,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    refine ⟨_,inst.recursors ⟨i,hi⟩,b.recDistinct,b.recArity,rfl,rfl,b.members[i],List.getElem?_eq_getElem hi,
      rfl,rfl,rfl,?_⟩
    simp [recursiveRecursorInfo,blockRule,List.map_map,Function.comp_def,Constant.translate,
      ConLeche.ConstantInfo.toConstantVal]

/-- Type agreements at every stage of an installed family, the recursors
included. -/
theorem MutualInstallation.agreements {roles ann Γ b L} {family : MutualFamily roles ann Γ b L}
    {n : Names} {E F : ConLeche.Env} (inst : MutualInstallation family n E F)
    (prior : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    CoreSoundness.Agreements Γ.1 Γ.2 n F ∧
    (let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n F) ∧
    (let G := withTypes Γ b roles (b.formers ++ b.constructors); CoreSoundness.Agreements G.1 G.2 n F) ∧
    (let G := withTypes Γ b roles b.entries; CoreSoundness.Agreements G.1 G.2 n F) := by
  obtain ⟨ag,formers,ctors⟩ := family.carrierAgreements n prior owners inst.previous inst.tables fresh ordinary
    inst.formers inst.ctors
  refine ⟨ag,formers,ctors,?_⟩
  have freshIndex (e) (he : e ∈ b.entries) : Admission.Fresh Γ e.constant.index := by
    intro u t q pub
    obtain ⟨_,hit,_⟩ := prior.environment.typeLookup _ _ _ _ pub
    rw [fresh e he] at hit; contradiction
  apply stagedAgreements ag owners (fun _ => id) freshIndex ordinary
  intro e he
  have arity : (familyFormals b.numUniverses).length = b.numUniverses := by simp [familyFormals]
  unfold Block.entries at he
  rcases List.mem_append.mp he with fc | hr
  · rcases List.mem_append.mp fc with hf | hc
    · obtain ⟨⟨member,i⟩,hm,rfl⟩ := List.mem_map.mp hf
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
      exact ⟨_,inst.formers ⟨i,hi⟩,arity,familyFormalsDistinct _,rfl⟩
    · obtain ⟨⟨member,i⟩,hm,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
      obtain ⟨⟨c,j⟩,hj,rfl⟩ := List.mem_map.mp hc
      obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hj)
      exact ⟨_,inst.ctors ⟨i,hi⟩ ⟨j,bound⟩,arity,familyFormalsDistinct _,rfl⟩
  · obtain ⟨⟨member,i⟩,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hm)
    exact ⟨_,inst.recursors ⟨i,hi⟩,b.recArity,b.recDistinct,rfl⟩

/-! ## Recursor names are never reserved -/

/-- No reserved recursor name ends in `rec`: the literal-guard names, the
certified `Nat` operations and `Bool` with its constructors all end in
other components. -/
theorem reservedRecName_rec (p : ConLeche.Name) : ConLeche.reservedRecName (.str p "rec") = false := by
  simp [ConLeche.reservedRecName,ConLeche.litGuardNames,ConLeche.natOpNames,ConLeche.natDivModNames,
    ConLeche.boolName,ConLeche.boolTrueName,ConLeche.boolFalseName,ConLeche.natName,ConLeche.natZeroName,
    ConLeche.natSuccName,ConLeche.stringName,ConLeche.stringOfListName,ConLeche.listName,ConLeche.listNilName,
    ConLeche.listConsName,ConLeche.charName,ConLeche.charOfNatName,ConLeche.natPredName,ConLeche.natAddName,
    ConLeche.natSubName,ConLeche.natMulName,ConLeche.natPowName,ConLeche.natBeqName,ConLeche.natBleName,
    ConLeche.natDivName,ConLeche.natModName,ConLeche.natGcdName,ConLeche.natLandName,ConLeche.natLorName,
    ConLeche.natXorName,ConLeche.natShiftLeftName,ConLeche.natShiftRightName]

/-- In particular a `rec`-suffixed name is none of `Bool`, `Bool.true`, `Bool.false`. -/
theorem rec_ne_bool (p : ConLeche.Name) :
    ConLeche.Name.str p "rec" ≠ ConLeche.boolName ∧ ConLeche.Name.str p "rec" ≠ ConLeche.boolTrueName ∧
      ConLeche.Name.str p "rec" ≠ ConLeche.boolFalseName := by
  simp [ConLeche.boolName,ConLeche.boolTrueName,ConLeche.boolFalseName]

/-- Every member's recursor name is unreserved once each is `rec`-suffixed. -/
theorem recursorNamesUnreserved {b : Block} {n : Names}
    (suffix : ∀ member ∈ b.members, ∃ p, n.constant member.recursor.index = .str p "rec") :
    ∀ member ∈ b.members, ConLeche.reservedRecName (n.constant member.recursor.index) = false := by
  intro member hm
  obtain ⟨p,eq⟩ := suffix member hm
  rw [eq]; exact reservedRecName_rec p

end VLean.Core.Families
