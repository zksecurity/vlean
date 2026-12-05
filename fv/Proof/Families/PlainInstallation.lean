import Proof.Families.InstallRecursor
import Proof.Families.FinishTables
import Proof.Families.StageReplays

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

/-- The declarations and tables computed from one checked family. These
lookups are usable in the core agreements even when an older environment
already contains auxiliary declarations. -/
structure PlainInstallation {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (E F : ConLeche.Env) : Prop where
  records : F.consts = (recursorInfo b member n :: (ctorRecords o n).reverse) ++ formerInfo o n :: E.consts
  previous : ∀ k ci, E.find? k = some ci → F.find? k = some ci
  tables : ∀ k, (E.find? k).isSome = true → F.findTable? k = E.findTable? k
  former : F.find? (n.constant member.former.index) = some (formerInfo o n)
  constructor : ∀ j : Fin member.ctors.length, F.find? (n.constant member.ctors[j].index) = some (.ctorInfo
    (member.ctors[j].translate n (familyFormals b.numUniverses)) b.numParams member.ctors[j].numFields
    (n.constant member.former.index))
  recursor : F.find? (n.constant member.recursor.index) = some (recursorInfo b member n)
  projections : HasStructureTable n F b member

theorem PlainMember.install {roles ann Γ b member} (family : PlainMember roles ann Γ b member)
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
    ∃ (o : FormerOpening ann Γ b member) (F : ConLeche.Env) (out : EnvModel V F),
      PlainInstallation o n E F ∧ StoresFamily n F b ∧ AgreeOn E m.M out.M ∧
      out.lfpBlocks = (BlockData.ofRun m.normalize.M (o.blockShape n) [[]]).toLfp :: m.lfpBlocks ∧
      LfpCover out [] := by
  have freshIndices (e) (mem : e ∈ b.entries) : Admission.Fresh Γ e.constant.index := by
    intro u t q hit
    obtain ⟨ci,found,_⟩ := ag.environment.typeLookup _ _ _ _ hit
    rw [fresh e mem] at found
    contradiction
  obtain ⟨o,r,h⟩ := family.openRecursor (family.replayFormer fixed
    (types _ (formerEntry family.single)) m ag owners closure fresh rolesNone)
  let EC := carrierEnv o n E
  let D := (BlockData.ofRun m.normalize.M (o.blockShape n) [[]]).toLfp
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
  obtain ⟨mC,agreeC,blocksC,_,coverC,formerLeaf,leaves⟩ := family.carrierStage o h.certifies
    (types _ fe) cc m.normalize n inj ag owners closure m.normalize_offBase (cover.ofLfpBlocks m.normalize_lfpBlocks)
    (fresh _ fe) freshIndices rolesNone (ordinary _ fe) distinct idx.apart hcFresh ctorNames
  have recD : D ∈ mC.lfpBlocks := blocksC ▸ List.mem_cons_self
  obtain ⟨old,formers,ctors⟩ := o.carrierStages n family.single E roles ag owners fresh rolesNone inj idx
  obtain ⟨fo,ct,rprev⟩ := o.carrierLookups n inj idx E
  have vacant := rprev.trans (fresh _ re)
  have keepC := o.carrierKeeps n E family.single fresh
  have formed := h.replayType family.single fixed mC ag owners closure keepC.1 rolesNone vacant ctors
  let ci := recursorInfo b member n
  let ER := EC.consC ci
  obtain ⟨mR,agreeR,blocksR,coverR⟩ := h.installRecursor family n inj (types _ fe) cc (types _ re) bodies mC
    m.normalize.M old formers ctors formed recD coverC (fun j => (leaves j).2) ct vacant (ordinary _ re)
  have keepR := (EnvExtS.consC (c₀ := ci) mC.wf vacant).find
  have foR := keepR _ _ fo
  have ctR j := keepR _ _ (ct j)
  have atFormer := agreeR _ (Option.isSome_iff_exists.mpr ⟨_,fo⟩)
  have atCtor j := agreeR _ (Option.isSome_iff_exists.mpr ⟨_,ct j⟩)
  obtain ⟨F,out,records,same,blocks,cov,tbl,tables⟩ := o.finishTables n family.indexFree (types _ fe) mR
    m.normalize.M (blocksR ▸ recD) coverR foR ctR (ordinary _ fe).1 (fun c hc => (ctorNames c hc).1)
    (atFormer.symm.trans formerLeaf) (fun j => (atCtor j).symm.trans (leaves j).1)
    (fun j => CarrierRead.afterCons mC mR agreeR j (leaves j).2 (ct j))
  have found (k) : F.find? k = ER.find? k := by unfold ConLeche.Env.find?; rw [records]
  have installed : PlainInstallation o n E F := by
    refine ⟨?_,fun k v hit => (found k).trans (keepR k v (keepC.1 k v hit)),?_,
      (found _).trans foR,(fun j => (found _).trans (ctR j)),(found _).trans (ConLeche.Env.find?_cons_self ..),tbl⟩
    · rw [records]; rfl
    · intro k hit
      have ne : k ≠ n.constant member.former.index := by
        rintro rfl; rw [fresh _ fe] at hit; contradiction
      exact (tables k ne).trans (((EnvExtS.consC (c₀ := ci) mC.wf vacant).table k).trans (keepC.2 k hit))
  refine ⟨o,F,out,installed,o.stores family.single family.indexFree n installed.former installed.constructor installed.recursor,?_,?_,cov⟩
  · intro k hit
    obtain ⟨ci,lookup⟩ := Option.isSome_iff_exists.mp hit
    rw [same]
    exact (m.normalize_agree k hit).trans ((agreeC k hit).trans
      (agreeR k (Option.isSome_iff_exists.mpr ⟨ci,keepC.1 k ci lookup⟩)))
  · rw [blocks,blocksR,blocksC,m.normalize_lfpBlocks]

end VLean.Core.Families
