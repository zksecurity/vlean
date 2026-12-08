import Proof.Families.PlainInstallation
import Proof.Families.DirectRecursiveCarrier
import Proof.Families.DirectRecursiveInstallRecursor

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

theorem DirectRecursiveMember.install {roles ann Γ b member} (family : DirectRecursiveMember roles ann Γ b member)
    (fixed : withColumns Γ b roles = Γ)
    (n : Names) (inj : Function.Injective n.constant) (idx : SingleIndices member)
    (types : ∀ e ∈ b.entries, Closed e.universes e.constant.type)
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
  obtain ⟨o,mC,l,minors,flags,atSort,block,elim,shape,_,_,certs,_,agreeC,blocksC,_,coverC,
    formerLeaf,mF,rows,leaves,read⟩ := family.carrierStage
    (types _ fe) cc m.normalize n inj ag m.normalize_offBase (cover.ofLfpBlocks m.normalize_lfpBlocks)
    (fresh _ fe) (ordinary _ fe) distinct idx.apart hcFresh ctorNames
  let EC := carrierEnv o n E
  let D := (BlockData.ofRun m.normalize.M (o.blockShape n) [[]]).toLfp
  have recD : D ∈ mC.lfpBlocks := blocksC ▸ List.mem_cons_self
  obtain ⟨_,_,ctors⟩ := o.carrierStages n family.single E roles ag owners fresh rolesNone inj idx
  obtain ⟨fo,ct,rprev⟩ := o.carrierLookups n inj idx E
  have vacant := rprev.trans (fresh _ re)
  have keepC := o.carrierKeeps n E family.single fresh
  have formed := family.replayType fixed mC ag owners closure keepC.1 rolesNone vacant ctors
  let ci := recursorInfo b member n
  let ER := EC.consC ci
  have bodies := family.closedRules (types _ re)
  obtain ⟨mR,agreeR,blocksR,coverR⟩ := family.installRecursor n l block minors flags elim shape certs
    (types _ re) bodies mC m.normalize.M mF.M ctors formed recD coverC rows read
    (Option.isSome_iff_exists.mpr ⟨_,fo⟩) ct vacant (ordinary _ re)
  have keepR := (EnvExtS.consC (c₀ := ci) mC.wf vacant).find
  have foR := keepR _ _ fo
  have ctR j := keepR _ _ (ct j)
  have atFormer := agreeR _ (Option.isSome_iff_exists.mpr ⟨_,fo⟩)
  have atCtor j := agreeR _ (Option.isSome_iff_exists.mpr ⟨_,ct j⟩)
  have projections (j : Fin member.ctors.length) : ProjectionRead m.normalize.M mR.M (o.blockShape n) j := by
    refine ⟨?_,?_⟩
    · intro d slot ψ ys len
      have refs : slot.1.type.constsResolve EC = true := by
        change (blkCtor (o.blockShape n) 0 j).1.type.constsResolve EC = true
        rw [o.ctorAt n j j.isLt]
        exact (mC.wf.consts _ (ConLeche.Env.find?_mem (ct j))).2.2.1
      unfold teleS
      rw [← evalTele_congr_M agreeR _ ConLeche.ρ₀ refs]
      exact read j ψ ys len
    · intro d notProp ψ ps ok zero
      change d.w ψ = 0 at zero
      have levelAt (φ) : d.w φ = (level (declarationNames n (familyFormals b.numUniverses)) l).eval φ := by
        change (o.blockShape n).resSort.eval φ = _
        rw [block]; rfl
      rcases elim with ⟨pos,_⟩ | ⟨iszero,_⟩
      · exact False.elim ((Nat.ne_of_gt (positiveEval (declarationNames n (familyFormals b.numUniverses)) ψ pos))
          ((levelAt ψ).symm.trans zero))
      · obtain ⟨η,nz⟩ := notProp
        exact False.elim (nz ((levelAt η).trans (zeroEval (declarationNames n (familyFormals b.numUniverses)) η iszero)))
  obtain ⟨F,out,records,same,blocks,cov,tbl,tables⟩ := o.finishTablesFromCarrier n family.noIndices (types _ fe) mR
    m.normalize.M (blocksR ▸ recD) coverR foR ctR (ordinary _ fe).1 (fun c hc => (ctorNames c hc).1)
    (atFormer.symm.trans formerLeaf) (fun j => (atCtor j).symm.trans (leaves j)) projections
  have found (k) : F.find? k = ER.find? k := by unfold ConLeche.Env.find?; rw [records]
  have installed : PlainInstallation o n E F := by
    refine ⟨?_,fun k v hit => (found k).trans (keepR k v (keepC.1 k v hit)),?_,
      (found _).trans foR,(fun j => (found _).trans (ctR j)),(found _).trans (ConLeche.Env.find?_cons_self ..),tbl⟩
    · rw [records]; rfl
    · intro k hit
      have ne : k ≠ n.constant member.former.index := by
        rintro rfl; rw [fresh _ fe] at hit; contradiction
      exact (tables k ne).trans (((EnvExtS.consC (c₀ := ci) mC.wf vacant).table k).trans (keepC.2 k hit))
  refine ⟨o,F,out,installed,o.stores family.single family.noIndices n installed.former installed.constructor installed.recursor,?_,?_,cov⟩
  · intro k hit
    obtain ⟨ci,lookup⟩ := Option.isSome_iff_exists.mp hit
    rw [same]
    exact (m.normalize_agree k hit).trans ((agreeC k hit).trans
      (agreeR k (Option.isSome_iff_exists.mpr ⟨ci,keepC.1 k ci lookup⟩)))
  · rw [blocks,blocksR,blocksC,m.normalize_lfpBlocks]

end VLean.Core.Families
