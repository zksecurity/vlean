import Proof.AdmissionSoundness.FamilyRecord
import Proof.AdmissionSoundness.ProjectionTable
import ConLeche.Model.Inductives.BlockTables
import ConLeche.Model.Inductives.BlockPush

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The table of a one-constructor member in a positive universe. The actual
-- stored type supplies WD at every use site; the recorded fixed point gives
-- inversion of a member value and the eta and projection equations.
theorem installPlainTable {env E : ConLeche.Env} (m : EnvModel V env) (mC : EnvModel V E)
    (agree : AgreeOn env m.M mC.M) (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (ms : ConLeche.MemberShape) (one : p.members = [ms]) (params : p.nP = 0)
    (indices : ms.nIdx = 0) (single : ms.ctors = [blkCtor p 0 0]) (declared : ms.declared = ms.cvT)
    (formals : ms.cvT.levelParams = p.lps) (ctorFormals : (blkCtor p 0 0).1.levelParams = p.lps)
    (positive : ∀ φ, p.resSort.eval φ ≠ 0)
    (caps : ConLeche.IndCaps) (found : E.find? ms.cvT.name = some (.indInfo ms.cvT caps))
    (hit : E.find? (blkCtor p 0 0).1.name = some (.ctorInfo (blkCtor p 0 0).1 0 (blkCtor p 0 0).2 ms.cvT.name))
    (plainName : ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (plainCtor : ConLeche.reservedBasisNames.contains (blkCtor p 0 0).1.name = false)
    (recorded : (BlockData.ofRun m.M p isorts).toLfp ∈ mC.lfpBlocks)
    (formerLeaf : mC.M ms.cvT.name = (BlockData.ofRun m.M p isorts).formerLeaf 0)
    (ctorLeaf : mC.M (blkCtor p 0 0).1.name = ctorLeafAt (BlockData.ofRun m.M p isorts) 0 0)
    {ds : List ConLeche.Expr} (raw : (blkCtor p 0 0).1.type.stripPis (blkCtor p 0 0).2 =
      some (ds,.const ms.cvT.name (p.lps.map .param)))
    (closed : ∀ a ∈ ds, a.nestOcc [ms.cvT.name] 0 0 = false ∧ a.fvarsBelow 0 ∧ a.constsResolve env = true)
    {bs : Array ConLeche.Expr}
    (bodies : ConLeche.structProjBodies ms.cvT.name 0 (blkCtor p 0 0).2 (blkCtor p 0 0).1.type = some bs) :
    let t : ConLeche.ProjTable := ⟨ms.cvT.name,p.lps,0,(blkCtor p 0 0).1.name,(blkCtor p 0 0).2,bs⟩
    ConLeche.blockTables p p.members = some [t] ∧
    ∃ mT : EnvModel V (E.pushDelta [] [t]), mT.M = mC.M ∧ mT.lfpBlocks = mC.lfpBlocks ∧
      ∀ i, (E.pushDelta [] [t]).findProj? ms.cvT.name i = if i < t.numFields then some (t.entry i) else none := by
  let d := BlockData.ofRun m.M p isorts
  let ct := blkCtor p 0 0
  let t : ConLeche.ProjTable := ⟨ms.cvT.name,p.lps,0,ct.1.name,ct.2,bs⟩
  have K : 0 < p.k := by simp [ConLeche.BlockShape.k,one]
  have first : blkMem p 0 = ms := by simp [blkMem,one,List.getD]
  have only : d.nctors 0 = 1 := by change (blkMem p 0).ctors.length = 1; rw [first,single]; rfl
  have noIdx : d.nIdx 0 = 0 := by change (blkMem p 0).nIdx = 0; rw [first,indices]
  have names : p.memberNames = [ms.cvT.name] := by simp [ConLeche.BlockShape.memberNames,one]
  have crest := (plainCrest names params 0 0 raw (fun a ha => (closed a ha).1)).2.1
  have prop := mC.lfp_ok _ recorded
  have parent : (E.find? ms.cvT.name).isSome = true := by rw [found]; rfl
  have wf := mC.wf.consts _ (ConLeche.Env.find?_mem hit)
  have levels : ct.1.type.allLevelParamsDefined p.lps = true := ctorFormals ▸ wf.2.1
  have wfT : ConLeche.TableWF E t :=
    projectionTableWF bodies parent wf.1 levels wf.2.2.1 wf.2.2.2.1
  have struct : ms.structCtor? = some ct := by simp [ConLeche.MemberShape.structCtor?,single,indices,ct]
  refine ⟨?_,?_⟩
  · rw [one,ConLeche.blockTables,struct,declared,params]
    change (ConLeche.structProjBodies ms.cvT.name 0 ct.2 ct.1.type).bind _ = _
    rw [bodies]; rfl
  have header : ConLeche.TableHead E t := ⟨plainName,reservedBasisNames_str_rec' plainName,plainCtor,
    ⟨ms.cvT,caps,found,formals⟩,⟨ct.1,ms.cvT.name,hit,ctorFormals,by
      change (ct.1.type.stripPis (0 + ct.2)).isSome = true
      rw [Nat.zero_add,raw]; rfl⟩⟩
  have tow (φ : Name → Nat) : TowerOk (E.pushDelta [] [t]) mC.M φ := by
    let F (us : List ConLeche.Level) := StructFam.ofBlock prop.1 K only noIdx (lv φ us)
    have fam (us : List ConLeche.Level) (len : us.length = p.lps.length) :
        (F us).L = mC.M ms.cvT.name (lv φ us) ∧ (F us).K = mC.M ct.1.name (lv φ us) ∧
        CtorTele (F us) mC.M φ (ct.1.type.instantiateLevelParams p.lps us) := by
      refine ⟨by rw [formerLeaf]; rfl,?_,?_⟩
      · change d.ctorLeaf 0 0 _ = mC.M (blkCtor p 0 0).1.name _
        rw [ctorLeaf]; symm
        exact ite_eq_left (show (lv φ us).length = d.lps.length by change (lv φ us).length = p.lps.length; simpa [lv] using len)
      · intro ys hy
        let ψ := ConLeche.Level.assign p.lps (lv φ us)
        let hs := d.toLfp.holes ψ [] (d.toLfp.carrier ψ [])
        have fields := sharedDomains agree ψ (crestVal [] hs) ConLeche.σ₀ crest raw
          (fun a ha => (closed a ha).2) ConLeche.ρ₀
        change d.fields ψ 0 0 [] hs = teleS mC.M ψ ct.2 ct.1.type at fields
        have n : (F us).nP = 0 := params
        have nk : ys.length = ct.2 := by rw [n,Nat.zero_add] at hy; exact hy
        rw [show ys.take (F us).nP = [] by rw [n]; rfl,
          show ys.drop (F us).nP = ys by rw [n]; rfl,nk,teleS_instLevels_assign len levels,← fields]
        exact ⟨fun h => ⟨FitsS_nil_of_len_zero _ n,h⟩,And.right⟩
    have hdr : ∃ cvT capsT, E.find? ms.cvT.name = some (.indInfo cvT capsT) ∧ cvT.levelParams = p.lps :=
      ⟨ms.cvT,caps,found,formals⟩
    apply TowerOk.pushTable (mC.laws.tower_ok φ)
    · apply towerTableLawS_of hdr
      intro us len
      have ⟨lhs,rhs,tele⟩ := fam us len
      refine ⟨F us,lhs,rhs,params,rfl,?_⟩
      intro cvC nPc nFc iT hf
      rw [hit] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      rw [ctorFormals]; exact tele
    · intro i hi
      apply towerEntryLawS_of rfl rfl hi hdr hit ctorFormals
      intro us len
      have ⟨lhs,rhs,tele⟩ := fam us len
      have wd := (mC.const_at hit (us := us) (by change us.length = ct.1.levelParams.length; rw [ctorFormals]; exact len) φ ConLeche.σ₀ ConLeche.ρ₀).1.1
      refine ⟨F us,lhs,rhs,params,rfl,by rw [ctorFormals]; exact tele,?_,?_⟩
      · intro ts fs hp hf hw
        rw [show (t.entry i).body = bs.toList.getD i default from array_getD_toList _ _ _]
        have hb : ConLeche.structProjBodies ms.cvT.name (F us).nP (F us).nF ct.1.type = some bs := by
          change ConLeche.structProjBodies ms.cvT.name p.nP ct.2 ct.1.type = some bs
          rw [params]; exact bodies
        exact structEntry_hpos (F us) hb wf.2.2.2.1 tele (ctorFormals ▸ wd) hi ts fs hp hf hw
      · intro zero
        exact False.elim (positive _ zero)
  obtain ⟨mT,agreeT,records⟩ := mC.pushTables (Q := [t]) (mC.wf.pushTable wfT)
    (fun t' h => List.mem_singleton.mp h ▸ header) tow
  exact ⟨mT,agreeT,records,pushedProjection parent⟩

end VLean.AdmissionSoundness
