import Proof.AdmissionSoundness.PlainCrest
import Proof.AdmissionSoundness.ConstructorStage

set_option autoImplicit false
namespace VLean.AdmissionSoundness
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The hypotheses describe stored syntax and the leaves installed at the
-- previous two stages. The fixed-point record and its ownership are built
-- here, including the read-back law for each stored constructor.
theorem recordPlainFamily {env envC : ConLeche.Env} (m : EnvModel V env) (mC : EnvModel V envC)
    (agree : AgreeOn env m.M mC.M) (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (ms : ConLeche.MemberShape) (one : p.members = [ms]) (params : p.nP = 0)
    (indices : ms.nIdx = 0) (formals : ms.cvT.levelParams = p.lps) (nd : p.lps.Nodup)
    (u : ConLeche.Level) (formerType : ms.cvT.type = .sort u)
    (levelEq : ∀ φ, u.eval φ = p.resSort.eval φ)
    (caps : ConLeche.IndCaps) (capsTele : caps.nparams = 0 ∧ caps.nIdx = 0)
    (capsAll : caps.all = [ms.cvT.name]) (capsCtors : caps.ctors = ms.ctors.map (·.1.name))
    (distinct : (ms.ctors.map (·.1.name)).Nodup)
    (found : envC.find? ms.cvT.name = some (.indInfo ms.cvT caps))
    (ctors : ∀ j, j < ms.ctors.length → let ct := blkCtor p 0 j
      envC.find? ct.1.name = some (.ctorInfo ct.1 0 ct.2 ms.cvT.name) ∧ ct.1.levelParams = p.lps ∧
      ∃ ds, ct.1.type.stripPis ct.2 = some (ds,.const ms.cvT.name (p.lps.map .param)) ∧
        ∀ a ∈ ds, a.nestOcc [ms.cvT.name] 0 0 = false ∧ a.fvarsBelow 0 ∧ a.constsResolve env = true)
    (formerLeaf : mC.M ms.cvT.name = (BlockData.ofRun m.M p isorts).formerLeaf 0)
    (ctorLeaves : ∀ j, j < ms.ctors.length →
      mC.M (blkCtor p 0 j).1.name = ctorLeafAt (BlockData.ofRun m.M p isorts) 0 j)
    (small : ∀ (φ : Name → Nat) (ps : List V), FitsS ((BlockData.ofRun m.M p isorts).params φ) ps →
      p.resSort.eval φ ≠ 0 → ∀ j, j < ms.ctors.length → ∀ hs,
      TeleIn (p.resSort.eval φ) ((BlockData.ofRun m.M p isorts).fields φ 0 j ps hs))
    (cover : LfpCover mC [ms.cvT.name]) :
    let d := BlockData.ofRun m.M p isorts
    ∃ m' : EnvModel V envC, m'.M = mC.M ∧ m'.lfpBlocks = d.toLfp :: mC.lfpBlocks ∧
      LfpCover m' [] := by
  let d := BlockData.ofRun m.M p isorts
  have K : p.k = 1 := by simp [ConLeche.BlockShape.k,one]
  have first : blkMem p 0 = ms := by simp [blkMem,one,List.getD]
  have names : p.memberNames = [ms.cvT.name] := by simp [ConLeche.BlockShape.memberNames,one]
  have atZero (c : Nat) (hc : c < p.k) : c = 0 := by omega
  have memName : d.toLfp.member 0 = ms.cvT.name := by
    change p.memberNames.getD 0 .anonymous = _
    rw [names]; rfl
  have formerWF := mC.wf.consts _ (List.mem_of_find?_eq_some found)
  have fLevels : ms.cvT.type.allLevelParamsDefined p.lps = true := formals ▸ formerWF.2.1
  have resultLocal (φ ψ : Name → Nat) (h : ∀ v ∈ p.lps, φ v = ψ v) :
      p.resSort.eval φ = p.resSort.eval ψ := by
    rw [← levelEq,← levelEq]
    rw [formerType] at fLevels
    exact ConLeche.Level.eval_ext fLevels h
  have checkC (j : Nat) (hj : j < ms.ctors.length) := ctors j hj
  have shape (j : Nat) (hj : j < ms.ctors.length) :
      ∃ ds, (blkCtor p 0 j).1.type.stripPis (blkCtor p 0 j).2 =
        some (ds,.const ms.cvT.name (p.lps.map .param)) ∧
        (blkCrest p 0 j).stripPis (blkCtor p 0 j).2 = some (ds,.fvar 0 (.sort .zero)) ∧
        (blkCrest p 0 j).nestOcc [ms.cvT.name] 0 0 = false ∧
        blkIdxArgs p 0 j = [] ∧ ∀ a ∈ ds, a.fvarsBelow 0 ∧ a.constsResolve env = true := by
    obtain ⟨ds,raw,dom⟩ := (checkC j hj).2.2
    have ⟨_,crest,clear,idx⟩ := plainCrest names params 0 j raw (fun a ha => (dom a ha).1)
    exact ⟨ds,raw,crest,clear,idx,fun a ha => (dom a ha).2⟩
  have indexFree (c : Nat) (hc : c < p.k) : (blkMem p c).nIdx = 0 := by
    rw [atZero c hc,first,indices]
  have result (c : Nat) (hc : c < p.k) (j : Nat) (hj : j < (blkMem p c).ctors.length) :
      blkIdxArgs p c j = [] := by
    obtain rfl := atZero c hc
    exact (shape j (first ▸ hj)).choose_spec.2.2.2.1
  have fit := nonrecursiveFitAcc m.M p isorts indexFree result (by
    intro c hc j hj
    obtain rfl := atZero c hc
    obtain ⟨ds,_,st,_,_,dom⟩ := shape j (first ▸ hj)
    exact ⟨ds,_,st,fun a ha => params ▸ (dom a ha).1⟩)
  have cLevels (c j : Nat) : (blkCrest p c j).allLevelParamsDefined p.lps = true := by
    have raw : (blkCtor p c j).1.type.allLevelParamsDefined p.lps = true := by
      by_cases h : c < p.k ∧ j < (blkMem p c).ctors.length
      · obtain rfl := atZero c h.1
        obtain ⟨hit,levelNames,_⟩ := checkC j (first ▸ h.2)
        exact levelNames ▸ (mC.wf.consts _ (List.mem_of_find?_eq_some hit)).2.1
      · rw [blkCtor_out h]; rfl
    unfold blkCrest
    cases h : ConLeche.nestCanonCrest .. with
    | none => rfl
    | some a => exact nestCanonCrest_allLevelParamsDefined raw h
  have localLv : d.LvLocal := by
    apply ofStored_lvLocal resultLocal (ofRun_u_local p isorts)
    · intro c
      by_cases hc : c < p.k
      · rw [atZero c hc,first]; exact fLevels
      · unfold blkMem
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hc)]; rfl
    · exact cLevels
    · intro c j a ha
      exact ConLeche.allLevelParamsDefined_getAppArgs
        (piBody_allLevelParamsDefined _ (cLevels c j)) a ha
  have clause : LfpClause mC.M d.toLfp := by
    apply BlockData.lfpClause localLv
    · intro c hc
      rw [atZero c hc,memName,formerLeaf]
    · intro c hc j hj vals hl
      obtain rfl := atZero c hc
      change j < (blkMem p 0).ctors.length at hj
      change mC.M (blkCtor p 0 j).1.name vals = _
      rw [ctorLeaves j (first ▸ hj)]
      exact ite_eq_left hl
    · exact fun ψ ps hp => (fit ψ ps hp).1
    · exact fun ψ ps hp => ⟨empty,fun _ => empty_mem_tg _,(fit ψ ps hp).2.1⟩
    · intro c hc ψ ps
      rw [atZero c hc]; rfl
    · exact fun ψ ps hp c hc j hj fs _ => (fit ψ ps hp).2.2 c hc j hj _ fs
    · intro ψ ps hp hw X _ c hc j hj
      obtain rfl := atZero c hc
      exact small ψ ps hp hw j (first ▸ hj) _
  have fStrip : ms.cvT.type.stripPis (p.nP + ms.nIdx) = some ([],.sort u) := by
    rw [params,indices,formerType]; rfl
  have ok : LfpOk envC mC.M d.toLfp := by
    refine BlockData.ofStored_lfpOk (AgreeOn.agreeOff agree) clause (by rw [names,K]; rfl) ?_ resultLocal ?_ ?_ ?_
    · intro c hc
      obtain rfl := atZero c hc
      rw [first,names]
      refine ⟨ms.cvT,caps,found,fun _ => rfl,?_,formals,by rw [params,indices,capsTele.1,capsTele.2],
        by rw [fStrip]; rfl,⟨u,(stripPis_snd_eq_piBody _ fStrip).symm,levelEq⟩,?_⟩
      · intro ψ; rw [formerType]; rfl
      · intro ψ zero
        rw [ConLeche.formerZ_of_stripPis fStrip,ConLeche.PropWhen.zeronessOf_sound,levelEq,zero]; rfl
    · intro c hc j hj
      obtain rfl := atZero c hc
      have hj' : j < ms.ctors.length := first ▸ hj
      obtain ⟨foundC,lp,_⟩ := checkC j hj'
      obtain ⟨ds,raw,st,occ,idx,dom⟩ := shape j hj'
      have abs : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP (blkCtor p 0 j).1.type =
          some (blkCrest p 0 j) := by
        unfold blkCrest
        rw [params]; rfl
      refine ⟨(blkCtor p 0 j).1,ms.cvT.name,.sort .zero,params ▸ foundC,
        (mC.wf.consts _ (List.mem_of_find?_eq_some foundC)).1,lp,?_,lp ▸ abs,names ▸ occ,
        by rw [st]; rfl,?_,stripResolves st (fun a ha => (dom a ha).2) rfl,by rw [idx]; simp,ds,[],?_⟩
      · intro ψ ps hp _
        have eq := hp.length_eq
        rw [params] at eq
        rw [List.eq_nil_of_length_eq_zero eq]
        exact FitsS_nil_of_len_zero _ params
      · rw [← stripPis_snd_eq_piBody _ st,params,idx]; rfl
      · rw [params,Nat.zero_add,lp,names]; exact raw
    · intro c hc j hj cv parent hf ψ ps hp
      have eq := hp.length_eq
      change ps.length = p.nP at eq
      rw [params] at eq
      rw [List.eq_nil_of_length_eq_zero eq]
      exact FitsS_nil_of_len_zero _ params
    · intro c hc j hj cv parent hf ψ ps fs hp hfs
      obtain rfl := atZero c hc
      have hj' : j < ms.ctors.length := first ▸ hj
      have foundC := (checkC j hj').1
      change envC.find? (blkCtor p 0 j).1.name = some (.ctorInfo cv p.nP (blkCtor p 0 j).2 parent) at hf
      rw [params,foundC] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      obtain ⟨ds,raw,_,_,idx,_⟩ := shape j hj'
      change ((piBody (blkCtor p 0 j).2 (piBody p.nP (blkCtor p 0 j).1.type)).getAppArgs.drop p.nP).map _ = (blkIdxArgs p 0 j).map _
      rw [params,show piBody 0 (blkCtor p 0 j).1.type = (blkCtor p 0 j).1.type from rfl,← stripPis_snd_eq_piBody _ raw,idx]
      rfl
  have Dnames : d.toLfp.names = [ms.cvT.name] := names
  have membersLen : d.toLfp.names.length = d.toLfp.k := by rw [Dnames]; exact K.symm
  refine ⟨mC.addLfp _ ok,rfl,rfl,cover.addLfp_to _ ok (Dnames ▸ nodup_one _) membersLen
    (lfpAll_one K memName found (by intro cv cap eq; cases eq; exact capsAll.trans Dnames.symm)) ?_
    (Dnames ▸ filter_not_mem_self _)⟩
  refine lfpOwn_of (fun c => (blkMem p c).ctors) (lps := p.lps) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ?_ nd ?_ ?_ ?_
  · intro c hc
    obtain rfl := atZero c hc
    rw [memName,first]
    exact ⟨ms.cvT,caps,found,capsTele.1.trans params.symm,formals,capsCtors⟩
  · intro c hc ct mem
    obtain rfl := atZero c hc
    obtain ⟨j,h⟩ := List.getElem?_of_mem mem
    have eq : blkCtor p 0 j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
    have hit := (checkC j (first ▸ (List.getElem?_eq_some_iff.mp h).1)).1
    rw [eq] at hit
    change envC.find? ct.1.name = some (.ctorInfo ct.1 p.nP ct.2 (d.toLfp.member 0))
    rw [memName,params]; exact hit
  · intro c hc ct mem
    obtain rfl := atZero c hc
    obtain ⟨j,h⟩ := List.getElem?_of_mem mem
    have eq : blkCtor p 0 j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
    obtain ⟨_,lp,ds,raw,_⟩ := checkC j (first ▸ (List.getElem?_eq_some_iff.mp h).1)
    rw [eq] at lp raw
    refine ⟨ds,[],?_,?_⟩
    · change ct.1.type.stripPis (p.nP + ct.2) = _
      rw [params,Nat.zero_add,lp,memName]; exact raw
    · change 0 = p.nP + (blkMem p 0).nIdx
      rw [params,first,indices]
  · intro c hc
    rw [atZero c hc,first]; exact distinct

end VLean.AdmissionSoundness
