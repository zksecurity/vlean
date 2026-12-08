import Proof.Families.ConstructorDenotation
import ConLeche.Model.Inductives.BlockInstall

set_option autoImplicit false
namespace VLean.TermAdmission
open ConLeche (Name)
open ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

-- The hypotheses describe stored syntax and the leaves installed at the
-- previous two stages. The fixed-point record and its ownership are built
-- here, including the read-back law for each stored constructor.
theorem recordSingleFamilyFromFit {env envC : ConLeche.Env} (m : EnvModel V env) (mC : EnvModel V envC)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (ms : ConLeche.MemberShape) (one : p.members = [ms])
    (indices : ms.nIdx = 0) (nd : p.lps.Nodup)
    (u : ConLeche.Level) (params : List ConLeche.Expr)
    (formerType : ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (params,.sort u))
    (declared : ConLeche.ConstantVal) (declaredLevels : declared.levelParams = p.lps)
    (visible : ConLeche.formerDefHeaded declared = false → declared.type = ms.cvT.type)
    (readType : ∀ ψ, evalS mC.M ψ declared.type = evalS m.M ψ ms.cvT.type)
    (fLevels : ms.cvT.type.allLevelParamsDefined p.lps = true)
    (scope : ConLeche.Env) (agree : AgreeOff scope p.memberNames m.M mC.M)
    (levelEq : ∀ φ, u.eval φ = p.resSort.eval φ)
    (caps : ConLeche.IndCaps) (capsTele : caps.nparams = p.nP ∧ caps.nIdx = 0)
    (capsAll : caps.all = [ms.cvT.name]) (capsCtors : caps.ctors = ms.ctors.map (·.1.name))
    (distinct : (ms.ctors.map (·.1.name)).Nodup)
    (found : envC.find? ms.cvT.name = some (.indInfo declared caps))
    (ctors : ∀ j, j < ms.ctors.length → let ct := blkCtor p 0 j
      envC.find? ct.1.name = some (.ctorInfo ct.1 p.nP ct.2 ms.cvT.name) ∧ ct.1.levelParams = p.lps ∧
      (∀ ψ, TeleEq (teleS mC.M ψ p.nP ct.1.type) ((BlockData.ofRun m.M p isorts).params ψ)) ∧
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP ct.1.type = some (blkCrest p 0 j) ∧
      (blkCrest p 0 j).nestOcc p.memberNames 0 0 = false ∧ blkIdxArgs p 0 j = [] ∧
      (∃ ds, (blkCrest p 0 j).stripPis ct.2 = some (ds,.fvar (p.nP+0) (.sort .zero)) ∧
        ∀ a ∈ ds, a.constsResolve scope = true) ∧
      ∃ ds, ct.1.type.stripPis (p.nP + ct.2) = some
        (ds,ConLeche.Expr.mkAppN (.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param))
          (ConLeche.structPsAt ct.2 p.nP)))
    (formerLeaf : mC.M ms.cvT.name = (BlockData.ofRun m.M p isorts).formerLeaf 0)
    (ctorLeaves : ∀ j, j < ms.ctors.length →
      mC.M (blkCtor p 0 j).1.name = ctorLeafAt (BlockData.ofRun m.M p isorts) 0 j)
    (bounds : let d := BlockData.ofRun m.M p isorts
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      (∀ φ ps, FitsS (d.params φ) ps →
        ∃ A, (d.w φ ≠ 0 → A ∈ˢ (tg (d.w φ) : V)) ∧ d.toLfp.FitAcc φ ps A) ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → ∀ j, j < d.nctors c → ∀ hs fs,
        FitsS (d.ids c φ ps) (d.resIdx φ c j ps hs fs)) ∧
      ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X, InTupleSpace (d.w φ) d.k (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X)))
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
  have resultLocal (φ ψ : Name → Nat) (h : ∀ v ∈ p.lps, φ v = ψ v) :
      p.resSort.eval φ = p.resSort.eval ψ := by
    rw [← levelEq,← levelEq]
    have bound := piBody_allLevelParamsDefined (p.nP + ms.nIdx) fLevels
    rw [← stripPis_snd_eq_piBody _ formerType] at bound
    exact ConLeche.Level.eval_ext bound h
  have checkC (j : Nat) (hj : j < ms.ctors.length) := ctors j hj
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
    · exact bounds.1
    · exact bounds.2.1
    · intro c hc ψ ps
      rw [atZero c hc]; rfl
    · exact fun ψ ps hp c hc j hj fs _ => bounds.2.2.1 ψ ps hp c hc j hj _ fs
    · exact bounds.2.2.2
  have ok : LfpOk envC mC.M d.toLfp := by
    refine BlockData.ofStored_lfpOk agree clause (by rw [names,K]; rfl) ?_ resultLocal ?_ ?_ ?_
    · intro c hc
      obtain rfl := atZero c hc
      rw [first,names]
      refine ⟨declared,caps,found,visible,readType,declaredLevels,by rw [indices,capsTele.1,capsTele.2],
        by rw [formerType]; rfl,⟨u,(stripPis_snd_eq_piBody _ formerType).symm,levelEq⟩,?_⟩
      intro ψ zero
      cases hres : ConLeche.formerResSort declared.type with
      | none => simp [ConLeche.formerZ,hres,ConLeche.PropWhen.holds]
      | some v =>
        have same := visible (by simp [ConLeche.formerDefHeaded,hres])
        rw [← same] at formerType
        rw [ConLeche.formerZ_of_stripPis formerType,ConLeche.PropWhen.zeronessOf_sound,levelEq,zero]; rfl
    · intro c hc j hj
      obtain rfl := atZero c hc
      have hj' : j < ms.ctors.length := first ▸ hj
      obtain ⟨foundC,lp,par,canonical,clear,idx,⟨_,crest,domains⟩,ds,raw⟩ := checkC j hj'
      refine ⟨(blkCtor p 0 j).1,ms.cvT.name,.sort .zero,foundC,
        (mC.wf.consts _ (List.mem_of_find?_eq_some foundC)).1,lp,
        fun ψ ps hp _ => (par ψ).fitsS_iff.mpr hp,lp ▸ canonical,clear,
        by rw [crest]; rfl,?_,stripResolves crest domains rfl,
        by rw [idx]; simp,ds,[],?_⟩
      · rw [← stripPis_snd_eq_piBody _ crest,idx]; rfl
      · simpa only [lp,List.append_nil] using raw
    · intro c hc j hj cv parent hf ψ ps hp
      obtain rfl := atZero c hc
      obtain ⟨hit,_,par,_⟩ := checkC j (first ▸ hj)
      change envC.find? (blkCtor p 0 j).1.name = some (.ctorInfo cv p.nP (blkCtor p 0 j).2 parent) at hf
      rw [hit] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      exact (par ψ).fitsS_iff.mp hp
    · intro c hc j hj cv parent hf ψ ps fs hp hfs
      obtain rfl := atZero c hc
      obtain ⟨hit,_,_,_,_,idx,_,ds,raw⟩ := checkC j (first ▸ hj)
      change envC.find? (blkCtor p 0 j).1.name = some (.ctorInfo cv p.nP (blkCtor p 0 j).2 parent) at hf
      rw [hit] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      change ((piBody (blkCtor p 0 j).2 (piBody p.nP (blkCtor p 0 j).1.type)).getAppArgs.drop p.nP).map _ = (blkIdxArgs p 0 j).map _
      rw [← piBody_add,← stripPis_snd_eq_piBody _ raw,idx,ConLeche.Expr.getAppArgs_mkAppN]
      simp [ConLeche.structPsAt,ConLeche.Expr.getAppArgs]
  have Dnames : d.toLfp.names = [ms.cvT.name] := names
  have membersLen : d.toLfp.names.length = d.toLfp.k := by rw [Dnames]; exact K.symm
  refine ⟨mC.addLfp _ ok,rfl,rfl,cover.addLfp_to _ ok (Dnames ▸ nodup_one _) membersLen
    (lfpAll_one K memName found (by intro cv cap eq; cases eq; exact capsAll.trans Dnames.symm)) ?_
    (Dnames ▸ filter_not_mem_self _)⟩
  refine lfpOwn_of (fun c => (blkMem p c).ctors) (lps := p.lps) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ?_ nd ?_ ?_ ?_
  · intro c hc
    obtain rfl := atZero c hc
    rw [memName,first]
    exact ⟨declared,caps,found,capsTele.1,declaredLevels,capsCtors⟩
  · intro c hc ct mem
    obtain rfl := atZero c hc
    obtain ⟨j,h⟩ := List.getElem?_of_mem mem
    have eq : blkCtor p 0 j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
    have hit := (checkC j (first ▸ (List.getElem?_eq_some_iff.mp h).1)).1
    rw [eq] at hit
    change envC.find? ct.1.name = some (.ctorInfo ct.1 p.nP ct.2 (d.toLfp.member 0))
    rw [memName]; exact hit
  · intro c hc ct mem
    obtain rfl := atZero c hc
    obtain ⟨j,h⟩ := List.getElem?_of_mem mem
    have eq : blkCtor p 0 j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
    obtain ⟨_,lp,_,_,_,_,_,ds,raw⟩ := checkC j (first ▸ (List.getElem?_eq_some_iff.mp h).1)
    rw [eq] at lp raw
    refine ⟨ds,ConLeche.structPsAt ct.2 p.nP,?_,?_⟩
    · change ct.1.type.stripPis (p.nP + ct.2) = some (ds, ConLeche.Expr.mkAppN
        (.const (p.memberNames.getD 0 .anonymous) (ct.1.levelParams.map .param)) _)
      rw [lp]
      exact raw
    · change (ConLeche.structPsAt ct.2 p.nP).length = p.nP + (blkMem p 0).nIdx
      simp [first,indices,ConLeche.structPsAt]
  · intro c hc
    rw [atZero c hc,first]; exact distinct

theorem recordSingleFamily {env envC : ConLeche.Env} (m : EnvModel V env) (mC : EnvModel V envC)
    (p : ConLeche.BlockShape) (isorts : List (List ConLeche.Level))
    (ms : ConLeche.MemberShape) (one : p.members = [ms])
    (indices : ms.nIdx = 0) (nd : p.lps.Nodup)
    (u : ConLeche.Level) (params : List ConLeche.Expr)
    (formerType : ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (params,.sort u))
    (declared : ConLeche.ConstantVal) (declaredLevels : declared.levelParams = p.lps)
    (visible : ConLeche.formerDefHeaded declared = false → declared.type = ms.cvT.type)
    (readType : ∀ ψ, evalS mC.M ψ declared.type = evalS m.M ψ ms.cvT.type)
    (fLevels : ms.cvT.type.allLevelParamsDefined p.lps = true)
    (scope : ConLeche.Env) (agree : AgreeOff scope p.memberNames m.M mC.M)
    (levelEq : ∀ φ, u.eval φ = p.resSort.eval φ)
    (caps : ConLeche.IndCaps) (capsTele : caps.nparams = p.nP ∧ caps.nIdx = 0)
    (capsAll : caps.all = [ms.cvT.name]) (capsCtors : caps.ctors = ms.ctors.map (·.1.name))
    (distinct : (ms.ctors.map (·.1.name)).Nodup)
    (found : envC.find? ms.cvT.name = some (.indInfo declared caps))
    (ctors : ∀ j, j < ms.ctors.length → let ct := blkCtor p 0 j
      envC.find? ct.1.name = some (.ctorInfo ct.1 p.nP ct.2 ms.cvT.name) ∧ ct.1.levelParams = p.lps ∧
      (∀ ψ, TeleEq (teleS mC.M ψ p.nP ct.1.type) ((BlockData.ofRun m.M p isorts).params ψ)) ∧
      ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP ct.1.type = some (blkCrest p 0 j) ∧
      (blkCrest p 0 j).nestOcc p.memberNames 0 0 = false ∧ blkIdxArgs p 0 j = [] ∧
      ∃ (field : Core.Families.ConstructorSyntax p 0 j), ∀ a ∈ field.ds, a.constsResolve scope = true)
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
  have atZero (c : Nat) (hc : c < p.k) : c = 0 := by omega
  have indexFree (c : Nat) (hc : c < p.k) : (blkMem p c).nIdx = 0 := by
    rw [atZero c hc,first,indices]
  have fit := nonrecursiveFitAcc m.M p isorts indexFree (by
    intro c hc j hj
    obtain rfl := atZero c hc
    exact (ctors j (first ▸ hj)).2.2.2.2.2.1) (by
    intro c hc j hj
    obtain rfl := atZero c hc
    obtain ⟨field,_⟩ := (ctors j (first ▸ hj)).2.2.2.2.2.2
    exact ⟨_,_,field.crest,field.domainsBelow⟩)
  apply recordSingleFamilyFromFit m mC p isorts ms one indices nd u params formerType declared
    declaredLevels visible readType fLevels scope agree levelEq caps capsTele capsAll capsCtors distinct found
    _ formerLeaf ctorLeaves _ cover
  · intro j hj ct
    obtain ⟨h,lp,par,canon,clear,idx,field,refs⟩ := ctors j hj
    exact ⟨h,lp,par,canon,clear,idx,⟨field.ds,field.crest,refs⟩,field.storedResult⟩
  · refine ⟨fun φ ps hp => (fit φ ps hp).1,
      fun φ ps hp => ⟨empty,fun _ => empty_mem_tg _,(fit φ ps hp).2.1⟩,
      fun φ ps hp => (fit φ ps hp).2.2,?_⟩
    intro φ ps hp hw X _ c hc j hj
    obtain rfl := atZero c hc
    exact small φ ps hp hw j (first ▸ hj) _

end VLean.TermAdmission
