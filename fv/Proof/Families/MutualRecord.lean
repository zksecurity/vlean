import Proof.Families.MutualValues
import Proof.Families.RecursiveRecord

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Record the fixed point of a block of any number of members in the model
containing its formers and constructors. Every member is stored with the
block's capabilities at its position; the parameter telescopes of all
members agree with the common one. -/
theorem mutualRecord {p : ConLeche.BlockShape} (isRec : Bool)
    (isorts : List (List ConLeche.Level)) {F C : ConLeche.Env} {M : ConLeche.Name → List Nat → V}
    (mF : EnvModel V F) (mC : EnvModel V C)
    (data : RecursiveDatumRead (p := p) M isorts)
    (rows : ∀ c j, c < p.k → j < (blkMem p c).ctors.length → MutualConstructorAt p c j F M mF.M isorts)
    (agree : AgreeOn F mF.M mC.M) (off : AgreeOff F p.memberNames M mC.M)
    (cover : LfpCover mC p.memberNames)
    (namesDistinct : p.memberNames.Nodup) (lpsDistinct : p.lps.Nodup)
    (parsFit : let d := BlockData.ofRun M p isorts
      ∀ c, c < d.k → ∀ (ψ : ConLeche.Name → Nat) (ps : List V),
        FitsS (d.pars c ψ) ps ↔ FitsS (d.params ψ) ps)
    (resultLocal : ∀ φ ψ : ConLeche.Name → Nat, (∀ q ∈ p.lps, φ q = ψ q) →
      p.resSort.eval φ = p.resSort.eval ψ)
    (ctorLevels : ∀ c j, c < p.k → j < (blkMem p c).ctors.length → (blkCtor p c j).1.levelParams = p.lps)
    (formers : ∀ c, c < p.k → ∃ cv : ConLeche.ConstantVal,
      C.find? (p.memberNames.getD c .anonymous) = some (.indInfo cv (ConLeche.blockCapsAt p c isRec)) ∧
      cv.levelParams = p.lps ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = (blkMem p c).cvT.type) ∧
      (∀ φ, evalS mC.M φ cv.type = evalS M φ (blkMem p c).cvT.type) ∧
      ∃ ds u, (blkMem p c).cvT.type.stripPis (p.nP + (blkMem p c).nIdx) = some (ds,.sort u) ∧
        ∀ φ : ConLeche.Name → Nat, u.eval φ = p.resSort.eval φ)
    (constructors : ∀ c j, c < p.k → j < (blkMem p c).ctors.length → C.find? (blkCtor p c j).1.name = some
      (.ctorInfo (blkCtor p c j).1 p.nP (blkCtor p c j).2 (p.memberNames.getD c .anonymous)))
    (distinct : ∀ c, c < p.k → ((blkMem p c).ctors.map (·.1.name)).Nodup)
    (former : ∀ c, c < p.k → mC.M (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c)
    (leaves : ∀ c j, c < p.k → j < (blkMem p c).ctors.length →
      mC.M (blkCtor p c j).1.name = ctorLeafAt (BlockData.ofRun M p isorts) c j) :
    let d := BlockData.ofRun M p isorts
    ∃ out : EnvModel V C, out.M = mC.M ∧ out.lfpBlocks = d.toLfp :: mC.lfpBlocks ∧ LfpCover out [] := by
  intro d
  have namesLength : p.memberNames.length = p.k := by
    simp [ConLeche.BlockShape.memberNames,ConLeche.BlockShape.k]
  let r (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) := rows c j hc hj
  have params (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) (φ : ConLeche.Name → Nat) :
      TeleEq (teleS mC.M φ p.nP (blkCtor p c j).1.type) (d.params φ) := by
    change TeleEq (evalTele mC.M φ ConLeche.σ₀ p.nP ConLeche.ρ₀ (blkCtor p c j).1.type) _
    rw [← evalTele_congr_M agree p.nP ConLeche.ρ₀ (r c j hc hj).refs]
    exact (r c j hc hj).params φ
  have clause : LfpClause mC.M d.toLfp := by
    apply BlockData.lfpClause data.localLv
    · exact former
    · intro c hc j hj vals hl
      change mC.M (blkCtor p c j).1.name vals = _
      rw [leaves c j hc hj]; exact ite_eq_left hl
    · exact data.indices
    · intro φ ps hp
      exact data.accessible φ ps hp
    · exact parsFit
    · exact data.resultFit
    · exact data.small
  have ok : LfpOk C mC.M d.toLfp := by
    refine BlockData.ofStored_lfpOk off clause namesLength ?_ resultLocal ?_ ?_ ?_
    · intro c hc
      obtain ⟨cv,found,levels,visible,readType,ds,u,strip,same⟩ := formers c hc
      refine ⟨cv,ConLeche.blockCapsAt p c isRec,found,visible,readType,levels,?_,?_,
        ⟨u,(stripPis_snd_eq_piBody _ strip).symm,same⟩,?_⟩
      · obtain ⟨np,ni⟩ := blockCapsAt_tele p c isRec
        change p.nP + (blkMem p c).nIdx = _ + _
        rw [np,ni]
      · change ((blkMem p c).cvT.type.stripPis (p.nP + (blkMem p c).nIdx)).isSome = true
        rw [strip]; rfl
      · intro φ onlyZero
        cases hres : ConLeche.formerResSort cv.type with
        | none => simp [ConLeche.formerZ,hres,ConLeche.PropWhen.holds]
        | some v =>
          rw [← visible (by simp [ConLeche.formerDefHeaded,hres])] at strip
          rw [ConLeche.formerZ_of_stripPis strip,ConLeche.PropWhen.zeronessOf_sound,same φ,onlyZero]; rfl
    · intro c hc j hj
      let a := r c j hc hj
      have cs := a.crest
      obtain ⟨bs,stored⟩ := a.storedResult
      have lv := ctorLevels c j hc hj
      refine ⟨(blkCtor p c j).1,p.memberNames.getD c .anonymous,.sort .zero,constructors c j hc hj,a.noVar,lv,
        fun φ ps hp _ => (params c j hc hj φ).fitsS_iff.mpr hp,lv ▸ a.canonical,a.clear,
        by rw [cs]; rfl,(stripPis_snd_eq_piBody _ cs).symm,
        nestCanonCrest_constsResolve a.refs a.canonical,(a.toRecursiveStoredCrest.references a.refs).2,
        bs,a.rawIndices,?_⟩
      simpa only [lv] using stored
    · intro c hc j hj stored parent hf φ ps hp
      change C.find? (blkCtor p c j).1.name = some (.ctorInfo stored p.nP (blkCtor p c j).2 parent) at hf
      rw [constructors c j hc hj] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      exact (params c j hc hj φ).fitsS_iff.mp hp
    · intro c hc j hj stored parent hf φ ps fs hp hfs
      change C.find? (blkCtor p c j).1.name = some (.ctorInfo stored p.nP (blkCtor p c j).2 parent) at hf
      rw [constructors c j hc hj] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      let a := r c j hc hj
      obtain ⟨bs,raw⟩ := a.storedResult
      have rawSome : ((blkCtor p c j).1.type.stripPis (p.nP + (blkCtor p c j).2)).isSome = true := by rw [raw]; rfl
      have crestSome : ((blkCrest p c j).stripPis (blkCtor p c j).2).isSome = true := by rw [a.crest]; rfl
      have head : (piBody (p.nP + (blkCtor p c j).2) (blkCtor p c j).1.type).getAppFn =
          .const (p.memberNames.getD c .anonymous) (p.lps.map .param) := by
        rw [← stripPis_snd_eq_piBody _ raw,ConLeche.Expr.getAppFn_mkAppN]; rfl
      exact ofStored_resIdx off data.localLv namesLength (fun i hi => congrFun (former i hi) _) hc a.noVar rawSome head
        a.canonical crestSome (stripPis_snd_eq_piBody _ a.crest).symm a.clear
        (a.toRecursiveStoredCrest.references a.refs).2 hp hfs
  have hown : LfpOwn C d.toLfp := by
    refine lfpOwn_of (fun c => (blkMem p c).ctors) (lps := p.lps) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      ?_ lpsDistinct ?_ ?_ ?_
    · intro c hc
      obtain ⟨cv,found,levels,_⟩ := formers c hc
      exact ⟨cv,_,found,(blockCapsAt_tele p c isRec).1,levels,blockCapsAt_ctors ..⟩
    · intro c hc ct mem
      obtain ⟨j,h⟩ := List.getElem?_of_mem mem
      have eq : blkCtor p c j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
      have lookup := constructors c j hc (List.getElem?_eq_some_iff.mp h).1
      rw [eq] at lookup
      exact lookup
    · intro c hc ct mem
      obtain ⟨j,h⟩ := List.getElem?_of_mem mem
      have eq : blkCtor p c j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
      have hj := (List.getElem?_eq_some_iff.mp h).1
      let a := r c j hc hj
      obtain ⟨bs,raw⟩ := a.storedResult
      have lv := ctorLevels c j hc hj
      rw [eq] at raw lv
      refine ⟨bs,ConLeche.structPsAt ct.2 p.nP ++ a.rawIndices,?_,?_⟩
      · change ct.1.type.stripPis (p.nP + ct.2) = some (bs,ConLeche.Expr.mkAppN
          (.const (p.memberNames.getD c .anonymous) (ct.1.levelParams.map .param)) _)
        rwa [lv]
      · change (ConLeche.structPsAt ct.2 p.nP ++ a.rawIndices).length = p.nP + (blkMem p c).nIdx
        rw [List.length_append,show a.rawIndices.length = (blkMem p c).nIdx from a.indexCount]
        simp [ConLeche.structPsAt]
    · exact distinct
  have all : ∀ mm, mm < d.k → ∀ cv caps,
      C.find? (d.toLfp.member mm) = some (.indInfo cv caps) → caps.all = d.toLfp.names := by
    intro mm hmm cv caps hf
    obtain ⟨cv',found,_⟩ := formers mm hmm
    change C.find? (p.memberNames.getD mm .anonymous) = _ at hf
    rw [found] at hf
    obtain ⟨_,rfl⟩ := ConLeche.ConstantInfo.indInfo.inj (Option.some.inj hf)
    exact blockCapsAt_all ..
  refine ⟨mC.addLfp _ ok,rfl,rfl,cover.addLfp_to _ ok namesDistinct namesLength all hown ?_⟩
  change p.memberNames.filter (· ∉ p.memberNames) = []
  simp

end VLean.Core.Families
