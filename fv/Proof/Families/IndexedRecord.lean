import Proof.Families.IndexedValues
import ConLeche.Model.Inductives.BlockInstall

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

variable {V : Type _} [ConLeche.SetTheory V]

/-- Record a singleton fixed point with indices in the model containing its
former and constructors. The read-back follows the actual stored result
spines, and their arities include every index. -/
theorem IndexedFrame.record {roles ann Γ b member} (o : IndexedFrame roles ann Γ b member) (n : Names)
    (isorts : List (List ConLeche.Level)) {F C : ConLeche.Env} {M : ConLeche.Name → List Nat → V}
    (mF : EnvModel V F) (mC : EnvModel V C)
    (data : IndexedDatumRead (p := o.shape n) M isorts)
    (rows : ∀ j : Fin member.ctors.length, IndexedConstructorAt (o.shape n) j F M mF.M isorts)
    (agree : AgreeOn F mF.M mC.M) (off : AgreeOff F (o.shape n).memberNames M mC.M)
    (cover : LfpCover mC [n.constant member.former.index]) :
    let p := o.shape n
    let d := BlockData.ofRun M p isorts
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let caps := ConLeche.blockCapsAt p 0 b.recursive
    (∃ ds, (blkMem p 0).cvT.type.stripPis (p.nP + member.numIndices) = some (ds,.sort p.resSort)) →
    (ConLeche.formerDefHeaded cv = false → cv.type = (blkMem p 0).cvT.type) →
    (∀ φ, evalS mC.M φ cv.type = evalS M φ (blkMem p 0).cvT.type) →
    C.find? cv.name = some (.indInfo cv caps) →
    (∀ j, j < (blkMem p 0).ctors.length → C.find? (blkCtor p 0 j).1.name = some
      (.ctorInfo (blkCtor p 0 j).1 p.nP (blkCtor p 0 j).2 cv.name)) →
    ((blkMem p 0).ctors.map (·.1.name)).Nodup →
    mC.M cv.name = d.formerLeaf 0 →
    (∀ j, j < (blkMem p 0).ctors.length → mC.M (blkCtor p 0 j).1.name = ctorLeafAt d 0 j) →
    ∃ out : EnvModel V C, out.M = mC.M ∧ out.lfpBlocks = d.toLfp :: mC.lfpBlocks ∧ LfpCover out [] := by
  intro p d cv caps spine visible readType found constructors distinct former leaves
  obtain ⟨ds,strip⟩ := spine
  have zero {c : Nat} (hc : c < p.k) : c = 0 := by change c < 1 at hc; omega
  have len : (blkMem p 0).ctors.length = member.ctors.length := by
    change (member.ctors.map _).length = _; simp
  let r (j : Nat) (hj : j < (blkMem p 0).ctors.length) := rows ⟨j,len ▸ hj⟩
  have lps (j : Nat) (hj : j < (blkMem p 0).ctors.length) : (blkCtor p 0 j).1.levelParams = p.lps :=
    congrArg (·.1.levelParams) (o.ctorAt n ⟨j,len ▸ hj⟩)
  have params (j : Nat) (hj : j < (blkMem p 0).ctors.length) (φ : ConLeche.Name → Nat) :
      TeleEq (teleS mC.M φ p.nP (blkCtor p 0 j).1.type) (d.params φ) := by
    change TeleEq (evalTele mC.M φ ConLeche.σ₀ p.nP ConLeche.ρ₀ (blkCtor p 0 j).1.type) _
    rw [← evalTele_congr_M agree p.nP ConLeche.ρ₀ (r j hj).refs]
    exact (r j hj).params φ
  have f (i) (hi : i < p.k) : mC.M (p.memberNames.getD i .anonymous) = d.formerLeaf i := by
    obtain rfl := zero hi; exact former
  have clause : LfpClause mC.M d.toLfp := by
    apply BlockData.lfpClause data.localLv
    · exact f
    · intro c hc j hj vals hl
      obtain rfl := zero hc
      change mC.M (blkCtor p 0 j).1.name vals = _
      rw [leaves j hj]; exact ite_eq_left hl
    · exact data.indices
    · intro φ ps hp
      exact ⟨empty,fun _ => empty_mem_tg _,data.accessible φ ps hp⟩
    · intro i hi φ ps; obtain rfl := zero hi; rfl
    · exact data.resultFit
    · exact fun φ ps hp grade X _ c hc j hj => data.small φ ps hp ⟨φ,grade⟩ c hc j hj _
  have resultLocal (φ ψ : ConLeche.Name → Nat) (h : ∀ q ∈ p.lps, φ q = ψ q) :
      p.resSort.eval φ = p.resSort.eval ψ := ConLeche.Level.eval_ext (formalLevel_defined _ _) h
  have ok : LfpOk C mC.M d.toLfp := by
    refine BlockData.ofStored_lfpOk off clause rfl ?_ resultLocal ?_ ?_ ?_
    · intro c hc
      obtain rfl := zero hc
      refine ⟨cv,caps,found,visible,readType,rfl,?_,?_,
        ⟨p.resSort,(stripPis_snd_eq_piBody _ strip).symm,fun _ => rfl⟩,?_⟩
      · obtain ⟨np,ni⟩ := blockCapsAt_tele p 0 b.recursive
        change p.nP + (blkMem p 0).nIdx = caps.nparams + caps.nIdx
        rw [np,ni]
      · change ((blkMem p 0).cvT.type.stripPis (p.nP + member.numIndices)).isSome = true
        rw [strip]; rfl
      · intro φ onlyZero
        cases hres : ConLeche.formerResSort cv.type with
        | none => simp [ConLeche.formerZ,hres,ConLeche.PropWhen.holds]
        | some v =>
          rw [← visible (by simp [ConLeche.formerDefHeaded,hres])] at strip
          rw [ConLeche.formerZ_of_stripPis strip,ConLeche.PropWhen.zeronessOf_sound,onlyZero]; rfl
    · intro c hc j hj
      obtain rfl := zero hc
      let a := r j hj
      have cs := a.crest
      obtain ⟨bs,stored⟩ := a.storedResult
      refine ⟨(blkCtor p 0 j).1,cv.name,.sort .zero,constructors j hj,a.noVar,lps j hj,
        fun φ ps hp _ => (params j hj φ).fitsS_iff.mpr hp,(lps j hj) ▸ a.canonical,a.clear,
        by rw [cs]; rfl,(stripPis_snd_eq_piBody _ cs).symm,
        nestCanonCrest_constsResolve a.refs a.canonical,(a.toIndexedCrest.references a.refs).2,
        bs,a.rawIndices,?_⟩
      simpa only [lps j hj] using stored
    · intro c hc j hj stored parent hf φ ps hp
      obtain rfl := zero hc
      change C.find? (blkCtor p 0 j).1.name = some (.ctorInfo stored p.nP (blkCtor p 0 j).2 parent) at hf
      rw [constructors j hj] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      exact (params j hj φ).fitsS_iff.mp hp
    · intro c hc j hj stored parent hf φ ps fs hp hfs
      obtain rfl := zero hc
      change C.find? (blkCtor p 0 j).1.name = some (.ctorInfo stored p.nP (blkCtor p 0 j).2 parent) at hf
      rw [constructors j hj] at hf
      obtain ⟨rfl,_,_,_⟩ := ConLeche.ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      let a := r j hj
      obtain ⟨bs,raw⟩ := a.storedResult
      have rawSome : ((blkCtor p 0 j).1.type.stripPis (p.nP + (blkCtor p 0 j).2)).isSome = true := by rw [raw]; rfl
      have crestSome : ((blkCrest p 0 j).stripPis (blkCtor p 0 j).2).isSome = true := by rw [a.crest]; rfl
      have head : (piBody (p.nP + (blkCtor p 0 j).2) (blkCtor p 0 j).1.type).getAppFn =
          .const (p.memberNames.getD 0 .anonymous) (p.lps.map .param) := by
        rw [← stripPis_snd_eq_piBody _ raw,ConLeche.Expr.getAppFn_mkAppN]; rfl
      exact ofStored_resIdx off data.localLv rfl (fun i hi => congrFun (f i hi) _) hc a.noVar rawSome head
        a.canonical crestSome (stripPis_snd_eq_piBody _ a.crest).symm a.clear
        (a.toIndexedCrest.references a.refs).2 hp hfs
  have all : caps.all = d.toLfp.names := blockCapsAt_all ..
  have hown : LfpOwn C d.toLfp := by
    refine lfpOwn_of (fun c => (blkMem p c).ctors) (lps := p.lps) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      ?_ (familyFormalsDistinct _) ?_ ?_ ?_
    · intro c hc
      obtain rfl := zero hc
      exact ⟨cv,caps,found,(blockCapsAt_tele p 0 b.recursive).1,rfl,blockCapsAt_ctors ..⟩
    · intro c hc ct mem
      obtain rfl := zero hc
      obtain ⟨j,h⟩ := List.getElem?_of_mem mem
      have eq : blkCtor p 0 j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
      have lookup := constructors j (List.getElem?_eq_some_iff.mp h).1
      rw [eq] at lookup
      exact lookup
    · intro c hc ct mem
      obtain rfl := zero hc
      obtain ⟨j,h⟩ := List.getElem?_of_mem mem
      have eq : blkCtor p 0 j = ct := by simp [blkCtor,List.getD_eq_getElem?_getD,h]
      have hj := (List.getElem?_eq_some_iff.mp h).1
      let a := r j hj
      obtain ⟨bs,raw⟩ := a.storedResult
      have lv := lps j hj
      rw [eq] at raw lv
      refine ⟨bs,ConLeche.structPsAt ct.2 p.nP ++ a.rawIndices,?_,?_⟩
      · change ct.1.type.stripPis (p.nP + ct.2) = some (bs,ConLeche.Expr.mkAppN
          (.const (p.memberNames.getD 0 .anonymous) (ct.1.levelParams.map .param)) _)
        rwa [lv]
      · change (ConLeche.structPsAt ct.2 p.nP ++ a.rawIndices).length = p.nP + (blkMem p 0).nIdx
        rw [List.length_append,show a.rawIndices.length = (blkMem p 0).nIdx from a.indexCount]
        simp [ConLeche.structPsAt]
    · intro c hc; obtain rfl := zero hc; exact distinct
  refine ⟨mC.addLfp _ ok,rfl,rfl,cover.addLfp_to _ ok (nodup_one _) rfl
    (lfpAll_one rfl rfl found (by intro x cap eq; cases eq; exact all)) hown ?_⟩
  exact filter_not_mem_self _

end VLean.Core.Families
