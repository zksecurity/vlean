import Proof.Families.ConstructorRows

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

def singleCtor (p : ConLeche.BlockShape) (j : Nat) : ConLeche.ConstantInfo :=
  .ctorInfo (blkCtor p 0 j).1 p.nP (blkCtor p 0 j).2 (p.memberNames.getD 0 .anonymous)

structure SingleConstructorTyping (p : ConLeche.BlockShape) (j : Nat)
    (EF : ConLeche.Env) {V : Type _} [ConLeche.SetTheory V] (M : ConLeche.Name → List Nat → V)
    (d : BlockData V) : Prop where
  noVar : (blkCtor p 0 j).1.type.hasFvar = false
  levels : (blkCtor p 0 j).1.type.allLevelParamsDefined p.lps = true
  lbr : (blkCtor p 0 j).1.type.looseBVarsBounded 0 = true
  refs : (blkCtor p 0 j).1.type.constsResolve EF = true
  typed : ∀ φ, WellDenotedTy M φ ConLeche.σ₀ ConLeche.ρ₀ (blkCtor p 0 j).1.type
  value : ∀ vals, d.ctorLeaf 0 j vals ∈ˢ evalS M (ConLeche.Level.assign p.lps vals) (blkCtor p 0 j).1.type
  stored : ∃ bs args, (blkCtor p 0 j).1.type.stripPis (p.nP + (blkCtor p 0 j).2) = some
    (bs,ConLeche.Expr.mkAppN (.const (p.memberNames.getD 0 .anonymous) (p.lps.map .param)) args)

theorem installSingleConstructors (p : ConLeche.BlockShape) (member : Member) (n : Names)
    (parent : p.memberNames.getD 0 .anonymous = n.constant member.former.index)
    (names : ∀ j : Fin member.ctors.length, (blkCtor p 0 j).1.name = n.constant member.ctors[j].index)
    (lps : ∀ j : Fin member.ctors.length, (blkCtor p 0 j).1.levelParams = p.lps)
    {V : Type _} [ConLeche.SetTheory V] {EF : ConLeche.Env} (mF : EnvModel V EF)
    (d : BlockData V) (dlps : d.lps = p.lps)
    (rows : ∀ j : Fin member.ctors.length, SingleConstructorTyping p j EF mF.M d)
    (base : OffBase EF mF.M) (cover : LfpCover mF [n.constant member.former.index])
    (distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup)
    (fresh : ∀ c ∈ member.ctors, EF.find? (n.constant c.index) = none)
    (ordinary : ∀ c ∈ member.ctors, let nm := n.constant c.index
      ConLeche.reservedBasisNames.contains nm = false ∧ ConLeche.natOpName nm = false ∧
        ConLeche.litGuardNames.contains nm = false) :
    let entries := (List.finRange member.ctors.length).map fun (j : Fin member.ctors.length) => singleCtor p j.val
    let EC : ConLeche.Env := ⟨entries.reverse ++ EF.consts,EF.tables⟩
    ∃ mC : EnvModel V EC, AgreeOn EF mF.M mC.M ∧ mC.lfpBlocks = mF.lfpBlocks ∧
      OffBase EC mC.M ∧ LfpCover mC [n.constant member.former.index] ∧
      ∀ j : Fin member.ctors.length, mC.M (n.constant member.ctors[j].index) = ctorLeafAt d 0 j := by
  intro entries EC
  let ci (j : Fin member.ctors.length) := singleCtor p j
  let L (j : Fin member.ctors.length) := ctorLeafAt d 0 j
  have name (j : Fin member.ctors.length) : (ci j).name = n.constant member.ctors[j].index := names j
  have fits (j : Fin member.ctors.length) (vs : List Nat) (len : vs.length = (ci j).toConstantVal.levelParams.length) :
      WellDenotedTy mF.M (ConLeche.Level.assign (ci j).toConstantVal.levelParams vs) ConLeche.σ₀ ConLeche.ρ₀
          (ci j).toConstantVal.type ∧
      L j vs ∈ˢ evalS mF.M (ConLeche.Level.assign (ci j).toConstantVal.levelParams vs) (ci j).toConstantVal.type := by
    refine ⟨(rows j).typed _,?_⟩
    change vs.length = (blkCtor p 0 j).1.levelParams.length at len
    change ctorLeafAt d 0 j vs ∈ˢ evalS _ (ConLeche.Level.assign (blkCtor p 0 j).1.levelParams vs) (blkCtor p 0 j).1.type
    rw [lps] at len ⊢
    simpa only [ctorLeafAt,dlps,len,ite_true] using (rows j).value vs
  have wf (j : Fin member.ctors.length) {E : ConLeche.Env} (hw : ConLeche.EnvWF E)
      (refs : (ci j).toConstantVal.type.constsResolve E = true) : ConLeche.EnvWF (E.consC (ci j)) := by
    obtain ⟨ds,args,raw⟩ := (rows j).stored
    apply ConLeche.envWF_cons_ctor hw (rows j).noVar _ refs (rows j).lbr
      (ConLeche.litShapeAt_of_check (ConLeche.litShapeOk_of_not_lit ?_))
      ⟨_,ConLeche.piResult_getAppFn_of_stripPis _ raw⟩
    · change (blkCtor p 0 j).1.type.allLevelParamsDefined (blkCtor p 0 j).1.levelParams = true
      rw [lps]; exact (rows j).levels
    · change ConLeche.litGuardNames.contains (ci j).name = false
      rw [name]; exact (ordinary _ (List.getElem_mem ..)).2.2
  have head (j : Fin member.ctors.length) (C : ConLeche.Name) (hit : (ctorEntry C (ci j)).isSome) :
      C ∈ [n.constant member.former.index] := by
    obtain ⟨ds,args,raw⟩ := (rows j).stored
    exact List.mem_singleton.mpr (ctorEntry_head (c₀ := ci j) rfl raw
      (by rw [ConLeche.Expr.getAppFn_mkAppN,parent]; rfl) hit)
  have nameList : (List.finRange member.ctors.length).map (fun j => (ci j).name) =
      member.ctors.map (fun c => n.constant c.index) := by
    apply List.ext_getElem <;> simp [name]
  obtain ⟨mC,agree,blocks,baseC,coverC,leaves⟩ := consCtors ci L (envB := EF) mF.M
    (fun _ => ⟨_,_,_,_,rfl⟩) (fun j => (name j) ▸ (ordinary _ (List.getElem_mem ..)).1)
    (fun j => (name j) ▸ (ordinary _ (List.getElem_mem ..)).2.1) (fun j => (rows j).refs) fits
    (fun j vs len => by
      change vs.length ≠ (blkCtor p 0 j).1.levelParams.length at len
      rw [lps,← dlps] at len; exact ite_eq_right len)
    (fun j => wf j) _ head (List.finRange _) EF mF
    (nameList ▸ distinct)
    (fun j _ => (name j) ▸ fresh _ (List.getElem_mem ..)) (fun _ => id) (fun _ _ => rfl) base cover
  exact ⟨mC,agree,blocks,baseC,coverC,fun j => (name j) ▸ leaves j (List.mem_finRange j)⟩

theorem FormerOpening.ctorRead {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (indexFree : member.numIndices = 0)
    (closed : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {EF : ConLeche.Env} (mF : EnvModel V EF)
    (M : ConLeche.Name → List Nat → V)
    (rows : ∀ j : Fin member.ctors.length, Nonempty (ConstructorAt (o.blockShape n) j EF M mF.M))
    (off : AgreeOff EF (o.blockShape n).memberNames M mF.M)
    (former : mF.M (n.constant member.former.index) = (BlockData.ofRun M (o.blockShape n) [[]]).formerLeaf 0)
    (j : Fin member.ctors.length) :
    let p := o.blockShape n
    let d := BlockData.ofRun M p [[]]
    let ct := blkCtor p 0 j
    (∀ vals, d.ctorLeaf 0 j vals ∈ˢ evalS mF.M (ConLeche.Level.assign p.lps vals) ct.1.type) ∧
    ∀ φ ys, ys.length = p.nP + ct.2 →
      (FitsS (teleS mF.M φ ys.length ct.1.type) ys ↔ FitsS (d.params φ) (ys.take p.nP) ∧
        FitsS (d.fields φ 0 j (ys.take p.nP) (d.toLfp.holes φ (ys.take p.nP)
          (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP)) := by
  intro p d ct
  let row (j : Fin member.ctors.length) := Classical.choice (rows j)
  have one : p.k = 1 := rfl
  have count : (blkMem p 0).ctors.length = member.ctors.length := o.countCtors n
  have same (i : Nat) (hi : i < p.k) : i = 0 := by omega
  exact TermAdmission.constructorDenotation
    (p := p) (c := 0) (by omega) (k := j.val) (by simpa only [count] using j.isLt)
    (row j).toConstructorSyntax (row j).noVar [[]] off (row j).domainRefs
    (o.levelsLocal n closed M)
    (fun i hi => by obtain rfl := same i hi; exact former) (row j).parameters
    (fun i hi => by obtain rfl := same i hi; exact indexFree)
    (fun i hi k hk => by obtain rfl := same i hi; exact (row ⟨k,count ▸ hk⟩).indexFree)
    (fun i hi k hk => by
      obtain rfl := same i hi
      let r := row ⟨k,count ▸ hk⟩
      exact ⟨_,_,r.crest,r.domainsBelow⟩)
    (fun φ ps hp hw i hi k hk => by
      obtain rfl := same i hi
      exact (row ⟨k,count ▸ hk⟩).small φ ps hp ⟨φ,hw⟩)

theorem FormerOpening.installConstructors {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (indexFree : member.numIndices = 0)
    (closed : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {EF : ConLeche.Env} (mF : EnvModel V EF)
    (M : ConLeche.Name → List Nat → V)
    (rows : ∀ j : Fin member.ctors.length, Nonempty (ConstructorAt (o.blockShape n) j EF M mF.M))
    (off : AgreeOff EF (o.blockShape n).memberNames M mF.M)
    (former : mF.M (n.constant member.former.index) = (BlockData.ofRun M (o.blockShape n) [[]]).formerLeaf 0)
    (base : OffBase EF mF.M) (cover : LfpCover mF [n.constant member.former.index])
    (distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup)
    (fresh : ∀ c ∈ member.ctors, EF.find? (n.constant c.index) = none)
    (ordinary : ∀ c ∈ member.ctors, let nm := n.constant c.index
      ConLeche.reservedBasisNames.contains nm = false ∧ ConLeche.natOpName nm = false ∧
        ConLeche.litGuardNames.contains nm = false) :
    let p := o.blockShape n
    let entries := (List.finRange member.ctors.length).map fun (j : Fin member.ctors.length) => singleCtor p j.val
    let EC : ConLeche.Env := ⟨entries.reverse ++ EF.consts,EF.tables⟩
    ∃ mC : EnvModel V EC, AgreeOn EF mF.M mC.M ∧ mC.lfpBlocks = mF.lfpBlocks ∧
      OffBase EC mC.M ∧ LfpCover mC [n.constant member.former.index] ∧
      ∀ j : Fin member.ctors.length, mC.M (n.constant member.ctors[j].index) =
        ctorLeafAt (BlockData.ofRun M p [[]]) 0 j := by
  intro p entries EC
  let d := BlockData.ofRun M p [[]]
  let row (j : Fin member.ctors.length) := Classical.choice (rows j)
  have leaf := o.ctorRead n indexFree closed mF M rows off former
  refine installSingleConstructors p member n rfl
    (fun j => congrArg (·.1.name) (o.ctorAt n j j.isLt))
    (fun j => congrArg (·.1.levelParams) (o.ctorAt n j j.isLt))
    mF d rfl ?_ base cover distinct fresh ordinary
  intro j
  let r := row j
  obtain ⟨ds,read⟩ := r.storedResult
  exact ⟨r.noVar,r.levels,r.lbr,r.refs,r.wellTyped,(leaf j).1,ds,_,read⟩

end VLean.Core.Families
