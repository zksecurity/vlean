import Proof.Families.InstallConstructors
import Proof.Families.Record

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

def ctorRecords {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names) :=
  (List.finRange member.ctors.length).map fun (j : Fin member.ctors.length) => singleCtor (o.blockShape n) j.val

theorem ctorRecordNames {ann Γ b member} (o : FormerOpening ann Γ b member) (n : Names) :
    (ctorRecords o n).map (·.name) = member.ctors.map (fun c => n.constant c.index) := by
  apply List.ext_getElem
  · simp [ctorRecords]
  · intro j h _
    have hj : j < member.ctors.length := by simpa [ctorRecords] using h
    simp [ctorRecords,singleCtor,o.ctorAt n j hj,Constant.translate]; rfl

theorem FormerOpening.recordConstructors {ann Γ b member} (o : FormerOpening ann Γ b member)
    (n : Names) (indexFree : member.numIndices = 0)
    {V : Type _} [ConLeche.SetTheory V] {E EF : ConLeche.Env} (m : EnvModel V E) (mF : EnvModel V EF)
    (rows : ∀ j : Fin member.ctors.length, Nonempty (ConstructorAt (o.blockShape n) j EF m.M mF.M))
    (distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup)
    (fresh : ∀ c ∈ member.ctors, EF.find? (n.constant c.index) = none)
    (off : AgreeOff EF (o.blockShape n).memberNames m.M mF.M)
    {cv : ConLeche.ConstantVal} (hcv : cv = member.former.translate n (familyFormals b.numUniverses))
    (found : EF.find? cv.name = some (.indInfo cv (ConLeche.blockCapsAt (o.blockShape n) 0 b.recursive)))
    (shape : ∃ ds, (preparedFormer b n member.former.type o.params o.w).stripPis b.numParams =
      some (ds,.sort (preparedLevel b n o.w)))
    (visible : ConLeche.formerDefHeaded cv = false → cv.type = preparedFormer b n member.former.type o.params o.w)
    (readType : ∀ φ, evalS mF.M φ cv.type = evalS m.M φ (preparedFormer b n member.former.type o.params o.w))
    (former : mF.M cv.name = (BlockData.ofRun m.M (o.blockShape n) [[]]).formerLeaf 0)
    (mC : EnvModel V ⟨(ctorRecords o n).reverse ++ EF.consts,EF.tables⟩)
    (agree : AgreeOn EF mF.M mC.M) (cover : LfpCover mC [cv.name])
    (leaves : ∀ j : Fin member.ctors.length, mC.M (n.constant member.ctors[j].index) =
      ctorLeafAt (BlockData.ofRun m.M (o.blockShape n) [[]]) 0 j) :
    ∃ out : EnvModel V ⟨(ctorRecords o n).reverse ++ EF.consts,EF.tables⟩,
      out.M = mC.M ∧ out.lfpBlocks = (BlockData.ofRun m.M (o.blockShape n) [[]]).toLfp :: mC.lfpBlocks ∧
        LfpCover out [] := by
  subst cv
  let p := o.blockShape n
  let ms := blkMem p 0
  let cv := member.former.translate n p.lps
  let caps := ConLeche.blockCapsAt p 0 b.recursive
  change EF.find? cv.name = some (.indInfo cv caps) at found
  let EC : ConLeche.Env := ⟨(ctorRecords o n).reverse ++ EF.consts,EF.tables⟩
  let row (j : Fin member.ctors.length) := Classical.choice (rows j)
  have pl : p.lps = familyFormals b.numUniverses := rfl
  have count : ms.ctors.length = member.ctors.length := o.countCtors n
  have name (j : Fin member.ctors.length) : (blkCtor p 0 j).1.name = n.constant member.ctors[j].index :=
    congrArg (fun x => x.1.name) (o.ctorAt n j j.isLt)
  have lps (j : Nat) (hj : j < member.ctors.length) : (blkCtor p 0 j).1.levelParams = p.lps :=
    congrArg (fun x => x.1.levelParams) (o.ctorAt n j hj)
  have nd : ((ctorRecords o n).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse,ctorRecordNames]; exact (List.reverse_perm _).symm.nodup distinct
  have kept : EC.find? cv.name = EF.find? cv.name := by
    have ne (ci) (hc : ci ∈ (ctorRecords o n).reverse) : ci.name ≠ cv.name := by
      have mem := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp hc)
      rw [ctorRecordNames] at mem
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
      intro clash
      have miss := fresh c hc
      rw [eq,clash] at miss
      rw [found] at miss
      contradiction
    simp only [EC,ConLeche.Env.find?,List.find?_append,
      List.find?_eq_none.mpr (fun x hx eq => ne x hx (beq_iff_eq.mp eq)),Option.none_or]
  have present : (EF.find? cv.name).isSome := by rw [found]; rfl
  have res := (mF.wf.consts _ (List.mem_of_find?_eq_some found)).2.2.1
  obtain ⟨ds,strip⟩ := shape
  refine AdmissionSoundness.recordSingleFamily m mC p [[]] ms rfl indexFree ?_ (preparedLevel b n o.w) ds ?_
    cv rfl visible ?_ (formalTerm_defined ..) EF (off.trans (AgreeOn.agreeOff agree)) (fun _ => rfl)
    caps ?_ (blockCapsAt_all ..) (blockCapsAt_ctors ..) ?_ (kept.trans found) ?_
    ((agree _ present).symm.trans former) ?_ ?_ cover
  · rw [pl]; exact familyFormalsDistinct _
  · change (preparedFormer _ _ _ _ _).stripPis (b.numParams + member.numIndices) = _
    simpa only [indexFree,Nat.add_zero] using strip
  · intro φ
    exact (eval_congr_M (φ := φ) agree ConLeche.ρ₀ res).symm.trans (readType φ)
  · obtain ⟨np,idx⟩ := blockCapsAt_tele p 0 b.recursive
    exact ⟨np,idx.trans indexFree⟩
  · change ((member.ctors.map _).map _).Nodup
    simpa [List.map_map,Function.comp_def,Constant.translate] using distinct
  · intro j hj ct
    let i : Fin member.ctors.length := ⟨j,count ▸ hj⟩
    have mem : singleCtor p j ∈ (ctorRecords o n).reverse :=
      List.mem_reverse.mpr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    refine ⟨find?_append_nodup nd mem EF,lps j i.isLt,?_,(row i).canonical,(row i).clear,
      (row i).indexFree,⟨(row i).toConstructorSyntax,(row i).domainRefs⟩⟩
    intro φ
    change TeleEq (evalTele mC.M φ ConLeche.σ₀ p.nP ConLeche.ρ₀ ct.1.type) _
    rw [← evalTele_congr_M agree p.nP ConLeche.ρ₀ (row i).refs]
    exact (row i).parameters φ
  · intro j hj
    let i : Fin member.ctors.length := ⟨j,count ▸ hj⟩
    exact (name i) ▸ leaves i
  · intro φ ps hp hw j hj
    exact (row ⟨j,count ▸ hj⟩).small φ ps hp ⟨φ,hw⟩

end VLean.Core.Families
