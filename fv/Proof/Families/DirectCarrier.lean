import Proof.Families.DirectFormer
import Proof.Families.CarrierStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The direct path installs the same fixed-point carrier as the family path.
It supplies constructor semantic rows from the pre-stage field check and
the literal constructor shapes, without requesting extra core judgments. -/
theorem DirectMember.carrierStage {roles ann Γ b member} (family : DirectMember roles ann Γ b member)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : Agreements Γ.1 Γ.2 n E)
    (base : OffBase E m.M) (cover : LfpCover m [])
    (vacant : E.find? (n.constant member.former.index) = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup)
    (apart : ∀ c ∈ member.ctors, c.index ≠ member.former.index)
    (fresh : ∀ c ∈ member.ctors, E.find? (n.constant c.index) = none)
    (ctorNames : ∀ c ∈ member.ctors, let name := n.constant c.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.natOpName name = false ∧
        ConLeche.litGuardNames.contains name = false) :
    ∃ (o : FormerOpening ann Γ b member) (out : EnvModel V (carrierEnv o n E)),
      let p := o.blockShape n
      let d := BlockData.ofRun m.M p [[]]
      (∃ l, member.former.type = .sort l ∧ o.blockShape n = directBlock b member n l) ∧
      o.params = [] ∧ AgreeOn E m.M out.M ∧ out.lfpBlocks = d.toLfp :: m.lfpBlocks ∧
      OffBase (carrierEnv o n E) out.M ∧ LfpCover out [] ∧ out.M (n.constant member.former.index) = d.formerLeaf 0 ∧
      ∀ j : Fin member.ctors.length, out.M (n.constant member.ctors[j].index) = ctorLeafAt d 0 j ∧
        CarrierRead m.M out.M p j := by
  obtain ⟨l,minors,atSort,_,⟨numMinors,_,_⟩,certified⟩ := family.shape
  obtain ⟨o,params,block⟩ := directFormerOpening (ann := ann) (Γ := Γ) atSort family.noParams fc n
  let p := o.blockShape n
  let cv := member.former.translate n (familyFormals b.numUniverses)
  let ci := formerInfo o n
  let EF := E.consC ci
  have result := installLiteralFormer atSort family.noParams family.noIndices fc n m ag vacant
    ordinary.1 ordinary.2.1 (ConLeche.not_mem_natOpNames_of ordinary.2.2).1
    (ConLeche.not_mem_natOpNames_of ordinary.2.2).2 base cover
  change p = directBlock b member n l at block
  let src := directBlock b member n l
  let cD := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt src 0 b.recursive)
  have move : cD = ci := by
    change ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt src 0 b.recursive) =
      .indInfo cv (ConLeche.blockCapsAt p 0 b.recursive)
    rw [block]
  change ∃ mF : EnvModel V (E.consC cD), AgreeOn E m.M mF.M ∧
    OffBase (E.consC cD) mF.M ∧ LfpCover mF [cv.name] ∧
    mF.M cv.name = (BlockData.ofRun m.M src [[]]).formerLeaf 0 ∧
    (E.consC cD).find? cv.name = some cD ∧ mF.lfpBlocks = m.lfpBlocks at result
  rw [move,show src = p from block.symm] at result
  obtain ⟨mF,agF,offF,covF,former,hit,lfpF⟩ := result
  have diff {k} (ne : ci.name ≠ k) : m.M k = mF.M k := by
    cases h : E.find? k with
    | none => exact (base _ h).trans (offF _ ((find?_consC_ne ne).trans h)).symm
    | some _ => exact agF _ (by rw [h]; rfl)
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    apply diff
    intro eq
    have yes := List.contains_iff_mem.mpr hk
    rw [← eq, show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
    contradiction
  have off : AgreeOff EF p.memberNames m.M mF.M := by
    refine ⟨fun nm _ h => diff ?_,fun _ => ⟨literals _ (by decide),literals _ (by decide)⟩,
      fun _ => ⟨literals _ (by decide),literals _ (by decide),literals _ (by decide),literals _ (by decide),literals _ (by decide)⟩⟩
    change [ci.name].contains nm = false at h
    simpa [ne_comm] using h
  have rows (j : Fin member.ctors.length) : Nonempty (ConstructorAt p j EF m.M mF.M) := by
    have valid : j.val < minors.length := by rw [numMinors]; exact j.isLt
    obtain ⟨field,h,_,_⟩ := (certified j member.ctors[j] minors[j]
      (List.getElem?_eq_getElem j.isLt) (List.getElem?_eq_getElem valid)).shape
    rw [block]
    exact h.constructorAt j.isLt family.noParams n inj (cc _ (List.getElem_mem ..)) atSort m rfl mF hit ag agF
      (by rw [← block]; exact off)
  have absent (c) (hc : c ∈ member.ctors) : EF.find? (n.constant c.index) = none :=
    (find?_consC_ne (c₀ := ci) (fun eq => apart c hc (inj eq).symm)).trans (fresh c hc)
  obtain ⟨mC,agC,lfpC,offC,covC,leaves⟩ := o.installConstructors n family.noIndices cc mF m.M rows
    off former offF covF distinct absent ctorNames
  have carries (k) (hk : (E.find? k).isSome = true) : (EF.find? k).isSome = true := by
    have ne : ci.name ≠ k := by
      rintro rfl
      change (E.find? (n.constant member.former.index)).isSome = true at hk
      rw [vacant] at hk; contradiction
    rwa [show EF.find? k = E.find? k from find?_consC_ne ne]
  have typeShape : preparedFormer b n member.former.type o.params o.w = cv.type :=
    congrArg (fun p => (blkMem p 0).cvT.type) block
  have levelShape : preparedLevel b n o.w = (directBlock b member n l).resSort :=
    congrArg ConLeche.BlockShape.resSort block
  have strip : (preparedFormer b n member.former.type o.params o.w).stripPis b.numParams =
      some ([],.sort (preparedLevel b n o.w)) := by
    rw [typeShape,levelShape,family.noParams]
    change (term (declarationNames n (familyFormals b.numUniverses)) id member.former.type).stripPis 0 = _
    rw [atSort]; rfl
  have evalType (φ) : evalS mF.M φ cv.type = evalS m.M φ (preparedFormer b n member.former.type o.params o.w) := by
    rw [typeShape]
    change evalS mF.M φ (term _ id member.former.type) = evalS m.M φ (term _ id member.former.type)
    rw [atSort]; rfl
  obtain ⟨out,same,blocks,cov⟩ := o.recordConstructors n family.noIndices m mF rows distinct absent off
    (cv := cv) rfl hit ⟨[],strip⟩ (fun _ => typeShape.symm) evalType former mC agC covC leaves
  refine ⟨o,out,⟨l,atSort,block⟩,params,?_,by rw [blocks,lfpC,lfpF],same ▸ offC,cov,?_,?_⟩
  · intro k hk; rw [same]; exact (agF _ hk).trans (agC _ (carries _ hk))
  · rw [same]; exact (agC _ (Option.isSome_iff_exists.mpr ⟨ci,hit⟩)).symm.trans former
  · intro j
    refine ⟨same ▸ leaves j,?_,?_⟩
    · intro d ct φ ys len
      rw [same]
      change FitsS (evalTele mC.M φ ConLeche.σ₀ ys.length ConLeche.ρ₀ (blkCtor p 0 j).1.type) ys ↔ _
      rw [← evalTele_congr_M agC ys.length ConLeche.ρ₀ (Classical.choice (rows j)).refs]
      exact (o.ctorRead n family.noIndices cc mF m.M rows off former j).2 _ _ len
    · intro d pos φ ps hp hs
      exact (Classical.choice (rows j)).small φ ps hp pos hs

end VLean.Core.Families
