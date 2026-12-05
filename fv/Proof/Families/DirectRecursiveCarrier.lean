import Proof.Families.DirectFormer
import Proof.Families.CarrierStage
import Proof.Families.DirectRecursiveRecord
import Proof.Families.DirectRecursiveValues

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The direct recursive path installs the former and constructor leaves
and records their fixed point. Each recursive constructor's field reads
the carrier itself, while the other domains still use the pre-stage check. -/
theorem DirectRecursiveMember.carrierStage {roles ann Γ b member}
    (family : DirectRecursiveMember roles ann Γ b member)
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
      ∃ (l : Level) (minors : List Expr) (flags : List Bool),
      member.former.type = .sort l ∧ o.blockShape n = directBlock b member n l ∧
      ((Pos l ∧ b.large = true) ∨ (Zero l ∧ b.large = (member.ctors.length == 1))) ∧
      DirectRecursorShape (withTypes Γ b roles b.entries) b member minors ∧
      flags.length = member.ctors.length ∧ flags.any id = true ∧
      (∀ j : Fin member.ctors.length, ∃ minor,
        minors[j.val]? = some minor ∧
        DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries)
          b member l j member.ctors[j] minor (flags.getD j false)) ∧
      o.params = [] ∧ AgreeOn E m.M out.M ∧ out.lfpBlocks = d.toLfp :: m.lfpBlocks ∧
      OffBase (carrierEnv o n E) out.M ∧ LfpCover out [] ∧ out.M (n.constant member.former.index) = d.formerLeaf 0 ∧
      ∃ mF : EnvModel V (E.consC (formerInfo o n)),
        ∃ rows : ∀ j : Fin member.ctors.length,
          DirectRecursiveRow p j (E.consC (formerInfo o n)) m.M mF.M (flags.getD j false),
        (∀ j : Fin member.ctors.length, out.M (n.constant member.ctors[j].index) = ctorLeafAt d 0 j) ∧
        ∀ j : Fin member.ctors.length, ∀ φ ys,
          ys.length = p.nP + (blkCtor p 0 j).2 →
          (FitsS (teleS out.M φ ys.length (blkCtor p 0 j).1.type) ys ↔
            FitsS (d.params φ) (ys.take p.nP) ∧
            FitsS (d.fields φ 0 j (ys.take p.nP) (d.toLfp.holes φ (ys.take p.nP)
              (d.toLfp.carrier φ (ys.take p.nP)))) (ys.drop p.nP)) := by
  obtain ⟨l,minors,flags,atSort,elim,shape,lenFlags,any,certified⟩ := family.shape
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
  have cert (j : Fin member.ctors.length) : ∃ minor, minors[j.val]? = some minor ∧
      DirectRecursiveConstructor ann Γ (withTypes Γ b roles b.entries)
        b member l j member.ctors[j] minor (flags.getD j false) := by
    have hm : j.val < minors.length := by rw [shape.minorCount]; exact j.isLt
    have hf : j.val < flags.length := by rw [lenFlags]; exact j.isLt
    refine ⟨minors[j.val],List.getElem?_eq_getElem hm,?_⟩
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hf]
    exact certified j member.ctors[j] _ _ (List.getElem?_eq_getElem j.isLt)
      (List.getElem?_eq_getElem hm) (List.getElem?_eq_getElem hf)
  have readout (j : Fin member.ctors.length) :
      Nonempty (DirectRecursiveRow src j EF m.M mF.M (flags.getD j false)) := by
    obtain ⟨minor,_,cert⟩ := cert j
    generalize flags.getD j.val false = flag at cert ⊢
    cases cert with
    | ordinary h =>
      obtain ⟨field,h,_,_⟩ := h.shape
      exact h.ordinaryRow j.isLt family.noParams n inj (cc _ (List.getElem_mem ..)) atSort m rfl mF hit ag agF
        (by rw [← block]; exact off)
    | recursive count raw minor rhs check =>
      exact directSelfRow j.isLt family.noParams family.noIndices n (cc _ (List.getElem_mem ..)) atSort count raw
        m.M mF rfl hit
  let rows (j : Fin member.ctors.length) := Classical.choice (readout j)
  let d := BlockData.ofRun m.M p [[]]
  have values := directRecursiveValues n l family.noParams family.noIndices m.M mF.M
    (fun j => flags.getD j false) rows (by rw [← block]; exact off)
    (by rw [← block]; exact o.levelsLocal n cc m.M) (by rwa [← block])
  have absent (c) (hc : c ∈ member.ctors) : EF.find? (n.constant c.index) = none :=
    (find?_consC_ne (c₀ := ci) (fun eq => apart c hc (inj eq).symm)).trans (fresh c hc)
  let stageRows (j : Fin member.ctors.length) : DirectRecursiveRow p j EF m.M mF.M (flags.getD j false) :=
    block.symm ▸ rows j
  have typ (j : Fin member.ctors.length) : SingleConstructorTyping p j EF mF.M d := by
    dsimp only [p,d]
    rw [show o.blockShape n = src from block]
    exact (values j).1
  obtain ⟨mC,agC,lfpC,offC,covC,leaves⟩ := installSingleConstructors p member n rfl
    (fun j => congrArg (·.1.name) (o.ctorAt n j j.isLt))
    (fun j => congrArg (·.1.levelParams) (o.ctorAt n j j.isLt))
    mF d rfl typ offF covF distinct absent ctorNames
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
  obtain ⟨out,same,blocks,cov⟩ := o.recordDirectRecursive n family.noIndices m mF l block
    family.noParams (fun j => flags.getD j false) stageRows distinct absent off
    (cv := cv) rfl hit ⟨[],strip⟩ (fun _ => typeShape.symm) evalType former mC agC covC leaves
  refine ⟨o,out,l,minors,flags,atSort,block,elim,shape,lenFlags,any,cert,params,?_,by rw [blocks,lfpC,lfpF],
    same ▸ offC,cov,?_,mF,stageRows,fun j => same ▸ leaves j,?_⟩
  · intro k hk; rw [same]; exact (agF _ hk).trans (agC _ (carries _ hk))
  · rw [same]; exact (agC _ (Option.isSome_iff_exists.mpr ⟨ci,hit⟩)).symm.trans former
  · intro j φ ys len
    rw [same]
    change FitsS (evalTele mC.M φ ConLeche.σ₀ ys.length ConLeche.ρ₀ (blkCtor p 0 j).1.type) ys ↔ _
    rw [← evalTele_congr_M agC ys.length ConLeche.ρ₀ (stageRows j).refs]
    have read := (values j).2 φ ys
    rw [← block] at read
    exact read len

end VLean.Core.Families
