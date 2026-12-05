import Proof.Families.RecursiveRecord
import Proof.Families.RecursiveCarrier
import Proof.Families.RecursiveFormer
import Proof.Families.CarrierStage

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem

def RecursiveFrame.ctorRecords {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member) (n : Names) :=
  (List.finRange member.ctors.length).map fun j => singleCtor (o.shape n) j.val

private theorem recursiveAgreesAway {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} {ci : ConLeche.ConstantInfo}
    {M MF : ConLeche.Name → List Nat → V} (base : OffBase E M) (offF : OffBase (E.consC ci) MF)
    (ag : AgreeOn E M MF) {k : ConLeche.Name} (different : ci.name ≠ k) : M k = MF k := by
  cases h : E.find? k with
  | none => exact (base _ h).trans (offF _ ((find?_consC_ne different).trans h)).symm
  | some _ => exact ag _ (by rw [h]; rfl)

theorem RecursiveFrame.carrierStage {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E)
    (owners : OwnersTyped Γ) (closure : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (base : OffBase E m.M) (cover : LfpCover m [])
    (freshEntries : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (distinct : (member.ctors.map (fun c => n.constant c.index)).Nodup)
    (apart : ∀ c ∈ member.ctors, c.index ≠ member.former.index)
    (fresh : ∀ c ∈ member.ctors, E.find? (n.constant c.index) = none)
    (ctorNames : ∀ c ∈ member.ctors, let name := n.constant c.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.natOpName name = false ∧
        ConLeche.litGuardNames.contains name = false) :
    let p := o.shape n
    let cv := member.former.translate n (familyFormals b.numUniverses)
    let ci := ConLeche.ConstantInfo.indInfo cv (ConLeche.blockCapsAt p 0 b.recursive)
    let EC : ConLeche.Env := ⟨(o.ctorRecords n).reverse ++ (E.consC ci).consts,E.tables⟩
    ∃ (isorts : List (List ConLeche.Level)) (out : EnvModel V EC),
      let d := BlockData.ofRun m.M p isorts
      AgreeOn E m.M out.M ∧ out.lfpBlocks = d.toLfp :: m.lfpBlocks ∧
      OffBase EC out.M ∧ LfpCover out [] ∧ EC.find? cv.name = some ci ∧ out.M cv.name = d.formerLeaf 0 ∧
      (∀ j, j < (blkMem p 0).ctors.length → EC.find? (blkCtor p 0 j).1.name = some (singleCtor p j)) ∧
      ∀ j : Fin member.ctors.length, out.M (n.constant member.ctors[j].index) = ctorLeafAt d 0 j := by
  intro p cv ci EC
  let EF := E.consC ci
  have fentry := formerEntry family.single
  have vacant := freshEntries _ fentry
  obtain ⟨opening,ending,grade,gradeSorts⟩ := o.replay family fixed fc m ag owners closure freshEntries noRole
  obtain ⟨isorts,localLv,indexBound,accessible,bounds⟩ := o.carrierBounds family fixed fc cc m n inj ag owners closure
    freshEntries freshIndices noRole ordinary base cover
  let d := BlockData.ofRun m.M p isorts
  have count : (o.params ++ o.indices).length = b.numParams + member.numIndices := by
    rw [List.length_append,o.former.paramCount,o.former.indexCount]
  obtain ⟨mF,ds,strip,readType,visible,agF,offF,covF,former,lfpF⟩ := family.installFormer fc
    count o.former.shift opening ending isorts n m ag vacant ordinary.1 ordinary.2.1 ordinary.2.2 base cover
  change EnvModel V EF at mF
  have hit : EF.find? cv.name = some ci := ConLeche.Env.find?_cons_self ..
  have previous := transportCons (ci := ci) ag owners vacant
  have formers : b.formers = [⟨member.former,.former 0,b.numUniverses⟩] := by simp [Block.formers,family.single]
  have staged : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n EF := by
    apply stagedAgreements previous owners (fun e he => List.mem_append_left _ (List.mem_append_left _ he))
      freshIndices noRole
    intro e he
    rw [formers,List.mem_singleton] at he
    subst e
    exact ⟨ci,hit,by simp [ci,cv,Constant.translate,familyFormals,ConLeche.ConstantInfo.toConstantVal],
      familyFormalsDistinct _,rfl⟩
  have literals (k) (hk : k ∈ ConLeche.litGuardNames) : m.M k = mF.M k := by
    apply recursiveAgreesAway base offF agF
    intro eq
    change ci.name = k at eq
    have yes := List.contains_iff_mem.mpr hk
    rw [← eq,show ConLeche.litGuardNames.contains ci.name = false from ordinary.2.1] at yes
    contradiction
  have off : AgreeOff EF p.memberNames m.M mF.M := by
    refine ⟨fun nm _ h => recursiveAgreesAway base offF agF ?_,
      fun _ => ⟨literals _ (by decide),literals _ (by decide)⟩,
      fun _ => ⟨literals _ (by decide),literals _ (by decide),literals _ (by decide),literals _ (by decide),
        literals _ (by decide)⟩⟩
    change [ci.name].contains nm = false at h
    change ci.name ≠ nm
    simpa [ne_comm] using h
  let rows (j : Fin member.ctors.length) := Classical.choice
    (o.constructorAt family opening fc cc n inj m mF ag previous staged agF literals closure isorts j)
  have q := o.datumRead n isorts rows former off localLv indexBound accessible bounds
  have len : (blkMem p 0).ctors.length = member.ctors.length := by
    change (member.ctors.map _).length = _; simp
  have f (i) (hi : i < p.k) : mF.M (p.memberNames.getD i .anonymous) = d.formerLeaf i := by
    change i < 1 at hi
    have eq : i = 0 := by omega
    subst i; exact former
  have absent (c) (hc : c ∈ member.ctors) : EF.find? (n.constant c.index) = none :=
    (find?_consC_ne (c₀ := ci) (fun eq => apart c hc (inj eq).symm)).trans (fresh c hc)
  have cname (j : Fin member.ctors.length) : (singleCtor p j).name = n.constant member.ctors[j].index :=
    congrArg (·.1.name) (o.ctorAt n j)
  have ctorLv (j : Fin member.ctors.length) : (blkCtor p 0 j).1.levelParams = p.lps :=
    congrArg (·.1.levelParams) (o.ctorAt n j)
  obtain ⟨mC,agC,lfpC,offC,covC,leaves⟩ := installSingleConstructors p member n rfl cname ctorLv mF d rfl
    (fun j => by
      let a := rows j
      obtain ⟨bs,stored⟩ := a.storedResult
      have hj : j.val < (blkMem p 0).ctors.length := by rw [len]; exact j.isLt
      exact ⟨a.noVar,a.levels,a.lbr,a.refs,a.typed,a.value (Nat.zero_lt_succ 0) hj q off f,bs,_,stored⟩)
    offF covF distinct absent ctorNames
  change EnvModel V EC at mC
  have names : (o.ctorRecords n).map (·.name) = member.ctors.map (fun c => n.constant c.index) := by
    apply List.ext_getElem
    · simp [RecursiveFrame.ctorRecords]
    · intro j hj hk
      have bound : j < member.ctors.length := by simpa [RecursiveFrame.ctorRecords] using hj
      simpa [RecursiveFrame.ctorRecords] using cname ⟨j,bound⟩
  have nodup : ((o.ctorRecords n).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse,names]; exact (List.reverse_perm _).symm.nodup distinct
  have foundC (j : Nat) (hj : j < (blkMem p 0).ctors.length) :
      EC.find? (blkCtor p 0 j).1.name = some (singleCtor p j) := by
    let k : Fin member.ctors.length := ⟨j,len ▸ hj⟩
    exact find?_append_nodup nodup (List.mem_reverse.mpr (List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩)) EF
  have findF : EC.find? cv.name = some ci := by
    have none : ((o.ctorRecords n).reverse).find? (fun c => c.name == cv.name) = none := by
      apply List.find?_eq_none.mpr
      intro c mem eq
      have key := List.mem_map_of_mem (f := ConLeche.ConstantInfo.name) (List.mem_reverse.mp mem)
      rw [names] at key
      obtain ⟨ctor,h,he⟩ := List.mem_map.mp key
      exact apart ctor h (inj (he.trans (beq_iff_eq.mp eq)))
    unfold EC ConLeche.Env.find?
    rw [List.find?_append,none]; exact hit
  have present : (EF.find? cv.name).isSome = true := by rw [hit]; rfl
  have formerC : mC.M cv.name = d.formerLeaf 0 := (agC _ present).symm.trans former
  have actualLeaves (j : Nat) (hj : j < (blkMem p 0).ctors.length) : mC.M (blkCtor p 0 j).1.name = ctorLeafAt d 0 j := by
    let k : Fin member.ctors.length := ⟨j,len ▸ hj⟩
    change mC.M (singleCtor p k).name = ctorLeafAt d 0 k
    rw [cname]; exact leaves k
  obtain ⟨u,T,check,_⟩ := family.formed
  have refs := closedCheckResolves m (agreementsAtFormals (Γ := Γ) ag p.lps).environment check fc.1
  have oldScopes (k) (hk : (E.find? k).isSome = true) : (EF.find? k).isSome = true := by
    have different : ci.name ≠ k := by
      rintro rfl
      change (E.find? (n.constant member.former.index)).isSome = true at hk
      rw [vacant] at hk; contradiction
    rwa [show EF.find? k = E.find? k from find?_consC_ne different]
  have whole : AgreeOn E m.M mC.M := fun k h => (agF k h).trans (agC k (oldScopes k h))
  obtain ⟨out,same,blocks,cov⟩ := o.record n isorts mF mC q rows agC (off.trans (AgreeOn.agreeOff agC)) covC
    ⟨ds,strip⟩ visible (fun φ => (eval_congr_M (φ := φ) whole ConLeche.ρ₀ refs).symm.trans (readType φ))
    findF foundC (by simpa [p,RecursiveFrame.shape,singleBlock,blkMem,List.getD,List.map_map,Function.comp_def,Constant.translate]
      using distinct) formerC actualLeaves
  refine ⟨isorts,out,same ▸ whole,?_,same ▸ offC,cov,findF,same ▸ formerC,foundC,same ▸ leaves⟩
  rw [blocks,lfpC,lfpF]

end VLean.Core.Families
