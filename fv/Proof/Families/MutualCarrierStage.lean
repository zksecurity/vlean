import Proof.Families.MutualCarrierFormers
import Proof.Families.MutualCarrierBounds
import Proof.Families.MutualConstructorRows
import Proof.Families.MutualInstallConstructors
import Proof.Families.MutualRecord
import Proof.Families.MutualCandidates

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem nodupMapInj {α β : Type _} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, h, x, y, hx, hy, eq => by
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at h
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact ex.trans ey.symm
    · subst ex; exact absurd ⟨y,hy',eq.symm⟩ h.1
    · subst ey; exact absurd ⟨x,hx',eq⟩ h.1
    · exact nodupMapInj h.2 hx' hy' eq

theorem mutualSlots_nodup (p : ConLeche.BlockShape) : (mutualSlots p).Nodup := by
  unfold mutualSlots List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun c _ => ?_,?_⟩
  · rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun ne eq => ne (by simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using eq)
  · apply (List.nodup_finRange _).imp
    intro c c' ne x hx y hy eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j',_,rfl⟩ := List.mem_map.mp hy
    exact ne (Sigma.mk.inj eq).1

section
variable {roles : Roles} {ann : Nat → Option Nat} {Γ : Context} {b : Block} {L : MutualLayout}

theorem MutualFamily.shape_ctorCount (family : MutualFamily roles ann Γ b L) (n : Names)
    {c : Nat} (hc : c < b.members.length) :
    (blkMem (family.shape n) c).ctors.length = b.members[c].ctors.length := by
  have memAt := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort ⟨c,hc⟩
  change blkMem (family.shape n) c = _ at memAt
  rw [memAt]
  simp

theorem MutualFamily.shape_ctor (family : MutualFamily roles ann Γ b L) (n : Names)
    {c j : Nat} (hc : c < b.members.length) (hj : j < b.members[c].ctors.length) :
    blkCtor (family.shape n) c j =
      (b.members[c].ctors[j].toConstant.translate n (familyFormals b.numUniverses),b.members[c].ctors[j].numFields) := by
  have at_ := mutualBlock_ctorAt b n (family.normalized n) (family.shape n).resSort ⟨c,hc⟩ ⟨j,hj⟩
  simp only [Fin.getElem_fin] at at_
  exact at_

theorem MutualFamily.shape_name (family : MutualFamily roles ann Γ b L) (n : Names)
    {c : Nat} (hc : c < b.members.length) :
    (family.shape n).memberNames.getD c .anonymous = n.constant b.members[c].former.index := by
  change (mutualBlock b n (family.normalized n) (family.shape n).resSort).memberNames.getD c .anonymous = _
  rw [mutualBlock_memberNames]
  simp [blockFormerNames,List.getD_eq_getElem?_getD,hc]

/-- Stage a whole mutual family: every former at its carrier leaf, every
constructor of every member at its constructor leaf, and the recorded
fixed point of the one block datum. -/
theorem MutualFamily.carrierStage (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {n : Names} {E : ConLeche.Env} (model : EnvModel V E)
    (injective : Function.Injective n.constant)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (guards : ∀ e ∈ b.entries,
      ConLeche.reservedBasisNames.contains (n.constant e.constant.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant e.constant.index) = false ∧
      ConLeche.natOpName (n.constant e.constant.index) = false)
    (off : OffBase E model.M) (cover : LfpCover model []) :
    let p := family.shape n
    let EF := ConLeche.consBlockInds p b.recursive (mutualDeclared b n) 0 E
    let EC : ConLeche.Env := ⟨((mutualSlots p).map (mutualCtor p)).reverse ++ EF.consts,EF.tables⟩
    ∃ (isorts : List (List ConLeche.Level)) (out : EnvModel V EC),
      let d := BlockData.ofRun model.M p isorts
      AgreeOn E model.M out.M ∧ out.lfpBlocks = d.toLfp :: model.lfpBlocks ∧
      OffBase EC out.M ∧ LfpCover out [] ∧
      (∀ i (h : i < b.members.length),
        EC.find? (n.constant b.members[i].former.index) =
          some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
            (ConLeche.blockCapsAt p i b.recursive)) ∧
        out.M (n.constant b.members[i].former.index) = d.formerLeaf i) ∧
      ∀ c j (hc : c < b.members.length) (hj : j < b.members[c].ctors.length),
        EC.find? (n.constant b.members[c].ctors[j].index) =
          some (.ctorInfo (b.members[c].ctors[j].toConstant.translate n (familyFormals b.numUniverses))
            b.numParams b.members[c].ctors[j].numFields (n.constant b.members[c].former.index)) ∧
        out.M (n.constant b.members[c].ctors[j].index) = ctorLeafAt d c j := by
  intro p EF EC
  have K : p.k = b.members.length := family.shape_k n
  have lpsP : p.lps = familyFormals b.numUniverses := family.shape_lps n
  have namesP : p.memberNames = blockFormerNames b n := mutualBlock_memberNames b n (family.normalized n) p.resSort
  have formerIn (i : Nat) (h : i < b.members.length) :
      (⟨b.members[i].former,.former i,b.numUniverses⟩ : Entry) ∈ b.entries := by
    simpa only [Fin.getElem_fin] using b.formerEntryAt ⟨i,h⟩
  have ctorIn (c j : Nat) (hc : c < b.members.length) (hj : j < b.members[c].ctors.length) :
      (⟨b.members[c].ctors[j].toConstant,.ctor c j,b.numUniverses⟩ : Entry) ∈ b.entries := by
    simpa only [Fin.getElem_fin] using b.constructorEntryAt ⟨c,hc⟩ ⟨j,hj⟩
  have entryInj {e e' : Entry} (he : e ∈ b.entries) (he' : e' ∈ b.entries)
      (eq : e.constant.index = e'.constant.index) : e = e' := nodupMapInj indexNames he he' eq
  have guardF (member : Member) (mem : member ∈ b.members) :
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false := by
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem; exact guards _ (formerIn i h)
  have freshMember (member : Member) (mem : member ∈ b.members) :
      E.find? (n.constant member.former.index) = none := by
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem; exact fresh _ (formerIn i h)
  -- the datum bounds, at chosen index sorts
  obtain ⟨isorts,_,localLv,indices,accessible,small⟩ := family.carrierBounds fixed closed ctorClosed model
    injective ag owners scope fresh freshIndices noRole indexNames guardF off cover
  let d := BlockData.ofRun model.M p isorts
  -- all formers
  obtain ⟨mF,agF,blocksF,offF,covF,stageF,lookF⟩ := family.installCarrierFormers fixed closed model ag owners
    scope fresh freshIndices noRole injective (b.formerIndicesDistinct indexNames)
    (fun m hm => (guardF m hm).1) (fun m hm => (guardF m hm).2.1) (fun m hm => (guardF m hm).2.2) off cover isorts
  change EnvModel V EF at mF
  have keeps := mutualFormerKeeps b n (family.normalized n) p.resSort E freshMember
  have old : CoreSoundness.Agreements Γ.1 Γ.2 n EF := earlierAgreements ag owners keeps.1 keeps.2
  have literals := mutualFormerLiterals b n (family.normalized n) p.resSort model
    (fun m hm => (guardF m hm).2.1) mF agF off offF
  have total := agreeOutsideMutualFormers b n (family.normalized n) p.resSort agF off offF
  have away : AgreeOff EF p.memberNames model.M mF.M := by
    refine ⟨fun k _ h => total k (by rwa [← namesP]),
      fun _ => ⟨literals _ (by decide),literals _ (by decide)⟩,
      fun _ => ⟨literals _ (by decide),literals _ (by decide),literals _ (by decide),literals _ (by decide),
        literals _ (by decide)⟩⟩
  have rowsExist := family.constructorRows fixed closed ctorClosed model mF injective indexNames ag owners scope
    fresh noRole old stageF agF literals isorts
  let rows (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) := Classical.choice (rowsExist c j hc hj)
  have formerF (c : Nat) (hc : c < p.k) : mF.M (p.memberNames.getD c .anonymous) = d.formerLeaf c := by
    rw [family.shape_name n (K ▸ hc)]
    exact (lookF c (K ▸ hc)).2
  have data := mutualDatumRead isorts rows formerF away localLv indices accessible small
  -- constructor names
  have slotInj (x y : Σ c : Fin p.k, Fin (blkMem p c).ctors.length)
      (eq : (mutualCtor p x).name = (mutualCtor p y).name) : x = y := by
    obtain ⟨⟨c,hc⟩,⟨j,hj⟩⟩ := x
    obtain ⟨⟨c',hc'⟩,⟨j',hj'⟩⟩ := y
    have hcb : c < b.members.length := K ▸ hc
    have hcb' : c' < b.members.length := K ▸ hc'
    have hjb : j < b.members[c].ctors.length := family.shape_ctorCount n hcb ▸ hj
    have hjb' : j' < b.members[c'].ctors.length := family.shape_ctorCount n hcb' ▸ hj'
    change (blkCtor p c j).1.name = (blkCtor p c' j').1.name at eq
    rw [family.shape_ctor n hcb hjb,family.shape_ctor n hcb' hjb'] at eq
    have same := entryInj (ctorIn c j hcb hjb) (ctorIn c' j' hcb' hjb') (injective eq)
    have pos := congrArg Entry.position same
    simp only [Position.ctor.injEq] at pos
    obtain ⟨rfl,rfl⟩ := pos
    rfl
  have slotsDistinct : ((mutualSlots p).map fun x => (mutualCtor p x).name).Nodup :=
    List.Pairwise.map _ (fun x y ne eq => ne (slotInj x y eq)) (mutualSlots_nodup p)
  have slotName (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) :
      ∃ (hc : x.1.val < b.members.length) (hj : x.2.val < b.members[x.1.val].ctors.length),
        (mutualCtor p x).name = n.constant b.members[x.1.val].ctors[x.2.val].index ∧
        (⟨b.members[x.1.val].ctors[x.2.val].toConstant,.ctor x.1.val x.2.val,b.numUniverses⟩ : Entry) ∈ b.entries := by
    have hc : x.1.val < b.members.length := K ▸ x.1.isLt
    have hj : x.2.val < b.members[x.1.val].ctors.length := family.shape_ctorCount n hc ▸ x.2.isLt
    refine ⟨hc,hj,?_,ctorIn _ _ hc hj⟩
    change (blkCtor p x.1 x.2).1.name = _
    rw [family.shape_ctor n hc hj]
    rfl
  have notFormer (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) (member : Member) (mem : member ∈ b.members) :
      (mutualCtor p x).name ≠ n.constant member.former.index := by
    intro eq
    obtain ⟨hc,hj,name,entry⟩ := slotName x
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem mem
    rw [name] at eq
    have same := entryInj entry (formerIn i h) (injective eq)
    have pos := congrArg Entry.position same
    simp at pos
  have freshC (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) : EF.find? (mutualCtor p x).name = none := by
    rw [ConLeche.Semantics.consBlockInds_find?_of_ne]
    · obtain ⟨hc,hj,name,entry⟩ := slotName x
      rw [name]
      exact fresh _ entry
    · intro cv mem eq
      obtain ⟨member,hm,rfl⟩ := List.mem_map.mp mem
      exact notFormer x member hm eq.symm
  have ordinaryC (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) :
      let nm := (mutualCtor p x).name
      ConLeche.reservedBasisNames.contains nm = false ∧ ConLeche.natOpName nm = false ∧
        ConLeche.litGuardNames.contains nm = false := by
    obtain ⟨hc,hj,name,entry⟩ := slotName x
    obtain ⟨g1,g2,g3⟩ := guards _ entry
    simp only [name]
    exact ⟨g1,g3,g2⟩
  have lpsC (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) :
      (blkCtor p c j).1.levelParams = p.lps := by
    have hcb : c < b.members.length := K ▸ hc
    rw [family.shape_ctor n hcb (family.shape_ctorCount n hcb ▸ hj),lpsP]
    rfl
  -- all constructors
  obtain ⟨mC,agC,blocksC,offC,covC,leavesC⟩ := installMutualConstructors p mF model.M isorts rows data away
    formerF lpsC offF covF slotsDistinct freshC ordinaryC
  change EnvModel V EC at mC
  -- lookups through the constructor records
  have nodupRecords : (((mutualSlots p).map (mutualCtor p)).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse,List.map_map]
    exact (List.reverse_perm _).symm.nodup slotsDistinct
  have through (k : ConLeche.Name) (apart : ∀ x, (mutualCtor p x).name ≠ k) : EC.find? k = EF.find? k := by
    have none : ((mutualSlots p).map (mutualCtor p)).reverse.find? (fun ci => ci.name == k) = none := by
      apply List.find?_eq_none.mpr
      intro ci mem eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
      exact apart x (beq_iff_eq.mp eq)
    change (((mutualSlots p).map (mutualCtor p)).reverse ++ EF.consts).find? (fun ci => ci.name == k) = _
    rw [List.find?_append,none]
    rfl
  have formerFound (i : Nat) (h : i < b.members.length) := (lookF i h).1
  have formerAt (i : Nat) (h : i < b.members.length) :
      EC.find? (n.constant b.members[i].former.index) =
        some (.indInfo (b.members[i].former.translate n (familyFormals b.numUniverses))
          (ConLeche.blockCapsAt p i b.recursive)) := by
    rw [through _ (fun x => notFormer x _ (List.getElem_mem h))]
    exact formerFound i h
  have ctorFound (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) :
      EC.find? (mutualCtor p x).name = some (mutualCtor p x) :=
    find?_append_nodup nodupRecords (List.mem_reverse.mpr (List.mem_map.mpr ⟨x,mem_mutualSlots p x,rfl⟩)) EF
  have presentE (k : ConLeche.Name) (hk : (E.find? k).isSome = true) : (EF.find? k).isSome = true := by
    obtain ⟨ci,hit⟩ := Option.isSome_iff_exists.mp hk
    have found : EF.find? k = some ci := keeps.1 k ci hit
    rw [found]; rfl
  have whole : AgreeOn E model.M mC.M := fun k h => (agF k h).trans (agC k (presentE k h))
  have presentF (i : Nat) (h : i < b.members.length) :
      (EF.find? (n.constant b.members[i].former.index)).isSome = true := by
    rw [formerFound i h]; rfl
  have formerC (c : Nat) (hc : c < p.k) : mC.M (p.memberNames.getD c .anonymous) = d.formerLeaf c := by
    have hcb : c < b.members.length := K ▸ hc
    rw [family.shape_name n hcb]
    exact (agC _ (presentF c hcb)).symm.trans (lookF c hcb).2
  -- the recorded fixed point
  have formersRecord (c : Nat) (hc : c < p.k) : ∃ cv : ConLeche.ConstantVal,
      EC.find? (p.memberNames.getD c .anonymous) = some (.indInfo cv (ConLeche.blockCapsAt p c b.recursive)) ∧
      cv.levelParams = p.lps ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = (blkMem p c).cvT.type) ∧
      (∀ φ, evalS mC.M φ cv.type = evalS model.M φ (blkMem p c).cvT.type) ∧
      ∃ ds u, (blkMem p c).cvT.type.stripPis (p.nP + (blkMem p c).nIdx) = some (ds,.sort u) ∧
        ∀ φ : ConLeche.Name → Nat, u.eval φ = p.resSort.eval φ := by
    have hcb : c < b.members.length := K ▸ hc
    let i : Fin b.members.length := ⟨c,hcb⟩
    have memAt := mutualBlock_memberAt b n (family.normalized n) p.resSort i
    change blkMem p c = _ at memAt
    obtain ⟨ds,strip,read,raw⟩ := family.normalize fixed closed model ag owners scope fresh noRole i
    have mem := List.getElem_mem hcb
    obtain ⟨_,_,check,_⟩ := family.formed _ mem
    have refs := closedCheckResolves model (agreementsAtFormals (Γ := Γ) ag (familyFormals b.numUniverses)).environment
      check (closed _ mem).1
    refine ⟨b.members[c].former.translate n (familyFormals b.numUniverses),?_,?_,?_,?_,ds,_,?_,
      family.resultLevel n i⟩
    · rw [family.shape_name n hcb]; exact formerAt c hcb
    · rw [lpsP]; rfl
    · rw [memAt]; exact raw
    · intro φ
      rw [memAt]
      exact (eval_congr_M (φ := φ) whole ConLeche.ρ₀ refs).symm.trans (read φ)
    · rw [memAt]
      exact strip
  have constructorsRecord (c j : Nat) (hc : c < p.k) (hj : j < (blkMem p c).ctors.length) :
      EC.find? (blkCtor p c j).1.name = some
        (.ctorInfo (blkCtor p c j).1 p.nP (blkCtor p c j).2 (p.memberNames.getD c .anonymous)) :=
    ctorFound ⟨⟨c,hc⟩,⟨j,hj⟩⟩
  have distinctMember (c : Nat) (hc : c < p.k) : ((blkMem p c).ctors.map (·.1.name)).Nodup := by
    rw [List.Nodup,List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at eq
    have atI : (blkMem p c).ctors[i] = blkCtor p c i := by
      simp [blkCtor,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    have atJ : (blkMem p c).ctors[j] = blkCtor p c j := by
      simp [blkCtor,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rw [atI,atJ] at eq
    have same := slotInj ⟨⟨c,hc⟩,⟨i,hi⟩⟩ ⟨⟨c,hc⟩,⟨j,hj⟩⟩ eq
    simp only [Sigma.mk.injEq,heq_eq_eq,true_and,Fin.mk.injEq] at same
    omega
  have resultLocal (φ ψ : ConLeche.Name → Nat) (h : ∀ q ∈ p.lps, φ q = ψ q) :
      p.resSort.eval φ = p.resSort.eval ψ := by
    change (preparedLevel b n _).eval φ = (preparedLevel b n _).eval ψ
    unfold preparedLevel
    rw [formalLevel_eval,formalLevel_eval,restrictLv_congr (by rw [← lpsP]; exact h)]
  have lpsDistinct : p.lps.Nodup := by rw [lpsP]; exact familyFormalsDistinct _
  have namesDistinct : p.memberNames.Nodup := by
    rw [namesP]; exact b.formerNamesDistinct n injective indexNames
  obtain ⟨out,same,blocks,cov⟩ := mutualRecord b.recursive isorts mF mC data rows agC
    (away.trans (AgreeOn.agreeOff agC)) covC namesDistinct lpsDistinct
    (family.parsFit fixed closed model ag owners scope fresh noRole isorts) resultLocal lpsC formersRecord
    constructorsRecord distinctMember formerC leavesC
  refine ⟨isorts,out,same ▸ whole,?_,same ▸ offC,cov,?_,?_⟩
  · rw [blocks,blocksC,blocksF]
  · intro i h
    refine ⟨formerAt i h,?_⟩
    rw [same,← family.shape_name n h]
    exact formerC i (K ▸ h)
  · intro c j hc hj
    have hcp : c < p.k := K ▸ hc
    have hjp : j < (blkMem p c).ctors.length := (family.shape_ctorCount n hc).symm ▸ hj
    have shape := family.shape_ctor n hc hj
    have found := constructorsRecord c j hcp hjp
    have leaf := leavesC c j hcp hjp
    rw [shape,family.shape_name n hc] at found
    rw [shape] at leaf
    exact ⟨found,same ▸ leaf⟩

end

end VLean.Core.Families
