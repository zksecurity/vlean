import Proof.Families.MutualValues
import Proof.Families.InstallConstructors

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness ConLeche.Model ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Constructor positions of a block, member by member, each in constructor order. -/
def mutualSlots (p : ConLeche.BlockShape) : List (Σ c : Fin p.k, Fin (blkMem p c).ctors.length) :=
  (List.finRange p.k).flatMap fun (c : Fin p.k) =>
    (List.finRange (blkMem p c).ctors.length).map fun j => (⟨c,j⟩ : Σ c : Fin p.k, Fin (blkMem p c).ctors.length)

/-- The stored constructor at a slot, owned by its own member. -/
def mutualCtor (p : ConLeche.BlockShape) (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) :
    ConLeche.ConstantInfo :=
  .ctorInfo (blkCtor p x.1 x.2).1 p.nP (blkCtor p x.1 x.2).2 (p.memberNames.getD x.1 .anonymous)

theorem mem_mutualSlots (p : ConLeche.BlockShape) (x : Σ c : Fin p.k, Fin (blkMem p c).ctors.length) :
    x ∈ mutualSlots p := by
  obtain ⟨c,j⟩ := x
  simp only [mutualSlots,List.mem_flatMap,List.mem_map]
  exact ⟨c,List.mem_finRange c,j,List.mem_finRange j,rfl⟩

/-- Install every constructor of every member of a recorded-to-be block at
once, after all formers. The leaves are the datum's constructor leaves. -/
theorem installMutualConstructors (p : ConLeche.BlockShape)
    {V : Type _} [ConLeche.SetTheory V] {EF : ConLeche.Env} (mF : EnvModel V EF)
    (M : ConLeche.Name → List Nat → V) (isorts : List (List ConLeche.Level))
    (rows : ∀ c j, c < p.k → j < (blkMem p c).ctors.length → MutualConstructorAt p c j EF M mF.M isorts)
    (data : RecursiveDatumRead (p := p) M isorts) (off : AgreeOff EF p.memberNames M mF.M)
    (former : ∀ c, c < p.k → mF.M (p.memberNames.getD c .anonymous) = (BlockData.ofRun M p isorts).formerLeaf c)
    (lps : ∀ c j, c < p.k → j < (blkMem p c).ctors.length → (blkCtor p c j).1.levelParams = p.lps)
    (base : OffBase EF mF.M) (cover : LfpCover mF p.memberNames)
    (distinct : ((mutualSlots p).map fun x => (mutualCtor p x).name).Nodup)
    (fresh : ∀ x, EF.find? (mutualCtor p x).name = none)
    (ordinary : ∀ x, let nm := (mutualCtor p x).name
      ConLeche.reservedBasisNames.contains nm = false ∧ ConLeche.natOpName nm = false ∧
        ConLeche.litGuardNames.contains nm = false) :
    let d := BlockData.ofRun M p isorts
    let EC : ConLeche.Env := ⟨((mutualSlots p).map (mutualCtor p)).reverse ++ EF.consts,EF.tables⟩
    ∃ mC : EnvModel V EC, AgreeOn EF mF.M mC.M ∧ mC.lfpBlocks = mF.lfpBlocks ∧
      OffBase EC mC.M ∧ LfpCover mC p.memberNames ∧
      ∀ c j, c < p.k → j < (blkMem p c).ctors.length →
        mC.M (blkCtor p c j).1.name = ctorLeafAt d c j := by
  intro d EC
  let ι := Σ c : Fin p.k, Fin (blkMem p c).ctors.length
  let ci (x : ι) := mutualCtor p x
  let L (x : ι) := ctorLeafAt d x.1 x.2
  let row (x : ι) := rows x.1 x.2 x.1.isLt x.2.isLt
  have dlps : d.lps = p.lps := rfl
  have levels (x : ι) : (blkCtor p x.1 x.2).1.levelParams = p.lps := lps x.1 x.2 x.1.isLt x.2.isLt
  have fits (x : ι) (vs : List Nat) (len : vs.length = (ci x).toConstantVal.levelParams.length) :
      WellDenotedTy mF.M (ConLeche.Level.assign (ci x).toConstantVal.levelParams vs) ConLeche.σ₀ ConLeche.ρ₀
          (ci x).toConstantVal.type ∧
      L x vs ∈ˢ evalS mF.M (ConLeche.Level.assign (ci x).toConstantVal.levelParams vs) (ci x).toConstantVal.type := by
    refine ⟨(row x).typed _,?_⟩
    change vs.length = (blkCtor p x.1 x.2).1.levelParams.length at len
    change ctorLeafAt d x.1 x.2 vs ∈ˢ
      evalS _ (ConLeche.Level.assign (blkCtor p x.1 x.2).1.levelParams vs) (blkCtor p x.1 x.2).1.type
    rw [levels] at len ⊢
    simpa only [ctorLeafAt,dlps,len,ite_true] using
      (row x).value x.1.isLt x.2.isLt data off former vs
  have wf (x : ι) {E : ConLeche.Env} (hw : ConLeche.EnvWF E)
      (refs : (ci x).toConstantVal.type.constsResolve E = true) : ConLeche.EnvWF (E.consC (ci x)) := by
    obtain ⟨bs,stored⟩ := (row x).storedResult
    apply ConLeche.envWF_cons_ctor hw (row x).noVar _ refs (row x).lbr
      (ConLeche.litShapeAt_of_check (ConLeche.litShapeOk_of_not_lit ?_))
      ⟨_,ConLeche.piResult_getAppFn_of_stripPis _ stored⟩
    · change (blkCtor p x.1 x.2).1.type.allLevelParamsDefined (blkCtor p x.1 x.2).1.levelParams = true
      rw [levels]; exact (row x).levels
    · exact (ordinary x).2.2
  have head (x : ι) (C : ConLeche.Name) (hit : (ctorEntry C (ci x)).isSome) : C ∈ p.memberNames := by
    obtain ⟨bs,stored⟩ := (row x).storedResult
    have same := ctorEntry_head (c₀ := ci x) rfl stored (by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl) hit
    rw [same]
    have lt : x.1.val < p.memberNames.length := by
      have := x.1.isLt
      simp only [ConLeche.BlockShape.memberNames,List.length_map]
      exact this
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_mem lt
  obtain ⟨mC,agree,blocks,baseC,coverC,leaves⟩ := consCtors ci L (envB := EF) mF.M
    (fun _ => ⟨_,_,_,_,rfl⟩) (fun x => (ordinary x).1) (fun x => (ordinary x).2.1) (fun x => (row x).refs) fits
    (fun x vs len => by
      change vs.length ≠ (blkCtor p x.1 x.2).1.levelParams.length at len
      rw [levels,← dlps] at len; exact ite_eq_right len)
    (fun x => wf x) _ head (mutualSlots p) EF mF
    distinct (fun x _ => fresh x) (fun _ => id) (fun _ _ => rfl) base cover
  exact ⟨mC,agree,blocks,baseC,coverC,fun c j hc hj => leaves ⟨⟨c,hc⟩,⟨j,hj⟩⟩ (mem_mutualSlots p _)⟩

end VLean.Core.Families
