import Proof.Families.RecursiveCandidateClosure
import Proof.Families.DatumLevels
set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- Constructor checks can be interpreted at every sized candidate. Their
field bounds therefore hold before any closure of the operator is proved. -/
theorem RecursiveFrame.fieldBounds {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m []) :
    ∃ isorts : List (List ConLeche.Level),
      let d := BlockData.ofRun m.M (o.shape n) isorts
      d.LvLocal ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X)) := by
  let p := o.shape n
  obtain ⟨isorts,indices,candidates⟩ := o.canonicalCandidates family fixed fc cc m n inj ag owners scope
    fresh freshIndices noRole ordinary off cover
  let d := BlockData.ofRun m.M p isorts
  have zero {c : Nat} (hc : c < p.k) : c = 0 := by change c < 1 at hc; omega
  have localLv : d.LvLocal := by
    apply blockDatumLevels m.M p isorts
    · intro c hc
      obtain rfl := zero hc
      exact formalTerm_defined ..
    · intro c hc j hj
      obtain rfl := zero hc
      have bound : j < member.ctors.length := by simpa [p,RecursiveFrame.shape,singleBlock,blkMem,List.getD] using hj
      rw [o.ctorAt n ⟨j,bound⟩]
      apply templateLevels
      change exprLpb member.ctors[j].type ≤ (familyFormals b.numUniverses).length
      simpa [familyFormals] using
        (cc member.ctors[j] (List.getElem_mem bound)).2.2
    · exact formalLevel_defined _ _
  refine ⟨isorts,localLv,indices,?_⟩
  intro φ ps fit nz X sized c hc j hj
  obtain rfl := zero hc
  have bound : j < member.ctors.length := by simpa [d,p,BlockData.ofRun,BlockData.ofStored,
    RecursiveFrame.shape,singleBlock,blkMem,List.getD] using hj
  let vs := d.lps.map φ
  let ψ := ConLeche.Level.assign d.lps vs
  obtain ⟨hw,hp,_,hi,hu,hf,_⟩ := localLv.at φ
  have indexEq : d.toLfp.idx ψ ps = d.toLfp.idx φ ps := by
    funext c
    change towerSet (d.u c ψ) (d.ids c ψ ps) = towerSet (d.u c φ) (d.ids c φ ps)
    rw [hu c,hi c]
  have holesEq : d.toLfp.holes ψ ps X = d.toLfp.holes φ ps X := by
    unfold LfpDatum.holes
    apply List.map_congr_left
    intro i _
    change lamTele (d.ids i ψ ps) (fun is => app (X i) (ptAt (d.u i ψ) (mkTower is))) =
      lamTele (d.ids i φ ps) (fun is => app (X i) (ptAt (d.u i φ) (mkTower is)))
    rw [hi i,hu i]
  have fits : FitsS (d.params ψ) ps := by rw [hp]; exact fit
  have sizes : InTupleSpace (d.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X := by rw [hw,indexEq]; exact sized
  obtain ⟨_,_,_,_,_,small⟩ := candidates vs (List.length_map ..) ps X fits sizes
  have good := small ⟨j,bound⟩ (by rw [hw]; exact nz)
  change TeleIn (d.w ψ) (d.fields ψ 0 j ps (d.toLfp.holes ψ ps X)) at good
  rwa [hw,hf,holesEq] at good

theorem RecursiveFrame.operatorMaps {roles ann Γ b member} (o : RecursiveFrame roles ann Γ b member)
    (family : RecursiveMember roles ann Γ b member) (fixed : withColumns Γ b roles = Γ)
    (fc : Closed b.numUniverses member.former.type) (cc : ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {E : ConLeche.Env} (m : EnvModel V E)
    (n : Names) (inj : Function.Injective n.constant) (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (ordinary : let name := n.constant member.former.index
      ConLeche.reservedBasisNames.contains name = false ∧ ConLeche.litGuardNames.contains name = false ∧
        ConLeche.natOpName name = false)
    (off : OffBase E m.M) (cover : LfpCover m []) :
    ∃ isorts : List (List ConLeche.Level),
      let d := BlockData.ofRun m.M (o.shape n) isorts
      d.LvLocal ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      ∀ φ ps, FitsS (d.params φ) ps →
        MapsTuple (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) (d.toLfp.Φ φ ps) := by
  obtain ⟨isorts,localLv,indices,bounds⟩ := o.fieldBounds family fixed fc cc m n inj ag owners scope
    fresh freshIndices noRole ordinary off cover
  refine ⟨isorts,localLv,indices,?_⟩
  intro φ ps fit
  exact LfpDatum.holeOp_maps (D := (BlockData.ofRun m.M (o.shape n) isorts).pre) (bounds φ ps fit)

end VLean.Core.Families
