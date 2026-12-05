import Proof.Families.MutualPrepared
import Proof.Families.MutualAccessible
import Proof.Families.MutualUniverseLocality

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The checked mutual certificate supplies accessible constructor
fibres and their universe bounds at every universe assignment. -/
theorem MutualFamily.carrierBounds {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (injective : Function.Injective n.constant)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (freshIndices : ∀ e ∈ b.entries, Admission.Fresh Γ e.constant.index)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ordinary : ∀ member ∈ b.members,
      ConLeche.reservedBasisNames.contains (n.constant member.former.index) = false ∧
      ConLeche.litGuardNames.contains (n.constant member.former.index) = false ∧
      ConLeche.natOpName (n.constant member.former.index) = false)
    (off : OffBase E model.M) (cover : LfpCover model []) :
    ∃ isorts : List (List ConLeche.Level), isorts.length = b.members.length ∧
      let d := BlockData.ofRun model.M (family.shape n) isorts
      d.LvLocal ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∀ c, c < d.k → TeleIn (d.u c φ) (d.ids c φ ps)) ∧
      (∀ φ ps, FitsS (d.params φ) ps → ∃ B, SmallAt (d.w φ) B ∧ d.toLfp.FitAcc φ ps B) ∧
      ∀ φ ps, FitsS (d.params φ) ps → d.w φ ≠ 0 → ∀ X,
        InTupleSpace (d.w φ) d.toLfp.N (d.toLfp.idx φ ps) X →
        ∀ c, c < d.k → ∀ j, j < d.nctors c → TeleIn (d.w φ) (d.fields φ c j ps (d.toLfp.holes φ ps X)) := by
  obtain ⟨isorts,len,indices,openings,noVars,candidates⟩ := family.prepared fixed closed ctorClosed model
    injective ag owners scope fresh freshIndices noRole indexNames ordinary off cover
  let d := BlockData.ofRun model.M (family.shape n) isorts
  have locality := family.datumLevels ctorClosed n model.M isorts
  have distinct := b.formerIndicesDistinct indexNames
  refine ⟨isorts,len,locality,indices,?_,?_⟩
  · apply BlockData.LvLocal.accessibleAtAll locality
    intro vs length ps φ fits
    have bound := mutualFitAcc (family.constructorLayout) openings injective distinct family.paramsCount noVars
      model.M (family.normalized n) (family.shape n).resSort isorts φ ps fits.length_eq
      (fun i j X sized => candidates vs length ps fits X sized i j)
    simpa only [MutualFamily.shape,mutualBlock] using bound
  · apply BlockData.LvLocal.smallAtAll locality
    intro vs length ps φ fits nz X sized c hc j hj
    have memberBound : c < b.members.length := by change c < (family.shape n).k at hc; rwa [family.shape_k] at hc
    have memAt := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort ⟨c,memberBound⟩
    change blkMem (family.shape n) c = _ at memAt
    have ctorBound : j < b.members[c].ctors.length := by
      change j < (blkMem (family.shape n) c).ctors.length at hj
      simpa only [memAt,List.length_map,Fin.getElem_fin] using hj
    obtain ⟨reading⟩ := candidates vs length ps fits X sized ⟨c,memberBound⟩ ⟨j,ctorBound⟩
    have small := reading.smallFields injective distinct family.paramsCount (noVars ⟨c,memberBound⟩ ⟨j,ctorBound⟩)
      fits.length_eq j (List.getElem?_eq_getElem ctorBound) ⟨φ,nz⟩
    exact small

end VLean.Core.Families
