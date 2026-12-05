import Proof.Families.MutualFixedPointFields
import Proof.Families.MutualRows
import Proof.Families.MutualEntries

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The actual mutual constructor certificates supply the typed rows
used to install and record every constructor in the one block datum. -/
theorem MutualFamily.constructorRows {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {n E EF} (model : EnvModel V E) (mF : EnvModel V EF)
    (injective : Function.Injective n.constant)
    (indexNames : (b.entries.map (·.constant.index)).Nodup)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n EF)
    (stageF : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n EF)
    (agree : AgreeOn E model.M mF.M)
    (literals : ∀ nm ∈ ConLeche.litGuardNames, model.M nm = mF.M nm)
    (isorts : List (List ConLeche.Level)) :
    ∀ c j, c < (family.shape n).k → j < (blkMem (family.shape n) c).ctors.length →
      Nonempty (MutualConstructorAt (family.shape n) c j EF model.M mF.M isorts) := by
  intro c j hc hj
  have memberBound : c < b.members.length := by rwa [family.shape_k] at hc
  let i : Fin b.members.length := ⟨c,memberBound⟩
  have memAt := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort i
  change blkMem (family.shape n) c = _ at memAt
  have ctorBound : j < b.members[i].ctors.length := by simpa only [memAt,List.length_map] using hj
  let k : Fin b.members[i].ctors.length := ⟨j,ctorBound⟩
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  have order : OrderedBinders L.prefixVars := (orderedOfLocals (family.memberAt first).recursor.localOrder).left.left
  obtain ⟨opening⟩ := (family.constructorAt i k).mutualOpening i (List.getElem?_eq_getElem i.isLt)
    order n injective (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem k.isLt))
  have params (φ) := (family.fixedPointFields fixed closed ctorClosed model mF ag owners scope fresh noRole
    old stageF agree literals isorts i k φ).1
  have row := opening.constructorAt injective (b.formerIndicesDistinct indexNames) family.paramsCount
    (family.normalized n) (family.shape n).resSort j (List.getElem?_eq_getElem k.isLt)
    (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem k.isLt)) (family.constructorAt i k).formed
    model.M mF stageF isorts params
  simpa only [MutualFamily.shape,mutualBlock] using row

end VLean.Core.Families
