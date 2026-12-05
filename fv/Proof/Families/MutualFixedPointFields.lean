import Proof.Families.MutualFormerBounds
import Proof.Families.IndexedFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem ConLeche.SetModel
open ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The first former's fresh parameter opening serves every constructor
of a mutual block. Field sizes are read in the staged model, while the
parameter telescope and result universe belong to the common datum. -/
theorem MutualFamily.fixedPointFields {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    (ctorClosed : ∀ member ∈ b.members, ∀ c ∈ member.ctors, Closed b.numUniverses c.type)
    {V : Type _} [ConLeche.SetTheory V] {n E EF} (model : EnvModel V E) (mF : EnvModel V EF)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (noRole : ∀ e ∈ b.entries, roles b e.position = none)
    (old : CoreSoundness.Agreements Γ.1 Γ.2 n EF)
    (stageF : let G := withTypes Γ b roles b.formers; CoreSoundness.Agreements G.1 G.2 n EF)
    (agree : AgreeOn E model.M mF.M)
    (literals : ∀ nm ∈ ConLeche.litGuardNames, model.M nm = mF.M nm)
    (isorts : List (List ConLeche.Level)) (i : Fin b.members.length) (j : Fin b.members[i].ctors.length)
    (φ : ConLeche.Name → Nat) :
    let d := BlockData.ofRun model.M (family.shape n) isorts
    let T := (b.members[i].ctors[j].toConstant.translate n (familyFormals b.numUniverses)).type
    TeleEq (teleS mF.M φ b.numParams T) (d.params φ) ∧
      ∀ ps, FitsS (d.params φ) ps → (∃ η, d.w η ≠ 0) →
        TeleIn (d.w φ) (evalTele mF.M φ ConLeche.σ₀ b.members[i].ctors[j].numFields
          (pushList ps ConLeche.ρ₀) (piBody b.numParams T)) := by
  intro d T
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  let ml := family.memberLayout first
  have check := (family.memberAt first).former
  obtain ⟨opening,_,_⟩ := family.replay fixed closed model ag owners scope fresh noRole first
  have op : Opens ann Γ false 0 ml.shifted (L.params ++ ml.indices)
      (ml.paramDomains ++ ml.indexDomains) ml.terminal := by simpa [first] using opening
  have ctor := family.constructorAt i j
  have fields := fixedPointFieldsFromOpening (family.formed _ (List.getElem_mem first.isLt)) check.shift op
    ctor.formed ctor.opening.shift ctor.opening.telescope ctor.opening.paramCount ctor.opening.fieldCount
    ctor.sorts check.sameLevel (closed _ (List.getElem_mem first.isLt))
    (ctorClosed _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt))
    n model mF ag old stageF agree literals scope φ
  rw [family.paramsCount] at fields
  have normalized : (blkMem (family.shape n) 0).cvT.type =
      preparedFormer b n b.members[first].former.type (L.params ++ ml.indices) ml.result :=
    (family.shape_member n first).1
  have pars : d.params φ = teleS model.M φ b.numParams
      (preparedFormer b n b.members[first].former.type (L.params ++ ml.indices) ml.result) := by
    change teleS model.M φ b.numParams (blkMem (family.shape n) 0).cvT.type = _
    rw [normalized]
  rw [pars]
  exact fields

end VLean.Core.Families
