import Proof.Families.MutualFormerBounds

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

theorem teleEqTrans {V : Type _} [ConLeche.SetTheory V] :
    ∀ {n : Nat} {T U W : TeleS V n}, TeleEq T U → TeleEq U W → TeleEq T W
  | _, .nil, .nil, .nil, _, _ => trivial
  | _, .cons _ _, .cons _ _, .cons _ _, first, second => by
    obtain ⟨rfl,next⟩ := TeleEq_cons.mp first
    obtain ⟨rfl,next'⟩ := TeleEq_cons.mp second
    exact TeleEq_cons.mpr ⟨rfl,fun a ha => teleEqTrans (next a ha) (next' a ha)⟩

section
variable {roles : Roles} {ann : Nat → Option Nat} {Γ : Context} {b : Block} {L : MutualLayout}

/-- Each member's normalized former reads the common parameters opened
by the first member, as a telescope and not only along fits. -/
theorem MutualFamily.parameterTeleEq (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (i : Fin b.members.length) (φ : ConLeche.Name → Nat) :
    TeleEq (teleS model.M φ L.params.length (family.normalized n i))
      (parameterTele model.M (restrictLv (familyFormals b.numUniverses) φ)
        (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params) := by
  have check := (family.memberAt i).former
  have mem := List.getElem_mem i.isLt
  obtain ⟨opening,_,_⟩ := family.replay fixed closed model ag owners scope fresh ordinary i
  obtain ⟨context,locals⟩ := family.parameterEvidence fixed closed model ag owners scope fresh ordinary
  have prior : BinderContext (declarationNames n b.recFormals) emptyWorld
      ((L.params ++ (family.memberLayout i).indices).take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [List.take_left] using context
  have eq := indexedPreparedParametersShared (closed _ mem) (family.formed _ mem) check.shift opening n
    model ag φ prior (locals _) (w := (family.memberLayout i).result)
  have normal : family.normalized n i = preparedFormer b n b.members[i].former.type
      (L.params ++ (family.memberLayout i).indices) (family.memberLayout i).result := by
    simp [MutualFamily.normalized,i.isLt]
  rw [normal]
  exact eq

/-- Every member's parameter telescope in the block datum equals member
0's, as required by the former leaves' membership. -/
theorem MutualFamily.parsTeleEq (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (isorts : List (List ConLeche.Level)) (i : Fin b.members.length) (φ : ConLeche.Name → Nat) :
    let d := BlockData.ofRun model.M (family.shape n) isorts
    TeleEq (d.pars i φ) (d.params φ) := by
  intro d
  have zero : 0 < b.members.length := by have := family.several; omega
  let first : Fin b.members.length := ⟨0,zero⟩
  have atI := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort i
  have at0 := mutualBlock_memberAt b n (family.normalized n) (family.shape n).resSort first
  change blkMem (family.shape n) i = _ at atI
  change blkMem (family.shape n) 0 = _ at at0
  change TeleEq (teleS model.M φ b.numParams (blkMem (family.shape n) i).cvT.type)
    (teleS model.M φ b.numParams (blkMem (family.shape n) 0).cvT.type)
  rw [atI,at0,← family.paramsCount]
  exact teleEqTrans
    (family.parameterTeleEq fixed closed model ag owners scope fresh ordinary i φ)
    (family.parameterTeleEq fixed closed model ag owners scope fresh ordinary first φ).symm

end

end VLean.Core.Families
