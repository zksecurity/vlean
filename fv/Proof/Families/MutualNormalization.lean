import Proof.Families.MutualReplay
import Proof.Families.SharedFormerNormalization
import Proof.Families.ConstructorFields

set_option autoImplicit false
namespace VLean.Core.Families
open CoreSoundness Locality VLean.TermAdmission ConLeche.Model ConLeche.Sem
open ConLeche.SetModel ConLeche.SetTheory ConLeche.SetTheory.Tower

/-- The first former introduces the common parameter context. Its static
scope and frame facts are available even at an empty parameter domain. -/
theorem MutualFamily.parameterEvidence {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none) :
    BinderContext (declarationNames n b.recFormals) emptyWorld L.params ∧
    ∀ φ, SharedLocals model.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀ L.params := by
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  let ml := family.memberLayout first
  have check := (family.memberAt first).former
  obtain ⟨opening,_,_⟩ := family.replay fixed closed model ag owners scope fresh ordinary first
  have op : Opens ann Γ false 0 ml.shifted (L.params ++ ml.indices)
      (ml.paramDomains ++ ml.indexDomains) ml.terminal := by simpa [first] using opening
  have mem := List.getElem_mem first.isLt
  have formed (φ) := formedShift (closed _ mem) (family.formed _ mem) check.shift n model ag φ
  have g := agreementsAtFormals (Γ := Γ) ag b.recFormals
  constructor
  · have context := (op.binderContext model g emptyWorld (formed (fun _ => 0)).scope
      (formed (fun _ => 0)).frame).take L.params.length
    simpa only [List.take_append_length] using context
  · intro φ
    have locals := (op.sharedLocals model g (formed φ)).take L.params.length
    simpa only [List.take_append_length] using locals

/-- Each member's normalized former has the checked number of binders,
reads its declared type, and retains visible declared syntax. -/
theorem MutualFamily.normalize {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (fixed : withColumns Γ b roles = Γ)
    (closed : ∀ member ∈ b.members, Closed b.numUniverses member.former.type)
    {V : Type _} [ConLeche.SetTheory V] {n E} (model : EnvModel V E)
    (ag : CoreSoundness.Agreements Γ.1 Γ.2 n E) (owners : OwnersTyped Γ)
    (scope : Locality.Closed Γ.1 Γ.2 (fun i => (E.find? (n.constant i)).isSome = true))
    (fresh : ∀ e ∈ b.entries, E.find? (n.constant e.constant.index) = none)
    (ordinary : ∀ e ∈ b.entries, roles b e.position = none)
    (i : Fin b.members.length) :
    let cv := b.members[i].former.translate n (familyFormals b.numUniverses)
    ∃ ds, (family.normalized n i).stripPis (b.numParams + b.members[i].numIndices) =
        some (ds,.sort (preparedLevel b n (family.memberLayout i).result)) ∧
      (∀ φ, evalS model.M φ cv.type = evalS model.M φ (family.normalized n i)) ∧
      (ConLeche.formerDefHeaded cv = false → cv.type = family.normalized n i) := by
  intro cv
  let ml := family.memberLayout i
  have check := (family.memberAt i).former
  obtain ⟨opening,ending,_⟩ := family.replay fixed closed model ag owners scope fresh ordinary i
  obtain ⟨context,locals⟩ := family.parameterEvidence fixed closed model ag owners scope fresh ordinary
  have prior : BinderContext (declarationNames n b.recFormals) emptyWorld
      ((L.params ++ ml.indices).take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [List.take_append_length] using context
  have previous (φ) : SharedLocals model.M φ (declarationNames n b.recFormals) emptyWorld ConLeche.σ₀
      ((L.params ++ ml.indices).take (if i.val = 0 then 0 else L.params.length)) := by
    split
    · trivial
    · simpa only [List.take_append_length] using locals φ
  have arity : (L.params ++ ml.indices).length = b.numParams + b.members[i].numIndices := by
    rw [List.length_append,check.paramCount,check.indexCount]
  have norm := normalizeFormerShared arity (family.formed _ (List.getElem_mem i.isLt))
    (closed _ (List.getElem_mem i.isLt)) check.shift opening ending n model ag prior previous
  simpa only [MutualFamily.normalized,dite_eq_left i.isLt,Fin.eta,Fin.getElem_fin,cv,ml] using norm

/-- A member may use a different normalized level expression, but every
member's result universe agrees with the common block universe. -/
theorem MutualFamily.resultLevel {roles ann Γ b L} (family : MutualFamily roles ann Γ b L)
    (n : Names) (i : Fin b.members.length) (φ : ConLeche.Name → Nat) :
    (preparedLevel b n (family.memberLayout i).result).eval φ = (family.shape n).resSort.eval φ := by
  let first : Fin b.members.length := ⟨0,by have := family.several; omega⟩
  change (preparedLevel b n (family.memberLayout i).result).eval φ =
    (preparedLevel b n (family.memberLayout first).result).eval φ
  unfold preparedLevel
  rw [formalLevel_eval,formalLevel_eval]
  exact ((family.memberAt i).former.sameLevel.eval _ _).trans
    ((family.memberAt first).former.sameLevel.eval _ _).symm

end VLean.Core.Families
